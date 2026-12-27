import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10603749406) (lf 90119) (lf 90119)) (lf 6715398561535624495238) (lf 6241755211) (lf 2007157)) (node (node (lf 87420906365063) (lf 136351656640566) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833297) (lf 7852466261) (lf 3277079)) (node (node (lf 100615582834823) (lf 131957099724906) (lf 100615582834823) (lf 100615582834823)) (lf 101717107875993) (lf 6376087631) (lf 3162451)) (node (lf 1302559) (lf 1876173) (lf 59930565173323) (lf 3473785))) (node (node (node (lf 4764917767) (lf 12482723875) (lf 4764917767) (lf 4764917767)) (lf 15637881001) (lf 12322848423038629232654) (lf 9298276040563618513076)) (node (node (lf 792713258540826760) (lf 786499) (lf 792713258540826760) (lf 792713258540826760)) (lf 133602945163411) (lf 118211661586583) (lf 3211559)) (node (lf 720660063086346376) (lf 12685107379) (lf 13060808270625620115490) (lf 3244381)) (node (lf 18144022470681) (lf 113812943986823) (lf 62129722712141) (lf 11678122000))) (node (node (node (lf 110511187435657) (lf 16107462768) (lf 110511187435657) (lf 110511187435657)) (lf 4094009387) (lf 62128917192721) (lf 16712007864)) (node (node (lf 14161207443) (lf 14362083414) (lf 14161207443) (lf 14161207443)) (lf 12416622741) (lf 66526963769417) (lf 3391803)) (node (lf 50031738707987) (lf 139100906021021) (lf 1612345298024710182) (lf 3457383)) (node (lf 88521357598865) (lf 7047094345) (lf 9298240007368016167084) (lf 11678187544))) (node (node (node (lf 13624500363) (lf 15704899690) (lf 13624500363) (lf 13624500363)) (lf 11879702671) (lf 133605361361107) (lf 3195139)) (node (node (lf 47832447000599) (lf 15435874400) (lf 47832447000599) (lf 47832447000599)) (lf 12416639127) (lf 14698561690) (lf 3162439)) (node (lf 120409073868939) (lf 1441222253529727024) (lf 13282160193960348811304) (lf 3457393)) (node (lf 1482921) (lf 99740291233316286277107722) (lf 132506990739632) (lf 100066027552796)))) (node (node (node (node (lf 1138823) (lf 10603986974) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 15906480331) (lf 1675403390463148084)) (node (node (lf 113810124972175) (lf 117660227125306) (lf 113810124972175) (lf 113810124972175)) (lf 32439284441139) (lf 16443416725) (lf 3408159)) (node (node (lf 118209782145171) (lf 133057014022256) (lf 118209782145171) (lf 118209782145171)) (lf 136901614182553) (lf 6375989279) (lf 3359063)) (node (lf 17044242358287) (lf 47834058006599) (lf 1630362445917470762) (lf 3359103))) (node (node (node (lf 10134610055) (lf 14362001443) (lf 10134610055) (lf 10134610055)) (lf 58827831877675) (lf 13893189774) (lf 2039929)) (node (node (lf 1204243) (lf 2064451) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 118211594469526) (lf 3244331)) (node (lf 828750302635262088) (lf 12550758555) (lf 1089997568963535010) (lf 3375457)) (node (lf 53328528793625) (lf 127008023109831) (lf 1639370194860736556) (lf 117657408552976))) (node (node (node (lf 5033287691) (lf 16644333688) (lf 5033287691) (lf 5033287691)) (lf 7315365933) (lf 63227757764691) (lf 16980476092)) (node (node (lf 7748434236364146507923) (lf 131955757547606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154581) (lf 103972048106303450790821912) (lf 3375425)) (node (lf 87421711769747) (lf 1135011022429913260) (lf 127558852821190) (lf 3309929)) (node (lf 417827) (lf 15638012041) (lf 62129722695761) (lf 117657945423896))) (node (node (node (lf 95118293082253) (lf 2064558) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 120410953375891) (lf 3326211)) (node (node (lf 30238650327047) (lf 16643981408) (lf 30238650327047) (lf 30238650327047)) (lf 1515577) (lf 53332555817045) (lf 3162443)) (node (lf 8043618172539877081226) (lf 581699) (lf 132506789404873) (lf 3424627)) (node (lf 1876149) (lf 129207314784459) (lf 64329148424243) (lf 119857237147676)))) (node (node (node (node (lf 1335435) (lf 131951999451166) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 1695823) (lf 136905641320629)) (node (node (lf 113810124955783) (lf 126456320278586) (lf 113810124955783) (lf 113810124955783)) (lf 32439284424723) (lf 48934106587159) (lf 3522847)) (node (node (lf 6715326495144419672198) (lf 16913416306) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33539064487963) (lf 53332287299617) (lf 3490135)) (node (lf 10551960965571011592206) (lf 47834057990151) (lf 130307900137643) (lf 3473791))) (node (node (node (lf 13355901063) (lf 786467) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 62127843434573) (lf 13872528070710125199448)) (node (node (lf 3422773267) (lf 15369617486) (lf 3422773267) (lf 3422773267)) (lf 4094107701) (lf 66526426882133) (lf 3277107)) (node (lf 32437673631771) (lf 4094124085) (lf 1941733) (lf 3514795)) (node (lf 2214830105) (lf 963883583378350214) (lf 132507057873069) (lf 128652524994576))) (node (node (node (lf 10403029131) (lf 12483674170) (lf 10403029131) (lf 10403029131)) (lf 12685025453) (lf 63227757748243) (lf 8658034801)) (node (node (lf 99516339658901) (lf 14630518874) (lf 99516339658901) (lf 99516339658901)) (lf 31339772698647) (lf 51133398212635) (lf 3522881)) (node (lf 120407060603027) (lf 1499311) (lf 127008761233574) (lf 3506539)) (node (lf 1466531) (lf 58829174317131) (lf 13577380161132188991568) (lf 131951596797976))) (node (node (node (lf 17043571204107) (lf 117659958689846) (lf 17043571204107) (lf 17043571204107)) (lf 7583703081) (lf 981902380739747986) (lf 3514795)) (node (node (lf 84023517438318590189256710) (lf 16108003440) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8120639543) (lf 53332555702301) (lf 3359055)) (node (lf 103914386186389) (lf 630857) (lf 136905372803273) (lf 3228021)) (node (lf 56628540137479) (lf 120410416439435) (lf 1666395641519685682) (lf 131951865233436)))) (node (node (node (node (lf 1543626759) (lf 1425443) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 43435743043599) (lf 139104933028053)) (node (node (lf 1187857) (lf 136351925076026) (lf 1187857) (lf 1187857)) (lf 92487031301390908245950482) (lf 103366625961301253300994070) (lf 3260709)) (node (lf 84122774184073) (lf 1414163272303001642) (lf 106390194929471083827036192) (lf 3391835)) (node (lf 10671579279) (lf 98531217785703672605851654) (lf 1062978719843958954) (lf 85771570872336))) (node (node (node (lf 92918464454791) (lf 15436374118) (lf 92918464454791) (lf 92918464454791)) (lf 6862972516324592599178) (lf 53331750412305) (lf 136905641238713)) (node (node (lf 10403094675) (lf 133054732320846) (lf 10403094675) (lf 10403094675)) (lf 12416622771) (lf 66526426882121) (lf 3424567)) (node (lf 50029859659795) (lf 4094009373) (lf 57731273482279) (lf 3309923)) (node (lf 6509830169) (lf 5436416071) (lf 139104396091597) (lf 16912613392))) (node (node (node (lf 11476787339) (lf 14631157850) (lf 11476787339) (lf 11476787339)) (lf 8707709976289488486540) (lf 102158438020455122562727954) (lf 1056881)) (node (node (lf 17044108140563) (lf 133055537627226) (lf 17044108140563) (lf 17044108140563)) (lf 1396146674501730326) (lf 12765570287955624935450) (lf 3227973)) (node (lf 120407194820755) (lf 4094107697) (lf 66527500755017) (lf 3309933)) (node (lf 1315079681447624738) (lf 58829174300683) (lf 16175169768) (lf 86871887822876))) (node (node (node (lf 43432789794823) (lf 126456051843126) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849709) (lf 5973385299) (lf 3244303)) (node (node (lf 118207768879251) (lf 131956831289446) (lf 118207768879251) (lf 118207768879251)) (lf 8120639529) (lf 6510338135) (lf 3539279)) (node (lf 846764701413228692) (lf 1679561) (lf 8855486620552901755048) (lf 3252619)) (node (lf 127005875314855) (lf 1053955576194228362) (lf 134156727894226) (lf 10940039198))))) (node (node (node (node (node (lf 155655) (lf 113260301500446) (lf 155655) (lf 155655)) (lf 8486322021408760414342) (lf 7315497035) (lf 66528306159701)) (node (node (lf 96216999387271) (lf 16912924726) (lf 96216999387271) (lf 96216999387271)) (lf 132503030800529) (lf 7852499029) (lf 3244315)) (node (node (lf 118207768879239) (lf 133056611369066) (lf 118207768879239) (lf 118207768879239)) (lf 136901614297257) (lf 6376087583) (lf 3277139)) (node (lf 18144022454295) (lf 1876181) (lf 59930565173291) (lf 3187075))) (node (node (node (lf 4765048839) (lf 12483584058) (lf 4765048839) (lf 4765048839)) (lf 15637749897) (lf 113813078204559) (lf 9150688575524852891828)) (node (node (lf 792721505079378060) (lf 15704342595) (lf 792721505079378060) (lf 792721505079378060)) (lf 133603213598867) (lf 14430126278) (lf 3309863)) (node (lf 828750302635278484) (lf 12685107355) (lf 13060808272824643371042) (lf 3277149)) (node (lf 2214846493) (lf 127008023060679) (lf 62129722712109) (lf 100065222246416))) (node (node (node (lf 1138699) (lf 16241279011) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 101553901283135817486237712) (lf 16980541676)) (node (node (lf 12013756563) (lf 15369683030) (lf 12013756563) (lf 12013756563)) (lf 16443187381) (lf 53332287234073) (lf 3522875)) (node (lf 50031738707979) (lf 139100905971869) (lf 128108608643271) (lf 3178857)) (node (lf 88521223381137) (lf 7047159881) (lf 8855504637150434525356) (lf 100065759117336))) (node (node (node (lf 7453250302387237781643) (lf 16107552880) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11745452199) (lf 120410819158163) (lf 3227907)) (node (node (lf 30238650327059) (lf 15704342624) (lf 30238650327059) (lf 30238650327059)) (lf 101717107859607) (lf 14698496154) (lf 3211591)) (node (lf 6862900449933387776138) (lf 1441222253529727008) (lf 13282196222757367775272) (lf 3482023)) (node (lf 1876137) (lf 120410416455883) (lf 1990771) (lf 102265050841116)))) (node (node (node (node (lf 1204359) (lf 15369224222) (lf 1204359) (lf 1204359)) (lf 7046766631) (lf 13758980237) (lf 1675405039931916340)) (node (node (lf 113811198713999) (lf 119859250413626) (lf 113811198713999) (lf 113811198713999)) (lf 63225610018867) (lf 134154714497172) (lf 3440927)) (node (node (lf 118208171532423) (lf 136355548954736) (lf 118208171532423) (lf 118208171532423)) (lf 833265998702641304) (lf 53332555800657) (lf 3408215)) (node (lf 10551960966121102983190) (lf 56630151028807) (lf 1630362445917274154) (lf 3383707))) (node (node (node (lf 11208351879) (lf 14362632278) (lf 11208351879) (lf 11208351879)) (lf 58827831861259) (lf 13893157006) (lf 66528306077785)) (node (node (lf 1812127763) (lf 117661569302606) (lf 1812127763) (lf 1812127763)) (lf 3825639475) (lf 14430027926) (lf 3309867)) (node (lf 1269787) (lf 102816351084699) (lf 1089999767986790562) (lf 3440993)) (node (lf 2214846481) (lf 118211393151111) (lf 1639371844329504812) (lf 119856431841296))) (node (node (node (lf 2885902347) (lf 2064419) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 63228026200147) (lf 139104597409980)) (node (node (lf 46732801122323) (lf 133055269191766) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 1794139) (lf 3440961)) (node (lf 87421711769739) (lf 1532087) (lf 127558852821158) (lf 3342697)) (node (lf 811043) (lf 127556839325832) (lf 62129722695729) (lf 119856968712216))) (node (node (node (lf 112710479126669) (lf 102266795671606) (lf 112710479126669) (lf 112710479126669)) (lf 3288702993) (lf 133605092909203) (lf 3350935)) (node (node (lf 47830836371463) (lf 2064480) (lf 47830836371463) (lf 47830836371463)) (lf 3825655861) (lf 53332555817037) (lf 3195211)) (node (lf 1286173) (lf 614467) (lf 132506789404841) (lf 3506547)) (node (lf 1026919682631073954) (lf 120410282221707) (lf 63228563054643) (lf 10469769244)))) (node (node (node (node (lf 1335443) (lf 133051511095326) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 44535523139655) (lf 139104664576213)) (node (node (lf 113811198697607) (lf 128655343566906) (lf 113811198697607) (lf 113811198697607)) (lf 63225878470707) (lf 48934106488855) (lf 3178789)) (node (node (lf 7896026205551422750854) (lf 16913465464) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33539064422427) (lf 106390194929471084095537232) (lf 3539287)) (node (lf 10805829787) (lf 56630151012359) (lf 129207851638955) (lf 3506559))) (node (node (node (lf 13356032135) (lf 1335392) (lf 13356032135) (lf 13356032135)) (lf 129204227498123) (lf 53331750412361) (lf 13872528070710125199416)) (node (node (lf 5570256915) (lf 126457662455886) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 53332287348809) (lf 3391797)) (node (lf 50029859676187) (lf 4094124077) (lf 2007269) (lf 3539297)) (node (lf 2214830097) (lf 1035941177416278150) (lf 139104127639757) (lf 131951059927056))) (node (node (node (lf 11476770955) (lf 1425475) (lf 11476770955) (lf 11476770955)) (lf 15906250925) (lf 63228026183699) (lf 8658034785)) (node (node (lf 117108525703317) (lf 126458467762266) (lf 117108525703317) (lf 117108525703317)) (lf 30239992635415) (lf 50033349713947) (lf 3547567)) (node (lf 102814874558603) (lf 1499295) (lf 1908841) (lf 3539307)) (node (lf 1859747) (lf 58829979623499) (lf 13577380161132188991536) (lf 133051108442136))) (node (node (node (lf 17043571204103) (lf 119858981978166) (lf 17043571204103) (lf 17043571204103)) (lf 7583703057) (lf 1089988771796639890) (lf 3547567)) (node (node (lf 84023517546404981246148614) (lf 16242221170) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524279136297) (lf 12839352759550854397980) (lf 3408207)) (node (lf 103914386186381) (lf 696393) (lf 136905372803241) (lf 3277173)) (node (lf 10846928731713944436742) (lf 129206509461643) (lf 1666395090623021106) (lf 136349911810076)))) (node (node (node (node (lf 2617368583) (lf 1425571) (lf 2617368583) (lf 2617368583)) (lf 12416589993) (lf 12322848423588720623686) (lf 139104933028021)) (node (node (lf 97316510998665) (lf 16912957498) (lf 97316510998665) (lf 97316510998665)) (lf 133602945179827) (lf 12617996333166656897046) (lf 3309861)) (node (lf 101715094462613) (lf 1414163272303001626) (lf 1859683) (lf 3490139)) (node (lf 10671546511) (lf 98531217821732469624815622) (lf 129758144315562) (lf 86871082516496))) (node (node (node (lf 110510650499207) (lf 15704342563) (lf 110510650499207) (lf 110510650499207)) (lf 8633913990596238000266) (lf 62127843434513) (lf 16712106216)) (node (node (lf 14161191059) (lf 136353267253326) (lf 14161191059) (lf 14161191059)) (lf 12685058227) (lf 66526426882073) (lf 3506487)) (node (lf 32437673615371) (lf 11658617006051033448476) (lf 1612345848116297798) (lf 3342691)) (node (lf 6509830161) (lf 5973286983) (lf 139104396091565) (lf 85772107743256))) (node (node (node (lf 13624270987) (lf 1425504) (lf 13624270987) (lf 13624270987)) (lf 11879702699) (lf 120410953392339) (lf 1056865)) (node (node (lf 17044108140551) (lf 136354072559706) (lf 17044108140551) (lf 17044108140551)) (lf 1396146124410372118) (lf 12765570287405265141786) (lf 3260741)) (node (lf 120407194820747) (lf 4094107681) (lf 66527500754985) (lf 3342701)) (node (lf 1417379) (lf 58829979607051) (lf 132506990739632) (lf 10469269532))) (node (node (node (lf 9961593089371192508422) (lf 128655075131446) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 97318524493969) (lf 6241820755) (lf 3326223)) (node (node (lf 87421443301511) (lf 133056342933606) (lf 87421443301511) (lf 87421443301511)) (lf 8120639513) (lf 6510338127) (lf 3178833)) (node (lf 846764701413228684) (lf 1745097) (lf 9150634525732254580904) (lf 3375481)) (node (lf 127004935774343) (lf 1053962173263995018) (lf 134156727894194) (lf 11678236702))))) (node (node (node (node (node (lf 286739) (lf 117658348077086) (lf 286739) (lf 286739)) (lf 1384489) (lf 6241787981) (lf 66528306159669)) (node (node (lf 113809185431687) (lf 12482797626) (lf 113809185431687) (lf 113809185431687)) (lf 797232803100295312) (lf 16443416787) (lf 3293467)) (node (node (lf 118209782161559) (lf 136355146301546) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297241) (lf 6376054863) (lf 3293523)) (node (lf 18144022454287) (lf 125358554317000) (lf 58830516477995) (lf 3219847))) (node (node (node (lf 11208302727) (lf 13825064995) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 13893189830) (lf 9298262528114529304756)) (node (node (lf 792721505079378056) (lf 16241279043) (lf 792721505079378056) (lf 792721505079378056)) (lf 6863008549520194945170) (lf 118211594469526) (lf 3162411)) (node (lf 828746454143238280) (lf 103916399648939) (lf 133606435250403) (lf 3342685)) (node (lf 53328528793629) (lf 118210990497927) (lf 59930564993069) (lf 102264245534736))) (node (node (node (lf 1812062219) (lf 16241680498) (lf 1812062219) (lf 1812062219)) (lf 4094042157) (lf 1728595) (lf 139104597409980)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 12685058197) (lf 66526963769369) (lf 3277117)) (node (lf 85231410240267290920763402) (lf 139100905906333) (lf 128108608643239) (lf 3211625)) (node (lf 319523) (lf 15638012103) (lf 9298240007367613317292) (lf 102264782405656))) (node (node (node (lf 86321394720907) (lf 16241770610) (lf 86321394720907) (lf 86321394720907)) (lf 11745452175) (lf 133604958691475) (lf 3260675)) (node (node (lf 47830836371475) (lf 16107044960) (lf 47830836371475) (lf 47830836371475)) (lf 12282388631) (lf 120410617757850) (lf 3293511)) (node (lf 8043618172539944263826) (lf 1441222253529661472) (lf 13282196226605859799080) (lf 3506545)) (node (lf 1482925) (lf 129206509478091) (lf 64329148555347) (lf 113260167282716)))) (node (node (node (node (lf 1335431) (lf 126454441230366) (lf 1335431) (lf 1335431)) (lf 3825606697) (lf 15906480269) (lf 139104933028083)) (node (node (lf 113810124955787) (lf 12483035194) (lf 113810124955787) (lf 113810124955787)) (lf 32439150206995) (lf 1761367) (lf 3473695)) (node (node (lf 118209782210711) (lf 16913399920) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 53332555800609) (lf 3424599)) (node (lf 10551960966121102983182) (lf 56630687899719) (lf 1630361895557480490) (lf 3408255))) (node (node (node (lf 13355835527) (lf 14630469667) (lf 13355835527) (lf 13355835527)) (lf 10994520700901422022666) (lf 113813011087502) (lf 66528305946681)) (node (node (lf 3422740499) (lf 119860592590926) (lf 3422740499) (lf 3422740499)) (lf 4094074931) (lf 118211594469526) (lf 3326251)) (node (lf 17044376608787) (lf 846779546229620890) (lf 1876195) (lf 3473761)) (node (lf 53328528793617) (lf 127007486173319) (lf 139104396091627) (lf 9664462864))) (node (node (node (lf 5033385995) (lf 2064547) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 63228026216531) (lf 1056863)) (node (node (lf 86321931657363) (lf 136353804124246) (lf 86321931657363) (lf 86321931657363)) (lf 31339772796967) (lf 51133398278219) (lf 3473729)) (node (lf 120407194837147) (lf 1532079) (lf 1044962122311188646) (lf 3391851)) (node (lf 1368227) (lf 1663051) (lf 62129722499121) (lf 10201333784))) (node (node (node (lf 918828891648401546) (lf 12214362166) (lf 918828891648401546) (lf 918828891648401546)) (lf 7583703085) (lf 133605361344659) (lf 3449251)) (node (node (lf 47832447049751) (lf 15436914790) (lf 47832447049751) (lf 47832447049751)) (lf 3825655849) (lf 53332555816989) (lf 3244363)) (node (lf 103914654638235) (lf 680003) (lf 136904835915977) (lf 3539315)) (node (lf 1368103) (lf 129206375243915) (lf 1666395641519816786) (lf 126454307012636)))) (node (node (node (node (lf 89070240874630) (lf 136350046027806) (lf 89070240874630) (lf 89070240874630)) (lf 12416524455) (lf 44535523139599) (lf 139104664576181)) (node (node (lf 113811198828687) (lf 131953878499386) (lf 113811198828687) (lf 113811198828687)) (lf 63225610002451) (lf 47834326425623) (lf 3195173)) (node (lf 1253401) (lf 32439015923739) (lf 106390194929471084095537184) (lf 3211609)) (node (lf 10805829775) (lf 56630687883271) (lf 129758144512202) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 1876131) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129204361715851) (lf 62127843434569) (lf 13872528070710125068344)) (node (node (lf 5570453523) (lf 128656685744206) (lf 5570453523) (lf 5570453523)) (lf 7852236853) (lf 66526963769431) (lf 3359031)) (node (lf 50031738724379) (lf 4094124061) (lf 1892455) (lf 3162467)) (node (lf 6509830173) (lf 1035945575462789254) (lf 139104127639725) (lf 133050571571216))) (node (node (node (lf 13624254603) (lf 13825851470) (lf 13624254603) (lf 13624254603)) (lf 15906349229) (lf 102157552558725185994768402) (lf 1056889)) (node (node (lf 954862087519248530) (lf 128657491050586) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501828646) (lf 12765570287955625001034) (lf 3178821)) (node (lf 120407060603019) (lf 1433759) (lf 66528037642343) (lf 3178861)) (node (lf 434217) (lf 58829979639883) (lf 13577380161132188794928) (lf 136349643374616))) (node (node (node (lf 43432789811215) (lf 12214599734) (lf 43432789811215) (lf 43432789811215)) (lf 11216124826914660876304) (lf 1089990970819895442) (lf 3383707)) (node (node (lf 87421443301523) (lf 16644874360) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136281) (lf 12839366271999003951132) (lf 3457359)) (node (lf 6936696433977169445004) (lf 696397) (lf 132506789159081) (lf 3309941)) (node (lf 10847144904496058220550) (lf 129207314768011) (lf 134706483716307) (lf 16912711708)))) (node (node (node (node (lf 4764852231) (lf 12214255651) (lf 4764852231) (lf 4764852231)) (lf 11879653513) (lf 12322848423588720623630) (lf 136905641074869)) (node (node (lf 6493974569610265067656) (lf 14362001475) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133603213615283) (lf 12617996333166656798742) (lf 3326245)) (node (lf 101715094462601) (lf 1414163272302936090) (lf 63229100089443) (lf 3539291)) (node (lf 720663361889681550) (lf 118211393167559) (lf 129207784521898) (lf 9663963152))) (node (node (node (lf 110511187370119) (lf 15704809578) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 62128917192781) (lf 136905574121656)) (node (node (lf 10403111059) (lf 16913121358) (lf 10403111059) (lf 10403111059)) (lf 16443154611) (lf 66526963769429) (lf 3522871)) (node (lf 50029859659787) (lf 139100906021045) (lf 1612345848116297766) (lf 3359079)) (node (lf 88521357631641) (lf 7047028807) (lf 132507057627309) (lf 86871619387416))) (node (node (node (lf 11476885643) (lf 1876142) (lf 11476885643) (lf 11476885643)) (lf 97318524510351) (lf 133605092925651) (lf 3162371)) (node (node (lf 30238650343447) (lf 16913219674) (lf 30238650343447) (lf 30238650343447)) (lf 101717107957911) (lf 120410684874907) (lf 3293509)) (node (lf 120409073901723) (lf 4094042145) (lf 66528037642313) (lf 3285391)) (node (lf 1482915) (lf 99739700883462732043010058) (lf 16175169712) (lf 10940022812))) (node (node (node (lf 87420906365067) (lf 131953610063926) (lf 87420906365067) (lf 87420906365067)) (lf 132503030849705) (lf 7852433491) (lf 3162391)) (node (node (lf 100615985504407) (lf 136354877866086) (lf 100615985504407) (lf 100615985504407)) (lf 101717107974297) (lf 6510338079) (lf 3211601)) (node (lf 846763051944411276) (lf 1876169) (lf 9150666052578913616040) (lf 3424633)) (node (lf 127005338427527) (lf 1679437) (lf 134156727763122) (lf 100066161770526))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119857371365406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670247) (lf 7315628109) (lf 66528305913909)) (node (node (lf 96217938927759) (lf 113262180548666) (lf 96217938927759) (lf 96217938927759)) (lf 1466419) (lf 14295916693) (lf 3359007)) (node (node (lf 118208171532435) (lf 16913350762) (lf 118208171532435) (lf 118208171532435)) (lf 136901614280857) (lf 6376054815) (lf 3342675)) (node (lf 18144022421519) (lf 1630279) (lf 1630362445917470794) (lf 3416479))) (node (node (node (lf 13355786375) (lf 13825761358) (lf 13355786375) (lf 13355786375)) (lf 1400875) (lf 113813011087502) (lf 9298276040562678857908)) (node (node (lf 792721505079361672) (lf 16643981379) (lf 792721505079361672) (lf 792721505079361672)) (lf 8929061900174174208146) (lf 14430126230) (lf 3195179)) (node (lf 828750302635278472) (lf 103916399583387) (lf 1053968771944571042) (lf 3318163)) (node (lf 2214846489) (lf 127007083520135) (lf 62129722466349) (lf 113259361976336))) (node (node (node (lf 2885804043) (lf 16643981347) (lf 2885804043) (lf 2885804043)) (lf 7315267629) (lf 50033618231379) (lf 16980541628)) (node (node (lf 14161436819) (lf 128657222615126) (lf 14161436819) (lf 14161436819)) (lf 16443220149) (lf 103971162662587912732344344) (lf 3350935)) (node (lf 85232590957988797898440714) (lf 851282596235411612) (lf 128108608413863) (lf 3260777)) (node (lf 352291) (lf 13490512009) (lf 1974385) (lf 113259898847256))) (node (node (node (lf 112709673787531) (lf 16644423800) (lf 112709673787531) (lf 112709673787531)) (lf 792729753094504590) (lf 133605361377491) (lf 3293443)) (node (node (lf 47832446984211) (lf 16241279072) (lf 47832446984211) (lf 47832446984211)) (lf 828762948696850582) (lf 120410617757850) (lf 3342663)) (node (lf 8043618172539944263818) (lf 1441222253261226016) (lf 136905372803303) (lf 3391859)) (node (lf 1876141) (lf 113813212455051) (lf 64329148555315) (lf 117658213859356)))) (node (node (node (node (lf 1204363) (lf 128653464518686) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 129756131049612) (lf 136905641320661)) (node (node (lf 113811198697611) (lf 15369453626) (lf 113811198697611) (lf 113811198697611)) (lf 63225878454323) (lf 48934106587207) (lf 3490079)) (node (node (lf 118209782145159) (lf 136355683172466) (lf 118209782145159) (lf 118209782145159)) (lf 33539064487979) (lf 53332555735073) (lf 3473751)) (node (lf 10551960966121102950414) (lf 56630687948871) (lf 130307900334283) (lf 3441023))) (node (node (node (lf 11208417415) (lf 14631067738) (lf 11208417415) (lf 11208417415)) (lf 10994736873683535806474) (lf 53331750412365) (lf 66527500640313)) (node (node (lf 5570224147) (lf 13825212494) (lf 5570224147) (lf 5570224147)) (lf 7852171315) (lf 53332287348821) (lf 3211569)) (node (lf 17044376608779) (lf 1548349) (lf 1908965) (lf 3490145)) (node (lf 6509830175) (lf 127008023044231) (lf 132507057873101) (lf 126453501706256))) (node (node (node (lf 5033517067) (lf 12215238710) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 50033618214931) (lf 25636634718)) (node (node (lf 117108525670547) (lf 16913186902) (lf 117108525670547) (lf 117108525670547)) (lf 31339772796951) (lf 51133398278171) (lf 3506497)) (node (lf 102814874558611) (lf 1532063) (lf 127558852591782) (lf 3457387)) (node (lf 1400995) (lf 50033081294923) (lf 62129454063665) (lf 126454038577176))) (node (node (node (lf 1171471) (lf 113261912113206) (lf 1171471) (lf 1171471)) (lf 3288670225) (lf 1089990970954121427) (lf 3482023)) (node (node (lf 47832446984199) (lf 15705350250) (lf 47832446984199) (lf 47832446984199)) (lf 3825655833) (lf 53332555767837) (lf 3342667)) (node (lf 86322065875085) (lf 811075) (lf 136904835915945) (lf 3178869)) (node (lf 56628540153895) (lf 129207314800843) (lf 1666395641519816754) (lf 128653330300956)))) (node (node (node (node (lf 1105927) (lf 16912728094) (lf 1105927) (lf 1105927)) (lf 11342766217) (lf 44535523106831) (lf 134706483601589)) (node (node (lf 6420178585566483398790) (lf 133053390143546) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 63225878437907) (lf 12617996333166656897094) (lf 3227941)) (node (lf 31338296188951) (lf 11584825526706189451290) (lf 106390194929471084095471648) (lf 3359067)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 129758144512170) (lf 83572547584016))) (node (node (node (lf 84122371432583) (lf 15435874339) (lf 84122371432583) (lf 84122371432583)) (lf 129205167022219) (lf 62128917192783) (lf 13872528070709319761976)) (node (node (lf 10134659219) (lf 131955220676686) (lf 10134659219) (lf 10134659219)) (lf 93091568025198314593337364) (lf 53332287348761) (lf 3408183)) (node (lf 32437673615379) (lf 4094074909) (lf 57731273482311) (lf 3260771)) (node (lf 2214797329) (lf 1646665) (lf 130307900154029) (lf 136349106503696))) (node (node (node (lf 10403045515) (lf 14362722390) (lf 10403045515) (lf 10403045515)) (lf 15906218125) (lf 102158438002440724053245970) (lf 8657969249)) (node (node (lf 1237015) (lf 131956025983066) (lf 1237015) (lf 1237015)) (lf 1396146674501828630) (lf 12765570287955625000986) (lf 3195205)) (node (lf 120409073885339) (lf 102266796621982) (lf 62129454243913) (lf 3244397)) (node (lf 434221) (lf 50033081278475) (lf 13577380161131920359472) (lf 16912678936))) (node (node (node (lf 43432789794827) (lf 15369420854) (lf 43432789794827) (lf 43432789794827)) (lf 97318524526737) (lf 1744981) (lf 3211535)) (node (node (lf 100615582834835) (lf 2064613) (lf 100615582834835) (lf 100615582834835)) (lf 8120639541) (lf 6510338139) (lf 3490127)) (node (lf 720662262378037388) (lf 1459212463857270850) (lf 136904835670185) (lf 3342709)) (node (lf 127005338443943) (lf 981897982156300426) (lf 134706483585203) (lf 10603487262)))) (node (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 15637815465) (lf 12322848423588720590862) (lf 139104664330421)) (node (node (lf 720655664502898824) (lf 14630469699) (lf 720655664502898824) (lf 720655664502898824)) (lf 133602810945683) (lf 12617996332616565440534) (lf 3162407)) (node (lf 6789122479188201341064) (lf 1414162721943142426) (lf 13060772241828601151522) (lf 3178845)) (node (lf 1318945) (lf 127007486189767) (lf 1941613) (lf 10939924496))) (node (node (node (lf 92919001391241) (lf 16107044899) (lf 92919001391241) (lf 92919001391241)) (lf 3288703019) (lf 62128917192777) (lf 16712106168)) (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (lf 12685090997) (lf 53332287332377) (lf 3359035)) (node (lf 50031738740763) (lf 139100906021037) (lf 1612345848116068390) (lf 3424615)) (node (lf 88521357631633) (lf 5973352521) (lf 139104127393965) (lf 10939990040))) (node (node (node (lf 13624369291) (lf 15436464230) (lf 13624369291) (lf 13624369291)) (lf 11879702695) (lf 118211795902611) (lf 3187075)) (node (node (lf 47830836387863) (lf 1876064) (lf 47830836387863) (lf 47830836387863)) (lf 12416639143) (lf 14698561738) (lf 3342661)) (node (lf 120409073868947) (lf 3825606689) (lf 66528037642281) (lf 3375473)) (node (lf 1417385) (lf 99740291179273090748661770) (lf 16175136944) (lf 11678220316))) (node (node (node (lf 113809185431691) (lf 133053121708086) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849681) (lf 6241853525) (lf 3211543)) (node (node (lf 118208171548823) (lf 16913317990) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297269) (lf 6376087639) (lf 3244369)) (node (lf 846764701413179532) (lf 1745101) (lf 1925227) (lf 3449251)) (node (lf 127005875298439) (lf 5436448843) (lf 133605831098546) (lf 102265185058846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8248ac4670945 0x91c2d4491784e6 0x106a48cc5d10bae 0x14f248dc43709f6) (w 0x128a48ec1c50396 0x245c2eb491f870e 0x248e3c5873c9243 0x1b24343c78b0d0d)) (q (w 0x23842aa88e8924b 0x24a63c586c8924f 0x242c47284c50fa1 0x24b609f818a9257) (w 0x205444c84f7035e 0x19cc368492f91b6 0x24c63bf877c8da3 0x24d631989338d96))) (q (q (w 0x152249bc13f1119 0x1dfc39549398a4a 0x14623bec5190efa 0x18c249dc1af09fa) (w 0x4fc448493d8aaa 0x1a1c394493f91a6 0x250e3c9864e9283 0x251e34789458ce2)) (q (w 0x1e243274949831e 0x252e3bd86758cea 0x193c394878b0f11 0x1dea4a7c519129b) (w 0x24f429d89519246 0x1e2c35f49538aaa 0x2044220879a8d7f 0x1b74393869a92ab)))) (q (q (q (w 0x18d24abc37703b2 0x19bc3a049599296 0x24f24aec54112b7 0xfbc26f495f9296) (w 0x258e10c857c92c3 0x1d7a4b2c0290855 0xf9c1c249678f16 0x1a46339869092d3)) (q (w 0x16a436c87790ead 0x19cc3ca496b86ee 0x3b4496496d8c9e 0x1fc24b7c4f9035e) (w 0xcd43f44971866a 0x40c255497386c6 0x25de09f818c92eb 0x15544904979835e))) (q (q (w 0x13dc27e88069243 0x2344281880892f7 0x6ac3d6497b92f6 0x12d44a7497d835e) (w 0x25fe444888d1132 0x14644c0c62f0bad 0x1b24394875f06ce 0x74415180149307)) (q (w 0x261e17882d4930b 0x26261e285470af5 0x1cf62e889670e79 0x259e0d480dd031d) (w 0x19124c5c2b90549 0x1b224c6c24d049e 0x16b42ec498f8d7e 0x264e30685fc9323))))) (q (q (q (q (w 0x1cba4cac82b0029 0x1b3e36789978e62 0x1bda4ccc7630de9 0x19b435c46f78e62) (w 0x1ae627f88068cdb 0x266e0a881550029 0x1b0238bc78b0e2d 0x196c475499d8f0e)) (q (w 0x208c4cd888a933f 0x20be41780149337 0x266c0ab814f02a6 0x266e426801482a7) (w 0x524d0c8330029 0xea421248239046 0x26963c7864e9347 0x138a4b6c96d0d79))) (q (q (w 0x141446049a787c6 0x25442d49a989f6 0x25442b49ab915e 0x26ae4d584f91156) (w 0x5960b3800f02c9 0x59e40185071155 0x59c28485051009 0xe1441a801482cf)) (q (w 0x1ad63c586b4906b 0xc6a4d6c9330c69 0x19c435d49af850e 0x190a4d8c68f05b2) (w 0x1c324d9c5310a66 0x26d6345870d8efe 0x1e2c38449b7893a 0x1a2a4ddc77b1373)))) (q (q (q (w 0x207c00a49bd8cda 0x21c417888cc903f 0x21c425a8880937f 0x26e439449c190ea) (w 0x19c6338868e9387 0x1a3e43a82f111d1 0x20ae461882b03d5 0x7aa4e2c6d506ed)) (q (w 0x1a72426c8f7109a 0x1382335c1d90cd6 0x183431f469d8182 0x141c27c880891ef) (w 0x2726250842c938f 0x272e44684f91111 0x17ea4e6c469094d 0x14942cb49cf8c1a))) (q (q (w 0x1bc63c586f093a3 0x1e1c38c49d38e52 0x27561ce842a8e33 0x1a324ebc60d0c75) (w 0x195c474468d9332 0x16e42ee49d98ca2 0x196c32a88e893b7 0x277e2b5854e93bb)) (q (w 0x16c04b49e183ee 0x20124f1c42b084a 0x140c45f46b98d72 0x137a35cc6b90a0e) (w 0xcd43fa49e587e2 0xd94494878893cf 0x155429f49298c9e 0x27ae40d801493d3)))))) (q (q (q (q (q (w 0x2012413c8270029 0x271e4e388c109fa 0x204c4f6c51d101d 0x27c628e88e293df) (w 0x20ce41984fd0ff1 0x27ce29685330bf1 0xf9411885b70b31 0x27d622f84a68b33)) (q (w 0x27de10982190bbd 0x242a3c9c7310f25 0x27664ec88e50ca6 0x27e629785330c79) (w 0x219a4fdc66f0ec1 0xf2a4fec857096a 0x9542cd49ff8ad2 0xeb42154a01849a))) (q (q (w 0x281622284e69407 0x10aa3b4c77f0ed1 0x86c1424a078756 0x1d9c3c386b6850b) (w 0x282e11083ca9413 0x52506c77b0c6d 0xc6a507c10b020e 0x1972508c363131e)) (q (w 0x1c3498a138f06 0x180c31a4a1583b2 0x1d9e3c38766942f 0x1a50cc2f11209) (w 0x10aa32ec65f0cba 0x5644d0465f8062 0x287619783629437 0x287e17782f10fa9)))) (q (q (q (w 0x1b0a510c2f1109d 0x14b429446738ce6 0x17c2ce452983a6 0x14e416a46c380ba) (w 0x16402d859c9447 0x289e1788366944b 0x165a506c5551419 0x19bc3664a298b5a)) (q (w 0x13ec27e88028cdf 0x22bc28488088d9b 0x180432146cd8d9a 0x193419a8a109457) (w 0x19be33787608c9b 0x2846300832f0c8d 0x1932516c5ad0c85 0xa4c2f9464d8526))) (q (q (w 0x20ce4198014945f 0x28aa518c0f90949 0x191a515c5ed0b3e 0x1d8c3a74a338c02) (w 0x192416386428e9f 0x28de149831a946b 0x1d3251cc59f0c85 0x14742c6474d8f0e)) (q (w 0x28f62cf86489477 0x1c0251fc2690bbd 0x290636a87018f06 0x1ba2521c5530a75) (w 0x2544f546e98f06 0xfbc27340918122 0x291e30c8646948b 0x18ea524c91710c5))))) (q (q (q (q (w 0x26e43af4a4b8aa6 0x293e1ce84aa949b 0x1cfa528c46709cd 0xea42164a538efe) (w 0x295e02b842894ab 0x129a52cc39d0849 0x87c2bd4a5b817a 0x12b22bdc5d90bba)) (q (w 0xb0c3124a5d8756 0x161a52fc63b0c82 0x180431d4a2b9456 0x1902531c55314c3) (w 0xc2a532c2e90aa6 0x8842bc430b8572 0x162a533c63b0c7e 0x1efc00a4a698e9e))) (q (q (w 0x1c50986d48f7f 0xa4450a46d586ee 0x14cc52f4a138512 0x9a42f04a6b8c76) (w 0x29b619786488bc3 0x2162537c6730635 0x1f02538c85709fe 0x149a539c84f05de)) (q (w 0x110428c45278a5a 0x1d96398876494eb 0x138a53bc467094d 0x11842704a7987d2) (w 0x18ec110863e94f7 0x29fe323886894fb 0x102412a858f0b85 0x2a0632386430bf2)))) (q (q (q (w 0x62a541c46709bd 0x1452542c50701be 0x1c643c64a87929a 0x2a2e32784d51513) (w 0x2a361e783d70da9 0xfe2547c5250bf1 0x2a4627084df00be 0x2a4e16b89bd031d)) (q (w 0x190c15f825503d5 0xd8a54ac63f14fa 0x17ca4d6c655135a 0x122a54bc58d062a) (w 0x18043184a998942 0x2a6e2a485f90aa6 0x10dc20e89d30a25 0x2a762b385de93a7))) (q (q (w 0x2a7e24e89c30a31 0x2a8622784470da9 0x1d8c3c8c7910c9d 0x177a3a0c7411547) (w 0x18dc1348aa58aa6 0x1362553c2fb06ce 0x1c6a554c3d50266 0x250428c4945928a)) (q (w 0x1d421c818d1283 0x2ab6098818a9557 0x1554262877d0c6d 0xe1422d83f68efb) (w 0x2ac61d484ac955f 0x193a52bc05f14ad 0x1b1c377478d8f1a 0x2ace00383df0cd2))))))) (q (q (q (q (q (q (w 0xf9455ac5b30b29 0x1cbe3b2872e956f 0x155e2ab843f0ba1 0xb5a3b2c2870bf9) (w 0x6ec3d0496d92da 0x108455186f49573 0xb5c30087648deb 0x251c0c547658c6a)) (q (w 0x2aee4de82d69547 0x252255ec5ad10d1 0x16c40f54abf80ea 0x29f453382b91583) (w 0x2af44314ac38c7e 0x62a563c651158b 0x10dc2e849419282 0x3b44db818a9593))) (q (q (w 0x2b2e0da87de936f 0x1462566c56b0a95 0x6a43e04acf8866 0x193c3c9871095a3) (w 0x24b2569c49d0f27 0x1fec4288ad5928e 0x2b661a087de95af 0x29fc56dc4ed10d2)) (q (w 0x1f0406b812294ff 0x2b7e3c3878c95bb 0x1fea570c61310d1 0x1b7c1bb4ae3835e) (w 0x2b9609187c08dbf 0x2b32573c117033e 0x2b360f585c503f6 0x1fec28181a915ad)))) (q (q (q (w 0x4343e0834b10b6 0x6a625380d7020a 0x218c2aa87410a75 0x2b5e08287c08e83) (w 0xa7453e8ac114cd 0x2b044c5863e9583 0x183c2fe84a7017e 0x14ec4a886369583)) (q (w 0x254642f88630aaa 0x128c1c38abd1442 0x2a4c037842895d3 0x1fec4278a21035e) (w 0x2ba426287c101fe 0x146c27b84a701ae 0x2b842fe82870bf2 0x206c42e8ac110ce))) (q (q (w 0x14ea0d4c8590352 0x6a442d473d8e7a 0x6a41da84248353 0x292e525853a8353) (w 0x17f2560c85d14cd 0x217440d860f1586 0x155421b873c95d3 0x1c4639887108e7b)) (q (w 0x2b12575c0ed15a5 0x2b842fc851b0e7a 0x261239ec59f071e 0x1cf442b4237846e) (w 0x1d0442f473d90ce 0x2ba439e885a8e83 0x6a442a83b30946 0x19cc3ca41a990be))))) (q (q (q (q (w 0x6a239ec64f063e 0x2b842fc41a989be 0x218a574c58f158b 0xd3c3fd4aed92be) (w 0x6a657481a895df 0x2bc63bd8a210c6d 0x129a35ec6d30d79 0x1092369c4a30062)) (q (w 0xb42124af3870e 0x25342894af58852 0x1e5409f8a6e95ef 0xa941a9864f0ff6) (w 0xcbc19082bb10a2 0x2c143881b0c8e 0x29c40d486130bfa 0x21640d488690da6))) (q (q (w 0x2bc20d4cae909be 0xcac11c43218f16 0x6a42928ac494df 0x17f42928ac28353) (w 0x2b1c433860f0bf2 0x6a642e881b0352 0x29c636983b30945 0x2b0e3d080890ff5)) (q (w 0x2b162128af50769 0x21a2574c08915c5 0x2be61c28af18b66 0x8e20d4c85d0352) (w 0x1e2257dc059046e 0x29ba190c64f0642 0xc143e04a6f80ba 0xe142428a6695fb)))) (q (q (q (w 0x2bfe0d4885d15e2 0xe3c2e88a4d092d 0x2b9a526c657086e 0x126c28c82e901ae) (w 0x1e04387872d0c6e 0x1cb62e887610ec6 0x27f45268ac510a9 0x2bc41c2845d10ae)) (q (w 0x218c57f88670aaa 0x6a4222859f10ba 0x2af442d84f710be 0x6a42428ac08f03) (w 0x2b9e15986089583 0xe1c291895312a2 0x1c9c21587390eea 0xddc3d086dd010a))) (q (q (w 0x214c21f8441087a 0x218c32b885f1032 0x21541f980150e5a 0x219c4fe8555149a) (w 0x206c43186571582 0x11142cf857f0bc6 0x121c232847709ee 0x10241c2845d10ae)) (q (w 0x2af442f81a910ba 0x62a396c85b0f02 0x118457c478181da 0x6a4396885910ba) (w 0x25463c984968e5b 0x182436e87270ee9 0x155429d495386ee 0x152c10a8640949b)))))) (q (q (q (q (q (w 0x8e42ce4ac18ade 0x15bc0fc854a95e3 0x183454a864695ff 0x2bf657e884e952b) (w 0x16dc2ce8a6f09c5 0x149423083850812 0x1b6636c837694df 0x217454aca9510d1)) (q (w 0x10dc57b4b019036 0x7e411b82a495ef 0x2be642e8af89607 0xcc00a83f30761) (w 0x15f42ce85490a96 0x802582c1df049e 0x15242a5829b075a 0x2c0a583c57d03d6))) (q (q (w 0x14942a4854b075a 0xcc1d841e183c2 0x2c262a48b038a96 0xeb42a84b0b8aa6) (w 0xfcc00a81fb161b 0x2bee57d8428961f 0x78410c8551075a 0x2c1c58785250b3a)) (q (w 0x1c3c24b41e18a4a 0x15443b083870ec6 0x154c2be82190ba2 0x78442a84371612) (w 0x215c4fe85fb160a 0x2be4232845d090a 0x11142cf885d1036 0x218c39685250352)))) (q (q (q (w 0x15420f0c4f71602 0x2c2a3b0c54912c6 0x180400a863115ea 0x29bc27185fb00ba) (w 0x10242ce846d08ce 0x1dec2928461070a 0x13e424b87090f16 0x2164233885713fa)) (q (w 0x6a4222881b03c2 0x2c043b0838710ce 0x78642e872d0a4a 0xc74360cadf0d81) (w 0x7860f0885a8e13 0x16723b1c5670c75 0x149400a83f315f6 0x29be015842a92c7))) (q (q (w 0x258c56fc3ad0aa2 0xfdc57849638a4a 0xec4100855095e3 0xa6c14e8af10012) (w 0x1494584856b03d6 0x16c440d896295e3 0x117424285fb15e2 0x16bc1c2846508c2)) (q (w 0x217440d81e10b62 0x6a639685250352 0x6a45638a9510cd 0x190a0d4c85d1036) (w 0x16421441e18c1a 0x1fea4b1c59b0e5b 0x283c07c8a9595a2 0x299a507c81b002a))))) (q (q (q (q (w 0x137a563c8690c1a 0xe1c2544ad187d2 0x2be61f28ac495e3 0x2b1a57dc037013d) (w 0x4fc26c4ac790ba 0x1cfc48f853a960b 0x146c327878f0efe 0x21741c283e50b2a)) (q (w 0xdda48fc4f70352 0x146c2fc46dd8dba 0x24f429d8b078c02 0x1e2c3bf877b0e7e) (w 0x155432887890f1e 0x17fc15e86268e7f 0x247c42d477f8bf2 0x194439f864e8f13))) (q (q (w 0x1cfe43184f710be 0x1554328878914e1 0x217c4318ac710ce 0x21541c7873e8f13) (w 0x219c42f89fd15f2 0x216c568885710b2 0xe1456888590f12 0x25aa39fcac710ba)) (q (w 0x82c2b24789848e 0x2b0a3c5c53b0a82 0x1f023c7c1af0376 0x247e26284a701f2) (w 0x21a4561c1e10af5 0x1cfe39f885d0352 0x4fc0998ad910a1 0x29065208376958f)))) (q (q (q (w 0x2c3e428834b109d 0x1c6a588c5530bb1 0x2bbc428471b8e62 0x2bbe32d885a8e63) (w 0x1cfa589c0ed05ad 0x2bb442f473f95c2 0x4cc09a873095c3 0x2bb6069848a8e63)) (q (w 0x21a2360c6c10635 0x1cfc0d48b158c86 0x165403083f68e7f 0xbec56b4b178b2e) (w 0x184c3214ad79442 0x2c6e4a685169633 0x2a263278a8909ad 0x8e258ec38f1235))) (q (q (w 0x18c258fc325049a 0x219c58489fd0aa6 0x2c8e1d484a29643 0x18458f864910d1) (w 0x274429285ff0b2a 0x1cfe40d81a90e7e 0x63240dc5670bb1 0xc744284b1f80ea)) (q (w 0x149e0e98526964b 0x802153c1d1054d 0x14cc3114201839a 0x189629986248c47) (w 0x8e2295c1d30a55 0x73c11d4239839e 0x80e0e682028477 0x18824c4c52f1311)))))))) (q (q (q (q (q (q (q (w 0x74415246218a66 0x189e2998626854b 0x15e22e1c5310b85 0x14bc2be45798a5e) (w 0x171629885c48afb 0x262a2e0c5310b81 0x234048498b83a2 0x2460e3822e811b)) (q (w 0x24ea117c6511279 0xda41cd493b8cb6 0xf861b583e08737 0xf721efc36b07bd) (w 0x72414c43dd86d6 0x7ce0e281f28533 0x115222cc36d08b1 0xdb422b445586da))) (q (q (w 0x8b60e3822c88af 0xe620fac1c503e9 0xda41cb439986d2 0x14860e58520872f) (w 0x148a28fc1cb0a3d 0x13f44b345238396 0x259e4d589c6927b 0x27fa4d5c0f913e9)) (q (w 0x140c49649f5873e 0x29d632b8a74925b 0x274a4bcc4fd12f1 0xdac55949d38cae) (w 0x2a7e27c8a9e9567 0x2aaa546c36b1519 0xdb45504aab8a12 0x250627e89409543)))) (q (q (q (w 0x260a3bec6530ef9 0x3456649838caa 0x199e3338006959b 0x1a334c669000d) (w 0x198c00346618cc2 0x1e33280068cc7 0x762332c69303b1 0x1a5c0ec46938d2a)) (q (w 0x1a5e34c81d88d2b 0xada0ecc69b03b1 0x1b5c1bb42b78d66 0xdde36d83768d33) (w 0xada327c7950c9d 0x1e0c39a42b78f0e 0x1ace3c186e08d37 0x1a7a33ec7830cf9))) (q (q (w 0x1e0c352469f8f06 0x1a9e3c286a68d4b 0x198236bc7850dd5 0x1e1434946618f0a) (w 0x1a663c286988d27 0x198a36dc7790ee1 0x1de434a46638ef2 0x1b663bc86d88d2b)) (q (w 0x1d1a370c75d0e6d 0x1d7400346eb8eba 0x1a5e3ae8696800f 0x1a121bbc75d06ed) (w 0x1c9c37246858e4e 0x1c1639387048dcb 0x1b72333c7270ccd 0x1b1c33d46dd8e4e))))) (q (q (q (q (w 0x1ab636386ac8cf7 0x52334c6c70cd1 0x77400a41cd839a 0x74e0e9801483bb) (w 0x520e7c1cf0029 0x76c00a41d183a2 0x1b1e3fc801483b7 0x52393c8390029)) (q (w 0x210400a4735908a 0x1d1e3ee80148e6f 0x523aec8490029 0x1e7c00a4771907a) (w 0x3600681ea802b 0x7aa008c01103d5 0xdbc29040138026 0x147e1b7851e83d7))) (q (q (w 0x14aa290c36f0a45 0x8644c445238a5a 0x1de64d489668a57 0x1e023c1c45b09bd) (w 0x13ec4e947818a0e 0x1e1e32889208f0b 0x2baa3cac1ad1555 0x14c4566479f8a0e)) (q (w 0x1fe64e5897e8fbb 0x20e625c84b10db9 0x1644f5483d892e 0xebc23848418852) (w 0x262a422c0c703a2 0x149c2fc42dd85ba 0x24861ac86329093 0x259e008800d03a1)))) (q (q (q (w 0x17ea4bfc33506c5 0x190a4c4c471018e 0x9a41b249a98b72 0x274e2dc857a9397) (w 0x2aae2ac855b12ad 0x162a566c6750d91 0xd4c3fd43138626 0x2c9e1a9884e95d7)) (q (w 0xf9c4f54b298ff6 0x2cb61f584e29657 0x26ee31a89bb0935 0x2cbe19a81310635) (w 0x2cc62fd84850bfd 0x19d43af82730ba9 0x2cd60c687fa9667 0x10ac212805b07f5))) (q (q (w 0x19740a0822c966f 0x101c36e89c50d56 0x11c1c883890486 0x161c2c684d509b6) (w 0x1d3c38d841d0836 0x214c3c889431332 0x170a59cc3d51032 0x2cf63238b3b84aa)) (q (w 0x3943344b3f8c86 0x1d825a0c18f01d6 0xe2436a4b43870e 0x146c2c34b458722) (w 0x2d265668366968f 0x18da585c51b1615 0x9a42a983671266 0x1c1a499c5dd0bb2)))))) (q (q (q (q (q (w 0x344f54b4b8cd2 0x27aa5a6c0110026 0x27aa5a7c109021e 0x2d4e2568b51875e) (w 0x4ac5aac44509c1 0x2d662298a8c96af 0x2d6e28084d709b2 0x26ea5aec6d106c5)) (q (w 0x2a8c3fd49bb81c2 0x2d86566836296bf 0x16c00483b50855 0x1ce41c3883c96c7) (w 0x17b428d851f0ec2 0x1e344a187670e22 0x12240bc483d8a6a 0x2b1c09986470fbe))) (q (q (w 0x12143234b658256 0x2da60c587fa96cf 0x2dae2ce824f0b89 0xbec5724b6d8b2a) (w 0x217a572c2e915ae 0x35c2554b6f8ec2 0x107402284da96e3 0x26ee17a89ba96e7)) (q (w 0x146c5bac6010bd9 0x2de636e874896ef 0x18c25bdc6690e95 0x2c5a585c5ed1616) (w 0x1b743ac4b7d8b5a 0x1a4c3a2856096ff 0x2e0e02d89ea9703 0x129c36980bd13d5)))) (q (q (q (w 0x137c270805f170b 0x4825c4c45b170f 0xa4c01b884f0202 0x55c0aa885113d6) (w 0xe1c1c78b6e82af 0x2bd44f54b6f90ba 0x27aa5c5c4dd14ae 0x2d325c6c15b02b2)) (q (w 0x190c32385b5057e 0x217430c8a7d0c7e 0x19a43738398971f 0x2e4e30c8b3e9723) (w 0x2bf25cac12b09c5 0x18643214afd8f02 0x2e661e684de972f 0x1bdc24f841b088a))) (q (q (w 0x2e6e4d289430e1a 0x8e25b6c3ef16d9 0x159c5844327864e 0x2e7e22284a6973b) (w 0xba45d0c6010c7d 0xd9c33785d69747 0x2e963008b148cdf 0x188a5d3c2c70c91)) (q (w 0x24c45854ba9858e 0x2c2e57089a50ed2 0x19225d5c3d51515 0x2cea5d4c6431752) (w 0x184c58a86470352 0x219459dc85d070a 0xe440238aa0975b 0x2ce42c6891b083a))))) (q (q (q (q (w 0x1d3421b881907aa 0x2ce64a186f70f1a 0x2ce443085251641 0x13a436e873903d6) (w 0x265c31885130aba 0x215c4d289431262 0x10dc432886710a6 0xe6a5d7c53510aa)) (q (w 0x157400e86990dc6 0x1bdc318891b083a 0x10dc4d289431262 0xff4431885309d2) (w 0x12344338ae10a6a 0x115a5d8c85907aa 0x1b9c383839b06e6 0x7402280b30cd2))) (q (q (w 0x1c5c48d84d509b2 0x144c3c287290de2 0x206442983d51762 0x21645d68863086e) (w 0x12344338ae10a6a 0x1d841f68b508f0b 0x1cfc292846b0b2a 0x2ebc3c288610352)) (q (w 0x2194433885d15c2 0x21645d683fd10c6 0x1bc20e478590aa 0x9a452483d50146) (w 0x10342d985d510c2 0x1bdc3af8b150b3e 0x218c21b89430cea 0x2ebe22284a296a3)))) (q (q (q (w 0x2d425d8c4d5070e 0x21545d687850c02 0x16e42ec478590b2 0x7ac1c6849696a3) (w 0x76434d84450dba 0x146c17b86650bf2 0x21442c585870452 0x13ac58a8a7f0b3e)) (q (w 0x2eb6432881910a6 0x1d1429385350ac1 0x10bc22286990bf2 0x2eb428984d50782) (w 0x2d441c284770c26 0x265c31885530422 0x1c3449887190e9a 0x26943c6894312b2))) (q (q (w 0x214c42e886107aa 0x171c432885910aa 0xd1411c8596975b 0x19243ef85f515b6) (w 0x2a2a5d9c4ed162a 0x14942bd4a8b879a 0x2a2a5dac1a910ba 0x2c5c2ca83ed1766)) (q (w 0x6a439f8445176a 0x219442c8867175a 0x5045a24bad90ae 0xa1c222831b092e) (w 0x8ac28d8b310bf2 0xcbc2c58587070a 0x191c2cf85b910a2 0x13ac2418b1514fe))))))) (q (q (q (q (q (q (w 0x180440c885310ba 0x90c2d54bb587aa 0x2ee62c68bb78b0e 0x17e436c851b0eae) (w 0x11142238433085e 0x265c5da84d50a26 0x19cc38687190e9a 0x193c4d2878d1286)) (q (w 0x171c434885307aa 0x28b44304bb58c02 0x215c5d68601176a 0x2194434885910aa) (w 0x2eee2cf8b46975b 0x184c22e8b150bf2 0x154c42e8b51070a 0x1e34498874d0c62))) (q (q (w 0x2d325dec3d5134a 0x15ac2ec4b4d90ba 0x192430a8345169a 0x13b43ef85b9162a) (w 0x6e417d8b5c977f 0x34c2c387c10ea6 0x122c2cf832f0a36 0x117458a86470bf2)) (q (w 0x1f7c5df83850c26 0x2d323a9c85d09da 0x17642ee856b04a2 0x290422b4b5d8c8a) (w 0x2cc219842f1483 0x265c26a84d90a26 0x167c2c387510e36 0x2ef65de88649783)))) (q (q (q (w 0x2ecc2fa83ed0b29 0x17d45164bb3962a 0x2f0c54585949787 0x111422e83851766) (w 0x2ef443081a90e7e 0x2a2e432886710ba 0xf5422e87531091 0x28b42dc8861070a)) (q (w 0x2d72424c85d162a 0xf545e086450576 0x17f4430851b0a4e 0x11dc22e873f0bf2) (w 0x180442489a9070a 0x1e145d6848d1516 0x2154433885310ba 0x1e16432886910b2))) (q (q (w 0x2dba424cadb0c91 0x125c1c7885f0a4a 0x2c2a545c73f088a 0x2ac3344adb974a) (w 0x162c26d804b1617 0x2dcc3344b5d87aa 0x147c2f980ad151a 0x1ce456d859f16ba)) (q (w 0x13ac27486dd0dbe 0x144c1c783890722 0x1bdc4cb84970936 0x1c343b487190e9a) (w 0x10dc4d2878d1286 0x215440c885310c6 0x1b7a56dc857089a 0xe241c884eb16ba))))) (q (q (q (q (w 0x1d3424b849b09aa 0x26943c6870d0e32 0xe14430847707aa 0x21742cf85b90b5a) (w 0x126a5b7c81910a6 0x1c3417482fb15ba 0x2e9424489a512b2 0x2dbc2f18b151752)) (q (w 0x216c42a8867089a 0x1354209851295bb 0x1c3438c8997092e 0x2dbe4d2878d1286) (w 0x216c42b8add15b5 0x741cd4adb90ce 0x10dc20e891b15bb 0xcbc11f831c96e7))) (q (q (w 0x29fc32381d910a2 0x2eb640c86010c0a 0x147c5d684cd0bd9 0x1ce45b983d509a2) (w 0x157434c86dd0dc6 0x17442ea85550abe 0x10dc27484eb10a6 0x26943b4864f0ce6)) (q (w 0x19d43af89430dee 0x12245728958975b 0x2ef658a8ba9174a 0x219c2f18bad0b3e) (w 0x7b42a54bc1891a 0xa4c31b89870aa6 0xd3c4278a2110a2 0x1b525e2c7fb06a6)))) (q (q (q (w 0x10cc0238bc780f2 0x15241c3841b0842 0x114c2f286310aa6 0x217c5e28b6509b6) (w 0x161c2c583850a3a 0x214c42e859f0b72 0x15fc29183d51032 0x178c5de4bc98bc6)) (q (w 0x2f244304bbd90ce 0x1d3437b8bbd0b5a 0x250c35e89310e32 0x219c32789a50f1a) (w 0x2f0443184e909d6 0x2ef656d885510b6 0x18c45e0c2110ac1 0x24c428e85e512b2))) (q (q (w 0x1d5c5dc8bc9934a 0x112c34c86d90e8a 0x1e343a683d51756 0x150c56b84aa9797) (w 0x6bc2a98bc50c6e 0x21842d685d90af6 0x144c219842f1796 0x2a1c35e8931132e)) (q (w 0x217432789a51286 0x2bdc431886910a6 0xa4c4274bc590ce 0x2f125e6c35310a2) (w 0x215442d8adb177a 0x14742c34adb90d2 0x167c2d6886107aa 0x2f162268b6e977b)))))) (q (q (q (q (q (w 0x216442d8adb0f09 0xcbc57283628f0b 0x2c545d486490912 0x147456e448990ce) (w 0xf542c3841d0836 0x2eb443185ad10c2 0x1d3437b84890b3e 0x193c3c689430da2)) (q (w 0x1a6437188670bc6 0x214c275850d0a16 0x12f425a84c113fa 0x19a43734adb90ce) (w 0x114c0258bad803a 0x136448d841d16e6 0x1c641ea8bab0b16 0x250c37b878d0e9a))) (q (q (w 0x1145d64bcf886e 0x246c20e8b7308a6 0x2eb621b84d509b2 0x6425e8c0ff094d) (w 0x1fec03c841f0042 0x114c2698a8d17a2 0x1ce428f85ed088a 0x2f3c5d683cf0dba)) (q (w 0x214c2e8862b0aaa 0x12f425a84c11032 0x193c34884c50f82 0x1e3438c89a50ed2) (w 0x19d43af89430dee 0x1bc0ce4bcf886e 0xe1c26b841f0256 0x3fc5e884ab088a)))) (q (q (q (w 0x145c5e9c1af0ff6 0x1c6426287c1086e 0x250c4cb86f70f1a 0x2f445b287fa97ab) (w 0xf545d584d9088a 0x16e42d6838510c2 0xb243224bd790ba 0xd941b3832f15ca)) (q (w 0x9a41418281169a 0x145c21c85dd0f42 0x2b962888bd28593 0x2f544318bd70592) (w 0x1b4426287c110aa 0x1bdc3c687190c9e 0x19225e9c943132e 0x146c2f94bd5958e))) (q (q (w 0x215456d8bd297af 0x2f4e43389fd10b2 0x6165e881850ff5 0x111426c841d0a2e) (w 0x2eac38c86f7132e 0x2f661ea878d1286 0x13143e081a910c2 0x2b9428b4bdb886e)) (q (w 0x250c38c86f7132e 0xf3426a4ae58f1a 0x1494222859517bb 0x10dc5724bdf8e7e) (w 0x2f8626287c110b2 0x1d4438d8b6509b1 0x2f4428d87fb0b0e 0xf54309845d0bf2))))) (q (q (q (q (w 0x6a42dc8861070a 0xb223a8c85d0b3e 0x2b9436889970a22 0x1f043a8864f1286) (w 0x2f844318855098a 0x219c4fe885910aa 0xb264348bd310ca 0x2dcc48d85370ba1)) (q (w 0x1d3437b875f0b0e 0x1d463c689430cea 0x167c0d4886107aa 0x1cfa5b2c4b50982) (w 0x2cee4328b3b1766 0x168c1b182f703b1 0xf5432787510da2 0x2d341028b3b10c2))) (q (q (w 0x192430a832f068a 0x20644318b65162a 0x142c2868865096a 0x1a6437184ed0fbe) (w 0x12f442984eb0dba 0x11745764b3b8982 0x88c0934bb38c26 0xd8c1748b5115ae)) (q (w 0x2c5430a8b4d065e 0x1f7c2dc8649068a 0x2ecc1c28acd09da 0x143427687df1676) (w 0x1f045e988650592 0x21743c289fd098a 0x216442a886710b6 0x19ac3ad42c990d2)))) (q (q (q (w 0x1f7c1a186448f0b 0x2d3431881b50c02 0x176414182810aa6 0x144c21c87a10bba) (w 0x269454389971262 0x1452566c8691286 0x2f7c2bd4b3b8372 0xa045a64b5190ba)) (q (w 0x2f8654b84da97a7 0x107420d86e315b9 0x2f8e260850b0d32 0x2f2a5f2c1b90f81) (w 0x2f2e2898433085e 0x2f8a5f3c1b906c5 0x17b44ac844d099a 0x76428f860505ee))) (q (q (w 0x157413686dd0e72 0x17442ea85550abe 0x1da44a186f7086e 0x13ac3c889fb134a) (w 0x10441644be989d2 0x245c4c14beb8996 0x13143ef87c10386 0x67c28b851909da)) (q (w 0xe8c5d785ec922f 0x1554315885f0a3e 0x1ce42d482470bae 0x214c36c86dd0eae) (w 0x2ec448d4757876e 0x10dc3ab83cf1763 0x2f6443389fd097a 0x26943b4871b0dee))))))))) (q (q (q (q (q (q (q (q (w 0x265c33a891717d6 0x13143e084371286 0x27ec57b89fd179e 0x21a23abc8670f22) (w 0x250c4cb891715b6 0x1d5c43384370cea 0x2ea42cf8be895b7 0x245c5f5837b0bc6)) (q (w 0x10dc33a8943132e 0x206443388690eae 0x81c0ec4bcf90a6 0x8bc29e85d70c0a) (w 0x2dcc2d185550a3a 0x24c452984370ea2 0x1d463c889fb134a 0x126c26d80451615))) (q (q (w 0x107400e8751089a 0x2b6c5e783d51236 0x1a6436e86df0dc6 0xedc3ab84eb09d2) (w 0x1c6c4cb891717d6 0x250c33a86f70e22 0x219c40c8853086e 0x128c06084748ea3)) (q (w 0x2b6e1d187578956 0xde41bd8b170a52 0x27f443482c90b5a 0x218443184110bc6) (w 0x63400c8b5a9617 0x1f7c3fd81331546 0x10e43d081c30382 0x2d6e40c819f0a2e)))) (q (q (q (w 0xe8c5b9c5690a91 0x108403c8668979f 0x128c3fd8387027a 0x1bdc40c885317a2) (w 0x250c38d83d509b2 0x1b7c5d58453088a 0x2d6c5858bd9085e 0x130425e84c50f82)) (q (w 0x1d44265885313fa 0x250c4cb871b0ce2 0x16b45664b0b90ce 0x2f2c4304acd90d2) (w 0x250c4cb8b0b159a 0x1d44431886710a6 0x2c2e5e88ae2959b 0x2f8a5adc1050401))) (q (q (w 0x16b45de886107aa 0x21a427484eb10a6 0x1d44bc4bcb896a 0x6f442887a10ff6) (w 0x21a424488490386 0x14344fe84ed0fbe 0x2f2c43384c50f82 0x19c437b86d10e9a)) (q (w 0x178c4a1864f0f1a 0x1d444318acd10ce 0x70c55387c08913 0x67c28c84390f42) (w 0x217c5e78bcb8592 0x10442d68bbd0a46 0x265c43485e30996 0x2ea25dec8671286))))) (q (q (q (q (w 0x2fae1648be986f6 0x2faa5f6c869033e 0x146421c87a10386 0x2fae434841117da) (w 0x2fac3e081b9154d 0x265c2f184cb177a 0x2182553c8671286 0x214c2cf85ad16ba)) (q (w 0x2fa45e54b5d9032 0xe441c486df16ba 0x215c226849b092e 0x1b44498874d154e) (w 0x1e34388871b132e 0x214c4a1864f134a 0x219c2f184cb0822 0x13b43ef84e909d6))) (q (q (w 0x1d444318acd10d2 0xe8c2a444898912 0x217c553c5250ea3 0x21842e885530aaa) (w 0x10dc3c88bd913f6 0x13143e0859f17b6 0x191456387fa959b 0x11142fa80ff09ae)) (q (w 0xe1c5aec4a30956 0x21a428d85250e82 0x2f64430878d0e32 0xde458b8863086e) (w 0x265c48b88610592 0x10444a1867517b2 0x10dc26287c10996 0x21944fe8863159a)))) (q (q (q (w 0x2c5a566c8670912 0xf544304bbd86f2 0x4e438184569797 0x2f4426c83770ff6) (w 0x2f642228719085e 0x214c1ea8bab0f1a 0x2f6e2928bce97b3 0x1f045ec8abd10c1)) (q (w 0x130425a84bd098a 0x2fae1e285d897d3 0xb241bc8b1716ba 0x2d7643484cb033e) (w 0xa045a686150c85 0x17742ec87a1043e 0x265c5ae85170872 0x10443c689430e32))) (q (q (w 0x1f045ec886110ca 0x130425a84bd098a 0x12244fe8acd17d2 0x12aa566c86910ce) (w 0x6bc3fd8b5d81fe 0x2d465a88beb17b3 0x106a5edcbdb0351 0x25d256ec41d15ba)) (q (w 0x2b3457b4be9875e 0xe142dc886897db 0x10825f7c85d08ee 0x6e429b87c1030a) (w 0x2fbc3188bcf10be 0x10cc2178a4108fa 0x161c28980b30a36 0x1d3437b899709b2)))))) (q (q (q (q (q (w 0x2a1c22289310e32 0x2eac4d2878d1286 0x167c55e886107aa 0x29ca0c2c48d10a6) (w 0x1fec31b8b5106a6 0x219c2ec81af0aa6 0x1e3454389310e32 0x218c0c28865134a)) (q (w 0x219c2448acd17da 0x2af6588863094e7 0x10cc2178a4108fa 0x265c26c85130166) (w 0x1e344a189310e32 0x21841ea8bab134a 0x214c246818514e6 0x218c566848910ce))) (q (q (w 0x14943bf418597da 0x1364022842094e7 0x150400f8a8d0cba 0x271439c8521093a) (w 0x265c289842f0dba 0x1c3452987190dee 0x113c4d2878d1286 0x2c461c78b6f088e)) (q (w 0xdec1db8a7310be 0x21742bf85ad0352 0x1224432881910a6 0x2dbc2228bed10c6) (w 0x2d46566818510ae 0xe4424e80190841 0x10cc2178aa117db 0x13642c585130096)))) (q (q (q (w 0x1c643a686f7132e 0x26943c689430e1a 0x167c5a8886107aa 0x61442b8b6f1032) (w 0x149442f4b51959a 0xde41db8b171622 0x2064429857f0e7e 0x111443284cb0822)) (q (w 0xe3c0f54b1196de 0x11402584210b1a 0x271439c8bed0cba 0x144c219842f0dba) (w 0x1d3437b899709b2 0x1e344a1870d0e32 0x2c4443083d5134a 0x2dbc227844716a2))) (q (q (w 0x2064429818510ae 0x2baa0c2cacd0912 0x24e44304acd835e 0x2f8c1d183d51623) (w 0x17442a9855510be 0x250c3c886f713f6 0x1b8c28584b516ca 0x13ac42984c10d32)) (q (w 0x2d7a5a8c59f09d2 0x111426780af17a2 0x6f407f819c96bf 0x136c09581390ff6) (w 0x1bc023866916be 0x2f8c20d841d0726 0x1c643a686f70b16 0x21841ea878d1286))))) (q (q (q (q (w 0x167c5a888630b5a 0x13b43ef88691032 0x1b7c285850d096a 0x13a427588530982) (w 0x16525a8c4c50f82 0x50414c4b5f8a4a 0x76411f831d0632 0xd8c1b282f705e2)) (q (w 0x81432786d10ce6 0xd141a18851169a 0x2d443248849065e 0x21a427687df1032) (w 0x122443289fd0a1a 0x13041bb86b10dba 0x13a4275885310ce 0x2a9c0d44299830a))) (q (q (w 0x1b8c56e83d510c2 0x17442a9855d0d32 0x217c24688530b3e 0xde45a1891a8d63) (w 0x14942ca8b17079a 0x1ac456e8bcb0822 0x132c433885d10be 0x1b8c4318437091a)) (q (w 0x18da358c8530d32 0x15541178aa795ce 0xedc1bb87730d62 0x265c4fd89170592) (w 0x1e4433a89310dee 0x218c21b89a51286 0x132c433841110a6 0x21940c284e909d6)))) (q (q (q (w 0x17e2358c2990912 0x2f3c3a9491788ba 0x21841ea85870a36 0x1d4e434859f17b6) (w 0xe8c573c1f90a9d 0x25641c2856b1442 0xd0c3008613169a 0x1d4c3248b15068a)) (q (w 0x1f7c42e878d0e9a 0x219c4348bbf09da 0x1ac414c848910ca 0x184c48b4753830a) (w 0x2a9e5538630922f 0x256430482b506c5 0x49a5a8c64f0da2 0xbec3e081c30082))) (q (q (w 0x2d4456bc2e915ae 0x106c21c850f0f42 0xddc3b98aa70a6e 0x161c48b8385076e) (w 0x16e4430852707aa 0x214c42e859f0b5a 0x1f7c27484eb10ca 0x2694498886909da)) (q (w 0x250c37b878d0e9a 0x2b5c3d04b5190be 0x219c0cf81bb0592 0xb242f083648593) (w 0x18044ac86310aa6 0x2d443248b15065e 0x193c4d286d11262 0x219c20886b10ea6))))))) (q (q (q (q (q (q (w 0x21a427687df0996 0xb2614c8489030a 0x178624b84cd1235 0x217c0f58b391621) (w 0x214c36e873910ca 0x1dcc5538553071e 0x17841c3838906ee 0x250c38689310dee)) (q (w 0x13a42758853134a 0xedc5da8b208d63 0x146c0f587390dba 0x16b443083d50b0e) (w 0x13ac20888530b3e 0x217c432886909d2 0xb2442b86b110c6 0x219c24481850532))) (q (q (w 0x1e343a689a51262 0x28845f58ae68ea7 0x2d344ac83850ad6 0xd141a186010c26) (w 0x21743a98649162a 0x21945df84ed0fbe 0x1ac4431885f10d2 0x61414c82c910ae)) (q (w 0x21823a9c8670912 0x2b5e2cf85ad0b16 0x1924424832f1649 0x10cc550804715ae) (w 0x133c5f6841b0842 0x1d3437b8497099a 0x1e344a186730e1a 0x1d4c1c7864f134a)))) (q (q (q (w 0xb2442b86b110c6 0x21a427588671032 0x61614c8489030a 0x153a14cc1050955) (w 0x18542fd42c98746 0x1ac62dc8a908913 0x2b9e20887538b5a 0x125c222885910d2)) (q (w 0x2c461c789a50e1a 0x2c5620284010835 0x219c32186011579 0x12400c8668957b) (w 0x21a2590c41f0836 0x24c45888b25957a 0x27f442b8185134a 0x84430489589623))) (q (q (w 0x1dd4553856103aa 0x24c434c86dd0e8a 0x2d1c2a441d5934a 0x2ce62b483870826) (w 0x11dc23d8385092e 0x171c429885d03aa 0x1d344d2870d10be 0xbe40ec4b478f1a)) (q (w 0xd941b382a90672 0x20641348283169a 0xc642f385888673 0xd9417c8275047e) (w 0x191c197833d10a2 0x18c431b8b4d0c02 0xce42ef85530ad6 0x1b74357872109e6))))) (q (q (q (q (w 0x171c42986990db2 0xe1c2a443398f42 0x11ec1c284970ad2 0x148c19c85e788ee) (w 0x16e44308b470bc6 0x217c42e85bb0b5a 0x1c3432786730da2 0x1e343a689a51262)) (q (w 0x2bc22c43398b3e 0x21a25a3c497093a 0x10bc21c850f0672 0x215c0c288670866) (w 0x2b9a19ccb1113fa 0x7541db838508c2 0x16e42e3885310ba 0x3945944ae790ca))) (q (q (w 0xf643338b2981ce 0x158428d87490b0e 0x841c382110a92 0x125c4ac86310ad2) (w 0x11ec24183850936 0x2174573847706e6 0x217c2e3881910a6 0x1d344d289310e1a)) (q (w 0x21842dc859f0f1a 0x114459045618b5a 0x1b641c48497093a 0x2b9e27987210e4a) (w 0x15842f185230bce 0x216440c885310ba 0x1bdc4d2870d10be 0x14640da85b90b5a)))) (q (q (q (w 0x2a9a2b0c943132e 0x1a6c2a4876f0aa6 0x179e28d885f03d6 0x2d462288b7b1791) (w 0x61c3fd814d0339 0x2d4424d80d716cb 0xe1c03780470bce 0x10745f68ad70b0e)) (q (w 0xdc41ba8401162a 0x21840da87df0ac2 0x216440c88530b5a 0x2694498870d0b8e) (w 0x167c37b878d0e9a 0x250c4cb8519033e 0x1164590870686eb 0x158624b849d015e))) (q (q (w 0x219c19c837510d1 0x2c444fe8857030a 0x10cc1c485608673 0x67c0378b6486eb) (w 0x27f459245e781ae 0xce619c89a51262 0xe142b58beb1271 0xb1c30983e9169a)) (q (w 0x190c4e88b5f049a 0x2c4642e85ad0c92 0x21741c284610e7d 0x18c45e08634964b) (w 0x2d9634c874516a3 0x17525b7c0c113d5 0x2ed62038b7b86be 0x206442981b515ce)))))) (q (q (q (q (q (w 0x6d45734bc1886e 0x2d32573c81910a6 0x191c2da8bc98686 0x153c0fc8601174a) (w 0x126c2f482d7109e 0x1f7c20e83870bce 0x2b9c2788401162a 0x2f044ac86370aa6)) (q (w 0x1c3432786bd10b2 0x27ec37b89a51262 0x250c4cb85190f22 0x1f025e5c869086e) (w 0x35c08b82e9024e 0x154c1e4849b0c6e 0x2a2c54d8549088a 0x21942b08525070e))) (q (q (w 0x1c3440c88531796 0x67c37b89a51262 0x10dc4a189970a32 0x215c4fe833910c6) (w 0x126a08bc18510ce 0x10742c385e70bca 0x13c420384010fbe 0x21645e0895915ce)) (q (w 0x1e343a689a50e1a 0x14643c889fb0dee 0x2a2e21b8943132e 0x2a6e36c872109e5) (w 0x214c573c1b5176a 0x214c0da8a9a976b 0x2f2e22285f89783 0x161c2f3851b0936)))) (q (q (q (w 0x101c20087df083a 0x25643008bc109e2 0x2a2c4328375176a 0x214c42f811710c2) (w 0x1d344d2870d1032 0x1e444fd86f70f1a 0x10dc4a189970a32 0x215c4fe833910c6)) (q (w 0x45e0c2885910ce 0x1d0424b85e50ac1 0x45c29a838f045e 0x614433881910a6) (w 0x1c3421b89fd10ae 0x250c37b89a51262 0x152208bc33910c6 0x138a1bac5ed0a36))) (q (q (w 0x24ec0ff87fb171a 0x10741e6854f1442 0x18c41c385e70aa6 0x125c24d8ae112b2) (w 0x13bc23d84830fbe 0x1bdc4cb8519022e 0x26944a1870d1262 0x27f419c8863086e)) (q (w 0x61442c886710ae 0x17b405a8454822f 0xfd45c243398bde 0x16522b0c4df09c2) (w 0x2ea2545c5af07d2 0x27aa5dac5ad1712 0x137c271846902aa 0x13841f58b849783))))) (q (q (q (q (w 0x1241f04bdb89be 0x27a5f7c41f0836 0x119c5c34bf18816 0xe9401d8034970f) (w 0x1fec5c6810b0102 0x1e842a0818d03da 0x146421c8413082a 0x138c54d812b036a)) (q (w 0x161c30183cd07a2 0x2f3c42f851d0bda 0x111422d8385076e 0x16e443085231522) (w 0x217455e859f0b5a 0x45c433841110a6 0x1da4529864f0d22 0x1e343a689a51262))) (q (q (w 0x21644348943132e 0x2b9a01ac5e3030a 0x214c4ac86310aba 0x1e444fd89a51262) (w 0xee4a189970a32 0x7642aa86e515b9 0x6d454d840104da 0x17442ea855f0aba)) (q (w 0xec3028ba50b3e 0x27ec37b881910a6 0x265c21b85190f22 0x167c5bd403b9286) (w 0xec23b8a171752 0xd443184370a32 0x45c24688670bc6 0x250c4cb89a51262)))) (q (q (q (w 0x614434879113f6 0x21645c38864806b 0x42c0818a948077 0xd401d4a0f941e) (w 0x25d201ac185022e 0xfd41c289eb0746 0x27aa01dc85d07d2 0x15844ba8a1788d2)) (q (w 0x2f3c1c24a9587ea 0x2ed45d485230b72 0x41cd4ae790ba 0x1b8c37683e117de) (w 0x130434c86d917c6 0x2f02000c50b097a 0x2c543ef838712ea 0x11a401d800109e2))) (q (q (w 0x1234429857f0ac2 0x217c5c484c50f82 0x3fc5b4400190b2 0x161439e43e181ae) (w 0x2a8c59082970be6 0x2e340b087fb10a2 0x12ac1c383af13d6 0x1114234812b07c2)) (q (w 0x2f8c1e684df09c6 0x123440c88530dbe 0x142c28684bd0982 0x193c34884c50f82) (w 0x250c37b89a50ed2 0xa3c116416190be 0x8fc2f886a703b2 0x157c37186e5008e)))))))) (q (q (q (q (q (q (q (w 0x2b742c584450c56 0x2a442e885d5083a 0x5841fe84070802 0x2b9c431800110c2) (w 0x104440c885f1712 0x1da428584c1091a 0x1bdc3c6874d134a 0x21a43c889fb1286)) (q (w 0x45c2f18867006a 0x1e22000c18510b2 0x5862e885d7080e 0xc9c27045858aaa) (w 0x165c242824d07ea 0x28b45d486490b2a 0x15fc2c288630b5a 0x14a4434886710a6))) (q (q (w 0xe1c25543278a6a 0x18b450e86468d4f 0x271438083390c02 0x161a316c51d10a6) (w 0x219a372c4070802 0x193c368848d0c5a 0x1b9443089a50ed2 0x419388610a3a)) (q (w 0x1e343c8874d13f6 0x216408b85e310d2 0x143425e84c1030a 0x219443380350a16) (w 0x61442c8117170e 0xd62b58bd28003 0x191c115834110a1 0x2d9436f86010cd2)))) (q (q (q (w 0xdd208bc81910a6 0x11dc30183850ad2 0x217c2c58b29022e 0xe1c1c783910826) (w 0x1f7c22284970936 0x16e443081b51522 0x21a455e859f0b5a 0x265c2898433085e)) (q (w 0x1c343b489310e9a 0x26943c68943150e 0x2164433841110ba 0x2bdc4318857030a) (w 0x19ac3a541178002 0x6bc5758a20864f 0x167c59c437592b2 0x26a43218497070a))) (q (q (w 0x21841ba860108fa 0x217c0ea8b1108ee 0x2a1c432885310ba 0x1e343a689a50e1a) (w 0x265c289842f0866 0x2bdc43188691286 0x179c5cc842083ab 0x127422281b50fbe)) (q (w 0x2a1c0ea838f092e 0x250c37b89a50e1a 0x21644338857022e 0x2d4a08bc001030a) (w 0x13841f580c3141e 0x2b9a0eaca9109be 0x1ac455e44139712 0x14742f684450bcf))))) (q (q (q (q (w 0x18c42a9899110c2 0x2694498876910ce 0x18b62f1841310be 0x1f7c271817102ad) (w 0x161c0da85f3079a 0x191c2cf844508d2 0x1f040cf8abd0bce 0x218428e88610372)) (q (w 0x217c3168601145a 0x24c43b485e30826 0x55e3c6874d134a 0x149a2f3c3a30945) (w 0x28b42fc85fd03aa 0x219423383750c02 0x10e43d0886902ae 0x250c54389970a26))) (q (q (w 0x219c2088af710c6 0x61442c81170002 0x55e2f3873e822f 0x17bc19c80b51695) (w 0x10c31581f10bda 0x27ac427853b0a82 0x128c3698105070e 0x2064429891f094e)) (q (w 0x13143e084bd096a 0xf442d28586816b 0x19a432e86df0cca 0x27ac14a81ef0086) (w 0x12ac0828103109e 0x14ec29e83870726 0x17b42f9862b0c0a 0x214c05a844508d2)))) (q (q (q (w 0x216425e84c11032 0x217c28e84c50f82 0x1da43a6841303ab 0x21844d2878d14a6) (w 0x45c4fe8865176a 0x21a40c2885910ce 0x61442c89fd170e 0x154c3a84375822e)) (q (w 0x167c2d985d1070a 0x167c5d444138b2a 0x146c2f6862b0ba2 0x11a422d803b0826) (w 0x1f0442e8561088a 0x27f44328867098a 0x246c50786a68077 0x167c2ca83cd07ea))) (q (q (w 0x217c29485550ba2 0x21644fe88690076 0x1da44338117030a 0x1e444fd86f7134a) (w 0x44a189970a2e 0xee1ba8863086e 0x128c1c38b991235 0xf345e08aca8ac3)) (q (w 0x2f641c383af1236 0x1f040c2885913fa 0x145c37b8117098a 0x218c21b8943132e) (w 0x754433800106ea 0x27f4432803b10c2 0x294c4338117030a 0x1e343a689a50ed2)))))) (q (q (q (q (q (w 0x7560aa8a508077 0x246c0d283cd0fbe 0x2f4450783870ff6 0xec23384a70946) (w 0x250c37b89970a2e 0x41ba8863086e 0x1f040c2885913fa 0x64338117098a)) (q (w 0x67201dc03f0449 0x1e8407d814d0102 0x6d40dd87c10fbe 0x45e3fd819f0372) (w 0x16720c2c18106ad 0x152a112c4e300ba 0x19221bac551078a 0x1dc36a45a58646))) (q (q (w 0x18b61d784aa8bcf 0x27aa353c6c906cd 0x11ca358c10301f2 0x2b443c4c4e3018a) (w 0xd9250ec37f07d2 0x2af61a987fb0346 0x11c2568c5830631 0x125a573c3f7001e)) (q (w 0xdec56d4aeb871e 0x2c4606b8b9e95b7 0x1384594c4450be1 0x2d4e1e684e29673) (w 0x3c06283f909c5 0x175a239ca9108e6 0x26425bdc43b04e6 0xcfc5a64b898ad2)))) (q (q (q (w 0x256450883629733 0x6000885a9423 0x2dba5cfc66b0eed 0x1074037819d01f6) (w 0x138427183cd07ea 0x6e43ef87c1029a 0x26645b7c19f036a 0x2ed643184370f22)) (q (w 0x2425e0c6010c79 0x12aa34ac6950d52 0x2abc4f583a50216 0x86c32046a987ea) (w 0x186c1288b4d17a7 0x28b42b386490bb6 0x15b45304bd98b5a 0x29e422283850be2))) (q (q (w 0xcd43ef4a6189c2 0x2984095814d0636 0x1e343b4899d171e 0x21444278293134a) (w 0x1fec42e834f06a6 0x272c2ee4a618002 0x272e2d68649065e 0x2f8e5f786e91389)) (q (w 0x2c74259838f0802 0x1aa25f9c47f086e 0x13842718a7908d2 0xcd418d46a990ba) (w 0xd4c428884f0526 0xa5c2f84bf5869e 0x1bb4300866317ef 0x107c5f78a670092))))) (q (q (q (q (w 0x11141c383a51236 0x1b4c27888510956 0x5c3ef815d0216 0x215c3548b8d029a) (w 0x10dc28b851917e6 0x265c36889cb10c6 0x250c32787691332 0x298442f89a50f22)) (q (w 0x104440c885310ba 0x15fc42c87fb10ca 0x2f645da415d8002 0x8e2354c0010ff6) (w 0xfd412681b515b2 0x16b432485950b2e 0x218c21b8b6e94c3 0x14a43c8899914c2))) (q (q (w 0x21643fd815d0d52 0x1aa60da851682bb 0x57642d815d10d1 0xd4c01989f70401) (w 0x2b662b385490a96 0x8025b7cb790ac5 0x26a45484b798066 0x17cc2f784450c02)) (q (w 0x2f361a78bcc976b 0x138c22283cd1455 0x2f345da4a2b89c2 0x217c28e89a50ed2) (w 0x104421b886315b2 0x152256cc00110c2 0x17ba5bcc54b16f2 0x1924300832f15a2)))) (q (q (q (w 0x218c2e8859f0c86 0x21445bc85530ace 0xd3c1a98bcd1582 0x255e1e18956976b) (w 0x1da44ce89fb1769 0x21944d2878d0f22 0x2fd43ef4bb58002 0x1d34515812b029a)) (q (w 0x26943c68769133a 0x2b645da885f0a3a 0x2164430852310ca 0x5743fd885b10d2) (w 0x250c4cb86a882bb 0xe8c25546a9886e 0x190416f8b7895b3 0x17625dac54b1582))) (q (q (w 0x39424f4bf98b5e 0x16bc2ca4bfb88a2 0x2ffe2b8838497fb 0x1124219842f0bcd) (w 0x2fec24b841b0842 0x145a2f3c38f17da 0x107c0c3851917e6 0x26642bf838f1736)) (q (w 0x10dc4a189970f22 0x2fb602e82389737 0x1d425f9c56d0a91 0x11a425147518ada) (w 0xfd41c289eb0746 0x2f1a600c85d07d2 0x179c21084af00ee 0x10bc219838f17f6))))))) (q (q (w 0x2f1e1948bec8bcf 0x2fb61bd857114bd 0x2d32601c1310639 0x2ddc31d4c058436) (w 0xe14247856d176a 0x2dde1e683e90836 0x24ea3c4c78909bd 0x217442b878916ee)) (w 0xb7790ca 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116988373690204239),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(26,72846377854950238275879057),(29,70124486732194071539032209),(70,113810124980367),(72,1342130966025822218),(90,4126125181804858188639876288527372633315688537),(139,8080457604843490779166),(169,707150362641645626),(171,8966176092743297286318),(174,73146432130135151384059934),(176,61147084234341886817446768103182106690),(178,981886983952629915),(179,117661569892447),(194,102266796621855),(212,1094505017351143598),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,8966104026352293486731),(236,1819482839713120290),(237,95117554827398),(238,99515601338502),(240,139104933011692),(245,194621209362531),(249,1324087979945549830),(250,1324114368224616454),(256,819750800968704134),(257,1035927981128999046),(274,1058470171944501387),(278,1342104577746755594),(279,13872496542763753201752),(283,8966176068551625236614),(284,837765199746654346),(285,1053944578930204810),(322,833263249520951440),(332,118210789040281),(338,837769598330101906),(339,1089973376486105234),(347,126034796609696959604080660),(356,1044962121573015718),(366,837771247530205330),(389,833265998635532440),(393,109411771653769707727052827),(400,55012544835930558110089304),(403,1625828055736188962),(412,916177787583101432530488442964),(442,127008761258150),(443,1805989635164799042),(459,12027664488512367419398),(460,12027736546106405347334),(461,12027736550504451858438),(494,12175256455500821782538),(495,12175328513094859710474),(496,708166688654197874973787553818),(521,4103681521335716825136914555683741455059132496),(554,12470404365078758055954),(555,12470512451469814947858),(556,12470512453668838203410),(569,73148646149317541506957516),(580,1139544311555596466),(655,194620672491619),(656,194621209395299),(657,16242262243),(659,15705358563),(660,16242229475),(661,136355079839911),(683,111225898279994892151955529),(688,100953386580115197061242959),(700,1080992019110232232),(701,9150670557827942875336),(702,1117024664621220008),(706,500916914210005345403119168240079400927298),(716,8670987641972487217325),(722,139104060137627),(736,1135039063399415980),(737,1080994218401956012),(738,1135039063399170220),(752,465561775508820312249038583808241466728518),(755,31243321878943209052372314328001025353778372821023),(784,1135043461982863540),(785,1117027414004367540),(786,1135041812513849524),(787,1135043461982617780),(790,127008022642823),(806,284754923200821343185275166746),(807,28992077918),(814,14351864145614343323654),(815,113809588076679),(816,14499438098204019736582),(817,14647012050793696149510),(818,1747425245675192354),(819,14942159955973048975366),(820,15089733908562725388294),(821,1842000837849972770),(822,3449143),(823,38689795660247137419395104),(824,3514655),(825,3547451),(826,27717009502),(829,3350799),(830,3186967),(834,3318043),(835,3383583),(838,2744607),(839,136351656443961),(840,3547423),(841,1769943243812044834),(842,32038452879353364712013834),(843,1805972040831008802),(844,1769960838145835074),(845,3187043),(846,120406859243667),(847,3186983),(850,3186987),(851,1855553418979311648),(852,38689795628729639025369117),(854,3350827),(856,968369587665166474),(857,3187015),(858,3383607),(860,119861130018911),(862,3547447),(863,3383611),(864,4722789854223926706202),(865,129207784136843),(867,711649014735487006),(870,13825720415),(871,2892097),(872,3547457),(873,14430126215),(874,207996898847144967019859886086),(875,3219787),(876,1787975236655317058),(877,3252597),(878,1824004033674281026),(879,1837514832556392514),(880,3285347),(882,1630361895557636173),(884,3187019),(885,3285353),(888,3383631),(890,4722789864670293966862),(891,3514703),(896,3187027),(898,3318099),(900,4722789854223926640666),(902,3449175),(904,3514711),(907,3383643),(908,3416411),(909,3514715),(915,1035908187906162790),(918,113813010866315),(919,3023201),(920,95663618760731),(922,1089951383434608754),(923,1080944184179867760),(926,4722789853673566847002),(927,1094503916161794222),(928,594280738511653838059383537734),(931,702641815480746012),(934,3416427),(935,3481963),(936,1121523315976626377),(937,9335137999114055860430),(939,1089990971021230278),(942,1116972981198831736),(944,74962256293719262832951494),(945,136905574195431),(946,62480003950570510465446403920548519958),(947,3416435),(948,3449203),(952,1053922586415644778),(956,14362468447),(958,2454451367624149564049094705676313),(959,76171477315282266889027794),(960,10551929453568162258970),(961,120410953392330),(962,1643842454245670946),(963,111227595520068409375907920),(964,1089991520709935306),(965,891425031574052344718489616454),(966,27918336094),(967,932340789974671393),(968,28455207006),(969,23019389022),(970,38689205292378633242099729),(975,4722762847470307696671),(991,684627416971264024),(1006,623993417178057513059625566343),(1020,74961296860310461324148768),(1037,136905372827879),(1039,819735405792378934),(1041,837749804301860922),(1043,927821796849270862),(1045,963869287847886934),(1047,981864992377716826),(1049,711649014735487071),(1050,7822338331537795268742),(1052,14942407684193755168834),(1054,1520415186963129415006776131471314047392585969878709141570),(1056,7637861869309471637638),(1058,69823509818040105039192202),(1060,76473265796096880548749403),(1062,138550546104488),(1147,139104933011640),(1162,133605361377478),(1163,1139544311555875029),(1164,911233885886500261489288020044),(1165,12322934001327489499206),(1166,196819561537571),(1167,64987511220504433540210777),(1168,113643749955257345633656881),(1169,3383655),(1170,2629919),(1171,1117019159009239136),(1172,576512433376854048),(1173,1117024659184681049),(1174,10551947470165694996502),(1175,708176663915671796788658708502),(1176,3449209),(1177,72846488071511477347352608),(1178,11843386222602074521656),(1179,837722313356206107),(1180,1094503917638443206),(1181,1585320401054597151),(1182,10551974489564368805902),(1183,8486484160886587252763),(1184,316941969755170267668999782422),(1185,28723642462),(1186,23287824478),(1187,19261292638),(1188,4722789838828884639758),(1189,25301090398),(1190,23690477662),(1191,4722803383716452892704),(1192,4722789869618968805446),(1193,35365286459720864111280180),(1194,8855148803293056737310),(1195,2129873387100664606475975611711522),(1196,4722911482202540408888),(1197,3481959),(1198,1914086473058533414),(1199,38690090862213657397018712),(1200,129207314825423),(1201,1062978718568890507),(1202,113812742267015),(1203,8412526043962317013138),(1204,8412670174545636294795),(1205,32947139672586426409041964),(1206,4722789852024635015190),(1207,86441775180671684450902047),(1208,1080949679992578107),(1209,792347517355773034457127649312),(1210,118210788794503),(1211,86441664500191847218667534),(1212,10551974509357457203214),(1213,14631026783),(1214,9663946783),(1215,11806492700365767835677),(1216,911162559004888571988586995760),(1217,1020099166546597750554042433568),(1218,1094477525801844870),(1219,1396182408629731366),(1220,73753441132045579415355603),(1221,837771247731761298),(1222,139104596893867),(1223,2629947),(1224,139104396075240),(1225,1139547611231568050),(1226,963850593868234838),(1227,3514721),(1228,3481935),(1229,138548264124550),(1230,3416379),(1231,2064513),(1232,80273610948704),(1233,127008023109834),(1234,28186771550),(1235,120410416455834),(1236,139104597450957),(1237,118211795427475),(1238,4464634531777025081376),(1239,1414228693312036890),(1240,1292563883072208918),(1241,2072805),(1242,2810143),(1243,232759326963731764560974307354),(1244,3383639),(1245,2596448045819238029366478682644505),(1246,2547999),(1247,1117010367546572857),(1248,1117010367546597430),(1249,2892119),(1250,1747442840008982594),(1251,14362591327),(1252,7933050325029493072014),(1253,11807055750386760548384),(1254,120410952876179),(1255,1139547611231699122),(1256,1094504467595583658),(1257,76473708761179824573751496),(1258,118211393167502),(1259,139104933011688),(1260,16644964481),(1261,139104395829424),(1262,2031745),(1263,1085494517078237350),(1264,1085494517078286505),(1265,7637843854910089724038),(1266,120410617798795),(1267,138548934582331),(1268,13208413754460270542886),(1269,95667310641286),(1270,8633787858466026315806),(1271,8929278060856559296542),(1272,1053905541636317280),(1273,16309330130),(1274,1085494517682479240),(1275,16174620839),(1276,16711983288),(1277,3481969),(1278,1117010367009792089),(1279,1085494517279801480),(1280,129206173802669),(1281,127007485706375),(1282,120410080493651),(1283,118211392684167),(1284,3039543),(1285,905332389169143944),(1286,124524082331787358871683128),(1287,7932883661052659376161),(1288,792358094423645471338249256992),(1289,1338785127390257708630002326650886),(1290,163423802844818827630396653574),(1291,8080642294214823067782),(1292,1117021357562339383),(1293,8080390061846948790368),(1294,1090000317138518221),(1295,136349642858551),(1296,100067236061241),(1297,93695625300314431248850994),(1298,129207784038539),(1299,11806492734450561318944),(1300,1139543212648317098),(1301,916185046192895401651203825762),(1302,139104597450987),(1303,13651108582383788974135),(1304,968389381894381715),(1305,16980082805),(1306,16980476085),(1307,11585073225236054728730),(1308,16980541549),(1309,13355960682153647882282),(1310,16980082797),(1311,16175136817),(1312,282276323961615262142807162898),(1313,1612416766616289350),(1314,1058466323049865370),(1315,139104932765884),(1316,131953073455153),(1317,13208990287230585815110),(1318,13208413754460270772294),(1319,118211393167510),(1320,1094495120404332698),(1321,3449191),(1322,1040449725315760270),(1323,13892804747),(1324,118211393175753),(1325,118211594117267),(1326,968389382498336903),(1327,9298280542513307353300),(1328,626470506330021849074208874529),(1329,16711065705),(1330,16710967353),(1331,9187577558973267345608),(1332,1914089222441615402),(1333,1135044011537268948),(1334,16980475965),(1335,113812742398087),(1336,1035946125889749192),(1337,623996742166823858302160109778),(1338,106389641527148872540094481),(1339,133605361377430),(1340,129207314784410),(1341,133605361361050),(1342,16712106153),(1343,9002853376764601409627),(1344,76473561196239931710259403),(1345,133605361377482),(1346,10551929440923711389721),(1347,4722803383716721393696),(1348,4722789871818260496410),(1349,1085496717980950733),(1350,225330477507074490447171829766),(1351,1099011915513651410),(1352,1053962723422486732),(1353,232749654376493142173167042574),(1354,71032472544649282401452185),(1355,7505387856700126030729720984199195),(1356,9002979499001490104468),(1357,28110846098317551004565532),(1358,136905372786864),(1359,316941969755201819257287737366),(1360,225331384349017657608356577286),(1361,4722789838828884672534),(1362,16174678121),(1363,931043344366741608341088960596),(1364,856686849419560108616812060701),(1365,2454431560583041301546289728946210),(1366,86441664356061815668711446),(1367,564565645462391544464620978314),(1368,1040449725517127830),(1369,262466865186225991416331452422),(1370,1139539913509281994),(1371,1139539913509298381),(1372,95667176087585),(1373,1292563883072307222),(1374,96720817861198019605954589),(1375,38689094571355955815170065),(1376,136904701657257),(1377,76473524293742386147524808),(1378,1035945575932575944),(1379,9334903777290224918555),(1380,111225898279994892219064399),(1381,95667981393953),(1382,100616991678497),(1383,871548476862227118711013711904),(1384,94904698711896048877920306),(1385,4722789869618968707094),(1386,38689094625413994817773590),(1387,109417121813123051345756202),(1388,127008023060630),(1389,1089998118048161993),(1390,6775131975356348764950071230414920),(1391,127008761307271),(1392,594280738511653838060591497304),(1393,95668115611681),(1394,2397566971957082402195306363272748696150343759),(1395,65894353330339971014951115),(1396,7637735752575107211297),(1397,103366958029716727928602703),(1398,1098995421160906905),(1399,1425537),(1400,118211594076231),(1401,13893189703),(1402,13893189767),(1403,38689795628729639025442895),(1404,8671005660219421860040),(1405,5903647234054167822471),(1406,5801385696703180876570825733652504),(1407,1121523315976364201),(1408,16712097966),(1409,70126220951341723301773511),(1410,104575551798932479471476767),(1411,133604756594787),(1412,8560329705974331457736),(1413,7933045803284635066401),(1414,1040455772629418119),(1415,11677417526),(1416,14429085719),(1417,11437373169657520209951),(1418,12322848430735546228806),(1419,8707921672962785788108),(1420,139104530301141),(1421,4722803383716721328160),(1422,100949475365906288218857546),(1423,86441664446133808216096785),(1424,67963555842068352477073370509482319890),(1425,127008023134415),(1426,8966176086145489240238),(1427,11678244918),(1428,1666447868389384242),(1429,7637875396051473678470),(1430,120410281820299),(1431,1414162721943052317),(1432,133605831123122),(1433,4722875449007474868241),(1434,86444616281004057234194446),(1435,1053962173465329862),(1436,13651576987533643243570),(1437,106390194929471084095537177),(1438,9335151511563413569740),(1439,1139544862251368652),(1440,67962582286409492337299852447543574538),(1441,74962256293719262832951367),(1442,1764777633323384433049583675916298),(1443,6937420966373282454330931436748870),(1444,576512433108418592),(1445,12507189738243388162054),(1446,98967724851368),(1447,968374536876777610),(1448,7627077366491404415415201427030088),(1449,14698102859),(1450,14698102867),(1451,14697521179),(1452,2332702434897596765213021073326086),(1453,64986183027920525952475270),(1454,118210788843673),(1455,1094504467595583690),(1456,576512433376919584),(1457,8486466158039729242251),(1458,511805949951482805687534681375343316107330),(1459,139102516830396),(1460,86444616281004057234194454),(1461,76171182140359338062610634),(1462,76171182131347190535807180),(1463,297137347494770285183347736616),(1464,14430027799),(1465,1085494518957547718),(1466,1666466560019808338),(1467,18582379140417333547090586491161039121888112607995102677819423),(1468,8560329705972183711912),(1469,13577380161131920351249),(1470,76473450479738995181469900),(1471,1643860048579461186),(1472,277330306866150144393414508578),(1473,914326391666892934),(1474,968389380283785354),(1475,133605361377454),(1476,1139543212648358089),(1477,8080624277617290469522),(1478,986383986577334406),(1479,1139547610694721710),(1480,2068998919981883390543564107759622),(1481,9335174029561348923596),(1482,14698496027),(1483,139104932954325),(1484,9334903784443024359592),(1485,2620635669450711061113275430718360754409979935),(1486,75264524642109967228846280),(1487,1679871251264634914),(1488,16711614581),(1489,16711065657),(1490,15839117429),(1491,139104664518837),(1492,1139547061408858324),(1493,38689574254288856049926223),(1494,2121223767536190012285094666074478974222569455955999211554),(1495,14430027859),(1496,57495885674853603787220624468131569738),(1497,9335146994218279608473),(1498,1121523866068074670),(1499,901329760518984575619112189995),(1500,110025605532102609328504906),(1501,1630433372470599754),(1502,8707921672962785788105),(1503,5132051341429269262949304771518555),(1504,136904768422005),(1505,9335147008513407738067),(1506,2596433184796368979650289248952399),(1507,95669055742107),(1508,9334903777295661858973),(1509,134156727894099),(1510,95668182868019),(1511,1085494518957662409),(1512,118211594150041),(1513,136904768364713),(1514,9335115446472711331867),(1515,1666456664415027250),(1516,9335174030111171993774),(1517,986406529988665518),(1518,12766061181414587195474),(1519,57494040027610030316901101398695575643),(1520,503678057627796674783938580335646133010491),(1521,454634856384087294663106886058077541941314),(1522,95667712958497),(1523,11806492721256757395481),(1524,127008022667399),(1525,132506990485703),(1526,9298280542513911333065),(1527,6775141880085588885621298107613254),(1528,7564079388915934544008),(1529,1121523315976511686),(1530,11585338992043653046298),(1531,13651113095329265180691),(1532,132506923630797),(1533,103367400751573946060759059),(1534,1085496717980836042),(1535,9187564044325960188108),(1536,581901642010853768803953000582),(1537,11584825526705652490269),(1538,833264898989736108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xebc2b6802f0a9d 0xfa460083850c5a 0xafc5a64c0190ba 0x191c31f8a7d1402) (w 0x104c28d85ed0c02 0x2ddc2b084451802 0x10dc5c7886510ba 0x1922209cbd910c6)) (q (w 0x2d32500c5b51402 0x18ec320861b0612 0x12cc3e081610aa6 0x145c28c847f096e) (w 0x265c2094b7790a6 0x250c3b4899913f6 0x104e00089a50f22 0x272a600c5b30709))) (q (q (w 0x2dd431d49cb94c2 0x12fc0b085530a6e 0x111450785190a2e 0x2a5425184ab0f82) (w 0xfd420d83870716 0x10dc2bf8853079a 0x28045e3859c94c3 0x1d541e18918952b)) (q (w 0x2fbc37686e90db2 0x11fc2558387162a 0x14640c5851701ae 0x138c09581af086e) (w 0x214c5cd885714c2 0x26644d287690afe 0x265c338879113f6 0x1b444e588631286)))) (q (q (q (w 0x14a400088590c9e 0x216c432841310be 0x104e434885902ba 0x2dba48cca170945) (w 0x54427049cb841e 0x2ed2530c469142f 0x179c20d4b6f8ace 0x179e1c787110dee)) (q (w 0x13940958a8515f9 0x17b422285e7079a 0x154c320863b0c02 0x2064429838f0a76) (w 0x298c29d45e78ce2 0x12ac22283870bda 0x4ac55180d7094e 0x42f388571456))) (q (q (w 0x26943b48a531286 0x6bc28e878d0e9a 0x45b785e790be 0x21442498aac94c7) (w 0x2d341e6833f1236 0x2a6c30c861b0f12 0x167c2d086430c92 0x214c2a9856f0ba2)) (q (w 0x12cc23f843710b2 0x29b41b14a8590ae 0x2d3423985bf15fb 0xba416183090c32) (w 0x104454286410c76 0x442c886102ba 0x216c42b84b70f82 0x1bdc338875f0d92))))) (q (q (q (q (w 0x10dc28c85171286 0x148c4348a6310c6 0x1ca4432885902ba 0x216c20988610cea) (w 0x1f7c6018850950b 0x2d342c18345067e 0x180430d832f0bda 0x17442cf86430c92)) (q (w 0x11145da85530ade 0x19d43af8a850ac2 0x26943b489430dee 0x218c21b878d133a) (w 0x2184291886914c6 0x219442c815d0826 0x5740d7800110b6 0x216c43285e710b6))) (q (q (w 0x21a4209886102ba 0xbfc31e415d90b2 0x11ec36f42ff8c36 0x15861f48ab48827) (w 0xcf630d833d0c8d 0x8b22c1ca9509c5 0x298e33285e78d4a 0x2a164d287690bd9)) (q (w 0x127a54ac5530a91 0x218c1c884371642 0x18040588763151a 0x14d428f85ed0be6) (w 0x1ce436f844d1032 0x2ad642983cf0dba 0x19225b7cac11699 0x2dd25cdc5b5068a)))) (q (q (q (w 0x154c39c863b0a3e 0x17841c481610dba 0x1f7c5cd8b770a1a 0x214c27584e909da) (w 0x10dc22685350afe 0x2ad22f0cbd910c6 0x135c26a84b3095e 0x1c6c3b485e1178a)) (q (w 0x1ca43af86f70e22 0x113433a8943134a 0x15fc432815d0002 0x22f0c86910b6) (w 0x29f45e44ab597b2 0x16cc57e4bc78c8e 0xe8c33a83850d92 0x8543e0854f0372))) (q (q (w 0x15bc32082e90612 0x2e6c5e3861b169a 0x21742768b8f0fbe 0x6e457287c095fb) (w 0x1ca428b819f15ee 0x178442b8afd0cea 0x218c21b800102ba 0x178642d8869156a)) (q (w 0x190417f83031699 0x167c2da85d10aa6 0x17c43008bc6956b 0x12cc36f8b21015a) (w 0xe3c24b849f0a16 0x13ac40c8853089a 0x2bf627687df09d2 0x2f262b98bd30bb5)))))) (q (q (q (q (q (w 0x288c2f74bd38b5a 0x9b41b181d9055a 0xba418487c10372 0x213c36e85530c82) (w 0x2ad42ab85d50ba2 0x81440c88530b3e 0xc722abcbd310c6 0xf5c26886a50122)) (q (w 0xe2c2d4891b0eaa 0x19042a981610ba2 0xd8c1b282e904da 0x10dc27484eb10a6) (w 0xf5e01f812682c3 0x1e8407f86a58612 0x6e40dd87fb0f82 0xcbc0b0819f035e))) (q (q (w 0x155c424864910a2 0x2d345e98863086e 0x215c5e386010c36 0x13b43ef8b9b15fa) (w 0x216c2bf84eb09d2 0x1d7c36488690002 0x250c38886f70cea 0x26744d287690cda)) (q (w 0x217c432815d0f1a 0x154c4c841618bc2 0x7c21b853f10c6 0xf3c36f8a8d1642) (w 0x127c25984af0156 0xe3c5e284d709aa 0x1bdc40c8853089a 0x294c4a1871b0e22)))) (q (q (q (w 0x155e432815d134a 0x92c511c61b1699 0x2f4c2cb85dd145a 0xc245f24ab58b5a) (w 0x190430d8b4d15fb 0x16d42e885530c76 0x130c5bf4bc58b3e 0x1f041fe85a9097e)) (q (w 0x17445728385048e 0x21742a985770bae 0x2bdc000875f10a6 0x1ca421b8517033e) (w 0x1902572c15d0cea 0x145c5a68ae515fa 0x186433a8729086e 0x15e2572c0010c36))) (q (q (w 0x1f7a2bcc529177a 0x2b943548afd9736 0x14a455a88630afe 0x217c0b0855710ae) (w 0x442d88690bc2 0x18ec53e85788aaf 0x10dc28b8bc50aae 0x1d7c0b08ab510c6)) (q (w 0x178429486750e52 0x4208885b10d2 0x218a0b0c15d0996 0xd145a645578bb2) (w 0x1f7c32485798686 0xeec5d645e189da 0x17845d58af7089a 0x10dc48d85d10b3e))))) (q (q (q (q (w 0x14d42b3856f10c6 0xf54000881910a6 0x1d7c2a9886910b6 0x250c38d86f70cea) (w 0x21940ae816110c2 0x8ac22986688d53 0x212436f885117c2 0x206442984eb09d2)) (q (w 0x2ad62c3859f0b1a 0x215c55a8baf1755 0xe1c1c783930716 0x1aa442f851d0a76) (w 0x1c6c52987690e9a 0x21944a189a50f1a 0x5740b0886107aa 0x1aa62a9886910b6))) (q (q (w 0x2dba572cbd50ff5 0xef44e54af78b76 0x10dc48d85d50ba2 0x214c2cf8af710c6) (w 0x15324e5c5350c52 0x246c1c385e1042a 0x186c4e585d910c6 0x13a4275863b0c82)) (q (w 0xc145f387c08a9b 0x17bc1878293109e 0x18ec320860105d2 0x16342cf884910a2) (w 0x153442f851d0b0e 0x1d7c37b87690e9a 0x250c4d2878d0d92 0xf5429188650cea)))) (q (q (q (w 0x216c0ae816110c2 0x1536354800110d2 0xff44e58bb10aad 0x112c42b8adb070a) (w 0x1d7c37b871b089a 0x217433a89431756 0xf5429188650996 0x216c0ae816110c2)) (q (w 0x18ec30d86190a9a 0x178643480010d52 0x1a1456387310289 0x214411686ab065a) (w 0x18042f78287062a 0x89c121804b0c76 0x13642c3858d0256 0x1c6c3b4874d08a6))) (q (q (w 0x250c4d2878d1756 0x15342f0885f0a3a 0x219400088690d52 0x5740b0886107aa) (w 0x5762258b58828b 0x43606b810d16d1 0x1e320b0c4ed15f9 0x1134575422d8ece)) (q (w 0x2b045bc432d8f26 0x178623685fe8a9b 0x13b432385790fbd 0x1aa612a86468d0b) (w 0x1912397c72f0a2d 0x15e456547318b3e 0x272e06e818a8f27 0x2f92575c40909bd))))))) (q (q (q (q (q (q (w 0x27257bcb4d060e 0x16c46024afd80d2 0x1cc25acc5d90bbe 0x1d7c28b85d10f26) (w 0x16ec32247318e52 0x2dbe57b879316d3 0x5125bfc2bf1731 0x17e2000c0011602)) (q (w 0xf3457941459312 0x2bce24b84d51313 0x1e22580c78f0851 0x150c5b6cb6d06fe) (w 0xfbc56284250ace 0x4ac0cc8b349733 0x26e424b844509ce 0x145439987290d22))) (q (q (w 0x10a41c3878f00de 0x2eb60008855084a 0x2bca5d8c3a90a91 0x21544a187110e36) (w 0x2ef62268af38002 0x2f16037808d1669 0x2cd25eac3e30f11 0x1114273812b171a)) (q (w 0x2bd41c3806f092e 0x8e259ac4250852 0x147429d4bd9849e 0x268c5f2c38710be) (w 0x2f942514be7884a 0x1aba5f2c4451646 0x12aa13ac2750d26 0x299a357c3ab12ca)))) (q (q (q (w 0x16b41c289658c32 0xe7429485950b66 0xe12601c4251346 0x1114251839d171e) (w 0x300c1e683e509aa 0x2f9426a4c0590ba 0x255a5f2cbe7079a 0xd8c1b38a87048a)) (q (w 0x1fec427828b035e 0xff42538bcd05c2 0xe1410584450896 0xe742a085ed0bde) (w 0x217c3ab851d070e 0x2ec4300861905d2 0x2f942a9863b0c82 0x217460288610a46))) (q (q (w 0x442a881910a6 0x19d436488690996 0x1da452989430e36 0x2592105c865134a) (w 0x7c442742e186f6 0x259603f842c92af 0x216a602c4850709 0x1fc4f5420b8416)) (q (w 0xafc1a34c07810a 0x271437483de9813 0xffc58085168dd3 0x2154429857f0dd2) (w 0x2c9a374c04d079a 0x2ac3fd865d01de 0xe1c037849f1682 0x214c21284291602))))) (q (q (q (q (w 0x2ae00088551032 0x17b42f982af0c15 0x271405586de964f 0x214c374886107a6) (w 0x1ca425784b30002 0x2ef438886710cea 0x135426b804d079a 0x219422689430e36)) (q (w 0x1ba61e68b008157 0x191259dc4b71675 0x2d0657b87930b6a 0x215a605c78f0855) (w 0x2ae42d820b0156 0x442a83ef0849 0x294c1f18be68417 0x2ec44d283850aa6))) (q (q (w 0x82c43085230ea2 0x215c59183a908b6 0x442a886510ba 0x303e5c78788981b) (w 0x18ec52f848512c1 0x10941cf8c0f1732 0x80252fc3ef10ba 0x297c42a42df85be)) (q (w 0x2164606848d0002 0xc142a64a5f8156 0x9c4335454d8c82 0x303e5c983849733) (w 0x303c5eac37f17a9 0x148c5da856d0ace 0x123452f8869176b 0x442a885d181a)))) (q (q (q (w 0x139a52fc0ab10b2 0x27ac11c84690652 0x93c357842900b2 0xca61f785950b3a) (w 0x14ec1f883871231 0x2466357851d17ce 0x128c1ce8bdb0709 0x180430c85ed088a)) (q (w 0x24642a9863b10d2 0x2194430851d10ba 0x2f9e5078a8697b7 0x2694529876917b5) (w 0x442a88570652 0xdec3c4432990b2 0xe125edc3ef158a 0x1e4c1b24b97972e))) (q (q (w 0x1cc432285cd065e 0x642606c59f0d92 0x1b7c33487fb0096 0x11242288495179a) (w 0x303430085ed0bde 0x15c42bb88630b42 0x161c2c6859f172e 0x10ac1e683e300de)) (q (w 0xe1c1ca838d084a 0x214c42e85530a76 0x147400088551032 0x1da452989430ce2) (w 0x19d43c6874d134a 0x7bc0228a14872b 0x2a8c16c894903e2 0xa2c3fd80ed035e)))))) (q (q (q (q (q (w 0x213c2288bcd047a 0xc242f685ef169a 0x180430d82e9060a 0x1f041ca863b0c82) (w 0x206442988691676 0x19b433a87290a3a 0x219443089a50ed2 0x2cee33a8c0c872b)) (q (w 0xca42468bdb0729 0x215442c885f0a52 0x216c0558a5f0002 0x1abc5c1842a8157) (w 0x1fea194c3a91346 0xfbc5b64395831e 0x125c010839894bf 0x3042554b6d8936))) (q (q (w 0xca659183a90652 0x2e0e42b89fd1779 0x2154055885b0652 0xe525e6c8650002) (w 0xe5603780d70336 0x2f6e1c285b31751 0x30025e6cbcd10b1 0x27ac253886908be)) (q (w 0x2c041ce8059072a 0x109421485950b3a 0x442a86af10ba 0x129c48f8be680b3) (w 0xfcc26a89eb088a 0x21543578059079a 0x250c38d86710002 0x247e50784aa80b3)))) (q (q (q (w 0x2f3429480591705 0x2194055886710b6 0xca442a405990b2 0xe743ab4b018002) (w 0x1cb42ce4b8386f6 0xea41054bcd87e6 0x160a105c00110aa 0xfbc434820b0a52)) (q (w 0x215a105c00110aa 0x21541f789fd175a 0x82c42d80ab0002 0x1ac43e0405980b2) (w 0x2ff2105c4c50956 0x1abc4f54bad87ca 0x3145c54be7979a 0xfbc4b084e31717))) (q (q (w 0x1f040048b5a97fb 0x2d6e262820b0956 0x2a1a5decbbd10b1 0x10a400088550f1e) (w 0x2b2a606c00110aa 0x27ac22284e102a2 0x302c1c383ad092e 0x215454389430e22)) (q (w 0x30341f88bbd0002 0x215c5de800110aa 0x216c58089fd10ca 0x1b8c1cb4acb8156) (w 0x180c29e86990046 0x2b842aa843f087a 0x442988630e82 0x2ef64d28a5310be))))) (q (q (q (q (w 0x135450784450959 0x109421583cd00b6 0x167c3748586941f 0x283c374c39d0af6) (w 0x144c5de8c0d90ba 0x14740008855150e 0x250c38d86750e52 0x219c42f878d0e9a)) (q (w 0x15545f24c11891a 0x1c6c000885510c6 0x217c4d28a531286 0x129a609c85910ca) (w 0x161c22284d307c2 0x15ec315859f0bda 0x1f046098c0d17ca 0x216460884c51706))) (q (q (w 0x1474000885510ba 0x294c4a1871b0ce2 0x1e343a689a50ed2 0xf86432886710be) (w 0x247e21283f1123d 0x2a1c2898bbd0dd2 0x1474000885510ba 0x1e343a686750e52)) (q (w 0x1ba6246886710be 0x11142f6862b1231 0xf8426586e9016a 0x294c28e800110aa) (w 0x219c42f89a50ed2 0x8fc2c440b590ca 0x8240ec85a30ba6 0x181431b853d0dba)))) (q (q (q (w 0x155421f843d0c06 0x2064429886315c2 0x19d43bd875f0a3a 0x1e343a689a514a6) (w 0x13c36a43e190be 0x167c2c3858907fe 0x7c2a985590bb2 0x127429d844908a2)) (q (w 0x302c1c38541092e 0x27f4543851307c2 0x206442980b510ae 0x1ca428e800110aa) (w 0x294c4a187110cea 0x217c3c6874d134a 0x2d6432886110ce 0x2d2374c6990dc5))) (q (q (w 0x2ac42d80591596 0x2ae1368b9880b3 0x2d62ad81ef0a79 0x24663fd812b0319) (w 0x2f7a565c0ed031d 0xf342144b998352 0x1cfa5f2cc0717bf 0xe7c39f4c0d873a)) (q (w 0x304e23283849823 0xeb41cf89eb0e7e 0x29f45a04c1590ba 0x18344a685150c7e) (w 0x301c12b809e9683 0x1e4c1e4846b0c8a 0x29f453385f915ee 0x1e84293863f0c76)))))))) (q (q (q (q (q (q (q (w 0x144c0cf84410652 0x215442e894d0a2a 0x2d0430688630002 0x216c02c886710d2) (w 0x2b8e1a78ae28f27 0x4fc0c8801d0731 0x250c33880ed0f3e 0x305e2a1863a95ef)) (q (w 0x2bdc3fd80890856 0x111c2fc86990dc6 0x18344298af3088a 0x213c29a843f087a) (w 0x144c22087a1159a 0x2154571885110c6 0x2bde4a685150002 0x10ac4d3839f181d))) (q (q (w 0x1fec08b8089171a 0x2b8c57b8859030a 0x442a885d159a 0x11043d085151682) (w 0x616431894d0a26 0x10ac4a8c38712a1 0x78257bc00110aa 0x2cf630683e3167a)) (q (w 0x216459e8951084d 0x11140638c0715e6 0x61429385f90bf6 0x253428984410f42) (w 0x18345a0879310ae 0x442a886710d2 0x616431805910b6 0x2a0a3c9c71b141d)))) (q (q (q (w 0x442a8b4f07e2 0x127407587fa941f 0x2f9a5a0c3870112 0x55e292815708d6) (w 0x216c4a18793150d 0x1e4e00088550752 0x1af44988a210ec9 0x1d9642787330e56)) (q (w 0x283c3b2891f0a29 0x21642338ab101ae 0x61442d83a90f26 0x1d96000885500b2) (w 0x11141bd8b43092d 0x2e623c9c5f9028a 0x18c42a98939073e 0x1c5c49887930c02))) (q (q (w 0x2174394872b1372 0x18a442b800110aa 0x16523c9c5250996 0xe7c60a81a907ca) (w 0x1e4c28a8bcd1816 0x1e4e00088550a4a 0x10942148b411541 0x17242c383cd07b6)) (q (w 0x1a6c3b981eb154e 0x10fc3d089c506ee 0x1d342898441087a 0x111c394877b0e22) (w 0x2bcc33a89430f1a 0x2064429879310c2 0x215429a88630bc6 0x10923c9c8570002))))) (q (q (q (q (w 0xfbc2b08b25073e 0x285c3ef491f8a4a 0x22423687fb034a 0x30c2704a0f980e) (w 0x27ac30984610bfa 0xe7c1f883e3070a 0x283c2158429075a 0x145428984410f42)) (q (w 0x1d943c98859129a 0x216c000885510ba 0x164434818510c6 0x145456683208a27) (w 0x218c42f8555129a 0x2b8458387408643 0x61428983208ecb 0xfcc214418590b6))) (q (q (w 0x144e60389eb0643 0x1e4e22086af0f42 0x128a507c60f0bf1 0xe842894af3981a) (w 0x782583cc070856 0xd5a592c56d0352 0x2242fe89850542 0x1e842228c07010a)) (q (w 0x1cc438d844109aa 0x442a86751286 0xf341f783f310b2 0x299c1e284250856) (w 0x442a885d164a 0x154c53e886310b6 0x164434860d0c76 0x3bc0fa4b2590ce)))) (q (q (q (w 0x1a8c15682d705aa 0xd8c36e86df0cd6 0x174c288843d04e2 0x1b243af87310cda) (w 0x214c33a89a51676 0x18ec2a982e91032 0xc1442784af0966 0x1f041838b4d047a)) (q (w 0x215c53e863f096e 0x218c42d85351602 0x164434860d030a 0x135442c423d90ce) (w 0x301c21383cd167a 0x1cc438d84410f42 0x442a86751286 0x31c222860d10c6))) (q (q (w 0x149c1e285f90bf6 0x154c592823d14ce 0x21a4306863b14fa 0x16442d885d10ce) (w 0x18a419489fc847b 0x10a2213c00110aa 0x301c1c2873187ca 0x1cba583c85d160e)) (q (w 0x2c1c3d087870376 0x2bcc22e846b0f26 0xe5a397c00110aa 0x1d043c3c53d0046) (w 0x2c2c22284d50b02 0x17442d086990dc6 0x217c2aa88530a2e 0x19d43af872910c6)))))) (q (q (q (q (q (w 0x269452989430e36 0x7c403d45818002 0x213c021853f031e 0x41435883870ff6) (w 0x129c2518bd101ae 0x11ac5f284d48d63 0x1b7c33d86b1088a 0x1444220843d0f42)) (q (w 0x155425a88530b02 0x12f442f872f10c2 0x1c6c33888630982 0x1f044d28a531286) (w 0x215431489fd098a 0x2e1c42c84270002 0x61411e862913fa 0x21020c2c05910b6))) (q (q (w 0x11ac0d4859b0d5e 0x11ac253423d95e6 0x14461bc8af8884f 0x18ec320861116b1) (w 0x15c41f9823c8b03 0x11ac357858113d6 0x86c2ef423d95e6 0x29f45b78a868b03)) (q (w 0x191233dc60d0c7e 0x2d34358c5dd04a2 0x17ec1c282b90b72 0x217411e8527122e) (w 0x15c43b18a7d0c7e 0x1ac211ec60d0c76 0xc1c5a6872f8b76 0x8f442b84b70f82)))) (q (q (q (w 0x183431f8a7d0cf6 0x16442d886710d2 0x8f60008855030a 0x19ee4f5802b0aa1) (w 0x2cda3c9c0ed1259 0x10aa420c379073a 0xe1460a84650cf6 0x21742928bad179a)) (q (w 0xaec152467b8e7e 0x4fc0768b0e95f3 0xfbc0c6818f10b2 0x2c1e215842500de) (w 0x18a4585c9fd150d 0x2f142dc8ae4964b 0x11ac1c28859011a 0xe54256845d08ce))) (q (q (w 0x82c28a87330d22 0x2174215842500b6 0xe12572c00110aa 0x2cee2dc8527122e) (w 0x2b941d4857b0352 0x18a4000885510ba 0x16b433d857a8353 0x6a4585467b90ba)) (q (w 0x11ac51841a98c52 0x15ea518c42b180e 0x217451883a91676 0x2ba42154ae58cf6) (w 0x15ec30a803495d3 0x16e44d485d90bba 0xaec323403590ba 0x16ec1418b4d1353))))) (q (q (q (q (w 0x17e42a185d90bbe 0x2f72585c6130bfa 0x216438584290e32 0x11942308497180e) (w 0x2c2c293470b888a 0xe14309870b0bf2 0x27f45748387006a 0x1e8433d8ae510ae)) (q (w 0x6a40dc81bb0f82 0x442a862910ba 0x1a441ca84aa806b 0x16c10585150e66) (w 0xd41ce842b084a 0x17f20d4c00110aa 0x2d344f58615053e 0x153c2dd89f70056))) (q (q (w 0x2c92105c5690bb2 0x2f2c57b41a98352 0xa0c5a6878f0c2a 0x26442ef85bb0a4e) (w 0xf145f5885713fa 0x1044fa8c0b073a 0x6e40dd87c10f42 0x18a443480350352)) (q (w 0x442a8185047a 0x18da01ac05910b6 0x1b743ba40599296 0x6a62b38bb0830b) (w 0x2ec42a8856b16b5 0xeb4216423d8752 0x45fe8854872b 0x6a411e88668cf7)))) (q (q (q (w 0x18c41e08b648353 0x1ca43bd8519047b 0x4ac23184e08e17 0xac1c2818d13d6) (w 0x10ac2a8856900de 0x16324a5c85d0a92 0x11b450b49f58456 0x15a4537854e942f)) (q (w 0x11844f58385075a 0x138c27083f107c6 0x24f45874a6f90ba 0x304591493d92ee) (w 0x215a572c3a90956 0x11145914ae99602 0x144c6038a0695ef 0x3340e181788a27))) (q (q (w 0x24f40c687c1158e 0x24f603780890ff6 0x219c57086010915 0xe1422f80cf171e) (w 0x10a421583e5073a 0x21a442e8513127a 0x215401a84ed0fbe 0x1e844a186710002)) (q (w 0x218c33a872914ea 0x8c29d4a0790b6 0x161c55a85c90a7a 0x14741f08b27099a) (w 0x1d344a1871b10be 0x2694529878d0ece 0x218c21f86dd0eea 0x216c27584e910a6))))))) (q (q (q (q (q (q (w 0x2ef443343e1806a 0xe1418f8b8f0bd6 0xf941ce804709b6 0x10a42158669079a) (w 0x634496806f0032 0x52409588510ff6 0x144c50380a9029e 0x1e8436f83e110c2)) (q (w 0x267428c8a75087e 0x1e3439486710e36 0x217443186751286 0x13ac434881910a6) (w 0xd427687df09d2 0x442a885710b6 0x165c1f98238829f 0x16b40b088490b2a))) (q (q (w 0x114c011866887c3 0x8ac29e853b0eb6 0x21442a985ab17c2 0x163442485d90486) (w 0x2cdc1e685b90b0e 0x13ac40c8853084a 0x218428e85c710b2 0x2a640a480c89093)) (q (w 0x33c3008287012e 0x17b42f9800f08be 0x133404c8429178a 0xe1422183cd09a2) (w 0x167c2dc86fd0b0e 0x154c1e085d90d32 0xe1c1ce83ab0a76 0x1d9c52985191092)))) (q (q (q (w 0x1ca4338871b0e9a 0x19d44a1878d134a 0x171c1f088610a3a 0x2ba442f8529029e) (w 0x13a4275885310ba 0x13b43ef885710ca 0xd4434885b10b2 0x161204bc00110aa)) (q (w 0x300a067c50b0982 0x2e3c5c1838507ca 0x19d43af80cf10ce 0x217c29483e110c6) (w 0x214c42e857f0652 0xd442d885909d2 0x18fa0a7c00110aa 0x864017820105c6))) (q (q (w 0x1d5c25584850ec2 0x2b6c2a885490352 0x6a642e83a91646 0x129c55a810d12ad) (w 0x17b422284cd099e 0x154c1e1863b0c02 0x1d0429d854110ce 0x1474434803510b6)) (q (w 0x1d344a1871b0ce2 0x2694529878d0ece 0x2ebc593410d90be 0xe5c011853d0aaa) (w 0x271436e86b30eea 0x218c08683870776 0xd427484eb10a6 0x1474000885710b6))))) (q (q (q (q (w 0x2694529878d0ece 0x13345dc410d90be 0x1d643c5862b0bda 0x14ec1e186dd0e92) (w 0x4342e38849070e 0x1c6c3a6876714a6 0x14744a1878d134a 0x218429181a910be)) (q (w 0x214c42b8097029e 0x13ac434800110aa 0xd442c886509d2 0x85c2a7409790b6) (w 0x186c2b683cb169a 0x5845c78bc7070a 0x43627687df10ba 0x26e4300877b0c61))) (q (q (w 0x154c10c8b6d0d0a 0x27142a885490d66 0x2f6c5d483b70b1e 0x13a4275885310ba) (w 0x219c29a8865089a 0x163c5d2883c829f 0x21740a7837b0ec2 0x216c01a84eb10a6)) (q (w 0x21644328097089a 0x219c43480010afe 0x215421283e5021a 0xd443488590002) (w 0x246449e410d90b6 0x53e0378c070112 0x6a64e286b316d9 0x43210bc32f06c9)))) (q (q (q (w 0x219404b844d12a2 0x9a410b410d90b2 0x1db42ed86d105c7 0x18042bc85ed0ad6) (w 0x16b4516851b0c92 0x13b43ef810d07c2 0x25c226885b006a 0x442a885910ca)) (q (w 0x53c215410d90d2 0x29d424b87a1070e 0x250c39486710e22 0x14a41f088630cea) (w 0x21a40008855021a 0x216c01a84ed0fbe 0x21644328097089a 0x146421f81a8821b))) (q (q (w 0x19d44a187290e22 0xca6000885310c6 0x94c5a682ff0401 0xeb42ef85d90426) (w 0x84e2b385490a96 0x117e1bf85b91751 0x85c3a0c56b147d 0x1c2c30086470d0a)) (q (w 0x125c38989b90da2 0x214c22f8b37070e 0xca410988670b8e 0xd427584e90a6a) (w 0x2164226810d0a46 0x216c434809710ca 0x2d32109c00110aa 0xe14324861f0b76)))))) (q (q (q (q (q (w 0x15ac2b485790d0a 0xca627687df10ba 0x1b7c55a83db0cd1 0x17cc010838d015a) (w 0x1d343b3849b092e 0x250c3c687110e36 0x2184109885f0a3a 0x21a440c8853021a)) (q (w 0x216c01a84e909d6 0x21644328097089a 0x43618486408043 0x288c34242138ade) (w 0x28f42e8471382c2 0x154c43186750ebe 0x1c4c291854d0ace 0x13b43ef82130af2))) (q (q (w 0x2dda2a6c85b006a 0x218c33a87290ebe 0x21542bf816107c2 0xd442d88690002) (w 0x1e343b38b268e27 0x14a438988610a3a 0x1f043ba854d10be 0x27f425984b70dba)) (q (w 0x1134010850b096a 0x13ac2748097091a 0xd442d885310b2 0x19ec010c86510d2) (w 0x15361cf8bf2812f 0x18f41d689f705bd 0x159c30c85490a96 0xb7e2a68c0f070a)))) (q (q (q (w 0x214411583350639 0x213c075834b0cd2 0x2fd43fd87810316 0x101421f86df1536) (w 0x1ca4338899d0a32 0x218c33a89430f1a 0x132c42d881910a6 0x1144224809710c2)) (q (w 0x4ac4328b0110ae 0x8401a844509c2 0x1c2c2f4831a8e27 0x1a1c19a84f1133a) (w 0x63442887df0d12 0x27ac3fd834b02a2 0x1bc01581990402 0x112429a885b10a6))) (q (q (w 0x27944328b0110ae 0xb7c43384e10256 0xd422284df07c6 0x21a438985c710ba) (w 0x15242a882190042 0x25c291800110aa 0x1c2e00088550856 0xaac11f822b1429)) (q (w 0xd8c18d831d041a 0x62c075833506ca 0x1ccc36886910ce6 0x26b23a4c81910a6) (w 0xb9c18d82e90bd2 0x214435f8357066a 0xba417383568eb3 0x14ac3ac877b0c6e))))) (q (q (q (q (w 0x219c09588650aa6 0x25c29183e305be 0x57c5c684df10ba 0x5443ef80c3017a) (w 0x279438583ad13d6 0x442a844509c2 0x8f2295c02110d2 0x1afc498831b0bd2)) (q (w 0xcd455e86c90d96 0x14ac2ef8b7904d2 0x219c224853510a6 0x217429183e305be) (w 0x146427887130b8e 0x1f7c0af88510e92 0x1fec4f289eb02a2 0x137c38583ad171a))) (q (q (w 0xd422284e10256 0x25c430845110d2 0x84580885710ca 0x8f642d800110aa) (w 0x8f42b589f70a95 0x8f604b85230e26 0x2f140c681590ff5 0x28ca295c06f0256)) (q (w 0x2ea431885c304aa 0x1d8433a837b0ef6 0x6a2385c5490aa6 0x125c28c83b9080a) (w 0xe14386872908ee 0x252c2b4868b0d0e 0x8041a987fb0e16 0xb7c10c802b10ce)))) (q (q (q (w 0x214c42e85510a92 0x14d4434803510b6 0x25c2918b0110ae 0xf8c1f8842b047a) (w 0x840008855084a 0x8f4580885712a2 0x8f45da89fc847b 0x216c42e8b01012e)) (q (w 0x442a802110d2 0x154c2e48556847b 0x10ac2cf83870a76 0x294c28c852b0b0e) (w 0x269439486710e9a 0x147433a89430f1a 0x13844b083cd10c2 0x442a885b09be))) (q (q (w 0x219411e885f0042 0x155e1f7858285bf 0x1d343b38b8b1455 0x155c430851d0f1a) (w 0x442a802110d2 0x219411e885f0a52 0x85c32442df85be 0xf342c3859f0b9a)) (q (w 0x2fd418283568aaf 0x2a6c3e085a50c82 0x12cc25b859f0aa6 0x215c4fe85870a76) (w 0x10ac5c283cd070e 0x214c5c58a570852 0x1474372847f0996 0x267416f885b0256))))))))) (q (q (q (q (q (q (q (q (w 0x28ac29589a514a6 0x1d9c434851d0e9a 0x250c33880350f1a 0x8f442f809710c2) (w 0x442a802110ca 0x25e3c3853a8043 0x53c2228c110855 0x29d421f87a10352)) (q (w 0x1ca433887110a32 0x13ac42986751286 0x14d427687df09d2 0x8429283e110c6) (w 0x215442d803510d2 0x21540ab88570002 0x55e01088590002 0x11044318bc307c1))) (q (q (w 0x2bcc23585130f42 0x18343b288668353 0x10a42158a81070e 0x218c53a87a1029e) (w 0x84000885510ba 0xd427687df10d2 0x15d42bc423d90b6 0x8f42d686490bb2)) (q (w 0x1f7c43480210e7e 0xb7e42d803509da 0x65404680bb02ed 0xfcc3fd806d0332) (w 0x10ac2128b07029e 0xb7c2228497070e 0x14640d488570a22 0x250c39486710e22)))) (q (q (q (w 0x1f7c00088550cea 0x216c01a816109da 0x2642036c8690042 0x17d42bc873f0aea) (w 0xf842d68a2d0c92 0x1b20b0c4ed0fbe 0x155a036c85902ae 0x53c34d842903d6)) (q (w 0x29d421f87a1138a 0x265c364874d0a32 0x250c33a878d0ce2 0x442a885310c6) (w 0x13ac43480210bc6 0xd427687df09d2 0x17f20abc86110b6 0x125c22284cf135e))) (q (q (w 0x214436486bf1372 0x191c53f832f042e 0xe7c13483850c26 0x217459b85df070e) (w 0x2efc194800110aa 0x84036853502ae 0x216c01a886910b2 0xe120abcb0110ae)) (q (w 0x11ac1ce83ab1656 0xe1c24b8857122e 0x1e840a7842b0852 0x218c11e8a75088a) (w 0x8427687df10ba 0x442a803510d2 0x16e4561414f90b6 0x245c4208199870a))))) (q (q (q (q (w 0xdfc1fd41a98a4e 0x6a4562819916c6 0xac4120866a842f 0x9a44ac820506ca) (w 0x219c5a684cd0b16 0x125c2cf85bb0bbe 0xf14300860d0c2a 0x51436f838717d6)) (q (w 0xde41bd83b7166e 0x53c0d48857042e 0x1c444cb86c90e9a 0x250c33a878d0ce2) (w 0x214c42e81570a4e 0x8400088551032 0xd427484eb10d2 0x2164036886110b6))) (q (q (w 0x1834570886680db 0x29f4342414f8c02 0x2c044fe41578c1a 0x21a4010885902ae) (w 0x8f642d806d006a 0x14843af8923012d 0x155426084b5019e 0x18cc17b866a812f)) (q (w 0x190c2bc8601040a 0x17442cf85a30c92 0x269433a89310ebe 0x20644318555012e) (w 0x21a401085e30002 0x1b7c28584ed0fbe 0x2714359869b10be 0x13ac27488530982)))) (q (q (q (w 0x6a204bc03510b6 0x27f411e809702c2 0x215442e815710ce 0x216401088690002) (w 0x1b6036885b006a 0x146431b85cf06cd 0x19d44cb89310d92 0x8204bc943134a)) (q (w 0x2baa067c06d170e 0x170c0abc9a71716 0x7840d4c64704aa 0x190a102c91f0c1a) (w 0x137a0d4c91f0352 0x8f61f189a71716 0x11b427089470a55 0x253453a87a1180e))) (q (q (w 0x8f41c2839f0856 0x1b4010885b10ba 0x6a4309800110aa 0x1b4010886910c6) (w 0x277a0d4c00110aa 0xa945a683ad03fe 0xc8c06182bb13d6 0xb7e4f284e10bfa)) (q (w 0xb7c2368b8b14dd 0xb7e32186470b76 0x15241f885f50415 0xe7c2b484250856) (w 0x184c42e823d070a 0x1b443481a905be 0x6a6010800110aa 0x27f430687630409)))))) (q (q (q (q (q (w 0x216c00088550352 0x33c036802110d2 0x177c36482e28353 0xe145a685750cea) (w 0x17e42fd84610576 0x21540ab85c310ba 0x190c32382550002 0x21a4010867b0a4e)) (q (w 0x53a0abc1a900da 0x21a401081570352 0x19ac2098496840b 0x2b5c2c382290a6e) (w 0x10142a985d90b3e 0x2cd428c8631079a 0x24c43a682f905ee 0x25643388711132e))) (q (q (w 0x21444a189a50f1a 0x216c40c88530696 0x19ec430800110aa 0x217c03680cf10ae) (w 0xedc30688670c02 0x8140ab86130332 0xd443480210352 0x28844ac406d90ba)) (q (w 0x1834433860100da 0x1b6434802102ae 0xd1a0abc3a10855 0x15e41838b7f04aa) (w 0x29f431f87c10c8e 0x27f425b860d03c2 0x84067806d10ae 0x126a010c85b10d2)))) (q (q (q (w 0x5240ce406d889a 0x15e2067c0d706ae 0x666051809f043a 0x6a652b806502f6) (w 0x1922102c44d092d 0xe14204840b0332 0xe741d589eb1356 0xe1c0d4820510ae)) (q (w 0x1e3c42e84290856 0x14340cf81b90f82 0x21a401a84ed0fbe 0x442a885b0042) (w 0x216443289430e22 0x216c0108ab90333 0x8761d48a308417 0xeb44f580cf15a5))) (q (q (w 0x67c21581a9070e 0x215c5668ae30a1a 0x840dc87c1043a 0x215401a886910b6) (w 0x1f7c010878f0002 0x215401a885b09da 0x1e3c05240cf8002 0x167c01f85d504d2)) (q (w 0x19d432186850ebe 0x33c0dc87c1029e 0xd4287850d033e 0x442a885b0042) (w 0x82c55c886910c6 0x33e42d88590042 0x21741bc8bbf042d 0xfea0a7c85902c2))))) (q (q (q (q (w 0x53c3c784290352 0x6ec3d0819902c2 0x216427687df019e 0x840cf800110aa) (w 0xd6434885b006a 0x3d4067c3f113d5 0x5340ce811709c6 0x2b340cf8357035e)) (q (w 0x21540dc87c115c6 0x216c01080350002 0x215442d80210f1e 0x840da87df0002) (w 0x19d4506400190b6 0xd630d863e8043 0x135a000caef0001 0x14943b04117826a))) (q (q (w 0x5863478632829f 0x66601780c10399 0x207a0d4c3ab0955 0xcd449441498292) (w 0x12b421184e68417 0xbec440421788d2 0x8f6292859c843b 0x29741d584dd0859)) (q (w 0x5260a5814885bf 0xb8e09b813b0cd1 0xbee09c813d0ccd 0x21dc0098011103d) (w 0x23c2164323801a 0xd1e0248ab28653 0xf8627180c509bd 0x10aa209c1f70a95)))) (q (q (q (w 0x6145534423812a 0xc8e43b8322830b 0x5fa256c65b1285 0x80a05cc17b0172) (w 0x14945b542038432 0x9442ee44cf96be 0x4cc281818c89bb 0x14461cf83848a1f)) (q (w 0x10aa289c46914b5 0x271a295c3ab010a 0x144c27045578946 0x17722bcc4690a27) (w 0x2f4273458384c2 0xeac4bd8833094e 0x27944e386cd0aae 0x20ca2d2c97b0d9a))) (q (q (w 0x25ec2d283f10a26 0x1b344e385570756 0x17b450482d88a27 0x18ec320860105d2) (w 0x128c0cc84aa8aaf 0x170e1f184de8b4b 0x10a4419805709c5 0x144c23486cd0d5e)) (q (w 0x20ca2e4c9c712f6 0x1b342e483f10d5e 0x271c4bd851308d2 0x172605f81d08a27) (w 0x17e42e6c2bd0549 0x119c2ff45f58bfe 0x17e415e85fe8cf7 0xa942ff468588ce))))))) (q (q (q (q (q (q (w 0x144a342c4670d0a 0x86410046cd86aa 0x12aa385c5490aa2 0x1b3442c47138752) (w 0x1cfc27b885a8e7f 0x286a3a4c6cd0e7f 0x1b3442d475982b6 0x16745ec85948ecb)) (q (w 0x13ec36688548f0f 0x41c3df478f8eca 0xea42a847a18f92 0x23604685128fbf) (w 0x1e3a0cdc19b0a25 0x85c3bc408d811a 0x1e3c3a4808d02b2 0x352046c19b0a26))) (q (q (w 0x1efc5e8812308b6 0x193206ac2e905de 0x1a1439a80d5036a 0x208c3a381d303ba) (w 0xb7c42a40d5903e 0x1d9427d86cd01aa 0x534095834f06a6 0x2343a4819d02b6)) (q (w 0x13e436688570a26 0x1b3442b40d58eca 0x138a0cdc76509f2 0x42c4f583f102b6) (w 0xb7e4e484e6842f 0x2152273c3a30709 0x144c06a819b042e 0x1d9427d87490d9a)))) (q (q (q (w 0x674083885681ab 0x144c04680d502b2 0x1d9427c87490d9a 0x3561d4870a811b) (w 0x64e04681930a25 0xe5a10bc2930be1 0x17c227cc3690dd2 0xfc416f464d8ece)) (q (w 0x27ac366873f0326 0x144c36681070216 0x1ba614982d485bf 0x129c2718469019d) (w 0x216c27b81a910b2 0x33e0c986cd05be 0x14b42978bb111d9 0xb7e1b78a148327))) (q (q (w 0x1e3a366c3c50955 0xb42a840cf819e 0x654067402b8056 0x2360cd808d0a26) (w 0x152a067ca7b0709 0xf141da41958ace 0xed628e85ee8337 0x1912289c5710bb1)) (q (w 0x14bc4b385b5067e 0x29f431d898b0572 0x17ec2fc80c70c7e 0x10242ce42b98c1a) (w 0xe3c20f473f8b2e 0x1d96076849a8e93 0x225440881310fe1 0x1e3e2d885968ef3))))) (q (q (q (q (w 0x1efe0cf80a712f9 0x240cc0ed1525 0x20f61a68833811a 0x17e4063863f1316) (w 0x10dc20e48498bf6 0x216632b8ac890a3 0x23cc008800d0e69 0x44006882290b7)) (q (w 0x1b1a42ec013111e 0x4c405800d0022 0xdd41d8485f9016 0x218e292855090c3) (w 0x190a434c5250a95 0x16d42cb46a98d52 0x192431049198462 0x10e422088b68c43))) (q (q (w 0x236c26287ca923f 0x223427687e29247 0x251e2d685da927b 0x19124a5c3d50835) (w 0xe3c437494d8c1a 0x255e28e887892a3 0x138a4bdc2310f1d 0x26b61fa898b82aa)) (q (w 0x174a4d7c4370a2d 0x10409049c78aaa 0x277e35986649393 0x27ae2d68ba71459) (w 0x58a4fec5670bb5 0x281e26f84e100be 0x18ea506c7690be5 0x15cc2c04a1b8c36)))) (q (q (q (w 0x27bc11685ee9443 0x15cc2c08640845b 0xcf619e885f0b03 0x1ff440682930459) (w 0x148c10a83030a96 0x18042b98bd30c82 0xcf43ff860d1026 0x202453e808d0cb6)) (q (w 0x186c15f8646845b 0xcf62d686448607 0xc0e30d83030c7d 0x201a116c22d10be) (w 0xf5426c4a2387aa 0x1d5c00583b29457 0xd0c3234a3188ea 0xa940078786947b))) (q (q (w 0x217c51fc1f903ee 0x17e42ff8611046e 0x2b0442f4a5b8a4a 0x2f3252ec5250c22) (w 0x17ec06386c70a4a 0x29761d6852514ba 0x2d7c36383e51825 0x202c52e824f0466)) (q (w 0x1b1a52ec39f075a 0x1cfc1f9838508ca 0x14944058a5d0b3a 0x152a52ec39f075a) (w 0x296c42f8a6f8ade 0x1cfc1f28b5f0b6e 0x17e43078611070a 0xeb4292880b14ba)))))) (q (q (q (q (q (w 0x16cc40b45b7873e 0x5f252dc3e516be 0x4d418c87d9065e 0x19443c6873d133a) (w 0x1ffc40b85ad1022 0x89c11b805d00a6 0x1b1c1f98b5f0b3a 0x121c23288070d72)) (q (w 0x1494598828708c2 0x15ac51f854a80a7 0x133c127823710be 0x5f62928b5f0b3a) (w 0x8de2fc8613102d 0x205452d838500a6 0xea41d6839f0b6e 0xec2029c5251016))) (q (q (w 0x7dc1ba83ad894e 0x14c292885f0472 0xf141d645b780c2 0x16dc0ef823116f2) (w 0x31c14f82a1017e 0x16de02985250016 0x19242ee825110bd 0xd4411c4a3f8ad6)) (q (w 0xa9451f857d03be 0x21143bf81450c2a 0x164440583f706fe 0x1b1c1d383af1612) (w 0x149402980610b6e 0xe142308236947f 0x1b1c1d38a3f07d2 0x184292880b0b6e)))) (q (q (q (w 0x202c1f480ce846f 0x2114324877e8b6f 0xe9c2db83f706fe 0x8dc19289850656) (w 0x164402985251016 0x2c238423780c2 0x11ac36343258762 0xfa4192432b875e)) (q (w 0x11b436345b7870a 0x16dc1bc83a7162e 0x8dc2ff8b310656 0x1494405859100c2) (w 0xfd4363423780a6 0x211657385b788da 0x16d442f81f70ff5 0x17e42ff877f057a))) (q (q (w 0xe8c1d38375108a 0x165c029880b06f6 0x211629282370e7e 0xeb600580bf0759) (w 0x2c240ef878f0af9 0xeb436383af0fba 0x11842fc86170c26 0x2cc42cb805307ea)) (q (w 0x8dc39f8845070a 0x205a1d6c5251016 0xfdc00483b1122e 0x1cfc4228385075a) (w 0x14c292880b046e 0x17e430b817c846f 0xdfc598845d122e 0x8d43fd417d8a4a))))) (q (q (q (q (w 0xeb629282370b3a 0xcac0be8c010efd 0x2d7c292880b075e 0x16cc3bf417d846e) (w 0xc962928385064a 0x174421a84310309 0x1c3c4dc89fb0ef6 0x4943de84bb092e)) (q (w 0x19441108445090e 0x184c408857d0bf2 0xc9423b88170b5a 0xec42a980270062) (w 0xeb40be88051612 0x200440588070a02 0x200c1c385250bc6 0x2d7c2cf881500a6))) (q (q (w 0x184c3ee4031846e 0xdfc23085f90c2e 0x12c425c86d8864b 0x26e45f784970dda) (w 0x10ec2e8875f0de2 0x87c22280a10f36 0x20442be877f0ca2 0xff4545840d0b66)) (q (w 0xac0138325070a 0x59c58483b10aa6 0x15fc400880b100a 0x20540298803070e) (w 0x16745af824f0b3e 0xc42658525046e 0x294402e817c804f 0x8dc2ce8031004e)))) (q (q (q (w 0x30c27240278a4a 0x26ea018c46d0bfe 0x2ec09287bd0976 0xa8c2ff84450332) (w 0x7e40fb87fd0f0e 0x204442f8651042a 0x2d7c12785ad0c2a 0x205c30085250b3a)) (q (w 0xeb43638031028a 0xf1c1ba880502ce 0x9c1bd83a3074e 0x14c2928815046e) (w 0x17ec14d8848804f 0x16d44c689d08063 0x17ec14d8aff10be 0x14e292860d0572))) (q (q (w 0xe12013c027102e 0x133a05dc5af0ad2 0x185405d857d06f2 0xa6c2fd8b310c22) (w 0x8cc5af870b10be 0x202c0048061046a 0x24e429285510432 0x7f411c4167804e)) (q (w 0x17ec063829d0d8e 0x185440b417d8bf2 0x14942a881e502fa 0x1fea0b3c167004e) (w 0x8640b3885f0462 0x9c49c85250aa2 0x5f63bb860882cf 0x9a421d80a10f35)))))))) (q (q (q (q (w 0x19d43af85d30ba2 0x15440388030a02 0x1b1c2db8a2507e6 0x18542fc87fb03fa) (w 0x15f442f86510792 0x16b42da88151022 0x154410c855300a6 0x167c2ce80271272)) (q (w 0x205c29281670b2e 0x217c14f8b3080a7 0x864405878f0176 0x165c01389390aa2) (w 0x286029852502ce 0x2ee1bd860f029d 0x2ec3bf856d0709 0xa7c2fc885f0b6a))) (q (q (w 0x154410c880b018e 0x1cfc2cb80271272 0x284029852502ce 0x217c2da862680a7) (w 0x79430a85c48177 0x2cc41c2856d0176 0x1cfc05080530bf6 0x154410c81670b2e)) (q (w 0x202c29280271272 0x14e02f8168804f 0x2052050c3ef0851 0xbbc5a440bb8c82) (w 0x1e420a7c1b90cb6 0x1ef20b3c51d12ba 0x31c1534233898a 0x29c211bc2bd0bee)))) (q (q (q (w 0x173214dc4a3078a 0x129c2fc80bf05ca 0x204a14ecb3108ba 0x15cc2ef42a7804e) (w 0xc9632c8b3285cb 0x18ea0d0c1a11395 0x1bba195c5330a5e 0x6ec40443ad8d5a)) (q (w 0x19221d8c97d0f36 0x10dc43743f78b66 0x4c43f0440d90fa 0x133e06881288977) (w 0x5d22dbc61f0709 0x133c09082bf032e 0x3ec40f419781a2 0x2c1207ac0fd01ea))) (q (w 0x4c4b340fd8a06 0x17de28387648b9b 0x2aa2036c4ff00d9 0x142458f46178a02) (w 0x187e28189768a13 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425502),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(16,38690090848697360352739384),(19,1094503917570736158),(21,127008760782983),(24,1121530463943147701),(26,139104932528309),(29,70124486732194071539032209),(41,8043694749126906568850),(44,4722911475605470642232),(54,12618090910408166268950),(70,95),(72,1342130966025822218),(75,316949224232501754411876810784),(80,129207314800782),(85,1842034373491564578),(90,13208413748962376736809),(92,846764701413171340),(93,1044936279223894046),(103,8966144560948097646746),(106,69823804979453883109982342),(122,716156463526002742),(126,12765561280205473407007),(134,136904768299161),(139,104575551798932480008347677),(162,9003105606939157643476),(164,6715331001493094449206),(167,436900844592824345),(169,707150362641645626),(171,113812943519879),(174,284753715160549037883389132806),(176,931005869658613443843792371808),(178,981886983952629915),(179,38689869460746878073749542),(190,1837532977048485940),(194,62476312249936261170533370821792563266),(201,125908511481958),(202,1121528813870399654),(203,54709797011824219895464072),(204,116009685147786),(205,1049465171377447046),(208,86441664338046867269173273),(212,118211392749703),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,8966104026352293486731),(236,1819482839713120290),(237,95117554827398),(238,99515601338502),(240,139104933011692),(245,194621209362531),(249,1324087979945549830),(250,1324114368224616454),(256,819750800968704134),(257,1049465169229701254),(258,103367400751576146292432966),(261,4722789853673432547357),(265,136904701190297),(267,13651113095329265180727),(270,1116992766971658265),(274,1058470171944501387),(278,9335174030106943537182),(279,13872496542763753201752),(281,5829855740962542395422),(283,134704335896755),(284,837765199746654346),(285,1053944578930204810),(286,1094503917571096746),(314,33851841631293856366739472),(322,833263249520951440),(332,118210789040281),(333,1049465171444646094),(334,1094498968695120058),(338,837769598330101906),(339,1058472916629209118),(347,126034796609696959604080660),(348,9335174031210683580598),(356,1044962121573015718),(366,837771247530205330),(367,245127845437653925773738852358),(368,9335174029561080611029),(369,123615100291544634567647238),(370,136905372336297),(381,122407096840658888262115334),(383,1139547610493149365),(385,16980582581),(389,833265998635532440),(393,109411771653769707727052827),(400,129206508961931),(401,819754099772031030),(402,508966137829654545),(403,1625828055736188962),(404,932356186829086859),(405,2040037),(406,316947410474823938545774420047),(412,916177787583101432530488442964),(414,1139544862318485692),(419,262466865186225991416331493382),(442,127008761258150),(443,1805989635164799042),(458,1040445326933213319),(459,12027664488512367419398),(460,12027736546106405347334),(461,12027736550504451858438),(470,2711851),(472,10604380193),(474,13651113095330943262770),(491,6789163015433339715729),(494,12175256455500821782538),(495,12175328513094859710474),(496,14698496147),(507,139103993176252),(518,8855364996965891448886),(521,1044962122311000233),(529,113812742463647),(531,133605092409491),(554,12470404365078758055954),(555,12470512451469814947858),(556,12470512453668838203410),(559,1139547061408899277),(569,73148646149317541506957516),(580,1139544311555596466),(598,28723388510),(605,6715317436811363737627),(615,6789217058629136621704),(622,132506990387373),(627,8523422700980582056135),(636,25995004526041467670028294),(644,10551893412126692425745),(647,10551947455322220896270),(648,8523422699330979070151),(649,136905372827849),(655,194620672491619),(656,194621209395299),(657,16242262243),(659,15705358563),(660,16242229475),(661,118211392708743),(678,1121523315976560841),(683,616564261504849560192244039702),(688,1139539913509396685),(700,14698602643),(701,9150670557827942875336),(702,1117024664621220008),(704,16712081577),(705,132506990272655),(706,500916914210005345403119168240079400927298),(716,8670987641972487217325),(722,118210788909194),(731,9335156008563756302517),(736,1135039063399415980),(737,120410617798861),(738,1135039063399170220),(740,98416425255046),(742,1026919683100868776),(752,1094498968963268755),(755,1751932143837470730),(762,8966135548799832473746),(763,12617969311018801094687),(779,104576031414278396255133725),(783,10551947470165694996494),(784,9150688575525389566132),(785,1117027414004367540),(786,1135041812513849524),(787,1135043461982617780),(790,127008022642823),(806,1878064824006098994),(807,28992077918),(814,14351864145614343323654),(815,113809588076679),(816,14499438098204019736582),(817,14647012050793696149510),(818,1747425245675192354),(819,14942159955973048975366),(820,15089733908562725388294),(821,1842000837849972770),(822,3449143),(823,38689795660247137419395104),(824,3514655),(825,3547451),(826,27717009502),(829,1094498968963571890),(830,3186967),(834,73450582456316567458594962),(835,3383583),(838,2744607),(839,136351656443961),(840,3547423),(841,1769943243812044834),(842,32038452879353364712013834),(843,1805972040831008802),(844,1769960838145835074),(845,3187043),(846,120406859243667),(847,3186983),(850,9187239745015581425809),(851,1855553418979311648),(852,16980541613),(855,14430101639),(856,1139544862318493869),(857,3187015),(858,3383607),(860,119861130018911),(862,3547447),(863,3383611),(864,4722789854223926706202),(865,129207784136843),(867,711649014735487006),(870,128107534688406),(871,2892097),(872,3547457),(873,14430126215),(874,207996898847144967019859886086),(875,3219787),(876,1787975236655317058),(877,3252597),(878,1824004033674281026),(879,1837514832556392514),(880,3285347),(882,1630361895557636173),(884,11437499272096421175334),(885,3285353),(888,3383631),(890,4722789864670293966862),(891,3514703),(896,3187027),(898,3318099),(900,4722789854223926640666),(901,8523413684433464967302),(902,3449175),(904,3514711),(905,127008023109782),(907,3383643),(908,3416411),(909,3514715),(915,1035908187906162790),(918,113813010866315),(919,139104597450925),(920,129206509478030),(922,1089951383434608754),(923,1080944184179867760),(926,4722789853673566847002),(927,129207784546474),(928,132506654679089),(931,702641815480746012),(932,100949106390486919353589774),(934,3416427),(935,3481963),(936,1121523315976626377),(937,9335137999114055860430),(939,1089990971021230278),(940,986375739971518560),(942,1116972981198831736),(944,74962256293719262832951494),(945,136905574195431),(947,3416435),(948,3449203),(952,1053922586415644778),(956,8855274911783164182555),(958,2454451367624149564049094705676313),(959,76171477315282266889027794),(960,10551929453568162258970),(961,120410953392330),(962,1643842454245670946),(963,8670987639222433071242),(964,1089991520709935306),(965,891425031574052344718489616454),(966,27918336094),(968,28455207006),(969,86441553801713007995387935),(970,38689205292378633242099729),(975,4722762847470307696671),(976,48060409819999336426815512),(991,792710509358227487),(1007,1040455773166624934),(1020,74961296860310461324148768),(1036,232759023588511171590498803726),(1037,136905372827879),(1039,819735405792378934),(1041,837749804301860922),(1043,927821796849270862),(1045,963869287847886934),(1047,981864992377716826),(1049,174),(1050,7822338331537795268742),(1052,14942407684193755168834),(1054,187),(1056,1053962174002225353),(1060,1121530463943147702),(1062,138550546104488),(1064,100949475338883040650280974),(1068,13577312604388730871887),(1069,8929034874177625145458),(1070,8412553066109837049914),(1071,810742502202261534),(1072,69823804974949734867583110),(1073,1094503917571063974),(1076,1094503917638443174),(1147,139104933011640),(1162,133605361377478),(1163,1139544311555875029),(1164,1139539913509036205),(1165,12322934001327489499206),(1166,196819561537571),(1167,1080977166776803345),(1168,113643749955257345633656881),(1169,9150566928848098377817),(1170,2629919),(1171,1117019159009239136),(1172,576512433376854048),(1173,1117024659184681049),(1174,10551947470165694996502),(1175,708176663915671796788658708502),(1176,3449209),(1177,72846488071511477347352608),(1178,11843386222602074521656),(1179,837722313356206107),(1180,1094503917638443206),(1181,1585320401054597151),(1182,837755298839748666),(1183,8486484160886587252763),(1184,316941969755170267668999782422),(1185,28723642462),(1186,23287824478),(1187,1139543212648366256),(1188,4722789838828884639758),(1189,100949253964441708053258310),(1190,1139547611231781052),(1191,4722803383716452892704),(1192,7600878270131204579382),(1193,35365286459720864111280180),(1194,8855148803293056737310),(1195,8486321992267675230262),(1196,4722911482202540408888),(1197,3481959),(1199,38690090862213657397018712),(1200,129207314825423),(1201,1062978718568890507),(1202,932356186828841099),(1204,8412670174545636294795),(1205,32947139672586426409041964),(1206,4722789852024635015190),(1207,86441775180671684450902047),(1208,1080949679992578107),(1209,792347517355773034457127649312),(1210,118210788794503),(1212,10551974509357457203214),(1213,1085496717980590253),(1215,11806492700365767835677),(1216,911162559004888571988586995760),(1217,1020099166546597750554042433568),(1219,1396182408629731366),(1220,13892149319),(1221,120410080518283),(1223,2629947),(1224,139104396075240),(1225,1139547611231568050),(1226,963850593868234838),(1227,3514721),(1228,3481935),(1229,138548264124550),(1230,3416379),(1231,2064513),(1232,80273610948704),(1233,127008023109834),(1234,28186771550),(1235,120410416455834),(1236,139104596959411),(1237,118211795427475),(1238,129207314391179),(1239,871548477452536443168008822816),(1240,1292563883072208918),(1241,2072805),(1242,2810143),(1243,232759326963731764560974307354),(1244,3383639),(1246,2547999),(1247,1117010367546572857),(1248,1117010367546597430),(1249,2892119),(1250,1747442840008982594),(1251,111225898316026438285582384),(1252,7416311777694326096017),(1254,120410952876179),(1255,1139547611231699122),(1257,76473708761179824573751496),(1258,118211393167502),(1259,139104933011688),(1260,16644964481),(1261,139104395829424),(1262,2031745),(1263,1472705668405592098),(1264,1085494517078286505),(1265,7637843854910089724038),(1266,120410617798795),(1267,138548934582331),(1268,13208413754460270542886),(1269,139104396075189),(1270,8633787858466026315806),(1271,8929278060856559296542),(1272,1053905541636317280),(1273,16309330130),(1274,13355924648406880313355),(1275,16174620839),(1276,16711983288),(1277,3481969),(1278,1121528814205984944),(1279,1085494517279801480),(1280,139103993151661),(1281,127007485706375),(1282,120410080493651),(1283,8080619762471717273746),(1284,3039543),(1285,905332389169143944),(1286,1896078671618916402),(1287,1121529913046376658),(1288,792358094423645471338249256992),(1289,1338785127390257708630002326650886),(1290,163423802844818827630396653574),(1291,133605360902291),(1292,1117021357562339383),(1293,139104932921525),(1294,1090000317138518221),(1295,136349642858551),(1296,136905372410025),(1297,8043492043707663343646),(1299,11806492734450561318944),(1300,1139543212648317098),(1301,104576031423286146071388186),(1302,139104597450987),(1303,13651108582383788974135),(1304,599232500292500700848365093064),(1305,16980082805),(1306,16980476085),(1307,11585073225236054728730),(1308,16980541549),(1309,13355960682153647882282),(1310,139104596959389),(1312,282276323961615262142807162898),(1313,1612416766616289350),(1314,1058466323049865370),(1315,139104932765884),(1316,131953073455153),(1317,13208990287230585815110),(1318,13208413754460270772294),(1319,118211393167510),(1321,3449191),(1322,1040449725315760270),(1323,13892804747),(1324,118211393175753),(1327,623994928667413969166757707983),(1328,120410952933523),(1329,17531343043977814615539722),(1330,16710967353),(1331,9187577558973267345608),(1332,1914089222441615402),(1333,1135044011537268948),(1334,16980475965),(1335,1121523315976249510),(1336,1035946125889749192),(1337,623996742166823858302160109778),(1339,133605361377430),(1340,129207314784410),(1341,133605361361050),(1342,16712106153),(1345,133605361377482),(1346,4722888963654916227154),(1347,4722803383716721393696),(1348,4722789871818260496410),(1349,1085496717980950733),(1350,225330477507074490447171829766),(1351,1099011915513651410),(1352,1053962723422486732),(1353,232749654376493142173167042574),(1354,127008761233513),(1355,7505387856700126030729720984199195),(1356,9002979499001490104468),(1357,28110846098317551004565532),(1358,136905372786864),(1359,316941969755201819257287737366),(1360,225331384349017657608356577286),(1361,4722789838828884672534),(1362,16174678121),(1363,931043344366741608341088960596),(1365,2454431560583041301546289728946210),(1366,86441664356061815668711446),(1367,564565645462391544464620978314),(1368,1040449725517127830),(1371,1139539913509298381),(1373,1292563883072307222),(1375,38689094571355955815170065),(1376,136904701657257),(1378,1035945575932575944),(1381,86441664482175249685929998),(1383,871548476862227118711013711904),(1384,94904698711896048877920306),(1386,38689094625413994817773590),(1388,127008023060630),(1389,1089998118048161993),(1390,6775131975356348764950071230414920),(1391,127008761307271),(1394,127008023109779),(1397,130306826453197),(1398,1098995421160906905),(1400,118211594076231),(1402,13893189767),(1403,127008023109715),(1404,851282596369686674),(1405,5903647234054167822471),(1406,53199119357155448965939336),(1409,70126220951341723301773511),(1414,1040455772629418119),(1416,14429085719),(1417,11437373169657520209951),(1418,12322848430735546228806),(1419,8707921672962785788108),(1420,139104530301141),(1421,4722803383716721328160),(1422,100949475365906288218857546),(1424,67963555842068352477073370509482319890),(1425,127008023134415),(1427,112443752355270242096283730),(1428,1666447868389384242),(1430,120410281820299),(1431,1414162721943052317),(1432,133605831123122),(1435,1053962173465329862),(1436,13651576987533643243570),(1439,1139544862251368652),(1442,1764777633323384433049583675916298),(1443,6937420966373282454330931436748870),(1444,576512433108418592),(1445,12507189738243388162054),(1446,98967724851368),(1448,7627077366491404415415201427030088),(1449,14698102859),(1450,14698102867),(1451,14697521179),(1454,118210788843673),(1455,1094504467595583690),(1456,576512433376919584),(1457,8486466158039729242251),(1459,139102516830396),(1460,1139544862318100653),(1462,6937391252185562137352696987500616),(1464,14430027799),(1465,1085494518957547718),(1466,1666466560019808338),(1468,8560329705972183711912),(1469,13577380161131920351249),(1470,76473450479738995181469900),(1472,277330306866150144393414508578),(1473,1089990971021189321),(1476,1139543212648358089),(1480,2068998919981883390543564107759622),(1481,9335174029561348923596),(1482,14698496027),(1483,9335174027361922941128),(1485,139103992914077),(1486,75264524642109967228846280),(1487,1679871251264634914),(1488,16711614581),(1489,16711065657),(1492,1139547061408858324),(1493,38689574254288856049926223),(1496,1044962122311327951),(1497,9335146994218279608473),(1499,901329760518984575619112189995),(1501,1630433372470599754),(1504,136904768422005),(1508,136905372827817),(1510,129207784562827),(1511,1085494518957662409),(1513,1139547611097555113),(1514,1089991520709894349),(1515,1666456664415027250),(1519,13892698187),(1521,454634856384087294663106886058077541941314),(1524,127008022667399),(1525,132506990485703),(1526,9298280542513911333065),(1528,7564079388915934544008),(1531,13651113095329265180691),(1532,132506923630797),(1533,103367400751573946060759059),(1535,9187564044325960188108),(1538,1103507267192979656),(1540,851282596570955932),(1543,76473745650166571388731592),(1547,1121530463137849543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2fea1bec37d17d9 0x141c56546ad8a0e 0x12b627e84ac8ddf 0x26ba16fc1cb05bd) (w 0x27cc3bf470f8cae 0x1dfe1b68a408ecb 0xcb2170c38305c1 0x19444af432d8a02)) (q (w 0x65e0de81968707 0x24ca0dec9d90ff1 0x13fc102478f8caa 0x13fe27d8850840b) (w 0x2eaa387c4fb0e1d 0x19442c247dd8a02 0x198c33c807a8b0b 0x1fe6447885c8cf3))) (q (q (w 0x189e59886270bf5 0x1fee49c85251605 0x138a422c51d0a79 0x151c101485187de) (w 0xecc255485d8066 0x152c1ba857c911f 0x165403082389267 0xc9c2b1495d8b2e)) (q (w 0x1eb421d88ae864f 0x24c04786c68877 0x165c39f85c48ac7 0x44009875c92bf) (w 0x154247ac8f5001a 0x1b4460486190c2 0x16324b3c8e711a2 0x1214253497787aa)))) (q (q (q (w 0x16ec3108b6892fb 0x4400981d28c43 0x732296c52d001a 0x121431249858026) (w 0x26361208a628c4b 0x18ca362c6970d89 0x24c1ca49af8aaa 0x26ee23386d2872b)) (q (w 0x4b6097812d0cd1 0x1b7a06dc0db0cd1 0xe3c401412f8156 0x204c013880e9397) (w 0x274614982d6804f 0x1e823e0c3550f81 0x1dc23d0c48d0216 0x23bc0098011001a))) (q (q (w 0x4c00681ce91df 0x44006882693e7 0x1fa2458c8b10026 0x159c5bc4a258262) (w 0x2906306863c947f 0x294645783d511a1 0x1f22512c13f1449 0x129a3e4c0ed01ba)) (q (w 0x194c58d4a5b81ae 0x4c00689a094bb 0x194c4a74a758022 0x4d409f87d894ff) (w 0x1f0c06f88709503 0x237c53a40df8f92 0x4c00687268f93 0x216a476c8ed0022))))) (q (q (q (q (w 0x119c270485b8026 0x2aa607682d894eb 0xd8a559c5c9094d 0x76255ac2ef034e) (w 0x73a159c2090566 0x277255cc0f90206 0x259a55ec99f0c36 0x113410b49678e22)) (q (w 0x2b0e32388ce842f 0x2d22563c00f0549 0xc244584ac985e2 0x94c0514acb860e) (w 0xfd42ce425784ae 0x2b3e2608ace959b 0xd8a569c1fd1619 0x7c0fa4ad7937e))) (q (q (w 0x24d6300893495c3 0x10aa571c08b0141 0x2145014ae780de 0x199434f81f49407) (w 0x25ae203896a95d3 0xf82577c74f0b11 0xfc40cc4af387de 0x2bfe1f78af48333)) (q (w 0x18f2580c13b0cb9 0x18fc4df463d8ace 0x7dc5374b0385d2 0x152a582c52514df) (w 0xc1c31f4b078aa6 0x13f40d78b609613 0x16bc1f2859a9617 0x16bc1f4859a961b)))) (q (q (q (w 0x1b240c18362961f 0x60e33a86c112da 0x1b0258fc1af1181 0x201445f86b9027e) (w 0x17fc59884708d73 0x2c96074865c88e3 0x7b4595c22704cd 0xd0c1a2882a9667)) (q (w 0x2cee2b58946966b 0x26fa59ec5bb0c91 0x4ba5a0c2e911ee 0x183456b4b43887a) (w 0x23432786470da2 0x25b256bc8c10cb6 0x2caa5a4caa30622 0x196c5b04b4f80de))) (q (q (w 0x2d04197808d1182 0x1dec107863296b3 0x197456486750cca 0x38c19883330276) (w 0x2d6e32a8b4901d2 0x1b7422b84eb09ad 0x83c34b81d90e06 0x1c6426084bd0c66)) (q (w 0x19d43c689590ef6 0xe125b2c6551592 0xff44ca88ab02ae 0x197436e804300ee) (w 0x83c037866503b2 0x130425e8633031a 0x193c4ac877b0d22 0x230c44e8ac90cea)))))) (q (q (q (q (q (w 0x22fc50b86551052 0x38c0748b5b16ca 0x227404688c11692 0xccc32a85e31052) (w 0x23344df8ad70662 0x191c300860d0c26 0x22245ac880510e2 0x183453e48c3919e)) (q (w 0x26fe2768116932b 0x196c0468b4116c1 0x233c3f383351182 0x24a2461c8c31112) (w 0x9a404688c10cb6 0x2d0623e860a95af 0x19725a4c69f0cc9 0x1cf407180e9008e))) (q (q (w 0x2d6609f892d0c3e 0x23243d484410649 0x94c415827d04f6 0x2b0c30d86490b3e) (w 0x230432d8ac9119a 0x9a443888cf011a 0x196c4604325865e 0xc961928ad68f53)) (q (w 0x232c1498b030305 0x29f4466418390e2 0x191c59a81830caa 0x1d9c0958b388307) (w 0x1ea435c878d0d82 0xa4c40281830c02 0x23444488711196 0x7b416a4183919e)))) (q (q (q (w 0x1bc11382ed04ce 0x2d6430f873d0cca 0x1af44a18671027e 0xbb437446b98c9e) (w 0x11c13382df03da 0x38c074822700de 0x4ac551873d031a 0x111435c88bf09c2)) (q (w 0x19c435e85ef0be2 0x1e344a1864f0ece 0x232c1498829113a 0xcc432386010f52) (w 0xc940c1832f0666 0x233c4388889011a 0x1e320c1c8c3100a 0xc6c4ce8325811a))) (q (q (w 0xa4c40281310d73 0x1ea419a88711196 0x222446181830fce 0x1ea63008b288307) (w 0x60e4028b1f0305 0x191a3f3c6011459 0xa4c36048298c1a 0x60e1aa81829057)) (q (w 0x1592438c4ed1635 0xef629e8541077a 0x2c020c1c18310ad 0x23063328565826e) (w 0x1152461c0e31649 0x16e41c248cd8e0a 0x17bc5a085f29587 0x1a6c3bb851f15af))))) (q (q (q (q (w 0xae2580c6650cd6 0x18142f742b98a4a 0x2c0e39c81d90a3e 0x191a592c0c70549) (w 0x16b42ee46138c26 0x19ac240817c9653 0x2c2e32d8b0a82fb 0x132259ac52510c1)) (q (w 0x166a264c6990e2a 0x2ffa59cc24b04a6 0x16f62ee85df0b7a 0x2d060c1835110ad) (w 0x191616182bf0c89 0x4925acc51d0be5 0x120430441258082 0x16aa304c6330c6e))) (q (q (w 0x100c2d547858f0a 0x2d6e2b485de8807 0x19025b2c61b0c8d 0x1d342c64b6b85d2) (w 0x271a5b7c51d0f1a 0x248632a85551242 0x1f82267c2fd099d 0x1d43774b7785e2)) (q (w 0x198c341814696f3 0xc8c2b9887c828f 0xda41b6849e8d07 0x2e16137836696ff) (w 0x2aec3c04b8785da 0x1b1419d4abb81da 0x1992362c2ad0677 0x1e40a34b8b85d6)))) (q (q (q (w 0x15dc320414780ee 0x2a7a5c6c3850aef 0xe261c484b30866 0x247c3d384370f65) (w 0x287c10e87c2923f 0x37c07087bc843b 0x444f940df891a 0x27ce30d8b0881c3)) (q (w 0x287e38d849109ad 0x2a7e14082830b99 0x2a1c4a18a1f1545 0x216e479885a943f) (w 0x1e8a584c437129d 0x2d825c7c7b705e2 0xfd42cd4b9985e2 0x2e9e32e8754974b))) (q (q (w 0x13be27884ef0dbd 0x13c63fe8b991029 0x190250fc13f143d 0x3b44394b998ace) (w 0x19c428748bf917e 0x2eae183852c8a1f 0x2c6c38c83ff09b1 0x5ea1ffc4eb0f1a)) (q (w 0xaf42e6478d80d2 0x2ebe09f886a975b 0x1e325dac06b02ed 0x2e4029478d868a) (w 0x34408f40b9881e 0x3441a181789773 0x5540a88826977b 0xf5e18083d6977f))))))) (q (q (q (q (q (q (w 0x2532079c67f01e5 0x48a33fc5b5068a 0x15d42ef494d81a2 0x27a5e1c2830aeb) (w 0x2e40bd4bc580ca 0x6d40dd87988173 0x13640ae84d68f33 0xc1c308863e82bb)) (q (w 0xbc425a8636978f 0xe3c2a04bcb8cb6 0x2f4602386668a83 0x22ea5bbcb770fe5) (w 0x23d25ecc86f05e2 0x4a247ac32305e2 0xd0c3fc4bdb81a6 0x6d41054bdd868a))) (q (q (w 0x3400987368417 0x11342f94be18022 0x196c1054be58526 0x96603482588417) (w 0x21625ddcbbb0bb5 0x14b254ac387152a 0xb845c64be78612 0x2fb622486d4971b)) (q (w 0x136a30bc4ed0c2d 0x3825f7c13d07b6 0x87e10f824b8496 0x185e44986170fc5) (w 0x2fce2e6801308e1 0x224444a89af1131 0x2fd62e68470935f 0x205a04dc09b081d)))) (q (q (q (w 0x2ab25fdc89b0c3e 0x6e43de4bfd834a 0x14b45fa4bff835e 0x23c45f04bf58026) (w 0x1f14262889891e3 0x30061f7878697c3 0x612601c5cd139d 0x16b44ae41858906)) (q (w 0x2fee5fd88dc980f 0x302e44d813f11b9 0x268a4b2c3f312c9 0x1d845918adb0332) (w 0x24cc29a83a90326 0x4400689848327 0x261649e888a8333 0x612311c97d0c45))) (q (q (w 0xe0c3bd843d087e 0x155433a8a7f150e 0xe0e099888a830b 0x22224bec1cf0b39) (w 0x1702606c7c5096e 0x2542b1425784ae 0x158e07f87a0812b 0x37a159c1c50565)) (q (w 0xd045ee40df8596 0x141628287488683 0x2dea2e0c5011295 0x13dc4df47498cb2) (w 0x13f627e8bfc89ef 0x2b3a281c50317dd 0x19444e344fb89f6 0x7960f286208f43))))) (q (q (q (q (w 0x2632310c1c714c5 0x141c40c494b838e 0x141e28389b69033 0x284a4c6c89f1535) (w 0x79c2de49b78392 0x1bd628086f48b7b 0x28aa27dc65309f5 0x195456449bf8a02)) (q (w 0x284e14085bc938f 0x572515c3451679 0x10e4282415d8a02 0x298e12780e08a03) (w 0x22724e5c9cb1019 0x12d44464ac996fe 0x12d446748899112 0x8c27c4acf91d6))) (q (q (w 0xe1c5b844f98a7a 0x166c12e8428967b 0x1c4c10c819284bb 0x23920c9cbb10fbe) (w 0x2dee48588c9096a 0x201a444c8891131 0x257a5bfca81144a 0x10dc2824bb1839e)) (q (w 0x2fbe0dc87c497bb 0xc825fec3510001 0x269c1c2432180fe 0x2b5445649a7873a) (w 0x70c08f4c11910e 0xd0c0094c13819a 0x33401f878d02f2 0x30660e1878c982b)))) (q (q (q (w 0x5d2566c2351599 0x6bc3ec41758386 0x6bc4014c1b836a 0x307e0d7880c983b) (w 0x2f42610c1af0d8d 0x4ba5e8c1d90032 0x1b0421f84790556 0x13dc1b18a8707fe)) (q (w 0x13b4105813510e2 0x1c6c33a86c9066a 0xccc335412f9286 0xaae15085e0826b) (w 0x219a27bc0791519 0xdec44745e186a2 0x72c2f946c188ea 0x18439641c98392))) (q (q (w 0x1cb62268b5880c3 0x2e12360c6c1094d 0x274c1c2487185f2 0x28a412681e4911f) (w 0x28a431349d3980e 0x74c0e781dd03a2 0xe04204857a96b3 0xe0659b842506f2)) (q (w 0x284633a86c91421 0x215ec2bd1351 0x3142ff400186aa 0x6e43cb40c38186) (w 0x6d43a347978376 0x26a628e89768e8f 0x2fb2405c1af1015 0xfd426f4b8588a2)))))) (q (q (q (q (q (w 0x301e02d842a97db 0x17fa611c45d094d 0x137a150c2a108d6 0x116c5384c2587d6) (w 0x30a62438120984f 0x30ae1bf84090f11 0x14be29785310bb1 0x2b942d281d30fbd)) (q (w 0x2b96215805b0752 0x2a42612cc251521 0xbc2a84bed97da 0x802616c62d075e) (w 0xf2c4fb825f004a 0x962b485df0a9e 0x27de1bf84611521 0x2ec60e981db1761))) (q (q (w 0x17ea273c4e71229 0xc2e31f8a7d0616 0x21bc3d1874910f9 0x19d604686748e93) (w 0x241c45e89bf11b9 0x13c604684f0922b 0xb601680290955 0x2b544a480750f55)) (q (w 0x30460468c11011a 0x30be046813f09ad 0x22ba618c0750f71 0x6bc4714c1d983a) (w 0x30d60d788069867 0x2512619cc33101d 0x1fa24a2c9bf011a 0x2a1a61bc8070346)))) (q (q (q (w 0x2340004a87811a 0x30e630887628003 0x1e5c3e681b70f59 0x1e5e0468bfc836f) (w 0x1ec25fecc3511a1 0x7bc16c4c3584e6 0x2fc16e4c3b85e6 0x299e1958a6685bb)) (q (w 0x30f631d85430bf1 0x29a016c02d15f5 0x10dc46b4afb807e 0xe944ba4c3f915a) (w 0x1fac0d1880892eb 0x2fc2ff4c419836 0x62a621c4a70bea 0x2d6a4d8c08d1362))) (q (q (w 0x3e40904b5b84fe 0x10dc4084c45819a 0xbdc3324c479006 0x24a604689289893) (w 0x1fe25b0c08d16c1 0x2bc2140c2810506 0x7f42a84af1888a 0x7ec2a74c4b875e)) (q (w 0x146c3c341fb875e 0x269604689a4989b 0x21524e3c08d138d 0x6bc40a4c4f869a) (w 0x6bc3fe4c5191d2 0x2345444c5390ea 0x288e511880e9513 0x300a62ac5ad0c91))))) (q (q (q (q (w 0x7b41334c038a5a 0xb64134806f18af 0x1a4435e8367031e 0x62a62cc08d0da2) (w 0x2340c7418b811a 0x125e0468496831f 0x145228cc08d0a31 0x2340c64515811a)) (q (w 0x6460468190831b 0x135a26cc08d09b1 0x23426a44d7811a 0x145e046851689ab) (w 0x127a24ec08d0939 0x23424d449f811a 0x136e04684da8937 0x260a24cc08d0931))) (q (q (w 0x23420e4983811a 0x107e046841e883b 0x108220dc08d0835 0x2344a44421811a) (w 0x2a4e0468a929293 0x1df2556c08d1559 0x2344b6477d811a 0x2566046895892db)) (q (w 0x250a327c08d0c9d 0x2343c84943811a 0x2b760468adc8f23 0x1cf2590c08d1641) (w 0x2345a3473d811a 0x2a8e0468aa2968f 0x2f8a58ac08d1629 0x2345b64be3811a)))) (q (q (q (w 0x253e046894e96db 0x59a08bc08d022d 0x2345424167811a 0x53e046814e950b) (w 0x68258dc08d1635 0x23453f41a1811a 0x29760468a5c94ff 0x287a5b7c08d16dd)) (q (w 0x2341ff4a1f811a 0x1c26046870887ff 0x82a55fc08d157d 0x234415420b811a) (w 0x61604681849057 0x162010c08d0041 0x2345644059811a 0x2c260468b089593))) (q (q (w 0x2b5204bc08d012d 0x2340974ad5811a 0x2360468a10825f 0x1272287c50f1285) (w 0x18445f94a118e22 0x2ce42ee4145828a 0x9e44194b398b62 0x316e12d883297e7)) (q (w 0x2314406881910f1 0x317603a818e918b 0x175c2ea8249064d 0x31861f189a298bf) (w 0xfbc29185a50fbd 0x99c4194c638752 0x318e1f88c6298cb 0x189259ecb3d083d)))))))) (q (q (q (q (q (q (q (w 0x319e3b18b990586 0x136a634c06502ed 0x130c36f4c6b9622 0xe1c20f44bf897e) (w 0x31b61f887348987 0x1d7c28b84070ba9 0x3012637c43d0e52 0x3016320863f0ae2)) (q (w 0x18fc173834b046d 0x10bc2758516846f 0xd2e098818c85cf 0x1ed2638c0d90cd1) (w 0x2cc36a4c7384fe 0x11a45584c7588f6 0x13762dd84dc9563 0x7e42b583010075))) (q (q (w 0x7e630c87628077 0x31de40d82531539 0x2192193c211064d 0x6bc63cc81306aa) (w 0x31f6348864e98f7 0x1b225e2c07f1789 0x239a1b0c3610cea 0x52c0bb4c7b98f6)) (q (w 0x19540464c7f80ca 0x195c0da812e9903 0x320e2268a88825f 0x2052642c44d09b5) (w 0x9f44194c87845a 0x16ae5d385aa9913 0x1be637c86910319 0x2fcc5d3c65b0f91)))) (q (q (q (w 0x190431f8573157a 0x18ec55e8ba69917 0x267c28985710b76 0x16e43228ba68a27) (w 0x267c10d8513070a 0x1ac44ee8c8b0656 0xe142dc85d90c72 0xcac4cf821b0a26)) (q (w 0x2b0a289c9dd1916 0x144c2ef85dd0ae2 0x144e4cf89dd0656 0x18e632d865911c9) (w 0x1cbc5d345138a26 0x186431f8a7d057e 0x267c289863913ba 0x18e4323899e8c73))) (q (q (w 0x267c28989dd0c32 0xc2418380e08a27 0x191614988948c73 0x16ae11582290b55) (w 0x18ea358c35110f9 0x267e3b1872f8536 0x1422237ca3108dd 0x1072346c41d0d1a)) (q (w 0xf3409586f98df2 0x177a4eec4df09c2 0x2c442f84a318ae2 0x4362b9810c957b) (w 0x275c5608bd30a45 0x9e442a4ac38ae6 0x2b0c45885bb13fa 0x20d2588c7630c36))))) (q (q (q (q (w 0x4400685b90a9a 0x31dc40d852d0026 0x2b0c299861b1622 0x1a9a41ac76303f2) (w 0x540dd86a78cea 0x343e48b4d04fe 0x288430d80130022 0x18ec13485bb05d2)) (q (w 0x144c2ef85d90c82 0x26242c34a218a5e 0xc94529874d0a76 0x273c42d851d134a) (w 0x14b42e688ef11da 0x144c2cf85bb0b5a 0x28842b985530a5e 0x108c0d5822c91df))) (q (q (w 0x17bc166838706ce 0x294c3b4853d0a76 0x1a0c33a89a50d92 0x144c31f860106a2) (w 0x273c42d851d0aa6 0x343b88b4d0b9a 0x4c070852d1452 0x171c29785730022)) (q (w 0x1a9c0dd87c88847 0x9fc00a842305d2 0x4400688ed169a 0x15cc29785130026) (w 0x23bc2ee82691442 0x108c5f985dc8847 0x2522211c30311de 0x113424f45738a26)))) (q (q (q (w 0x774231848a8b9b 0x20d421141dd858a 0x108e2898b60858b 0x144c446897f0fd5) (w 0x1a0e289867488c7 0x2c6a42dc32f0845 0xd4442a48ed8a26 0x12a44554855858a)) (q (w 0x25b41c380d7092a 0x18fc2a982e90a76 0x11144d28a530c76 0xa4c2f785f30c02) (w 0x21bc4d287691166 0x144c162883510aa 0x12546278886892b 0xa9224ac2c51172))) (q (q (w 0x2b2c0638b69067e 0xc2c2fc85fb13e6 0xb1442a88f70c1a 0x22e428e84948617) (w 0x22cc2bf85270616 0x22d2185c835058a 0xcfe162830b145a 0x19241268bc91161)) (q (w 0x16b4514833f0c36 0xcfe162830b116a 0x16b419f81e10a51 0x20d4162830b116a) (w 0x175c33a875e8617 0x1a9c4fd8980867f 0xeb404844958f22 0x904027840107be)))))) (q (q (q (q (q (w 0xc7c18d8c2f09b6 0x1db43b586730e36 0x1cf2027c13f0be6 0x144c19243ad8a26) (w 0x12a23b5c7190953 0x20d62f9876d8ece 0x25b242ac5131285 0x23be14988ab8a26)) (q (w 0x2a124c0c711093d 0x1c4442a49898a26 0x1936326832493f7 0x28860e381cb0b19) (w 0x136c0c88419093d 0x2a1628989288833 0x2012561c9990f21 0xdc0524805869e))) (q (q (w 0x20145a04acb8106 0x29a43c84805963e 0x2c46338885494d3 0x2b2c4194b1f8316) (w 0x2d362b585de9597 0x2a1a5b4c06b014d 0x1d3c3c84ba78a26 0x2f4e4ad87909793)) (q (w 0x10a421583e30a21 0x30be22085168a23 0x2482627c4370a31 0x2e02490c6010b3e) (w 0xb341de4b81841e 0x190416187629917 0xf545344c8d8ace 0x323e289864e94d3)))) (q (q (q (w 0x60e0c1834d10ad 0x113442bc3d509b5 0x3246439886f10f6 0x1b524b9c51312e5) (w 0x3f405784790092 0x6438d83ff022e 0x2a8c4a18671031a 0x2c6c54383bf0262)) (q (w 0x641148a14822f 0x2a8c0c6831d008e 0xc944ce89430ce2 0x11400e8666877f) (w 0x1b7a27fc91b09fe 0x1a3250ac4af0966 0x10c436f468d80ea 0x144c4a74a87886a))) (q (q (w 0xe3c50889429927 0x325e28989a4992b 0xd8c135826f1891 0x2a8424b4c4986ca) (w 0x326e0d788e49933 0x22dc48f83d50d19 0x25fa64ec7b31202 0x43c39b4c9f8346)) (q (w 0x1db42f741098212 0x16365e4858c821f 0x81424e88bf100d 0x328617888989793) (w 0x25ca651c5130d4d 0x1bba4b9c88b186e 0x30de43f881318f6 0x329646b813f1129))))) (q (q (q (q (w 0x1cf22c6c5130b19 0x161c451473d8526 0x2aa451c36b06de 0x271c5858ca78662) (w 0x204c1a6889705e2 0x229421e86df06aa 0x130443f8c7b1086 0x2442654c90f097a)) (q (w 0x26ac1c284091752 0x10ac030839d0e6a 0x1f4c13388f30852 0x31ec337877d04d2) (w 0x243c2aa82f10116 0xd4443f851303da 0x31ec65480968e6b 0x1cd443f890f05e2))) (q (q (w 0x27a239ac51306a2 0x1cd4215838717a6 0x239c48785130116 0x2bdc26d47358a56) (w 0x316446c871d027e 0xf342c980d707de 0x64c52a87130a46 0x243c178873511f6)) (q (w 0x21fc289808b18f6 0x204c1a6889706a2 0x136a38ec5c706aa 0x1a245918719088a) (w 0x35c46c892d027e 0x295438983cd18c6 0xd3444b808b18f6 0x31aa344c3551026)))) (q (q (q (w 0x2442389c92d027e 0x23641f1838505c2 0x171c63d88f30e26 0x10ac1ce8429079a) (w 0x193c38c86910e6b 0x22c38e8689064a 0x204c1a688970a26 0x164411d468986aa)) (q (w 0x93e1338061049e 0x177c2ee83a90406 0x9fc29584290856 0xd441a686891212) (w 0x164641982038116 0x1c64348873518f1 0x239c32b83250c9e 0x1a2621583a9112e))) (q (q (w 0x21944e3835110fd 0x1ed4344890f04e6 0x127a2c8cc7b0b22 0x3b409588d916aa) (w 0x21fc40987810f26 0xe1c63d835106aa 0x11e422c46898856 0x165a38ec49d093e)) (q (w 0x1a22126c649049a 0x193c4a186910e22 0x1cd644b88330a26 0xd4443f80ed1291) (w 0x31ec39a806f10ca 0x1cd628980011026 0x167c2ea843711cd 0x24443af832f0c92))))))) (q (q (q (q (q (q (w 0x31ec45c86751252 0x1cd639a877d8a26 0x4ec1a888c310fd 0x1bc4a4818d10ca) (w 0x174c10885910cca 0xccc19886490b3e 0x24443af8691065e 0x19d432786a71252)) (q (w 0x204c63d8843114a 0x1df428988970002 0x232a2c8c7351196 0x80e101808b0d12) (w 0x26dc33282eb1625 0x1e0403b80790aca 0x31ec42188a5186e 0x1a2643f80011026))) (q (q (w 0xbac0ec84ff11cd 0x25b227fc843114a 0xcc418886651186 0x138c1e684ff06c6) (w 0x2294095813b026e 0x44098c7b1086 0x250c37b86750d92 0xcc40ec44ff8a26)) (q (w 0x26dc333831b0e6b 0x63407180e900ee 0x193c33986911546 0x13fc46c477d8a26) (w 0x80c45c877d027e 0x193c4a186910e22 0x204c63d8843114a 0xd4443f85130002)))) (q (q (q (w 0x9cc13688650f6a 0x80e44b859104e2 0x10a4215885d049d 0x9fc04585df0bba) (w 0x31f430f424f86a2 0x2424127883289ff 0x23040c645918406 0x3a417582ed0666)) (q (w 0x252435389290d22 0x243a3e9c5130c9e 0x217617482f11732 0x6a4271846918d9) (w 0x232c46c812b094e 0x35c076861f031a 0x31ec32789490d22 0x187e28980011026))) (q (q (w 0x230c18d83310cc9 0x15945c548c18312 0x26dc4608aa312da 0x2306289864f0ce6) (w 0x230413583331251 0x144c33a86c9170e 0xd9a4a4c07100e6 0x252430f4a5590ba)) (q (w 0x204c63d8843114a 0x20cc1a8887f0002 0x16462c887b5112e 0x187e1f982350b39) (w 0xd8c48789351459 0x14a4197885d13fa 0x251c514855318aa 0x98413289110b5a))))) (q (q (q (q (w 0xd4443f851318f6 0x251c2848c7284c3 0x18cc27085530256 0x31ec5168601090a) (w 0x1b2434380011026 0x232a365c6cb1262 0x2364389c7930e26 0x21740fc890f0d96)) (q (w 0x144c000881318f6 0x28a4294835110fe 0x1a1c2d6859b079a 0x2ea20fcc6c90e2e) (w 0x14a42d681f91036 0x9a452a41f99452 0x1b2e2898c7b128e 0x99c4878269144d))) (q (q (w 0x7e436585450ace 0x144c63d8a290a52 0x2ca20fcc35110fe 0x98445c81f904b6) (w 0x7e641989091222 0x4fc46c845b1521 0x2294344877d1196 0x44098c7b1086)) (q (w 0x193c35e86911172 0x9861bf887f0a26 0x162c0958b5311b1 0x8fc123831d14d2) (w 0x1d343278673048a 0x2d9c253431d864a 0x35c488832f1196 0x83416c83631552)))) (q (q (q (w 0x31ec18e8261040e 0x240c45c80011026 0x193c35e86750d92 0x2302130c87f0a26) (w 0xccc176807700f2 0x1b241b283670fa6 0xefa16cc5130cea 0xb643be81d7048a)) (q (w 0x193c348818b01c6 0x98416c41d78a26 0x440988b910fe 0x986452884318f6) (w 0xb6413489db1221 0x210c63d80011026 0xf543894545914a 0x1a26000881318f6))) (q (q (w 0x83416a830f06c5 0x243a365c513040e 0x23cc17482f1180a 0x75c1e883128e27) (w 0x18cc25e855b1556 0xc943a6877b011a 0xcbc32386010662 0x144c33a86c906c6)) (q (w 0x234518890e811b 0x2f3c47d87131222 0xc744738a9108e6 0x23642ee859f0a46) (w 0x23cc13083850d12 0xb6413489090a8a 0x204c432835110fe 0x22944218c7b0002)))))) (q (q (q (q (q (w 0x193c34889430e36 0x80c0fc89030a26 0x23644b85911172 0x1a720ebc3ef0449) (w 0x130c25541f9817a 0x89606e8ad48407 0x313a130c1c31391 0x69c404431397c2)) (q (w 0x32520d3cbff0f9a 0x27c4470431d8a26 0x1c345aa849a864b 0xe3c2e643d1934a) (w 0xed61da88d48987 0x11d22a2ca1110a9 0x164631f855b890a 0x23922e6c80b11bd))) (q (q (w 0x43a21dc91f0876 0x43e409880d13de 0xd82344c08b0855 0x7f41ba43618a26) (w 0x1a7625a851483fb 0xb12389c45b09c1 0x2140ab47178822 0x14c62988a628efb)) (q (w 0xea3dac60d0bf1 0x6fc63f403b8506 0x202e32b8c2e8fa7 0x3092409c657189d) (w 0x27945f6484393ca 0x21fe32b8c6e90bb 0x15ea32ac65510e1 0x2d8c562452f8a5e)))) (q (q (q (w 0x1a560e386948af7 0x192232cc6590cdd 0xb1c0ee466f8b72 0x21c61b68c7483bb) (w 0x2e1244bc48d1791 0x196c04b48a586da 0x16ae0e385aa812f 0x821b2c51306c9)) (q (w 0x195c58440218ca2 0x195e17887fc8ca3 0x1f7c1d480090b49 0x28941c1400981aa) (w 0xe0e618881681ab 0x2344528813f0d19 0x17f22d2c7ad0822 0x2fbc44642dd85ba))) (q (q (w 0x196e3078c3c8bfb 0x1762346cc1f11c1 0x1cfc2d785dd043e 0x1f2c06e8872843f) (w 0x205c60589148bb3 0x594028817e8f97 0x4fc443405182d2 0x215a0b2c803115a)) (q (w 0x89444648b9827e 0x202446888750f9a 0x236656382389197 0xa8e23582a30bfd) (w 0x223202bc05702d1 0x202445788e30b4a 0x6b421c8b1a82d3 0x169664d8810835b))))) (q (q (q (q (w 0x237e0cf817b1881 0x2394474892702c1 0x195c40a416193b2 0x23ce650886a91cf) (w 0x23ee43e82f11215 0x242a10fc21f16f9 0x240e45d88e90ca2 0x2426414825503c1)) (q (w 0x1e6e40882730f35 0x226a064c0f90191 0x185451e490f93ce 0x1460288178922b) (w 0x16720bcc38f092d 0x1cf2298c5950a62 0xd4c1d8491f8a26 0xc7c1498910924f))) (q (q (w 0x21e4076880c863f 0x1fac0d987ac9223 0xfd40ea41b38f32 0x1e6621b889483ab) (w 0x14c62928ac10a61 0xc249ac27d05c9 0x74c2ff40318c22 0x129c27085c9017a)) (q (w 0x2a0c23386d307ea 0xdc0e081208c23 0x10041b58be29293 0x254448849a58836) (w 0x272c24d84970bee 0x8fc34a4951892e 0x272618d83190096 0x27661ce8c0714b1)))) (q (q (q (w 0x2d024f2c66f0709 0x217a4f3c4b51376 0x2bf24f7c27704f6 0x1b2041c083006e) (w 0x254419406d93f6 0x129c2a3823693e3 0x8de08283050956 0x27ee43d8a271209)) (q (w 0x320a3eec5130fb9 0x144c3c849fd8a26 0x482508c95b0f23 0x1f8a160c1270582) (w 0x289444581331502 0x289e19a87e4944b 0x19c443785090f45 0x2956551894301da))) (q (q (w 0x21ca531c05b081d 0x26546014a69975e 0x2aae13e8b3a9503 0x1fc21c8c3910e39) (w 0x268a562c8110346 0x14ea4d1c6af15ca 0x144c08b44f989f2 0x12cc277411789da)) (q (w 0xdf2563c5171276 0x82429e437d8bc6 0x16d412642118422 0xcac15f8c02849b) (w 0xcae41488f7132a 0x2cc24cac5250185 0x1f32559c45d1566 0x1faa3ddc7bb036a))))))))) (q (q (q (q (q (q (q (q (w 0x6c63dd81b90362 0x1eee449851d1121 0x253a4abc95710f5 0x144c5614ae5896a) (w 0x2bde58881909587 0x2042195c9090655 0x107a484c7b30356 0x144c5724b0980ea)) (q (w 0x20407d819c95cb 0x2c6e09f84da81f7 0x1cb44074b23889a 0x259a5aac80d100e) (w 0x20ca4a7c943129e 0xd4c0d349678126 0x197e014865e96c7 0x27a17ec2fd1771))) (q (q (w 0xf5c0064b6780d2 0x31042e682fd16ce 0x249c042803706a6 0xf2a042c101033e) (w 0x2d8a01ec3a1007a 0xfcc4b14085810a 0x19c03080628203 0x18e03f8a5707ce)) (q (w 0x15f2033c2730d4d 0x82111c3c90446 0x1f40ce42fd896a 0x14b40ca43a18296) (w 0xea44d141998332 0x129c16e863e8793 0x8e216ec45d0c1e 0x16bc59c85dd04ba)))) (q (q (q (w 0x2be211ccb0d07ca 0x18343da85fb08d6 0x41c0ad81d284bb 0x119c53b84e10216) (w 0x6fe0df83a08217 0x128a12ec25d1051 0x42c50343a1982e 0x128a085c4670d0a)) (q (w 0x310a1e5c3850cb6 0xa8a1f2c4a30a86 0xf9625183e50a86 0x71c0e589771075) (w 0x238c4a288ae87cf 0x219c1aa88148b9b 0x144c0d580668c1b 0x71c0e5858880cf))) (q (q (w 0x2361a6808c8cb7 0x1b220ebc1d71801 0x2bc26d46a78d06 0x250c38d81391546) (w 0x236046886490cf 0x374551831105ad 0x1c22327c64f0d7a 0x39420c47098a26)) (q (w 0x124c20f4419889e 0x21963288437089f 0x2e0225fcc71097d 0x24c21649278782) (w 0x1702049c3ef0756 0xc444b643ab9586 0x25162898aa316c2 0x258e1bc85b90a5d))))) (q (q (q (q (w 0x2a5a4b6c51300b1 0x138422284e3079a 0x18cc1af85d694af 0x1d459e8c5c9547) (w 0x218e431808c95f3 0x135e286849109ad 0x2c3627484eb1389 0x1f063e687c117fd)) (q (w 0x23216ec2dd0709 0x2d5c326467b8cf6 0x21ba39ec2930e7a 0x22ea59cc7a300ea) (w 0x146259ec7b700ea 0x14cc5d646538ca6 0x17fe2ff808c8a67 0x2324fbc9f70119))) (q (q (w 0x27e45c649939326 0x2d5e35e8c8e93f3 0x328a213c4270119 0x2b144944b618f36) (w 0x24a6289889512e2 0x2d8e63b8c390331 0x88c2be82210251 0x175c1af80588447)) (q (w 0x19d43af855d086a 0xe2427740598a26 0x144c03c8189025a 0xe00183908abb) (w 0xcfa1c8c1af13dd 0x144c55f433f8a26 0x29543778a688ceb 0x250e28989430ce2)))) (q (q (q (w 0x224220cc1390831 0x272255fc895149a 0x2726106829305d6 0x232119c2331029) (w 0xa7c046446788ce 0x185630a808c853f 0x2322fdc5fb0119 0x149404645f98bf2)) (q (w 0x148e2f185228a4b 0x11d21b3c51306cd 0x144c28c44758bc6 0x145628985148a33) (w 0x18da31ac5130c69 0x144c31846378a26 0x18ce28986328c63 0x23222ec45d0119))) (q (q (w 0x1194046446188c2 0x11b6236808c88cb 0x1752235c46b0119 0x144c2e845d58a26) (w 0x174e28985d28ba3 0x23228bc5130a2d 0x144c1b1460f8c1e 0x175e28985d686c7)) (q (w 0x29aa294c5e30a51 0x29ec0464a6b8bc6 0x1d963b2808c94f7 0x2323cac5130f29) (w 0x144c4a041e183c2 0x2c6658c808c9283 0x2323cfc5130f3d 0x178c5d44a7394e6)))))) (q (q (q (q (q (w 0x1d5e2f1875696cf 0x23248bc9170119 0x144c4ac49399272 0x2d462898b5092b3) (w 0x2a9a5c2cbb30119 0x2cc40464aa78a26 0x2d7e5af808c9663 0x11ca56dc5e315b5)) (q (w 0x178c3c444738bc6 0x2e0e2f18b828f13 0xcb250ec5e31439 0x178c22f432d8a26) (w 0x297e2f18a5e88bf 0x23250bca170119 0x212404646858d0a 0x33e067808c9093))) (q (q (w 0x2320b3c51302cd 0x189c04649cf939e 0x1fee3fd808c8c4f 0x7924ddc9bb0119) (w 0xa7404641e58bc6 0x1226244808c853b 0x232520ca410119 0x144c35c45f58bea)) (q (w 0x2ad62898ab48d73 0x23253aca750119 0x144c37a4a7794ee 0x20a6414808c8deb) (w 0x23247bc8f70119 0xae4046447188e2 0x182628986088573 0x2dba11ec23d0119)))) (q (q (q (w 0x2c140464b6f8a26 0x13c628984f0960b 0xffa50fc513143d 0x144c5c343ff8a26) (w 0xe262898388970f 0x20aa4d7c513135d 0x144c0c2482b8a26 0x64e2f18192830b)) (q (w 0x232311c5e30c45 0xa840464a8f951e 0xaae155808c8543 0x2b524e9c5e313a5) (w 0x178c6154ad58a26 0x2d665ac808c9717 0x232360c5e30d81 0x310c04640c38186))) (q (q (w 0x2a0e541808c971b 0x2325d4c51318b1 0x30e4046467f8cfe 0x139e273808c975b) (w 0x3042544c5131511 0x178c6334baf8a26 0xb9e28982e69767 0x2325dcc51318bd)) (q (w 0x178c2374bc997ea 0x5160a2808c88df 0x2323dac7b50119 0x178c31249d793ae) (w 0x2f4e2898c9e8c4b 0x8921dfc513077d 0x144c4bf42258a26 0x21a6434808c92ff))))) (q (q (q (q (w 0x1252189c5130625 0x144c62444958a26 0x143e289850e97db 0xf4234ec5130d39) (w 0x178c2c843d18a26 0x2f562f18bd48b23 0x1932087c5e3021d 0x178c2ad464d8a26)) (q (w 0x283e507808c8ab7 0x23252ac51314a9 0x18440464a819502 0x14c6298808c8c23) (w 0x23248ac9150119 0x178c18f40318062 0x13fe28984fe863f 0x2b1a4f3c9e70119))) (q (q (w 0x7540464ac78a26 0x232e28988ca83ab 0x27ea151c2a30119 0x97404649fb8a26) (w 0x42e085808c84bb 0x232309c6130119 0x144c2e64995932a 0x6b628981ac8b9b)) (q (w 0x2321e5c3cb0119 0x2acc046432b8656 0x2fbe611808c9567 0x178e28985e3129d) (w 0x193a1f2c3e50119 0x144c433464f8a26 0x253e59a808c90cf 0x232551c5131545)))) (q (q (q (w 0x144c39e42dd85ba 0x1cf65b1808c8a27 0xd92046cbc70119 0x19941998317047e) (w 0x1b4417682eb059e 0x25c444a43178ce6 0x8de11b8640966b 0x9de13d82770021)) (q (w 0x9ee36486b513a1 0x192432385b90b6d 0x147457745b783d2 0x12d446d4aef8f22) (w 0x111445c4b6391a2 0x20244aa85d4978f 0x155442249559022 0x2d0e21f8b4297eb))) (q (q (w 0x22544468651110d 0x300e17788ee9803 0x642603c7d110fa 0x194443e4c1180f2) (w 0xe601c809c982f 0x21d260fc0491909 0x19407a41b5836a 0x2522611c19d013e)) (q (w 0x1940a4816f01ea 0x4824a4c09f1846 0x20407a881f019a 0xc8a4a4c94900fa) (w 0xfc0a4878d177a 0x67c6298949006e 0x6d60da87e09293 0x6e443a49499292))))))) (q (q (q (q (q (q (w 0x25264a48c258f86 0x30ae3d181bb10e9 0x308c62949499292 0x47c07a8c529847) (w 0x5bc6114c2f833e 0x67c04f8065185e 0x67c0944c23836a 0x1f4040881e8253)) (q (w 0x4a4066808198a6 0x207a094cc23036a 0x484066816f01f6 0x6d4032819f01ea) (w 0x9441a440fb98a6 0xd3c0cb81750693 0x3d403e814b013a 0x6d44a4819f18a6))) (q (q (w 0x46e094811b01f6 0x2040cf80fb013d 0x67c08d8121019a 0x21c4274081836a) (w 0x1f4c07a408798a6 0x314c0a4819d0232 0x20401b81b5033e 0x17e2040cc2b010e)) (q (w 0x2046124087888a 0x3d613f8a308103 0x2be207dc2e91945 0x1d2208dc6870de2) (w 0x1922094c5530ace 0x19020a4c5bb09ba 0x28120a5c26901f6 0x180431941758256)))) (q (q (q (w 0x6d65f58b72832f 0x1ffa1a7c44d0c99 0x2c7a26ecaa90dd2 0x322c56b46f181da) (w 0x1a5c33587730e96 0x108a3a4c2eb05da 0x118a3a5c74914da 0xba447b44638d1e)) (q (w 0xb5c57082d48fa7 0x21cc27f87fc909f 0x9fc41948f790d6 0x19ec05f8a769293) (w 0x2f453b46858d0a 0x138402f89bb103e 0x2f8a502c4671506 0x215447686f7162a))) (q (q (w 0x21b464984af0966 0x28140c184cb0102 0xc8a518c57f086e 0x65463b8b99042a) (w 0x26d40c64215975a 0x19a43808077168e 0x3ac36f89c505c6 0x2e2444149b581ca)) (q (w 0x10144da8477070a 0x207434e84fb0a32 0x132c43b808110da 0x14945458a050306) (w 0x2c640da83849507 0x6d62928a8b0b5a 0x1d942a9837b0ff5 0x2a3c30081b50c62))))) (q (q (q (q (w 0x26e44988497088a 0x270454187290e56 0x21dc29282151102 0x8562088a050306) (w 0x2b9427d842f1369 0x21b440e88811382 0x28140c184cb0102 0x292a395c855132e)) (q (w 0x11ec0bc47658a36 0x22044e0872b0d3a 0x1c4450281830102 0x782395c855132e) (w 0x220c39589b58b5a 0x28c443e821510f2 0x21d210ac87510d6 0x124c43e80810ca2))) (q (q (w 0x1cae10a8a050306 0x14cc005897b0e15 0x11845988a8f0bea 0x1cac5458569070a) (w 0x149443189390432 0x8541c3838f10f2 0x856502818310ee 0x86622484831311)) (q (w 0x21d2299c44d16d9 0x1c2e040886f182e 0x3002395c4b31519 0x66243bc88d181a) (w 0x9e45cc87630586 0x17f443b42c384fa 0x1f0c25b870a90ef 0xbc41b144b790ea)))) (q (q (q (w 0x1f0e4c0885486c7 0xd9a49cc37d1739 0x12d404b46cf8d9e 0x2d0c476498185e2) (w 0x79c4d9884c9373 0x17520f1c1e903c6 0x26820f3c44104e6 0xec403f81e99842)) (q (w 0x27644b4842480ff 0x2b9c2b9496983c6 0x15402f81769367 0x17e194883280ab) (w 0x244a194c1c318d1 0x197c08949d9959e 0x2c7a089c7970182 0x1abc088465f9816))) (q (q (w 0x28c608980c10f2e 0x278c03785730129 0x28c408183b10856 0x44c25080c101ae) (w 0x40c4d986c6812b 0x44c25080c101ae 0x278c295811093c7 0x25408980c10f2e)) (q (w 0x44408181e88223 0x4440d380c10226 0x44c250809512ca 0x2684610818e812b) (w 0x35c03780290d8e 0x19c421681118182 0x17c08984a110aa 0x10aa02fc1130942)))))) (q (q (q (q (q (w 0x128442a86710222 0x17e089805f07e2 0x1d342c38a39102d 0x27c421641118952) (w 0x156c4f68111079a 0x1abc3634111901e 0x2034088845d12d2 0x25408984a10182)) (q (w 0x44c25089a300be 0x256178894480bf 0x1560cf80551881 0x147464b82931419) (w 0x4463b887271046 0x128402f80d71365 0x1284215405f8226 0xa403f41138226))) (q (q (w 0xa602f80c10226 0x17e28c89c30931 0xa92014c0010051 0x78c1c240c1857a) (w 0xa960f18aae8227 0x29ca15ec1e30ec1 0x78c009438583c6 0x460f180108027)) (q (w 0x2e5a006c1e30019 0x78c607449983c6 0x33e0f180ce8943 0x223a070c1e301c1) (w 0x78c4d3451983c6 0x1d860f18a9e8e4f 0x18e2273c1e309cd 0x78c5e4463983c6)))) (q (q (q (w 0x5160f181448ee3 0x92a447c1e31809 0x78c288424b83c6 0x25960f18a808a23) (w 0x87a4b4c1e313c9 0x78c1e5421f83c6 0x6660f181988797 0x1cf216ec1e305b9)) (q (w 0x78c13b473d83c6 0x268e0f18c1484ef 0xb0a0dac1e30369 0x2d2c22c41e383c6) (w 0xc743e184790166 0x2c7c0228079071e 0x3b456440b38ae6 0xd5440042c3913a))) (q (q (w 0x11e607687c288b3 0xd8c4d3c32f18a9 0xdb41b78a2e9387 0xdb41b58b1a86df) (w 0xdbe3b6836e86d7 0xdaa4f1cac30841 0xdac22c476b8ed6 0xdbe1b7888486d7)) (q (w 0x22820cbc553032d 0x1dac44f48a1835e 0xd3444286110ed7 0xd3442949e590a6) (w 0x2214342876a93e3 0xb2c4f2852713e2 0x214a3b5c85308b2 0x11e440049e586aa))))) (q (q (q (q (w 0xda43b5889d13ca 0x27c41b7436986da 0x11621b4c36906db 0x29b41b142c38586) (w 0x214c1aa88011142 0xdbc0f088a686df 0x1b443a788a30b3e 0xb0a0f0cc8f0f22)) (q (w 0x1c441b5889f0d0a 0x221429288550e36 0x214c1b4836d069a 0x78445442c38596) (w 0x1a120f0c36d0586 0x21b2161c525069a 0x78642981e106a2 0xa961f482a509c1))) (q (q (w 0x1fea1b4c465141d 0x15f401981cd07e6 0x14942e281df1266 0x1dc09e818c86d7) (w 0x78406c80da827b 0x19345d188aa81b3 0x14ec57885f281b7 0x634492836686db)) (q (w 0x18d43028b8086df 0x10bc28b43f38c6e 0x119622d811288b3 0x11e627183e102c5) (w 0x73a2bec7830225 0x1194253474f88d6 0x1e0e438849a8ed7 0x1b3e0dd86cf1015)))) (q (q (q (w 0x1fee0f0835d1371 0x9b4138833b09da 0x13ac27489529003 0x1e7c0c1485383c2) (w 0x189a1d4c3870752 0x65c2fd46278a4a 0x17ee56c8112832f 0xfb4253862d0e9d)) (q (w 0x17ec39f85b316be 0xe123a7c525122e 0x1494007846b1566 0x17ee5f785fa870b) (w 0xe140e782351065 0x14942fd873f0c5a 0xfb40188530870b 0x1d3c1c285250bf6))) (q (q (w 0x8040ef88d8870b 0x17fc434829f04c6 0x11ac15182a107ca 0x1cfc3168385039e) (w 0xd3a100c5250bf6 0x2e42150c2ad056a 0x12cc0228139003a 0x1b42b98b1f0f86)) (q (w 0x18c2151c1e1089a 0xd3e2ac853b0776 0x136c0228b150da9 0x12c454686f509aa) (w 0xe160f0844d0972 0x20da12cc34504b1 0xf960e281cb0a82 0x2052298c4b50ca5)))))))) (q (q (q (q (q (q (q (w 0x230c586454195ca 0x2e9c3388433027a 0x15660f088551926 0x142c58683bb0755) (w 0x27ac10f450b83c2 0x17ee0f08b44843f 0x18c616b89bd0315 0x218a164c6cd0591)) (q (w 0xbe316802f075e 0x108a0fdc56f03f5 0x2f441a546d5966a 0x19c4147823f041a) (w 0x1ae438486d51252 0x204441f8855163e 0x2b1459a87f1112a 0x1bc4464420d83c2))) (q (q (w 0x1b5416786b88de3 0x21f459a8895163e 0x57c095883306a2 0x5640a88ac51022) (w 0x11b40afc4e102b3 0x151420b8c928dab 0x31e063815e8deb 0xb6c15981f10ccd)) (q (w 0x57e0f080ed1626 0x10aa106c7790419 0x3b43e182b3870e 0x204423488c9088a) (w 0x1bc358c6b106aa 0x1d3c48485728e9f 0x21f407686b10116 0x23241aa881106a2)))) (q (q (q (w 0x564270883308d2 0x1d3e3cb887c8d63 0x23b23cfc0f9094d 0x7d4217838f162a) (w 0x199c33486a3142a 0x15cc09d80790dea 0x78442a86f7163e 0xb6c10481af10db)) (q (w 0x2a464b88ab0cda 0x1ac447288b7107e 0x1b5441e88950526 0x1d3c40888c901da) (w 0x3c08484a68e9f 0x301a084c74f08d2 0x21f440887d101ba 0x324066820c910b))) (q (q (w 0x5640548109110a 0x31c36a883d112a 0x31e000874f08d2 0x672064c27b12fd) (w 0x5e2044c1c10112 0x3e42134109899a 0x3294149863082b3 0x2edc4bb41c1912a)) (q (w 0x6bc378427b87aa 0x20443cb887d11ca 0xabc42944cd8002 0x24c439486350a2a) (w 0x2aec34586870772 0x3b43c085071282 0x242c43e88fb035e 0xf04429450796f6))))) (q (q (q (q (w 0x18d431b8515055e 0x1a2c34389310e52 0xabe0c589410c62 0x1bfc09e80710885) (w 0x13a458686d91186 0x11ac52d451583c2 0x235c472890b055e 0x21f40008811018e)) (q (w 0x1e5c47d84cd0f2e 0x23940008811035e 0x18dc3cf892a8c6f 0x243231bc4cd08d6) (w 0x11ac25380bf1326 0x20e205fc637099a 0x78433144cd83c2 0x1e0f080068c6f))) (q (q (w 0x19a2331c1e10ccd 0x7842c2466783c2 0x19a60f08a9a8b0b 0xdda343c1e10db1) (w 0x78436e437783c2 0x1b660f089c48dab 0x1a6236ec1e10dbd 0x78432e469983c2)) (q (w 0x19860f086608cbb 0xbea36fc1e11641 0x78417142fb83c2 0x4b60f0812c85c7) (w 0x26da378c1e11185 0x7842b246ff83c2 0x1d3e0f0896a8acb 0x51a277c1e109dd)))) (q (q (q (w 0x7840c2414783c2 0x4be0f0812e830b 0xefa2d5c1e10b55 0x78446043bf83c2) (w 0xb660f082d89073 0x2852264c1e10991 0x784543485383c2 0x45e0f08116910b)) (q (w 0x2d0a33cc1e10cf1 0x784563489d83c2 0x22860f08b0c913f 0x157225fc1e1097d) (w 0x784059455d83c2 0x7861aa88108167 0x352127c34d049d 0x60451240d582d6))) (q (q (w 0x45e0d2811686ab 0x1c220d2c30d175d 0xfc4214430d8262 0x2ecc26f408f811e) (w 0x21d440587a287e3 0x23c41948a390fa 0x23c579897c811f 0x229e1f0808f03a6)) (q (w 0x2c5425984af0cd1 0x1e444cc88ed1276 0x2e02454c6830e52 0x328c21982b5048a) (w 0x2b944ac896d1616 0x233c42588c1835e 0x205a461c88305e2 0x233e47588c9835e)))))) (q (q (q (q (q (w 0x211246cc65d0db1 0x40411c48459422 0x2c5442941018b5e 0x8e607384930dbe) (w 0x21c61dc840510e1 0xbc431a85e905ad 0x1bd637a85728c6b 0x130c1c786ad028d)) (q (w 0x5e430080869213 0xf644fa4087845e 0x32c14682b6924b 0x1a4c19882f70c0e) (w 0x7cc35086610d32 0x199437881e08197 0x78641f88950662 0x12e18c804b0635))) (q (q (w 0x49c06680370e6d 0x2c7a0f9c1c30246 0x1d22146c6b9059e 0x1474199895b0ed2) (w 0x2a143c88c971946 0xade41f8901138e 0xb3e17780dd0381 0xccc18dc0470d29)) (q (w 0xa4c35c891f09fe 0x20e2303c2eb05da 0x1b2435e822b0d96 0x1a0c647891f09fe) (w 0x20fc47c82b71253 0x24a416c492b9202 0x20fc49583c9116e 0xccc21149299202)))) (q (q (q (w 0x70407488d71252 0xa4c6528abb1682 0x20ac44a4929912a 0x7cc3d9493b994a) (w 0x35c378804300e2 0x2c4441f818d0316 0xba4176866503e7 0xb3c3e88ca5107e)) (q (w 0x24ec59a83330662 0x32940f947b3912a 0x7ce59a883f0cca 0x20a44a0cb9b1251) (w 0x7cc183830911e2 0x7ce4868b35065e 0x7cc3e882cf1051 0x110a0f9c32f121a))) (q (q (w 0x197437e807100ee 0x13a427588a10d32 0x254e32e86648dfb 0x256e57f83ef114d) (w 0x1ffa4b5c5250be9 0xd140bf4977835e 0x544272497d80d2 0x9f44a388c889cb)) (q (w 0x2ffc01f8bdb0442 0x23260cf83b11836 0x2da446485750225 0xec45ff8c1b007e) (w 0x27722bac19f04fa 0xe3c4f148c9886e 0x8d611a8ba49327 0x2ea322c64510f9))))) (q (q (q (q (w 0xcfc4c182e90aa6 0xc9a05dc6831946 0xd9c40982b10786 0xac6364872906ca) (w 0xbd4193c0dd0c61 0xf0e023867885eb 0xd8a17ac29305e9 0x22824c7ca37131e)) (q (w 0x4f427d89b78de2 0x26e64258671132e 0x114c36e83db0ccd 0x2a241ff84d90032) (w 0x1c6c099850f163e 0xd0c2db413390aa 0x143e05586dc88a7 0x10bc20e840111d9))) (q (q (w 0x2d324dec8550dee 0x1e40ae49c58506 0x924158415d831a 0x572124c5d70baa) (w 0x57658f818d0a2a 0x741dd865d1141 0x4e4268841b083a 0x198407943bb827a)) (q (w 0x156425e86d881e7 0x2154338813d0de2 0x10cc21b815c883b 0x215438d8671085e) (w 0xccc103827482bb 0xd8c4e389870662 0x40c01b82c089a3 0x277606981128a2b)))) (q (q (q (w 0x278e23481511489 0x4e066897d0025 0x119c53b80f9140d 0x27961d1811292fb) (w 0x1a06003868101e1 0x44c00683a51415 0xb2006c06b00d2 0x69c00083b1033e)) (q (w 0x40d3402d8002 0x484069800c80d3 0xec401b8515024e 0x67c01680690206) (w 0x360008c410002 0x1392016c9771119 0x262c0f4410388d2 0x1396620800d0206))) (q (q (w 0x20ca28aca611881 0x10404e827784ee 0xfac06880d30226 0x7a4032805500b6) (w 0x69c006819f0a2a 0x139627283b11882 0xca40bd80d10691 0x41c4e6451580ca)) (q (w 0x67402d84e2820f 0xe1c5ae405b81fe 0x215437b8b530842 0x2240ce882700de) (w 0x6e400a87c10ac6 0x41c00689a10376 0x16a00ac4e5033e 0x35c601405b833e))))))) (q (q (q (q (q (q (w 0x29d43e081b7037e 0x16c2fe83530102 0x268200ac4e5002a 0x3fc0ce807d0e8e) (w 0x3400a81b10366 0x56272819f020e 0x56c0a687470eb1 0x342728107002a)) (q (w 0x16e4d18c44802b 0x1f6415835b11dd 0x1bcc38c88b9102d 0x3144d140898b82) (w 0xd0c00840ff988a 0x11742514107868a 0x56e06b88ee829b 0x299a0cec2710cc9))) (q (q (w 0xa425141b38c02 0x6e60458832836f 0x28c4d5806b0225 0x67c030825b03d2) (w 0xec40458c41001a 0x11ac03181e880c3 0x147414e8b8d0226 0x174c2cf85971866)) (q (w 0xd44030826704d2 0x27a452681ed0a36 0xe1c12785a50aaa 0x1d7c006808b0856) (w 0xec464b8a530d06 0x186000868d18a2 0x184000879706ad 0x2f1462281e880c3)))) (q (q (q (w 0x67c62080610082 0x69c00083b1001a 0xd4404040618002 0x446741bb9066) (w 0x180c33586dc837f 0xa4c05a85ef0c0a 0xe1c1c582990102 0x14742d085a3149a)) (q (w 0x325c5298555123a 0xecc07f84a484b7 0xfb41bc81e91572 0x67c2ca8b170b2e) (w 0x3fe1d88c41001a 0x14741ea825b0b0d 0x131c34c871484b7 0x10d401086330902))) (q (q (w 0x1e842e8835f0862 0x30cc07f859f10b2 0x454246855504b6 0x1d7c6288bfd0a52) (w 0x1d9c3a686830ef6 0x6fc60e868d0952 0x40308069005a 0x3fe00085a5002a)) (q (w 0x2d9c12dc37b0a5d 0x14741ea85870b3e 0x14a422f8b7d1866 0x1a34254874d17fa) (w 0x540df80ff183a 0x145207fc0610002 0x86c02b80110f1a 0x49c053809f0582))))) (q (q (q (q (w 0x67c25583b3078e 0x5640f48065002a 0x3104006806100d2 0x18600083b101fe) (w 0x9de08c8277014d 0x233a14cc06501a2 0x15c04f803f020e 0x18414c817702fe)) (q (w 0x67c1d881e900ca 0x540008c41001a 0x18603480ff02b2 0xba42c8829b0c81) (w 0x35c082808111de 0x11ba034c00d0d82 0x3344d584a704c2 0xec4620806901f2))) (q (q (w 0x3145da4069834e 0x3344d584a70226 0xe1c52540c581f2 0x3fe25384ab0ab6) (w 0x14416381070691 0x3fc08e81190c7e 0xfc28e8c9714a6 0xc845e280a31866)) (q (w 0x3140f4807f00ca 0x310400680691706 0xb40d3868d0762 0x540008061033e) (w 0x34c04d811280d3 0x440bf805304a6 0xfc02083490a2a 0x1fc0328bc50146)))) (q (q (q (w 0x31040d3819f03d2 0x15c05140538762 0x19402883290692 0x26e0cf829880ff) (w 0x29c04f80570a29 0x12ac1d983c701ff 0x14c032807f0136 0xcac046815903d2)) (q (w 0x310400a800d00d2 0x40cf81a70762 0x19407f405380c2 0x67c13080c480c3) (w 0x41d880cd01f2 0x8da034c0011882 0xe44419409b860a 0x129c069847481f3))) (q (q (w 0x1f419780d702fe 0x129a07fc19f1056 0x41c23a80610232 0x4ac194817b01a6) (w 0x84c04d808101fe 0x1940168015033e 0x3104006806903d2 0x18600080530762)) (q (w 0x5040e2801f0d01 0x3fc4c389d1027e 0x1234040829305e2 0x194021802d022a) (w 0x3104006806903d2 0x2ff464786bd0762 0x1fa04dc001002a 0x48c02882bf020e)))))) (q (q (q (q (q (w 0xf5c253847501a6 0x310400a819f020a 0x403481e90762 0x26c628407f801a) (w 0x18603f800100c2 0x95a03fca990299 0x1fc089840f1292 0x4416382bf0246)) (q (w 0xfc0208251020e 0x17404f80a3047a 0x5dc02a805100ae 0x1940298015033e) (w 0x3104006806903d2 0x15603080010762 0x7a4032819f04ed 0x3441d8800d00d2))) (q (q (w 0x1860008c4100aa 0xfc053821b024d 0x95453180a280ff 0x1fc08380110692) (w 0x18425583a30226 0x7a40328053033e 0x3441d8800d00d2 0x4620805501a6)) (q (w 0x44c12980b880a7 0x28c01f80410022 0x14c46f8057013e 0x19402a80d101a6) (w 0x67c62083b103d2 0x1a40008015001a 0x3641e8001034e 0x30ca00ac39d0225)))) (q (q (q (w 0xb9c20e40538002 0x156341872915aa 0x13ac1dd841d163d 0x130452e86710dee) (w 0x22d4328843710aa 0x15e48080531076 0xb8a030c66710a5 0x35c53b406980f2)) (q (w 0x26e552896c80ff 0x241a04fc37b09cd 0x147a053c6010c8e 0xcec19c86e90a72) (w 0x1b5439d84ef09d6 0x3460ec866b0e0a 0x3441458abd05ad 0x20ec0538633041e))) (q (q (w 0x12a43b386830ef6 0x12f42608c8f0d7a 0x91419784b5118e 0x173c2ef890081a7) (w 0x29c13486330aa6 0x108c19780d311da 0x1dec36482cb13f6 0x59a053c6290d06)) (q (w 0xf72069c01b003a 0xa4c16d40ff86e2 0x39424986de820b 0x4562bb8112820f) (w 0x234a08cc51b1485 0xd9208ec82d0166 0x149410f41238666 0x53609f82ae8283))))) (q (q (q (q (w 0x19b438686350935 0x8ac32e41779262 0x114202878282ff 0x2e9c38883b9003a) (w 0x21542a28b1f0ae6 0x1b441685e311a2 0x324c412887080db 0x11400e86f5174e)) (q (w 0x1c4424d8b1f0ae6 0x1c44457849d10aa 0x238210dc855063a 0x86e10d88b30dea) (w 0xee429986b31141 0x2e9c6498711040a 0x9a454e420590aa 0x86c4e58544846f))) (q (q (w 0x6340268992847b 0x10cc0bc88a500ee 0x1a443868999162a 0x1e445d38c9301d6) (w 0xe3c18e8c8f192e 0x7d433186a2809b 0xa4c226888a84a3 0x2342129c5ef0bda)) (q (w 0xd1c0c64255926e 0x1c6c33883ff190a 0xf4c26a425790aa 0x9de1ac89c884c3) (w 0x4ec57b429993a2 0x7d4350866100ee 0xa4c4e882db05e6 0x253214ecc8f0d7a)))) (q (q (q (w 0x98442942bf860e 0xccc5f642618a1a 0x3ac331865d03b2 0x1b443488655031e) (w 0x194c09b813b0e66 0x2ce43d184390f2a 0x412160c86f103a 0x2de43d7410581da)) (q (w 0x2ce428042c790f2 0x7bc43642f38f46 0xb1c17980ed020a 0x1bdc35e8a5307ca) (w 0x323c64b81370ce2 0xb62163ca5510aa 0x21d4179c0ed0532 0x267441888af111a))) (q (q (w 0xc1664786bd0952 0x2b52183c2690135 0x25c408432981da 0x202a1a4c81511ce) (w 0xd4e32e86791142 0x214c07280eb0ccd 0x81610282a307fe 0x3b440e804d10dd)) (q (w 0x22cc32888f886bf 0xe461af823c86cb 0xd921d9c43f1925 0xc6211ec23d06be) (w 0x226a1aec29306ba 0xd7e46e88830f26 0x307c27f434d869a 0x21d44358a69040a)))))))))) (q (q (q (q (q (w 0x1d9c0e488550e36 0x952102c44d0952 0x81407687810546 0x12a433887670392) (w 0x8160c1844d10aa 0x32421b2c9c10e15 0x45c3f043c78f02 0x22fc40e887510d6)) (q (w 0xd545a08b1f01da 0xf7625a818487af 0xabe07682f1055d 0xfb643c81851101) (w 0x1772097c12f0fb1 0xb04440440f84fe 0xb065a0886b1382 0x856076821510dd))) (q (q (w 0x213a210c4b50de9 0x45c43944339692 0x45e40e886b0fc2 0x1056476841509b1) (w 0xa4c3ed84d10fe5 0x1b4420a898509da 0x263a21acc8f0d7a 0x222c46d87e9066a)) (q (w 0xd442318117086a 0x19c4368818d0a12 0x215464788330e32 0x60462085c70952) (w 0x45c43a443586aa 0x115c45c87ee822f 0x1c0c4c284e909da 0x4f42318007082a)))) (q (q (q (w 0x19c436883e7031a 0x3a407187190e9a 0x12a442a8c8f01da 0xd540c08c41163e) (w 0x35c1004007822e 0x115e1aa8b1f07ae 0x1fa4368833506c5 0x1c647888b11b6)) (q (w 0x604620811708ae 0x2362003c797086a 0x26c2b984bd00f2 0x328c27d8269083a) (w 0xb9c41088f31132 0x95409f813914d2 0x2154338813d132e 0x28ac51a852c886b))) (q (q (w 0x115e2d6821f1556 0x226443584fb0839 0x117642a899705ce 0x126e2ac86f10a15) (w 0x19c409e8881120a 0x2f1c253449d90aa 0x13ec20e84c790f6 0xb9c20a845d093a)) (q (w 0x2154338818d132e 0x10761f38b1f01ae 0x21d426ac29309a1 0x2d0420e888d11d2) (w 0x142422b83c707ce 0x1c6420885c7086a 0x215433884a90e9a 0xd4464786bd0da2))))) (w 0x41d800e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,159),(1,846853145309220564802562342919),(3,614091105789558046795372290079),(4,8523413693780991590574),(6,1761313),(8,98967590600843),(9,626452067739111748440538898577),(10,968390482010407111),(16,544997684231733304),(18,1085494517279801526),(19,1040418382992457758),(20,14161666199),(21,127008760782983),(22,102265185058849),(23,1058472920454586482),(24,136904365744242),(26,139104932528309),(28,53198971783196262018416775),(29,8892371075658583056529),(30,1044948926493565063),(37,1414163272303001611),(38,2332732149387733031558894057685023),(39,2332739577330310856690096788619295),(40,539798683504857145659517730962),(41,15704342561),(42,20106541055307372881174692858998030367),(43,4868357723078930759370126230216735),(44,4464621020979418177569),(45,626462645544871958818315198609),(47,240186967199498103152342990870),(48,240187269430925959919615164422),(49,113813211979915),(51,62126165319697),(52,123615579906890551015989263),(54,539806538902922684068173963286),(62,4243016879569996300310),(63,120410952581143),(64,12214255649),(65,435807790716356108556700885127),(66,113811735502881),(67,62480652945560966867165760774480781391),(68,5111558441514758478453476220780603),(70,136901345615986),(71,14698537099),(72,1342130966025822218),(73,8670956121173276352647),(74,4464377808454443851798),(75,4464621025927824343072),(77,1085464275340427320),(79,8523382168583398826098),(80,129207314800782),(83,4746383463504526401792493467656224),(85,1842034373491564578),(89,2312449737668424247267662166745110),(90,13208413748962376736809),(92,4787188470283307714630369542381708),(93,47756739275831658301095966),(95,1080944732324888602),(96,1139512972521398418),(97,124255217016946),(98,64987142222578064272023697),(99,131956093378672),(100,34758794281953104350126102),(101,4649870083188351098767924003747185470816206854),(103,986400482003206258),(104,1247025065784764921687463563031252224974819440079278938125666561097762),(105,517972787932028935),(106,981886975428763675),(108,15089589791725851959306),(109,9186996507748172447766),(111,711652309847171095),(112,98967590625448),(121,212942008510136900825406062598),(122,1121528811856715921),(124,6641625090540633333793),(125,12415533088),(126,12765561280205473407007),(127,12175256455500754657290),(128,1085496716705767610),(129,986406529451401363),(130,93695994163116321102151711),(131,8296332498741585417643786171047959),(132,846782120142559458392667709515),(133,66196621561622239141576818),(134,136905372278937),(135,70730646661362233630933022),(136,4746653355892999837050313785360439),(137,14228750536),(138,1121512869139513513),(139,8043618185734082969631),(140,1612416774937829446),(141,124829523335493560442282001),(142,4665493985154719288114523450630166),(145,1441184319573172256),(146,7416419864085382987921),(148,911199133143534076116367179830),(150,15089589791726120427526),(151,391236204690546197259889164318),(153,156547669175696856470554722446573385801757),(154,15089711404310765830178),(158,10551947481160811274251),(160,76473450479741743960539250),(162,616562451916671906465533198450),(163,1825612476385536330874805383479311),(164,16980517037),(165,136904768364576),(166,164715609056293214607369159134857245483030),(167,53330005327897),(169,707150362641645626),(171,113812943519879),(172,118207768846450),(173,680106769611423799),(174,19109620058469290697643035966793048090),(175,421969577030705656456758333513648002187274),(176,113648177709826068980858976),(178,8043708259925788049435),(179,517972787932479526),(180,4746623651378161915600247674503200),(186,120410079911963),(187,127243907144467899847467030),(188,12618036865563303231567),(190,35365286482225666229338146),(191,117571983826490480880926726),(193,14362787926),(194,36574212409954727564607520),(197,1288047087694594070),(198,1288047087694594062),(199,1288047087694561294),(200,1288046537603203086),(201,74962256293718162583183475),(202,1121528813870399654),(203,113647624244424871515144248),(204,9187564043223227007144),(205,1049465171377447046),(206,14315182336547095937058),(208,10551785325185745502233),(210,65894057876106442438860822),(211,10604445729),(212,118211392749703),(214,436899746691670033),(216,10470228001),(217,1121528264047263861),(218,9335137998015349612658),(219,118211393142935),(220,13892722831),(221,442401),(222,74962256217134969624412192),(223,2064417),(224,39881261899389527615064919489227513878),(228,203417369329699),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,8670956121169920614514),(235,8670987648569691291822),(236,1819482839713120290),(237,95117554827398),(238,8080633274921410183302),(240,39880612835046621321395870992745816074),(241,1121528813869998255),(242,9335169526508390031475),(243,1657386792527863825),(244,711649014735487009),(245,194621209362531),(249,22747295617143131117063090150218298031348463697951),(250,1324114368224616454),(252,14698078355),(253,1121523315238051975),(254,1040455772226838663),(256,1058472920454709362),(257,12323393397626606575630),(258,36225803781362843976263949142540419103),(261,53330273763357),(262,72542412077327681185513490),(264,1612345298024603689),(265,136904701190297),(266,4766908536861892264854642502131735),(267,111829918476942290041921591),(268,517967839459205205),(269,69520835082764143993020438),(270,136351656902713),(271,9335137998015014060238),(273,74962256302711064495333524),(274,3357573164031870754841),(278,9335174030106943537182),(279,13872496542763753201752),(281,9150296712870456139806),(282,1062978719373975691),(283,136905372786737),(284,55497236448035541022426024510505631767),(285,1053944578930204810),(286,326709291727606777539542656153031392100383),(292,4594454426482128090202614201080814515964362784),(293,98967926169768),(294,139103993348269),(295,132505044115601),(296,30829084315358019092299782),(297,916141522391061676920597569591),(298,981886979790856219),(299,1282437144757820672137991676139454007936696326),(300,76473265746556739791331473),(301,1117025214578606293),(302,76473745587105728426328178),(304,8276079805139411769038838992355361),(314,33851841631293856366739472),(315,94904920068299343331254321),(317,901329760518984575620118863948),(320,8892168412026620747834),(322,833263249520951440),(326,18136064266755552825303066),(332,777520040665467497350672293910),(333,1049465171444646094),(334,164715775311175016414308909852840652062726),(335,99517816004722),(336,517963990765641781),(337,19109721485375612037220243545558081558),(338,581898015085780434982102319242),(339,1058472916629209118),(341,1017933924591100018),(343,20106885871129542798877218296721301530),(344,560805281397815644977811022251331831480352),(345,13892698183),(347,4868357695575536308212293714706464),(348,9335174026812368273522),(350,9150666051479267770566),(351,9187293788211378331798),(352,337595669013095149313563947844282762919967),(353,71032915284528045936205938),(354,1139547611097325646),(355,313094008879909957326146492674090331275295),(356,1040449724912812182),(359,4868318102952823195197803130511385),(364,23878461900913993993945119),(366,9187446934790850691186),(367,29922832695026112912244742),(368,1139547611030405333),(369,15089702383366206349318),(370,136905372336297),(371,12986944727088460570656),(377,427446162770274949605395556754546774769695),(378,299616248301339463385859964953),(381,14942272545964605792262),(382,4464621029226963460152),(383,1139547610493149365),(385,16980582581),(386,4178636947057226289832319783272479),(387,1085434036555808817),(389,139104932995150),(390,270248416054075421),(393,7140022254965532469084536254709792),(395,8783244017685417764519338093789207),(397,3910943954999190028303),(398,463919145969901590),(399,94909974516707936260407322),(400,129206508986507),(401,819754099772031030),(402,1053968764360220768),(403,16926990841650492131721241),(404,3357699267022003896351),(405,16980582514),(406,4243215057748501389391),(412,916177787583101432530488442964),(413,18438258805647017785966620),(414,1139544862318485692),(415,62129386946608),(416,1139514620849135674),(419,262466865186225991416331493382),(420,614090801750051959004069101598),(421,10551803340134145040398),(422,708177872841473406362957643807),(423,113652235457531251960594505),(425,3925084978689973278402217170071018896395157510),(426,981886983817388059),(430,94904919856627961284608033),(431,708177872841491424609757823007),(432,4026990640),(433,1441218405239021600),(434,9150666042132076609590),(435,175925618933792),(436,1121520566324584562),(437,23021416407076794149391889443272594995096633622642),(438,7505377983404543734616880419979314),(439,2066251526631850197006),(442,127008761258150),(443,220457719136328),(446,1135044011469906035),(448,74962293200719308108980422),(449,1134993977180282895),(450,3858483556694910315956127808927458315494113286),(452,3579060206902842753046),(456,313094008879944619647467889291617976451103),(458,1040445326933483655),(459,12027664488512367419398),(460,12027736546106405347334),(461,12027736550504451858438),(464,9187577554025263587538),(468,69823103931107737904537631),(469,481935193277063238),(470,32438948806682),(472,10604380193),(473,508960090112991264),(474,916146359274931756155043266610),(477,3724613747301147556555900317651756403315171355),(478,891425031574052344718489354278),(479,17779641534292111047536384762055966738),(481,23575640055607891937320966),(483,470998320466051795553780915749505871372314),(484,15503909071),(485,75264155635162102235725938),(488,986372986695770134),(491,65894353213230434427863071),(494,36574212409954727564599328),(495,12175328513094859710474),(496,14698496147),(498,1612415116274950179),(499,1630431714076123171),(502,5030607089134016699139895255810080),(504,76171514199764863850987635),(505,511804786755282129721090455014657052999714),(507,139103993176252),(511,436899196801646618),(513,1639371844329496620),(518,8855364996965891448886),(519,132506990272657),(521,1044962122311000233),(522,856683827031219585549185794063),(524,856757880895007686586643243027),(525,1504246261309063238),(526,2821381867769788547797136872111979451778334751),(527,1504246261309030414),(528,36573585103549432626143254),(529,4026990624),(531,118207567519858),(537,6287799533827022899667315183648802),(538,41210956469844951006652784098117148699),(541,131955220938833),(551,100948589850123809736286222),(553,1139543210299138205),(554,12470404365078758055954),(555,626470506330044366524738035869),(556,12986944727638216384544),(558,337591016228111690787915248042127814549527),(559,1139547061341495411),(560,120410819158130),(561,96723215992000490632904736),(562,986406530055766216),(563,120410953375858),(565,118211661160562),(566,120410684416114),(567,69521278363136448215449715),(568,8338910223695174844530),(569,70730241085246973819846771),(570,981901281160478835),(572,8080583733674698309770),(580,1139534962686836850),(586,4464621021529240895520),(587,1540279456911474758),(588,1139547610761756872),(589,145656971818099976572352811655544552218634),(590,2765610939155606301399983597786475191607746583),(591,1540278906820018198),(592,9335174029561348849864),(596,416),(598,28723388447),(603,8855364996969582485558),(605,6715317436811363737627),(607,1967614107852049919712115875201030),(609,103367400792108542871592982),(611,57493857433914094545907935961623740447),(612,36271058496239748084465688),(614,1824024375511933004),(615,6752323570481717518472),(616,53175407677989108540958468368897409040),(618,53175407677990017190696068301279461392),(619,856683826994317094600625569815),(620,1558296054712582170),(621,1558295504352788506),(622,767579045237236939775961128998),(631,1837521980522823709),(632,9150404802557564420126),(635,1845907271737954225743232501956623),(636,7261360160768925175141195976376392),(637,12987052816778052313120),(638,10551974491763392094230),(639,409860003831472142),(641,12765628834200420605963),(642,12322888959833724805134),(643,337599989166330803046130440517537423941658),(644,10551893412126692425745),(645,117269752542751101043810383),(647,34155253799430814978940962),(648,1040451924674601102),(649,8080196385067437056042),(651,1585320401323032608),(652,9335169526511208923336),(655,194620672491619),(656,194621209395299),(657,15705333875),(658,129208120270962),(659,15705358563),(660,15436898419),(661,118211392708743),(662,124806650757288),(663,1117025214578606280),(664,12987052816778589241376),(672,74959230424131299029811230),(678,1121523315976560841),(683,616564261504849560192244039702),(684,1967619063240644835135076318830615),(685,1103501769634365555),(686,16118775928410688939424373703618813967),(688,1139539913509396685),(690,14351832620417824284678),(697,17594266599438),(698,72846451389718905391685665),(700,14698602643),(701,1035945575932559499),(702,986406529585987784),(704,16712081577),(705,132506990272655),(706,7464226349789387355817909219360840),(710,58830449360938),(716,8670987641972487217325),(722,131951999451169),(725,277331515976455218006417620998),(731,1139543210299195573),(734,1121528812594921645),(736,12322906976431257542726),(737,120410617798861),(738,1135039063399170220),(740,98416425255046),(742,8634004020802041372698),(744,1657386792527921232),(745,1657386792527921200),(746,1657386792527724592),(747,1657386792259289136),(748,8043600154838469697559),(752,16644497528),(755,1751932143837470730),(762,8338874179505261527154),(763,12617969311018801094687),(764,134155586912370),(765,215426957192795951297850392586),(767,124258908258418),(771,2332739575213509968141141441503258),(772,113652751966364216383176756),(774,16643981342),(775,136905641074802),(776,129207314866290),(777,139102516641906),(778,139104664068210),(779,7018293135022669957784852675117087),(783,1058470171138973835),(784,2140056523923073073162),(785,9150688560678224183411),(786,1135041810433212531),(787,76171477279255116050219122),(790,127008022642823),(792,16926990841650492131721238),(793,1693419988130267192),(795,1787947744971800582),(796,1121498023584948377),(798,1121530463808970936),(802,8855274924974552252467),(806,63779392602162),(807,18438295717155610491609113),(808,508960090113040416),(810,1441218403963764753),(811,819742001720664094),(812,4169432579003828797472),(813,199018853261347),(814,1751918947952836614),(815,9298140900125109903382),(816,1769933346462318598),(817,1823976541990764550),(818,1747425245675192354),(819,1841990940500246534),(820,3431499767861029175324),(821,1842000837849972770),(822,3449143),(823,139104395829436),(824,3514655),(825,3547451),(826,355801964828868625),(828,23575307942155871548686342),(829,1017933926738837618),(830,3186967),(831,9335174026808475754610),(833,413),(834,8338914727845095194738),(835,218258695880776),(836,113812742463633),(838,126454441230369),(839,136351656443961),(840,3547423),(841,1769943243812044834),(842,3910943954999190028298),(843,1805972040831008802),(844,216059672625224),(845,3187043),(846,12987052816778924843040),(847,3186983),(850,9187239745015581425809),(851,321),(852,16980541613),(854,12618090908207934595091),(855,14430101639),(856,1080984320984899696),(857,3187015),(858,3383607),(860,32989308665882),(862,3547447),(863,3383611),(865,129207784136843),(866,18438258801143418158596124),(867,711649014735487006),(869,792375319070627035314632597536),(870,128107534688406),(871,4169401060403506970641),(872,3547457),(873,14430126215),(874,222656742391880),(875,3219787),(876,213310893555784),(877,3252597),(878,224306009833544),(880,3285347),(882,1630361895557636173),(884,11437499272096421175334),(885,3285353),(887,10551929453568162258958),(888,14351814606019314769930),(891,3514703),(892,24181431311140196295327758),(894,152462619156518746446710402909450000261126),(895,17833685210871661313736710),(896,3187027),(900,32989308600346),(901,1080977172481114166),(903,12987016787981905813536),(904,3514711),(905,120410953392282),(907,139104932995279),(908,3416411),(909,3514715),(910,846853145309220564801958363154),(915,8080642294766793973914),(917,16118735368545661489750376910095007750),(918,111829881547431942942285874),(919,9187577553474702426318),(920,129206509478030),(922,14905243963573133443106),(923,1080944184179867760),(926,1121528813869924466),(927,129207784546474),(928,132506654679089),(932,503677388429974213412066372574765765722146),(933,33801217541072636949041839194280122124181728149536),(934,3416427),(935,4021867640762111950892),(936,1121523315976626377),(937,9335137999114055860430),(939,981902930495455347),(942,1116972981198831736),(944,1085466478256726161),(945,136905574195431),(946,13208990287238907355206),(947,3416435),(948,3449203),(949,986406529585971350),(950,371),(952,8043744285425212391538),(956,8855274911783164182555),(958,113812943544455),(959,34457559077345613054541842),(960,10551929453568162258970),(962,33853944681719847509622818),(963,8670987639222433071242),(964,986405980367044723),(965,891425031574052344718489616454),(966,9334831712004035788945),(967,8892393559566422835232),(969,86441553801713007995387935),(971,183),(972,8855274878243026100282),(973,1080950781651591198),(975,118211594100883),(980,1666466566462398514),(985,4868318102952823195198904185651231),(986,1139547610090717298),(989,8634112156672665083962),(991,792710509358227487),(993,47834259308566),(996,98967590600800),(997,856730678146176996345218580572),(1001,139104931954745),(1006,481935743771099215),(1007,1040455773166624934),(1011,139104396075125),(1020,837768498281513018),(1021,279803768724200842354540027938),(1024,2292152473086421845668033351524386),(1026,14362001441),(1029,12987016787981905428497),(1033,12987016787981637378080),(1036,26296202859679909463449614),(1037,136905372827879),(1039,819735405792378934),(1041,837749804301860922),(1044,139104932561010),(1045,517946946456313882),(1047,981864992377716826),(1049,174),(1050,63228495937586),(1052,9804172110392769374371233895020576774),(1054,187),(1056,1053962174002225353),(1057,128657559011467),(1058,517972787999858726),(1060,1121530462801936498),(1062,138550546104488),(1063,93702598165047054264844328),(1064,129207314800794),(1065,1837521980254511180),(1066,428),(1067,12765628834200420999194),(1068,13577312604388730871887),(1069,12684034080),(1070,120410617774219),(1071,810742502202261534),(1072,8523413693231168536710),(1073,1058472919313989746),(1074,826978101976098343806891646990),(1075,409868250168680467),(1076,1058473471284396146),(1078,132044015322234732487722010273600252330002),(1083,8855401038963023216698),(1087,15200626076826045120544),(1090,1837530776011939919),(1092,1117010367815032890),(1095,1121528812528042168),(1099,846816880043695580120248672326),(1102,34155733450810476248571938),(1103,1010265461108056599134906605597),(1105,106394327382977051152007200),(1106,284752506234715910803514540038),(1107,1058466322848497798),(1108,1967616587058371811065198912200732),(1109,30790016974870),(1112,927840490828922958),(1116,104576031409769848825667615),(1119,8043744286519219970071),(1120,20106845318691549277119608290722201631),(1121,41875022753526779892392502711573667871),(1122,4665484102188652763256395961466894),(1124,542281209981927381692559122446),(1125,65893320177534713776046112),(1126,14942268070955837972498),(1127,16912728097),(1132,25390246441284282597064710),(1139,1116992773749678110),(1142,53332488618016),(1143,517946396499173398),(1144,1080962878159519856),(1145,1116994974383554617),(1146,9150404814659709632569),(1147,65893320177534707198853134),(1149,1117024661197946937),(1153,9150666037728257966112),(1156,3813583975953095399874167421898407295639011343),(1159,138550948626493),(1160,8486322015906839584791),(1162,139100368904306),(1163,1139534964968824946),(1164,1139539913509036205),(1165,12322934001327489499206),(1166,196819561537571),(1167,517946396431958042),(1168,931042139757982528365619109949),(1169,9150566928848098377817),(1170,13355924648407215857675),(1171,277330306866190676790396420130),(1172,39881586497192807100286866479332458527),(1173,21925134060230659347520825251581982248843505516550),(1174,10551947470165694996502),(1175,708176663915671796788658708502),(1176,3449209),(1177,9150666051479267508390),(1178,136905372328105),(1180,623997044324473768516387455091),(1181,594277112176858300195380060191),(1182,837755298839748666),(1183,8486484160886587252763),(1184,2821370974911603770029138122857769021051502623),(1185,4422075381114015604583023365054478),(1186,2176968032515577339926),(1187,1139543212648366256),(1188,16174686353),(1189,2250764014361141116938),(1191,71032915262005098922950770),(1192,846820507706706249576388157522),(1193,15717659148631343712256006),(1194,111230030553349177867632670),(1195,8634112154473641828406),(1196,66528238829624),(1197,15772377295),(1198,8707921672960638042284),(1199,9298240006267967209642),(1200,129207314825423),(1201,1139547061341700301),(1202,1139547607003398258),(1203,13892706439),(1204,1139543211104600252),(1205,71032915243979706371031154),(1206,66527433523256),(1207,86441775180671684450902047),(1208,1080949679992578107),(1209,96722109187342873920225336),(1210,118210990121095),(1212,10551974509357457203214),(1213,1085496717980590253),(1214,66196621561609045002100850),(1215,1441184320109936669),(1216,4464621025927757226016),(1217,124523824041332732282142752),(1218,981886983817895994),(1219,1396182408629731366),(1220,63779392733266),(1222,65889888668765151050661916),(1223,36574249064727902658232346),(1224,139104396075240),(1225,463918595677175822),(1226,1058472916428152946),(1227,3514721),(1229,138548264124550),(1230,3416379),(1231,9187577559522016379086),(1232,80273610948704),(1233,626446022704158281875865084041),(1234,6774587279018832520536411041497158),(1235,139104396075069),(1236,109412029908202684592807978),(1238,129207314391179),(1239,931005871798895159290219675704),(1240,16926990787607296603275286),(1241,932353976664580118),(1242,1139547611097555058),(1243,1967624015907238086950115795460106),(1244,583966414772609378673503750622413647503383),(1245,120410952753266),(1246,436892599731879950),(1247,12765628834750780792858),(1248,1117010367546597430),(1249,96723400707168341942788128),(1250,132506654679185),(1251,66524144861216),(1255,1139547610090455154),(1256,11437499272096421175318),(1257,626472622171607639805522198643),(1258,118211393167502),(1259,139104932921458),(1260,138555109851225),(1261,139104395829424),(1262,918844285683703957),(1263,1472705668405592098),(1264,1085494517078286505),(1265,8670956121173276205203),(1266,1040449725651321031),(1267,66195551420748845068066905),(1268,13208413754460270542886),(1269,139104396075189),(1270,8633787858466026315806),(1271,6641625099887354978334),(1273,139104932503705),(1275,1053962723623813234),(1276,76473745650164370754699433),(1278,517964540790104090),(1279,1085494517279801480),(1280,139103993151661),(1281,127007485730951),(1282,986406528108871734),(1283,8080619762471717273746),(1284,3039543),(1289,1121528812594897041),(1291,120407060537458),(1292,1117021357562339383),(1293,139104932921525),(1294,1058466323318284403),(1295,29319845736439718850330655),(1296,199018785882147),(1297,8634058098081557733406),(1299,927827290380279867),(1300,1139543212648317098),(1301,139104395567261),(1302,139104597450987),(1305,16980082805),(1306,16980476085),(1307,11585073225236054728730),(1309,13355960682153647882282),(1310,139104596959389),(1311,75264524642109965081100456),(1312,1139547610493157490),(1315,139104932765884),(1316,131953073455153),(1318,13208413754460270772294),(1319,118211393167510),(1320,981897975645864011),(1321,3449191),(1322,62266394973562410019053594),(1323,7505387888133931411227947395670043),(1324,118211393175753),(1326,544988887400448032),(1327,623994324019996184869802205299),(1330,16710967353),(1331,1121530463741853896),(1332,8043618185727237677083),(1333,1135044010866016371),(1335,1121523315976298665),(1336,1035946125889749192),(1338,120410952908914),(1339,120410952876146),(1340,129207314784410),(1341,120410818691186),(1342,16712106153),(1343,544988887132012576),(1346,4026925088),(1348,50583642456090),(1349,1085496717980950733),(1350,225330477507074490447171829766),(1352,1053962723422486732),(1353,16926990841650492131688462),(1354,911193692718559914615343013959),(1355,7505387856700126030729720984199195),(1356,9002979499001490104468),(1358,136905372786864),(1360,225331384349017657608356577286),(1361,931042135182645058132087799841),(1362,16174678121),(1363,113652751966364216383438932),(1364,11437373169657520111647),(1365,9335137998015349252265),(1366,10551803340134145040406),(1368,8523382168583599734931),(1370,1441184869798633497),(1371,1139539913509298381),(1373,26296202859679909463449626),(1375,886437612163849164542370693178),(1376,136904701657257),(1381,792721505616273543),(1382,1058470171944280203),(1384,94904698711896048877920306),(1385,1040455772629491847),(1386,409860003831472150),(1387,112443752355270242096021554),(1388,127008023060630),(1389,1040451375120064627),(1390,827042477460455760500823244872),(1391,127008761307271),(1393,1058466322848276625),(1394,544988887064903712),(1395,13893156879),(1396,30829527059737086202757126),(1397,130306826453197),(1398,1098995421160906905),(1399,517973337956999210),(1401,129207314800787),(1402,13893189767),(1403,17044175241230),(1404,827030392371196752716760342545),(1405,6494015110253986848908),(1406,53199119357155448965939336),(1408,61479228978963046655479206816164151330),(1409,67133518578307852735244202420654637090),(1410,9187537021625127215218),(1411,127008760971369),(1412,12322785372643577290769),(1413,53330340937759),(1415,1085496717511073962),(1417,11437373169657520209951),(1418,1504253408134668358),(1422,100949475365906288218857546),(1423,17594266632214),(1425,104576326557677776622018591),(1426,950361788171845811),(1427,112443752355270242096283730),(1428,139104396075184),(1429,792729752825872427),(1430,120410281820299),(1431,1414162721943052317),(1433,792729751214448679),(1434,1080966175620202557),(1435,1053962173465329862),(1436,7600878292668978028559),(1437,9335137998015349260457),(1438,9150512881256066441231),(1439,1139544862251368652),(1440,14362820694),(1447,792729752825061391),(1448,931039717331005828323848421448),(1450,7505070978810781734718419558088734),(1451,311),(1452,74962293205176722878677106),(1453,1085494517279613073),(1456,8855148803290304872478),(1457,1117012560395837527),(1458,139104932561077),(1459,1139547061006008435),(1460,7563957791726800871560),(1461,16712007737),(1463,517972787932512298),(1464,14430027799),(1466,1666466560019808338),(1467,1116992773615460380),(1469,1117024663345430617),(1471,981871590654828571),(1473,981902930159935603),(1474,9335020892325443477618),(1475,1441182120080048145),(1477,1067473522573025395),(1479,1116992772810154000),(1481,9335174029561348923596),(1482,14698496027),(1484,136905372786872),(1485,139103992914077),(1487,1679871251264634914),(1488,16711614581),(1492,1072108970797892674968132771862),(1493,9187500967539139477657),(1496,9298240006262598221958),(1497,9298280541963484291187),(1500,500915584819723041118006952914951292125218),(1501,109416679050727388246532170),(1502,9334867740801054752921),(1503,8080601732130087682126),(1504,136904768422005),(1505,132504641413265),(1509,13872496536165609562167),(1510,129207784562827),(1511,1085494518957662409),(1513,1441184320109928477),(1514,986405980031524979),(1515,1666456664415027250),(1516,1117005969499996217),(1518,100949475365906288218857486),(1519,13892698187),(1520,9150422813660022513722),(1522,111829881506892948957519927),(1523,9187500967539676381337),(1524,127008022667399),(1526,117277610963794746602160145),(1527,118211795402866),(1528,7564079388915934544008),(1529,16174686381),(1530,108203325485551235583762470),(1531,13651113095329265180691),(1532,132506923630797),(1533,86447494243346119557120014),(1534,119857371365409),(1536,8855364999164310536224),(1540,851282596570955932),(1541,1135026965347295259),(1544,10551893411576601034759),(1545,55616380669045303061651592),(1548,9334831710354567012497),(1550,113260301500449),(1555,8486488680436583743688),(1556,7859263322892843270280),(1558,127008761372807),(1561,128653464518689),(1562,1053921485226065969),(1565,11437526317883373985814),(1567,8855419053355559501905),(1568,10604478497),(1571,8855364983771751915550),(1573,1040455773166362759),(1574,8670879544034477555811),(1576,136350046027809),(1578,139104396075196),(1579,792729753094307879),(1581,1450155),(1584,1040451924875927757),(1586,96768433111182),(1595,136905372786861),(1600,1139477232084254752),(1602,12765664862997775466522),(1603,9335137963375833579550),(1604,16174686377),(1606,136905372786869),(1607,432),(1609,53332220182560),(1611,420),(1612,56826342736982829723679274455858757638),(1614,39881586467469552325583787078661169178),(1617,3758489632),(1618,8855419042361449373723),(1619,15089945592591370559522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105448989b91105 0x2154338818d163e 0x107460584e591d6 0x10761a884a90e32) (w 0x134445f843915f1 0x21cc178829311de 0x20b4468888b11b6 0x19c42e38351083a)) (q (w 0x1af436888550dee 0x115c467441d991e 0xb422688b91866 0x1074006880517fa) (w 0x12a438c80070822 0x223220ec8330302 0x219c32e445788ba 0x4f443d86d907aa))) (q (q (w 0x15422ec8550ce2 0x105424e84e909f6 0x2c7c1f3899705ce 0x2154338818d00f2) (w 0xcbc309896889cf 0x1eb41b18b5b09d7 0x115c27388e910ea 0xd4421a8b1f0a12)) (q (w 0x1b4442a86710e32 0x12a43a683e7191e 0x20cc208841d0282 0x13941a8843489db) (w 0x13b4254871906a2 0x2eec20944e59066 0xf542b582831066 0x24545158c330ee2)))) (q (q (q (w 0xec400684110282 0x233c0c084a90e9a 0x1074003818109ca 0x12ac1d18968800f) (w 0xcbc06b88bf0c26 0x21cc1788363128a 0x222c3cb8c8f0da2 0x6045fe814191b6)) (q (w 0x1c46e841d000e 0x10761a8886a800f 0x35c07682011681 0x22ec4e1886e89cb) (w 0x14061e4820489db 0x1b44003853509da 0x20e2276c797191e 0x3a419982070456))) (q (q (w 0x263c4e3891f0dd2 0x21bc5ec8ad509fe 0x221c0b288bb116a 0x323c35e8181104a) (w 0x145629a85008a1b 0x1c3cb84ed0a1a 0x14ce1e48b4089db 0x13b43cb85011179)) (q (w 0x1cd2276c0070a6a 0x198c5f686550666 0x245429645018cba 0xe8c01245459456) (w 0x3b430989691682 0x2f642118945065e 0x221c276879710de 0x9f42ef4025800e))))) (q (q (q (q (w 0xa7c244427d8ad6 0x187c569877116b2 0xf242928aab12f6 0x10ac2dc8582853f) (w 0xf241eb4489966e 0x1dc22b1c0250f2e 0x9f42b184531456 0xa7c1e48489073e)) (q (w 0x943cb818106ae 0x1c45e402589da 0x226a14fc3c9004a 0xabc441439f804a) (w 0x4fc48989d911d6 0xe7c3cb8b41004a 0xfca012c4ed053e 0x2d8c5e585310782))) (q (q (w 0x236c178882d11a2 0x1dec1b183670666 0x1aec35a89970d92 0x14d41e48b411626) (w 0xbc400388ad0b8e 0x1e5c439829311b6 0x22fa14fc0251116 0x940a042af8792)) (q (w 0x9601288dd053e 0x20ca0a0c1811839 0x1c0a0829f849e 0x1e01281810762) (w 0x108c455828b1001 0x225425e89c708ae 0x226443588f3111a 0x964108c01110e)))) (q (q (q (w 0x9c40a0c6f10cc9 0x2b541998331008e 0x1ae41d682d909fe 0x211c440890b0526) (w 0x13042ac439f827e 0x121c028405580aa 0x129c56d80c508ea 0x1540e040518386)) (q (w 0xe7c43e883f11f6 0x2fdc54643c1800e 0x7243a788590c56 0xe1c22283ab1236) (w 0x2d0413684ab094e 0x1d7c3b3807901ae 0x130425e84950dee 0x13fc56a88ed15ca))) (q (q (w 0x194442a86830952 0x1c1cf83c1086e 0x1b3c03889b68783 0x1443d3827306de) (w 0x289c5a084c101ae 0x25c31887c7065e 0xa4c17a898f1302 0x209445d886f17b2)) (q (w 0x4fc0c083c1116e 0xf060038797004a 0x271c03b82711071 0x18c419980e909fe) (w 0x23a44728293131e 0x22bc43a868f1062 0x1c012813f0782 0xcbc02840258f2e)))))) (q (q (q (q (q (w 0x2d043d580d70783 0x248c455842312e6 0xbc44c086d104e6 0x323c4e386510526) (w 0x236c46b88d110e6 0x1e5c01288ad1116 0x260a012c0070302 0x22221f9c2730882)) (q (w 0x12d429944878792 0x23cc04b888c8913 0x104428a44ed9132 0x13b228ac797004a) (w 0x26042994563890e 0x236c46b88d110e6 0x1e5c01280070a2a 0x204076807c804b))) (q (q (w 0x60401682550f2e 0x9400681af100a 0x2b540768532804b 0x14ce02a8ad48a2b) (w 0x22dc472879710fa 0x242c46b883f112a 0xac42eb456b800e 0x329c36e42b1886e)) (q (w 0x12f415688008aef 0x115c4e384231156 0x21ac44c88210ca2 0x12722c1c8f3111a) (w 0x1276423888109ca 0x111422e88b900ad 0x2d0410084a707ce 0x11fc24e84fb15ca)))) (q (q (q (w 0x10dc32883ff0e1e 0x35c27f8079027e 0x1c6c341872915aa 0xcc40ce405790aa) (w 0x108c65186f10666 0x15c418868f10ea 0x2b5425480770e9a 0x15ac3cb858309fe)) (q (w 0x19e202bc007004a 0x1dfc38d88b50a06 0x19c00c84e501c6 0x13fc56a83ff10aa) (w 0x130425e8887104a 0x21bc5ec8981012e 0x15c0b288bb115e 0x942b587970302))) (q (q (w 0x26341c38b1480af 0x2d0406b83350956 0x108c37b84c1097a 0x19444c088ed128a) (w 0x676178888b10aa 0x236c4688873187e 0x1c3cb8057115a 0x158c44a40578ad6)) (q (w 0x1e5c02b800708bb 0x5341008b7a893b 0x23ec2fa84e50052 0x242c05f88e510fa) (w 0x14943cb8057000e 0x53624e813f004a 0x1e5c44084e515a9 0x268a2b1c49d004a))))) (q (q (q (q (w 0x220c5c78c130386 0x2b5408b83f301ae 0x87417882e90d06 0xbc440f89950d1e) (w 0x158c0a6849d0f2e 0x149402b861f15a6 0x270404b4117804a 0x24c40cb421d90ea)) (q (w 0x7b4345828710d2 0x13944d887931576 0x2d0409f8525043a 0x65c08b8832832f) (w 0x12740a685630792 0x45e3cb8057004a 0x23941e485071681 0x1e5c02b8025000e))) (q (q (w 0x22020a6c49d027e 0x4d41df41978a2a 0x13a421f80e50dba 0x287c5728ad507fe) (w 0xbdc17c881d10f6 0x4d609f82f10d1e 0x2d0409a83290439 0x15c0a681970792)) (q (w 0x45e24e81170f2e 0x251209ac9811681 0x236c43982f1055e 0x15c3cb81171116) (w 0x7b4005894e80af 0x1af41438aa908e2 0x14943478c8f1156 0x201404080ed004a)))) (q (q (q (w 0x1b92005c057001a 0x1ce439284f503d6 0x1dc331866708f6 0x106457b8c111172) (w 0x9544188c330b9a 0x31040b58c1d005a 0x1a44402808101da 0x215438d8711191e)) (q (w 0x340c084a90e9a 0x2c0128535035e 0x2ff402b81af0f2e 0x88a005c0570302) (w 0x1494434837513ba 0x1cc455481ed022f 0x2bdc647806f0d7a 0x69c12a868f01da))) (q (q (w 0x604620819f000e 0x20400581af004a 0x15c00688050f2e 0x163428d85fe800f) (w 0x140c11583db088a 0x6c42a871b0cf2 0x1af414382911552 0x30cc57b8c8f1156)) (q (w 0x2ff412a88310d1e 0x6ac0d78181005a 0x34402808101da 0x2c2088797000e) (w 0x1fe2003c02500ae 0x20cc555814913d6 0x27ac47a400b9136 0x1e5c55582791946))))))) (q (q (q (q (q (q (w 0x20cc2d685dd04d2 0x15e4e38882804b 0x198c355414d9226 0x1bdc57c41978122) (w 0x7ae64788550d22 0x1a8c5818a09109d 0x129c234899a8447 0x88c33180430c5a)) (q (w 0x2d0406b80e301d2 0x9ac13788191526 0x212c3dc829305e2 0x207a137c5351106) (w 0x18b42538469135a 0x244c137800684f3 0x1e5c0058025029a 0x940c083830afe))) (q (q (w 0x1fe2005c025117a 0x5244f582811676 0x2ca2012c00b1136 0x9be419814d84fe) (w 0xa064d682a509c5 0x4ac1b78b4f063d 0x2d043fa82c90502 0x2c4c59781ed01ae)) (q (w 0x1ad435f898713a2 0xbc414983670d92 0x81c5ab86e8850f 0x171c199833104ea) (w 0xa9642582f10132 0x81c11f86630445 0x261c4e88319003e 0xd8c36486b50d7e)))) (q (q (q (w 0x14d409d8137054a 0x212c17882930afe 0xc7c03b8196854b 0x1adc338899d031a) (w 0x9d410386e90d76 0xccc19880e301d2 0xa1c152898f0c62 0x2642e3857f1096)) (q (w 0xbc4149883304fe 0x9413789131106 0x22f400387970016 0x2332005c00b04de) (w 0x17c416b8223015e 0x216431580d1055a 0x1d9c13682710e9e 0x130425e875f0d7a))) (q (q (w 0x297457289c70846 0x13b43418c8f0952 0x223421b88991042 0x14d43cb88f310d6) (w 0x221c2bf80070996 0xac2012c00b112a 0xcc421140998ebe 0x19cc3b382771602)) (q (w 0x323c254826d04e2 0x2204485829305b2 0x147c41a40d1908e 0x1cdc00b82e30e76) (w 0x1de427089ad088a 0x20fc2bf81810256 0x2fa439b4223818e 0x25c43e88b41135a))))) (q (q (q (q (w 0x88c4c782f51576 0x31c322887d11f6 0x14d42bf80d1000e 0x144c40e86928447) (w 0x1e41cd86950dc6 0x19a44de8b1500ee 0x18ac2118bd30662 0x9c43a788590c5e)) (q (w 0x1b243af86f704da 0x2b9426084bd092a 0x1944476868310aa 0x1e5c0688223086e) (w 0x1c2bf84cb0a6a 0xa02068c0250016 0x1f9431682c9177e 0x274459781ed01ae))) (q (q (w 0xa4c35a86bf0dd2 0x1d9c51983388447 0x1c0428f884f0d6e 0xcc4332869b0d3e) (w 0xd8c1368271065e 0x12f411186c906ce 0xa4c4c080971682 0x20cc1a8886f17b2)) (q (w 0x34445b88251176 0x1c2bf84cb0a6a 0x220a068c0250016 0xcc4219422385e2) (w 0x220c21182931096 0x1af413682710446 0x244c4868c8f00ae 0x9400585350f2e)))) (q (q (q (w 0x9c421940d181a2 0xb64111c3330662 0x21d4347829306c6 0x323c36486bd0f2e) (w 0x20c447488af0d06 0x2c01280d111ca 0x23cc460400b8a6a 0x18445a088890f2e)) (q (w 0x2c00385350b8e 0x9644688991042 0xd4416188891925 0x9444a84371066) (w 0x960058007111a 0x1e5c10a84211225 0x1c0da86111682 0x1e441c40d18016))) (q (q (w 0x15cc136827100ee 0x48c04c426f85b2 0x9bc48540998d92 0x85421088471102) (w 0x3443cb86851682 0x940058525000e 0x1c0da88ea81a3 0x9ba091c0d10016)) (q (w 0x23943cb887509ca 0x9406888310246 0x6d445e40258016 0x1b0c53a40d1800e) (w 0x804017867b0b92 0x1a1409a402f8a4a 0x34445b879710de 0x149401288bb115e)))))) (q (q (q (q (q (w 0x229a005c0070016 0xfbc4198025872a 0x48e076817681a3 0x2e00380d10015) (w 0x51a09ac5ad16cd 0x3b404a4177852a 0xdac0ef895c812b 0x7fc43183751266)) (q (w 0xbc3c38bb107d2 0xbe1a885250556 0x29ec230899512d5 0x4dc03c829c83bf) (w 0x1a3c07688ee8503 0x1e5c14ac081050f 0x6bc006802d100a 0xa96005829d8302))) (q (q (w 0x2bf2155c0371851 0x133c31387c90ec2 0x149401580370076 0x44c1d389fe8057) (w 0x6d4545802b03be 0x45a015c0370a4a 0x149401781ff0ac2 0xd5c0fe82bc805f)) (q (w 0x25ac22287c3070e 0x2684015802f042a 0x67c00389ad142e 0xec462081a7100a) (w 0x2c00681af0302 0x75a005c2a50a4a 0x149400583ef004a 0x2972005c007054a)))) (q (q (q (w 0x22644468895086e 0x28dc4414025910e 0x108c3398b770262 0xa043f0402b991e) (w 0x15cc0e487f30fca 0x35c22284fd163e 0x215433884ab0946 0x1192017cc970ed2)) (q (w 0xee0aa84e1165a 0x22043f98293165d 0x119454841179132 0xac44d41b588be) (w 0x2f3c0da402b921e 0x105c1a541b58a46 0x125c5ec88f316ee 0x2d0457284b51902))) (q (q (w 0x117c5488445036a 0x1c23181170056 0x1c4433886830d92 0x1e5c647867310aa) (w 0x10e40f541df8016 0x220c42584d483fb 0x1a0c36481fd03ff 0x226c4758c970cda)) (q (w 0x1c0da88bd1226 0x6d600587970b8e 0x108c542874111e9 0x12142298647065e) (w 0x28ac548847306f6 0x10e40ff428188be 0x19b434186c915ca 0x244c44d88eb192e))))) (q (q (q (q (w 0x6d45a08281117a 0x1c2e3879703be 0xec3ae41b58016 0x129c25584690746) (w 0x35c0768b411896 0x242c419811704de 0x211c45d88991102 0x77e64786730a46)) (q (w 0xa0627783370155 0x5ec271806507f1 0x19a40e1815307fa 0xcbc62582810fc6) (w 0x222423f88330f4a 0xc4c1f989c706c6 0x21ac600802509f6 0x2084443888d112a))) (q (q (w 0x1ca436485230996 0x81c21940658d06 0xd8c37483330662 0x21f447d8645138e) (w 0x19b434186c9107e 0xaa4287417b992e 0x2d9c0fb85bf0022 0x116c13381c90226)) (q (w 0x138c26f805d088a 0x2c541e6806f08f2 0xe1c1d1891b083e 0x1bdc29a8181005e) (w 0x10dc64b876910aa 0x1a0c394870f08fe 0x2c52008c65104d2 0x19a2017c407152a)))) (q (q (q (w 0x132c008805d82d6 0x1944394870f08fe 0x17401540118d06 0x2d04419802f0022) (w 0x10dc23f84b51306 0x132c27d870f0ca2 0x1d7c3948523000e 0x5ec42a86f70d06)) (q (w 0x88a008c5350016 0x21bc58583670526 0x1b24008882517b2 0x5ec64b866d0d06) (w 0x88c1b140118a6a 0x1a3c4e382930057 0x5ec008883110ea 0x1b2433681df00ca))) (q (q (w 0x6d43cb8683192e 0x4600580070a6a 0x60401682951009 0xa74008405d801a) (w 0x2ab403b86f08023 0x19633486d90696 0x2b4c06b8ab10eb9 0x1f7c0f6800905b6)) (q (w 0xc62004c881011e 0x20e4199817b8452 0x2c4c09d801b05da 0x2d0408287810dde) (w 0x19c433686730012 0x215464b8c8f0526 0x226448287971102 0x2c2918007108e)))))))) (q (q (q (q (q (q (q (w 0x91430289268013 0x271c1b1895912da 0x121c43588f31926 0x6d629a8821111a) (w 0x1d1422983b716a1 0x1a4c3f088f50c02 0xccc19a81e50c8e 0xbe440e85c7065e)) (q (w 0x2b4c0ee41df85ee 0x15a447a81130b6e 0x9a42ee85df0b76 0x14d413e81df150a) (w 0x1a0c3bd808f0a46 0x48c4198c8108be 0x325c1e48b41096a 0x325c25a81231106))) (q (q (w 0x21d20eec3c91682 0xf245a081dd050e 0x323c3688797036a 0x2c00385c70012) (w 0x112424b40098022 0x10fc2158669070e 0x2b9434e84b510fe 0x215438886830e52)) (q (w 0x12cc1cc849e836b 0x13841e886e7088a 0x1bbc00d812b05c6 0x220407681050f02) (w 0x1c44338884711d2 0x77664b866d10aa 0x11dc44e820b0369 0x6e457284cb0a22)))) (q (q (q (w 0x8741f982f70f46 0x12d4091881d10fa 0x2c4a091c683192e 0x48c43a868f0526) (w 0x19b43cb845d03ba 0x240c98b41192e 0x2c29180070a6a 0x2614e80110822)) (q (w 0x4c419a828d17a5 0x1772008c6830d92 0x244c091c4670ea6 0x22ec42382d904d2) (w 0x2d6c4ed80ce8327 0x244c0958b3d1066 0x64c5a087810dde 0x215416c867104d2))) (q (q (w 0x31444238009000e 0x1e5c44088990302 0x29dc5a040cf9176 0x9bc06b819381da) (w 0x1c45d80cf1216 0x60462888470012 0x33e3cb88811132 0x6d61ab89e10a89)) (q (w 0x1c720eec0111101 0x1b9c38384b30732 0x4ac09b82e307a2 0x1d740768781002e) (w 0x19c43888a171682 0x7743f988550792 0x22040678411011e 0x314444c88e90f2e))))) (q (q (q (q (w 0x132c29a8181108e 0x19ea067c0070012 0x285c42181d103a6 0x276c54841d188ce) (w 0x21ac23389c704d2 0x222446041dd9136 0x221c47981dd1682 0x33c00585351042)) (q (w 0x171c00480070f2e 0xbc403f894483bb 0x7441d781b480ff 0x1fc50241b58d0a) (w 0x77e074818e80ff 0x9fc5ad89db0225 0x320417882f70582 0x1fc5a084b513ee))) (q (q (w 0x33c005879703ba 0x22f20f2c0070012 0x12d43cb85351186 0x1fc0f280cf1682) (w 0x33c004800703ba 0x6041ab85c70f2e 0x6d447541dd8f2e 0x4407687eb1682)) (q (w 0x223443a868f128a 0x2c003818103ba 0x25f20dac7970012 0x279c5f081d183a2) (w 0x225421b81bd09da 0x2c0038181110e 0x6d43cb80cf0012 0x2d0404a8364837b)))) (q (q (q (w 0x2400381bd00fe 0x1fe0da8797019e 0x1a14331851b1249 0x2d043a6833103b2) (w 0x9b413880e901c6 0x9bc04a84a90846 0x21d434788e505b2 0x238c4468831115e)) (q (w 0x2c00381b500fe 0x1fe3cb80cf0012 0x24541ab827d0f91 0x6bc4678c411456) (w 0x157c30441b58302 0x1dc33386ff0eee 0xccc1888af71822 0x215433886830ef6))) (q (q (w 0x6f645582890522 0x1c1c34f800303e9 0x9b413880ab0cca 0x6f442a871106c2) (w 0xa2455481b511ca 0x1a3c64b88ab0cda 0x6bc04080ed1062 0x34402802d183a)) (q (w 0x14d40c0879700fe 0x33c00480070996 0x2c7c09583d08007 0x121c4798c8080ff) (w 0x6d60018797019e 0x191c2dd861511e9 0x15945f641bd8c92 0x9f40de832f077e)))))) (q (q (q (q (q (w 0x21ec3d182f905ee 0x320407280eb103a 0x2d0425a807f012a 0x93c34186c90792) (w 0x6040058357036a 0x243cb8003019e 0x3b444141b5800e 0xf245a084b500fe)) (q (w 0xc0678007036a 0x2545a041b58f2e 0x25644688750792 0x33c3cb8003036a) (w 0x11dc44e820a836b 0x22c50b85110fc2 0x1e8c5018833103e 0x87453f83f305ee))) (q (q (w 0x21ac40e887d0d06 0x2d0425a81b5011e 0x2400187970792 0x1fa0dac0cf000e) (w 0x2d040da80ed096a 0x1c06780030792 0x33c3cb8003012a 0x285c50189a0812b)) (q (w 0x25462083b1035e 0x1c0048003011e 0x1a458f40038302 0x38c33340078ae6) (w 0x19d2004c00701d2 0x221c3d28075089e 0x221a034c8550dee 0x15cc58f882102ee)))) (q (q (q (w 0x2560b588ef1156 0x19e2067c08b0a21 0x22320bbc0450162 0x6d644588870c2e) (w 0x32120eec5cd11a1 0x21aa0f2c8d114a2 0x29a427341f78f2e 0x1e5c439887510de)) (q (w 0x12a438d874d03ee 0xc294821f10aa 0x87619a830c8417 0xcbc270812b0e11) (w 0x4d45168649090a 0x274c5148227083a 0x82c00185290b5a 0xbe418a83be8447))) (q (q (w 0xcbc2cf8b0b15de 0xa3c30086470c86 0x11142f985ed052e 0x207443d89571522) (w 0x1e5c43c88751102 0x88c64b876903ee 0x82e001820b08be 0x82c44c86a71385)) (q (w 0x28b430085128447 0x28a410f82270446 0x88e10580030a52 0x289c0e385330fd1) (w 0x45c51b891f0022 0xb2c1aa81b508c6 0x215438d86830d92 0x1b1208bcc8f0ce6))))) (q (q (q (q (w 0x26a405a88ab047e 0x1eec22b89c706c6 0x226444988f31122 0xb2c4458821110e) (w 0x325c52986830d92 0x5ac00184a90e9a 0x4fc2734117822e 0x1920dac8550e36)) (q (w 0x180c03a81ad137a 0x234c1da84d109f6 0xb2c0da882d11b6 0x19c434187290d92) (w 0x325c3b4866d10aa 0x143445640658526 0x23a428484d0835b 0x6b403282551062))) (q (q (w 0x1b2416581170526 0x19b442a86710d06 0xc254874d192e 0x1b54277845880cb) (w 0x6d619b81d90cd6 0xcec30282ad0bdd 0x91425e81b5049f 0xd8c27d8c81016a)) (q (w 0x23cc44887bb138e 0x20844438899111a 0x1a0c39486c90596 0x9f664b876914a6) (w 0xd8c50c851d11f9 0x1804323832f0846 0x2a4422285f30be2 0x325c3b486830d92)))) (q (q (q (w 0x19422f827d0526 0x171c001820b0446 0x16b412d81348417 0x4cc3f141358006) (w 0x222c4468821130a 0x4cc0b5824e8267 0x91404d84bd0982 0x271c05a836304d2)) (q (w 0x20843cb886b11e6 0x1eec4488893111a 0x294c44c8c8f0da2 0xc09a8c970ed2) (w 0x88e52c857c8267 0x19242cf8587079a 0xd8c640832f1112 0x117c3cb886b11e6))) (q (q (w 0x12a4368874d0266 0x226444987bb191e 0x4ce09a820b0006 0x16342c388670b55) (w 0x93e56a84ff0032 0xffc037874d17be 0x13fc28e825b8952 0x236c47e8905027e)) (q (w 0x93a13ec5c70006 0x2f7c2c380fd080e 0x12a438d806f0e9a 0x2344471885509fe) (w 0x23da127c5c7064a 0x29a443d895704b6 0x604127879710e6 0x4d410585c70006))))))) (q (q (q (q (q (q (w 0x2cac419424f8266 0x13fc12dc91f00de 0x18ac1b64287827e 0xa1c46983b50a3a) (w 0x26c5a081ed014e 0x9a406b80ed130e 0x25143368a530ed2 0xbc41498c97138e)) (q (w 0x4d4105800304fa 0x19e213ec133049e 0x8ac36488390caa 0x1a0c06980e30452) (w 0x238427f8ad5123e 0x954471883111d2 0xc127827d11a2 0x4cc09a820b0822))) (q (q (w 0xe1c07f878a849f 0x18dc21687430dda 0x39403780490cba 0x2e5458f818d01d6) (w 0x171c1e682231682 0x19c442384cb0822 0x3fe64b8a5310aa 0x8a42cf874b1101)) (q (w 0x3fc2c685870bc2 0x12a452987690e9a 0x23f4482851d192e 0x117c2e38003108e) (w 0x9f63cb887a81ff 0x255c2528445152d 0x1bc0c780d70f2e 0x4ac38987270856)))) (q (q (q (w 0x325c3b488550ce2 0x190c51a8622831f 0x1e5c4ab85870b3e 0x63e0c78b1f01ae) (w 0x125c1b98b6f0731 0x1b9c22284f30452 0xb8c270871f0cca 0x132c09581310aca)) (q (w 0x19940bf858a851b 0xa341df83330f0a 0xbdc17c80eb01ca 0x1a742028c8100fe) (w 0x63c5a08ae5096a 0x1ca420885c71442 0x9f442a87110d06 0xf843cb881e82ff))) (q (q (w 0x23c0bf83cd15ea 0x162c11582de82ff 0x167c11183cd0b0e 0x192405380e31682) (w 0x2514589801f040e 0xcbc19883331902 0x271c1b182f1130e 0x19b43a6817f0526)) (q (w 0x1a0c64b84a90d92 0x93c07f845f0006 0x5fe10581350266 0x20ca0c7c12b14ad) (w 0x1ba411d826918ae 0x21d43478149138e 0x63c0c6806f0f2e 0x19c433687690e9a))))) (q (q (q (q (w 0x238c42a8c970952 0x23c07f817f064a 0x82c09a8133049e 0x181440040ff8006) (w 0x271c1b189af097a 0x4ce43588f309da 0x1a0c364877b0f2e 0x226444688951116)) (q (w 0x4d607f80031042 0x16120bfc7971101 0x1c3c27d84bd086e 0x21e4437870b10fa) (w 0x3fc0bf883306a2 0xc341875f0e52 0x236c1cf88ba82ff 0x88e2b286648417))) (q (q (w 0x88c0c68b4f123d 0x7b40e2801f040e 0x9a44a283310666 0x271c1788363130e) (w 0xb2c14988330416 0x1a0c36480ff02fe 0x325c33688550ce2 0x8fc365869482ff)) (q (w 0x58448f89c70c0a 0x4f4419835110ea 0x234412a88e9115e 0x1dec36480ff02fe) (w 0x19b442a86710d06 0x95a0bfc003192e 0xccc0cb423b81ca 0x247c41580e3008e)))) (q (q (q (w 0x13fc00c87971102 0x211c46d892f027e 0x93e42a86710302 0x17ac2f4834f09f1) (w 0x3f426d83ad09d2 0x1a0c3bd8049008e 0x325c52988550e36 0x19dc36b83de81fb)) (q (w 0x3f433c807b10ce 0xffc1f980190476 0x21f42aa84ff15aa 0x21e440e887314d2) (w 0x63207ec0030d06 0x7c103822304b6 0xcc419981ed038a 0xd8c4c38269128a))) (q (q (w 0x3f414989c705e2 0x1a0c364824f0f2e 0x325c33688550ce2 0x10041a340fd8822) (w 0x644fe8b2301ca 0x9b4138831a8477 0x5844e3891f0c0a 0x239427f879710ea)) (q (w 0x3f4468825511d2 0xc341877b02fe 0x3f609a857f01fe 0x1bc42b280770319) (w 0x3a421183310cca 0x9bc13b826d04e2 0x20cc1a8888105b2 0x242c44c88471176)))))) (q (q (q (q (q (w 0x323c33988550ce2 0x247c1a88880826b 0xfbc2ce8b95044e 0x14a444c813503ae) (w 0x13042c241358afe 0x1944127c75f097a 0x221c21b8683004a 0x3f409a857f112a)) (q (w 0x95e001889101fe 0x1a0c1f98ae30f49 0x14a444a825703ae 0xc07f80fd026a) (w 0x142409d81e084af 0x1ba4268833303de 0x19144198363128a 0x23e43cb887d11f6))) (q (q (w 0x1a0c36488b7107e 0x325c33688550ce2 0xcc4574425b8006 0x261c136827101d2) (w 0xa4c4e3826f06c6 0x1b24459883710f2 0x9f664b866d0d06 0x1c3c27d84bd0b09)) (q (w 0x1612146c4370ca2 0x12f426087fb113a 0x271c1b180970662 0x2474146886f17b2) (w 0x20cc1a8827d0aaa 0x3f409a857f04b6 0x1d7c39486c901fe 0x95c64b8a530d06)))) (q (q (q (w 0xd440eb42578006 0x4ac428425b8a52 0x3f44ad8256852b 0x1f0c0c4899284af) (w 0x13842718445079a 0x1742152c38f0256 0x192c055859f110a 0x18043028603065e)) (q (w 0x21d40b089c706c6 0x20c4457883306a2 0x3f409a88e10aaa 0x1d7c36480ff11ca) (w 0xc12b86830ef6 0x226207ec0fd12b6 0x45c43541358416 0x19443e411781fa))) (q (q (w 0x1a032c0fd01fe 0x1b6436e80cb0de2 0x249429d86e50726 0x14740e2826d04e2) (w 0x2fd424a84bd0aaa 0x10dc328870f04fa 0x13ec08b817f00ca 0x1ca43cb81ad026a)) (q (w 0x1d3464b8a530d06 0xc07f80fd0952 0x2254099888a80cb 0x1dec36488211132) (w 0x2e1c41c41178d06 0x247c114822b0cf2 0x4fc27f80e901c6 0x236c482892f1102))))) (q (q (q (q (w 0x1a0c3648181108e 0x21f2099c8550ce2 0x2b9a09ac8fb1252 0x255c47b8a4d070e) (w 0x325c529818110f2 0x1e5c08b8133026a 0xc07e80650822 0x8ac33c416181fe)) (q (w 0x29c111891f031a 0xcc40e280e901c6 0xb5c1368271012e 0x271c1788363130e) (w 0x4d41f981610526 0x10443cb81170266 0x19c434186c900ca 0x3f464b866d10aa))) (q (q (w 0x1b62032c00301fe 0x1b94433865d0896 0x294449288b90716 0x215438d88af03ba) (w 0x2b9c41888e311a2 0x13fc5fa83870046 0x23a447088e5149a 0x234412a88e3111a)) (q (w 0x325c5298065064a 0x3fc07e84a90e9a 0x6d433440658006 0xd8c05a84bd04da) (w 0x300427d86e5138e 0x1eec443802510d6 0x226444988951122 0x1a0c39486c91042)))) (q (q (q (w 0x1c92012cc9714a6 0x249437284f30012 0x1474387847f0022 0x242c45d89031102) (w 0x1ca442388fd120a 0xccc0f041178d06 0x251421180b5124a 0x240447d887d0a3a)) (q (w 0x325c52988b711f2 0xc41984a90e9a 0x9c401180ca8267 0x293449286e504da) (w 0x13ec21b870f067e 0x21ec437895717ea 0x24743a686830e52 0x32e64b8a530aaa))) (q (q (w 0x35c053851d06d9 0xb5c04bc0971682 0x32c14982f11302 0x45c099827d0aaa) (w 0x294c3368797004a 0x12a43a68c970ed2 0x132c00180ff01fa 0x277c1cb402580ca)) (q (w 0x1304011826d056a 0x271c1b18981135e 0x13b455f8bf5016a 0x22443dd886b11e6) (w 0x208444c8893112a 0x294c341877b0d92 0xf8c59f4023992e 0x17cc300844509be))))))))) (q (q (q (q (q (q (q (w 0x220428e82930bde 0x325c3b488fd120a 0x271c178802a814f 0x23e441b88790526) (w 0x325c33686830d92 0x35c0d48b408057 0x21f439b89451626 0x19b435888fb0c8a)) (q (w 0x20ca065c08f192e 0x255c52683870d12 0xac34183f30f46 0x45e0018c9714a6) (w 0xbc44c080971289 0x32c2aa81170526 0x1e5c01180a70056 0x1da452980250822))) (q (q (w 0xc07f80fd192e 0x1e045a0402380ca 0x20cc1a884ab10ea 0x293458f838701ae) (w 0x23a447088e5031e 0x8c19288e3111a 0x294c3b4874d00ca 0x215464b84a90ce2)) (q (w 0x8e00180ff01fa 0x159428440259136 0x7c410382750cca 0xd8c4c383310666) (w 0x23fc441884b0526 0x1e5c45e891300ae 0x1a0c36485c7004a 0x325c33688550ce2)))) (q (q (q (w 0x502012c0030046 0xcc419980470d96 0x15c4418363063e 0x212c5fd8ad50f2e) (w 0x1b240c088dd1816 0x19b442a86710d06 0xae6478673192e 0x9ac19880e90445)) (q (w 0xd8c14c831f0caa 0x89c425888303fe 0xfbc12d859d00ae 0x14a4489889b0056) (w 0x19b434186c90afe 0xc6478673192e 0x9601285c70046 0x75c04780931761))) (q (q (w 0x22f40158af314be 0x1a0c394875f051a 0x14a447f8913121a 0x8c001889b0afe) (w 0x9601188eb004a 0x19ac143870708a9 0xccc0f680e308fa 0x2c4c2f985ef0662)) (q (w 0x1ba405a82691156 0x15c14982f106c6 0x294c3b487971106 0x147464b86d10d7a) (w 0x244c4258907191e 0x8c012889b11fe 0x100c2c640238006 0x1ddc56b830f0b12))))) (q (q (q (q (w 0xcc4199866b0eb6 0x1622012cc970ed2 0x2112015c229048e 0x328c012820f040e) (w 0x198a032c51d0846 0x6342c680190092 0xa5c188830f163e 0x19ac0ec877715ae)) (q (w 0x215433883310666 0x65a024cc970ed2 0x8fc0238019052e 0x2ab41a58b2f038e) (w 0x19cc42a8671043a 0x1e5c4414097991e 0x2b414783be814f 0x7da056cb1f0d72))) (q (q (w 0x2d634186c91386 0xc84295805b1045 0x2f843d288870386 0x6141f9828d1112) (w 0x302c09580b5194a 0x1ca4448889906aa 0x22342bf86830ebe 0x221c3cb843480b7)) (q (w 0x210408940b59116 0xcbc444866f0c26 0x21ac47983631902 0x226401180b50f2e) (w 0x1c3a05ac6830d92 0x2002065c4370776 0x271c1b189af056a 0x12f43cb886b11e6)))) (q (q (q (w 0x302c05a8ca5030a 0x222c44888991042 0x16c341877b0d92 0x191a02dc0030046) (w 0x2d619786491242 0x29a202dc05b1119 0x7bc4c340fd8f2e 0xcc418880e90446)) (q (w 0xbc41b18945048a 0x1b2409f882d138e 0x3f464b866d0d06 0x16c09f88db11a6) (w 0x1a14444405b8006 0x23cc4e18c810a4e 0x2264011879710d6 0x3f600186830d92))) (q (q (w 0x22640c28a751111 0x224407e8895111a 0x3f601180031136 0x1bc1c3842b1175) (w 0x3b437780b30f86 0x132c41983511102 0x215433888fd108e 0x138453a84451682)) (q (w 0x62446240ff8256 0xd8c4a2831114ea 0x4ac0c0887905e2 0x149a08bc6830d92) (w 0x4ce50286851386 0xccc1c68bed0885 0x1bec3328179092e 0x138440e8565088a)))))) (q (q (q (q (q (w 0x3b407582f705f2 0x1a741e88c81080a 0x4cc5a084b515ca 0x1b240958797022e) (w 0x215438886830e52 0x3b44a241178b8e 0x5063478875026b 0x119c5a0883306a2)) (q (w 0xc08b816189c2 0x29a08bc12b0046 0x2d044ec83d101da 0x3fc08b812b14ea) (w 0x8c02d812b01fa 0xfb447d40a78006 0x120c4ac883306a2 0x111424b83b90cd2))) (q (q (w 0xf4420280ed09c2 0x2d0425a8ae50d3a 0x1ca409884cb14ea 0x3fc42a87110d06) (w 0x8c02d812b01fa 0x3f40b080a70006 0x16e011805b0256 0x19bc08986cd0bbd)) (q (w 0x2d041978bef014f 0x271c3c0836304d2 0x226c419835110d6 0x215433886830d92) (w 0x5f207ecb1f01ae 0x26bc138826d056a 0x23cc4e384230042 0x3f444a879710d6)))) (q (q (q (w 0x16c01186830ef6 0xc44888991042 0x1104139865881fb 0x45e4ea811281ff) (w 0x58633587770c11 0xe040bcc39d0a31 0x139a0bec527122e 0x22ec4198b3d029a)) (q (w 0x236c42a871b09fe 0x536489879711d2 0x1bc0a681790855 0x443f98b8509fe) (w 0x2d0446d82250faa 0x1e5c4408b1f01da 0x9b441c414d9226 0x5e616c807704e2))) (q (q (w 0x12ac1ce87310225 0x1bc418b417f81ae 0x2c7c647806700e2 0x1d7406189a2831f) (w 0x45c214804317e2 0x1bc42381a90cf2 0x1edc0e188bb170a 0x22ec0bf8527031e)) (q (w 0x2e140a6890b02f2 0x1bc3f987d51682 0x35c07680e301d2 0x13fc00882250e9a) (w 0x1e5c44084a9163e 0xc423891311b6 0x30e07e805b0046 0x2ce20a6c3c50a5d))))) (q (q (q (q (w 0x16b44e18357081e 0xcbc053417f8302 0x1b244e3836304d2 0x215c43740a78d06) (w 0x29c0d6c87310f6 0x149c48b85f5088a 0x1a0c364842702fe 0x19c40c680d70e36)) (q (w 0x32620bfcb1f10aa 0x21d44e083ff09f6 0x2074437838f00ee 0x2d0445f87811222) (w 0x1a0c394818102fe 0x19c40c680190e22 0x8c3cb8b1f10aa 0x2fbc089417f8006))) (q (q (w 0x12ac08081b5873a 0x1c4280417d82fa 0x16b40a6899080e3 0x15ec1db86fc829b) (w 0x258c1fd869d0a62 0x10a42158875029a 0x22fc3c080e5103a 0x640bf817d1682)) (q (w 0x19c406b818d00de 0x1a0c42a8b1f0e52 0x8c00185c70f2e 0x235c02a887c829b) (w 0x14cc4694055907e 0x154146883710f2 0x5f6341875f0e52 0x328c25e84c10aed)))) (q (q (q (w 0x20940c283ff0846 0x22dc45988ad17b2 0x23820becb1f02fa 0x1dec3af88e5016a) (w 0x21d434186c906c6 0x22e421b819c816b 0x15642a871b00aa 0x209413885031071)) (q (w 0x91402a88b7115a 0x11140d689c706c6 0x1a0c36484270bea 0x63400c80d70e36) (w 0x149c58f88550ce2 0x1e041b240558afe 0x2d40be80551682 0xc3cb88550ce2))) (q (q (w 0x3f4061814d0046 0x1c433c405580b6 0x2fc39b80e30086 0x64208883f10fa) (w 0x1cc45f78116816b 0x63403780bf81ae 0x45e58f88550ce2 0x2d606b81a90169)) (q (w 0x102420581c30171 0x10a43f687cf065e 0x1ebc00880dd06c6 0x1a0c364818110f2) (w 0x10c281882e8173 0x1ce433b852100f6 0x1b5434c844508d6 0x61425e84c1094e))))))) (q (q (q (q (q (q (w 0xe1c1fe80b9149a 0x6a442084ab0226 0x294c42a871b0822 0x35c00c806f192e) (w 0x245c05a868307e6 0x53401181170a4e 0x2c7c02a80fd0186 0x19c40c686830d92)) (q (w 0x16c001879710aa 0x12d41f6887c8087 0x8c0218b410f02 0x19c402d80c3029a) (w 0x10e001879710aa 0xb4c33c80470759 0x27a443a80e3031e 0x35c20884ab070e))) (q (q (w 0x2d42aa891d0032 0x1b2442a8671031a 0x325c5298b1f0d06 0x5045a0407b91c2) (w 0x1543cb804300f6 0x16c0118003029a 0x44a021c0c301fa 0x28c052806b0082)) (q (w 0x1f5c3dc8bef0386 0x9a45a087f500e2 0xd7c00880e301ba 0x35c3cb888300ae) (w 0x1bc00c86c90ce2 0x13fc3418855163e 0x30c021884b11ba 0x10607e805b0046)))) (q (q (q (w 0x10e10f81191321 0x35c011819310d5 0x35c0c9888080ab 0x13ec23d88d880af) (w 0x6045ec895100ee 0x2f0c0de407b8d3a 0x21ec1df832f09d6 0xbdc17c807b0142)) (q (w 0x2b9434e8c81080a 0x1c43d188751382 0x2d043c080e5103a 0x1bc38887290266) (w 0x2154338818d0032 0x1a0c364805500ae 0x1043cb805b163e 0x21d202ac0030046))) (q (q (w 0x1e04488887d07ba 0x15c02a8a771682 0x35c01180410302 0x1e5c58f88550ce2) (w 0x220a02ac05b0006 0x2c7c06b80550326 0x10402d80230f2e 0x15cc05881468047)) (q (w 0x6d425540419156 0x302c0c5805581ae 0x16e527811280af 0x119c00781d5140d) (w 0x1c614a8780801f 0x1a0c328824f14b9 0x2cc3cb821480f7 0x3ac1c240a38996))))) (q (q (q (q (w 0xcb41c784190986 0x1c6c38886f70ce2 0x22c3c340b190aa 0x2d61d883210852) (w 0x197406980eb0321 0x86414b84f50e3e 0x238c192872d0a06 0x10040588c1d016a)) (q (w 0x1c6c3b48c85079a 0x215464b89fd0ce2 0xc34685290346 0x20c40c08c51111a) (w 0x34402844d035e 0x6045fe82550046 0x264a058c023035e 0x294471806f07aa))) (q (q (w 0xe3c64b8a530086 0x1f24141803f115e 0x20140cf8a2b122a 0x69c5fe8c41001a) (w 0x12e455040438762 0x61c03c8077063a 0x3440284db1326 0x60402188ce814b)) (q (w 0x13345534043835e 0x2a2426c8447079e 0x215438d86830ef6 0x2d637087730e72) (w 0x2c5405284cd0211 0x1c4437b8739016a 0x20141c788550e36 0x2c5405240b5801a)))) (q (q (q (w 0x20141c789bf07aa 0x2d429040a5801a 0x23942aa8a4d014a 0x2014457838f0086) (w 0x20c40c08bfd001a 0x215438d86f7035e 0xec2021cc9714a6 0x1a346288043053e)) (q (w 0x10142c240a58302 0x12e455340b586e2 0x13d439086db0d0e 0x136423d80b50173) (w 0x3132061c55509b6 0x10a41c38a4d0116 0xc8406183cd084a 0x68c00688050afe))) (q (q (w 0x1a0c3bd875f035e 0x325c52988550e36 0x13d41bb87228117 0x168420285d08187) (w 0x136423d80b901fb 0x1a0c3bd875f09b6 0x27a205cc8550e36 0x123c0c88aa10036)) (q (w 0x17e2084c4910972 0x1114084822f0c02 0x12c406141099062 0xe3406141178972) (w 0x45c11784970906 0xf4c1ed81091512 0x22c29388e30172 0x6bc1d881a3100a)))))) (q (q (q (q (q (w 0x1c4433886830ef6 0x3464b8a5310aa 0xc3468c510aaa 0x29447281810046) (w 0x1a345fe80b10086 0x9540c08c510006 0x162021c023035e 0x16600688050972)) (q (w 0x884089803d03d1 0x4840938c29019a 0xf8c01f808f0052 0xa9427187c9183a) (w 0x67c2708bbd0f1a 0x31040d3800d100a 0xf609581810762 0x11840f4877d0225))) (q (q (w 0x22e04783b108da 0x6bc346803d119d 0xa7401140a58302 0x13840b98c548163) (w 0x1bc222809d1522 0x344028191093e 0x67c5b487110ce2 0x138c0b7811e813b)) (q (w 0x2041e683010f7e 0x35c0c380ed1326 0x1f2401f8283013a 0x67c51580b1122a) (w 0xec462081a710aa 0x22bc1c78043014a 0x604001868d035e 0xfe011800d100a)))) (q (q (q (w 0x22942f284311545 0x644608849f00ee 0x1dec3af800d100a 0x215438886710d06) (w 0xaac0f4405980b2 0xf343c483e109be 0x16406b81871326 0x69c0cf8325135a)) (q (w 0x6bc41883b11882 0x325c5298a4d0aaa 0x20140c0868d071e 0x15fc2904059801a) (w 0x2fc42668a910e72 0x7a420d80370862 0x138426f8155079a 0xc7424f806f088a))) (q (q (w 0x1bdc338819f0322 0xec40d388550e22 0xe3c64b8a53149a 0x310450b800d100a) (w 0xf6429040378302 0x133444287390cce 0x264c21880870962 0x61c07580e50a0a)) (q (w 0x293428d8059006e 0x22bc1c7803f11ca 0x1bdc341877b100a 0x325c52988550e22) (w 0x604628868d001a 0x6bc00180a51062 0x4a01bc0430046 0x3dc5de811f0602))))) (q (q (q (w 0x7a40a880cd1346 0x31040d3819f010a 0x17d201fc08f0762 0x258c4ad85270116) (w 0x1666208a17007e 0x1c243048333173d 0x19e447280470aaa 0x7c4144829100b2)) (q (w 0x30ec55482d70322 0x17443a868f01da 0x233c01b8411007e 0x1a0c3bd81ab100a) (w 0x325c33688550ce2 0x604628868d001a 0x6bc44680a51062 0x8e00180230086))) (q (w 0x251c13489a71509 0x159c0a58a9c806f 0x78c142403f8046 0x10e63b8a9d1732) (w 0x66413f82ff147d 0x159c63b8a9d138a 0xb3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,159),(1,136354945515551),(3,123615579906890551083130902),(4,1012658830597341971164761939978),(5,1117021915707818015),(6,1761313),(7,71032472544639933867974770),(8,265742616732360733),(9,626452067739111748440538898577),(10,968390482010407111),(16,544997684231733304),(17,16644522015),(18,60150000983179944355979434067921010722),(19,1040418382992457758),(20,14161666199),(21,13355924648405873598509),(22,102265185058849),(23,7464753747913861870062463093432397),(24,136904365744242),(26,139104932528309),(27,1139543212648366112),(28,53198971783196262018416775),(29,986406529317183627),(30,76472638228453120475914267),(31,1085494516271808543),(32,122514779394514645811241173380281888104470),(33,136905372786832),(36,19940752678826947376076308444390621215),(37,1414163272303001611),(38,2332732149387733031558894057685023),(39,2332739577330310856690096788619295),(40,314457132859015865658455700498180610334835),(41,15704342561),(42,968387733029273623),(43,47525012556337707206358906388475019295),(44,9335174030110903517329),(45,968390482010407062),(47,240186967199498103152342990870),(48,240187269430925959919615164422),(49,113813211979915),(50,60150000983179944356001950966344859680),(51,62126165319697),(52,4178636935571471687224318767661087),(54,539806538902922684068173963286),(56,708172734943746073946409402399),(61,299615645572639807519500918816),(62,4243016879569996300310),(63,8080070268882895757334),(65,435807790716356108556700885127),(68,5111558441514758478453476220780603),(70,136901345615986),(71,14698537099),(72,1342130966025822218),(73,8670956121173276352647),(74,34231393808395795211561377983625420822),(75,34760528289403533395222557),(76,68457675951880885720917219554778955808),(77,1085464275340427320),(79,8523382168583398826098),(80,129207314800782),(81,319901816700703694232637421652249751584799),(83,626470505592088997794335350816),(85,1842034373491564578),(86,2332742041724413360315576598388762),(89,2312449737668424247267662166745110),(90,911160443089524823708240871501),(93,47756739275831658301095966),(95,8670938102372357783575),(96,1139512972521398418),(98,64987142222578064272023697),(99,131956093378672),(100,34758794281953104350126102),(101,3925385819705789048481302547166903240663228443),(103,8523382166934332498065),(104,129208120205519),(105,517972787932028935),(106,981886975428763675),(108,15089589791725851959306),(109,9186996507748172447766),(111,711652309847171095),(112,98967590625448),(121,212942008510136900825406062598),(122,1121528811856715921),(124,6641625090540633333793),(125,12415533088),(126,13577312603838975025229),(127,4169432588349677502481),(128,1085496716705767610),(129,986406529451401363),(130,93695994163116321102151711),(131,8296332498741585417643786171047959),(133,66196621561622239141576818),(134,136905372278937),(135,70730646661362233630933022),(136,4746653355892999837050313785360439),(137,14228750536),(138,1121512869139513513),(141,124829523335493560442282001),(142,4665493985154719288114523450630166),(145,76473450407675353024036978),(146,7416419864085382987921),(148,911199133143534076116367179830),(150,15089589791726120427526),(151,391236204690546197259889164318),(154,3209999211993493667871),(158,10551947481160811274251),(162,616562451916671906465533198450),(164,16980517037),(167,53330005327897),(169,707150362641645626),(171,113812943519879),(172,118207768846450),(173,680106769611423799),(174,19109620058469290697643035966793048090),(175,421969577030705656456758333513648002187274),(176,7626485626920758175445124525654050),(178,8043708259925788049435),(179,517972787932479526),(180,4746623651378161915600247674503200),(186,120410079911963),(187,23575935203518019092471814),(188,2292107897572530982293343431680006),(189,11585037196439035723821),(193,14362787926),(197,1288047087694594070),(198,1288047087694594062),(199,2292058378761258975208873144754191),(202,1121528813870399654),(203,32038157726939636452900870),(204,9187564043223227007144),(205,1049465171377447046),(208,10551785325185745502233),(210,65894057876106442438860822),(211,10604445729),(216,10470228001),(217,1121528264047263861),(219,118211393142935),(220,13892722831),(221,442401),(223,2064417),(224,39881261899389527615064919489227513878),(228,203417369329699),(230,91819019944070),(231,94018043199622),(232,579422135007119577697590755442),(233,124804368777350),(236,1819482839713120290),(237,95117554827398),(239,10551785325735635435527),(241,1121528813869998255),(242,856720401243228678676013572122),(243,1657386792527863825),(244,711649014735487009),(245,7932460283098153869329),(249,22747295617143131117063090150218298031348463697951),(250,1324114368224616454),(252,14698078355),(253,1121523315238051975),(254,7932536844291819167761),(256,1058472920454709362),(257,12323393397626606575630),(258,36225803781362843976263949142540419103),(262,72542412077327681185513490),(264,1612345298024603689),(265,136904701190297),(266,4766908536861892264854642502131735),(267,111829918476942290041921591),(268,517967839459205205),(269,69520835082764143993020438),(271,9335137998015014060238),(273,146092642294823503782681468934),(274,3357573164031870754841),(278,9335174030106943537182),(281,9150296712870456139806),(282,1062978719373975691),(283,136905372786737),(284,55497236448035541022426024510505631767),(285,3858185466848698294028083097479201133080797199),(286,326709291727606777539542656153031392100383),(292,4594454426482128090202614201080814515964362784),(293,98967926169768),(294,139103993348269),(296,30829084315358019092299782),(297,916141522391061676920597569591),(298,981886979790856219),(300,76473265746556739791331473),(302,76473745587105728426328178),(304,8276079805139411769038838992355361),(311,279798327340396848424480399382),(315,94904920068299343331254321),(316,581901642010853752308191379510),(317,901329760518984575620118863948),(320,279803768761040287306229235741),(332,777520040665467497350672293910),(333,1049465171444646094),(335,16174932113),(336,517963990765641781),(337,19109721485375612037220243545558081558),(339,1058472916629209118),(345,13892698183),(347,4868357695575536308212293714706464),(348,9335174026812368273522),(351,9187293788211378331798),(354,1139547611097325646),(355,313094008879909957326146492674090331275295),(356,1040449724912812182),(359,4868318102952823195197803130511385),(364,23878461900913993993945119),(366,9187446934790850691186),(367,29922832695026112912244742),(368,1139547611030405333),(369,15089702383366206349318),(370,136905372336297),(371,12986944727088460570656),(377,427446162770274949605395556754546774769695),(381,14942272545964605792262),(382,4464621029226963460152),(385,16980582581),(386,4178636947057226289832319783272479),(387,1085434036555808817),(389,139104932995150),(399,94909974516707936260407322),(401,819754099772031030),(402,1053968764360220768),(403,16926990841650492131721241),(405,16980582514),(412,916177787583101432530488442964),(414,1139544862318485692),(415,62129386946608),(416,1139514620849135674),(420,614090801750051959004069101598),(422,708177872841473406362957643807),(425,3925084978689973278402217170071018896395157510),(430,94904919856627961284608033),(431,708177872841491424609757823007),(433,1441218405239021600),(435,175925618933792),(436,1121520566324584562),(438,7505377983404543734616880419979314),(442,127008761258150),(446,1135044011469906035),(452,3579060206902842753046),(456,313094008879944619647467889291617976451103),(464,9187577554025263587538),(468,69823103931107737904537631),(469,481935193277063238),(472,10604380193),(473,508960090112991264),(474,916146359274931756155043266610),(477,3724613747301147556555900317651756403315171355),(478,891425031574052344718489354278),(480,314457132859010905435780910170481259077693),(481,23575640055607891937320966),(483,470998320466051795553780915749505871372314),(484,15503909071),(485,75264155635162102235725938),(491,65894353213230434427863071),(496,14698496147),(498,1612415116274950179),(499,1630431714076123171),(504,76171514199764863850987635),(507,139103993176252),(518,8855364996965891448886),(521,1044962122311000233),(522,856683827031219585549185794063),(524,856757880895007686586643243027),(525,1504246261309063238),(529,4026990624),(537,6287799533827022899667315183648802),(541,131955220938833),(554,12470404365078758055954),(560,120410819158130),(563,120410953375858),(566,120410684416114),(567,69521278363136448215449715),(570,981901281160478835),(572,8080583733674698309770),(580,8523328109439380889689),(588,1139547610761756872),(589,145656971818099976572352811655544552218634),(592,9335174029561348849864),(596,416),(598,28723388447),(603,8855364996969582485558),(605,6715317436811363737627),(607,1967614107852049919712115875201030),(609,103367400792108542871592982),(611,57493857433914094545907935961623740447),(612,36271058496239748084465688),(619,856683826994317094600625569815),(622,767579045237236939775961128998),(626,71032915135853724371771415),(632,9150404802557564420126),(635,1845907271737954225743232501956623),(639,409860003831472142),(641,12765628834200420605963),(645,117269752542751101043810383),(651,1585320401323032608),(657,15705333875),(658,129208120270962),(659,15705358563),(660,15436898419),(661,118211392708743),(662,124806650757288),(672,74959230424131299029811230),(678,1121523315976560841),(683,616564261504849560192244039702),(684,1967619063240644835135076318830615),(685,1103501769634365555),(686,16118775928410688939424373703618813967),(688,1139539913509396685),(690,14351832620417824284678),(697,17594266599438),(698,72846451389718905391685665),(700,14698602643),(704,16712081577),(710,58830449360938),(716,8670987641972487217325),(722,131951999451169),(734,1121528812594921645),(736,12322906976431257542726),(737,120410617798861),(738,1135039063399170220),(740,98416425255046),(744,1657386792527921232),(745,1657386792527921200),(746,1657386792527724592),(747,1657386792259289136),(748,8043600154838469697559),(755,1751932143837470730),(763,12617969311018801094687),(765,215426957192795951297850392586),(767,124258908258418),(771,2332739575213509968141141441503258),(774,16643981342),(775,136905641074802),(776,129207314866290),(784,2140056523923073073162),(786,1135041810433212531),(793,1693419988130267192),(796,1121498023584948377),(798,1121530463808970936),(806,63779392602162),(807,18438295717155610491609113),(808,508960090113040416),(811,819742001720664094),(812,4169432579003828797472),(813,199018853261347),(815,9298140900125109903382),(816,1769933346462318598),(817,1823976541990764550),(818,1747425245675192354),(819,1841990940500246534),(820,3431499767861029175324),(821,1842000837849972770),(822,3449143),(823,139104395829436),(824,3514655),(825,3547451),(826,355801964828868625),(828,23575307942155871548686342),(830,3186967),(831,9335174026808475754610),(833,413),(834,8338914727845095194738),(838,126454441230369),(840,3547423),(841,1769943243812044834),(843,1805972040831008802),(850,9187239745015581425809),(852,16980541613),(854,12618090908207934595091),(855,14430101639),(856,1080984320984899696),(857,3187015),(858,3383607),(862,3547447),(863,3383611),(865,129207784136843),(867,711649014735487006),(869,792375319070627035314632597536),(873,14430126215),(874,222656742391880),(876,213310893555784),(878,224306009833544),(882,1630361895557636173),(884,11437499272096421175334),(885,3285353),(887,10551929453568162258958),(888,14351814606019314769930),(891,3514703),(892,24181431311140196295327758),(896,3187027),(901,1080977172481114166),(903,12987016787981905813536),(904,3514711),(905,120410953392282),(907,139104932995279),(909,3514715),(910,846853145309220564801958363154),(917,16118735368545661489750376910095007750),(918,111829881547431942942285874),(919,9187577553474702426318),(923,1080944184179867760),(926,1121528813869924466),(927,129207784546474),(932,503677388429974213412066372574765765722146),(934,3416427),(935,4021867640762111950892),(936,1121523315976626377),(939,981902930495455347),(945,136905574195431),(946,13208990287238907355206),(947,3416435),(948,3449203),(949,986406529585971350),(950,371),(960,10551929453568162258970),(964,986405980367044723),(966,9334831712004035788945),(967,8892393559566422835232),(969,86441553801713007995387935),(971,183),(972,8855274878243026100282),(973,1080950781651591198),(975,118211594100883),(980,1666466566462398514),(985,4868318102952823195198904185651231),(986,1139547610090717298),(989,8634112156672665083962),(993,47834259308566),(996,98967590600800),(997,856730678146176996345218580572),(1001,139104931954745),(1006,481935743771099215),(1011,139104396075125),(1020,837768498281513018),(1021,279803768724200842354540027938),(1024,2292152473086421845668033351524386),(1026,14362001441),(1029,12987016787981905428497),(1033,12987016787981637378080),(1037,136905372827879),(1039,819735405792378934),(1041,837749804301860922),(1044,139104932561010),(1045,517946946456313882),(1049,174),(1052,9804172110392769374371233895020576774),(1054,187),(1058,517972787999858726),(1060,1121530462801936498),(1062,138550546104488),(1063,93702598165047054264844328),(1064,129207314800794),(1065,1837521980254511180),(1066,428),(1068,13577312604388730871887),(1069,12684034080),(1070,120410617774219),(1071,810742502202261534),(1072,8523413693231168536710),(1074,826978101976098343806891646990),(1078,132044015322234732487722010273600252330002),(1083,8855401038963023216698),(1087,15200626076826045120544),(1095,1121528812528042168),(1099,846816880043695580120248672326),(1103,1010265461108056599134906605597),(1105,106394327382977051152007200),(1106,284752506234715910803514540038),(1108,1967616587058371811065198912200732),(1109,30790016974870),(1112,927840490828922958),(1116,104576031409769848825667615),(1119,8043744286519219970071),(1124,542281209981927381692559122446),(1125,65893320177534713776046112),(1127,16912728097),(1139,1116992773749678110),(1142,53332488618016),(1144,1080962878159519856),(1147,65893320177534707198853134),(1156,3813583975953095399874167421898407295639011343),(1162,139100368904306),(1164,1139539913509036205),(1165,12322934001327489499206),(1167,517946396431958042),(1170,13355924648407215857675),(1173,21925134060230659347520825251581982248843505516550),(1174,10551947470165694996502),(1178,136905372328105),(1180,623997044324473768516387455091),(1181,594277112176858300195380060191),(1182,837755298839748666),(1183,8486484160886587252763),(1184,2821370974911603770029138122857769021051502623),(1185,4422075381114015604583023365054478),(1186,2176968032515577339926),(1188,16174686353),(1189,2250764014361141116938),(1193,15717659148631343712256006),(1194,111230030553349177867632670),(1195,8634112154473641828406),(1196,66528238829624),(1197,15772377295),(1199,9298240006267967209642),(1200,129207314825423),(1202,1139547607003398258),(1203,13892706439),(1206,66527433523256),(1207,86441775180671684450902047),(1210,118210990121095),(1212,10551974509357457203214),(1213,1085496717980590253),(1215,1441184320109936669),(1219,1396182408629731366),(1220,63779392733266),(1223,36574249064727902658232346),(1227,3514721),(1229,138548264124550),(1230,3416379),(1231,9187577559522016379086),(1232,80273610948704),(1234,6774587279018832520536411041497158),(1238,129207314391179),(1241,932353976664580118),(1242,1139547611097555058),(1245,120410952753266),(1246,436892599731879950),(1249,96723400707168341942788128),(1251,66524144861216),(1255,1139547610090455154),(1256,11437499272096421175318),(1259,139104932921458),(1261,139104395829424),(1265,8670956121173276205203),(1266,1040449725651321031),(1267,66195551420748845068066905),(1270,8633787858466026315806),(1271,6641625099887354978334),(1273,139104932503705),(1276,76473745650164370754699433),(1280,139103993151661),(1282,986406528108871734),(1289,1121528812594897041),(1293,139104932921525),(1294,1058466323318284403),(1295,29319845736439718850330655),(1296,199018785882147),(1297,8634058098081557733406),(1300,1139543212648317098),(1306,16980476085),(1307,11585073225236054728730),(1309,13355960682153647882282),(1310,139104596959389),(1312,1139547610493157490),(1315,139104932765884),(1316,131953073455153),(1321,3449191),(1322,62266394973562410019053594),(1330,16710967353),(1331,1121530463741853896),(1332,8043618185727237677083),(1333,1135044010866016371),(1335,1121523315976298665),(1336,1035946125889749192),(1339,120410952876146),(1340,129207314784410),(1341,120410818691186),(1342,16712106153),(1346,4026925088),(1349,1085496717980950733),(1350,225330477507074490447171829766),(1356,9002979499001490104468),(1358,136905372786864),(1362,16174678121),(1365,9335137998015349252265),(1370,1441184869798633497),(1371,1139539913509298381),(1376,136904701657257),(1381,792721505616273543),(1382,1058470171944280203),(1384,94904698711896048877920306),(1386,409860003831472150),(1387,112443752355270242096021554),(1388,127008023060630),(1389,1040451375120064627),(1390,827042477460455760500823244872),(1391,127008761307271),(1394,544988887064903712),(1397,130306826453197),(1398,1098995421160906905),(1399,517973337956999210),(1405,6494015110253986848908),(1408,61479228978963046655479206816164151330),(1410,9187537021625127215218),(1411,127008760971369),(1412,12322785372643577290769),(1413,53330340937759),(1415,1085496717511073962),(1417,11437373169657520209951),(1418,1504253408134668358),(1422,100949475365906288218857546),(1423,17594266632214),(1425,104576326557677776622018591),(1426,950361788171845811),(1427,112443752355270242096283730),(1428,139104396075184),(1430,120410281820299),(1433,792729751214448679),(1434,1080966175620202557),(1436,7600878292668978028559),(1439,1139544862251368652),(1440,14362820694),(1450,7505070978810781734718419558088734),(1456,8855148803290304872478),(1458,139104932561077),(1461,16712007737),(1464,14430027799),(1466,1666466560019808338),(1471,981871590654828571),(1473,981902930159935603),(1474,9335020892325443477618),(1477,1067473522573025395),(1481,9335174029561348923596),(1484,136905372786872),(1485,139103992914077),(1488,16711614581),(1492,1072108970797892674968132771862),(1493,9187500967539139477657),(1496,9298240006262598221958),(1497,9298280541963484291187),(1500,500915584819723041118006952914951292125218),(1504,136904768422005),(1509,13872496536165609562167),(1510,129207784562827),(1514,986405980031524979),(1515,1666456664415027250),(1518,100949475365906288218857486),(1522,111829881506892948957519927),(1523,9187500967539676381337),(1524,127008022667399),(1527,118211795402866),(1529,16174686381),(1532,132506923630797),(1533,86447494243346119557120014),(1534,119857371365409),(1536,8855364999164310536224),(1540,851282596570955932),(1541,1135026965347295259),(1548,9334831710354567012497),(1550,113260301500449),(1555,8486488680436583743688),(1558,127008761372807),(1561,128653464518689),(1562,1053921485226065969),(1567,8855419053355559501905),(1568,10604478497),(1571,8855364983771751915550),(1573,1040455773166362759),(1576,136350046027809),(1578,139104396075196),(1581,1450155),(1584,1040451924875927757),(1586,96768433111182),(1595,136905372786861),(1600,1139477232084254752),(1602,12765664862997775466522),(1603,9335137963375833579550),(1604,16174686377),(1606,136905372786869),(1607,432),(1609,53332220182560),(1611,420),(1614,39881586467469552325583787078661169178),(1617,3758489632),(1618,8855419042361449373723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ca02ec5810e79 0x1864089408183c6 0xba442d8646810b 0x382043c0230c7e) (w 0x16cc2a18597049a 0x186c30c81130eae 0x8c2b7856d010e 0x9b4257874e810f)) (q (w 0x145c1c488590bae 0x5940c48ca51926 0xd444a18a55060a 0x1ca401f843b0302) (w 0x2d0441986830ebe 0x21e2bf8553010e 0x108c045c32f07ed 0x190456d811305d2))) (q (q (w 0x8c043863b0c32 0x251441080ca813b 0x5940c48ca5012a 0x250c52a8c931672) (w 0x29241a8830507ae 0x328c39486710dee 0x2745a0868310aa 0x15fc043864105d2)) (q (w 0x8c01f843b0302 0x21bc08d875e810f 0x235a04ac1290f46 0x1e9a04ecca5193a) (w 0x9cc61a87ab0756 0x296341875f0bae 0x2c62a98757070e 0x29403484930349)))) (q (q (q (w 0x186405840a59926 0x252058c0230c7e 0x1dc03c83511072 0x1e741ea813f0df2) (w 0x30d43d287ab0f4e 0x3fc524827104da 0x2d0405882e90cb2 0x2740118553014a)) (q (w 0x1eac2e087a6812b 0x328c03386f7186a 0xba43ab838710aa 0x24b408386dc814b) (w 0x1eac3d3879d05ce 0x1bdc25784b300d2 0x324c03387290ce2 0x2945a0868310aa))) (q (q (w 0x190431d82e90c32 0x21c0b4809d012a 0x8c01f843b0302 0x22f40f587b880d3) (w 0x21e034803f0876 0x22f43dc84931611 0x2154649865f0dee 0x2540438b40812b)) (q (w 0xfc21d806911d6 0x22dc41f815c80d3 0x1f1a043cc3f194a 0x20ac06b87e50782) (w 0x25656a8011044a 0x21c21b888702ca 0x103204ecc3f0302 0xfc034809d0f2e))))) (q (q (q (q (w 0x13fc00c8178813b 0x2c643a826f014b 0x22bc46888e50f2e 0xfc04e888d1062) (w 0x103421b8086813b 0x30fc4198351040a 0x1e5c18240878a6a 0x1c6c043825503ca)) (q (w 0xfc04e8b4110aa 0x27603c8178810f 0x22bc46880b111c9 0x23c205cc88d1062) (w 0x84c59a83591282 0x1f4441582d913e6 0x225441f887d059e 0x30e0118ca5116e))) (q (q (w 0x35c06e80510f89 0x24f41dd818b0682 0x215447686710dee 0x2084445886b1802) (w 0x26f427940f78302 0x11fc0c480ff8e4a 0x324c476826f0012 0x29a409d813f105a)) (q (w 0x8c4070400981aa 0x99c0bc887b146a 0x11142a381c91172 0x174425384ab0b3e) (w 0x1bc03c80d704d2 0xcfc3af871b0ed2 0x215464b84ff15aa 0x3562b785530d06)))) (q (q (q (w 0xcbc06b80510bb1 0x44415826f0fd2 0x2406a882d10e6 0x1e5c0c0856f01ee) (w 0x108c045852281ab 0x22e3cb80f714de 0x3cc25380a90ab5 0x5e425f848d01ae)) (q (w 0x1dc03c84450392 0x1da406b818d094e 0x325c6498b1f0ce2 0xff4045800910aa) (w 0x18ec17486190226 0x30c56d80d50c82 0x8c03480870f2e 0x254437408b807e))) (q (q (w 0x22c456888702ca 0x1a603487970302 0x20c445780b111a1 0x1a41ab408b911a) (w 0x1e5c0c080c30116 0x32c3c04069807e 0x2084445889510d6 0x2c8c27b84fe8117)) (q (w 0x19c4439881d0832 0x25642a871b0e22 0x2543c080091949 0x19c434187290116) (w 0x12cc25788550dee 0x814456408b9926 0x25404580b8812b 0x21c3cb80691682)))))) (q (q (q (q (q (w 0xd9a034c03f0a6a 0x29458f408784e2 0x237442588831816 0x1e5c48688bd1136) (w 0x221a045c03f00d2 0x10dc48640958f32 0xbb404340a5917a 0x2c603c81de810f)) (q (w 0x12ac22283870111 0x35c2728907094e 0x9ba044c18115aa 0x212c0448b4101da) (w 0x226c441890d117a 0xcac46e832b014a 0x1e5c011803f0116 0x8c045832b11d6))) (q (q (w 0x90c2f38754807f 0xb9c09e858704f6 0x1ca4338858d0e9a 0x1a0c42a83d50952) (w 0x22644387bb1126 0x19410880250159 0x12a428e8a530e9a 0x22cc41288b5192e)) (q (w 0xb72052c0230c52 0x17742ef85af0ae2 0x30e28e80488173 0xc7c16a82691665) (w 0x20cc149860705b2 0x1bc44188bd1096 0x325c33684ff027e 0x237406acc8f0ce6)))) (q (q (q (w 0x14a42bf821f1136 0xb841db846e81e7 0x35c06e84a70992 0x11fc44d8b1f1682) (w 0x32c173870f0f02 0x221c44a886b1802 0x1ca431488211116 0x215437b86710d06)) (q (w 0xccc36581f28197 0x24ec16c891f0662 0x1b2441f887d0f66 0x8c64b866d0d06) (w 0x2a41db8a8c81ef 0x11d4237841b0392 0x12ac2538387088a 0x13a407b843705c2))) (q (q (w 0x215438d86f7082a 0x4fc0798c970ed2 0x35c011857f01aa 0x2a656a84ff0032) (w 0xcc4199804712a5 0x21c51b891f01c6 0x2a445b882510de 0x2b5427f813f0032)) (q (w 0x323c33986830d92 0x240c640a981e6 0x21cc46b80b102f2 0x19c44168c3f115a) (w 0x1cac437400990aa 0x8f425780e50392 0x2d0422680ed190a 0x13fc09f80a90032))))) (q (q (q (q (w 0x3cc065800915aa 0x215464b871b0ed2 0x1e5c01f80230302 0x2e613f80b88153) (w 0x35644381fd0f4a 0x3b420c80610435 0x4f405880d51682 0x19c4388871b05ce)) (q (w 0x21ac34188550e52 0x186410888b110e 0xcac05c81fd0f71 0x25bc4da88828173) (w 0x3cc45f811c81e7 0x2e45a088550ce2 0x2e419588bc8173 0xfc0c0835700c2))) (q (q (w 0x18605480230f2e 0x5e205cc32b1135 0x3de48680f39096 0x2b5427f80191106) (w 0xd7a083c32b117a 0x2d0442a86710656 0x41e08380b88213 0x35c45f81790405)) (q (w 0x215413780e90dee 0x30fc456887311ae 0x18405c8107105a 0x1863cb80230152) (w 0x2262e380891115 0x1aac048850b0ab1 0x38c37886630666 0xf9c20a891f146e)))) (q (q (q (w 0x2d0405284c7027a 0x13fc1e380d70032 0x1c6c338813f15aa 0x1d34647867310aa) (w 0x24604485c70952 0x57a052c445133d 0x18040528b4108a2 0x249401583b50be6)) (q (w 0x235416c82930a3a 0x234c41688ad10e6 0x1da433680890122 0x8c254874d192e) (w 0xccc0bc892a8113 0x1c6c26383e7146e 0x4fc647867310aa 0x13fc56a801901ae))) (q (q (w 0x21c0618a368123 0x22dc412886f116a 0xf1c5a080911166 0x1a0c3648629027e) (w 0x19cc42a871b0ce2 0x2240658009191e 0xfc01184a90e9a 0x126a004c0610f2e)) (q (w 0x22f442587cb027a 0x19c438d89071106 0x60412e885515aa 0x22608480b90a4e) (w 0x24044832b11b9 0x1e5c01f802300c2 0x1f240a488ea8013 0x23940e1810d057e))))))) (q (q (q (q (q (q (w 0x1d43f581790f5a 0x13fc00880d701d2 0x234443a88cb15aa 0x244468831115e) (w 0x2601181810f2e 0x129a01fcbb309c1 0x10a030c7630c4a 0x159c01b852300b2)) (q (w 0x19242df88b08087 0xde404f405996ca 0x2260aa8b2c80eb 0x15ca026c8530099) (w 0x24642a86f710ca 0x63407582e30099 0x215433889bd0ae6 0x5ac21788a8813f))) (q (q (w 0x1ab40c0820d009a 0x13642a8711071e 0x13421b889f1151 0x199c1c786830e52) (w 0x1ab404f807900ee 0x13642a8711071e 0x1dbc22284af164d 0x6242b284e10436)) (q (w 0x1da441288870256 0x214c02f409f992e 0x4dc0c482e30bf6 0x2c7a02fc07700f2) (w 0x252454e40418082 0x29644381fd0f4a 0x10c3c0812b007d 0x215433880a51682)))) (q (q (q (w 0x2a72052c02310d6 0xdc291819504be 0x56a01bc56706ae 0x2e64646806105d2) (w 0x8c0c080371106 0x15fc1794037814a 0x148c441884b117a 0x10c33686731272)) (q (w 0xdc5a08c97191e 0xa6a01bc023014a 0x44a021c641111e 0x108c1978a4701ea) (w 0x9fc4ed804305d2 0x7f43d288330087 0xac3a44061910e 0x1ec4015c51d00ca))) (q (q (w 0x1e7416c82691652 0x171c0fe87a30f5e 0xc2c64b876914a6 0x18441986290086) (w 0x2294217889e8087 0x1f0c03b89090cce 0x1e0405884b30d5a 0xe441c780ed0dde)) (q (w 0x2084448888710d6 0x19c434187290302 0x14ea030c8550e22 0x255c1c7806514ca) (w 0xf94314887910f6 0x21b2052cc9714a6 0x41458981370412 0x19c414980ed0f02))))) (q (q (q (q (w 0x2a664b866d10aa 0xb1c13f8b29014a 0x325c52985c707ca 0x2d04030830b1066) (w 0xdc254874d0086 0x10e01180090f2e 0x252c310823f1509 0x161c42283d903de)) (q (w 0x167c2a982a915de 0x177450985df0ff2 0x1eec419827f126a 0x7f454587a51126) (w 0x2244443886b0226 0x1d22052cc270a52 0x2bbc28e80650452 0x325c3b48a5311fe))) (q (q (w 0x17742cf89070cb6 0x2a2c44187b904fe 0x14a42e386290226 0x309c05281fd1066) (w 0x220a052c8bd06fa 0x325c52983e50152 0x2945a08061117a 0xdc254874d0086)) (q (w 0xde3cb80090046 0x1a0c3af82491509 0x7b422285568087 0x2b642a784a301ae) (w 0x3022052c56d0746 0x16d431f8a7d0682 0x44c24c8619148e 0x99401c80e08173)))) (q (q (q (w 0x58c0b9816d1046 0x28d42cd83e11402 0xfa453c83f7046a 0x148c05280b90b66) (w 0x158405c40398a36 0x11a41f588228173 0x213a061c4e109c6 0x1994350828b05d6)) (q (w 0x1dc07186f10cc2 0x30c095818d163e 0x312c3a880b90942 0x10c134826d0072) (w 0x19b441980870162 0x325c3d286c90ce2 0x2540f5868310aa 0x2084443886b112a))) (q (q (w 0x2401b87970c52 0xe601185350302 0x16d431f81711811 0x291c389845b0916) (w 0x10e08984990c32 0x14b203bc5610ea2 0x7e404ac1d303f6 0x1f8413c89ad1736)) (q (w 0xc0c291857f012e 0xd1425d80ac812f 0x12842df8649065e 0x29bc3a8887b0646) (w 0x20cc181809700ee 0x207443e809904e2 0x1a0c29a862910de 0x11141d040978046)))))) (q (q (q (q (q (w 0x146c2f785f30c02 0x1fc40448736815b 0xb8c0c64089818e 0x215433880b102f2) (w 0x1422a81c88187 0x1c7c39280c30e02 0x1944387847f09e6 0x1d4425083fd0112)) (q (w 0x1ca424684cb1896 0xa4c05680110d06 0x164198c970ed2 0x22c4250834500b1) (w 0x28f202cca6f0ea2 0x1f9441980590c36 0xa4c0568077000a 0x325c3b480970022))) (q (q (w 0x2401b87970072 0x146c01740058046 0x123c58f805f0bda 0x1e241e6891b0926) (w 0xc8c35486010c32 0x244387821313e6 0x21f420684b7095e 0x21bc435881d0e16)) (q (w 0x1bdc341875f0e52 0x2d0464b876910aa 0x1fe460c87e28073 0x84c4f987a50aba) (w 0x225443b86750e1e 0x1a0c3948821110e 0x1665a080230256 0x714104801b04a1)))) (q (q (q (w 0x1640828945026e 0x3b43778781008a 0x325c338866d0072 0x14d40028b4110aa) (w 0xdc3cb80090046 0x216429b8338800b 0x2ac3a78b150e0e 0x25fc19883330cd2)) (q (w 0xba430084231946 0x44c4fc8a7d076e 0x15fc48c85610646 0x1d7c36485290996) (w 0x325c3b488550dee 0xb8440e8879091a 0x1ca443e870f0606 0x11145ba40398d06))) (q (q (w 0x17e538805994ce 0x1b7426480d9000d 0x1b94492805f076e 0x11fc01c887b12ae) (w 0x1c2c43e870f1066 0x18a4437886b103a 0x325c3b486830e52 0x3740204007891a)) (q (w 0x108c65187c50502 0x1fe44fc82e90612 0x2e448c8561076e 0x1c3c18188210996) (w 0x8c3418729112a 0x132409681a08073 0x17c1db86dd0cd2 0xe444987bb0dca))))) (q (q (q (q (w 0x2c4387883308fe 0x20844438c01112a 0x1a0c39484cb0c52 0x325c3b488550ce2) (w 0x12a43a68007091a 0x1e5c01b80050a52 0x2dc201cc0230012 0xb6439b8299074a)) (q (w 0x19cc64b866d018e 0x26f43344041991e 0x1944387817908fe 0x1a0c39484cb0082) (w 0x215433880b10022 0x299429e4041876e 0x7140e588370dd2 0x17e64b8a530cda))) (q (q (w 0x2b342b080410085 0x3fa020c57f0046 0x1c3c0bc80c308fe 0x4434187290ca2) (w 0x22642a86710162 0x23e4480802b056d 0x18a441980410112 0x325c3b48a530996)) (q (w 0x8c29484a90e9a 0x108c32787c68057 0x22c44fc82e90612 0x1f945cd85610606) (w 0x2bac32140418022 0x17cc3008445167e 0x22d428e80918bde 0x17c01588b30082)))) (q (q (q (w 0xdc00380390526 0x12a43a68c970ed2 0x1429487970012 0x207402640078046) (w 0x174a015c87910de 0xb7c42982990b4e 0x22cc45b851d0a72 0xbac33380a9013e)) (q (w 0x4dc0e282090036 0x1e040828945008a 0x18401580ed0dde 0x19cc0038b41047a) (w 0x323c3af86710cda 0x143418855192e 0x132c01186290302 0x1601b87970012))) (q (q (w 0x1b4c0fc885d03a5 0x44a003c45b094e 0x1e0038a6b0ada 0x220a015c469103d) (w 0x226a01cc797000a 0x212c044404d800a 0x132c0268061921a 0x2401b80050072)) (q (w 0x2a201cc005117a 0x19b444d8105038a 0x18444d404d992e 0x18645e88830996) (w 0x119c1e58aeb1035 0x2f4085408980ea 0x29dc4dd84e102a6 0x74a04bc4670996)))))))) (q (q (q (q (q (q (q (w 0x1fc401d809f9376 0x232203ac075018e 0x19c4058807501e6 0xcac23388550022) (w 0xcac0448097117a 0x1e5c0048a050d0a 0x2a7203ac0230072 0x1e5c0c0835703c6)) (q (w 0xcac44140898046 0x1e407b889a812f 0xcac45e80ed0ae6 0x1d45a08089012e) (w 0x1d601180390f2e 0x1ed44e7846d0181 0x2cc10a85271106 0x21bc40e8a051682))) (q (q (w 0x94203cc4cb10f2 0x2792044c209038a 0x25e25384ab08b6 0x274409b808905b5) (w 0xea44d940898526 0x2c6307863e815b 0x2e601485c90bfd 0x3f205ecbb312c1)) (q (w 0x1c7427986e50a6e 0x19e438387251016 0x1a0c3af872905c6 0x12a43a688550e22) (w 0x2cc09b813b0262 0x2d447640c1827e 0x9040cb40b5887a 0x247c07181c7008e)))) (q (q (q (w 0xeca00cc0191056 0x1d7c05a40478982 0x6dc02d40b58d06 0x269202dc113073a) (w 0x12bc21b870f071e 0x311c2a040c38966 0x32e234879e818f 0x138c2228bd70d85)) (q (w 0x32c36383f509be 0x12cc06988a481b3 0x11143978b4117ba 0x1b942f785f30c02) (w 0x194438789ed124a 0x200c40688110526 0x265c37b87f70ffe 0x1d3464b876910aa))) (q (q (w 0x1acc56e40f38952 0x1bdc4038a230a16 0x7445a040f590aa 0x1944572823313ce) (w 0x27b42f740f7902a 0xf24533880d0c02 0x3f664b87691706 0x2d044068be901b1)) (q (w 0x204440a80c700f6 0x311c64b87691006 0x2c943da407b8afe 0x35c1b640c7939e) (w 0x1af44f6829313a2 0x325c3b48a53191e 0x3fe118883281b3 0x20ca083c2631065))))) (q (q (q (q (w 0x1664419410984ca 0x45e4bd88328217 0x20ca08ccb051065 0x2ea4419411b959a) (w 0x47e2098832823b 0x20ca041c0831065 0x24c419412193de 0x49e11a88328127)) (q (w 0x20ca094c34d1065 0x2aac419412d8aea 0x35606a88328263 0x2012067c0cf1065) (w 0x15c40894133801a 0x36e22680da827b 0x2162b680850c7d 0x50628d8be50a49))) (q (q (w 0x1b5413682b503b1 0x21c3198363016a 0x4cc25e84c106ce 0xbf401086c90ef6) (w 0x20442aa87f70d06 0x205440682cb11ce 0x862bf80231012 0x270c59489490761)) (q (w 0x8c40a86830d92 0x401188170042 0x9b419881608043 0x271c211877b04e2) (w 0x60a05ac2f10d06 0x1e3a0a3c6110186 0x1f9c4ac414b896a 0x640c6414d896a)))) (q (q (q (w 0x19fc046896482a3 0x284084859c82a7 0xb840898b8307de 0x5da084c529156e) (w 0x1e043778b1303e2 0x1ffc448889500ce 0x71464786bd0d22 0x217c31c811480cf)) (q (w 0x6e415f8c65148e 0x35c06f879b0386 0x25fc4e88b130fb2 0x13740f680670526) (w 0x108c651832f04d2 0x323c35e86830d92 0x741a940678822 0x12cc09c844d0f86))) (q (q (w 0x114428806d1116 0x1e0437780ed0256 0x20843ff888d112a 0x323c34886830e52) (w 0x7616581830822 0x329442985a703cd 0x19e412a806d0446 0x71400d885105c6)) (q (w 0x4140958045026e 0x10443c086ef01da 0x225a06fc2cb0306 0x174c0dc85370142) (w 0x214c56b85a912aa 0x1a5c33587730eb6 0x9dc43f8a850666 0x1fdc404880d1022)))))) (q (q (q (q (q (w 0xbac00e829301be 0x4240c1806705da 0xb2c294824d156e 0x1d9c4ce86290afe) (w 0x1a44341875f0952 0x21543888c8f0d7a 0xcbc414401d8042 0x74033c7d30846)) (q (w 0x14446401d8042 0x25d43e640a18ffe 0x9bc2bc80dd1342 0x46c02088e50086) (w 0x14a400480050ac2 0x29f2020c02100be 0x35c42f84a70f52 0x311c05d82990606))) (q (q (w 0x15fc02088091022 0x1af42548767133a 0x14a41268021191e 0x10600e80a10526) (w 0x130a02fc0050609 0x194438780c30472 0x20344088803188e 0x60c02f87f71012)) (q (w 0x1ca42bf82cb0082 0x215438886f70d06 0x76010832b003a 0x3b403e803d04a9) (w 0x217a01ec133035e 0x2ff2020c2bf0d4a 0x1f409584e101b6 0x67c02080d70052)))) (q (q (q (w 0xa612682930266 0x89c2cf835d0ba9 0x2c741e6859d0b2a 0x20240148803188e) (w 0xec40998529007a 0x2674620802d034e 0x1bdc341875f0952 0x7434685a510aa)) (q (w 0x69c62081530042 0x760008021003a 0xa65c182e10225 0x2f0201ec0010ffd) (w 0x111429f864d0aa6 0x35c25584a7070e 0x294c64786bd05b6 0x7444d4041992e))) (q (q (w 0x19942b281508177 0x2514122833101d2 0x323c3488b0b1946 0x7c42b28b1e8187) (w 0xccc020866505a2 0xbac13b80df150a 0xe404380c305d2 0x212c47588ff121a)) (q (w 0x1a4435e8673102e 0x1a0c64786c90ebe 0xa4c00e80210afe 0x233a020c0010176) (w 0x402080bb803a 0x302c00c8b1e8083 0x323c348881717f6 0x37603881828033))))) (q (q (q (q (w 0x23c4f180931335 0x205c00887f501ba 0x24e64786910596 0x1bc58f80bf0305) (w 0x205c5fd8c0b06be 0x1a4402082cb003a 0x194205fc95b191e 0x23fc48688bd028e)) (q (w 0x1a0c394857f11d6 0xb2c26588550dee 0x456004881681bb 0x10400e80bf01ba) (w 0x7600080bb0002 0x226a020c7651091 0x2ee010801d0e2e 0x64208830b0125))) (q (q (w 0x8400e87170afe 0x60a05fc0010176 0x302c0948b1f00aa 0x323c34888170126) (w 0x7420881010616 0x2ec05f82cb0042 0xbbc19340558002 0x2c409e86408127)) (q (w 0xa7c00083b08177 0x1ffa02ac01d00aa 0xcf201bc88d006e 0x3224125832f0c36) (w 0x28a41138b290632 0xdf46138112817f 0x212c05488ea81bb 0x3740c188bd102e)))) (q (q (q (w 0xb2c6478673017e 0xdc14985291516 0x2a600e80550042 0xec44a48b29119d) (w 0xda054c01d0152 0x2a410f857f0032 0x233c02a801d0a52 0x15400e80a9043e)) (q (w 0x60a01bc0010a52 0x221c3ff80d50146 0x4410888d1122 0x26d402a88bc8147) (w 0x27a054c021003a 0x3e342800f02b2 0x205c47f80ed0165 0x60c64b8a5307ca))) (q (q (w 0x2a4265800f013f 0x7400082cb136a 0x2ad2007c0370042 0x205c3eb82ef0c9e) (w 0x3c054c6830d92 0xb2c4da80550146 0xdc010801d0002 0x524004822c801f)) (q (w 0x402a800f022a 0x217a007c021003a 0xc60008031022e 0x176c05d85b11755) (w 0x146c29d855317f2 0x40d7812d0062 0x284c3e440319292 0x104046810d0c1e))))))) (q (q (q (q (q (q (w 0xc464b8a530596 0x30741c78c9714a6 0x4cc34683b1034e 0x7401b8001001e) (w 0xd22007c0550042 0x7640a8809096a 0x2022010c1830002 0x2c01040318692)) (q (w 0xf24010c2cb001e 0x2c01e4037801e 0x1f6403d80508083 0xcbc19a823301ae) (w 0x13c40188b611156 0xb2c40a86571012 0x4149800f0016 0x8400780370082))) (q (q (w 0x81c0e284328043 0x328c37483330662 0xa4c64786bd0846 0x1a4c199804a806f) (w 0x13740fa86a10cc2 0x3bc073855f0c0a 0x25b44ac899d0d7a 0xa4c2548c8f1156)) (q (w 0x14d44048041896a 0x205432b80210266 0x1fdc3ff88110596 0x86000800f0016) (w 0x4c462a834310bd 0x52a025c8170292 0x1daa028c8170b5a 0x7b411382c9161e)))) (q (q (q (w 0x1ad435f89870632 0x263c36480d716fe 0x1f6419a897f0192 0x195c02881830096) (w 0x202414982cb102a 0x4cc0a688168097 0x205432b88090096 0x3c00587ff0596)) (q (w 0xa9a010c0010042 0x84007800b0002 0x17c33880708017 0x862bf82cb095a) (w 0x3c03b804b8306 0x1ffa028c2cb0016 0x14d40288055806e 0xf240024051801e))) (q (q (w 0x12bc400405f801e 0x1b4410888b0542 0x14d401b8b0b1946 0xb2c0c180ed001e) (w 0x17c0c180ed0382 0x14402a806d8596 0x1ef2028c00f0a6a 0x60c010885f13e6)) (q (w 0x3c1268ac100ee 0x222a010c2cb0016 0x1d7c35e820501be 0x1a0c64786710822) (w 0x14d416584ad0116 0xbb402f8055801e 0xd442f405f85d6 0xba4177802100be))))) (q (q (q (q (w 0x3c560824d00a2 0x29402140218016 0x25201ac00f0016 0x28d423c81031402) (w 0xd42d983e9024e 0xd628d800b001e 0x10e2b685b50931 0x8401a82cb0095)) (q (w 0x14629a80368097 0x84c32080430a59 0xba417787bd13e6 0x287402587ff00a2) (w 0x84005800f006a 0x3c1e4808a8087 0x1b240438ca48097 0x3b43418055163e))) (q (q (w 0x1902028c2cb0306 0xbac0284055810a 0x146021804b00da 0x27cc3de82ef006d) (w 0x2dac01b405f8a6a 0x4ba036c5350ade 0x17c036852d1736 0x1ffc40388110fee)) (q (w 0x3c010804300a2 0xc0c3e440218016 0x3c0058ac1049a 0x9bc06888ae8087) (w 0x10c01a818301da 0x20c444682cb001e 0xd601088e51012 0x2b0412689f30f91)))) (q (q (q (w 0x24c3e6800f0016 0x10e446829304aa 0x3b4226826f009d 0x10c28d804b0306) (w 0x2394149803511a2 0x8444688311012 0x662010c2cb0afe 0x159c0a481311436)) (q (w 0x4007800b0042 0x27cc0d7885e8043 0x4560824d034e 0xd6010800f0016) (w 0x287402a8b9b17cd 0x962021c9f3001a 0x84c29685b501fe 0x69c62089f301f2))) (q (q (w 0x3c00580010762 0x28f40d8404b8042 0xd2027c61b13e6 0x1da412940358096) (w 0x9343e4404b992e 0x3c005804f1582 0x3102028c0350042 0x2c00081a70086)) (q (w 0x10e0288021001e 0x10c468876d0281 0x3c01a888d00a2 0x221a010c0210266) (w 0x843ff888d009a 0x212c1768b00806b 0xa4c18c8333006e 0x3c29a857f006a)))))) (q (q (q (q (q (w 0x323c33980210c52 0x10e0058c970ed2 0x2a62028c0ab10a5 0x30b404b8bb1016e) (w 0x256c16580430306 0x3c089811b0042 0x69c56588608087 0x10c0cf800d0762)) (q (w 0xdd415481130c3a 0x41c62d80e10aa2 0x257c11380011582 0x3c010800b12b6) (w 0x15e436181cc8087 0x152449c8033007e 0x10c2b38195017a 0xce00780210016))) (q (q (w 0xf843618c2d039d 0xfa439f8a1d09c6 0x17ca019c00f0066 0x1da4149891f02ea) (w 0xe43ff403f992e 0xb40384043911a 0x89c01f80010ffe 0x323c34883ef0b36)) (q (w 0xd6016803480bf 0x22f440b804d11d5 0x164c01f404d8042 0x18fa01fc51b044e) (w 0x17bc30082131756 0xd40268293034e 0x171428d805f0002 0x8401980070306)))) (q (q (q (w 0x325c3b482cb001e 0xb402140078016 0x1362c783f0806b 0x3c005881b000d) (w 0x840058007009a 0x226a003c033001e 0xcc2cd8021007e 0x10a01fc00707d2)) (q (w 0x17cc149804d8002 0x31842228c970ed2 0xfc5c58aeb001a 0x1c019851b001e) (w 0x842bf8018800f 0x840df80010033 0x1e01080071136 0x6fa016c0010059))) (q (q (w 0x26448640338042 0x19cc13b884b11d6 0x1a0c64788bd006e 0x17e0408a9c807f) (w 0x1ffa036c0d1001d 0x222c00083c9040a 0x104400785350596 0x1b400c407180da)) (q (w 0xfa00cc00100e2 0x14d4314804d0afe 0x3c00580210032 0x1c007800b18ee) (w 0x42c08940078066 0x2e41008369028a 0x46456f8bcd1762 0xae4292854d12b6))))) (q (q (q (q (w 0x3c00382cb0016 0x8603a888c8033 0x20c4472809d115d 0x8427280750ae6) (w 0x1c2bf80270032 0x233a00cc001001e 0x3c00580070572 0x17400080190596)) (q (w 0x1e007800b000e 0x20440c1855501b1 0x20343ff88e7003a 0x1c1658023102a) (w 0x1da44f680908017 0x3cc407400f992e 0x6600580071012 0x170c5c980150945))) (q (q (w 0x23c2bc8822802b 0x11a408840218d5e 0x2a2013c007088a 0x9c00a899b0196) (w 0x2c00386af0042 0xbac3104021811e 0x161c11385a3023a 0x11427183cd0b1a)) (q (w 0x3b437787810256 0x224c44a87ff010e 0x1a4434186c90f76 0x1c254874d191e) (w 0x9e16580210306 0x1902019c96702ad 0x1bc174842b0336 0xb2c0c186ef1626)))) (q (q (q (w 0xfc007880c807f 0x2f545c981130066 0x1c64786bd0d22 0x9c14980210016) (w 0xf341148a3a801f 0x6c21488390112 0x1e04082806f0276 0x1af434880ed0dde)) (q (w 0x60c254874d191e 0x241c04388170596 0x1b244cd86b11096 0x2b5a01fc08f0d06) (w 0x224175876f0a3a 0x1e0458985650276 0x323c35e869101da 0x11664b87690526))) (q (q (w 0x136483884b102e 0x3c0268017007d 0xb2c0108183004e 0x3e0058629000e) (w 0x6401c83250121 0xd41498c970ed2 0x1844754021800e 0x3c01088170596)) (q (w 0x108c4008ca2801f 0x2624166828b0896 0xe1c30081670bde 0x2e0c1bf875714ce) (w 0x208464b87690052 0x1c44987bb1122 0x182a010c88b112a 0x120406982fb0eea))))))))) (q (q (q (q (q (q (q (w 0x1bbc3c0828b0bee 0x60c396844d0096 0x323c34882cb0042 0x325c3b488550e22) (w 0x1eec44888210c52 0x226c44580071126 0x3c005888d0ffe 0x235409f86068043)) (q (w 0x17ba013c83b0186 0x1da4149851d0366 0x3a41e14029992e 0x25e448f818f01c6) (w 0xa4469893f125a 0x21c0138c8f0d22 0xd600386830d92 0x288441684d3123d))) (q (q (w 0x9c01a81c70392 0x1da434186c9010e 0x1c254874d192e 0x1941ac882a804f) (w 0x23e448082b7194a 0x1c254874d107e 0x238401488e2806b 0xd42088b83004e)) (q (w 0x2352013c629000e 0x1e4c00d81c5008a 0x9c0c186ef020a 0x323c35e86910596) (w 0x60a013c629000e 0xb2c0138b5501fa 0x84149800f0016 0x2e0038c970ed2)))) (q (q (q (w 0x3c00580090031 0x2ff404888ce8017 0xb428e829317ca 0x2c0998c330d1a) (w 0x40038c970ed2 0x1b241b1860c8017 0x6c044400f8d06 0x3b437787810276)) (q (w 0xc01e4019820a 0xf24021401b8016 0x1282010c0010016 0xa8c445802797aa) (w 0x10c07684110a9a 0x14d400385230ffe 0x60c44688210016 0x6c01080010596))) (q (q (w 0xc00088e68037 0x8629a80370596 0x32c01d81db0f91 0x443e687eb0606) (w 0xa617780690072 0x216404c835915a1 0x18042f788110ebe 0x200c40788090c7e)) (q (w 0x2dac2a980290fee 0x1a0c3a88c2d0792 0x325c3b48c8f0ce6 0xdc17882e90526) (w 0x1c2918ac10a6a 0xa6005801b0042 0x2f544038ba1042d 0xb2c0c18c970ed2))))) (q (q (q (q (w 0x204c0288098806b 0x1541fe80351006 0x643fb88091022 0x1ca416580290306) (w 0x323c35e86910d06 0xdc17582f105d2 0x2c00d80210a6a 0x104408401b8002)) (q (w 0x314447388090fee 0x2c29a82cb0006 0xe00d802d0266 0x98426b81430ccd) (w 0xacc44b40298266 0x3bc07388090052 0x113406d81c901da 0xc2a6802717fa))) (q (q (w 0xb2c02983b10372 0x4cc006800b0a46 0xa4c42a871b0e22 0x325c3b4801b005a) (w 0x4ac3c6400d800e 0x6bc07687c900fa 0x7a2014c133033e 0x4843c6808302aa)) (q (w 0x13c009802910be 0x31041d8819f17fa 0xbc2fd4013834e 0x120c40481431236) (w 0x1f7445c80e7190a 0x85c06d83e707aa 0x2b042d28013089a 0x148c0298003183a)))) (q (q (q (w 0x1a0c3af81330016 0x1d3442a871b0dee 0x6c01682930952 0x340038c970ed2) (w 0x3644d80038002 0x205c005807511d5 0x60c00c88168027 0x1a4416580130792)) (q (w 0x14d40018c8f0d7a 0x233c000800b001a 0xf2001c0010006 0xaec5b2400b8046) (w 0x2a006c9cf018e 0xb444d800300ce 0x1fdc2aa80b48027 0x8c000880d102a))) (q (q (w 0x204200cc0030026 0xa6011801b8002 0x239c17e40198032 0x4cc404880d18a2) (w 0x6401182cb0002 0x3d200cc0230036 0x200c62387fb01ee 0x122425e83311946)) (q (w 0x239c40a87f7008e 0x74407803109e2 0x8c00980071012 0xc16580190a6a) (w 0x2bea00cc0290002 0x2454035885f01f2 0x18040cf8b3f0d52 0x314447384b512b2)))))) (q (q (q (q (q (w 0x31041d881a71012 0xc00081330596 0x6601180070032 0x6600c80030655) (w 0x6400dc001102d 0x2bb2014c023003b 0xbe067860f08c2 0x70c03180c51335)) (q (w 0x63c1bc87b90a56 0x1a146058bfb00ae 0x1a4429380030596 0x1fd4486884b191e) (w 0x4c0c080a90022 0x492018c0070032 0x266c05c87b9019a 0x304089801700e6))) (q (q (w 0x29ec27184af07c6 0xba4095808f00fe 0x3b409a878106be 0xb2c01881830dde) (w 0x323c34885270006 0x243442588ff120e 0x60405480110fea 0x5e00380190026)) (q (w 0x22f42658685013d 0xc16580170012 0x60400385270032 0x2ee45424017803a) (w 0x12cc3dc82730882 0xd7c05682eb005e 0x1fd40c180ed026a 0x1d400880a90792)))) (q (q (q (w 0x4c00182cb0302 0x5c29a80290c52 0x323c348875f1096 0x243434186c9010e) (w 0x23ac00c801b0032 0xe00c81bf0032 0x26c33e84b501e1 0x271c19982690cca)) (q (w 0x261c00f8023001e 0xa4c4558c8f0d7a 0x2524552400f8006 0x3c09983b11796) (w 0x14740f785f3015e 0x2024087880d0c0a 0x239c45587f7101e 0x1da4341877b0596))) (q (q (w 0x323c35e8987192e 0x8c40a80070006 0x2f2a007c00b0526 0x148c0108133160e) (w 0x7b4341877b1012 0x1c64786bd130e 0x461498023102a 0x3c0a784c5060d)) (q (w 0x202400580030022 0x8c40a82cb11ce 0xc3c455400b8002 0x29c51180d70b16) (w 0x2e1402d88030246 0x19bc3ec81830b3e 0x12d411982690c92 0x328c3a6832f066a))))) (q (q (q (q (w 0xb2c25484f11902 0x2024473880f102a 0x8c00382cb0ffe 0x2e000800b0006) (w 0xec425a89490135 0x4cc40488e7102a 0x8c165800b0002 0x1c5c03a400b8006)) (q (w 0x223400580030ffe 0x1c5c050400f8002 0x34000800b0006 0x2c00382cb0a4e) (w 0x8dc651400f801e 0x19406188e28023 0x1ba401b81c503de 0x12a43a68c8f0d7a))) (q (q (w 0x1416c82c48027 0x19cc41d88e304ee 0x5246438013191e 0x171c0058629001e) (w 0x1d2200bc0070006 0x1474024801982f6 0xa4c5298c8f0ce6 0x761768c970ed2)) (q (w 0x321c47087170009 0xc00586290292 0x1dcc37583bc800b 0x147400e8ad7038a) (w 0xbac1768017000a 0x171c0038c870026 0x1da452986290292 0xa4c0058003192e)))) (q (q (q (w 0x9400c4005801e 0x294c64786730a3a 0x1da414984a90e9a 0x1200bc2ed192e) (w 0xb2c293800d0002 0x18f2002c00b000e 0x7b430d86e905d2 0x148c560854b0332)) (q (w 0x4200cc5670292 0x159c00c8a4105d2 0x323c35e8007000a 0x160058003001e) (w 0x47c0cc861b0ec5 0x159c0a480070a46 0x12007c0030016 0x41164011805a))) (q (q (w 0x1af400181491626 0x14099800b191e 0x1a3200cc0110526 0xc6400081c7002e) (w 0x44149801906b6 0xc2e38c8f0ce6 0x1c029800b0c52 0xb2c293800d000a)) (q (w 0x3c002c00b000e 0x2c002856713ae 0x8c00d40058006 0x1444d400b800a) (w 0x3e0098816801b 0x3c425801711fd 0x431485c7120e 0x1c0028003001a))))))) (q (q (q (q (w 0x1e00281bf0016 0x205a007cbf30b79 0x2132008c0050046 0x2fbc007c08d001e) (w 0x9a40c180d705ca 0xb2c6518135128a 0x14001800d000e 0x142c0800e8027)) (q (w 0xba400380030162 0x4400280a90026 0x40028817001a 0x1c00281be800f) (w 0x2c02f8002800b 0x1e5c3fe4003800a 0x1600080230006 0x60a003c0031105))) (q (q (w 0x2c7c0c681090476 0x256c534800710e6 0x1ff425686710e36 0xc435881d10ea) (w 0x1e5c2bf80050822 0x86436c40078002 0x228c07585650dca 0x1bc0dc8573031a)) (q (w 0x1abc01580148017 0x172c07d400d811e 0xe1c0cd853b0c82 0x161c2158c9714a6) (w 0x12a43a68429079a 0x44c1db80330016 0xb84006818317aa 0x21ec43e881d10d6)))) (q (q (q (w 0x21544cb867112ae 0x12a43a6800310f2 0x1dda005c005000e 0x13a42818b270cce) (w 0x1da450f844d01ca 0x129a006cad5192e 0x340c18b8300b2 0x21cc0698ad501ae)) (q (w 0x21ac314800b11ee 0x255c43d8875103a 0x1da443c88550e36 0x1ff40038005192e) (w 0x400188830006 0x220c002832b0f2e 0x220a003c7970006 0x344291854d004e))) (q (q (w 0x814439400b8792 0xc3fe83c90016 0x1c29a80050822 0x1419580010f2e) (w 0x163cb80031106 0x12003c0030375 0x220a002c0030376 0x1ff401184110616)) (q (w 0x1e5c0008003000a 0x1ff401c8874800b 0x2e3cb80050006 0x8c004807500f1) (w 0x1400187fd10ea 0x1c000800b0f2e 0x107a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h32 h50 h55 h59 h61 h62 h95 h96 h97 h104 h108 h110
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R (R (R (R (R Z2482 u104 104) u108 108) u110 110) u111 111) u128 128)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3967,(R u1 Z8 1),(R u1 Z8 1)⟩,Z964,(R u34 Z1910 34),Z2965⟩,⟨⟨Z331,Z4048,Z331,Z331⟩,Z1224,(R u34 Z2131 34),Z3427⟩,⟨⟨Z546,Z4158,Z546,Z546⟩,Z1428,(R u63 Z2396 63),Z3697⟩,⟨Z724,(R u98 Z1740 98),Z2706,Z3862⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3985,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1011 82),(R Z1984 u55 55),Z3013⟩,⟨⟨(R Z402 u104 104),(R Z4085 u112 112),(R Z402 u104 104),(R Z402 u104 104)⟩,Z1277,Z2211,Z3500⟩,⟨(R Z613 u108 108),(R u95 Z1474 95),(R Z2512 u50 50),Z3745⟩,⟨Z778,Z1779,Z2756,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z185,Z4010,Z185,Z185⟩,(R u18 Z1081 18),Z2031,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4115 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1328 82),Z2240,Z3591⟩,⟨Z637,Z1536,(R (R Z2620 u55 55) u59 59),Z3789⟩,⟨Z808,(R u34 Z1811 34),Z2801,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4029 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1163 95),Z2096,Z3319⟩,⟨⟨Z522,(R Z4135 u112 112),Z522,Z522⟩,(R u95 Z1373 95),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3642⟩,⟨Z664,(R u32 (R Z1628 u31 31) 32),(R Z2670 u50 50),Z3829⟩,⟨(R u82 Z907 82),Z1877,(R (R Z2911 u104 104) u128 128),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3972 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),(R u98 Z1937 98),(R (R Z2990 u50 50) u62 62)⟩,⟨⟨Z335,Z4054,Z335,Z335⟩,Z1236,(R u98 Z2163 98),Z3462⟩,⟨⟨Z554,Z4162,Z554,Z554⟩,Z1440,(R u63 Z2402 63),Z3716⟩,⟨Z735,Z1751,(R (R Z2722 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3995,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1032,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3071⟩,⟨⟨Z406,(R Z4101 u62 62),Z406,Z406⟩,Z1288,(R (R Z2220 u108 108) u123 123),Z3521⟩,⟨(R Z617 u108 108),(R u95 Z1487 95),(R Z2538 u97 97),Z3758⟩,⟨Z784,Z1789,(R (R Z2778 u50 50) u62 62),Z3907⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4014,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1094 18),Z2067,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,(R u82 Z1334 82),Z2247,Z3614⟩,⟨Z645,(R Z1548 u96 96),(R (R Z2641 u119 119) u123 123),Z3799⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z2871,Z3929⟩⟩,⟨⟨⟨Z287,(R (R Z4033 u23 23) u62 62),Z287,Z287⟩,Z1182,Z2103,Z3327⟩,⟨⟨Z529,(R Z4139 u112 112),Z529,Z529⟩,Z1394,Z2330,Z3661⟩,⟨Z670,(R u34 (R u1 Z1663 1) 34),Z2679,Z3837⟩,⟨(R u82 Z914 82),Z1886,Z2922,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3977,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),Z1958,Z2995⟩,⟨⟨Z344,Z4059,Z344,Z344⟩,Z1247,Z2174,Z3467⟩,⟨⟨Z559,(R Z4166 u62 62),Z559,Z559⟩,Z1453,Z2453,Z3722⟩,⟨(R Z750 u31 31),Z1764,Z2736,Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3999 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,Z2014,(R Z3092 u59 59)⟩,⟨⟨(R u1 Z423 1),Z4107,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1299 18),Z2226,Z3559⟩,⟨Z621,(R u32 Z1501 32),(R u98 (R u82 Z2586 82) 98),Z3763⟩,⟨(R u32 Z789 32),(R Z1794 u97 97),Z2783,Z3913⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4018 u23 23),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1113 82),Z2080,(R u63 Z3269 63)⟩,⟨⟨Z497,(R Z4124 u112 112),Z497,Z497⟩,Z1349,Z2285,Z3619⟩,⟨Z651,(R u127 (R u95 Z1597 95) 127),(R (R Z2646 u119 119) u123 123),Z3808⟩,⟨(R u82 (R u65 Z864 65) 82),Z1855,(R Z2880 u55 55),Z3936⟩⟩,⟨⟨⟨Z302,Z4039,Z302,Z302⟩,(R u32 Z1200 32),(R Z2112 u97 97),Z3337⟩,⟨⟨Z534,Z4146,Z534,Z534⟩,(R u32 Z1401 32),Z2344,Z3680⟩,⟨Z703,(R u34 Z1719 34),Z2690,Z3845⟩,⟨Z937,Z1893,(R (R Z2935 u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3981 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),Z1971,Z3003⟩,⟨⟨Z353,Z4063,Z353,Z353⟩,Z1259,Z2192,Z3493⟩,⟨Z593,(R (R Z1469 u31 31) u61 61),Z2460,Z3735⟩,⟨(R u95 Z764 95),Z1769,(R Z2749 u119 119),Z3896⟩⟩,⟨⟨⟨Z173,Z4006,Z173,Z173⟩,Z1070,Z2020,Z3112⟩,⟨⟨(R u65 Z437 65),Z4111,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1316 82),Z2231,Z3575⟩,⟨Z631,(R u32 Z1514 32),Z2598,Z3773⟩,⟨(R u32 Z796 32),(R u34 Z1800 34),Z2793,(R Z3917 u62 62)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4024 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1126,Z2089,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z513,Z4130,Z513,Z513⟩,(R (R Z1366 u31 31) u59 59),(R Z2300 u61 61),Z3635⟩,⟨Z657,(R u32 Z1617 32),Z2655,Z3816⟩,⟨(R (R u18 (R Z900 u2 2) 18) u50 50),Z1868,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3940⟩⟩,⟨⟨⟨Z318,Z4044,Z318,Z318⟩,Z1212,(R u34 Z2119 34),Z3385⟩,⟨⟨Z542,Z4154,Z542,Z542⟩,(R u32 Z1412 32),(R u63 Z2388 63),Z3688⟩,⟨(R Z720 u110 110),(R u98 Z1735 98),Z2696,Z3854⟩,⟨Z952,(R Z1901 u97 97),(R (R Z2959 u123 123) u125 125),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3969,(R u1 Z9 1),(R u1 Z9 1)⟩,Z967,(R u34 Z1911 34),Z2968⟩,⟨⟨Z332,(R Z4049 u62 62),Z332,Z332⟩,Z1227,(R u34 Z2134 34),Z3445⟩,⟨⟨Z547,Z4159,Z547,Z547⟩,Z1429,(R u63 Z2398 63),Z3703⟩,⟨Z725,(R u98 Z1742 98),Z2707,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3986,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1012 82),Z1997,Z3015⟩,⟨⟨(R Z403 u104 104),Z4093,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1280,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3505⟩,⟨(R Z614 u108 108),(R u95 Z1476 95),(R Z2513 u50 50),Z3746⟩,⟨(R u32 Z780 32),Z1780,Z2757,Z3901⟩⟩,⟨⟨⟨Z194,Z4011,Z194,Z194⟩,(R u18 Z1083 18),Z2034,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4117,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1329 82),Z2241,Z3596⟩,⟨Z638,Z1545,Z2623,Z3793⟩,⟨Z814,(R u34 Z1813 34),Z2802,Z3923⟩⟩,⟨⟨⟨Z244,(R Z4030 u23 23),Z244,Z244⟩,(R u95 Z1166 95),Z2097,Z3321⟩,⟨⟨Z524,(R Z4136 u112 112),Z524,Z524⟩,Z1375,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3644⟩,⟨Z665,(R u32 (R Z1629 u31 31) 32),(R Z2671 u50 50),Z3830⟩,⟨(R u82 Z909 82),Z1880,Z2912,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z974 18),(R u98 Z1938 98),(R (R Z2991 u50 50) u62 62)⟩,⟨⟨Z336,Z4055,Z336,Z336⟩,Z1239,(R (R Z2166 u108 108) u110 110),Z3463⟩,⟨⟨Z556,Z4163,Z556,Z556⟩,(R Z1441 u96 96),Z2446,Z3718⟩,⟨(R Z747 u31 31),Z1752,(R (R Z2724 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3996,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1043,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3085⟩,⟨⟨(R u1 Z417 1),Z4103,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1290 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3524⟩,⟨Z618,Z1490,(R Z2539 u97 97),Z3760⟩,⟨(R u32 Z785 32),Z1790,(R (R Z2779 u50 50) u62 62),Z3908⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4015 u62 62),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),Z2070,(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z469,Z4121,Z469,Z469⟩,Z1341,Z2276,Z3616⟩,⟨Z646,(R u127 (R u95 Z1592 95) 127),(R (R Z2642 u119 119) u123 123),Z3800⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1850 u104 104) u108 108),Z2872,Z3930⟩⟩,⟨⟨⟨Z288,Z4034,Z288,Z288⟩,(R u32 Z1196 32),Z2106,Z3328⟩,⟨⟨Z530,(R (R Z4140 u62 62) u112 112),Z530,Z530⟩,(R u32 Z1395 32),Z2331,Z3663⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),Z2680,Z3840⟩,⟨(R u82 (R Z916 u66 66) 82),Z1887,Z2932,(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3978,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),Z1959,Z2997⟩,⟨⟨Z345,Z4060,Z345,Z345⟩,Z1248,Z2179,Z3488⟩,⟨⟨Z564,(R Z4167 u62 62),Z564,Z564⟩,Z1455,Z2456,Z3724⟩,⟨(R u95 Z753 95),Z1765,Z2745,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4000 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1059,Z2016,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z424 1),Z4108,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),Z2228,Z3564⟩,⟨Z622,(R u32 Z1502 32),(R u98 (R u82 Z2587 82) 98),Z3764⟩,⟨(R u32 Z791 32),(R Z1795 u97 97),Z2787,Z3914⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4020 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1115 82),Z2083,(R u63 Z3270 63)⟩,⟨⟨Z498,Z4127,Z498,Z498⟩,Z1355,Z2294,Z3620⟩,⟨Z652,(R u127 (R u95 Z1598 95) 127),Z2647,Z3809⟩,⟨(R u82 (R u65 Z866 65) 82),Z1860,(R Z2881 u55 55),Z3937⟩⟩,⟨⟨⟨Z305,Z4040,Z305,Z305⟩,(R u32 Z1202 32),(R Z2114 u97 97),Z3339⟩,⟨⟨Z536,Z4148,Z536,Z536⟩,Z1403,(R Z2354 u62 62),Z3682⟩,⟨Z705,(R u34 Z1720 34),Z2691,Z3847⟩,⟨(R Z938 u23 23),Z1894,(R (R Z2938 u59 59) u61 61),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3982 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1007 82),(R Z1979 u55 55),Z3004⟩,⟨⟨Z391,(R Z4064 u62 62),Z391,Z391⟩,Z1265,(R Z2193 u59 59),Z3495⟩,⟨Z594,(R (R Z1470 u31 31) u61 61),Z2488,Z3739⟩,⟨(R u95 Z767 95),Z1770,(R (R Z2750 u119 119) u125 125),Z3897⟩⟩,⟨⟨⟨Z174,Z4007,Z174,Z174⟩,Z1074,Z2021,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4112,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1319 82),Z2233,Z3578⟩,⟨Z632,(R Z1525 u62 62),(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨(R u32 Z797 32),(R u34 Z1801 34),Z2794,Z3918⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4025 u23 23) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u95 Z1157 95),Z2091,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z517,Z4131,Z517,Z517⟩,(R (R Z1367 u31 31) u59 59),(R Z2302 u61 61),Z3637⟩,⟨Z659,(R u32 Z1618 32),Z2656,Z3817⟩,⟨(R u82 Z902 82),Z1872,(R (R Z2907 u119 119) u128 128),Z3941⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4045,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1214,(R u34 Z2122 34),Z3390⟩,⟨⟨Z543,Z4155,Z543,Z543⟩,(R u32 Z1413 32),(R u63 Z2390 63),Z3689⟩,⟨(R Z721 u110 110),(R u98 Z1736 98),Z2697,Z3858⟩,⟨Z953,(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125),(R Z3963 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3970,(R u1 Z15 1),(R u1 Z15 1)⟩,Z970,(R u34 Z1916 34),Z2969⟩,⟨⟨Z333,Z4051,Z333,Z333⟩,(R Z1229 u96 96),(R u98 Z2151 98),Z3447⟩,⟨⟨Z548,Z4160,Z548,Z548⟩,Z1430,(R u63 Z2399 63),Z3704⟩,⟨Z726,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2719,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3993,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1021,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3016⟩,⟨⟨(R Z404 u104 104),Z4097,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1282,(R (R Z2218 u108 108) u111 111),Z3517⟩,⟨(R Z615 u108 108),Z1478,Z2525,Z3749⟩,⟨Z781,Z1781,Z2763,Z3902⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4012,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1087 18),Z2064,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4118,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1331 82),Z2242,Z3602⟩,⟨Z639,Z1546,Z2624,Z3794⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2805,Z3924⟩⟩,⟨⟨⟨Z275,(R Z4031 u23 23),Z275,Z275⟩,(R u95 Z1169 95),Z2100,Z3323⟩,⟨⟨Z525,(R Z4137 u112 112),Z525,Z525⟩,(R u95 Z1379 95),(R (R Z2327 u110 110) u125 125),Z3649⟩,⟨Z667,(R u32 (R Z1630 u31 31) 32),(R Z2673 u50 50),Z3831⟩,⟨(R u82 Z910 82),Z1881,Z2920,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3975,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z981 18),(R u98 Z1950 98),Z2992⟩,⟨⟨Z341,(R Z4056 u112 112),Z341,Z341⟩,Z1241,Z2170,Z3464⟩,⟨⟨Z557,(R Z4164 u62 62),Z557,Z557⟩,Z1447,Z2448,Z3719⟩,⟨(R Z748 u31 31),Z1754,(R (R Z2726 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3997,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1044 u23 23),(R (R Z2010 u111 111) u119 119),Z3087⟩,⟨⟨(R u1 Z420 1),Z4104,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3525⟩,⟨Z619,(R Z1498 u125 125),(R u98 (R u82 Z2577 82) 98),Z3761⟩,⟨Z786,Z1791,Z2781,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4016 u62 62),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),Z2076,(R u63 Z3235 63)⟩,⟨⟨Z486,Z4122,Z486,Z486⟩,Z1343,Z2281,Z3617⟩,⟨Z648,(R u127 (R u95 Z1594 95) 127),(R Z2644 u123 123),Z3803⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,Z2875,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4036,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1197 32),Z2109,Z3333⟩,⟨⟨Z531,Z4142,Z531,Z531⟩,(R u32 Z1399 32),Z2333,Z3665⟩,⟨Z700,(R u34 (R u1 Z1668 1) 34),Z2681,Z3841⟩,⟨Z917,Z1888,(R (R Z2933 u59 59) u61 61),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3979,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z998 82),Z1962,Z2998⟩,⟨⟨Z346,Z4061,Z346,Z346⟩,Z1251,Z2185,Z3489⟩,⟨Z565,Z1464,Z2458,Z3726⟩,⟨(R u95 Z758 95),Z1766,(R (R Z2747 u119 119) u125 125),Z3886⟩⟩,⟨⟨⟨Z139,Z4004,Z139,Z139⟩,Z1065,Z2017,(R Z3094 u59 59)⟩,⟨⟨(R u1 Z426 1),Z4109,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1306 18),Z2229,Z3572⟩,⟨Z628,(R u32 Z1503 32),Z2594,Z3765⟩,⟨(R u32 Z793 32),(R Z1796 u97 97),Z2788,Z3915⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4022 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1120 82),Z2086,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R Z510 u66 66),Z4128,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1363 u31 31) u59 59),(R Z2297 u61 61),Z3632⟩,⟨Z653,(R u127 (R u95 Z1599 95) 127),Z2652,Z3810⟩,⟨(R u18 Z891 18),Z1866,(R Z2883 u55 55),Z3938⟩⟩,⟨⟨⟨Z309,(R Z4041 u112 112),Z309,Z309⟩,(R Z1205 u23 23),(R Z2115 u97 97),Z3341⟩,⟨⟨Z539,Z4150,Z539,Z539⟩,Z1404,(R Z2355 u62 62),Z3684⟩,⟨Z718,(R u34 Z1723 34),Z2692,Z3848⟩,⟨(R Z940 u23 23),Z1898,Z2946,(R Z3960 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3983,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1008 82),(R Z1982 u55 55),Z3007⟩,⟨⟨Z400,Z4081,Z400,Z400⟩,Z1268,(R Z2195 u59 59),Z3496⟩,⟨Z599,(R (R Z1471 u31 31) u61 61),Z2499,Z3741⟩,⟨(R Z772 u111 111),Z1777,(R (R Z2752 u119 119) u125 125),Z3898⟩⟩,⟨⟨⟨Z176,Z4008,Z176,Z176⟩,Z1076,Z2025,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4113 u62 62),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1323 82),Z2235,Z3579⟩,⟨Z633,Z1533,(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨Z804,(R u34 Z1802 34),Z2795,Z3919⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4027 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1158,Z2093,Z3317⟩,⟨⟨Z518,(R Z4132 u62 62),Z518,Z518⟩,Z1370,Z2320,Z3639⟩,⟨Z660,(R u32 Z1620 32),Z2664,Z3823⟩,⟨(R u82 Z903 82),Z1874,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3942⟩⟩,⟨⟨⟨Z328,Z4046,Z328,Z328⟩,Z1215,(R u34 Z2125 34),Z3422⟩,⟨⟨Z544,Z4156,Z544,Z544⟩,Z1423,(R u63 Z2392 63),Z3690⟩,⟨(R Z722 u110 110),(R u98 Z1737 98),Z2699,Z3860⟩,⟨Z962,Z1905,(R (R Z2961 u123 123) u125 125),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3971,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z971 18),(R u34 Z1922 34),Z2981⟩,⟨⟨Z334,Z4053,Z334,Z334⟩,Z1235,(R u98 Z2152 98),Z3460⟩,⟨⟨Z551,(R Z4161 u62 62),Z551,Z551⟩,Z1436,(R u63 Z2401 63),Z3706⟩,⟨Z729,Z1746,(R (R Z2721 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3994,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1023,(R (R Z2006 u104 104) u111 111),Z3017⟩,⟨⟨(R Z405 u104 104),Z4099,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1286,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3519⟩,⟨(R Z616 u108 108),Z1481,(R Z2537 u97 97),Z3756⟩,⟨(R u32 Z783 32),Z1782,Z2769,Z3906⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4013,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1089 18),Z2065,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4119,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1332 82),Z2245,Z3613⟩,⟨Z643,(R Z1547 u96 96),Z2630,Z3797⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),Z2859,Z3928⟩⟩,⟨⟨⟨Z277,(R Z4032 u23 23),Z277,Z277⟩,(R Z1178 u119 119),Z2102,Z3325⟩,⟨⟨Z528,(R Z4138 u112 112),Z528,Z528⟩,(R Z1391 u123 123),(R (R Z2328 u111 111) u125 125),Z3651⟩,⟨Z668,(R u32 (R Z1631 u31 31) 32),Z2678,Z3835⟩,⟨(R u82 Z912 82),Z1882,Z2921,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3976,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),(R (R Z1955 u104 104) u110 110),Z2994⟩,⟨⟨Z342,Z4058,Z342,Z342⟩,Z1242,Z2172,Z3465⟩,⟨⟨Z558,Z4165,Z558,Z558⟩,Z1452,Z2450,Z3721⟩,⟨(R Z749 u31 31),Z1763,Z2732,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1046 u23 23),Z2013,Z3091⟩,⟨⟨(R u1 Z421 1),(R Z4105 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1297 18),Z2224,Z3546⟩,⟨Z620,Z1500,(R u98 (R u82 Z2583 82) 98),Z3762⟩,⟨(R u32 Z787 32),Z1792,Z2782,Z3912⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4017 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),Z2077,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z492,(R Z4123 u62 62),Z492,Z492⟩,Z1344,Z2283,Z3618⟩,⟨Z650,(R u127 (R u95 Z1595 95) 127),(R (R Z2645 u119 119) u123 123),Z3806⟩,⟨(R u82 (R u65 Z862 65) 82),Z1854,Z2878,Z3934⟩⟩,⟨⟨⟨Z300,Z4038,Z300,Z300⟩,(R u32 Z1199 32),(R Z2111 u97 97),Z3335⟩,⟨⟨Z532,Z4144,Z532,Z532⟩,(R u32 Z1400 32),Z2342,Z3670⟩,⟨Z702,(R u34 (R u1 Z1669 1) 34),Z2682,Z3842⟩,⟨Z926,Z1892,(R (R Z2934 u59 59) u61 61),Z3956⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3980 u62 62),Z88,Z88⟩,(R u82 Z999 82),Z1965,Z3001⟩,⟨⟨Z347,Z4062,Z347,Z347⟩,Z1254,(R Z2191 u59 59),Z3491⟩,⟨Z571,(R Z1468 u31 31),Z2459,Z3733⟩,⟨(R u95 Z762 95),Z1768,(R (R Z2748 u119 119) u125 125),Z3895⟩⟩,⟨⟨⟨Z172,Z4005,Z172,Z172⟩,Z1069,Z2019,(R Z3096 u59 59)⟩,⟨⟨(R u65 Z434 65),Z4110,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1311,Z2230,Z3574⟩,⟨Z630,(R u32 Z1512 32),Z2597,Z3771⟩,⟨(R u32 Z794 32),Z1799,Z2789,Z3916⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4023 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1121 82),Z2088,(R u63 Z3272 63)⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,(R (R Z1364 u31 31) u59 59),(R Z2299 u61 61),Z3633⟩,⟨Z654,(R (R u95 Z1600 95) u96 96),Z2653,Z3813⟩,⟨(R u18 Z894 18),Z1867,(R Z2884 u55 55),(R Z3939 u62 62)⟩⟩,⟨⟨⟨Z315,Z4043,Z315,Z315⟩,Z1211,Z2117,Z3384⟩,⟨⟨Z541,(R Z4152 u62 62),Z541,Z541⟩,(R u32 Z1407 32),(R u63 Z2385 63),Z3686⟩,⟨(R Z719 u110 110),(R (R u34 (R Z1729 u2 2) 34) u50 50),Z2693,Z3849⟩,⟨Z950,(R Z1900 u97 97),Z2948,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3984,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1009 82),(R Z1983 u55 55),Z3010⟩,⟨⟨(R Z401 u104 104),Z4083,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1271,(R Z2196 u59 59),Z3498⟩,⟨Z612,(R (R Z1473 u31 31) u61 61),(R Z2511 u50 50),Z3742⟩,⟨Z777,Z1778,Z2753,Z3899⟩⟩,⟨⟨⟨Z184,Z4009,Z184,Z184⟩,(R u18 Z1077 18),Z2028,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1325 82),Z2236,Z3589⟩,⟨Z634,Z1535,(R (R Z2619 u55 55) u59 59),Z3787⟩,⟨Z805,(R u34 Z1810 34),Z2799,Z3921⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4028 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u95 Z1160 95),Z2094,Z3318⟩,⟨⟨Z519,(R Z4134 u112 112),Z519,Z519⟩,(R u95 Z1372 95),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3641⟩,⟨Z663,(R u32 Z1623 32),Z2665,Z3826⟩,⟨(R u82 Z906 82),Z1875,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z330,Z4047,Z330,Z330⟩,Z1218,(R u34 Z2128 34),Z3424⟩,⟨⟨Z545,(R Z4157 u62 62),Z545,Z545⟩,Z1424,(R u63 Z2394 63),Z3691⟩,⟨(R Z723 u110 110),(R u98 Z1739 98),Z2700,Z3861⟩,⟨Z963,(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125),Z3965⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
