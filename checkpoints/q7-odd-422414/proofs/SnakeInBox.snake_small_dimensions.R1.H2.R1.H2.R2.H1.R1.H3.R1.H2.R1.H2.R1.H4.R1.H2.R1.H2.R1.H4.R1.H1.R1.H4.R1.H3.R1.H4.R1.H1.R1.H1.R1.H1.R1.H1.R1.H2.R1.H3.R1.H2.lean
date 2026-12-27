import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2527455 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1396149973103861810) (lf 48934106505241) (lf 3490077)) (node (lf 1499283) (lf 4362575925) (lf 53332555800609) (lf 3490145)) (node (lf 127005875314855) (lf 5973352521) (lf 58830516477995) (lf 1917034)) (node (lf 11142112670088899641358) (lf 62128917192783) (lf 136905641320661) (lf 117660629778496))) (node (node (lf 2885804043) (lf 66524279119897) (lf 136904298930389) (lf 3162419)) (node (lf 10404224881745549475850) (lf 4362592315) (lf 194621209362531) (lf 3244397)) (node (lf 12416589993) (lf 12175328513094859710474) (lf 7315742797) (lf 133051108442136)) (node (lf 62126769446959) (lf 63228026216531) (lf 136904835801273) (lf 119861129461846))) (node (node (lf 1171471) (lf 136902151184565) (lf 14832853195) (lf 3408193)) (node (lf 85837127663781805736280076) (lf 106115490054320) (lf 128108608413863) (lf 3252619)) (node (lf 129204361732267) (lf 5436448781) (lf 13577380161132188794928) (lf 102266258800686)) (node (lf 63225610018867) (lf 6241853525) (lf 7315628093) (lf 133055940280416))) (node (node (lf 1269907) (lf 11584834534455803985946) (lf 123709890978005) (lf 3342675)) (node (lf 1417385) (lf 47834057990151) (lf 13282196222757367775272) (lf 3408255)) (node (lf 7315365933) (lf 12322848423588720590862) (lf 1666395641519685682) (lf 126456051843126)) (node (lf 4094107701) (lf 12617996333166656897094) (lf 8657969249) (lf 4094107701)))) (node (node (node (lf 9799024774) (lf 12416639143) (lf 66526426865689) (lf 3227941)) (node (lf 1761415) (lf 4094009373) (lf 106390194929471084095537184) (lf 3260771)) (node (lf 127005875298439) (lf 14564270279) (lf 1630361895557480490) (lf 85772107743256)) (node (lf 97318524477583) (lf 132505178595533) (lf 136355885498580) (lf 128655746220096))) (node (node (lf 9597722763) (lf 66524279021593) (lf 123709622395033) (lf 3506487)) (node (lf 12550643867) (lf 4228341807) (lf 16242229475) (lf 3408241)) (node (lf 1400875) (lf 113813212455051) (lf 13429734148749316948012) (lf 102265050841116)) (node (lf 106114751783085) (lf 12470404365078758055954) (lf 1121530463204868280) (lf 131955757547606))) (node (node (lf 13892706443) (lf 136902151184537) (lf 53332555817045) (lf 3522881)) (node (lf 990895282651873428) (lf 12953518256) (lf 1044962122311188646) (lf 3449251)) (node (lf 129204361715851) (lf 15906480331) (lf 132506789224625) (lf 119858445107246)) (node (lf 63225878437907) (lf 14832804051) (lf 1711438234393477180) (lf 133056342933606))) (node (node (lf 99516339658901) (lf 12685107371) (lf 123709890863261) (lf 3473751)) (node (lf 1368103) (lf 113812943986823) (lf 132506789404841) (lf 3539327)) (node (lf 12685025453) (lf 114912858267791) (lf 16443662515) (lf 136351656640566)) (node (lf 12685058227) (lf 14564384979) (lf 3187075) (lf 12685058227)))) (node (node (node (lf 11208351879) (lf 35737953558581) (lf 66526426767385) (lf 3326247)) (node (lf 119309428007061) (lf 103916399665309) (lf 123709823844560) (lf 3424615)) (node (lf 1035927981531652230) (lf 14027399305) (lf 130307900137643) (lf 105563317338136)) (node (lf 96768768688270) (lf 132506252353741) (lf 66528306077753) (lf 117661569302606))) (node (node (lf 11476787339) (lf 136901614297269) (lf 9150562459341049888920) (lf 3359035)) (node (lf 12550627475) (lf 35738222010417) (lf 57731273482279) (lf 3359091)) (node (lf 32438747488267) (lf 981897982156300426) (lf 131957302050988) (lf 119857237147676)) (node (lf 132504104607919) (lf 133605092909203) (lf 1990875) (lf 126458467762266))) (node (node (lf 113811198697607) (lf 9150418326558640242840) (lf 6241869909) (lf 3342661)) (node (lf 1269903) (lf 1679561) (lf 66528037642343) (lf 3375485)) (node (lf 1053944578930204810) (lf 15906611405) (lf 132506990543024) (lf 133052584837166)) (node (lf 102816485367955) (lf 16443449557) (lf 210015311609918) (lf 136355146301546))) (node (node (lf 1253523) (lf 1548349) (lf 995415378645057692) (lf 3391835)) (node (lf 30239724199943) (lf 127007486173319) (lf 136905372803241) (lf 1490998)) (node (lf 15906349229) (lf 114363102478478) (lf 1099011914909499570) (lf 119859250413626)) (node (lf 16443187381) (lf 1777753) (lf 3416479) (lf 16443187381)))) (node (node (node (lf 13356032135) (lf 66524816023607) (lf 136904298930391) (lf 3440943)) (node (lf 50029725442059) (lf 864795044787683500) (lf 123709823844560) (lf 3342697)) (node (lf 7046897705) (lf 58829174317131) (lf 1062978719843958954) (lf 123155503644696)) (node (lf 35737416622125) (lf 1080987069898653896) (lf 13872528070710125199416) (lf 128656685744206))) (node (node (lf 13624500363) (lf 101717107875993) (lf 12765570287955625000986) (lf 3506491)) (node (lf 14698373275) (lf 96718788228421268288241696) (lf 1612345848116068390) (lf 3539315)) (node (lf 10994736874783114616842) (lf 5436448843) (lf 62129722695729) (lf 131951865233436)) (node (lf 1080961229026328744) (lf 1089990970819895442) (lf 1794235) (lf 136354072559706))) (node (node (lf 3422773267) (lf 33539064422427) (lf 6510321741) (lf 3457359)) (node (lf 53330676293661) (lf 1630279) (lf 66527500754985) (lf 3506557)) (node (lf 7315234859) (lf 44535523106831) (lf 64329148555315) (lf 113261912113206)) (node (lf 1089971177462849682) (lf 16443416725) (lf 1056833) (lf 1089971177462849682))) (node (node (lf 1499289) (lf 4362575931) (lf 6376087639) (lf 3375457)) (node (lf 10847144912192706764806) (lf 1035945575462789254) (lf 1117024664621220008) (lf 1753174)) (node (lf 34637770743847) (lf 53331750412365) (lf 7852679221) (lf 131953878499386)) (node (lf 1499191) (lf 53332287348809) (lf 3547567) (lf 1499191))))) (node (node (node (node (lf 1138823) (lf 1396149973103861798) (lf 66526426882073) (lf 3244321)) (node (lf 1761427) (lf 4362575917) (lf 53332555735073) (lf 3514795)) (node (lf 100617059360903) (lf 7047094345) (lf 1630362445917470794) (lf 1966192)) (node (lf 11142112669538808283150) (lf 62128917192781) (lf 136905641320629) (lf 119859653066816))) (node (node (lf 5033287691) (lf 35737953443865) (lf 123709622493337) (lf 3359031)) (node (lf 10404368996933625331722) (lf 4362592311) (lf 194621209395299) (lf 3309933)) (node (lf 11879653513) (lf 12175328519691929477130) (lf 7315742765) (lf 136349643374616)) (node (lf 62126769446957) (lf 50033618214931) (lf 136905574121688) (lf 123159664394326))) (node (node (lf 43433863536651) (lf 136901614280857) (lf 14832853147) (lf 3440961)) (node (lf 121508719730837) (lf 106115490054320) (lf 127008828350631) (lf 3375481)) (node (lf 102815948431499) (lf 7315628109) (lf 13577380161131920359472) (lf 105564793733166)) (node (lf 32439284424723) (lf 5973385237) (lf 1711438234930479196) (lf 136354475212896))) (node (node (lf 1466515) (lf 11584834533905444192282) (lf 123709890977997) (lf 3359063)) (node (lf 1482921) (lf 56630151012359) (lf 13282196226605859799080) (lf 3441023)) (node (lf 11879686315) (lf 12322848423038629232654) (lf 1666395090623021106) (lf 128655075131446)) (node (lf 3825639445) (lf 1540282755513507922) (lf 8657969217) (lf 3825639445)))) (node (node (node (lf 2617368583) (lf 12282388647) (lf 66526963769417) (lf 3309861)) (node (lf 1761463) (lf 106115557187765) (lf 106390194929471084095471648) (lf 3309923)) (node (lf 819750800968704134) (lf 15638012103) (lf 15906726115) (lf 95667712540696)) (node (lf 96218744414351) (lf 123709085573321) (lf 134706416484532) (lf 131954281152576))) (node (node (lf 10403029131) (lf 94300641405253634983526424) (lf 136904298930329) (lf 3522871)) (node (lf 14698127515) (lf 4228309039) (lf 16242262243) (lf 3441009)) (node (lf 32438747504683) (lf 120410282221707) (lf 132507057873101) (lf 105563585773596)) (node (lf 132503030849709) (lf 12470512451469814947858) (lf 136904768684216) (lf 133055269191766))) (node (node (lf 113811198697611) (lf 136901614182553) (lf 53332555817037) (lf 3547567)) (node (lf 990895282651873420) (lf 106115490054320) (lf 127558852591782) (lf 3473785)) (node (lf 837765199746654346) (lf 14832771277) (lf 132506990739664) (lf 123156980039726)) (node (lf 11289920813158069854226) (lf 16443416787) (lf 1056863) (lf 136354877866086))) (node (node (lf 117108525703317) (lf 12550824107) (lf 1008927827197329612) (lf 3490135)) (node (lf 30239724216359) (lf 127008023060679) (lf 136904835915977) (lf 1245208)) (node (lf 11879686285) (lf 113813078204559) (lf 134706483716275) (lf 105565599039546)) (node (lf 16443154611) (lf 14564384967) (lf 3293443) (lf 16443154611)))) (node (node (node (lf 13355835527) (lf 66524279136309) (lf 123709622509781) (lf 3162411)) (node (lf 972878684850651272) (lf 103916399599773) (lf 15101296856) (lf 3457383)) (node (lf 3825541159) (lf 15638143177) (lf 15772442827) (lf 113259898847256)) (node (lf 96768768655502) (lf 132506252353737) (lf 66528305946681) (lf 119860592590926))) (node (node (lf 13624270987) (lf 106115288719529) (lf 9150593986187708924056) (lf 3391803)) (node (lf 14698111123) (lf 35738222010401) (lf 57731273252903) (lf 3391859)) (node (lf 58827831894059) (lf 1053955576194228362) (lf 130307833036972) (lf 123155772080156)) (node (lf 132504104607917) (lf 1089990970954121427) (lf 1990843) (lf 128657491050586))) (node (node (lf 13892968591) (lf 9150449853405433495704) (lf 6241869901) (lf 3162443)) (node (lf 1261710) (lf 1745097) (lf 62129454243913) (lf 3391869)) (node (lf 1417261) (lf 14832738445) (lf 132506722107568) (lf 136351119769646)) (node (lf 102816619585683) (lf 14564368533) (lf 1056889) (lf 133057014022256))) (node (node (lf 12282175635) (lf 35738222026805) (lf 6510338139) (lf 3490139)) (node (lf 56628540203047) (lf 127008023044231) (lf 1117024664621465768) (lf 1523770)) (node (lf 8707709976289488486540) (lf 114363102445710) (lf 2007157) (lf 123157785346106)) (node (lf 12685058197) (lf 53332287348821) (lf 3449251) (lf 12685058197)))) (node (node (node (lf 109962438189190) (lf 66524279136297) (lf 123709622509721) (lf 3457327)) (node (lf 50031738724379) (lf 864795044787683484) (lf 1859683) (lf 3359083)) (node (lf 11879653543) (lf 58829979639883) (lf 1941613) (lf 126454038577176)) (node (lf 62125695688749) (lf 1728595) (lf 13872528070710125068344) (lf 131955220676686))) (node (node (lf 95118293049483) (lf 136901614297257) (lf 12765570287955624935450) (lf 3522875)) (node (lf 8043618171440365453450) (lf 96718788228421268288176160) (lf 1612345298024710182) (lf 3277173)) (node (lf 10994736881380184383498) (lf 6241755211) (lf 62129722499121) (lf 133051376877596)) (node (lf 1080969475564863656) (lf 1744981) (lf 133056612221114) (lf 126458870415456))) (node (node (lf 5570256915) (lf 32439015923739) (lf 6510321693) (lf 3490127)) (node (lf 53330676293657) (lf 47834058006599) (lf 66528037642313) (lf 3539325)) (node (lf 4094042157) (lf 43435743043599) (lf 64329148424243) (lf 117659958689846)) (node (lf 1089973376486105234) (lf 1761367) (lf 8658034801) (lf 1089973376486105234))) (node (node (lf 1761433) (lf 4094124085) (lf 6376087631) (lf 3408225)) (node (lf 100617059377319) (lf 1646665) (lf 1925227) (lf 1785946)) (node (lf 25841409253391) (lf 62127843434573) (lf 8121131093) (lf 133053390143546)) (node (lf 31339772796967) (lf 66526963769431) (lf 3383707) (lf 31339772796967))))) (node (node (node (node (lf 1204359) (lf 1396149973036711974) (lf 66526963769429) (lf 3178789)) (node (lf 14429905043) (lf 4362575901) (lf 53332287299617) (lf 3539297)) (node (lf 127005875364007) (lf 7047159881) (lf 1630362445917470762) (lf 1982578)) (node (lf 97318524510375) (lf 62128917192777) (lf 134706483601589) (lf 123158187999296))) (node (node (lf 2885902347) (lf 66524816023593) (lf 136903762026649) (lf 3408183)) (node (lf 10537361555) (lf 4362592303) (lf 133606435250403) (lf 3285391)) (node (lf 15637815465) (lf 120410416455883) (lf 7584194637) (lf 95667980976156)) (node (lf 62126769446953) (lf 63227757748243) (lf 136905574121656) (lf 126458199326806))) (node (node (lf 43433863536647) (lf 106115288604825) (lf 990912328639266970) (lf 3473729)) (node (lf 846763051944411276) (lf 12953551032) (lf 127558852821190) (lf 3408249)) (node (lf 102816082649227) (lf 14027432139) (lf 132507057856689) (lf 113261375242286)) (node (lf 63225878470707) (lf 7852499029) (lf 1711438234930479164) (lf 128658296356966))) (node (node (lf 1728659) (lf 12685107379) (lf 123709890977949) (lf 3408215)) (node (lf 1482925) (lf 56630687883271) (lf 136905372803303) (lf 3473791)) (node (lf 12684992683) (lf 114912858300615) (lf 16443662563) (lf 131953610063926)) (node (lf 7852204085) (lf 1540282755513507910) (lf 8657838145) (lf 7852204085)))) (node (node (node (lf 4764852231) (lf 101167352135846) (lf 53332287234073) (lf 3326245)) (node (lf 14429905031) (lf 106115557187757) (lf 106390194929471083827036192) (lf 3342691)) (node (lf 1035923583082487942) (lf 14564335817) (lf 15906726091) (lf 100065759117336)) (node (lf 792729753094504590) (lf 132505178595529) (lf 136355885252788) (lf 133053792796736))) (node (node (lf 11476770955) (lf 106115288719541) (lf 136903761928345) (lf 3211577)) (node (lf 102814874558611) (lf 1581121) (lf 1892455) (lf 3457393)) (node (lf 58827026571307) (lf 120410416439435) (lf 132507057873069) (lf 113260167282716)) (node (lf 106114751783081) (lf 133605092925651) (lf 1121530463204868280) (lf 136353804124246))) (node (node (lf 11745222791) (lf 7084382990303170461848) (lf 6510321755) (lf 3178821)) (node (lf 8117414155484147122316) (lf 630857) (lf 127008761233574) (lf 3187075)) (node (lf 1053944579064430763) (lf 15906513101) (lf 132506990739632) (lf 126455514972206)) (node (lf 102816619602099) (lf 14295916693) (lf 1056831) (lf 131957099724906))) (node (node (lf 954862087250813074) (lf 12550758555) (lf 1008927827197329564) (lf 3539287)) (node (lf 56628003282983) (lf 127008023109831) (lf 136904835915945) (lf 1277980)) (node (lf 15906250925) (lf 114363102478534) (lf 16309313747) (lf 113262180548666)) (node (lf 12685090997) (lf 14430134471) (lf 3326211) (lf 12685090997)))) (node (node (node (lf 1368199) (lf 35737953558569) (lf 136903762043093) (lf 3244331)) (node (lf 1269787) (lf 106115557138589) (lf 15101296848) (lf 3211625)) (node (lf 3825606697) (lf 1663051) (lf 15772442795) (lf 117657945423896)) (node (lf 96218677297294) (lf 1008921229322191048) (lf 66527500640313) (lf 123159127523406))) (node (node (lf 11476885643) (lf 106115288719513) (lf 51133398278171) (lf 3440955)) (node (lf 12550627467) (lf 35737953509409) (lf 1612345848116297798) (lf 3424627)) (node (lf 58827026554891) (lf 1053962173263995018) (lf 131957301805228) (lf 126454307012636)) (node (lf 132504104607913) (lf 981902380739747986) (lf 1925339) (lf 131956025983066))) (node (node (lf 927837190347636870) (lf 1531963) (lf 6241869853) (lf 3359055)) (node (lf 35736342732825) (lf 1745101) (lf 62129454243881) (lf 3416479)) (node (lf 3288703019) (lf 15906480269) (lf 1990771) (lf 102266795671606)) (node (lf 133603213631667) (lf 16443482325) (lf 1056881) (lf 136355548954736))) (node (node (lf 14429659283) (lf 35738222026797) (lf 6510338135) (lf 3539291)) (node (lf 56628003266567) (lf 963883583378350214) (lf 1080992019110232232) (lf 1572928)) (node (lf 1433647) (lf 113813011087502) (lf 8121131123) (lf 126456320278586)) (node (lf 16443220149) (lf 66526426882133) (lf 3482023) (lf 16443220149)))) (node (node (node (lf 1138699) (lf 66524279136281) (lf 136903762043081) (lf 3522863)) (node (lf 50031738707987) (lf 864795044787617948) (lf 63229100089443) (lf 3391851)) (node (lf 12416524455) (lf 50033081278475) (lf 7584194667) (lf 128653061865496)) (node (lf 35737416622121) (lf 50033618231379) (lf 13872528070709319761976) (lf 133054732320846))) (node (node (lf 112710479093899) (lf 136901614297241) (lf 12765570287405265141786) (lf 3350935)) (node (lf 1286173) (lf 96718788228421268019740704) (lf 128108608643271) (lf 3309941)) (node (lf 102816082665643) (lf 6241787981) (lf 13577380161132188991568) (lf 136349911810076)) (node (lf 1466419) (lf 6241820755) (lf 7852630109) (lf 128657893703776))) (node (node (lf 5570453523) (lf 11584834534455804051498) (lf 6241820701) (lf 3539279)) (node (lf 1297071879269613592) (lf 56630687899719) (lf 66528037642281) (lf 3359103)) (node (lf 3288702989) (lf 12322848423588720623686) (lf 1666395641519816786) (lf 119858981978166)) (node (lf 1482805) (lf 52232775721043) (lf 8658034785) (lf 1482805))) (node (node (lf 12282175623) (lf 4094124077) (lf 6376054863) (lf 3440993)) (node (lf 127005338443943) (lf 5436416071) (lf 59930565173323) (lf 1835104)) (node (lf 11142112670088899674150) (lf 53331750412361) (lf 8121131061) (lf 136351925076026)) (node (lf 11437260579666835947558) (lf 53332287348761) (lf 3162395) (lf 11437260579666835947558))))) (node (node (node (node (lf 1204363) (lf 12416639155) (lf 53332287332377) (lf 3195173)) (node (lf 1499271) (lf 4094074909) (lf 106390194929471084095537232) (lf 3162467)) (node (lf 127005338427527) (lf 14027399367) (lf 1630362445917274154) (lf 2031736)) (node (lf 97318524510351) (lf 123709085573325) (lf 136905641074869) (lf 126456722931776))) (node (node (lf 5033385995) (lf 66524816023577) (lf 136904298930377) (lf 3424567)) (node (lf 10537361547) (lf 4228341815) (lf 15705358563) (lf 3375473)) (node (lf 15637881001) (lf 129206509478091) (lf 7584194605) (lf 100066027552796)) (node (lf 11216124826914795126824) (lf 63228026183699) (lf 136905573990584) (lf 128657222615126))) (node (node (lf 11745222795) (lf 136902151184553) (lf 1810525) (lf 3506497)) (node (lf 990878240020267148) (lf 12953551024) (lf 127558852821158) (lf 3424633)) (node (lf 129205167055019) (lf 14832738507) (lf 132507057660081) (lf 117659421818926)) (node (lf 63225610002451) (lf 14564368595) (lf 1711438234930348092) (lf 131956831289446))) (node (node (lf 99516339626131) (lf 103916399583387) (lf 123709890928797) (lf 3424599)) (node (lf 12081004712) (lf 127007486189767) (lf 132506789404873) (lf 3506559)) (node (lf 15906218155) (lf 114912858300559) (lf 16443662547) (lf 133053121708086)) (node (lf 12416622771) (lf 1540282755446358086) (lf 3162371) (lf 12416622771)))) (node (node (node (lf 1171591) (lf 1515577) (lf 66526963769369) (lf 3162407)) (node (lf 963870386017157254) (lf 106115557187741) (lf 123709890961617) (lf 3359079)) (node (lf 1035927981128999046) (lf 15638077641) (lf 15906726059) (lf 102264782405656)) (node (lf 96768768688294) (lf 132506252353743) (lf 2039929) (lf 136352327729216))) (node (node (lf 10403045515) (lf 101717107974297) (lf 8265118743802991411352) (lf 3326265)) (node (lf 102814874558603) (lf 35738356260921) (lf 57731273482311) (lf 3482023)) (node (lf 58827831877675) (lf 129206509461643) (lf 132507057627309) (lf 117658213859356)) (node (lf 132503030849705) (lf 133605361377491) (lf 1990891) (lf 123159932829786))) (node (node (lf 13892706439) (lf 9150449853405433594008) (lf 53332555816989) (lf 3293509)) (node (lf 990895282651824268) (lf 178126521466952) (lf 1908841) (lf 3219847)) (node (lf 1053937981860438154) (lf 14027432077) (lf 1085497268139327664) (lf 128654538260526)) (node (lf 133602945179827) (lf 14832836821) (lf 778303) (lf 133056611369066))) (node (node (lf 954862087519248530) (lf 846779546229620890) (lf 1008927827197264028) (lf 3359067)) (node (lf 56628540153895) (lf 118211393151111) (lf 136905372803273) (lf 1425454)) (node (lf 12684992653) (lf 936862535504150670) (lf 16309313715) (lf 117660227125306)) (node (lf 12416622741) (lf 118761685926086) (lf 3350935) (lf 12416622741)))) (node (node (node (lf 1630343) (lf 35737953558553) (lf 123709622509769) (lf 3408175)) (node (lf 50029725442067) (lf 106115557073053) (lf 15101264080) (lf 3309929)) (node (lf 7046832169) (lf 50033081294923) (lf 15772246187) (lf 119856968712216)) (node (lf 1450033) (lf 1080978823360118984) (lf 13872528070710125199448) (lf 126457662455886))) (node (node (lf 13624369291) (lf 136902151184567) (lf 12765570287955625001034) (lf 3473723)) (node (lf 14698111115) (lf 96718788228421268288241712) (lf 1612345848116297766) (lf 3506547)) (node (lf 58827831861259) (lf 1679437) (lf 1974385) (lf 128653330300956)) (node (lf 864788446912544936) (lf 1089988771796639890) (lf 1925307) (lf 133055537627226))) (node (node (lf 1204243) (lf 33539064487979) (lf 6510321749) (lf 3408207)) (node (lf 53328528777241) (lf 14228750536) (lf 66527500755017) (lf 3441021)) (node (lf 4094009387) (lf 1695823) (lf 64329148555347) (lf 105565330604086)) (node (lf 837769598330101906) (lf 14832803989) (lf 1056865) (lf 136355683172466))) (node (node (lf 1253511) (lf 35738222026781) (lf 6510338127) (lf 3318163)) (node (lf 56628540137479) (lf 1035941177416278150) (lf 1117020816129196200) (lf 1687630)) (node (lf 26941189349415) (lf 1712209) (lf 7852679253) (lf 128655343566906)) (node (lf 9002857885867424759956) (lf 48934106603545) (lf 3514795) (lf 9002857885867424759956)))) (node (node (node (lf 1812062219) (lf 66524816023605) (lf 136903762043033) (lf 3211569)) (node (lf 50031738707979) (lf 851282596235411612) (lf 194620672491619) (lf 3457387)) (node (lf 15637749927) (lf 58829174300683) (lf 62129722712141) (lf 131951596797976)) (node (lf 62125695688745) (lf 63227757764691) (lf 136905641238745) (lf 136353267253326))) (node (node (lf 112161729912970) (lf 106115288703129) (lf 14832853203) (lf 3375425)) (node (lf 85837127663781805736280084) (lf 106115557171377) (lf 128108608643239) (lf 3342709)) (node (lf 96218878664843) (lf 7315529805) (lf 13577380161132188991536) (lf 100067235512366)) (node (lf 32439284441139) (lf 7852433491) (lf 7852499005) (lf 131956428636256))) (node (node (lf 1220755) (lf 11584834534455804051482) (lf 6241755165) (lf 3162451)) (node (lf 160532187676712) (lf 56630687948871) (lf 13282160193960348811304) (lf 3383707)) (node (lf 7315267629) (lf 12322848423588720623630) (lf 1666395641519816754) (lf 123157516910646)) (node (lf 3825639475) (lf 48934106587207) (lf 8658034753) (lf 3825639475))) (node (node (lf 14429905049) (lf 4094124061) (lf 1843297) (lf 3473761)) (node (lf 100616656707719) (lf 7047028807) (lf 59930564976683) (lf 1884262)) (node (lf 11142112670088899674126) (lf 62127843434569) (lf 13724918087124272185396) (lf 113262583201856)) (node (lf 11437260579666835947558) (lf 66526426882121) (lf 3326235) (lf 11437260579666835947558))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f6637781a10de9 0x1f6e1c0847706b9 0xdc23eec30d05ad 0x150a3efc375060e) (w 0x1b7c34747e18fb2 0x1a4436486188d1f 0x1eec26887c28fc7 0x1f9e207871a8fcb)) (q (w 0x1c7a3f4c6df0c7d 0x1fae3ea87bf081e 0x1baa324c5f90c91 0x1f9c3dd47ed881e) (w 0x1b2436347e78f96 0x1c1a321c6430fdf 0x1b2435547ed8fda 0x1b2433e47f18d8e))) (q (q (w 0x166c24687f38d8e 0x1fde26885968feb 0x1fe6031800f0011 0x17ee2fd86dd0ba1) (w 0x1b7c36147fb8d86 0x17cc363859a8ffb 0x1ffe36f86788d8f 0x174433c86df0db9)) (q (w 0x18c2401c48d1003 0x17d434946318dbe 0x1fda402c4bb0d27 0x1ff431148078ff6) (w 0x202618784f88ffb 0xdca405c11f09f1 0xd143ee480d801e 0x1a9a408c373101f)))) (q (q (q (w 0x652409c6dd0dbe 0x3cc0be4815828e 0x20660d082bc902f 0x17423fdc7fb0b35) (w 0xb641b9481b8dce 0x65408d810e903b 0xaa43a1481f8322 0xa8415187548e87)) (q (w 0x204640883749043 0x5fa3f0c4d10fc1 0xa843a048238266 0x16542a14741854a) (w 0x1be417686fe8b2b 0x18143668620904b 0x7fa0e5c0df0396 0x130427b46218432))) (q (q (w 0xca41b648278616 0x9e415b48298712 0x20b60f8858c9057 0x174c2be827b0b89) (w 0x67c26e853e905f 0x16743f8853e9063 0x20ce2e9851d09a2 0x18fa41ac1e703ad)) (q (w 0x41426348378c62 0x20ee11f80e69073 0x19ea41ec429092d 0x125a41fc6d30daa) (w 0x14c0694841871e 0x211602380089087 0x211e39f80530eb1 0xaea422c8450e7d))))) (q (q (q (q (w 0x1a0c34048498542 0x191e24586471097 0x1b9432cc6af0cb1 0x16b621585ac909b) (w 0x125a427c1b50591 0x1a0c32d48518726 0x17ce2f986268cb7 0x189e36986d50c81)) (q (w 0x18e2337c6df0cdd 0x1b5431946398bee 0x18e631c867290a7 0x2242ac66f0da1) (w 0x21660528857814e 0xb141648169053d 0x21762f7865090b7 0xb5a42fc60d059e))) (q (q (w 0xbb41b648618716 0x2196231886090c7 0xb1a371c6e30ba1 0x91441d486782da) (w 0x21a6082818e9077 0x186a1d7c3af07dd 0x1243ca486b8bea 0x124004486d8012)) (q (w 0x21c61c382d690df 0x2cc439c0b70011 0x188e36f862290eb 0x18fa321c6430b35) (w 0x21e610188778c46 0x199a314c5f70c51 0x1b7c33146678d92 0x166c1f286c30cc7)))) (q (q (q (w 0x186c35786e490f7 0x21f60c0861b8ba2 0xb1a30ec5f90c39 0xfec3b4487f8352) (w 0x19e2440c75f0eb6 0x1b5436948838cc6 0x221e20f85a6910b 0x1f0a444c1250b49)) (q (w 0x222e3af87850432 0x37c31686cf0c0d 0x17dc340848a8c5b 0x1a0623082d68bef) (w 0x2d4446c04901a5 0x22460d480e6911f 0xb3a449c0530321 0x91407348958c9a))) (q (q (w 0x37c2f7860c912f 0xb3c0f186510bdf 0x183602380d283c7 0x2244cc1ad1121) (w 0x2c4004489b828a 0x21bc3bf489d816a 0x22860d882c2913f 0x97c451c8530c49)) (q (w 0xcb400448a5840a 0x195636f8654914f 0x1994454c6d50ce1 0x17642e9878e8ccb) (w 0x22b61d084389157 0x174c3ea81b10ea5 0x13943d248af8baa 0x174c3e148b18f52)))))) (q (q (q (q (q (w 0xd1c24a48b38bae 0x22d6029838706e2 0x1ba45bc1b3058d 0x1be0f983d70186) (w 0x12541b6834705ad 0x22e60f4820c8187 0x1ba45dc3870185 0x22e444c406f80be)) (q (w 0x4140ca48b9820a 0xdc417c8039117b 0x1ec245fc04b06e6 0x230e3e488c18742) (w 0x174415d87e90db9 0x652462c2850fd3 0xe843c648c7828a 0x16e42d988c98f06))) (q (q (w 0x233614287369197 0x6ac2a88167031d 0x16bc46448cf871e 0x18b411548d18b6a) (w 0x234e24e87bc8c5b 0x12c46ac1450321 0x153418784f691af 0x15a40ed48d98aa2)) (q (w 0x6b40c948db83d6 0x1a0c37348dd81f6 0xc3418985528dcf 0x23862fa86ac91bf) (w 0x238e3a383fb0ea5 0x239639984550f5d 0xe62473c34d0a69 0x1a6a474c2d305aa)))) (q (q (q (w 0x1fc42ce469b8dbe 0x21ca475c53d0fe3 0x1bf2476c07700e2 0xbc41b948ef88ea) (w 0x9fc099826091e3 0x94c071824e91e7 0x3840728250849f 0x1ad636486b484a7)) (q (w 0x1ac247ac3450669 0xd3429946b18dbe 0x49c36fc5530a9a 0x23e627b855291ef) (w 0x236429982d1069a 0x23f609081b691f7 0x2247fc4730df5 0x23bc37c4901809e))) (q (q (w 0x1d7407987b091df 0x241636a86249207 0x13c43749078d66 0x242e0f6829e9213) (w 0x22486c6c30b39 0x2446044890f8106 0x172c28e84d111d5 0x244e044887291d7)) (q (w 0x227248ac8850d89 0x246606989178112 0x179a48dc16301cd 0x4302891d8d9a) (w 0x4b409a891f81be 0x248e207859a9243 0x802492c6d50d65 0x173c35985f10c4a))))) (q (q (q (q (w 0x8043fe859a8be3 0x172c2f8856107ba 0x4cc0c143dd8b9e 0x17a42f380008be3) (w 0x17a618382f88bcf 0x21c312c0810011 0x1b1e36386d68d67 0x542354c8850d51)) (q (w 0x5c1b9492782ca 0x24ae2ba85609253 0x1ff610187fd0b39 0x17a61ba85e906e1) (w 0x58c0a8492d865a 0x24c636a8616925f 0x6bc07346338c66 0x65449781929267))) (q (q (w 0x24d614880e6925f 0x24de10b82190e45 0xb0a41bc83704c1 0x24ee0da8939853e) (w 0x1d4a49ec0e101c6 0xb5a49fc77d0266 0x17e431d4941871a 0x18ee2ba85c68bf3)) (q (w 0x12ea491c21d1245 0x18c4368494381e6 0xf762ba83dc928b 0x1bf22fac5f50c89) (w 0x17d4356464591fe 0x1ab63f885428beb 0x4323f8c8a303fd 0x13400448a38236)))) (q (q (q (w 0xd401880d291ff 0xae443b8200928f 0x1a7e357869e9293 0x1abe0b281690321) (w 0x97a4a5c11b0321 0x4cc283494d838a 0x254636a869c929f 0x1dc4a9c0710011)) (q (w 0x255e2fc825c92ab 0x1a724acc4e70a95 0x146c2a5469d9262 0x197e366865e9263) (w 0x14c377495b8c9a 0x194e366865292bb 0x125c432c46110c9 0xe3c248495f8926))) (q (q (w 0x258e23c86fa92c3 0x1c0a4b2c1a10e05 0x14742e449678fb2 0x25ae0fa80e692d3) (w 0x15024b6c21d0f1d 0x1b24348496f8a3a 0x1b2617683748d23 0x1caa4b8c46305ad)) (q (w 0xf3c16b497384fe 0x25de029837092eb 0x227e3bf804f113d 0x13da4bcc0e50375) (w 0x25ee2a58551024a 0x25f6209841705ad 0xb5a4bfc38f0aa1 0x24143384981884e))))))) (q (q (q (q (q (q (w 0x2416099876a8ce3 0x162a4c1c3c905ad 0x26162d185ab03e2 0x166a4c3c46112e1) (w 0x12743c449898806 0x49c27a498b8f0e 0x16aa4c6c5a30b4e 0x6ec090898f824a)) (q (w 0x26460c98195027e 0x141a4c9c1490329 0x12c429f49958d3e 0x21c61c58870932f) (w 0x219e473817110cd 0xdb24ccc05306e9 0x11ec37d499b871e 0xb240f682c6933b))) (q (q (w 0x38c07281b9133f 0x26764ce86f69343 0xb3c000891d0c99 0x24760f482c48c9b) (w 0x247a0ebc83503ae 0x16324d1c1bf0386 0x484128458d83ea 0xb5a4d2c2c7058a)) (q (w 0xd2c24943938726 0xb5421889a7892e 0x18406949a985a2 0x26b623e86f69357) (w 0xb1242fc85f01bd 0x1be24d7c2c902d2 0xc3424949ad935a 0x26c39749b1892a)))) (q (q (q (w 0x11542e449b38f42 0x26de18482f4936b 0x11b623682d508dd 0x22237c11d01cd) (w 0x169a4dcc02f0022 0xaf24ddc5a3024e 0x224dec20110ee 0x12a2046c085011a)) (q (w 0x8b444c49bf8986 0x270e2ba87fa9383 0x1b82400c8010911 0x174421b89c59152) (w 0x11cc2eb844d138f 0x10e433882009393 0x19c615383a1038a 0x272e18b831d0c99))) (q (q (w 0x27362ec82850571 0x190e2ef86430571 0x14ca4e7c3970921 0x6d42a649d186a2) (w 0x275628e850293a7 0x12324ebc4e50aa5 0x19324ecc3e51106 0xb5a1d1c3a3073a)) (q (w 0x26024edc4290846 0xe441c949818842 0x152c0b689d08727 0x4fc07349dd8aa6) (w 0x2786226843a93bf 0xdc24a5c94b0329 0x14f24f1c037005e 0x34a4f2c4d3070a))))) (q (q (q (q (w 0x18a433549e78156 0x91c07346298402 0x40427484c693d3 0x27b61be848c93d7) (w 0x19aa4f7c40f0911 0x1742373c5d10dce 0x116c40049f18dc2 0x27d6226880093e7)) (q (w 0x1b4e36986d50dc1 0x1b862e186d58ba2 0x39a328c651059d 0x1b442e249f78466) (w 0x27ee31385c893f3 0x121a4fec01b0125 0x19aa36ec6dd0ffe 0x1b4c2e4466b8d06))) (q (q (w 0x17e437446d38ba2 0x98e2e882630fff 0x1ba4315c64b0c55 0x874325c5d10402) (w 0x1b4e13f86d293ff 0xdb2500c01707dd 0x97a501c3710026 0x83c1644a0584fe)) (q (w 0x28263158204940f 0x280650082f707dd 0x280e1b68a0305f1 0x1242505c4191319) (w 0x540864a0d8832 0xd342484a0f841a 0x204c2e84a1186a2 0x284e11d80e69027)))) (q (q (q (w 0xf8a50ac4d10969 0x83250bc67d0cce 0x4742d54a198466 0x131a50dc4ed098e) (w 0x287e2768a1d8202 0xbd2510c24301cd 0x288e26284c70032 0x1332512c2f10999)) (q (w 0x168a405c4c51016 0x47c27a4a2789ca 0x28ae2b985c69453 0xb3a011c0230645) (w 0x217430843238c9e 0x1af42bf4611859e 0x1af620c8a008c9f 0xb3a36ec6dd0ba1))) (q (q (w 0x10942d342cf92b6 0x19ce341867290bb 0x12d23ffc7ff0ba1 0xb541cb495b899e) (w 0x1ffe3ff825e945b 0x10e2517c1b301cd 0x125a4e2c5d1138a 0xd72518c495079e)) (q (w 0xb7c3ed4a3385be 0x28d603180088fb7 0x152a51bc2ed07dd 0xf244e74a3989ca) (w 0x213642685d0939f 0x169a51dc2270c85 0x22bc4554a3d846e 0x259e1568966915f)))))) (q (q (q (q (q (w 0x1fda2c6c3d50b19 0x177449147f78bb6 0x264e02389929247 0x20c24f0c47313c1) (w 0xa8441548318bb6 0x188615186209057 0x229245cc2bf1171 0x11d44ec48a5854e)) (q (w 0x28fe23989f493b3 0x231245dc2d11175 0x11c4c848c58bb2 0x17ae2f580009323) (w 0x37a000c5ed0001 0x181c06f45ed8c0a 0x181e30480de8c0b 0x174206fc60b01bd))) (q (q (w 0x1b942e846098dd2 0x180634186008ba3 0x17f2305c6cd0d0d 0x1b3430745fd8d9a) (w 0x184e36686128c1f 0x181a302c6cf0c09 0x1a9434446078d82 0x17ae33b85ea8d07)) (q (w 0x17fa191c6770645 0x18f431745ff8c7a 0x631e80008c5f 0x20aa31ec11f104d) (w 0xaa447946778bb2 0x1a262ed87e08d0f 0x28fa352c003117d 0x11e433846c18bae)))) (q (q (q (w 0xffc1fa83228ce3 0x1a261bb86888d9b 0x39a367c2d906d9 0xc6c51946e582ca) (w 0x195e45486568dd3 0x14cc0b680e111f1 0x209e04d8a048fc3 0x1662415c2071069)) (q (w 0x1b0c29f85c50562 0x27c42fd88e1110a 0x25142e248bf8ba2 0x135c26c885e91e7) (w 0x2816007808e91f3 0x1502519c5fb0c7d 0x6d40734a3f9026 0x322521c1b31483))) (q (q (w 0x34a522c28f0152 0x29260208a47812a 0xdcc1b680330669 0x154c0b685329497) (w 0xa0c2f74a4d8a96 0x294605a8008949f 0x26c2e488550875 0x289a529c27f08aa)) (q (w 0xb6c3264a558b02 0x22a44f84a5785c2 0x27ee4fd82ba94b3 0x1b252dc0650769) (w 0x31c065805f03e6 0x297e000868c94bb 0xaf2354c6a90b89 0x3a42654a619466))))) (q (q (q (q (w 0x2ea531c2d9099e 0x4bc42f4a65800a 0x6e4071829e94cf 0x29ae27289dc94d3) (w 0x154c28d819713f5 0x28fa4fdc4e50a96 0x108452a4a3f8a3a 0x65c13882c694db)) (q (w 0x215642a843894df 0xb12538c6d10b8d 0x9044f44a73841e 0x172428d855093d3) (w 0x65c5034a75832e 0x26c42a85c6940f 0x13f42e1485584fe 0x1ac444284370aba))) (q (q (w 0x13f636186c50cde 0xcc00182f906e5 0x10e253cc33514ef 0x29ee2e388270ab6) (w 0xb844e5c2db1395 0x29fe2b9855c94fb 0x1a8a34bc3230d2d 0x584351c5290646)) (q (w 0x181434a84de9503 0x2a0e1bb84948d2b 0x69e302861f034d 0x39a302c45510a9) (w 0x6cc0da861f852a 0x149c292885e90ab 0xb140b481b8950b 0xa341634a878592)))) (q (q (q (w 0x14f2545c1b31513 0x147429e48139026 0x2a3e2728a22951b 0x2a4610785730b4d) (w 0x29ee22a809b14f5 0x17d615e85f50a85 0xeaa549c2e10c99 0xc6c4e342cf859e)) (q (w 0x2a564258486938f 0x137a54bc3810db9 0xd2c1ca4a998232 0x225e44b82c89537) (w 0xfba54ec51d0b85 0x10dc54fc2d90736 0xfbc03283b89543 0x14a635085289547))) (q (q (w 0xd72350c2e107c9 0xcca552c33d0676 0x73c07343338692 0x165c54c859a954f) (w 0x2aa603280089533 0x157c2ae805d0751 0xea6345849e80bb 0x8e1b0802306b9)) (q (w 0x2aae1a1833b0a05 0x1a62166c2cd1531 0x20fc2444a998bde 0x15d454e4aad8b8e) (w 0x133418584c6953b 0x285e50b8488955f 0x1252558c63f0579 0x89433b4ab38726)))))))) (q (q (q (q (q (q (q (w 0x28cc4244ab5834a 0xb7c1f04ab784f2 0x164e2c985c69573 0x2a1411281a5056d) (w 0x17242e3857d0af6 0xb1403780929577 0x2af6292853c80df 0x104c249437b86f6)) (q (w 0xc1c5514abf9566 0xbac5514ac185a6 0x139c52642eb85a6 0x75410644e785a2) (w 0x2b1604480089587 0x171c10785730b49 0x19ec32488850572 0x27ec1bb848b0d0a))) (q (q (w 0x181c30a813893f7 0x27ea0aac1550273 0x194c44a461589ca 0x17dc40d40238046) (w 0x1a5e34b84e08bef 0x34a4fdc2370585 0x640854ac78082 0x169a564c4c7098a)) (q (w 0x2b361078acb87e2 0xb5a567c4ef05ad 0x288a568c41d082a 0xb5a569c4c50612) (w 0xb22216c42d084a 0xf544c24ad58492 0x2b662728a2715af 0x1f761e7834b0fb9)))) (q (q (q (w 0x2b6e16984ef1309 0x16aa56ec52b0a95 0x9e415c4adf8492 0x2b8e13c884895c3) (w 0x2b96169830f1309 0x2b9e37186b50ab9 0x169a574c4cf0971 0x7d42c54aeb8462)) (q (w 0x2bbe11d85aa95db 0x39a578c1d30011 0x5c4db4af3839a 0x2ae61d08ab895eb) (w 0x2ae256ec39315b9 0x160c57546e78dce 0x2bde13c861495d7 0x187a57cc30d09cd))) (q (q (w 0xe045464afb852e 0x2bf614682c2951b 0x29ea367c3150d9d 0x1b3c21b4a7b84fe) (w 0x1b3e331866f07c2 0x131257fc52b05ad 0xc245014b0185da 0x5a44b54b0386da)) (q (w 0x2c162c385a692d7 0xb5a177c2ef1019 0x194c190480d8796 0x13940864321912a) (w 0xff41f1465389e2 0x2c260138320960f 0x2c2e2b9820f0b51 0xdc2586c3a107c5))))) (q (q (q (q (w 0x1fcc2444b0f8062 0x68c0d285ee8fe7 0x136407784b69623 0x1b3e1d086ce89b3) (w 0x12d20efc1df0395 0x8dc1624b1385b2 0x193e191864e962b 0x10ea58bc34712e9)) (q (w 0xdc258cc81b0ce6 0xd242a54b1b865e 0xe242728863163b 0x2c86193836c963f) (w 0x280a4a0c3891281 0x154a591c2d1064e 0xdc0694b258242 0x153a594c375164f))) (q (q (w 0xd243f0454f8a36 0x2cae0b882c68fc3 0x25ea58ecb1d1499 0xc2c52647e18fc2) (w 0xb442d885af1496 0xd1c4c14b2d871a 0x19e43318b0c9307 0x26ec5104b2f8912)) (q (w 0xdd24ddc5730b4e 0x4dc2844b3185e2 0x2cd61e383b89667 0x202a59bc065146d) (w 0x39a59cc4c50626 0x19ac35b4b3b83e2 0x13b412585aa967b 0x2cfe09b891e8497)))) (q (q (q (w 0xb5a5a0c11b0215 0x8ec2d24b43869a 0x5bc01f4b4589da 0xf820b7c0c70192) (w 0x13442a143e18742 0x190e2ba8642968f 0x199621b866507cd 0x292a5a4c63904c1)) (q (w 0x6f41064b4b8612 0x2d3e1ea82d6969b 0x152a5a8c5f904c1 0x22925a9c2d706a2) (w 0x139426248a5838a 0x2d5e1c3898096ab 0x2bb25acc2470b55 0x169c1628b5b87aa))) (q (q (w 0x2d7e14580e696bb 0x16945b0c3d10b15 0x2ab622d8aac96c7 0x2d9607180e50371) (w 0x17342ba86c70b8d 0x15f42bd8a848d8f 0x2da604d843896cf 0x27a25b5c3fd0e8d)) (q (w 0x5ac0dc4b6d851a 0x2aa600a8aa896df 0x4ee2f686130275 0x5741a083c303c5) (w 0x2fe06080bf022a 0x1c32060c2270ed1 0x191c571415d80f6 0x103c0ae41e3889a)))))) (q (q (q (q (q (w 0x57623f87691102 0x2a121a0c27f0b91 0x24d21e1c4db09ba 0xa0415c46138526) (w 0x6742f64647843e 0x20dc57149358332 0x119c16b483784f2 0x67406f4b7188d2)) (q (w 0x6245a04b738332 0x6ac0c84b418022 0x2dde025837496eb 0x25c25bcc3c70769) (w 0x5440c74971879e 0x108456e898096f7 0x2dfe07e84c696fb 0x34a5c0c7ef0b2d))) (q (q (w 0x14c1b94b838152 0x296e1e38a5a970b 0xb125c3c2450591 0x2e2e14a8b89847e) (w 0xb125c6c0ad0191 0x19c5c64b8f852a 0x2e4608f810e971b 0x2d7a5c9c0fd031d)) (q (w 0x26c3434b5f851a 0xb9e17382d6972b 0x85c445841f0e31 0x2e5e34884b69117) (w 0x80a56bcad70b45 0x15cc107855d120e 0x1ff2483c5a30b56 0x131426684cf01d2)))) (q (q (q (w 0x3840d588d88ffb 0x2e6e07481949733 0x173c2e582171291 0x85c4de4949837a) (w 0x21e643c82bc937b 0x207c08780e102a1 0x2e7640f8035125e 0x266447ac8f506e5)) (q (w 0x2e860b380e6973f 0x34a5d1c035125d 0x55c48f4ba59226 0x173c2e589bc974f) (w 0xbb401c881e937b 0x21e25d4c37306e2 0x1245944bab842e 0x133408f810a9653))) (q (q (w 0x297c2514bad898a 0x2ebe06d871694bf 0x1d7a5d8c5af0f79 0x1f943df488b9116) (w 0x1fc63f8825e9767 0x1be234ec69d0a0d 0xbb42664bb58106 0x2ee605b80d2976f)) (q (w 0x24225ddc2ed1759 0x11dc37b88ef0106 0x23bc0418ba50dfa 0x3b448f46458c8a) (w 0x7142b040ed81ea 0x23be1a5839881eb 0x5f25d2c9250ac1 0x7140ff4bbd8c3a))))) (q (q (q (q (w 0x4400984cc977f 0x2f062ba85988027 0x1bba5e1c2790de5 0x1c0474bc58302) (w 0x7141ee4bc78006 0x9740748b4c87bb 0x2d3630e85f902fa 0x2f2610680871469)) (q (w 0x1eea48ac9150b89 0x1dc0044bcb81e6 0x29341858372979b 0x13942634bcf871a) (w 0x38408d893897a3 0x834043810d01c6 0x6fc13d825c9273 0x119c438427b854e))) (q (q (w 0x23c25e9c493092e 0x237c57f48f1809e 0x2f561e185c895ff 0x124c5ebcb570929) (w 0xc2c17c4bd98c8a 0x2f7618482f897b7 0xd45e388bd05f1 0x2f7e06980031652)) (q (w 0x152a5f0c49d0abd 0xb7c1b04be389de 0x186e30d818297cb 0x1d7a5f3c6c10f05) (w 0xaac3784bcb9796 0x255e4ab860897d3 0x249c0c74beb84f2 0x2fbe11a86f097db)))) (q (q (q (w 0x2fbe5f782a70de5 0x63a5f8c84b0d6d 0x39a4dcc1911372 0x2a26122823f1512) (w 0x23fa5f9c28d01cd 0x2a245f74bf5808e 0x91411f88909513 0x16cc0ec423f9512)) (q (w 0x2fa437741d984de 0x8fe11a823f1123 0x1bd2544c1ab1371 0x4fc47f423f847e) (w 0x23fe0d5818f0326 0x1daa5f4c7f30b35 0x2abc17a47438e86 0x1e1c16f878097df))) (q (q (w 0x2fe61d0860497ef 0x2fee090811d031d 0x6525fec2d90999 0xf241da4ba39746) (w 0x300615086f297ff 0x8fc601c2a50ddd 0x301e15186f0980b 0x21140694c09847e)) (q (w 0xa9403c807700e2 0x652422c23f0546 0x30366048c0b8206 0x1bca607c0b50de5) (w 0x303c0048c118162 0x304e1508c10981f 0x30346098a511801 0x2112600c845047e))))))) (q (q (q (q (q (q (w 0x2411f82a11822 0x3014600804d008e 0x300609e86ee908b 0x8e442280e7054a) (w 0x1bcc11f8c09045e 0x39a117c23f0542 0x35c3944239845a 0x103c384423f8e1e)) (q (w 0xaa437748458e7a 0x1d063a08742980b 0xb1c3a1c29701cd 0x1dac15387569813) (w 0xa9c3784c0d9042 0x304e04586f31823 0x30563b9844f0e51 0x63c026811d021d))) (q (q (w 0x1a342504c178322 0xc6c1ae4c198bde 0x2fd448c8c129837 0x301c37a49198106) (w 0x304e60186f4980f 0x8e260ec2a50de9 0x116c3984c1f8466 0x15d43ce4c21889a)) (q (w 0x30962ba87049847 0x2fa62e785cd17d1 0x309e24989a708e1 0x246648c808b1121) (w 0x9ba614c1e704dd 0x246a615c0d30ff2 0x18c0ec491b8242 0x12743b04c2d84de)))) (q (q (q (w 0x173c2e68a16985f 0x30c614582c4942f 0x34a619c26d0329 0x22740694c35816a) (w 0x30e65fa8890986f 0x39c14581d104dd 0x30ee0c381a9035a 0x3241a9c353007d)) (q (w 0x30d45e64c3d818a 0x30e661c80d2987f 0x2242620c3a1142d 0x2fd400480151866) (w 0x30ce61c80b51122 0x11be145846f0591 0x34a61cc2a30de9 0x11c2621cc330162))) (q (q (w 0xb1a622c2d105a6 0x30844724c47830e 0x312662289b091cb 0xa3461d846f031d) (w 0x224462180071856 0x11be61980b1180e 0x301c2378269188d 0xb22237c8911886)) (q (w 0xfc42494891848e 0x41c0c94c2b888e 0x12ac2634c338026 0x64a621c5b70b66) (w 0x39a625c00f002a 0x313e0d78c4d8356 0x314628c85af0951 0x169c629c3131451))))) (q (q (q (q (w 0x28a42d54c558b4a 0x31542c583d105a6 0x315e1bb84969453 0x122a62cc2d50729) (w 0xc40a84c5b8702 0x4740708bfb0326 0x134429f4bfb8242 0xb4c1c984e698bb)) (q (w 0x47408d82ca89cf 0x317e272854c8597 0x309a630c31b0875 0xbda631c49307aa) (w 0xbde1dc8aa3000a 0x204e2ea851d1025 0x1684093831309f1 0x319609985049547))) (q (q (w 0xa72633c4ed098d 0x2bf214dc29b01ca 0xd1c525429d846e 0x1e1257eca0305f2) (w 0x1742634c5d70bb2 0x1992402c49d100a 0x26c58c46658742 0x238c3a54b198552)) (q (w 0x1df4201870e91c7 0x1da4201870c98d7 0x2bec43f80e698db 0x31c6029839698df) (w 0x632639c1890591 0xe5a63ac2c90412 0x2f7c01a8c750362 0x269c24b80d30d66)))) (q (q (q (w 0x5c446c4bdf87e2 0x134023862498ef 0x21c0044bdf97be 0x30440458bde98f3) (w 0x31d609f8c7497bf 0x3114221818901a5 0xb140f48295041a 0x8dc2d54443845a)) (q (w 0x5a422180e698f7 0x31d263ec2c50592 0x31d602380e70352 0x8b404380810012) (w 0xfc42498bdf18fa 0x25ac1644bdf9822 0x25ae11b85a7058a 0x31f61fd84030e31))) (q (q (w 0x31f439183fd0f85 0x320604587ac98ff 0x1c563d1840f0e29 0x25ac63f8c810116) (w 0x2f7e60883f117be 0x2f7c0d682330591 0xc3c5a74bdf9822 0x320624b89a70926)) (q (w 0x32162d38c838b56 0x2f7e1508bdf0de9 0xc3c27a85490321 0x322615086f4990f) (w 0x1eb2516c2d31459 0x1e42645cc7f0e2a 0x832646c71307fa 0x2140044c8f83d6)))))) (q (q (q (q (q (w 0x118c1958444810b 0xfbc1858a008657 0x1ef41fe871c8617 0x1c841fe87c09923) (w 0x3256018818e9927 0x325e106806303b5 0x1bba64cc3770921 0x1cfa5efc2a917be)) (q (w 0x1e4606473f80f2 0x7d42d3815c9937 0xfc403c875f01ce 0xb240d481ad058a) (w 0x95439f8c9b045e 0x5765ef82a70552 0x6b4153c3110035 0x125c24982c900de))) (q (q (w 0x1bbc11780771936 0xaa412a83f102ba 0x12c5d4415d97be 0x95664a8192845f) (w 0x1cfe16889db10a1 0x1b7c2d283d115fd 0x9941064aff8b56 0x2cf42b14ba9992e)) (q (w 0x64a5efc3a1161a 0xdca64ac125023e 0x2f3a643cbdb190e 0xcd43ef4bcf85a2) (w 0x13c436f4c9b85a2 0x327e12482c4993b 0x322a46ac04711a9 0xb12650c3f10b56)))) (q (q (q (w 0xb5a651c249051e 0x104c43845878b0e 0x25f424b4ca5892a 0x33c015803e994f) (w 0x105c4b8402b8192 0x296e1f48a5a8193 0x2b8a38acc7d0e29 0x17544b74ae38bb2)) (q (w 0x2e361488b8c92df 0x18ea1c6c38d17c5 0x17544b4463b8ba6 0x2c3623c8b0c97c7) (w 0x2b02374c47b0dd1 0x11ec55c4ac1861a 0x191e2e986469573 0x316a445c2ad1115))) (q (q (w 0xb5445d4c5b8bc2 0x2a362f08a8c9177 0x20da373c47b0dcd 0xc11748378542) (w 0x31f60708c9c845f 0x270a403c5db100d 0x11f435049c38ba6 0x2a5e2f08a968d43)) (q (w 0x2ada0f1c47303c5 0xa8c5d54ab78542 0x2fae1508bea9757 0x2d3245fc5d3117d) (w 0xa8457b4b4d8552 0x2cbe2398b2e95ef 0xdea4f2c5e113c9 0x11d4583437b8baa))))) (q (q (q (q (w 0xf8623c83e0960f 0x2a7262dc47718b5 0x176441b4a9d8bb6 0x2a5e23b8a96906f) (w 0x78a4e3c47b138d 0x14c5cf41e38bca 0x2ade2ec8ab6993b 0x19925f5c5d917d5)) (q (w 0x252c643466588f2 0x1b3e23c86ce990f 0x185257bc5e515ed 0x9dc3f446158bca) (w 0x32ae22a863a9953 0x30f20c6c9270319 0x1c14a8067014a 0x30f624e84b6924f))) (q (q (w 0xb0a532c00314c9 0x13045c84cad84a6 0x59c0a84caf8032 0x32ce1cd84449963) (w 0x32c60c782551961 0x12e2529c31b14a5 0xa5c60f44b985be 0x32de16482c7196b)) (q (w 0x76e0ed80050219 0xb2265cc1e91752 0x21a45cc4cbb846e 0x83265ec17102ca) (w 0x64c12a87f98ff2 0x173c2e68aac997f 0x284e1188a12955b 0xbe2660c10518a9)))) (q (q (q (w 0x331664e8cc39936 0x1bba663c0390bd1 0x14542554cc98322 0x131c55784f89997) (w 0x5941638c88955f 0x32246088c1f031e 0x9540c98c110ff2 0x2a0e2238a828ff3)) (q (w 0x3222666c0a701a5 0x11343c94ccf8592 0x30441048cce99a3 0x25d424b47f98ff2) (w 0x1bfa4bac9a9092a 0xb544e74ccf89a2 0x1fe437749cf85a6 0x2a6427042a98552))) (q (q (w 0x1fe608d8ba889c3 0x31e254cc11b192d 0x22669c0d3006e 0x334a66acbc90206) (w 0x1bdc0298c110102 0xe0437b8977180a 0x3042669c377180a 0x7d42d24cd78d66)) (q (w 0xb1427a843119b3 0xf3c0d6822d0886 0x1e401a88bd18ea 0x125c24a808b01a6) (w 0x11c1bb85371822 0x301466b8c89035a 0x110e66986fd0552 0x18ea63ac069019d))))))))) (q (q (q (q (q (q (q (q (w 0x73c1064cd384fe 0x1aae5c086aa99af 0x2e063e484d10fad 0x336e3e284d10fa1) (w 0x5742e686ab0a85 0x1aae22182a9032e 0x65c0ae85cd0d59 0x1e1a356c4430552)) (q (w 0x2fbc2664cdd9382 0xa844e086f497df 0xa8660282a91822 0x337e001832f0bd1) (w 0xb125dcc0471771 0x1e8a670c5a503ea 0x1f04671c7af161a 0x13d445c82c499cb))) (q (q (w 0x6b40d480e719c2 0x14dc64482a10552 0x3362673cc11180a 0x339c4b582c50626) (w 0x6a41508c1101ce 0xaa46028c89035a 0x25ae2d784a68543 0x10f2150c2a10e0d)) (q (w 0x15c4382443d8636 0x12dc24d855719cf 0x1a3c608820b01d2 0x1a9c33183e30736) (w 0x1aac2b9815d0b9e 0x301408286ff0542 0x4141508ccf1822 0x150a0aecc11180a)))) (q (q (q (w 0x65c2e6815d199e 0xaa408282a10886 0x26d20aecc11180a 0x57437c444396ce) (w 0x1eaa0aecc110116 0x247464445578aea 0xa84356820f041a 0x6a4073815d1822)) (q (w 0xaa46028c89035a 0x12aa355c2a1199e 0x39c4c9822d19ae 0x5743558aaf0012) (w 0x21c64481a9035a 0x14dc150858f0102 0x57660282a91822 0x1422150c8e9085d))) (q (q (w 0xd5452646ab8636 0x16142b846ad8a96 0x32240d887028b0b 0x5760ae8c050552) (w 0x1672154c40f17d1 0x9c445047f38fe6 0x26d60ae86f2923b 0x2fa214ec1b30539)) (q (w 0x25f2526c40f08b6 0x2a0c2a14c0588d2 0x30461468c1e9507 0x162a644c2c9058e) (w 0x15d43e94ccf8796 0x1cf422a87b899af 0x1d9c2ba876899d3 0x1d6e636875a99d7))))) (q (q (q (q (w 0x2cc2636c4d10b31 0x28ac2d34b3180a2 0xa440e6826e9457 0xa3c056826e99db) (w 0x33c6625800899df 0x27be2e785cd13dd 0x16aa679c4031619 0x158267ac30f061a)) (q (w 0x7342c54b3d967a 0x2bc6764cf783aa 0x33b6082820c815f 0x18ea67cc66319e5) (w 0x18ea67dc5d30daa 0x31ea41fc489107e 0x33fe2788cfd96c6 0x29c2680c1ad1725))) (q (q (w 0x2d842d54a718bf6 0x13b4682c5a51a07 0x48c0374d07848e 0x3402091c2c90926) (w 0x7141004d09828e 0x2cde59b80089a17 0x21e62e785cb10f1 0x34363cb80f30eb1)) (q (w 0x1bfa687c1330de5 0x344e3788d1181e6 0x574099869d1045 0x34562728ac88d3b) (w 0x1ec268bc1330e01 0xc6c3d74d19893a 0xaac3aa4d1b8f2a 0x4a40c74d1d82ba)))) (q (q (q (w 0x103c4004d1f81d2 0x19143b9870f0bba 0x348e06b86ea9a43 0x2efa692c5dd1005) (w 0x2ef43044bbf82ba 0x1da407987ca977b 0xc1c18683ae9a4f 0x5742ea85d0875f)) (q (w 0x5f40108ba69a53 0x5743ff4ba78302 0x34ae0d082ba8fff 0x832696c1c30409) (w 0xe8407a4d2f846e 0x32162158c8481eb 0x1f12565c5731595 0xd841af82df0636))) (q (q (w 0x25943ec878a9a63 0x34d607987c49a67 0x34de0c088230ec6 0x1f5269cc6770f11) (w 0x319269dc5e30bbe 0x11a44ed4d3d8a3a 0x298610c8a609a7f 0x21c402782e906e5)) (q (w 0x2d265a4843a85d3 0x293a6a0c4570645 0x215c0694a4f8502 0x2af61c18abc9a87) (w 0x19426a2cb110d7d 0x15fa22bc45908ae 0x17126a2c1e51a8a 0x102c4f64d47949e)))))) (q (q (q (q (q (w 0x350622c8d4093db 0x35262ba857d1831 0x1382512c1071449 0x2c07c44e18232) (w 0x2aba07cc17d02fe 0x17ba6a5c4c7192a 0xb3a6a6c21b0426 0x16442e242cf80b6)) (q (w 0x183c07c45918a7e 0x1a7c282460f8bda 0x354602581909a9f 0x2fba5f8cbf10abd) (w 0x164c40040138026 0x17bc22b85fb0da2 0x19e432382b913da 0x164e2fd863f0bf6))) (q (q (w 0xdc26a9c32d1551 0x13942d2432d865a 0x355e21585a69aab 0x14a2633c0fd18cd) (w 0x59c36f45298c0e 0x353c6944d5998be 0x2d443044d5b8a3a 0x172427f843a96a3)) (q (w 0x35764cf80e689ff 0x37a536ca6d0725 0x9042d34d5f9a82 0xe1c4ed4d618b06) (w 0x35960088b909ac7 0x124a6b3c15d0bf5 0x350a6b4cab30842 0x350e029807100ee)))) (q (q (q (w 0x35ae3228c8b0ff5 0x25326b6c3d3019d 0x18fc318894d82ba 0x1f7c47783709adf) (w 0x31b62ed8c6c91df 0x138a6b8c3771471 0x138e25b84bb05fe 0xb5a6b9c1a10ced)) (q (w 0x35d62a888df06a2 0x7fa641cc831aad 0x268a6bbc21b01d6 0x4ac09880f101d6) (w 0x35ee12082c49af3 0x255a6becafb01ce 0x2d9a4abc15d0266 0x5743f8419f833e))) (q (q (w 0x35fe4c088508fe3 0x21c46c0c981092d 0x26026c1c46708d2 0x361624a849708d2) (w 0x35d26c3c00f00a9 0xe3c2a94d75879e 0x355e1248d569b13 0x2b3a6c5cd4116e5)) (q (w 0x14be2a885530a5e 0x77a567c13304b9 0x574130825d00b2 0x277e4ef819083bf) (w 0x356a6c6c105197d 0x12742b14d5b893a 0x2dee12a8b7a9b1f 0x28726c8c4471001))))) (q (q (q (q (w 0xc541b74a1d824e 0x27c44a885089b27 0x1a642714d95893a 0x7b410644e38bde) (w 0x68455b4d9783d2 0xeae33083aa9b33 0x325a330c31b129d 0x18cc130494f81f6)) (q (w 0x1532319c1331046 0x6c45074aff95fe 0x24aa6cdc23709ca 0x11343dc4d9d8742) (w 0x368636086fa9b3f 0x2dcc191833f0b91 0x64c3774da38422 0x369e16c836e9b4b))) (q (q (w 0x1bba6d4c44d0df5 0x65c63e4dab831e 0x36be025894a9b5b 0x250a6d8c2850e59) (w 0x5a462f4db385be 0xa143764db582e2 0x36e602881949b6f 0x12246ddc3fb0e0d)) (q (w 0x36fe22d86ec9b7b 0xe043814dc19b7a 0x13b42654dc38dee 0x371e1ea8cf69b8b) (w 0x1efa44dc89b0ddd 0x85c3754dc98baa 0x29c26e6c6f11b97 0x3043864a71889a)))) (q (q (q (w 0x25b438840c1926e 0xff4375496d926e 0x374645e86ee9b9f 0x1c2e38882a50e15) (w 0x21f26e9c1a10fd1 0x864383487d81e6 0x375e16c83e09bab 0x376607982df1009)) (q (w 0x36f66de844f0dd9 0x376e38382190de1 0x14441994ddd8572 0xa943a543338072) (w 0x2ae43a645118f0a 0x1d163a487450ea2 0x12223a5c2850e71 0x26c3964ddf9b52))) (q (q (w 0x40464b4de18f26 0x379627285aa9bc7 0x170c2e3833f1501 0x19b6504866c867f) (w 0x17dc45483390875 0x283a540c44b13e2 0x20643a54af395e6 0x9c40b94de78572)) (q (w 0xb5c27785aa82e7 0x24fe49f87d09bd3 0x193a584c3391611 0x684530464f8606) (w 0x178c6e94deb8bbe 0x37b667b85a69ba7 0x1bb26f7c1c50ffd 0x3cc25c4df181b2))))))) (q (q (q (q (q (q (w 0x8641fd859c8973 0x256c2d545e58bca 0x1e6428e879a92b7 0x37d651982b69be7) (w 0x271a6fbc06b019d 0x158a1efcc1b07be 0x1b7a6fcc1c50742 0x1eca6fdc54d02e2)) (q (w 0x160c6aa4dfd889a 0x27404f85ea9bff 0x1fc60de87f0813b 0x1932700c5830b49) (w 0x113c3954e03873e 0x375e1f88dd69c0b 0x30f2703c1710a99 0x2ae43e24e0981e6))) (q (q (w 0x28bc1634ab98f32 0x383626884b89c17 0x383e3be81330fa1 0x1ee2708cd170de5) (w 0x1df43e8873d172a 0xd661ac86f69c27 0x1f3270ac9f30dd9 0x225a70bc7790266)) (q (w 0x178438148979482 0x386e5c587429c33 0x290270eca8b01cd 0x1e2a70fc2c9052e) (w 0x1f1a710c71f01b6 0x103c3be4e2385be 0x389e3f684889c4b 0x2002691cd230dd9)))) (q (q (q (w 0x1c3a714c47f11ca 0x116c39e4e259c4a 0x38b664588009c57 0x46c0928ac319f9) (w 0x38b2561c23301c6 0x2e3c3a14e2d91ca 0x2bec7054e2f858a 0x213e119884e9c63)) (q (w 0x1cb2719c3fd0e35 0x1b7271ac71301ae 0x11fc6458dc31b52 0x1c7c06b87388dbb) (w 0x325a06bce35152e 0x37cc2e44e359b2e 0x1eb42ab85c69c6f 0x32c1eb806c9c73))) (q (q (w 0x16cc38240cb818a 0x38f61c088029c77 0x28f271fcda91c4d 0x15c2720c56707d2) (w 0x131225fc5a5097e 0x31ea721c3ef0b3e 0x159472183eb0982 0x12fe7208d2f097e)) (q (w 0x28f410583eb0999 0x12fe25f856f0ad2 0x15a60d98e070585 0x11aa720c40f0e0d) (w 0xec0664e438696 0x1e942ab88069c8b 0x155e3d68c8b0f52 0x218a723c9c30fa5))))) (q (q (q (q (w 0x202451b82eb1aa6 0xbb45808b391016 0x356c3ea4809955e 0x1f5c3e587d1127e) (w 0x38c6f14d538efa 0x8dc14e8af29ab7 0x2bce72387d4853b 0x1bfc3818c250fed)) (q (w 0x17ec3618de38e0e 0x38c0808ba89c8f 0x2ea611981b50586 0x33fe11980e319fd) (w 0x1344486c5fb1219 0x305660a87709c93 0x1b7a25fc237097d 0x3840da8e4b89d2))) (q (q (w 0x5c1f589b69c9b 0x1bcc0de8956936f 0x139463d4e4f8e02 0x394e1fd86f89ca3) (w 0xb2272aca29192d 0x1be272bca871532 0x39662fd86791b82 0x76e50781db192d)) (q (w 0x325e37989570e01 0x1f4c3e68cd717c1 0x36461f88d909cb7 0xa2c1468ac301cd) (w 0x40409284c69587 0x163c7298e468203 0x16bc7268e2e9cbb 0x2be42c0842e9cbf)))) (q (q (q (w 0x16bc7288d55097e 0x398623f8e2c897f 0x22c2d88e5f1a46 0x12fe4da847f097e) (w 0x387e5c78e1f0589 0x6cc4fd82711c9d 0x387c49c81cf01ce 0x397e25f81750b5e)) (q (w 0x348c72f808b1cb1 0x38449d4e5f9c3e 0x24ec4da8e5e9277 0x12fc70f8939039e) (w 0x142c5aa44bf82ea 0x10bc67a830912b2 0x39446aa83d10116 0x24ec2da8e2c9277))) (q (q (w 0x38bc691808b08fe 0xb324acc4bf1752 0x170c2f785290d32 0x1fbc11482210512) (w 0x19f45268aad110a 0x38944f785750cf6 0x1c3c394877b0efa 0x239449d895902ba)) (q (w 0x13ec2da8e2f1a46 0x2ea4256853708fe 0xfac2174229897e 0x35545aa8af907a2) (w 0x3962144c4ab1ca2 0xa245d48e2f1a46 0x22c23f84bf0452 0x26d47144229936a)))))) (q (q (q (q (q (w 0x236c6918a3d07e2 0x76c5078081171e 0x8a425f817519fe 0x6d40ed42898b6a) (w 0x3672166cb8f0592 0x1dc43be876f0d62 0x12240ae86790ef6 0x6f40458c8b1cc2)) (q (w 0xb34691893911ca 0x11fc0ba85b50512 0x3852144c229097e 0x7ac51e83f1136a) (w 0xb3449c893d03b6 0x116c422452982ea 0x19e46918e151c4e 0x2fc44f748458bf6))) (q (q (w 0x1df424e845b0aea 0x1ddc3ba87290ef6 0x14a4422815d0e1e 0xb346918939037a) (w 0x8a414484bf02ea 0xa265f187028453 0xb3638f83fd0f51 0x1e9a25fcbe30f69)) (q (w 0x29c44645299922 0x6f42d78c969277 0x2a1c138811b1432 0x5d411482c50592) (w 0x1c3c1fe876e92b3 0x21164da884493df 0x395a0a5c9470295 0x25641148175171e)))) (q (q (q (w 0x2ab66ad8a86947b 0x2d560ba822912b2 0x24e45b281e90585 0x1fb472349399caa) (w 0x8a40ba8b551272 0x8a64da8a3d12b2 0x42600481091791 0x20023f6c575100d)) (q (w 0x1e411440d781ae 0xa465a80ca8453 0x8d411680a701a6 0x24e611486b30102) (w 0x21124accd210ef9 0x8a411a8939046e 0x6cc70382c68453 0x293249cc0e7108b))) (q (q (w 0x1dec3be87290aea 0x22da51ec15d0e1e 0x1d0c06548b7852e 0x2405380d30052) (w 0x8fc51e47438102 0x5d4699423f82ba 0x97e0ae825e947b 0x972130c15d04c1)) (q (w 0x574413425d82ba 0x208e0ae8822904f 0x306a526c47d17c9 0x3944934b5588f6) (w 0x2ea60718d06924f 0x2062091c2450245 0x175455e48198bc6 0x11de23b89ec957b))))) (q (q (q (q (w 0x31724f6c4f11b35 0x5743194be58bb6 0x273e1e389ce8c67 0x21f25a4c15d1691) (w 0xaac6f5487d8556 0x98e0ae826297e3 0x34da3fac5dd0fe9 0x11e46984c1b82ba)) (q (w 0xa8e1518a6098bb 0x2d42530c5d714e1 0x11f46ec4a7182ba 0x325e11b8cfc96a3) (w 0x303a53dc15d14f5 0x5746544c0f82ba 0xba616982e89953 0xf7a23ac4751b81))) (q (q (w 0x178c55d43df88fa 0x2aee0ae8d0a88fb 0x11da40cc2a51031 0xaac6bb44778bba) (w 0x11ee23d8c60996b 0x2b92567c15d159d 0x11e45ef430d861a 0xa8e2ef82a288f3)) (q (w 0x29822efc5d5147d 0xaac5a8447388e6 0x29862ec8da2947f 0x2902572c2d318b1) (w 0x2a2c16282c90516 0x8a4520ca8b183e 0x1f5472d87c696a3 0x19f43f78de297bf)))) (q (q (q (w 0x307e1d087048cfb 0x1f543d48cd71311 0xa2c3fc4c598e3e 0x1fe616282c9150e) (w 0x2d441148c6182ea 0x2aba66bc2290b66 0x377c33e8cfd8412 0x12ac23f8c8b1a46)) (q (w 0x32c5b782c68cfb 0x8cc054828f0102 0x19f45b7c235045a 0x8dc1198b5102ea) (w 0x8a42dc8cd7046a 0x8a42d982290b6e 0x57440042298116 0x25456388228cfb))) (q (q (w 0x2d460b1814e958f 0x1cda66bc84f01cd 0x255c3ff8d078136 0x14743de4d0b8df6) (w 0x165c1e185c49a63 0x8843f7888508ba 0x270c37189f119f6 0x8862ba815d04fe)) (q (w 0xf842cb84af0ab9 0x1b5c33186b10fde 0x1bf21e1c3a10da2 0x2fe438b445d8452) (w 0x2fe616f876c895f 0x12742828179096d 0x32662238c9882f3 0x1a3c34d81790bf5)))))))) (q (q (q (q (q (q (q (w 0x5e628e8be50d4e 0x11e2084c0810211 0x32ac3d94479893a 0x1b140bc88850e6e) (w 0x1a6e2ba87f709a2 0x1ed422a83c30c75 0x1bfc2ba869b0e72 0x5e626881788787)) (q (w 0x1c6c38f869b8e3a 0x1b3a1e1c3c30806 0x1ecc55c85c106ee 0x13444198be50a86) (w 0x115454e45c18cc6 0x170439a87c50f62 0x1b14365888511c2 0x17062ba859b0d86))) (q (q (w 0x1704201869b0e35 0xe8422a84fc8b83 0x1f3439c87b518b2 0xf0e2ba83c30b82) (w 0x25427ec1bd04dd 0x19bc35884390ac6 0x28c41bb85410d4e 0xb5c1d0851d093a)) (q (w 0x1ee467487cb0fa2 0x6e40b183c30faa 0x83c4d482c7032e 0x11742dc8b6f1892) (w 0x16dc0ba8c610466 0x3184116823317e6 0x131a1e1c6f90e0a 0x2dbc62484f90412)))) (q (q (q (w 0x16dc25587f90466 0x5d403c85b90786 0xe5c4ba43c388ba 0x1dc234dc9a90b83) (w 0x574368870f19f2 0x1e9a367ccfb0c76 0x1fe63d287a902f2 0xb245438b651531)) (q (w 0x1dda419c1750786 0x9fc5384a9992de 0x33ec61589c29573 0x1bcc163815d04e2) (w 0x359c3614b6f832e 0x16ea5f9c77918b2 0x2ec0694c2b8786 0xcbc1b3808118b3))) (q (q (w 0x6e40b18c618a32 0x242c0b28c609957 0xe5c4338cab058e 0x1e44d48c4912ea) (w 0x29c63c4c618466 0x6e40b580cb1957 0x31840408afb058e 0xf0c22e80791856)) (q (w 0x8b411981750952 0x5e43bb4c2b9066 0x315c4b741798eea 0x23841f884030e3a) (w 0x5e40ae8d290ff6 0x354c5b787f90aea 0x1dba0bcc17517e6 0x57436387f998d6))))) (q (q (q (q (w 0x16d40bc46c799f6 0xf0c22e80791856 0x24320bcc833041e 0x1f4c201815d1702) (w 0x1c843d587d70ef6 0x1e4419820f02f2 0x8cc67e41798786 0x20ce2558175155a)) (q (w 0x1acc62480490b81 0x8b44d480d30196 0x1c222e0c2c702d6 0x12be2018c6b095e) (w 0x271243dc57510f6 0x33a43be83a102ba 0xb6443d8b6f8f72 0x312427c82090996))) (q (q (w 0x16d4119820f014e 0x13e60438009012a 0x19cc2fc86d114f5 0x206c30485fb0e5e) (w 0x1e84004815d014e 0x1e42e084f90ede 0x6e441985b5010e 0x5e45568233058e)) (q (w 0x13e60ba845d0786 0x1dc433784551159 0x166c0ae86c30e52 0x12ba2e0c5751386) (w 0x17062e084af8aea 0x13e243dc45519f5 0xa5c62444f98102 0x189402480e70d36)))) (q (q (q (w 0x22b6116823301a6 0x2dba5f9c15d14b1 0x17063a180950b82 0x21ee397815d10f5) (w 0x1eb43b787a115f6 0x13e445685c104e2 0x8cc107808700f2 0x16d40ba8aad045a)) (q (w 0x11741e181791066 0x1b4413f844289f3 0x1fec39d84db09ba 0x5743a1890d0bf6) (w 0x1f5c3bd87d30806 0x13e43db87210f56 0x8cc11688330b6a 0x5e40438aad041e))) (q (q (w 0x5e60ba80790786 0xf0e3b884550e51 0x1df41d08bf316d1 0x28ba221c7b919d2) (w 0x13e616282c7045a 0x335a2e0c179109e 0x2a4a3a1c2c902d2 0xbfc1a18793074a)) (q (w 0x2c341f183e5003a 0x199c00485970b8a 0x1b8c1dd86c30da2 0x124c0ae84310bf6) (w 0x20436784470786 0x1b3e62484af0aea 0x1b3a221c4430e79 0x1e82367c44304e2)))))) (q (q (q (q (q (w 0x1b3c3d6876f10f6 0x2e3c6248975071e 0x21c13880790e86 0x11740bc8a410b82) (w 0x5741e146cf8e0a 0x15d425786c70ff6 0x2434267854c895f 0x22dc25784428a9b)) (q (w 0x1b1a3a1c27101ce 0x1e8457d872f08aa 0x1b1e13887430f5a 0x100c0ae81710a99) (w 0x1eac3eb877b01ce 0x8b415f86c70e42 0x290403c884f041e 0x153636785c102f2))) (q (q (w 0x25d418985b513b9 0x11122e0c497092a 0x124c01986c7878e 0xe4c05b846101a6) (w 0xcc22246cf8012 0xf1c00480b701a6 0x1702218c4930862 0x20403c80870d9e)) (q (w 0x5e622e81790a9a 0x11762338d6d0925 0x125a2a6c4550dd9 0x108c55945c193b6) (w 0x49464b44238926 0x5d454346cf81c6 0x8dc16486cf0e87 0x27b42d2483382f2)))) (q (q (q (w 0x21ee11b81e903ea 0x21ec64b84e503b5 0xb2456186cf1066 0x5d40bc8237162a) (w 0x2c3416f87b082f3 0x8cc162483387ca 0x3e419c8610915b 0x1474099896f0a0e)) (q (w 0x2d2c4ba40f982ba 0x15ec07c4611892e 0x1fec26e84d109b6 0x25442fd86a7121a) (w 0x3e62e8886b13e2 0xfc424b83770bbd 0x265c69e49ed81f2 0x2ef44f687cb0a3a))) (q (q (w 0x25442fd86a70266 0x100c724499793e2 0x1f4438e87c513db 0x14745f24997932e) (w 0x265c3d687a50f4e 0x30624cbc5fb0d4e 0x147469e8831105e 0x17ec36886a7105f)) (q (w 0x1c1c25689f112a2 0x1c0c0fc89970e02 0x26d42d789978de6 0x65c2aa823902a6) (w 0x83c11a85b30dfa 0x5e445682c7058a 0x26a43084a938452 0x22b427c8a928c23))))) (q (q (q (q (w 0x1de44ab87cc89f3 0x46c7278a18915b 0x5e427c85b304e2 0x13e40ba82bf150e) (w 0x28642d781789433 0xb2460886f29433 0x3e2549c4f91432 0x265c3e187bd0e2a)) (q (w 0x1554114815d03f2 0x8cc11c8153041e 0x8d40bc8c111526 0x3e627c8a190592) (w 0x1f3470b8ac704c1 0x27c4429827101f2 0x2a4c0ae85d110d6 0x13e450c82c91822))) (q (q (w 0x1c044f6882e81f3 0x1b4435386f90dd6 0x5744f889510bf6 0x27b622f8340932f) (w 0x15540cd89970e0d 0x5e41648235041e 0x243408b81ca932f 0x54c201857d00b2)) (q (w 0x39c38f898904c2 0x1f543d48e17115a 0x1b0c42980f9132e 0x2a4c0ae85fb13e2) (w 0x267c138855503f2 0x304411a8233041e 0x5e427c8a190592 0x1c543f2890c81f3)))) (q (q (q (w 0x5e42d780f8915b 0x37c22f832281f3 0x5e42d986f2932f 0x182468b8b4c9433) (w 0xb240cb815d04e2 0x28640bc85af09f2 0x213c63b82389527 0x13e454982bf01f2)) (q (w 0x22dc5ca87328473 0x2ab63de80e70f5e 0x1bec4d983df1bc1 0x174432c813314e2) (w 0x100c38e43df82ba 0x111c1ef86598f4e 0x133c48683f10926 0x39c45b88451c26))) (q (q (w 0x139c4ba8377071e 0x214c11c85b1155a 0x16cc138822913e2 0x5e407c85af109e) (w 0x8b41078a1902ba 0x3e627c8a93046a 0x5e639a809b0f61 0x1fda11cc1ad0ddd)) (q (w 0x41455743df922a 0x1efc3f687ba89f3 0x322c4da8e5d0f82 0x1dbc1fd8772922b) (w 0x24344e18b809367 0x1e94201871a9433 0x201e61288069527 0x2ab63848cd30e41))))))) (q (q (q (q (q (q (w 0x100c397827f1c71 0xddc2488447155a 0x17ec35386d10a86 0x2d2e1f8815d09a2) (w 0x1c6439982210ee5 0x26d472e87c10f7e 0xf7a5b7cc8b16be 0x1dd428e8c6b0aea)) (q (w 0x1ddc3b7877b0ef2 0x2e066c686ee87bf 0x1dca5f2c8a10ddd 0x1c2211fc15d047e) (w 0x2fce635840304fe 0x2fcc397827f0edd 0x2d7c4e082c497e7 0x3e43778c89035a))) (q (q (w 0xb145b787069823 0xb125b7c1ad1382 0x6b407388b9045a 0x1e45b74c198352) (w 0x38ac4b44b6f9832 0x1b4450c87c30fa2 0x1f5a4b4c5fb15e6 0x25a42da89150886)) (q (w 0x322c11f82710aae 0x83c11a816510d2 0x267c16382c9053e 0x187c162423f96de) (w 0x6a40d6823f1382 0x1bbc608823f196e 0x111c31d423f81f2 0xfc45a584930fa6)))) (q (q (q (w 0x2384541863a8aaf 0x1fdc36286cb110a 0x1dd4635857509a2 0x5743b7877b0ef2) (w 0x26c4040843090d3 0x18ec53d84470f6a 0x201c3e987390ef2 0x27c436888531152)) (q (w 0x65c13888690bf6 0x30644e082c5010e 0x304411f80f90dde 0x1cd411087748863) (w 0x10c43e487c70e36 0x304407c86ef1832 0x155c6358e388443 0x1b541f88493088e))) (q (q (w 0x8fc43482211526 0x27041628271032e 0x3e460886ef1832 0x27041628afb0e0e) (w 0x88607c86ef035a 0xb9416e845f0c99 0xf9431d839f074a 0x1b14331888507c6)) (q (w 0x15d400e87f70d86 0x1dec3bc87290012 0x12c66f42dd8ede 0x5744038702873f) (w 0xa9c04942dd85ba 0xb7437f4093892e 0x1cc03e809307e2 0x6a40d6829f03e6))))) (q (q (q (q (w 0x386c11a82c504e2 0x1bbc60c81ad047e 0x8d416280f91822 0x12ba110c7070442) (w 0x1dbc3bd83df0b6a 0x286457942a782ba 0x31ac2018aac85bb 0x124c22386d51c72)) (q (w 0x9c415382dd07e2 0x26c463886ae854f 0x2f8c22389a9092a 0x17ec36885b50fa2) (w 0x1f543be815d0886 0xa5c15387d70f5a 0x3044377823f13ee 0xb1c138899f01f2))) (q (q (w 0x8841648235041e 0x414665818e847f 0xb24119823f09f2 0x88607c86ef0442) (w 0x213c37781b11ab9 0xb1c65e86ee847f 0x3e4110823f0366 0x239440086fc8443)) (q (w 0x16cc64589b50b62 0x32645f1423f8442 0x19641f88bf31026 0x26d2153ce4909a2) (w 0x187a1efc2210b66 0xb2416281ad0352 0x39c0a980de8863 0x137426d88011a82)))) (q (q (q (w 0x35ac2ce88ad0afa 0x10c4107822d0466 0x110e64585fb0d86 0x1f0c36085b10f71) (w 0x3e4377823f0886 0x8fe64583df0442 0x1efc36085b10f69 0x322c1ef8221047e)) (q (w 0x1f0c10788ac847f 0x147429f81970592 0x17ec35387bd0fca 0x392466e8c088887) (w 0x10c4107822d0466 0x348c3838c8b055a 0x16bc07c86ef0886 0x1c0c11f83df0442))) (q (q (w 0xed42f489ce847f 0x15c406980b7006e 0x7d40e78bf50012 0x6a414f8081010e) (w 0x16bc25382c9058a 0x88407c85b30dde 0x54c4cb429f847e 0x1cd45b380e70682)) (q (w 0x136c2be857b0eea 0x16742cd8e4909ba 0xa7c107822d0466 0x16cc2fd86d10d86) (w 0x33a2221c3df0442 0x1cf428e83410b62 0x2a4a257c77d0fa2 0xa7c221820f054e)))))) (q (q (q (q (q (w 0x17ec36885af095e 0x8fc11085b307be 0x8cc4e08c08847f 0x8fc153c431045a) (w 0x27b211fc0f90dde 0x15ec0a988f90a42 0x2624073859d0afa 0xa7c107822d0466)) (q (w 0x17ec36886c30e72 0x1f343bc87c707be 0x100c11085b30b5e 0x8fc3d487d50e3e) (w 0xa7e14b887e847f 0x3e437782a7047d 0xb1c12a8bec847f 0x27f2153cc19020a))) (q (q (w 0x16c41da8b7905a6 0x7cc039807d0ae2 0x6b416281f5039e 0x6a407382350592) (w 0x8fc11a82c9035a 0x1bbc2d782a7094e 0x1ce11080f90b66 0x228449e8c7711f5)) (q (w 0x2cac46c407d8362 0x1f4116823301ce 0x47c5bd407d8362 0x8fe36f88fb046b) (w 0x6c411f88b700f9 0x16bc07c85b30dde 0x1dca03ec22100e6 0x1aca110c77d0fe6)))) (q (q (q (w 0x1bbc0d8810504aa 0x22c03980f900fa 0x1f64be849280e7 0x217a07cc4d310bd) (w 0x171455583c50af2 0x2d32153c27f0682 0x67c29e43df8266 0x67e26885990a86)) (q (w 0x253a218c3ad1401 0x31bc377444381c6 0x2edc08f8808895f 0x5a4534411f9602) (w 0x8cc0d68d8c8aaf 0x18ee24e87008c3f 0x334a331c22d171d 0x139c16b476f88aa))) (q (q (w 0x1eb62da846108c6 0x9723ebc2330885 0x1efa3f9c2710252 0x201e3ea87a907f6) (w 0xb22404c9b30ef9 0x2fd46664869835a 0x21d643a80d290ff 0x2f02456c0fb04a9)) (q (w 0x1fac361872109a2 0xb742fd840f0fce 0x24561c08a4c91b3 0x253e23f8c8b1c8d) (w 0x253a3f6c7ed0f19 0x1e2a4a7c0731826 0x30d23f6c7870fda 0x2040048969808e))))) (q (q (q (q (w 0x15d43fb494f929e 0x1b0c38f871b0e42 0x253e4a789b48fef 0x23642fd82270fed) (w 0x253c3f6847f1916 0x1fb6039847f1916 0x1fde3b580db0e1d 0x1dc246cc5b30fd9)) (q (w 0x1344110844d0b62 0x1de43ba870f044e 0x1cc23f815d0ed6 0x20042d88da88443) (w 0x322c3f688d90442 0x12436e422188fe 0xf941bb8da68dbb 0x308401b80d7090e))) (q (q (w 0x19ac36e8ccd01a6 0x322c2fd881b0cf2 0x189437c85b108fe 0x1fb42d987f702ba) (w 0x239a06bc0730442 0x644628837102da 0x8860a4832f0096 0x35e03c808b01ad)) (q (w 0x35045278b730fd1 0x1e0236ec80108ae 0x1baa3f6c3fb00fe 0x1e437547f7844e) (w 0x253e37a80db11b3 0x1dfa4cbce050f05 0x10f63c48783087a 0x2d5206bc0d70e0d)))) (q (q (q (w 0x220c3a246578cae 0x11fc47187470912 0xa9472988008e8b 0x20723a2c88d0e8a) (w 0xddc39683e10092 0x206c69286e70cd6 0x1cbc39d82a507f6 0x1bec22787250e6a)) (q (w 0xf8630685b30e8a 0x27d21ecc3d90199 0x252c62647259806 0x51402388d5015e) (w 0xf8403c8c8b0e4a 0x11fc06b80730dea 0x1c9616f879c87c3 0xf8604583e10df5))) (q (q (w 0x1c4239dc039161d 0x363a3a2c40f0fda 0xf8431247ed8742 0x89426b86dc87c3) (w 0x15d44e186470b2e 0x17ec31f86e30fde 0xf9439287c8903b 0xbf41d14725961a)) (q (w 0x1f241f283e305ca 0x3494335844b161a 0xfec00e881b1002 0xf844da808b0df2) (w 0x1be41fd86c085fb 0xf8404580730e82 0x64c47f89329107 0x15cc2b881cf0416)))))))))) (q (q (q (q (q (q (w 0x285c11382a90736 0x1e437c88090e1e 0x1c23f808b008e 0x1fc40442a98ed6) (w 0x113415486c11a42 0xaa6253847f00e6 0x238e1fd815d0d81 0x238c499c08b0df1)) (q (w 0xf8406b88830552 0xaa617e85af05fa 0x189217ec1af1159 0xabc5f442a98552) (w 0xb441a4897a855f 0x26221f0ca4b06da 0x3ec0c74883844e 0x14b45cc48ad835e))) (q (q (w 0xaa615486fa91c7 0x191c67d840b1b15 0x18fc13c881d156e 0x1eaa4bdc15d0bf6) (w 0x20761f187a5103a 0x153a2c9c5931845 0x153e2cb85c5099e 0x14124e0c5b90551)) (q (w 0x4cc1bb84cf1262 0x1e244018597093a 0x1b0c4a885b50e8a 0x1e346b3857513e2) (w 0x1d0437787870ed6 0x25ee4bd87209263 0x11141cd808b1039 0x111c40d866b0dde)))) (q (q (q (w 0xbec36e481d9002 0x133c48687e1044a 0xddc40e8647163a 0x18fc06b89311006) (w 0x1bbc15485b50bf6 0x1b7603989c10e82 0x1fc712897b0fcd 0x1b741fd840f0df2)) (q (w 0x11fc03986ef1262 0x1b764e082a901ae 0xe6c2678b1d0889 0x111c1bb8ae70b2e) (w 0x2004401849d0d86 0x1e1c2da87890bf6 0x1d142ba876b02ba 0xabc41f47418f1a))) (q (q (w 0x2e145fc42af8aea 0x1be42678bdb096a 0xe6c222808b163a 0xddc34786b10aba) (w 0x89c2cd87f50d86 0x127422380790e1e 0x1dec3bb8575055e 0x16d43a0815d0eea)) (q (w 0x115c28d8d46855f 0x89426783030a96 0x1b442ba89c30b2e 0x15762fd86c306ee) (w 0x32c431e836d0b25 0x15442a9854f02a6 0xae40cb8225047e 0x15743bd8279156e))))) (q (q (q (q (w 0xddc40086d10c7e 0x8fe2fd86c31006 0x115c283812f0bdd 0x15d417d877b0f9e) (w 0x165c3f082250b7a 0xc5458e84cf121a 0x25441bb8647047e 0x2004401863f0d86)) (q (w 0x16d43a085fb13e2 0xaa44e086dd055e 0x24ca11fc07301ae 0x1dfa11fc23f07f6) (w 0x16c411f42af97ee 0x36f437d423f8552 0x17ec33c808b0df2 0x8fc42b823f181e))) (q (q (w 0x8fa154c23f00c2 0x8fc05982a910e6 0xbc2f440b38552 0xd9c198423f806e) (w 0xd9e06d86ea8553 0x2ce0598073129d 0x1c1a2a7cdf10de9 0xe94701455d8166)) (q (w 0x191e4af86448b27 0x2602347c9630df1 0x14449746dd864a 0x9e456740518206) (w 0x1d06045868e8207 0xfac3a2c87106d9 0x1d123bdc6450826 0x1d1632283ad07da)))) (q (q (q (w 0x17d626882270be9 0x16123fac89913bd 0x172c2fa4585839e 0x160450545f58b9e) (w 0x24024892c903b 0x26b404580870102 0xc341cb48578116 0x22c42b868e90e7)) (q (w 0x1db422a834090af 0x1912496c7930e5a 0x12543224931892e 0x1104173836c9267) (w 0x1914230846310ae 0x2c6a173c68f1266 0xb9c4d6494f8092 0x25ee0d0853e85cf))) (q (q (w 0x24b2173c08b05cd 0x22c4d6492d9be6 0x202c1b488749383 0xe3c04382d70842) (w 0x27041c3838b10ae 0x191417385b50956 0x215e50e8d5a9017 0x1a04322880b0925)) (q (w 0xb9c4e083870716 0x16c4045868f0c8a 0x83c55d42e78e82 0x1c342fa87608d03) (w 0x25f22fac2e70eca 0x2194322470d864e 0x267406486448e83 0x1244322480b9266)))))) (q (q (q (q (q (w 0x202e32289871016 0x2672432c9870921 0x1c4a405c9ad1016 0x35437648758806) (w 0x125c58b877a9267 0x191424a880b0c8a 0xc19a468f8d1e 0x19144c384948ef7)) (q (w 0x105c24b468f8d1e 0x1be4405c68f0c8a 0x349c43c49c192c6 0x1d4e17387690ea6) (w 0x2f8a405c80b1359 0x11041b64879850a 0x163441682c4939f 0x24c418489ce8b1b))) (q (q (w 0x125440589c10d1e 0x20d42b8468f8c8a 0x202e2c083ad0b4e 0x1d8c39386870ea9) (w 0x20b62728ad28d0f 0x1ca43bb88790ef1 0x21e608d8c7c906b 0x24c668a84e5098e)) (q (w 0x106452a83ad0d79 0x28dc4c18744875b 0x1a3c322848f0716 0x15c414289488d7b) (w 0xf241ea89330dda 0xb9c378887116e2 0x129c34786450716 0xf542b847458d7a)))) (q (q (q (w 0x75c16b89498792 0x129c3a286f50b66 0xe1c17380830d7a 0x267434786450716) (w 0x34c52885ba8d7b 0x20c1e483ef06d2 0x123c04486bd10e2 0x1af64ce868f0c8a)) (q (w 0x1af635e807b0dd5 0x1f23a2c4930c89 0x19144ce868f070e 0x1af64b186f90d7a) (w 0x282a4c1c86f01a5 0x10641e483d5146e 0x27060a2881e87ab 0xdd24e7c9ab011d))) (q (q (w 0xc1c1f749df866a 0x19142478987087e 0x2f0c2e249ed8d1e 0x15d42cd86c5110a) (w 0x304383851d0b96 0x29bc4b749f585ce 0x221447085c513ef 0xddc2e586c50d96)) (q (w 0x25ba362c51d0d1e 0xb140cb82710d52 0x1b142cd820f0592 0x1a3c1bb85cb0a3a) (w 0x20c48984448d53 0x1d14209880f07d2 0x1af4347864513da 0xb1c129890a8d8b))))) (q (q (w 0x1d0434746cb8592 0x1d1636289ac8e83 0x191435e846110c2 0x1c7a230c68f0696) (w 0x1de44ed83dd043a 0x16c42dc86470fa6 0x19141c78765070e 0x1ea435e82e70d1e)) (q (w 0x1d141c787d50d8a 0x1dda323c6450d1e 0x191c38289f507ba 0x203e10c86c50df2) (w 0x124c3478d630e89 0x16c440784610c8a 0x124c1f886bd0b72 0x407c4610c8a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(9,8523413693231168536719),(17,55497418992198156086805039802011418694),(21,8117486230121823314068),(40,70729798237272470224715911),(46,916177787583101432530488442964),(55,8154433764214355206280),(57,1116998822741934174),(62,123709823836364),(66,118209782038662),(70,14429905034),(73,68010047175517434285293702),(78,1824007880823758854),(87,6899906541816393212043),(89,614087779472288341232139903070),(95,386576056749472643801173466243810168381466),(96,1116992773347090489),(97,8301989710653403234502),(100,1013431426891849943),(101,56826155056903920744022156),(107,614090803521052000414520320094),(111,222104838832168),(118,31131758528153741401669642),(122,111829918476942290041921591),(124,279806186981668449480836743208),(128,1040455771018895529),(129,11585037199187814793263),(132,127005942538378),(143,74962330121229603585056975),(145,1013428676367556761),(156,32038452888361113923944458),(157,32038674276311596202786826),(165,102266259734699),(170,32038452901873012317683722),(174,516155),(183,8117486213078185050250),(185,8707655931444491026493),(188,8486484144393913065499),(198,579413066993516285054074077322),(207,62481180045574414073723712733635346479),(211,4132304886632685076520),(229,34456378341592113233592338),(235,869296994879168658),(236,56826413423925238221193362),(237,599232499111769452597506064552),(239,6368958884011645846577117779017768),(241,29319808793399880902377504),(272,8855495627750747005067),(276,7121267441558950232111),(279,7933036814229268979851),(282,70730757467960454830981289),(284,106114751733806),(287,8486466158036507517062),(293,1121523315305160857),(295,1116998273120780440),(297,1116994424628682904),(298,96768768655499),(302,1414163272303001642),(303,1414163272303001626),(304,1414163272302936090),(305,4722789853673566847002),(317,1414162722278776874),(324,1711499806977523772),(333,105565801365660),(334,616566985831122729758635704488),(335,106114617548957),(336,72543814295621553272455320),(337,4464535439940503601184),(339,4237634337858100592877346213997377552313024541),(340,8043721780623295242378),(343,8486466157489234174016),(357,106115489931431),(358,8855401009271242760281),(359,34457559077345613054541851),(366,41210976806737212578782457340136767544),(371,1499231),(372,123708951306375),(373,8929264583050610270409),(375,118211460325511),(379,4908912642396202648349303235002568),(382,1085468127255666827),(389,8597218685024632193230),(390,136905439715529),(400,32039633624114613744893962),(401,222656742391880),(405,8302021236950171861131),(406,986402681496125579),(409,130305953980587),(415,7707632597100673135379230344486984),(416,14020102016151365050397),(425,121507578749066),(428,113255134060559),(435,83569393803297),(445,1657386792259280973),(454,1121528814205788361),(457,132506252378321),(463,8671005660219421614219),(465,27506272503542194532073478),(468,222108463186019),(469,15053056621789152174098),(470,616567590700005037278085365960),(471,1094495120404390089),(481,981886983817895994),(490,616566683415326501548989210824),(492,74054823978158554413744268),(494,36574249222369283047620663),(495,1072111691360831840131811246127),(496,614091105900292572028834799814),(529,132506252443801),(534,136903761952921),(536,73450730016758360065032392),(542,7018293144695921616952871096942618),(545,8929061902373466005673),(555,224306882388040),(558,1013427026764472460),(560,15705284703),(566,123160135155868),(567,12550848575),(569,522470889196339260),(570,106394622413779844435992608),(571,12987052816778052313120),(572,34760565381073157921366066),(573,12765628834750780792858),(574,7708107967586952826349834320986172),(599,869293695404580910),(604,108202698242195238399959087),(607,114856808282388700995469372),(620,13208413748962376736809),(624,36271648864101102483046444),(625,7261399777570449922909246547361830),(627,1085496168560730313),(636,74962256293718160435437736),(638,846779545692618803),(639,63145347830451359732031829871780257818),(648,1008911881324986431),(660,8634085150470546735193),(663,9187564032779745624237),(678,10469744731),(679,105563586043937),(683,8855288437976618877084),(686,74961887142613322904117342),(692,1085495066498629805),(706,8966135550450710536373),(707,1121531011081502901),(710,1117027412595081409),(712,7708226811946639649682388093968432),(713,34759827421229969580310534),(714,911162559004888571988586995760),(726,9187577554574884929689),(736,123709018439833),(744,233105055793214),(751,4169446097500903030832),(754,113643491624268673533354039),(755,213856219643910),(756,8486466158039661658246),(757,222652312666118),(758,213308745809960),(759,224853617901608),(760,91277847263391892178780174),(761,3449143),(762,39881505204126661525352363490831368224),(763,38689205319407381120532512),(764,3547451),(765,227057741840446),(766,3186971),(767,3350811),(768,3514653),(770,38689906295681632461873181),(771,218256548134952),(772,237503102304318),(773,3187043),(774,11745312907),(775,50180425800181033961131493015947657256),(776,614088989948012807706455433368),(777,103916399558813),(778,41377110001477604666076760561070604320),(781,38689094494803009225408526),(782,3547439),(783,1040437629077020841),(784,11437526296992653131814),(785,3383607),(786,12282052742),(787,3121473),(788,1544768760807088178),(789,3547447),(790,36269877760486248263516184),(791,3350841),(792,3383611),(793,32340979549718945017839630),(796,2842939),(797,128650578813027),(798,136355079839911),(801,299616249371295672151908483104),(802,1835103),(803,136355146235999),(804,3547457),(805,4722789855323237048370),(806,3099395317538511470598),(807,297140974715045566830726447156),(808,224306009833544),(809,9187564044322335940742),(810,3383631),(811,12802522322347705884742),(812,8634040080387332194393),(813,3514703),(815,3187027),(816,109411771653779054783848495),(817,106115154485405),(818,4243165518152533098566),(819,3449175),(821,3514711),(822,1544768760739938342),(823,3383643),(824,284754017687187866719888007194),(825,3514715),(827,1441187618846343216),(830,38689205319407381657378848),(832,1396217597028425783),(833,3285347),(835,777497073694674804761036185626),(836,111228887008355488753393767),(839,1704031),(840,3449191),(841,3481959),(842,33853797224871843798024232),(843,36271648864107700828045352),(845,74962256266689967145156760),(846,32644945066125572801159182),(847,3481963),(848,1540279456911450119),(849,33853944816845430664527916),(850,64685206127272410331078795),(852,58335135430951381754437720),(853,13355924648408021327914),(854,1085496168627699853),(855,103915594293390),(856,3383667),(857,1499274),(858,3449203),(862,15705260127),(864,436899197540089888),(866,15705235551),(867,8117553800061904306330),(868,1040449725315760270),(869,74960522097089058780184728),(870,1824024375511933004),(871,9187568525932334817449),(873,38689611147777001522683933),(874,209465555796030),(878,9187491979034602627275),(879,1085496168627437740),(880,4722888959806357078078),(881,230906032537662),(882,103915929821352),(883,316947410474810426097557692478),(884,100949254004974105169363023),(901,864786796167815192),(902,8670983143871089336523),(906,1008923974476701785),(914,846824135369716860208856891479),(925,114363102224523),(927,132506252288153),(928,121510733406303),(929,1080970025790406703),(930,15705161823),(933,1080949679992610877),(937,5030607086716386339757133794770976),(941,9150548930945954291766),(951,14020070494802197045277),(957,1053962173263995015),(982,1085494518890602715),(1003,8929093428670369226921),(1004,105564794134577),(1005,100949475365906288218857546),(1006,14832836817),(1007,113813011112078),(1008,74962293200719307437859016),(1009,2941231),(1010,9150621011627119288416),(1011,9150621011629736509529),(1012,38689094508322055652769824),(1013,9150666047626010296409),(1014,111829881547431942942285874),(1015,3449209),(1016,54101644302786668746031130),(1017,1414234198319259698),(1018,7121253956603356496011),(1019,83571004416057),(1020,9150548933144977547322),(1021,38690090862203211029659704),(1022,4685796227187843842207020829048887),(1023,4722789854223926706202),(1024,38689205319407381657403424),(1025,38689205319405182097276960),(1026,316947410622438425180156444710),(1027,9150666047630171045977),(1028,9150593984536695742522),(1029,5050921698480637400433887798542482),(1030,134704336044232),(1031,9150638969399571652663),(1032,977397681265098894),(1033,4169446102999400841278),(1034,1058448728514674830),(1035,91277699689437103546294314),(1036,11806425149669892284448),(1037,235304079048766),(1038,616567590663134072626495529160),(1039,8486322025257252274310),(1040,102266795728959),(1041,11142315338119512449038),(1042,113812808974422),(1043,1414180314733232157),(1044,1085481323408703627),(1045,102266997989522),(1046,75264524642109967430238414),(1047,517290349550164463064450039035320150122540),(1048,13577348635934796931113),(1049,846820508149126330986011484239),(1050,940906974039979868468659363898),(1051,2398342468351354470426),(1052,1044962122311065775),(1053,106115288629401),(1054,123709018415257),(1055,2596448045517117281951610592264224),(1056,132506252411087),(1057,13892968602),(1058,132506721984685),(1059,819733752497750062),(1060,96718788228420168709439520),(1061,3514721),(1062,184176788357182),(1063,132504104657065),(1064,132506252411081),(1065,3416379),(1066,1085473625753395357),(1067,8929264587446643253417),(1068,10537361542),(1069,869296995013394588),(1070,1121530461929537689),(1071,3099395317540793450536),(1073,1040449725382910154),(1074,1013430327178821832),(1075,131957301846209),(1076,106115221545129),(1077,3481903),(1078,8264798949191549976654),(1079,113809252540550),(1080,123709286916303),(1081,9187568551772603138252),(1082,7600743172038122463310),(1083,2629943),(1084,1121528814071259303),(1085,75264524470952838343073969),(1086,38689426680315922522431502),(1087,96217804718219),(1088,9150593984536427307062),(1089,113643749955257344492838937),(1090,3416445),(1091,1121530462063755417),(1092,1121530459983323305),(1093,67707852753721205614714937),(1094,13892796555),(1095,13893066891),(1096,136902151110825),(1097,113811266068650),(1098,213310893555784),(1099,1085473625149374617),(1100,106114953126063),(1101,842267148361449518),(1102,12550627462),(1103,864771402401169472),(1104,1085473625686343855),(1105,1035925232752582790),(1106,4243021385370123419674),(1107,986402131471908998),(1108,3416411),(1109,16644571265),(1110,1085468127255675049),(1111,136351321169966),(1112,9187528005075795230806),(1113,16644833409),(1114,123708951339183),(1115,132504104575133),(1116,8523265060698026549423),(1117,123708951339206),(1118,1040432130981970062),(1119,299616552525281457370682630206),(1120,8486484121853924925523),(1121,8929260079443331440723),(1122,3468280653921256734749),(1123,842269348726947979),(1124,8929206021953145167936),(1125,864793938631483456),(1126,1053928081825734717),(1127,8892344067255361183910),(1128,1058451471387484224),(1129,8634085096041432768608),(1130,102816149790859),(1131,932347939015483531),(1132,1499160),(1133,134702658117778),(1134,869295345141883022),(1135,132505715417264),(1136,3481969),(1137,9150670557278186627245),(1138,123159933321309),(1139,131957301846188),(1140,131956429463761),(1141,299615645609533294567945273400),(1142,14698111129),(1143,8855446083207043825806),(1144,127007553347719),(1145,1418704259151396924),(1146,70730204160228680669446282),(1147,8892384587557446713513),(1148,36573880323514957748928556),(1149,74962293200719305290121384),(1150,864792845160399020),(1151,1085463729074913426),(1152,113809252540554),(1153,8486484158686758821927),(1154,7084387452663326171179),(1155,5050894460773731803735195015110694),(1156,13892731023),(1157,851282596570955932),(1158,38690090808160015501213752),(1159,14429536390),(1160,1761418),(1162,100949475365906288218857486),(1163,14429937819),(1164,1761343),(1165,101716906614955),(1166,1085473625417834557),(1167,1918659564040838266886),(1168,32340684347767820887670790),(1169,13872496542762679066649),(1170,3416435),(1171,106115020071059),(1172,114363101986951),(1173,1666398390298755122),(1174,7707909931336695899347639442866254),(1175,8633913992245169733770),(1176,75264524655623515695136942),(1177,85766269313049),(1178,1747432393037717551),(1179,1116976274834137143),(1180,1085495066498597032),(1181,13892821131),(1182,8892199940523017183388),(1183,9150639005139001606187),(1184,132505379938511),(1185,13208332681418425950255),(1186,3121467),(1187,1400971),(1188,1094498969097773234),(1189,96218677321870),(1190,11585073225236054728730),(1191,129206576603275),(1192,3416427),(1193,10268786822),(1194,1253514),(1195,38689574254271261716135983),(1196,614085966194320428728758779936),(1197,108208048306936699987705926),(1198,13892706350),(1199,123709756735695),(1200,1085491220020134095),(1201,14630510679),(1202,131945757810735),(1203,131953072807985),(1204,12550791307),(1205,16309338339),(1206,1116998270905163831),(1207,1657386792460615728),(1208,1013431426891849928),(1209,864776894657568827),(1210,9150598488137800417432),(1211,114363102478511),(1212,1080969475833340072),(1213,111225898279994892218802223),(1214,123709622509772),(1215,1085497267669557424),(1216,136904298930380),(1217,113809789436038),(1218,1121529363693240532),(1219,123709890977992),(1220,113643749955257344492765209),(1221,8634112159971199967296),(1222,9187577558973267247304),(1223,1121515066820534441),(1224,75264487681049131083939979),(1225,129204361674891),(1226,1914089222441615402),(1227,8043645193034236928064),(1228,113813011087535),(1229,1085491219147604166),(1230,14631419999),(1231,12953493680),(1232,131954348826798),(1233,17833685210871661313736710),(1234,9150454358654328406168),(1235,15101264077),(1236,1117016417008984216),(1237,1204366),(1239,12953518253),(1240,15101296841),(1241,8265105217604838694970),(1242,1523775),(1243,14564311239),(1244,792729753094414482),(1245,1121515066015031413),(1246,28714386540302495658541081),(1247,133056142303399),(1248,69520134529876093897367686),(1249,4464630031477811691576),(1250,38689094629935189986885658),(1251,38689574245281106435366974),(1252,436899197137535038),(1253,225331384385924658206408327174),(1254,11806208975238510936093),(1255,963870386017124486),(1256,130307833176236),(1257,1085497268139204777),(1258,1630365194696540234),(1259,1121528813870252208),(1260,38689205292383034577305632),(1261,123709622419609),(1262,1085496168627806416),(1263,70730204160229230425260170),(1264,1558298803491651610),(1265,114363102093451),(1266,13577312604388663763017),(1267,14698127502),(1268,136902151184556),(1269,1085494518957400233),(1271,7896044216647773003834),(1272,228707009282110),(1273,38689205319405180889071645),(1274,5030498141343652832059630769864769),(1275,13577672895107900768317),(1276,1855553423006335036),(1277,1121502422705299632),(1279,38690090763106424826773529),(1280,8486475169637500305608),(1281,8486466158589753508040),(1282,963870386017157263),(1283,12952477745),(1284,1950092727203282982),(1286,1121520017039089872),(1287,8486331036855090659496),(1288,130307229155533),(1289,136901614297260),(1290,13208413754460270772294),(1293,1121523315976634537),(1295,1121523315976364201),(1296,1121498023584923801),(1297,8560329705974331457736),(1298,1040455772629491847),(1299,1121530463808970968),(1300,75264561576132708304060583),(1301,114857140314817162126262332),(1302,131955691233486),(1303,1085473625149415592),(1304,15101239504),(1305,176480206962750),(1306,12013617286),(1307,1040450275608510671),(1308,1121528814205984976),(1309,299616551602750575809201963033),(1310,131954280636463),(1311,316947410622438421332469669935),(1312,132504104689847),(1313,132504104632497),(1314,990898033444233364),(1315,1163291),(1316,221199),(1317,8634058125577939419334),(1318,12322888959833724805134),(1319,224854490456104),(1321,316945295002213565533790887965),(1322,9187573055923462799573),(1323,26297235985448724523532298),(1324,190773858123838),(1325,14631510227),(1326,8117522241875204046988),(1327,4206335084793312657414),(1328,517244485545700965753035444333808472956975),(1329,127000640020519),(1330,981886983818403975),(1331,264944558653512676857186967592),(1333,9187564044875917402320),(1334,9187573055923462873297),(1335,12952510513),(1336,4722789854223926640666),(1337,12953550905),(1338,114856845130852397012713521),(1339,69521130771167260804972683),(1340,4746653365566915466453483746058440),(1341,7708172398800219968447085843800093),(1342,27506272508047443628711954),(1343,1666466560019808338),(1344,316941969976580760890507526170),(1346,4169455099202062680104),(1347,1080970025790455976),(1348,8892118868581959295122),(1349,132504104689837),(1350,13577312603838975057999),(1351,75264524642109967228846280),(1352,136903694131257),(1353,8486466127797655748697),(1354,129662016957052695708631120),(1355,4169401060405654708286),(1356,111229809318504038610190384),(1357,1008927826593300680),(1358,14020070494803673833564),(1359,118761684885575),(1360,856719797112265680849350508615),(1361,131957033476281),(1362,12322848430735546228806),(1363,1094475326778867880),(1364,14161338506),(1365,1630361895557636173),(1367,9150666051479267508390),(1368,124524082079557739037982752),(1369,132506252443860),(1370,11806461204855794393129),(1371,423374103060545568),(1372,4722789853673029869594),(1373,1396179110363332663),(1374,1657386792259428429),(1375,132506252443863),(1376,1089990971021205705),(1377,9187347847351838892209),(1378,14429601930),(1379,11142315338119512449051),(1380,8560329705972183711912),(1381,136901546647641),(1382,136905572950073),(1383,11585037196439035723823),(1384,136903762043084),(1385,8560329705974532849870),(1386,136902151110809),(1387,1121529363693281496),(1388,9187568552323835470040),(1389,1121529364297220297),(1390,8892389116998885998797),(1391,1121523865061171353),(1392,96718788228421268221132832),(1393,1441187618846277664),(1394,123159598211278),(1395,38689906390261073732845630),(1396,1612416766616059942),(1397,1121529912375042229),(1398,134706416484541),(1399,1121523865061089449),(1400,842273747645841542),(1401,614091408352576911636838203448),(1402,119311374598343),(1403,5050916748227246663339448310652960),(1404,1085496168560664777),(1405,106115557032093),(1406,4746653366473757432139193024839814),(1407,9187564043773251289260),(1409,8486479672687237652682),(1410,1121515068766748853),(1411,1540284404713799705),(1412,32039633637626512138633243),(1413,1121523865060548665),(1414,1540294300586934359),(1416,1842034374364004401),(1417,1612398074985767010),(1418,136902151209143),(1419,121510599155912),(1420,316941063208429071974319644701),(1422,1085496168627699915),(1423,9187564043225576104141),(1424,1058460275534569670),(1425,8671005660219488985293),(1426,1085495067505270953),(1427,13624262795),(1428,13893157003),(1430,133606837706953),(1431,316947410253454002462005059616),(1432,1040445326933483655),(1433,13355924648406880313355),(1434,1089990971155439762),(1435,8523368657784717525126),(1436,9150666051479267909830),(1437,134702590951592),(1438,1544798451580682290),(1439,264937001981570260300321669126),(1440,100067437764751),(1441,130306356682952),(1442,1121530463137489065),(1443,111225898316026437949849648),(1444,232760536037143348928926007322),(1447,134705007132872),(1448,1053939631262097546),(1449,8892375600151817486536),(1450,12322906976431257542726),(1451,1121520016837714127),(1452,1121523865061171369),(1453,134706416558269),(1454,9187568541327712329912),(1455,106115557187752),(1456,134706416525492),(1457,9187568547375093317812),(1458,131953543487662),(1459,4464639049123836264488),(1460,104575551798932480008347677),(1461,7895990143215137570841),(1462,1121502422772441273),(1464,123709890822301),(1465,1819489987075645487),(1466,1085463729074946190),(1467,932356186829086859),(1468,981904030141407378),(1469,8633913992795529773222),(1470,9187564045425740357849),(1471,1044962122311000233),(1472,1040432681274703918),(1473,12550643854),(1474,114363102445743),(1475,106114684625049),(1476,106115490029721),(1477,106115020071065),(1478,990894734506696851),(1479,106115221594269),(1480,1049465169229701254),(1481,1040428282691272873),(1482,11585037213481465929757),(1483,1896072624640639014),(1485,96218677100583),(1486,579425458483194356600140841094),(1487,70730204160225930346872970),(1488,130304208887976),(1489,8633913992245169840270),(1490,1878064824006098994),(1491,50179614501320403205255507223513284614),(1492,1121529363625943209),(1493,38688024552122086167150617),(1494,8523413684433464967302),(1495,8043465016613079097377),(1496,133605696028768),(1497,9150666050929376960608),(1498,1204310),(1499,1040455773166624934),(1500,14698274955),(1501,69823804979453883109982342),(1502,38689094494803559316799526),(1503,11437499272096421175334),(1505,12482781245),(1506,11142617080943813640206),(1507,117659959230603),(1508,101167352037514),(1509,8486511180284925698087),(1510,10268852362),(1511,1085496166949920910),(1512,1121528813870399654),(1513,123709555335325),(1514,7707632598611867298882064604430388),(1515,1121520017039106255),(1516,136903963304031),(1517,1049465171377447046),(1518,1035947225669755014),(1519,916150591401302634678472015922),(1520,13651113095330943262770),(1521,1711429987989159996),(1522,1085473625686343726),(1523,65893541155619141151342624),(1525,423374103060561962),(1527,8523413693231168536710),(1528,36574175430877293685628960),(1530,11745247375),(1533,1053944579802652841),(1534,127008760971335),(1535,995415378779332754),(1536,102815948431406),(1538,1013431426757615773),(1539,12886392895),(1541,824254950485901447),(1542,105565600006207),(1545,12886327359),(1546,8265123232005697019962),(1547,8486335539904828006570),(1549,747786514375139103323181146126),(1550,12885418031),(1551,133047014580307),(1552,119857237205085),(1553,1089984367642452046),(1554,16241336437),(1555,1013429777423040668),(1556,6936818046562083356826),(1558,6936818044912748806298),(1559,8486321992267675230262),(1560,106115422945461),(1561,1040455770549117063),(1563,12550520966),(1564,12885418039),(1565,58337570675922776699854991),(1566,13208386729564038815782),(1567,102814606049422),(1568,284755528881373903497284018208),(1569,127558852501670),(1570,121510666248348),(1571,869298093920968847),(1572,123709689503900),(1573,11812593799),(1574,1085466478122492072),(1575,132503232192687),(1576,1062978720112394410),(1577,1080992019110371495),(1578,9187577558973266985127),(1579,15101263953),(1580,8043618171439761440906),(1581,12987016787981905813536),(1582,827014676888993628745944915982),(1583,1121528814205984944),(1585,1103505618395398300),(1586,13355929156955920621615),(1587,1121523315976298665),(1588,15033958529),(1590,13872496542763753201720),(1591,869293695874433181),(1592,8855378519866314449039),(1593,869295894897680527),(1594,8117414168678488023180),(1595,74962293182682366792278184),(1596,12282118282),(1597,1121523865061171383),(1598,1121528814071316649),(1599,1117015863091470423),(1600,134705812611288),(1601,1121520016770400409),(1602,136904298659993),(1603,576949579437753854169768378502),(1605,1117015867252736089),(1606,7896134288640320413774),(1607,1103483076057931942),(1608,8634085116382599127127),(1609,8929233021562488823895),(1610,128104850071694),(1613,8634058125027780444298),(1614,8634058125027579388042),(1615,136902151209113),(1616,8560298174177856389209),(1617,1121502422637977753),(1618,1013430877001801935),(1619,123709488234700),(1620,38689094508320405579890717),(1621,100615851303058),(1622,74960522106096258035064984),(1623,128106460790951),(1625,990912328102002771),(1626,11437526291494759424041),(1628,4908912633630383511871285630451880),(1629,136902151168176),(1631,828762948562706598),(1632,75264635363083714307678375),(1633,4746653365566915461945481910894726),(1634,4746653365566915461932287771361414),(1635,69521130766643865874161798),(1636,96768432914478),(1637,16242204843),(1638,10537255051),(1639,134706416476340),(1640,981897974974750798),(1642,828762948495360138),(1644,1121523863249158325),(1645,9150639029324163661929),(1647,8671005660219421343883),(1648,1121523863517593781),(1649,103371422700298190545748056),(1650,103372086810108647520862296),(1651,1099002567986659442),(1652,1117012564825276509),(1653,1117025760709615670),(1654,1040432681274720431),(1655,7121285483450149871763),(1656,96768768491658),(1657,12618117945200271351833),(1658,136903225057464),(1659,1103498469489172659),(1661,4464630031478080127036),(1663,9187568552321285021865),(1664,1040437628540108969),(1665,9187582063672540201140),(1666,1121529363692978356),(1667,8633778846318163615771),(1668,8671010152272834715817),(1669,4746623636264449059828274559336495),(1670,8486430115490425069607),(1671,102261762416683),(1672,126447528566823),(1673,126456051392551),(1674,75264524642109965081100456),(1676,8486484121854260568154),(1677,8265123242997524987979),(1678,102266795712559),(1679,96768767647783),(1681,85772108308513),(1682,36573585135079581041541152),(1683,9150620988537844391975),(1684,233104049160251),(1685,792320314938127972792055226400),(1686,11437260581316103290899),(1687,1121502422369714342),(1688,1053965465691201632),(1690,8634112112688173015079),(1692,96722699510146236577939504),(1693,136355549028417),(1694,13355951674954057474095),(1695,1013431426757140633),(1697,113811198812313),(1698,297140974715081595626671513649),(1700,4464639043075850993704),(1701,74962256293718159898493070),(1702,1842038771873669164),(1703,1914089222441812010),(1704,932341891634380939),(1706,1121530463808970936),(1707,1121530462734917785),(1708,75264524655624065786445995),(1710,106114684649640),(1711,3579087224650907090984),(1712,1121529912375124149),(1713,1013429227197423769),(1714,1049465169229701263),(1715,227057741840443),(1716,136905372737756),(1719,11843327642267988451354),(1720,1121528814205984849),(1721,11806425149670093684783),(1722,1085489020795486384),(1724,2176963526717933445159),(1725,136902151209141),(1726,1121502421631434909),(1727,1121528813467566281),(1728,136904298856652),(1729,1121520017106133149),(1730,136904298856605),(1731,113261375774858),(1732,1085495068646301872),(1734,1040432681274704047),(1736,66801157997150336774029344),(1737,936862535235256395),(1738,316947410622438425180424880170),(1739,103916131229862),(1740,4169387534761419202592),(1742,13651135613328006242354),(1743,1117012562409168989),(1744,981838050986803232),(1746,96768164479022),(1748,14630527069),(1749,96768433111086),(1750,1121528814071259185),(1751,932341341543014539),(1752,927827290380312637),(1753,108202661326189092844003375),(1754,1121528813870096557),(1755,10469515325),(1756,932341341542989959),(1757,136345952133207),(1759,10469777501),(1761,131955220553809),(1762,1121523314097201318),(1763,1103503417291497651),(1764,131956428775520),(1765,83567246254135),(1766,100065759207481),(1767,83569393999959),(1768,1040432130646196270),(1769,34155622684767196247613472),(1770,136343804387383),(1771,12618550336945597931607),(1773,136351656190009),(1774,792356585258650822265140641824),(1776,8043708243427744768027),(1778,1121528813870317752),(1779,6490965331540221142416543847931936),(1780,9187564034979037544632),(1782,75263602219316446341030067),(1783,38689869402176441069002778),(1785,1080992567254687822),(1786,38689094508322055652835376),(1787,8117526762517462982796),(1788,111829881506892948957519927),(1789,1085496168627544240),(1790,1053962166686457949),(1791,9187573055923462537397),(1792,1121529913448792245),(1796,108203104088588605979025455),(1797,1085473625686311080),(1798,886401642303803698614343491631),(1799,9150639005135377129515),(1800,128655343083563),(1801,777501306706093033125370069039),(1803,8855491099955487432747),(1804,16107184225),(1806,1085473625619202216),(1808,8855301930079440609313),(1809,8855473044873370263623),(1810,9150422813660022513722),(1813,1116978477548707933),(1816,1085473625149341853),(1817,8486186877131357364311),(1818,8929075414271926919334),(1819,940906974040069925068044091452),(1821,1532018),(1822,316946805790553200696800821280),(1823,871584749101188854193794564128),(1824,136345952133145),(1825,1008927827197329617),(1826,66497856833785376934101131),(1828,316949224232528776009641082936),(1829,8892384612846214152361),(1830,1085496168560468137),(1834,616567288431679147526644490420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2527455,get4 s2527455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2527455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff41b482f1139d 0x172c3e788eb0f92 0x1a3c1bb82e70b9e 0x12ac32387450d8a) (w 0xf7435487768b9f 0x1be432385cf0aea 0x15d435443dd8d8a 0xf7410e871d0e42)) (q (w 0x203c37a89db0c8e 0x16c43478745070e 0x124c1f886bd0b72 0x1bd21eec4610c8a) (w 0x33ac4ed89f50d52 0xb9c1ee87630ece 0x191c3478745070e 0xfc435e85b90b62))) (q (q (w 0x1c1c23086450926 0x1d143a08bd887bb 0x16d41eec3dd0d7a 0x268c3ba4461933a) (w 0x2eac07980f101d6 0x172e2e58933137a 0x24cc2e585f50ea5 0x28f437a81530182)) (q (w 0x3144377886711ce 0x2ec01a801d0442 0xfbc1b4836501a6 0x2dc404183c9146e) (w 0xe3c1ee837710e2 0xb9c4b186f90716 0x1a3c322848f08c2 0x11841c3807d0dd6)))) (q (q (q (w 0x258c37c868f0c8a 0x21c41ea8bd880fb 0xe3c4b186f900fa 0x1a3c32284610716) (w 0xf7203ec3dd0b6a 0x1be403d807d0b6e 0x1f42da896280fb 0x24fc41b407d87ba)) (q (w 0x2ea173c2a30efa 0x29456243658106 0x22bc15e43dd86ca 0x1d54413872688c3) (w 0x188c31881fd0eba 0x7dc0de84610c7e 0x252c0ca80e701d2 0x1c0ba8a891372))) (q (q (w 0x29c14d802f006a 0x1bc20fec821055a 0x1f404a81fd05ce 0x4cc13c8b4883fb) (w 0x1c0437d86f30636 0x65c0c886ef0dee 0x24cc37542e780fa 0x111c17381fd08c3)) (q (w 0xbc01a80a7012a 0x7f606082ad049e 0x24fc09982a30ec5 0x252426181950dde) (w 0x9e412f8261037a 0x19043188885106a 0x16bc22382bd0c7e 0x1f469d85b31042))))) (q (q (q (q (w 0x1d2c70b8a708547 0x64437781a10ef2 0xb9e03e8d3b032e 0x172e38780d50e51) (w 0xa8c2e582791be9 0x3040fe8d3b05ce 0x22c50083ef1042 0x318c03d83c907ae)) (q (w 0xd40178c45184e 0x16cc2d783dd014e 0x1fc20fec07d012a 0x1d5c14d81f704fe) (w 0x3a43b5872b049e 0x252c0ca81b101ce 0x1c04a8a891372 0xbe0178035014e))) (q (q (w 0x80a14dc07d0bf5 0x29c468585f31af2 0x174c151c07d0dc6 0x10e2173c7070de2) (w 0x3c437d80010756 0x17cc45481c30406 0x1f437189f10c96 0xeac42986868757)) (q (w 0xeae03e844713e2 0xeac2e9827f0e79 0x195c23d42e785ce 0xeae3b8876d0eee) (w 0x25401782e70ddd 0xbe0ae80a7003a 0x1c722e5c96d0ead 0x174c10e8a710266)))) (q (q (q (w 0x9c437787070de2 0x172c16482c50362 0x1f404a802f041e 0xfbc16c83ab072e) (w 0xeec1e483d70116 0x31146138c6300f6 0xf6c0fe83dd014e 0x16cc2d78555088e)) (q (w 0x125c1a58377012a 0x168c2b383ee805f 0x202a0fec30f060e 0x1c1f784bd0116) (w 0xf241d6881d0b46 0x2dc416b8c6306ca 0x125c1a5802f03fa 0x296423d402f8b66))) (q (q (w 0x1e243bf85d30136 0x1e3c3b587830e56 0xae21b2c07d181a 0x18c431f83ab8bb2) (w 0x12fc3d943d784c2 0x22ac04d82a287bb 0x347437886fb0dda 0xab406086f304f2)) (q (w 0x208c68387b28547 0x37841b0865d0c3a 0x87438e44bf80fa 0x1bc438386330b9f) (w 0xb9c10782c504e2 0xd9468e8377097e 0x2132173c4470546 0x1db43be83610ba6)))))) (q (q (q (q (q (w 0x211436f819705ce 0xd940eb8949097a 0xfbc68e82d90546 0xf2437783ad1402) (w 0x22c03d80410776 0x309c3068377072e 0x311424b89a701a6 0x16bc2aa844707b6)) (q (w 0x244400e80070b66 0x1f32151c07d005e 0x9c40cf83dd138e 0x1bfc16482c7041e) (w 0x174c0cb8a3d0dee 0x306c54c8e16833f 0x2384435819f02fe 0x27c42e887ef110a))) (q (q (w 0x347438385d30dc6 0x13140fe807d0dde 0xc1c1f7839b0ada 0xe4c1cb82fb061e) (w 0x183402083770116 0x119c6668469092e 0x111c01789110546 0x294a017c5b30b5e)) (q (w 0x1e243bf851d0baa 0x1f43c5872b0f06 0x174c2ea87d4833f 0xa8e03e807303fb) (w 0x24b4173c5d50f35 0xc3e03e81fd0daa 0x9e437889370571 0x5744e343ad83fa)))) (q (q (q (w 0x15b65728e42897f 0x18fc3688a750ced 0x103c48645f584f2 0x172c3c787110f0a) (w 0x17ec2fa463380fa 0x1ec31980c10beb 0x133c0ae84470116 0xbc63485af13ba)) (q (w 0x2aa4497463380fa 0x3940db8bf510fe 0x22c03d824c8c8b 0x169c1a885510c8a) (w 0xec41e4856708d6 0x18cc53584f10616 0x2774017846d0b66 0x16342b843b18b5e))) (q (q (w 0x12f404181d71292 0x22c2d983ef0616 0x1c0425f86fa8b1b 0x22cc2c6839b0dee) (w 0x12fe01785af088e 0xc2c2b389e90b4d 0xec445b84bf14d6 0x16bc4ee802f08da)) (q (w 0x2d521d8c02f0ada 0xc6c32a866f1542 0x9e414444bf80fa 0x29c30687d88acf) (w 0x159c3c5800912de 0x22425f86a70da2 0x1bf46e186fb0e02 0x16bc22380830dee))))) (q (q (q (q (w 0x159e01783b108da 0x2f8a2b6c15d15c1 0x1b442a0858d94de 0x12fc319c51d0d4e) (w 0x1bec2eb87030702 0x111c37b86fd0e02 0xbc1d885670b5e 0x13fa017c5b30de6)) (q (w 0x18fc320866f110a 0x89c6f083d70ada 0x17643cf871316e2 0x106420d841704f2) (w 0x1e543cc87930efe 0xec603e815d088e 0x19bc1af8a4908f5 0xf5e03e831b0caa))) (q (q (w 0xd9425fc07d156d 0x35d45b881970116 0x111c2478419082e 0x1bf401785b30b5e) (w 0x65c3248ae28acf 0x191630689108c83 0x22c1d64647812a 0x191c23d86750c92)) (q (w 0x67c25f815d12ce 0x189c2b643ad888e 0x10645b883ac8c4f 0xd021d6c4170836) (w 0x147411387310c4e 0x1ee438b8b711156 0x111c1d687b50f06 0xeb620b841b0832)))) (q (q (q (w 0x22ac1138a330ad9 0xeb43c487d10e3a 0x57401784190836 0xec437e807d0b5e) (w 0xeb62b385af005e 0x2dc438980d50e59 0x1e543bf841b082e 0x57445585f48763)) (q (w 0x35439b456780fa 0xd9406085668c4f 0x106c20b8b710116 0x16bc223848f0832) (w 0x17d21b2c02f0b66 0x1e141a5808b1116 0x111c1b2846b18d2 0x1f4017815d079e))) (q (q (w 0x159e03e8a5886cb 0x10428e81a10d39 0x191c06987390dde 0xa222fac0950136) (w 0x17d423d866f0da2 0x1cc22fac2790636 0x2dc42fa871701aa 0x17d620b841b088e)) (q (w 0x189a0cfcb71033d 0x67c2fa871d16e2 0xd9437e841b082e 0xbc1d683b10b5e) (w 0x4cc2e98ab8833f 0x1e643cf872d1bc2 0x9fc5a4436580fa 0x24321d6c07d0136))))))) (q (q (q (q (q (q (w 0x1c2439383b1843a 0xeb22fac07d0e7a 0xec43ae43ad8636 0x17d41d687b90e2e) (w 0x1cf22fac07d02ba 0x17d42e987b9075a 0x174c1d845f58266 0x17d43e8871d0ec6)) (q (w 0x6c4377808b06ca 0x27746ba8b71099e 0x123c20c841b082e 0xbc1f885af088e) (w 0x10ca1b2c07d02ba 0x39c5c78b8b0b42 0x27746ba81b50763 0x11ac45b82d10696))) (q (q (w 0xf3c2d7836508da 0x159a1b2c19f005e 0x11ea2fac1fd02ba 0x147436946278c8e) (w 0x7f40ae87b50e62 0x2654694464780fa 0x1bbc39c81330a3a 0xc6c23d86270136)) (q (w 0x17d603e85f50c8e 0x1b440df857b17a9 0x17ec3ff890d0ff6 0x9fc04d8763043a) (w 0x1c7439b81fd0546 0x17d43d987cd0fa2 0x2dc403e815d061e 0x111c20c841b082e)))) (q (q (q (w 0x9645f141fd87e2 0x19cc368850708f6 0x34a440d85fb0d3e 0x1f428e85d502ba) (w 0xd940fe86fc84b3 0x67c01785b30b5e 0x175c0ae8d90833f 0x306c37741fd80fa)) (q (w 0x34c041804117ea 0xd965d78782861f 0x17d63c480db0e39 0xc3c04a836508f6) (w 0x206c30486730c3a 0x1ec2198a6b0116 0xb440ae844703fa 0x11fc235834b0bae))) (q (q (w 0x65c37b807d079e 0x11ac1a585af1aea 0x67c01783cf08fe 0xc3e35d857e83fb) (w 0xd963c1827907b9 0x10ce03e83f10cf9 0xe0424383d70cf1 0x17ee03e807b1c42)) (q (w 0xd941c08a950db1 0x1c021b2c07d0f6a 0xfc421983650bf6 0x16bc22381fd0dee) (w 0x7f60cf85d7005e 0x35d445b81250761 0xd2c16885af13ba 0x11fc23683cf08d6))))) (q (q (q (q (w 0xec61208b8e86cb 0xf721ebcdc307ad 0x1c041eb87b513ee 0x221433f88e10cf2) (w 0xfc46e184870cf6 0xd942eb86f700fa 0xbc0cf85af088e 0x16344b7402f83fa)) (q (w 0x16cc01786f2833f 0x7f60d586ee805f 0xd9616882d308d5 0x1bf21ebc583144d) (w 0x6d4448436786ce 0x1f4079861a87bb 0x11ae1078a2a8867 0x35f2236c5d70df9))) (q (q (w 0x2bba2c6c3dd116e 0xc6c12c45fb89e2 0x186e031882a84b3 0x359a313c1650295) (w 0x263c448464780fa 0x34c43df4655848e 0x6b60d688908caf 0x198232ec3dd1c61)) (q (w 0xe043da466f8a3a 0x914434467b8f26 0x2e2c14f80e7048b 0x79e0f382c48cfb) (w 0x1ef233fc31b13a9 0x52437745f58bea 0x1a3e1b386f48d0f 0x1fa234ec1a1056d)))) (q (q (q (w 0x118437a46a980fa 0x34aa35ec41b0d77 0x176437a46c5854a 0x1b562ea87028da7) (w 0x141236cc0e11c95 0x3712390c7991be6 0x41c266474181fa 0xf3c50042f385e6)) (q (w 0x3cc3b247458792 0x1954073474b8f8e 0x1d9e2eb8dc88ea7 0x2692371c07d0dc5) (w 0x1f44e247cf9342 0x28043a282f68fd3 0x308c3cf4745805e 0x1dbc4a288268fe3))) (q (q (w 0x2dc460282ea8ffb 0x123603e848c85d7 0x10ea244c07d0911 0x1f421c443b80fa) (w 0x10de03e84368873 0x121a245c07d0915 0x1f41f2448780fa 0xf9e03e83e687cb)) (q (w 0xd7a1f1c07d07c5 0x1f41b0435f80fa 0xd7603e835c86c3 0x23121b1c07d06c5) (w 0x1f4400480b80fa 0x203e03e89c29003 0x27fa325c07d0c95 0x1f4302481d80fa)))))) (q (q (q (q (q (w 0x1fee03e87fa8c0b 0x1822410c07d117d 0x1f44f8460980fa 0x206e03e881a9057) (w 0x98a2e8c07d0ba1 0x1f453d426380fa 0x20de03e8aa4906b 0x1852426c07d15ed)) (q (w 0x1f4011461580fa 0x200e03e88028047 0x2c62430c07d17d5 0x1f45b4486980fa) (w 0x204e03e881290ff 0x2b9a402c07d1009 0x1f4654488b80fa 0x17de03e85f69157))) (q (q (w 0x33ea370c07d0dc1 0x1f43ff48af80fa 0x22fe03e8d248fff 0x13fa462c07d1a51) (w 0x1f44ab44ff80fa 0x177e03e85de91d7 0x3652489c07d1b31 0x1f45de492d80fa)) (q (w 0x21f603e887c926f 0x29c24a2c07d1501 0x1f45f8495780fa 0x25b603e8dd292c7) (w 0x8a24c7c07d1bdd 0x1f416e422980fa 0x267603e8e4885bb 0x20ca4d0c07d15e5)))) (q (q (q (w 0x1f471f483380fa 0x243603e890c935b 0x1ca4dec07d13e5 0x1f441f407380fa) (w 0x2ce03e80b2907f 0x1c9221ec07d0879 0x1f406b472580fa 0x270e03e8e3c81af)) (q (w 0x340a03ec07d0ab9 0x302a2aecd5509ca 0xd2453c49c5801e 0x276e1c785511406) (w 0x2d624f6c9870e89 0x90458249f189e2 0x91c5b189f093e7 0xf924fac0e309e2))) (q (q (w 0x1b7458149f78cd6 0xf8a36ec419071e 0x15c2314c5cd0c52 0x6c437749fd94b6) (w 0xf5e1eb80e693ff 0x282e39a827f0ee9 0xf24253861b0ae1 0x318c6138a270b4e)) (q (w 0x1c142d985af1ad2 0x27c407386d3116e 0x261c38286d31ac2 0x27f22b8c8511ad2) (w 0x2dc4162885b03d2 0x2774253859f0b42 0x1b4c2d785b314d6 0x15c424784270e0a))))) (q (q (q (q (w 0x15c421389711ad2 0x32e450741e99ad2 0x44087448f853a 0x186e3d684948ae3) (w 0x64231cc63910fd 0x1e9a4b8c18f1aca 0x1e824f8c31b18ba 0xbaa50bc7b1149a)) (q (w 0x103432842eb88ca 0x7c41264a19880e 0x2876666891083e3 0x13942db88791885) (w 0xe2c1ea887090f3 0x83c0cb8b8087ab 0x28ae15d86c50572 0x28ce24b89a710e5))) (q (q (w 0x29461188c8f0b4d 0x1502529cd75092d 0x19e4353848b0686 0x13bc40643438706) (w 0x122a1c1c5ab0b4e 0x110a225c3790896 0x323c6aa41218242 0x16c32644438462)) (q (w 0x44c0be405b877a 0x28e40b689d68227 0x19362968c5e877b 0x39a089c1130c1d) (w 0x212c243460f824e 0x20362ee83fb1036 0x1ca52cc2d907c9 0x11c5ba4a5b98f6)))) (q (q (q (w 0x1924368847c94d3 0x57413c86090536 0x22144154a6f8bb2 0x25b6152896c94e3) (w 0x1b1253ac13304c5 0xd141544a79850a 0x29ee58687828553 0xef2540c1050999)) (q (w 0x15d44c44a83871e 0x1fa61d087e89513 0xe8a356c6ad019d 0x12743e84137826e) (w 0x13945be8a268747 0x2a6666a86ee952b 0x13c2d086531791 0x266c1b98b1d0652))) (q (q (w 0x1bba550c391170a 0x12c663422f845e 0x2a960a681510006 0x250416b8a391645) (w 0x7143bc438d871a 0x26e64dc86ee9553 0x2c0a556c1950ddd 0x292c5688bdd0ef6)) (q (w 0x2ade339847a8ef7 0x2ae60b0815904c1 0x10da2e5c0c10b95 0x7143144ae1888e) (w 0xc2e18585a28c53 0x1bba573cbf5125d 0xbdc1d94aef989e 0xece5fd86ee85ef)))))))) (q (q (q (q (q (q (q (w 0x1c02558c29b1561 0x21f43aa4af39046 0x10e257bcc1b0eea 0xe841f344398742) (w 0xcb6024832c9603 0x2c1615c829b0c7d 0x277a587c003173d 0x277e32980190006)) (q (w 0x131258cc2270e25 0x174258dca23060e 0x23842ca4b2b91c2 0xf9a2cac5d11562) (w 0x6845584b498cd6 0x27c64f8835e9697 0x16aa5a6cba51055 0x26542e84af595ea))) (q (q (w 0x2d660078b82932b 0x108a5b1ca2d14b9 0x7625b4c73f16e2 0x11342444b6f9716) (w 0x2e060f68cd896eb 0x16aa5c7c2411c01 0xb0a0f8c5a303e2 0x1a7c2e84b998482)) (q (w 0x175414d89f8974b 0x15c40c749f98a3a 0x47456445718322 0x2eae2db8c430956) (w 0x36e25d7c3810919 0x38c4bc4bbd820e 0x45e08b869492f3 0x265234ac65b1035)))) (q (q (q (w 0x232421e49958636 0x232653885c8887b 0x60a5e0c34706d9 0x28543c34bd59c22) (w 0x2fa60948c5097b3 0x2fae1f983f90ca1 0xb12374c6950dd1 0x17da5f6c2c71236)) (q (w 0x12525f8c5d708b6 0xc545f44bf39aea 0x18162ba860497d3 0x27de16f89f71035) (w 0x1b82464c2791191 0xc2458b4bf78aea 0x1d4a5fcc37106e6 0x26bc369475383ea))) (q (q (w 0x2eae2d98baa935f 0x2836506841913d9 0x952601c427092d 0xfc44ad4c098376) (w 0x127437189f70d22 0x7d4660495b85be 0x303622a87369817 0x1daa5d2cba50a11)) (q (w 0x1822607c77d0432 0x15c43774a099412 0x98e0e282629823 0x1c1a60cc1a102f9) (w 0xb2260dc6eb043a 0x308e11b8b151586 0x15b25c9c1af1725 0x2a9243bcabb10ee))))) (q (q (q (q (w 0x22c1cf8c87028a 0x39402986b30006 0x309e18984f4954b 0x30ae72a85a501c6) (w 0x15fa1c6c52b0719 0x9e446485c5078a 0xaa22bfc29b0da2 0xb644ec42a98066)) (q (w 0x2e5c37149d986ee 0x30d66e186fc972f 0x13d416983131bd9 0x13d60e681d51a0a) (w 0x7344568c4d031d 0x310e1c085de915b 0x1bf214eccff0539 0x1fb43c84c4d8452))) (q (q (w 0x1e4c3ce87990f2e 0x234e46987ba8f3b 0x333c1db83c70b4d 0x31860d0896e98bb) (w 0x1bbc37e8e190451 0x31ae16f8b0098d3 0x150a53dca7b0f01 0x21c5784b2b9656)) (q (w 0x22b60a288ac98f7 0x1ede3db8be10f65 0xf666e383d919ed 0x74c149803b0195) (w 0x39c63d80b500f2 0x81c0ea8d0509e2 0x348c4004c89839a 0x323e371866719ca)))) (q (q (q (w 0x1d443a38c410e91 0x1bd42888933054a 0x16e44728c8f0e16 0x22c03c820b115a) (w 0x1084499c1d50da6 0x31ec10588ad053a 0x75410381cd0aba 0x1d22620cc8907e2)) (q (w 0x1d1c3a7874d08f2 0x27dc37c47478ea2 0x1ad43ce87498dfe 0x1d1e3a38c1d0dc6) (w 0xb5c217832b1542 0x6f462083f10da6 0x74c62e80b500f2 0x82c456829d09de))) (q (q (w 0x16dc045800317b6 0x7342ae8d0518f6 0x15820e9c1d5040e 0x324c4ad832b9186) (w 0x1ad43ce86f91922 0x2daa277c6d30dc6 0x14463858511183a 0x1e40de893309de)) (q (w 0x15cc10588ad053a 0x16dc0e985a70b72 0xc2ae8bdb1652 0x73410381d51a0a) (w 0xf62277cc7b0116 0xf9a01dc2930076 0xf6616f87b7183e 0xcae1ec832b0f91)))))) (q (q (q (q (q (w 0x22c43d58be10f4d 0x199c35a879d0656 0x1bbc60e85b90dc6 0x371c01d84ef12c2) (w 0x16dc0e985a70ae6 0x13c414e80e70da6 0x7540de8d050aba 0x81c4568537039a)) (q (w 0x31ec05a808b0416 0x73636987468077 0x206a0e9c049118d 0x25ea14ec6d3183a) (w 0x1b4c3c287bf0cae 0xb3616687be8657 0x13d21ecc88f18f5 0xc105820717de))) (q (q (w 0x13be63d808b0076 0x81c36782650585 0x9960ea84ab09de 0xb342948a8d0655) (w 0x1a9c3ce8ca1099e 0x1bbc371829b0d6a 0x12ac5f781cd0a22 0x1e404580030da6)) (q (w 0x31ec01d83d904ca 0x6f40ea82070416 0x51402381948077 0xee63d820b0076) (w 0x19a4349863b0969 0x1e620e6c83305be 0x1c140e6879308f2 0xe843db41cd8dfe)))) (q (q (q (w 0x20cc3c942658ac2 0x1adc335872508f3 0x2c32132c70504ca 0x1f243d888c3167a) (w 0x15cc26586f904ca 0x16ac2d28af507e2 0x9942cf8c8084cb 0x82c04583d90076)) (q (w 0xee0ea81bd040e 0xec2d383f10399 0x82c0458265099e 0x6f40ea820707b2) (w 0xf64255800317de 0x7541058c7b0116 0x16e42db808b0df2 0x169c1e583b88077))) (q (q (w 0xe8437d41cd966a 0xb341c08c8c83ab 0x99662686ee840f 0x1382166ca6d0779) (w 0x8c46ff43b98606 0x160c4fe8aea8797 0xff41f243d9839e 0x11be23789b489df)) (q (w 0x235c67844f583f2 0x158603088428a23 0x29c42d887b16c9 0x2c541648ac30012) (w 0x1cc11b8081010e 0x260c3b6459f8b9a 0x57404380811846 0x30742cf85cd00e6))))) (q (q (q (q (w 0x13d627a86ef0de2 0x167e13786af0375 0xcb462283090921 0x2f404586b30d4a) (w 0x52445e4309970a 0x14c04586b3073e 0x252c105859e865b 0x144405a814503a6)) (q (w 0xe3c35980070de6 0x14c237815d0612 0x22e416441d389ea 0x2c5404386b3047e) (w 0x34c039808b046e 0x1ca2184c0530b9a 0x5744218ccd016a 0xc240e986b300a6))) (q (q (w 0x210a0e9c4f508de 0x13d423786b3016a 0x2f741e888108613 0x1f42d5839f8b4a) (w 0x65445e8c870412 0x22c04385cd0072 0x25da104c0530d66 0x8242e6899913b2)) (q (w 0xc243b986f913de 0x574045807906ce 0x1bd40e984f508de 0x8fe001823e8413) (w 0x14c552839f14b5 0x1cc11b86b30006 0x110c3ef82a08613 0x41401c873b14a2)))) (q (q (q (w 0x22c03c8309117a 0x237403986b30fea 0x11bc2e681d30412 0x74e37b84f500a6) (w 0x2f72104c1050ddd 0x6a416442a187d6 0x2c52184c073046e 0x3304073839f83ea)) (q (w 0xc24039823701f6 0xf466cb8b148613 0xc2416480731132 0x2dea184c073046e) (w 0xdca221c0e701f6 0x2c521a2c375068a 0x1cc08d80e702d2 0x13d465d807289eb))) (q (q (w 0x1cc11b8a8689eb 0x2ec227ac4f501c6 0x1dcc1388e35159e 0x144432b88f28a23) (w 0x9c469781bd0452 0x1cc11b8e350b5e 0x171c2238bd68453 0x16942b9822914e2)) (q (w 0x2a1c32a8271024a 0x8dc27a8b150592 0xc2437b86ef00e6 0x254063422983a6) (w 0x2a1c6058d968613 0x2e3c6298d2e89eb 0x8a2288c1cf1ac2 0x26bc07342298daa))))))) (q (q (q (q (q (q (w 0x1c1a1e8c23707a2 0x365c162459f8ba6 0xf442cf463b845a 0x18ec51782c887a3) (w 0x8a41e88073046e 0x16c41c489de87a3 0x123c2a8800f0b5e 0x15a46da81710ca6)) (q (w 0x28bc11b89fb01ce 0x2c5443d82c8891f 0x152a247c237091e 0x11c406183510982) (w 0x39c3d686631892 0x12545fc80111146 0x6cc1c788411462 0x30e24780731166))) (q (q (w 0x1434086861b1495 0xdcc1b680110692 0x30c6c485510c7a 0x123c03988b3071e) (w 0x8a4427822907a2 0x21ec51740118dee 0x8dc4278b150592 0x110446f89608187)) (q (w 0x14b44cd84f707c2 0x233c2a8863d020a 0x39c11b838f1b12 0x22cc0d8822d0466) (w 0x1bdc164823700e6 0x4611480110362 0xa8a114c03b1a5d 0x42116c0111846)))) (q (q (q (w 0x1e0a008c22d1482 0x1e1c3c0878d0fda 0xfec244422d8f12 0xa8e1fd848c8467) (w 0x154a106c03b0419 0x8ec106436d89e2 0x68470b40ff81fe 0xf8616a8adc87a3)) (q (w 0x15b2220c38b1805 0x178c36244718bb2 0x130609f8a68891f 0x2dd2286c2ab102d) (w 0x17845d7454b8bae 0x2ce2ee80b28ad3 0x29e21d6c4550759 0x174c544456d8bc6))) (q (q (w 0xd0e2f083428bbb 0x181230dc2a51831 0x29dc50146058ba6 0x198e0ae88c88c7b) (w 0x3312334c5d910ed 0xb9c71b46a580a6 0x1b162eb89bc85cf 0x28aa385c5d3107d)) (q (w 0xa946ee45e38bc6 0x1d361528de68e8f 0xb72319c5d50c65 0xac453042dd8ba6) (w 0xab436982ba8e9f 0xa8600b82a08577 0x2672059c58f0165 0xaac21945db8bb6))))) (q (q (q (q (w 0x1576072855c8867 0x198a2e9c5d317ed 0x17844e145d98bb2 0xb762c782dc8bc3) (w 0x1bba331c4e515fd 0x1f7443147519126 0x1eae5c58bec8f1b 0x1eb63ef8b4306e1)) (q (w 0xb1a3dbc9f1142d 0x1ca3e4c1a90d5e 0xa406540738b3e 0x205e07d86ee8fbf) (w 0x1ce241fcccb0999 0x13d4073484f8baa 0x2c5411b82c902d2 0x27dc37f44f580e6))) (q (q (w 0x287c37c801107e2 0x34bc09285a50ad6 0x8dc164811b0d9e 0x1cc27a86550832) (w 0x308c379815d0daa 0x145449744f580e6 0x31a22b5c9c5099a 0x5c2b546cf89ea)) (q (w 0x33b41148a35001e 0x15ae0398237020a 0x226446d8c2b14a1 0x1b3c2b585af1896) (w 0x8dc69780630452 0x309c2d2487780e6 0x39543eb81eb14a2 0x34bc367856b046e)))) (q (q (q (w 0x27ea3ebc0730452 0x3c43b8899031a 0x15ac3eb85110452 0x18c00480730d9e) (w 0x31cc0c6c0731a5e 0x8a603986cf046e 0x39c0d486af13f5 0x63407d80730a22)) (q (w 0x3ee11486cf0ad6 0x315407d839f1451 0x634039856b046e 0x9645d840fb8d9e) (w 0x23943df87730f5e 0x8a630686ee831b 0x62408d81f50fe9 0xe7e0018c551146))) (q (q (w 0xe7c31d889904c9 0x1cc11b8b150592 0xe7e07d84f50daa 0x26dc26689930955) (w 0x6a444c8aa714a2 0x34bc3678d8d0c3e 0x1cc11b801106ae 0x992008c39f01f6)) (q (w 0x1b541cf8011020a 0x36d4331401189ea 0x44061807281f7 0x1f044698b968023) (w 0x36fc40040738f76 0x31442da82a88187 0xff42268716846f 0x1df2132c48d0916)))))) (q (q (q (q (q (w 0x1b62154c70f044e 0x1fea1cfc10b0236 0x78c37d44f5843a 0x78e6e186f30dea) (w 0x39a288c1410ae1 0x78c37e40ff81fe 0x15ae0b2818e83c7 0x1e543de86571329)) (q (w 0x1d5230fc7670f5e 0x8643ea463b981e 0x1f52331c7650f16 0x1b3e3cf87c30bc2) (w 0x1e0a36cc21908e1 0xce41904767889a 0x11045a784908643 0xe3c1f08a9516fa))) (q (q (w 0x388c3cd433989ca 0x11062168ade87c3 0x1f061e787dd16a5 0x1dfa2a7c54f0df9) (w 0x1de23ebc78b0702 0x6bc1b647f58702 0x8e19d802286db 0x1224246837d08ad)) (q (w 0x97401281548677 0xc0405f415584be 0x219636e8864817f 0x21de27287c115b1) (w 0x363467681cf189d 0x1ff60e287fc839f 0x21ee20c884113d9 0x1e2c3c38b470f1d)))) (q (q (q (w 0x159c23d48938da6 0x22c618d835e915b 0x22ce16f849d1429 0x10f636985670879) (w 0x1bc22b3c13312ad 0x85c3c148b98022 0x220c38b48bd8e2e 0x1b4c3d087830f72)) (q (w 0x1f343f687c69107 0x1ea63d487d30f6a 0x1ecc3d088b30f61 0xfc42a547d38f72) (w 0xdcc0198b369187 0x1caa177c2ef10c6 0x87411387270022 0x23262d8802e918f))) (q (q (w 0x9de04d827712ad 0x2b6a463c8c70e11 0x10c21948cf8aaa 0xd344eb48d78262) (w 0xb541c648db98be 0x18fc0fd8676871b 0x4cc14d88eb126e 0x175c37048dd84f2)) (q (w 0x1ddc24e877491bf 0x24ce617876291e7 0x2c3a4a5c3fb1005 0x14c0ca881f0032) (w 0x256e099850c8033 0x12520c3c1870ddd 0x1a446d9497b96e2 0xd8c21986e30a02))))) (q (q (q (q (w 0x80a1b1c2df0d2a 0x12dc251868d1a9a 0x182431585d10d26 0x14061c78a3c896f) (w 0x255a34ac4d11c11 0x2dda4cec7ff1af2 0x15d407a49bd865e 0x270e226880c81eb)) (q (w 0x279a3b3c5b10ecd 0x4437a49c5801e 0x277e2678b1293b3 0x1efc3de88d313a9) (w 0x27ee142873493e3 0x13cc27b83131081 0x1bec6ce870689e7 0x27f61e9887089ef))) (q (q (w 0x1e943e582a30f75 0x1e964b38ab08547 0x24a24b3c66b07c5 0x65c0b94929801e) (w 0x18220b9c2bd0572 0x44369835703a6 0x14600180508573 0x270238ac7151475)) (q (w 0x1762025c0030096 0x14ee25f85f70a76 0x22fa4e0cc4b0ddd 0x6841568c1d0b2a) (w 0x1fec1e085c28b2b 0xadc52786510af6 0x136c14d86d10c7e 0x22fe14d86a70a7e)))) (q (q (q (w 0x285615b85390b89 0x177646385dd0e11 0x231e24a8d630925 0x2eea314c3a10c51) (w 0xb5a50bcbb7002a 0x106424b4a29868a 0x13c459285aa9457 0x28c60d98ad4945f)) (q (w 0x10c616984150861 0x67a51dc6ab0e41 0xbb45144a41889a 0x296e00b8bee9453) (w 0x1eea41fcccb107e 0x296c5404a619c66 0x243c5f74a5b820a 0x65400b814514d3))) (q (q (w 0x18343594a71899a 0x29dc05a86b294ef 0x29de60989b5180e 0x11be53b801108dd) (w 0xb244cf8a8b0c1d 0x1ef445687948c1f 0x175c22685f6915b 0x15fe35f857e8baf)) (q (w 0x14144308b110ab2 0x231434f851d04f6 0x9e44fc86090bf2 0x2c442bf46bf82ba) (w 0x193c29f457f82ba 0x141443086bf0ab2 0x231434f88e104f6 0x27e41e286090bf2))))))))) (q (q (q (q (q (q (q (q (w 0x176419e815d04f2 0xc0c533464f8a3a 0x14fc10a833d0c9e 0x231447086770bbe) (w 0x27e41e286090c92 0x14742ec815d04f2 0x1afe6bd8bec8c9f 0x29ca462c42b0245)) (q (w 0x267432588e184e2 0x18740bf81811af2 0x26741014a678c12 0xb1c1648271041e) (w 0x18ac5338197133b 0x18ac4ce4a678c12 0x2e2c44b499d8c12 0x1cfc4c38422912f))) (q (q (w 0x118c6bf89868e7f 0xdf43284a739ad2 0x286440088030892 0x112640d884b0896) (w 0x88e0ce82231561 0x1252225cbf31081 0x180405f4a1994a6 0x206c3628bf1160a)) (q (w 0x29c30640bf88b6 0x294e0c286de8c03 0x29de00a800f1029 0xf9253cc21d0405) (w 0x2fe424b4a898806 0x8d60708234952b 0x2a861de84e51635 0x2a961ba8039173d)))) (q (q (q (w 0xbe42f480391935 0x27e40f28b04954f 0x35620f2cb11149e 0x151c4734ac389ca) (w 0x25dc4df851902da 0xda4262416d9332 0x2c82262c9d709ca 0xa621c3c97d070e)) (q (w 0x1f7c06942999b6a 0x1f7e04d872a8a8f 0x22ba473ca3d1045 0x24bc377499984fe) (w 0x2b762ba89f8937f 0x6c46fd8cad0dbd 0x25ac4a44adf8022 0xe3c17682ee9293))) (q (q (w 0xebe1d7898685df 0x11ae13c846b08e1 0x19fa4b5ca770ddd 0xebc0174aeb893a) (w 0xd2e1a58872875f 0x22bc4c784351699 0x97221ac575038a 0x17e4439cbbf1a3e)) (q (w 0x1f3a57ac1c50c56 0x100c3dc47cf8022 0xf941f383a10e2e 0x2c4e6108488961f) (w 0x361258ac00317dd 0x361a590c4670726 0x2c9600880d3178e 0x2c945328061011d))))) (q (q (q (q (w 0x9042cf4b358022 0x2cde369828b058a 0x91c36a8e1d0da5 0x2cf63698b370b3e) (w 0xb2459b8a430da9 0x21da521c6d3167a 0x1d924f6c9ed075e 0x2cde36980110baa)) (q (w 0x290e3808a431a1d 0x1f8e28687e31c11 0x17cc2868a07177d 0x97431b863510d6) (w 0x18d607986d3038a 0x13944988b8f0955 0x31dc07346378022 0x1b4c5c38ad5133e))) (q (q (w 0x94c47b486b895a 0x281e369801104a2 0x1d741d6897f0eb1 0x2bec53981710e4e) (w 0x91c380863501ce 0x290c0088a0703d2 0x7b4369827108da 0x1b4c164886b0de6)) (q (w 0xeb45b682c8875b 0x1bfa1d6c59f0da6 0x7a42aa84ab1262 0x11b41d686d30022) (w 0xe3c22543ad82ea 0xeb61d6859e8897 0xeb61d682c70da5 0x344a31ac38f06e1)))) (q (q (q (w 0x7a42aa84ab1262 0x5d4369801108da 0xb644cd875890d7 0x12ec3ae83150636) (w 0x1d844998a730a12 0x7a436980110ec6 0x14261208ce08977 0x1f8c26780e70da6)) (q (w 0x12ec38086ff03d2 0x185c30c89510d22 0x12ac498886b02fa 0x442e681e90aaa) (w 0x65c0d981b502ea 0x290c36983ad08da 0x4468941e98b3e 0x12ee2d88704875b))) (q (q (w 0x1ed22d8c9a304b9 0x83c54345cd8baa 0x7a60f486d48c2f 0x1de230cc9ab18b1) (w 0x2c8459a45d58baa 0x16d42db81751ad2 0x35a23f1c6d303d2 0x16bc2728b7d15b2)) (q (w 0x2c8c4c0486b83d2 0x7a43f1838f1082 0x1d1424947e390d6 0x1f8c20c884110a2) (w 0x1f8e0f485b510d6 0x124c24b83d50695 0x26c427486b8832 0x1b4c30b8628909f)))))) (q (q (q (q (q (w 0x213c3384617966e 0x28cc223820f1b06 0x1c14369849316ba 0x2222314c5cd166e) (w 0x38c12388910b16 0x18a41f884210c2e 0x175443586f90b9a 0x16d42d787050fc6)) (q (w 0x7a40ba86d30b6e 0xb1c4cf86e483d3 0x7a60f4859e8b9b 0x355a2eac1b5170d) (w 0x26bc64f842b0ea6 0x1b4c0f4859f0492 0x2b6c16b41e988da 0x1be2236cd6113e6))) (q (q (w 0x185e1f88419161a 0x183e163860f1bf5 0x7a437781b10da9 0x36d42b846298da6) (w 0xb2416383dd13d2 0x18a42cf86d30022 0x18a60f486ef0daa 0xb24163816513d1)) (q (w 0x1b4c0d886290b3e 0x59636a81e90dde 0x140c4e385bd1115 0xc6c23785d10d3e) (w 0xd4c5c641e982ca 0x2b41488067018a 0x2b743c540ad81ca 0xef41eb43538f12)))) (q (q (q (w 0x150c15a890c87af 0xa6c35384db06fe 0x2a142c8437f82ca 0x59415b821f044a) (w 0x1bba112c6511622 0xd9c388436d86da 0x140e0b2869c89b7 0xaa2cfc1651655)) (q (w 0x7bc0f680cf069e 0x18a666d87cc8057 0x5941d085751115 0x114c29286e08ce3) (w 0x2f643c5469d82ca 0xd7e53e835e8da7 0x4540e2821102a9 0x3cc26686fe82ab))) (q (q (w 0x241018015002e 0x1b8c05880b50be6 0x1042d984ab01a6 0x594162820f0556) (w 0x5ec50445b39172 0x5941558263038a 0x16ce14685b28dab 0x3ac4d18a4714e9)) (q (w 0x16cc3798133126e 0x65c02180450e02 0x22e415581530082 0x16bc155c6f702ca) (w 0x34c04a86d48b67 0x1c142db86f30082 0xaae15588b90b66 0x30c20dcc1750371))))) (q (q (q (q (w 0x2ba42d545b38482 0x160e2c187048dab 0x1c122d7c5af0e09 0x15542c444a5894a) (w 0x162e2aa858a8b13 0x1c12255c5550955 0x1594382456f8ade 0xaf60b282bc8acb)) (q (w 0x123215bc165056d 0x594244448d82ca 0x166e0b2859a8913 0x165a2cec1650b39) (w 0x5942cc459782ca 0xede2aa83b68b33 0x14f22a0c1650a81 0x5942e1453d82ca))) (q (q (w 0x17260b285c88b87 0x171229fc1650a7d 0x59424545c582ca 0x121e0b284868917) (w 0x16ea2e3c1650b8d 0x160438245bb8aaa 0x150e0b285428b03 0x12a2372c1651091)) (q (w 0x15544c244a98aaa 0x1f8e0b288008ea7 0x2072325c1650c95 0x2954382480182ca) (w 0xa6e0b2829a903b 0x18223fdc1650ff5 0x594371460982ca 0x20ae0b2882a8dc7)))) (q (q (q (w 0x174240dc1651035 0x5944e345d182ca 0x20d60b288349093 0xc32427c55515b1) (w 0x1554560430d8aaa 0x1b9e0b286e690d7 0x1c12323c1650c8d 0x5945974889965a)) (q (w 0x26162aa8b5c92ff 0x2bb2401c1651005 0x155456b499b8aaa 0x271e2aa8b5a935f) (w 0x2012434c16510d1 0x594445480582ca 0x27ce2aa8c249117 0x17da455c1651155))) (q (q (w 0x155466545f782ca 0x26260b28988940f 0x1b82504c5551751 0x5943ff46e182ca) (w 0x28ce2aa8b608fff 0x23aa27fc16509fd 0x59435448eb82ca 0x24b60b2892c8d53)) (q (w 0x21f249bc165126d 0x59419f487d82ca 0x25160b28944867f 0x11d24abc16512ad) (w 0x59451f447582ca 0x263e0b2898e947f 0x268216ec55505b9 0x59415349a18aaa))))))) (q (q (q (q (q (q (w 0x47e2aa811e854f 0x26b20edc55503b5 0x15545ef49ad82ca 0x24360b2890c9487) (w 0x1c921a0c1650681 0x59406b47258aaa 0x1f60b2807c81af 0x1c1242bc55510ad)) (q (w 0xbc38245858b0a 0x10ce0b28432805f 0x27d23f8c5550fe1 0x15542ae49f58aaa) (w 0x1fa60b287e88abb 0x2ac2090c5550241 0x59457b4a5582ca 0xbde2aa82f694fb))) (q (q (w 0x98a558cd610e09 0x5943a3426382ca 0x27de0b289f68e8f 0x2e92560cb8f0e09) (w 0x5944ca4ad782ca 0x1ba60b286e8932b 0x1d22119c1650465 0x594132474982ca)) (q (w 0xf2e1e5870484cb 0x3412116c5550459 0x15540e64ad98aaa 0x1e762aa879c839b) (w 0x1ca166c2cd0e09 0x1c12039c1650aaa 0x594061418d831a 0x2b6e0b28b4c8187)))) (q (q (q (w 0x1c123a6c1650e99 0x15543d443d987b2 0x10f62aa843c8f53 0x9da464c8c90e09) (w 0x594582427782ca 0x29d60b28a7495db 0xcea27ac16509e9 0x59446b433b82ca)) (q (w 0x88e0b2822291af 0x267243bc55510ed 0x5942b3499d82ca 0x22b60b288ac8acf) (w 0x2d2a151c1650545 0x5943d24af782ca 0x14ee0b2853a8f4b 0x193a1b1c16506c5))) (q (q (w 0x1d9c382464f82ca 0x16560b285948ecf 0x2852224c1650891 0x29b43824a1582ca) (w 0x22fe0b288be94db 0x299a0b9c16502e5 0x59446e4a6782ca 0x15fe0b2857e91bb)) (q (w 0x1c1205fc165017d 0x155441f44318862 0x12de0b284b6907f 0x5b20f2c16503c9) (w 0x1554175416d8aaa 0x73e0e7870485d7 0x1c124a5c1651295 0x5942c849499292))))) (q (q (q (q (w 0x11ae0b2846a8b23 0xd2a1d7c3af0e09 0x59421a434b8aaa 0x5960b28b12886b) (w 0x2f121ebc3d70e09 0x376c37a45558fb2 0x6c407d88a08e0b 0x2f441a818c81f7)) (q (w 0x221445488530ee6 0x6363d7846f1056 0x1aaa3ecc5f30dc5 0x1e0c3bf8b05893a) (w 0x6c43074b118f0e 0x23de07088f68c1f 0x1b42589cd1b13e1 0x2adc40d4b238536))) (q (q (w 0x191255bc46f08aa 0x15d42cc4645922e 0x2cae10b8aec922f 0x115413f84ff04c1) (w 0x18e441344ff8136 0x11c0a4881e8c73 0x1f641014b2d8006 0x18323ecc0e91872)) (q (w 0x1f640ca860d806a 0x30452a47d9808e 0x2cbe03d8dca8183 0xbcc59787d90011) (w 0x20fa179c2ad0106 0x12746a747d9820a 0x1e5c3cc883f8ba2 0x34642824b2f83a6)))) (q (q (q (w 0x2cd62e8869f132a 0x18360a8860d0299 0x2cde3d783fb0f71 0x146c59ac46f1669) (w 0x2e4436f4b3d8252 0xc00881b104aa 0x9e42ac85c49687 0x23cc5a1878710c2)) (q (w 0x1b4434f8505093a 0xedc48c829b0ba2 0x1c01a844505aa 0x5344e885330a62) (w 0x146c59e85b902a2 0xccc0b3850f0252 0x146c094850f165e 0xbde17b8a008ab3))) (q (q (w 0x1ef42fa86c107e2 0x443d9807f141a 0x1bac113859880ff 0xa043de8b6911f2) (w 0x113460684510506 0x1f442ba85d30b8a 0x146c008878900fe 0x1b8c3f787b30f8a)) (q (w 0x16e4237829b0da2 0x12441f884f480ff 0x30343de8b690dd6 0x11bc2ba85d3089a) (w 0x17d22e9c5b90f66 0xfc436086bf083e 0x1f4450687bd05ee 0x146c03f87630ba6)))))) (q (q (q (q (q (w 0x11bc29889d104d2 0xb442ac85b90f66 0x14cc1a6833705aa 0x1f4203fc50f02ce) (w 0x37f41fd88df1376 0xfc450885290f7a 0x1ecc03f87a70dce 0x59c2dc853308de)) (q (w 0x1f1428d8129165e 0x1eca03fc50f0ab2 0xb541db452998d6 0x143c4e88533088a) (w 0x17d601a800702ce 0x59c0a886f90a52 0x1ddc0ae881b0cd6 0x22c3b1415d8a1e))) (q (q (w 0x2d0c3c48861038a 0x59c0a8814d0a62 0x1f1403f815d0eee 0xccc28d8129165e) (w 0x13e203fc50f0ab2 0xfac5d0854514a2 0x20e454088570326 0x53401884ab020a)) (q (w 0x1f420aec50f02ce 0x12ac3b189310ba6 0x12ac0458bee87d7 0x2dcc366859689f3) (w 0x1b8c49b85750fde 0x2a3c51187d1099e 0x13e4074808b0f4e 0x27ac3c48ba103ba)))) (q (q (q (w 0xd3437783eb0022 0x11bc0a282d1066e 0x16ec4e885330a62 0x59c094851b0006) (w 0x776287807f0956 0x332046c08d0fb1 0x30cc534406780ce 0x14c425584c70a8a)) (q (w 0x1fc0ee8167029e 0x22843c4434d8a1e 0x1fbc2cc820f0432 0x19c60685c30dae) (w 0x2e843e884cf0aea 0x41c0048ac30dbe 0x1d8c1a6818501fa 0x14cc2988355011a))) (q (q (w 0x53c136826913a2 0x146c3d981dd02a2 0x776287807f02ce 0x2efc12e820f1239) (w 0x24ac35c862b0bf2 0x95456180e90fa2 0xd360e281290362 0x7141a688610f11)) (q (w 0x11140ae839b0ec6 0x274429880350bea 0x16e40a8814d0eee 0x59c287812903ba) (w 0x2b0a0a6c07f0666 0x131a0aecbd1030a 0x17c0fb418594a6 0x1c4134826b049e))))) (q (q (q (q (w 0x2340ae82d50b12 0x2e842a28c330012 0x12ac0a7818509d2 0x544299853100fe) (w 0x2360b3850f128e 0x245c3cf89950f71 0xb0c10786e30fde 0x534094851b011a)) (q (w 0x1514267815d0b72 0x1fc255814f030a 0x251c0a882690a62 0x1fe23781670a1e) (w 0x1fc71d81670c19 0x129c1ec407f8a1e 0x14c0a7408d8796 0xe241a4873b06e2))) (q (q (w 0x1fc0b3850f0a66 0x1ddc402877480ff 0x59c03f8530829b 0xb1c51e407f8a1e) (w 0x134461e414f832e 0x15041dc853e82cf 0x7760928234830b 0x1ddc3ba8e090ea9)) (q (w 0x9a67048756846b 0x9ae3b98c150fc5 0x9a63c382690f11 0x1de43b985e10ed9) (w 0xcce0e2864a8587 0x2fe21a6c1c514e9 0x134377435581a2 0x29721e5c0090773)))) (q (q (q (w 0x5ba1ecc2d7069e 0xb5420983d3178e 0x11944d8849507b2 0x199c37143eb8156) (w 0x1dc00d4445961a 0x92424b806f0622 0x124a00dc8c50856 0xe2c653406f994a)) (q (w 0x1be0378b7108d2 0xc466c28b5717a5 0x38462f81ab1a29 0x13a61d08ada8717) (w 0x13e63be89b304d5 0x138a287c13f1aa1 0x4f42b84529833a 0x65c62f413d81c2))) (q (q (w 0x14ce3ef87828a63 0x151639e809b0f71 0x24822acc84b0915 0xb2c08543a7874e) (w 0x348c37e42cb8022 0x316c203833e8b87 0x19e4368848b0912 0x4a45cd81fe8913)) (q (w 0x17cc4a682630566 0x71441588530dc6 0x1e540c687328ba7 0x17d6237861e831b) (w 0x17e413f894d0de1 0xe8443f809b0cea 0x203a306c0110dda 0x187e22287b9043a)))))))) (q (q (q (q (q (q (q (w 0x1bc235fc4450e2d 0x21ca30fc6bf0c3e 0x51c25546bf838a 0x39c08388fe828f) (w 0x205425546d7800a 0x15662ac86b68dcf 0x1bc458681c50cd9 0x41c0ca466d87e2)) (q (w 0x373c37e46b7809a 0x379459d8a268fb3 0x20560d781ab0fbf 0x2241ccd9f0f85) (w 0x14c5f748578d6e 0x8641d548739a96 0x23162b080089143 0x289246fcb491035))) (q (q (w 0x25a44628bbd028e 0x22740838a70828f 0x2272462c0d30956 0x51c06988c514ee) (w 0x23e60838c36918b 0x393247fc1b1058d 0x23fe47f8b5f1a12 0x342407e84ab10e5)) (q (w 0x23fc073804d1412 0x12aa439c8c50516 0x62416348ff8b6e 0x21cc02688ff17de) (w 0x2fba0c4c147118a 0x21ce026814711fe 0x227413781d117e9 0x22f2462c18b009a)))) (q (q (q (w 0x240388203088a 0x17cc2d386f107e2 0x11bc37c80e90dc6 0x7b60f681f50b72) (w 0x1e0c3958455115d 0x115403885dc83eb 0x177637187ef115e 0x15d42ee80711105)) (q (w 0x11bc37c86e30fde 0x16e40f6870717ea 0x39c46282710c26 0x11c43980fd020a) (w 0x172a026c189009a 0x192415b41ed92a6 0x1c461f45dd8c12 0x2d4133885690e7))) (q (q (w 0x1e3a133c0d30162 0x80c3b4485786a6 0x1b8c3f785f30b32 0x16241698a23099e) (w 0x17c12781f70ae6 0x7b4004807103a2 0x3a42db84ab180e 0x2c3a083c969020e)) (q (w 0x1b8c33385b917fa 0x12ac60388730df2 0x2dfa083c1070b6e 0x12ac08380e7192a) (w 0x1340a382670b6e 0x2f440dd41078312 0x7b62558c670326 0x7de547882d119d))))) (q (q (q (q (w 0x41c2db88f903d9 0x296a0c4c04d0312 0x1340c481050dce 0x26d4026c6ef028e) (w 0x24c472860c820b 0x24e37782450cda 0x3a404988a50eb9 0x7cc03080bb1326)) (q (w 0x20ec162885b04e2 0x1bbc03b80950b6a 0x24c05389528127 0x1be408286f300ee) (w 0x2f0c4b94093809a 0x51e22a8438820b 0x263c3f485bf15b5 0x2f8a0c4c1c50742))) (q (q (w 0x9c435f41ed9646 0x2bdc3b541f3841e 0xf9c37c424f8ef2 0x4145e1876a84cf) (w 0xb4e32a8a86820b 0xf9e37e8da90915 0x36a42fb45898cf2 0xf1c1e484928c1b)) (q (w 0x261c5bc43c990e2 0x23c41e8497092a 0xfa424b466d80ca 0xfa61e489290cda) (w 0x194248843f17fd 0x12ea21fc3e90116 0x10fc5bc83c7076e 0xf241f4808b00ca)))) (q (q (q (w 0xf1e40f86ee876f 0xc9616a83250769 0x206c33587d907c5 0xe6c1ab81d30df2) (w 0x19445343b5876e 0xf265948910876f 0x2c9a1dac3b507da 0x255219ac3350092)) (q (w 0xcd21f4c3b5065e 0x1941da807b064a 0xed403b83b707d2 0xcd60e2892a864b) (w 0xe6c16c83ed04cd 0x99c484837484cf 0xd5c0e9881b0cd6 0x24da032c32500ca))) (q (q (w 0x1eac5b741d39a26 0x129c6734267851e 0x4461643258b5e 0x23dc29589d2876b) (w 0xb221dbc127036a 0x187a1f4c1b511ee 0x249c00443ed88de 0x7bc01586ac887f)) (q (w 0xb445b88ab28057 0x2542b341ef85aa 0x2fec073461f84e2 0x22dc336c99f0592) (w 0x1b9e18a89768d5b 0xb140cb82710b21 0x23ea3d5c20f0592 0xf146a2481f91ee)))))) (q (q (q (q (q (w 0x27e40f68aed0d52 0xd7e1af83609077 0x20f611880150419 0x28da439c29f0cd9) (w 0x229e56888a580ca 0x2e4c07348c5963e 0x3ec32689e891f3 0x55c09d40fb8362)) (q (w 0x242620c88a48277 0x11aa0d7c1af0325 0x1044f3491787e2 0x1e363c688a49233) (w 0x3fa386c70d10c5 0x15cc56640ff907a 0x2b6c3258445107b 0x23fe47f8e3a923b))) (q (q (w 0x1e0207ec0fd035d 0x24ec56241af887a 0x248620787e2887b 0x3682288c0e10a21) (w 0x10c2f349478fb2 0x88c2f74043808a 0x364a111c2a50892 0x16d45fd42a586ee)) (q (w 0x267c1648a7304a2 0xe524b4c1b10022 0x33b43774973861a 0x26d632286ee932b) (w 0x30a2cec4d10b39 0x1e7a061c46f0fb2 0x206a4a5c46f1296 0x11bc304481b88de)))) (q (q (q (w 0x275c57287528c13 0x27461fe848c9377 0x284622d827f0e15 0xea2401c46f1005) (w 0x2ce21d4cdf9013a 0x4540ef4a2785da 0x19242fc86e50756 0x1a6426f4a3788de)) (q (w 0x11bc33189a089bf 0x1a662378b2a8cc7 0x63e0c787f30581 0xb063cd88b10f99) (w 0x1fce23780f314f1 0x22c65e98d3f118d 0x5fa0c0c46f0301 0x11bc0be417f88de))) (q (q (w 0x60e237818282fb 0xaea15ec46f0579 0x11bc15b42bb88de 0x8062378200856f) (w 0xeaa101c46f0405 0x11bc0ff43ab88de 0x816237820483ff 0x1f8a405c46f1015)) (q (w 0x11bc4e447e388de 0x272623789cc9343 0x1b02407c46f101d 0x11bc32546c188de) (w 0x200623788008c97 0x1fea14dc46f0535 0x11bc41047fb88de 0x27362378a969043))))) (q (q (q (q (w 0x20aa371c46f0dc5 0x11bc2e8482b88de 0x212623788488ba3 0x185223ec46f08f9) (w 0x11bc321461588de 0x241e23789068c87 0x2012409c46f1025 0x11bc445480588de)) (q (w 0x17de23785f69117 0x2e9a370c46f0dc1 0x11bc4574a5188de 0x177e23785de915f) (w 0x24b2354c46f0d51 0x11bc49b492d88de 0x11ce2378472926f 0xb724a2c46f1289))) (q (q (w 0x11bc2ed42dd88de 0x2436237890c8bb7 0x1782362c46f0d89 0x11bc5f345e188de) (w 0x1fa623787e894a7 0x178a089c46f0225 0x11bc40645e388de 0x29562378a54901b)) (q (w 0x27da534c46f17a9 0x11bc4fc49f788de 0x29c62378ad693f3 0x1ba253ac46f17e1) (w 0x11bc3a446e988de 0x1ce23780728e93 0x2bb2367c46f0d9d 0x11bc27a4a7788de)))) (q (q (q (w 0x2a062378d2c89eb 0x26724acc46f12b1 0x11bc456499d88de 0x2a3e2378af6915b) (w 0x14ea3d2c46f0f49 0x11bc1b1453b88de 0x1126237844886c7 0x167a4e1c46f1385)) (q (w 0x11bc50a459f88de 0x22fe23788be942b 0x1c520b9c46f02e5 0x11bc533471588de) (w 0x237623788dc94cf 0x12da05fc46f017d 0x11bc62144b788de 0x10d62378434952f))) (q (q (w 0x79234ec46f0d39 0x11bc11241e588de 0x19c62378670844b 0xd4a2aac46f0aa9) (w 0x11bc56e435388de 0x140e23785029587 0x7d21bfc46f06fd 0x11bc06041f588de)) (q (w 0x74e23781d28183 0x2662450c46f1141 0x11bc46f499988de 0xcce237833291bf) (w 0x174a222c46f0889 0x11bc13545d388de 0xb0e23782c284d7 0x7b22ebc46f0bad))))))) (q (q (q (q (q (q (w 0x11bc41f41ed88de 0x17c623785f0907f 0x215a0a6c46f0299 0x11bc2ee485788de) (w 0x13e623784f88bbb 0x93a0c4c46f0311 0x11bc53c424f88de 0x20ee237883a94f3)) (q (w 0x6ba48ec46f1239 0x11bc49041af88de 0x1836237860c9243 0x251a566c46f1b41) (w 0x11bc274494788de 0x13a66e1848688df 0x2b5e304862b0405 0x1d2e3b286ef0e96))) (q (q (w 0x2b20ebc01103ad 0x444d240ad800e 0x273e00889ce934b 0x35a21eac38f07a9) (w 0xe7c0884adb9642 0x41e32281068223 0x151a1cfc0110d95 0x25b43814547800e)) (q (w 0x2b7635486f48d97 0x6ea446c0b71119 0x43a090c0110242 0x376c1d5410f81c2) (w 0x1b1a576c6090c92 0x1b643e846c78fba 0x2bde3b187890eee 0x206a58fc3770bed)))) (q (q (q (w 0x23dc49e4b218cd6 0x344c40286fe91ef 0x147c34b493d8e02 0x147e2a185410232) (w 0x192c40d855b12cd 0x80234bc21d09ea 0x156e10c859b0ab6 0x259e27288151375)) (q (w 0x97a4ddc31f1665 0xaea591c25d004a 0x2ae42e44b279ade 0x24143c44b2984fa) (w 0x1e7c10e8712920b 0x154c09382509657 0x9460d882c9133e 0x254a2a9c0150011))) (q (q (w 0xacc12e4b339276 0x18242f985f91576 0x25fa59cc1c50dc6 0x43c4974b3b889a) (w 0x2fc354410f82a2 0x9c462340bf850a 0x71404a825d01a6 0x2a22497c12904c6)) (q (w 0x1d921f0c71f07c2 0xc142704aa99552 0xaf42b481e1060b 0x138631f86790576) (w 0x2bfa258c4b10abd 0x11222aec4e50aba 0x1382224c1c70002 0x5862a1854102c2))))) (q (q (q (q (w 0x1b7a2b4c44d115d 0x21562d788b710aa 0x21544d2802b0589 0x2432015c8b70b5e) (w 0x133c3838c1b081e 0x443788d230056 0x3904274402b805e 0xa6c33c802b1b52)) (q (w 0x103c27a402b8976 0x44378870713e6 0x20c21e402b8056 0xac21ecd23081f) (w 0x13a60e282048057 0x7144c788e10c95 0x5ac06880ca90ab 0xec457d80e7058e))) (q (q (w 0x36a44e640cb8106 0x1bdc065865507e2 0x28741d8865d0e06 0x32e0158d23087a) (w 0x344c068c62b0409 0x1bcc5048609038a 0x242a385b915f6 0x32c05589c50976)) (q (w 0x20c50e8bf50dde 0x443788d230762 0x24ec480402b8056 0x1bf401586ea8197) (w 0x1df410e880e8057 0xafc5b2885a887b 0x2afc20c87cf133a 0x125a15fc1750926)))) (q (q (q (w 0x1e344a4887106aa 0x1bcc42a82bf005e 0x25405380b7006e 0x1c0eb80110de2) (w 0x26c15f40378056 0x1bc425d88c90df6 0x34c024802b0022 0xafe05e86f3006e)) (q (w 0x1bec20c8a7305a5 0x192c04d820f1836 0x1bcc15f81c510aa 0xac0ba80110de2) (w 0x106432a8afa857f 0xb4e1078c1b058a 0x2324249841314b9 0x1bcc37682d30666))) (q (q (w 0x34c0248029057e 0x44378802b006e 0x104c6028a5c806f 0xb4e6888a68857f) (w 0x2c5c0da886309e5 0x286420b84190f82 0x6d61c78841157e 0xe7a1aac21d0bb5)) (q (w 0x2442209c7cf0aae 0x15344574037806e 0x7b42d78700882f 0x9c437d84170a9a) (w 0x163c3e7828f0e06 0x22ba279c03702ea 0x192c0de826f04e2 0xbc06984470062)))))) (q (q (q (q (q (w 0x16e444780b5157e 0x153600886f1043a 0x155e044805501a5 0x1bac279854d1221) (w 0x13ce01580370b72 0xf5462289ed072d 0x106424989a7092e 0xac01b85b90e0e)) (q (w 0x30a42a343d589e6 0x1bc16280550062 0x2e0c054828f16b2 0xdc0ba802b07aa) (w 0xf563008910806f 0x13ce18689ed0695 0x13cc38389990dd9 0x19141ea86f3075e))) (q (q (w 0x111c24b80370dde 0x222a6c02b0926 0x14c4218b9d0442 0x6d445280890ac2) (w 0x191401580110a9a 0x1bb2110c0370dde 0x197637d854d8ffa 0x1bcc24a80c9005e)) (q (w 0xf5420c87070c8a 0x25f445a80110de2 0xac01b86ef0442 0x16bc2da865c8193) (w 0xe7c0cb85df0e02 0x3241bb83910e06 0x88420c897d0e0e 0x4437883d50de6)))) (q (q (q (w 0xdc37786450056 0x2f2c06886088057 0x252471d81d6806f 0xebc43888a500ea) (w 0x1d620d84970926 0x121a064c0e90409 0x15ac16340d19b52 0xae03d802a8443)) (q (w 0x2fb21d7cbf50ddd 0x246c0ca456b8c4e 0xfac24941938326 0xac35d43eb88ca) (w 0x1ec04583eb0c4f 0x1e3603d868e8cbb 0x197632e87fd8056 0x229242dc105131d))) (q (q (w 0x154451e486387e2 0x21ac5b848c9832e 0x25f45e98493005e 0x24ec457802e90d7) (w 0x224383800904f2 0x23863798083088e 0x106c053803d057d 0x126420dc009007b)) (q (w 0x11a604484690106 0x126624b802b0d79 0x11a624c8469194d 0x126603d8abf16c5) (w 0xbc27988e10de9 0x1ec01482bf0932 0x2444053893b199a 0x189a15fc4690056))))) (q (q (q (q (w 0x1ff432e82bf00f6 0x11a60d088dc857f 0x12664c782b30665 0x1a603482910189) (w 0x13f2062ca150b31 0x1bc42ee864b04e2 0x1bc410b82bf0116 0x1ec37586f50116)) (q (w 0x2d40698a3d0062 0xafc32286ef0056 0xa4604180890012 0x16e4279c86b194d) (w 0xa4403d862703de 0xae015878d057e 0x17220f7c2170405 0x14fc06f848302b6))) (q (q (w 0x2af45b383230a7a 0x16f429e42918af6 0x165c1488385101a 0x1a9c361821b0426) (w 0x20ac14d890d110a 0x1584377421b87f6 0x57426281908523 0xb6436a41918362)) (q (w 0x19410183ef041e 0x131658489a0857f 0x13f657d80a70a8d 0x2e005800d1009) (w 0x36012802714e1 0x29da012c0431269 0x6f427b453d841e 0x165e3a086ee8af7)))) (q (q (q (w 0x1ee22dec2790d31 0x9e43214627961a 0x191613a81128c87 0x29da32ec2750dc9) (w 0x89c3f187fb0b7e 0x94612886ee8d7b 0x17cc333855b07c5 0x9e42f1455b8fde)) (q (w 0x1b9659d87708dab 0x27323a0c0e90405 0x36c710877f089a 0x199c222847881b7) (w 0x1b943b944798dc6 0x440d485108dcb 0x55615881548a23 0x1a2c191809d1289))) (q (q (w 0x20ac4928df9093e 0x199c2ad86268f1b 0x8a2adc66714f6 0x316c1c083f307f2) (w 0x1b02011c7db05be 0x1b02313c7711012 0x6ac09e47ef87f6 0x1e5c2f087c6827b)) (q (w 0x249455487a88357 0x134c32847a99056 0x21ae63586fa8ffb 0x11c2470c3a103d1) (w 0xa6c31f84bf02aa 0x244c480c82b10a6 0x249640482c29237 0x237a4a2c3a10c09)))))))))) (q (q (w 0x9e441d45938b26 0x86e268821a9077 0x1f2c3e883810dd1 0x25263cf87b90faa) (w 0x1e7a424c8490f3d 0x28da4becc5b0466 0x4cc304899d8332 0x6024e6c279097e)) (w 0x29da0c1c18307a2 0x73c10783d1820a 0x1cf93b2 0x0)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224851335921670),(5,517972787932028935),(6,58830448975883),(8,1581239),(9,8523413693231168536719),(12,70730646931628243549544618),(13,1121520017106018457),(17,479173070185680136428511368532915827367968),(18,23878683248332630254567439),(21,1761313),(23,995415378846400626),(27,69521499588894111855689775),(29,136901748514995),(30,8302012232499696214155),(33,1751943688910684175),(37,8486434621845811880075),(38,8523359635189950996526),(40,8634008573885799587975),(45,28110587807869520008265734),(46,916177787583101432530488442964),(50,1728719),(51,66497856869814173953056908),(52,6899897521421925163148),(55,123709488226461),(57,70730646958599258543751206),(58,1013428126611611762),(62,1117019163707097185),(63,1941675),(66,118209782038662),(70,75264524655616365983866994),(73,39050758142697021502745974913891196974),(78,1824007880823758854),(86,102816485187731),(87,6899906541816393212043),(89,1035928528602734689),(95,436884900130562074),(96,9150404799259365212192),(97,8264843990133142904864),(98,7708246677015707570782534862602296),(100,170435509936178),(101,113809990762639),(104,1585386922112122960),(107,9150666050926625734753),(109,4868288394206634067020404377264153),(111,222104838832168),(118,31131758528153741401669642),(122,111830102944383027137437751),(124,279806186981668449480836743208),(125,9187564045425672986799),(126,1085494515534733454),(127,1121499123834781831),(128,1040455771018895529),(129,11585037199187814793263),(130,105565599793213),(131,74961924054142260266500211),(132,127005942538378),(135,4746653355894328169277149863297158),(136,8892384585908045013126),(137,6125540257300004097690147737665578),(139,33853797224871843798065196),(143,74962256293718162583183475),(144,72542412189929220768890995),(145,1013428676367556761),(155,2170443158975077753019965922172934),(156,32038452888361113923944458),(157,32038784983802034270830602),(158,8892366574258851537069),(163,12765664862997775097882),(165,102266259734699),(166,70730646787462470421659686),(167,131954012201007),(170,6368961373794592712843636861444142),(174,75264524655623515695079595),(176,4594454426482128090202614201080816715860148256),(178,12987489698378708353056),(179,108203325485551235583762470),(182,581894387828575625393760166003),(183,8117486213078185050250),(185,792352958149339777467081490464),(188,8486484144393913065499),(190,1360113478899417126),(191,1360113478899417102),(192,1360113478899384334),(193,747788327911460495553596801038),(194,7464223873909382567510261274902572),(195,97318255845422),(196,4243161012352003268634),(198,72543814300120753309450336),(199,777484682131209767372269772850),(200,616566985978867840576239706287),(201,833264898855452814),(207,114861530536284879497953360),(211,4132304886632685076520),(213,72544035606949261717733408),(214,136902151102633),(215,579421832738861276574572347418),(218,1085491219684516033),(220,1080961228892078127),(229,34456378341592113233592338),(230,9187460449436949430387),(231,4888632700813504772410860840566816),(233,1035927973074952234),(234,119854485659731),(235,106115355795602),(236,56826413423925238221193362),(237,569508639911113083534869594227),(238,1053970418393014441),(239,6368958884011645846577117779017768),(241,594278926746589214411564908576),(242,123616834501677389017579552),(243,106115490029747),(244,4243233075995502854223),(246,62129588371516),(247,1396151622304055321),(248,75264192533143952200892568),(249,6369444195499552513718124802433079),(250,65893541421349664530628668),(251,75264524642109967228846195),(254,132503030833198),(255,1396146674501828646),(256,170428060852274),(257,170428060852262),(258,170427993702438),(259,594278926599015239825683587153),(260,127005875298350),(262,1121499123901980838),(269,36574175471427284665557025),(272,869291496851218598),(273,1967619060520045218664445557080089),(274,517290348698303259407778375541522428297268),(276,10335903790),(278,7505070978810781986962331767668786),(279,7933036814229268684846),(281,12987052816778924843040),(282,7261682063565781206096727329161263),(283,8707921675161204768911),(284,106114751733806),(287,1035945575932190859),(290,106114617516185),(293,1121523315305160857),(295,72542633564303475236790304),(296,74962293083605374415863854),(297,1116994424628682904),(298,96768768655499),(300,4169446096402129739835),(302,1414163272303001642),(303,1414163272303001626),(304,1414163272302936090),(305,517946396431958042),(306,106393515591103980252037152),(307,58337570698430879232106642),(308,7261682063566002567025611843829807),(309,67707889516590669651984416),(315,409863304178384925),(317,1414162722278776874),(324,1711499806977523772),(328,13892739118),(332,75264524642091273853288628),(333,413),(334,28724166703),(335,106114617548957),(336,15436816583),(337,871584749544235018415329902624),(338,932353984046964811),(339,517289347619380263718387602280466688049181),(340,9150422813657874776121),(341,7600927850414807048207),(343,8486466157489234174016),(347,1441187618913452080),(348,28992725175),(349,1441187618913386528),(350,1441187618644951072),(351,7261870236195257180381788319965222),(352,827016490425814930981164548110),(353,72543814246066556087255072),(357,869298093853827206),(358,9187564043226246914162),(359,34457559077345613054541851),(361,91282533493061171328442382),(366,8855473049823051710520),(371,114856808354500720858873916),(372,123708951306375),(373,8523409193480435769459),(375,8892371098751481864399),(377,8523413693778843148343),(379,569518312498405754068088193139),(382,1085468127255666827),(386,36271648864110448331882540),(388,990878239617548315),(389,75264635318065312367788238),(390,136903225057395),(391,14757935755252007075892),(392,136904298848413),(400,32039633637626512138633226),(401,222656742391880),(402,1099004767009914994),(405,911196413097301898448935321647),(406,129206509297839),(409,63225878478903),(410,13651135613327402033207),(412,9187564045425673248975),(413,15054128484548048707616),(415,940869492838205937824014409800),(416,1711427238203187229),(417,15200626076826045120544),(418,113813212414094),(421,9187559534127987933299),(422,4243233054552609906714),(425,72544183117861903179186236),(426,4464621029226359218201),(428,113255134060559),(430,1504246261309063238),(431,826971452515142071626267508750),(432,1504246261309030414),(433,32342566095827116572925966),(434,123160135155913),(435,123155503390753),(438,1121528812326428718),(445,1657386792259280973),(447,36574175403863393710907425),(449,9187564034978970435768),(451,8670983143871089336518),(453,75264524664630714949877933),(454,9187564045424532250829),(457,132506252378321),(463,9150454357554413928600),(465,9150638968851158327395),(467,2332742051094473960094833853136902),(468,61479127544630898358499888816437026822),(469,1441187618913452064),(470,126456789590055),(471,9799065646),(472,136902151151773),(473,1053944579802603566),(474,7121289991998250762394),(475,1085480223091663017),(476,9597673518),(478,1121528813870252205),(481,981886983817895994),(483,8486322022506594091054),(484,14430101702),(485,80273946525742),(488,7084387479601428234272),(490,14429839517),(491,75264524642104469267742834),(492,66498742439654141279289496),(494,136905372475561),(495,1072111691360831840131811246127),(496,846823530906807084782120206423),(497,188022394642514),(498,188022394642502),(499,1585390228767113248),(500,132506856202409),(501,1013430324896702616),(502,74961444416261848979669079),(519,14430101661),(521,74962256122559383758667928),(523,702628070041542716),(525,68010084208637511386415238),(529,132506252443801),(534,136903761952921),(536,9187514494833447780466),(537,463901001343385614),(538,4464630029826665177143),(539,1558296054712647754),(540,12765664863547799822362),(541,1558296054712582170),(542,74960263522864768336977945),(543,869294244422041734),(544,1121523864255864985),(545,70729023460508926341406892),(546,63228026224727),(548,19109620058468685349271497615656173574),(549,132506252337328),(555,224306882388040),(558,1013427026764472460),(560,85772108046369),(564,4169446081556575084591),(565,940931153109909556066077073440),(566,9187564034978500583605),(567,522480784801194034),(568,1441187618846343200),(569,63778184716348),(570,12987624806367529459744),(571,12987052816778052313120),(572,8486484171882576412759),(573,12765628834750780792858),(574,940931148387079202435282509884),(579,1585320401323098192),(580,8356639990833715725402618168868889),(581,1585320401323032608),(582,1585320401054597152),(583,11806425149670160719904),(588,4243043903368260231194),(594,129208120270962),(596,15436898419),(597,15705333875),(599,869293695404580910),(600,111829918476949987696984103),(603,299615947804099218073278840870),(604,108202698242195238399959087),(605,1794162),(607,35738087718944),(608,132502896615563),(610,2150175605860860247288640896040987),(620,13208413748962376736809),(621,1008911879848075288),(623,15053047625036465766440),(624,560805281397815644977811022260677948833824),(625,7261399777570449922909246547361830),(627,1085496168560730313),(628,1396179110363324454),(631,1540284404713701401),(633,1013429777355866269),(634,544999332492271641),(635,13651707627107141738546),(636,614085967375191324306421792800),(638,7121253952754327683211),(639,114860719424477891580616733),(640,8301976199303757439023),(641,11806425149670160793647),(644,136904768495797),(646,11142297321521979711530),(647,932341891634405515),(648,1058472369222705325),(655,61146921975065359761710769291420704816),(660,487304290122605574295806762269036482232358),(663,9187564032779745624237),(664,1121528814205984817),(665,8043645193032022056987),(669,4169401060404111040544),(670,101709188136992),(671,1657386792527921200),(672,1657386792527724592),(673,1657386792259289136),(674,9150566931048664883227),(675,6936786505969716887691),(677,1585320401255989280),(678,5755929149780317921335),(679,123158188490785),(681,11208376458),(682,11142698207314119540750),(683,968387181260521610),(684,1670888794243072032),(685,8539508527291192037313336746631223),(686,9187564043223495475315),(688,13892968595),(690,16443531378),(691,481918149437284378),(692,544998783340732476),(693,869296994744909995),(694,11806425149669288181789),(695,15235178610),(696,8486322025807343861928),(701,13651707627111436935255),(703,297140067983800868063471370289),(704,136905641074802),(705,136905640812658),(706,8338887703498350567538),(707,1121531011081502901),(708,1855606206409343008),(709,134704402956403),(710,136905372475549),(712,940945655496914586780666634288),(713,34759827389702573031243782),(714,36574175444396339576037408),(715,1121523314097201198),(716,1693419988130267192),(717,1693419988130136120),(718,13872496541113814548536),(719,62129386946608),(726,9187577554574884929689),(727,1925234),(728,6368825186185023938097789209231366),(729,136902151200949),(733,128657491705971),(734,292766415063351321),(736,123709018439833),(737,123155772538913),(738,208914994790460),(739,208914994659388),(740,208914457788476),(741,1116998272919207993),(742,106114684641448),(743,8633760840166997958711),(744,424),(745,433321934859523318918655778842),(746,132504104542361),(747,53332421509152),(748,59379802447931),(749,544997684231733304),(750,35738154893360),(751,62129588273200),(752,508960090113040416),(753,96722588789153246367678496),(754,113643491624268673533354039),(755,213856219643910),(756,8486466158039661658246),(757,222652312666118),(758,213308745809960),(759,224853617901608),(760,11142315338119445266446),(761,3449143),(762,72544183262030423676157994),(763,53332488618016),(764,3547451),(765,1121528812863414441),(766,3186971),(767,3350811),(768,11745337483),(770,4464630029828141572125),(771,218256548134952),(772,432),(773,3187043),(774,119853277642784),(775,1085496166010282159),(776,614088989948012807706455433368),(777,103916399558813),(778,616566985867583820107105140768),(779,12618694466434170249307),(780,981886983818297482),(781,11142342363015744405542),(782,3547439),(783,851265548905308207),(784,11437526296992653131814),(785,3383607),(786,12282052742),(787,614085967375191324302462369824),(788,9150666053128802877545),(789,3547447),(790,36269877760486248263516184),(791,3350841),(792,3383611),(793,15200986373594341408848),(794,1085491219147604110),(795,75264524655623513480536238),(796,3394610782212584783901),(797,9150449853955188408377),(798,8486466158589753491595),(800,1950155949793042464),(801,36574249190831991028121632),(802,411078048215947592297046454630857218318378),(803,3383355),(804,3547457),(805,3758546994),(806,9187564045425672847533),(807,297139765530791377438882824240),(808,224306009833544),(809,9187564044322335940742),(810,136903694753961),(811,1080992568462647392),(812,8634040080387332194393),(813,3514703),(814,11806208973588706730016),(815,3187027),(816,109411771653779054783848495),(817,74962256118053581148258392),(818,4243165518152533098566),(819,3449175),(820,4243043903368327520288),(821,3514711),(822,8633945523490546639020),(823,109411956121219791879364655),(824,544998783407841367),(825,3514715),(827,1441187618846343216),(829,8855419053355559501905),(830,106114617417881),(831,13355951674954057736271),(832,1396217597028425783),(833,3285347),(835,129204093018158),(836,111228887008355488753393767),(839,123158188458017),(840,3449191),(841,3481959),(842,886401642377635721902182293551),(843,4464630028179209642009),(844,292766964819165209),(845,74962256266689967145156760),(846,63779258458189),(847,3481963),(848,1540279456911450119),(849,33853944816845430664527916),(850,579425459663930110099156189318),(852,35738154827808),(853,13355924648408021327914),(854,72846414577304898322686109),(855,103915594293390),(856,3383667),(857,1499274),(858,3449203),(859,127005338452103),(861,105563586494497),(862,4464548963384440389657),(863,6369444191570174390306302847287351),(864,53332421574688),(866,53332219789341),(867,8080651302515938771098),(868,1040449725315760270),(869,1080899648723738656),(870,1824024375511933004),(871,74962256262181963698995232),(873,886437612163876186140134916160),(874,96722588789153246367670304),(875,8892371074009718390919),(876,11806461178467112640544),(878,75264524637605818181296335),(879,1085496168627437740),(880,7785513052),(881,420),(882,554663030919726118206280515616),(883,114363102257227),(884,3948067152569081397327),(898,136352328237113),(901,36574249231379233027620896),(902,71032915311550745426919631),(906,4543789635498434097596882393235481),(912,109416642166234889975349290),(914,103371644007129452095668311),(925,114363102224523),(927,132506252435609),(928,170435509944375),(929,1080970025790406703),(930,69521389070625237620080840),(931,96723215973921764250345504),(932,126458199212111),(933,8855473083362115977272),(934,96722920708922994317451296),(935,63140195989465449921024832864002646063),(936,113811266027566),(937,1121523865061326963),(941,9150548930945954291766),(947,864753807128240192),(951,14020070494802197045277),(957,616564870211051010642616639692),(966,1282437145588709873867428248958618970114752518),(974,7505070978810781986970028349177906),(978,1080959572443070496),(980,4868357730336064831845895062315120),(981,114861530536289277947248697),(982,1067469673812541582),(987,827014676889565655717609332750),(992,1085495068377948360),(996,106114617548942),(999,9150666030585996492952),(1001,59487983428382150590640564383324520527),(1003,8855365002463449587776),(1004,123155503587415),(1005,100949475365906288218857546),(1006,14832836817),(1007,9187564043225642926248),(1008,74962293200719307437859016),(1009,53332488683552),(1010,9150621011627119288416),(1011,9150621011629736509529),(1012,517964540790104090),(1013,9150666047626010296409),(1014,111829881547431942942285874),(1015,544988887333396512),(1016,1117005965138223182),(1017,11437526317883374034969),(1018,8855274878243026100282),(1019,83571004416057),(1020,9150548933144977547322),(1021,66528238829624),(1022,15053052128636160344140),(1023,32989308665882),(1024,66524144877593),(1025,53332220182560),(1026,517972787932479526),(1027,9150666047630171045977),(1028,9150593984536695742522),(1029,35737349390365),(1030,544988887400505424),(1031,66528171720760),(1032,977397681265098894),(1033,62129588469840),(1034,9187564043225642967215),(1035,100616656707630),(1036,11806425149669892284448),(1037,428),(1038,9187564043225643262066),(1039,74962293200719305894133932),(1040,4464634545524142047297),(1041,11142315338119512449038),(1042,113812808974422),(1043,1414180314733232157),(1044,1085481323408703627),(1045,416),(1046,75264524642109967430238414),(1047,517290349550164463064450039035320150122540),(1048,13577348635934796931113),(1049,103371644061172647422779471),(1050,114860719424482289627127837),(1051,1504253408134668358),(1052,1117015867520909405),(1053,36271980955053267146465312),(1054,136897050124345),(1055,517973337956999210),(1056,132506252411087),(1057,13892968602),(1058,132506721984685),(1059,819733752497750062),(1060,74961001415156162498355282),(1061,3514721),(1062,616566985867583820107105132576),(1063,9187564043225978830963),(1064,132506252411081),(1065,3416379),(1066,869257953960976410),(1067,74962256307210263055564860),(1068,10537361542),(1069,58035302232922388087365658),(1070,1121530461929537689),(1071,3099395317540793450536),(1072,35738087735338),(1073,127008023109721),(1074,616566985831266862540575596744),(1075,131957301846209),(1076,3394610777814538248221),(1077,12618554794364931596367),(1078,8264798949191549976654),(1079,113809252540550),(1080,123709286916303),(1081,8633945523490546639005),(1082,7600743172038122463310),(1083,9187564043225978699891),(1084,1121528813870080169),(1085,75264524637605818315497672),(1086,463901001410535438),(1087,12765561280206010277917),(1088,9150593984536427307062),(1089,931005870987166365753912754266),(1090,3416445),(1091,1121530462063755417),(1092,132505044328562),(1093,63779392733266),(1094,14698537099),(1095,13893066891),(1096,136902151110825),(1097,911198831170329078187952701488),(1098,213310893555784),(1099,1085473624612380825),(1100,106114953126063),(1101,842267148361449518),(1102,12550627462),(1103,864771402401169472),(1104,11806461178467179749408),(1105,1035925232752582790),(1106,127008090284239),(1107,1121523315238363340),(1108,3416411),(1109,292766414593589277),(1110,70730425516595134570651674),(1111,66528171753532),(1112,123708950945945),(1113,886401642377635721902182555727),(1114,123708951339183),(1115,132504104575133),(1116,1581110),(1117,123708951339206),(1118,8043645190834743615543),(1119,299615645646305169030603210792),(1120,8486484121853924925523),(1121,1585386372356333600),(1122,1121528813870309583),(1123,123709823770777),(1124,1062963874154029103),(1125,864793938631483456),(1126,1053928081825734717),(1127,1121528812863561843),(1128,1058451471387484224),(1129,8634112177563386011744),(1130,102816149790859),(1131,3800385095994014294027),(1132,1499160),(1133,1121528813870227632),(1134,3947895998188907528239),(1135,5839142982),(1136,4243233075995502895183),(1137,9150670557278186627245),(1138,123159933321309),(1139,91282754682809839562121230),(1140,131956429463761),(1141,481918149437308975),(1142,14698111129),(1143,8855446083207043825806),(1144,127007553347719),(1145,8634112156672665083962),(1146,70730204160228680669446282),(1147,72846414577304898322636956),(1148,8892371074009718423722),(1149,74962293200719305290121384),(1150,864792845160399020),(1151,1859771),(1152,34760528316430630261211168),(1153,8486484158686758821927),(1154,8633941019883402027051),(1155,616564265231168433073143865382),(1156,1121523315909517519),(1157,851282596570955932),(1158,66527433523256),(1159,14429536390),(1160,1761418),(1161,508942495980576800),(1162,100949475365906288218857486),(1163,940931153109351108063015690272),(1164,14698127375),(1165,34760786755498545720516640),(1166,75259875432023019672231986),(1167,1918659564040838266886),(1168,544988887400054809),(1169,13872496542762679066649),(1170,614090803299830722704764780576),(1171,106115020071059),(1172,13960339591),(1173,1666398390298755122),(1174,517972787932512298),(1175,94907798071184792853372983),(1176,75264524655623515695136942),(1177,8634112154473641828406),(1178,1747432393037717551),(1179,26391433527334),(1180,1085495066498597032),(1181,13892821131),(1182,8634112154473641590831),(1183,9150639005139001606187),(1184,132505379938511),(1185,13208332681418425950255),(1186,4464630029828477116445),(1187,8265123213310039875616),(1188,5030631863655118179298559530901591),(1189,74961001311562375147143200),(1190,11585073225236054728730),(1191,129206576603275),(1192,3416427),(1193,10268786822),(1194,1253514),(1195,32989308600346),(1196,74961665795205130460020768),(1197,91277847448039477437923375),(1198,13892706350),(1199,123709756735695),(1200,1085491220020134095),(1201,4464621008333423632416),(1202,131945757810735),(1203,616566985868155845438965407859),(1204,72846082653009010824175768),(1205,129205166727214),(1206,508942496047685664),(1207,1657386792460615728),(1208,8597218666330316988586),(1209,9187487469936678895731),(1210,9150598488137800417432),(1211,114363102478511),(1212,131954281717937),(1213,123709018407069),(1214,871584748658291338996532043808),(1215,34760196396652087829258272),(1216,136904298930380),(1217,113809789436038),(1218,9187473962985214902387),(1219,123709890977992),(1220,13872496542762007986201),(1221,8634112159971199967296),(1222,9187577558973267247304),(1223,517946946456313882),(1224,75264487681049131083939979),(1225,129204361674891),(1226,1040432681274720302),(1227,8043645193034236928064),(1228,544998783004925981),(1229,134704403030131),(1230,71946777627503729082699564317621436448),(1231,12953493680),(1232,53332421525578),(1233,17833685210871661313736710),(1234,1116998823077904536),(1235,15101264077),(1236,1117016417008984216),(1237,1204366),(1238,12987624840456080990240),(1239,1121523865396904051),(1240,15101296841),(1241,8265105217604838694970),(1242,14429937710),(1243,14564311239),(1244,792727003308638254),(1245,13355924648407215857675),(1246,1058459725174530187),(1247,8633913987295756763182),(1248,11812266030),(1249,544988887333396560),(1250,14698127495),(1251,134705007009907),(1252,1441187618644819997),(1253,225331384385924658206408327174),(1254,34458333755015120319537184),(1255,963876433331077254),(1256,12986944724889504055321),(1257,1085497268139204777),(1258,1630365194696540234),(1259,1121528813870252208),(1260,1499200),(1261,4888640139939974774716667598012592),(1262,1085496168627806416),(1263,1612416773058781282),(1264,1558298803491651610),(1265,114363102093451),(1266,13577312604388663763017),(1267,14698127502),(1268,136902151184556),(1269,1085494518957400233),(1271,7896044216647773003834),(1272,896341132625904374340834295882),(1274,1121528811319795827),(1275,56630755123279),(1276,63779258589244),(1277,1035913683047817277),(1278,1013429227197423765),(1279,132504104607790),(1280,8486475169637500305608),(1281,8486466158589753508040),(1282,963870386017157263),(1283,15235113075),(1284,1121523313761656947),(1285,1035930179346415677),(1286,75264118786712700137881800),(1287,8486331036855090659496),(1288,36574249231377032057978909),(1289,136901614297260),(1291,8523413693780991590574),(1292,132506252345520),(1293,1121523315976634537),(1295,1121523315976364201),(1296,1121498023584923801),(1297,8560329705974331457736),(1298,1040455772629491847),(1299,74962256293718162717466831),(1300,8523364152535823220878),(1301,136904298914000),(1302,131955691233486),(1303,1121528812863619241),(1304,1121528811319828633),(1305,134704738500723),(1306,12013617286),(1308,1121528814205984976),(1309,896341132625796223627206287402),(1310,131954280636463),(1311,34760565381070958293868591),(1312,940945658153245732847569559632),(1313,916150591327488634579128811570),(1314,990898033444233364),(1315,1163291),(1316,221199),(1317,8634058125577939419334),(1318,12322888959833724805134),(1319,224854490456104),(1320,6125438744705404038538038238920710),(1321,8043645160598039691296),(1322,35737886392352),(1323,26297235985448724523532298),(1324,188029843734615),(1325,8523413693231168676015),(1326,8117522241875204046988),(1327,4206335084793312657414),(1328,8486511163792654278743),(1329,127000640020519),(1330,981886983818403975),(1331,7120708955069625876494),(1332,11142887365091109683214),(1333,9187564044875917402320),(1334,9187564043226247209074),(1335,4464621023177971605563),(1337,136905372737755),(1338,53331682918429),(1339,35738154893344),(1340,1396182408629633049),(1342,747786514375157185341655736334),(1343,1666466560019808338),(1344,1396148323769171987),(1345,9187564043226247192749),(1346,4169455099202062680104),(1347,1080970025790455976),(1348,1540297598853234713),(1349,132504104689837),(1350,13577312603838975057999),(1351,508942495779250208),(1352,136903694131257),(1353,8486466127797655748697),(1354,1013431426153570446),(1355,508965588275159088),(1356,828762946549137454),(1357,1008927826593300680),(1358,14020070494803673833564),(1359,118761684885575),(1360,75264524642109967228846253),(1361,131957033476281),(1362,70730204160225930347110542),(1363,4746653365566915461945483857084550),(1365,1630361895557636173),(1366,93469629595694),(1367,9150666051479267508390),(1368,1121515067424546930),(1369,132506252443860),(1370,11806461204855794393129),(1371,481935193209544730),(1372,1414190210337841178),(1373,1396179110363332663),(1375,132506252443863),(1376,1121523863517569138),(1377,544998784414605372),(1378,14429601930),(1379,11142315338119512449051),(1380,8560329705972183711912),(1381,136901546647641),(1382,119853277708320),(1383,11585037196439035723823),(1384,136903762043084),(1385,8560329705974532849870),(1386,136902151110809),(1387,3758546982),(1388,1121523862913581171),(1389,136905372737693),(1390,105557143191584),(1391,74962293200720405942624408),(1392,1558366973212639306),(1393,1441187618846277664),(1394,123159598211278),(1395,8633913992245169766538),(1396,1612416766616059942),(1397,109412029935226482185691215),(1398,1116992767508578336),(1399,132503232192558),(1400,842273747645841542),(1401,11142887295272188502030),(1402,1072109273214080734491128037431),(1403,792356587177400502835592642592),(1404,1085496168560664777),(1405,106115557032093),(1406,4746653366473757432139193024839814),(1408,1540294300586926150),(1409,8486479672687237652682),(1410,109412029908202684592807978),(1411,1540284404713799705),(1413,1121523865060548665),(1414,1540294300586934359),(1415,103372308143979643743690822),(1416,7342801794834034060705374474338346),(1417,60152435166997779535108069646391926880),(1418,8523413693231168536715),(1420,7600743172037384085561),(1421,8560329705974331482318),(1422,1085496168627699915),(1423,114905475416096),(1424,343),(1425,1414163272303001611),(1426,7896134311185476698264),(1427,284745856294081232413839851546),(1428,14020939676883748233242),(1429,9150512885651294593079),(1430,1058472368484507787),(1431,70730646877534465519370282),(1432,1040445326933483655),(1433,113809990819974),(1434,69521277926230652866912298),(1435,9150593986729276547159),(1436,4243043903368260304929),(1439,264937001981570260300321669126),(1440,100067437764751),(1442,1121530463137489065),(1448,1053939631262097546),(1450,12322906976431257542726),(1455,106115557187752),(1458,131953543487662),(1460,132506251927705),(1464,123709890822301),(1470,9187564045425740357849),(1472,136904768463029),(1473,12550643854),(1474,114363102445743),(1475,106114684625049),(1476,106115490029721),(1477,106115020071065),(1482,11585037213481465929757),(1484,1121502422705283248),(1487,70730204160225930346872970),(1489,8633913992245169840270),(1493,8560329684531908362414),(1494,8523413684433464967302),(1497,9150666050929376960608),(1498,1204310),(1500,14698274955),(1501,69823804979453883109982342),(1503,11437499272096421175334),(1504,995409880751382726),(1505,12482781245),(1507,117659959230603),(1508,101167352037514),(1509,8486511180284925698087),(1510,10268852362),(1511,1085496166949920910),(1512,1121528813870399654),(1513,123709555335325),(1515,1121520017039106255),(1520,13651113095330943262770),(1521,1711429987989159996),(1522,1085473625686343726),(1524,1062978720111353899),(1525,1837521980254511180),(1526,106115490021547),(1527,8523413693231168536710),(1532,995414828620832910),(1536,102815948431406),(1538,1013431426757615773),(1540,72542633514826559015665803),(1544,8486322025807008301102),(1547,8486335539904828006570),(1552,119857237205085),(1558,6936818044912748806298),(1561,1040455770549117063),(1562,131956429406289),(1565,58337570675922776699854991),(1570,121510666248348),(1572,123709689503900),(1573,11812593799),(1579,15101263953),(1581,12987016787981905813536),(1583,1121528814205984944),(1584,13577312603837364183087),(1585,1103505618395398300),(1586,13355929156955920621615),(1587,1121523315976298665),(1589,12618090917005437362255),(1590,13872496542763753201720),(1591,869293695874433181),(1592,8855378519866314449039),(1594,8117414168678488023180),(1596,12282118282),(1598,1121528814071316649),(1599,1117015863091470423),(1601,1121520016770400409),(1602,136904298659993),(1605,1117015867252736089),(1606,7896134288640320413774),(1613,8634058125027780444298),(1614,8634058125027579388042),(1617,1121502422637977753),(1621,100615851303058),(1623,128106460790951),(1625,990912328102002771),(1626,11437526291494759424041),(1631,828762948562706598),(1633,4746653365566915461945481910894726),(1636,96768432914478),(1638,10537255051),(1640,981897974974750798),(1647,8671005660219421343883),(1649,103371422700298190545748056),(1652,1117012564825276509),(1655,7121285483450149871763),(1657,12618117945200271351833),(1658,136903225057464),(1664,1040437628540108969),(1670,8486430115490425069607),(1672,126447528566823),(1673,126456051392551),(1681,85772108308513),(1683,9150620988537844391975),(1690,8634112112688173015079),(1692,96722699510146236577939504),(1694,13355951674954057474095),(1697,113811198812313),(1700,4464639043075850993704),(1702,1842038771873669164),(1704,932341891634380939),(1706,1121530463808970936),(1710,106114684649640),(1711,3579087224650907090984),(1716,136905372737756),(1720,1121528814205984849),(1721,11806425149670093684783),(1726,1121502421631434909),(1728,136904298856652),(1730,136904298856605),(1743,1117012562409168989),(1746,96768164479022),(1748,14630527069),(1749,96768433111086),(1750,1121528814071259185),(1751,932341341543014539),(1752,927827290380312637),(1753,108202661326189092844003375),(1754,1121528813870096557),(1755,10469515325),(1757,136345952133207),(1766,100065759207481),(1768,1040432130646196270),(1770,136343804387383),(1771,12618550336945597931607),(1778,1121528813870317752),(1780,9187564034979037544632),(1785,1080992567254687822),(1787,8117526762517462982796),(1788,111829881506892948957519927),(1797,1085473625686311080),(1798,886401642303803698614343491631),(1799,9150639005135377129515),(1801,777501306706093033125370069039),(1803,8855491099955487432747),(1810,9150422813660022513722),(1813,1116978477548707933),(1821,1532018),(1826,66497856833785376934101131),(1830,1085496168560468137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2527455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbba4f6c0410329 0x1be2177c38f0e1a 0x18ec407470d90c6 0x2f04525463b8efa) (w 0x1dcc404854a90c7 0xfec45286f893e7 0xbb41c34a1587e2 0x13842a14387914a)) (q (w 0x2a7c5aa44e18702 0x289e51388a4943b 0x122a51bca890e21 0x22ba22cc37908b2) (w 0x29c6394810508b6 0x1382382c70514a9 0x138631f865d0d4e 0x1f5232ec21914ed))) (q (q (w 0xcea4bec23312fa 0x116423b8651080a 0x116613885668677 0x1f5212dc25b0409) (w 0x2672328c7d11a7a 0x385c4cec4bf04f2 0x1eba53dc6090ef2 0x2cd459748ad915a)) (q (w 0x1ae03580cc953f 0x1d840e282190401 0xcfa100c6e30be6 0x175c3608477080a) (w 0x1dc43b68575089a 0xa6c36886790efa 0x1014205833e88ef 0x1b4422685d70d82)))) (q (q (q (w 0x148c282433f8536 0x8440d34405825e 0x4bc0af8504834f 0x1cd45b4871a825f) (w 0x18a42a187cc82bf 0x14164a083728817 0xeaa0afc15f0f75 0x1443774aa9841e)) (q (w 0x2f3c3f0863480a3 0x89c53b4635871e 0x31ac3dc47e18dd6 0xffc1bf4abd8f96) (w 0x3121bfc02b0df2 0x3792062c21f0afa 0x14ac568896711fa 0x87e1de89d71472))) (q (q (w 0x275c6f2881511f9 0x139458d8aa1105a 0x14ae61a860c87ff 0x1dc2306c1a50579) (w 0x1fd43b6482d8bae 0x183610a860c8feb 0x27e423884cf1615 0x1542550c2791026)) (q (w 0x10744274aff80fe 0x83c2ae4b0990ee 0x15765718471032e 0x157220ec41d119d) (w 0x69a2aec29b0c7e 0x11c424e8405022a 0x221e2b98886834f 0xa6c35381610d51))))) (q (q (q (q (w 0x26341cd8a7e82c3 0x13fc3964a7f9402 0x30d41f3472d8f32 0x12342a5867a9617) (w 0x1dcc32b8c648cf7 0x229420a8a28962f 0x10a621489869453 0x1f4242ec58110b9)) (q (w 0x21d43cf45cf8b9e 0x157c2ba87b890eb 0x22a4429872c9637 0x644498472d910a) (w 0x2f5a0c8c0110956 0x18e2429c95f130e 0x1ed439c83a108aa 0x221634b870e8c73))) (q (q (w 0x2cd624a89b1072d 0x81410780e9031d 0x17e437185f30c96 0x25bc381418f8c12) (w 0x3cc12d84329677 0xac10d86f884b7 0x2cac43a859c8437 0x10ce3cd87970f3e)) (q (w 0x1dd43b88c6b0ed9 0x1df2590cb210b3b 0x3cc3878b3d94f2 0x25d418989dc9687) (w 0x6d44af8a73092a 0xe7a189c38f0e7e 0xd543be49dd8362 0xd563ba87790e1e)))) (q (q (q (w 0x2c0a396c72d0f25 0x12544318a9506d6 0x6d61c781b51082 0x11344f9807b12b1) (w 0x1c321b5c7730ee2 0x206c42587e30466 0x15842a98ba28e1b 0xb122a9c84300a6)) (q (w 0x71456782710d02 0x18ac4f9c6f312b3 0x2b3e38086090bf2 0x22342da85530dde) (w 0x1b9c4f04b038976 0x1dcc3b8882d06ee 0x19cc421809510aa 0x15d419f46e79036))) (q (q (w 0x27861d089a0867f 0x1a44304862b057d 0xeb42744b478dc6 0x1bcc304862b075b) (w 0x255438b4b498dde 0x30844918b4b9276 0x1b0c3dc870d0aea 0xfcc3c649238536)) (q (w 0xfc418088a50df2 0x248c22687e30bee 0x35c4132478d895a 0x1be41c684410a16) (w 0x110646284e517a2 0x2294491c9470df1 0x2a1c1248acd07e2 0x3c43c68a090882)))))) (q (q (q (q (q (w 0x2d2437984e901d2 0x1824315881b1096 0x2c0c27d86e70dde 0xea61d481888883) (w 0x3c4399840f0df2 0x1ebc274883501e6 0x19cc27d84410ee6 0x18242fc862b1036)) (q (w 0x1b8c35a829b0da2 0x103e58186e70dde 0x1bbc20789f30e01 0x18242fc862b0dce) (w 0x36ec566440f9606 0x1fcc5a58c208883 0x1b9e3d887b90466 0x1c1a3c6c93b12a9))) (q (q (w 0x16ba373c6e70fde 0x10416949f3881e 0x6401a855285a7 0x11643e740359086) (w 0x34c1b5807b012a 0x446898a690082 0x182430e881b1096 0x207a22cc6ef0e02)) (q (w 0x65c164807b04a6 0x1f9a129c01112b6 0x94c3d8854b00f6 0x206c425845906d6) (w 0x1bbc38086090c3a 0x1be2129c011006a 0x206c42582530dce 0xd437786090c56)))) (q (q (q (w 0x105440842538022 0x182431582bf0542 0x2d1a1b5c6e30d22 0x1042f887711186) (w 0x206c42580f306d6 0x20421b5c6090c3a 0x2a1c2c086550542 0x80c0eb820f064a)) (q (w 0x104069806500c2 0x39a0ebc6ef14d2 0xfc44f78ab11462 0xc961ee87710a96) (w 0x65c164820f0405 0xdac0eb832512b6 0x1bf412986ff01e6 0x212c00880350dde))) (q (q (w 0x1824315861d1036 0x308458f42538e02 0x210c2a9893b13c6 0xbb617683c886d7) (w 0x23c41e4c43f01cd 0xfec5998e12887f 0x1be222cc6f91916 0x187c16344418882)) (q (w 0x24dc020819701a6 0x4cc304861d0be2 0x322c03b84588c3f 0x94c176844088b3) (w 0x1bf4581840f13e6 0x9241258a868883 0x1be4566894707e2 0xf7427289388dcf))))) (q (q (q (q (w 0xdac17686e70c6e 0x27cc12984410dfa 0x22129cb03081e 0x1b221b5c561165a) (w 0x2892207ca270a26 0x24c04786b7140e 0x210c0ba8011081e 0x24e02987c90ac2)) (q (w 0x264c197814902d9 0x39c4cf83b10176 0x15843e480931412 0x22049c84300a6) (w 0x3f46ae41499276 0x14e02981b10f92 0x2ae207ec2531171 0xb22097c12f158e))) (q (q (w 0x5b628881b113d2 0x52e2b580e50295 0x14aa129ce250585 0x20b2207c0fd0b6a) (w 0x240c27444418fea 0x182431580110ee2 0x445968ac48a27 0x103e20786fc8ac3)) (q (w 0xb2416381f308ed 0x14dc27d81b102da 0x5b630485f90c56 0x7ce40d884b1359) (w 0x12241f88a910405 0xdf422686c101e6 0x1db441687750e1e 0xdf6304862b0536)))) (q (q (q (w 0x3cc0bc83b109f9 0xf741be84e910aa 0x2444289807b03e6 0x1824315816d0dde) (w 0x158437741f389f6 0x18ac2748bcb0106 0x440f987730c12 0x1bbc1d68b2083e7)) (q (w 0x1be4304816d0c56 0xb7c46f416d83e6 0x1ebc3dd87950742 0x103c0f986f902da) (w 0x26b20b6c0fd0b6a 0xfec33d41f380f6 0x2aea1bec97d1072 0x9f424f868d1a9a))) (q (q (w 0x12b42ba84350abe 0x1ad4304862b038a 0x212c0f943ad8dc6 0x37e458d41f39036) (w 0x5c2664489838a 0x122424d84fd97de 0x13a407481f30df2 0x1b8c23b862b0d6a)) (q (w 0x3f429b84fb0c12 0x11de0b6840f0b6a 0x1394422850901cd 0xeb43e1450987ba) (w 0x142423b87730f5e 0x5b427d85b5081e 0x94e03d825282db 0x103e3778bb91589))))))) (q (q (q (q (q (q (w 0x1e5c3cf857517c1 0x1f9c12d834c88ef 0x34c03d86ef0082 0x178456280b71772) (w 0x94c0e28a4308ee 0x1ad4304862b0106 0x38aa05bc7010dc6 0xfec1518a4d1232)) (q (w 0x290c23b85e10702 0x1be4492897d038a 0x206c425865b016e 0x2de38086e30d6a) (w 0x290c23b8da918b5 0x1c0405b8441038a 0x1b8c35a881b1096 0x16a05bc16d01fa))) (q (q (w 0xcdc42a8385001a 0xfc456888030fc6 0x158c2b9839b0616 0x13a424e80f70abe) (w 0x1db43cb879b038a 0x1b8c35a86090c56 0x168c267881280b7 0x222c50e805c84a7)) (q (w 0x225432f82530ae6 0xf045558a7f05f6 0xb0c3fa8c5b07e2 0x212c32d877911e6) (w 0x254437186b51036 0x2202ec3db1056 0x36a404480831772 0x1c0c40d884b18b6)))) (q (q (q (w 0x16c02e89590dde 0x2dc30485f90c56 0x16e07e816d0e02 0x1c842028579167d) (w 0x3dc2af8563074a 0x714274849d01de 0x1824315876d0f2e 0x20ac4a886e30d6a)) (q (w 0x2c2c9405d8df2 0x316c1fc8837063e 0xb0c16f87db122a 0x212c32d87750ef2) (w 0x293428f400b9036 0xb2406981970082 0x2aec42a820f012a 0xe0462d83c107f2))) (q (q (w 0x206c425865b0bc2 0xa6c35386090c56 0x1be402e800b0e06 0x1c0405b858f00b6) (w 0x2e37e816d01fa 0x1e6a02dcc351295 0x2e8c06940b79026 0x30d405b83610082)) (q (w 0x131c26684cf05b2 0x256427486ef01d2 0x206c32d84ab0e02 0x1bcc30485f90c56) (w 0x2e005816d01fa 0x1bbc05bc1b10cd9 0x6c460b82c884a7 0x6c42e682a38022))))) (q (q (q (q (w 0x6c411080b68587 0x256427486ef01d2 0x182431585f90de6 0x2e005816d0e02) (w 0x2de3da8c350bad 0x8ca0b6c00b0b5d 0x12ea110c79f19a2 0x13fc39c42338016)) (q (w 0x3f4119852a863f 0x3cc30f43378dfa 0x22dc44b89ac869b 0xe16396876c86c3) (w 0x1bf440d884b06c1 0x2cdc27f873c86c3 0x19cc2fc86d107f6 0x182414d84f90fc6))) (q (q (w 0xd8461086f91036 0xd8637e870103e6 0x10c407381b30a5d 0xfc41bb8ab107ae) (w 0x30841ee87e30bee 0x344430f41b38b1a 0x6cc42586ef064a 0xf74284881b0586)) (q (w 0xcdc37e823306c2 0x2c07e816d0e02 0x2aea005c0110de2 0x1ee438b80fd843a) (w 0xfc445287e682db 0x8ce22d83408367 0x8ca192c9770ddd 0x127c2b142338a3a)))) (q (q (q (w 0x1b1456585c6866f 0xa6c368845b04fe 0x1c2441a871686c3 0x1bb427f86fa8783) (w 0x4447b857087af 0x4a409986ef0362 0x10c60d98c8a87b7 0x2a2453c84b31219)) (q (w 0x2efc258859888ef 0x1a5a258c1c50aea 0x299442144b38806 0x34d427444f986d6) (w 0x18242fc862b12b2 0x14ae23d87c48a3f 0x1dd43be84d10469 0x1a44008851f0ef2))) (q (q (w 0x187c38042358dc6 0x15863fc83548a5f 0xb7c3758a890e0d 0x1ec40bc852a8ad7) (w 0x10ac00d84928a57 0x144c04a87e88ae3 0x38343b6458d964a 0x164e3bc87750efa)) (q (w 0x1bbc2d1cbb91799 0x2a2437545cd80e2 0x15ac219463785be 0x134425c86f68ad7) (w 0x1c0c38386e30d22 0x3cc27486f28cbf 0x1dd43b787ca8cdb 0xa6c31586d10cda)))))) (q (q (q (q (q (w 0x1bb437785130c12 0x44044806f06d6 0xb5c14a845c8d2f 0xba46258899007e) (w 0x144459688b509f2 0x19b214ac01106d6 0x1f2a174c6090c56 0x144c174877501ea)) (q (w 0x1ad437786970df2 0xa562d782950dc6 0x125a34bc5b50016 0x24341bb86c587e2) (w 0x1a9c268821d0a86 0x20d43dc46c98536 0x1dbc3d846e78efa 0x65c37386c90eea))) (q (q (w 0x1bac1ea86ed073e 0x206c339870300f6 0xa6c36886090bf2 0x1ce62748b3c8e5b) (w 0x3cc69384350ee9 0x1bac3e782710e72 0x1cb4377851300f6 0x10d6304862b0022)) (q (w 0x1be459081c509ed 0xcd2396c6e30d6a 0xcd63ba87cb1182 0x10d62d784350e59) (w 0x10d2396c4d107c1 0x1a5e00585b50d2e 0x1bba21ac5b50869 0x231a39cc553046a)))) (q (q (q (w 0x1b2438e44298852 0x3cc30f87d10f9a 0x223439c84ba8d93 0x34c11f86188e73) (w 0x1874458807505a6 0x4401a86ef0c12 0x18a40cd84b680eb 0x187c36487d10f9a)) (q (w 0x1bc2b086ff01e6 0x1bbc11a80750826 0x1be0088739006a 0x164c03ac0f30a5d) (w 0x1b8c34885a30dde 0x1be437f82d380e2 0x103a297c06f00f6 0x103e25d8083046a))) (q (q (w 0x19ac207856b0df1 0x1bc14d86c31036 0xfac505440f8a5e 0x1f2c3e284bb1586) (w 0x44297840f0f8e 0x1f4407a87b2881f 0x12243be40f58eee 0x3d402e849d1166)) (q (w 0x3d637c80110f52 0x1eac1bb86c50bb5 0x1a9c268851d1026 0x1c0c383829b0da2) (w 0x19f4377452f8e02 0x13fc33787350ad7 0x1f1c3d887970f8a 0x206c339852f0eea))))) (q (q (q (q (w 0xa6c36886090bf2 0x103c037882b12a2 0x269c1cb84968b27 0x87416e83f10b47) (w 0xf5462486ed0dce 0x17e440d86730dd6 0x186614d86d10c12 0x186437c80f50669)) (q (w 0x1ad434882350dde 0x164c207806f0dc6 0x65c59d840a81eb 0xa6c35383d5073e) (w 0xbc24a83770b26 0x8d6037840f01ea 0xd5411a80750ddd 0x3d4017849307e2))) (q (q (w 0x1bfc2c9806f081e 0x1a8416d813681eb 0x2a241f184530a0e 0x2a4c12c831b0a3a) (w 0x1f2c3d887c50e36 0x1584219852f0f8e 0x103c2c980f50df2 0x1b0c40d866b00de)) (q (w 0x1be41589510536 0x1cd207ac00b0d2e 0x1b441748775106a 0x182414d86730bf2) (w 0x13e437785131036 0x4418885b50b5e 0x8d633686ee826f 0x1064515834b0925)))) (q (q (q (w 0x8de433823684b3 0x12541a883470a31 0x3a40ca82371b02 0x1be42ce84e9125e) (w 0x18ac40d866b04b2 0x16d409b86090bf2 0x182431582350952 0x10640178492826f)) (q (w 0x1bfc09b85ae832b 0x257c2138852826f 0x8de00883ea846b 0x293202ec05d0f31) (w 0xb6e24a837713da 0x261c231830d1b01 0x1be4497805d05b6 0x13a412c86ef01d2))) (q (q (w 0x18ac40d865b0a3e 0x8d437986090bf2 0xb6e25d86ff026e 0x1044ea82a5033d) (w 0x1ddc47983c305b2 0x13a40a68a690ef2 0x1824315861d03ae 0x254414d86d10d4e)) (q (w 0x4401a86ef1056 0x1f1427f8734829b 0x53407989030eea 0x4418880350dde) (w 0x18242fc881b0ce6 0xb6c09b829b0da2 0x6b41d88c6e829b 0x1cdc41387b283af)))))))) (q (q (q (q (q (q (q (w 0x34c53289ce854b 0xd1e1eb870085d3 0x1bcc03a86ef03ae 0x18242fc881b0ce6) (w 0xb6c09b829b0da2 0x75e0eb86ee80eb 0x1f1427f866f0e6a 0x1dd43e387b10f2e)) (q (w 0x19cc16d814d00ea 0x1b4430485f91036 0x4dc41589510536 0x3d600580f500eb) (w 0x5363e887f30e39 0xb24093807f13a5 0x1fe0d882a30586 0x18ac37984e90b5d))) (q (q (w 0x1fc37780f30c12 0x6c607a81278dfe 0x24320dac3130369 0xf6c38742a3899e) (w 0x5ec10185cf043a 0x65c0e98a7d127e 0x25a411b86ef073e 0x1824315861d0e7e)) (q (w 0x29241b1417b8022 0x74e3b8877708f6 0x2ca418b839d0d45 0x26c434887f0682) (w 0x74c30f87370f66 0x1ec37c84b909ae 0xe143778e1301e6 0x17545b484470586)))) (q (q (q (w 0x19cc41585370846 0x1b4430485f91036 0x6d437186910536 0x21445b8409b82f6) (w 0x53216dcabf180a 0x18ac0798b430c3e 0x77456f414d8c12 0x26c0a686ef0586)) (q (w 0x2c0d886ff0137 0xe346c0414d81ea 0x1be42c681b1871e 0x111c00d8c4510f6) (w 0x35a453985af0dde 0x1dd200dc07f15b6 0xe74187407f83a6 0x21fc0df86830b8e))) (q (q (w 0x1ecc15284a304fe 0xd3428f8db30e6e 0x1a441c2807f0a56 0x1bbc37c85f90da2) (w 0xa6c371882b0ce6 0x206c161887b0c12 0x29cc1ee8447188a 0x6c56d8d69036a)) (q (w 0x3d40a6801b8b1e 0x22143be407f8016 0x1a2c3668b0c81eb 0x15d4338869d093e) (w 0x19ac3bc877d0ee2 0x2664373414d9036 0x231c45884470dda 0x9c404e898e83a7))))) (q (q (q (q (w 0x1a2c0e987cf02da 0x13a424480f1093e 0x17e436886b5029a 0xa6c37186730c56) (w 0x1bbc37c881b0c12 0x12b42da83870126 0x3d20b6c5af09f6 0x48c07340f58ff2)) (q (w 0x3d607a86f88247 0x171c37682871509 0x137422382eb0dc2 0x102420885990926) (w 0x10f42ba821d07e2 0x1b4436187790efa 0x1ec37585af0536 0x13cc20d849283a7))) (q (q (w 0x1b9a0eec2eb0106 0x74c0ee86ed01fa 0x19cc03d80890dd6 0x18242fc862b1036) (w 0x16bc2da829b0da2 0x3a458a8bcc81fb 0x126c304862b09d2 0x1b8c35a86f90912)) (q (w 0x24bc0a541d38b5e 0x126c07484fc8297 0x1be40a6848909d2 0x1b8c31586b501fa) (w 0x5b427d84ad0c12 0x42a07ec5af0b6a 0x504377410b82ea 0x1560ba80548283)))) (q (q (q (w 0x1bba0a6c175036d 0x11c3774145828a 0x62e0c586ee808f 0x1bba0d4c1a90ddd) (w 0x5d4086413f827e 0x6de0ba88fc821b 0x1bba0eec6af0ddd 0x264437742879326)) (q (w 0xbae0ba8688854b 0x1bba187c1751591 0x5d45d64341993a 0xd460ba8bba8697) (w 0x1bba1aacc3b0ddd 0x5d4329425584aa 0xe7e5c286ee873b 0x1bba1eac8d50ddd))) (q (q (w 0x32fc37743db8d4a 0x10260ba8a0e87d7 0x1bba207cc710ddd 0x5d45b244119b5e) (w 0x76e0ba81da8837 0x1bba14fc29f0ddd 0x238c37742fd85fa 0x10f60ba88a2884f)) (q (w 0x1bba231c1751261 0x25c437744a398ce 0x12e65cf86ee8953 0x1bba260c4c10ddd) (w 0x210c3774245848a 0x13760ba8baa89af 0x1bba27ec17516a1 0x110c37745079aa2)))))) (q (q (q (q (q (w 0xcb619686ee8887 0x1bba088c1750221 0x5d450b451f9812 0x14be0ba87a48a57) (w 0x1bba2c6cc330ddd 0x296c37740198032 0x166657386ee8b27 0x1bba025c04b0ddd)) (q (w 0x5d43e746018c02 0x18a655286ee8c33 0x2c92329caf50ddd 0x5d42aa466d82ea) (w 0xb2e0ba82ca8aab 0x1bba2e9c5d30ddd 0x2054377466f8d7e 0x19f651286ee8ce3))) (q (q (w 0x1bba179c2f30ddd 0x143c377413d827a 0x1a0e4de86ee8a1f 0x1bba0aec15d0ddd) (w 0x1b5c3774689965a 0x1a7635b86ee8d2f 0x1bba083c1070ddd 0x2e8c37746a18d5a)) (q (w 0x183e30786ee8d47 0x1bba352c8730ddd 0x48437740fb81f6 0x1ab60ba874a8243) (w 0x1bba357c9670ddd 0x340437741938326 0x43e08786ee8d6f 0x155a35fc8b50ddd)))) (q (q (q (w 0x1444377455782ea 0x1b166a186ee8a23 0x1bba364c8f90ddd 0x14c37746cd93ba) (w 0x73e0e786ee80a7 0x1bba0c7c18f0ddd 0xdac37745538aa6 0x1b5e59886ee86d7)) (q (w 0x1bba01ac0350ddd 0xb0c37740938126 0x1b865dc86ee8587 0x104a27cc4f90ddd) (w 0x6b4377417582ea 0x104e01586f8835b 0xdd206ec60301b9 0x5400b8aad0a2e))) (q (q (w 0x44301c95d06d6 0x1bbe0248cde8dcf 0xcd627480f30669 0x18ac37186b50b5e) (w 0x1b9c2da86f30c12 0x31fa373c00b0826 0x18400489f700ee 0x104c526804101a6)) (q (w 0x206c32d8c350dfe 0x4434486f70016 0x197c20947398dce 0x1bfc39c86e70016) (w 0x11412d8a668cbf 0x1a4446b8db314be 0x18ac0798a810dc6 0x182431583350c12))))) (q (q (q (q (w 0x2972022c6e30d6a 0xe54572885906ca 0x64c128803f0772 0x242c122811d076e) (w 0xb0c16482c7133e 0x444ff84270d12 0x1bdc02286f2823b 0x2c2da811d0826)) (q (w 0x1bfc373865f09f6 0x34c476870e808b 0x245416f804109de 0x4763b987790eda) (w 0x348a0c9c3a11239 0x6b437e89551afa 0x2c00886890a22 0x2740c44045808a))) (q (q (w 0x3cc078849f0d16 0x1ad437984e91bf2 0x182437185130c56 0x16d427d800b0826) (w 0x154a022c5af008a 0x1dd201ac035111a 0x1a8447b411d823a 0x348a122c9ff0586)) (q (w 0x196c1698a4d1232 0x30d437f84131036 0xd437e82450dee 0x9460058011008a) (w 0x1c0c18c80010ff9 0x12d41ae83bf074a 0x3dc4dd855f0ac6 0x1ad4348849d05be)))) (q (q (q (w 0x196c41589510dc6 0x17427481c51036 0x4401a86090c56 0x47461a86ff0976) (w 0x206c16186670cb6 0xac12881ad0dc6 0x2c01a87010826 0x1ed2000c0450022)) (q (w 0x30d44e187b10436 0xd400086fd1292 0x11412284130022 0x65c59d40018016) (w 0xec4257405d95aa 0x17408ecd2301ef 0x91400081ad186a 0xa6c35386fd0e02))) (q (q (w 0x2c0228011006a 0x1bfc1a686f28003 0x602287010002 0x1ad40e285b509ed) (w 0x1bcc2d784130dc6 0x255408e40458016 0x18ac27480e9050e 0x1760d685af0c12)) (q (w 0x24c02e80f70319 0x1142da81ad01f6 0x42d7800b0de6 0x3a400989be80bb) (w 0x12ec2a984ab09d2 0x1824315802b0dc2 0x3ee1bb863281ef 0x54411c869d0791))))))) (q (q (q (q (q (q (w 0xf5c08ec29f0d4a 0x18242fc829b0da2 0x1bcc07b882b1152 0x4005805d0e02) (w 0x54430083d682a3 0x17e414d86d10e02 0x3dc41588a90c12 0x2c000805d0de6)) (q (w 0x3de0eb83d680bb 0x200465a860701b9 0x18242fc827b0c56 0x9f45f140dd8266) (w 0x9243a14151905e 0x1dc41d08b070e1e 0x16d4284805d0ee6 0x199c00085af1412))) (q (q (w 0x11400584130dc6 0x75e3408742831b 0x1740c686090c56 0x1142d78a090a12) (w 0x17456780458002 0x8e61558822831b 0x34a0c6c18d0975 0xa22128c02b140a)) (q (w 0x1e3430c8da904e2 0x114380829b0da2 0x37212dc18d00ba 0x1c844dd812f1346) (w 0x17e430e865118ca 0x4cc41589510c12 0x131c0928b8681bb 0x322c068412f955e)))) (q (q (q (w 0x30d406e849b025e 0x401582ad04b6 0x3a40c6829b0cf2 0x1bcc30f80eb01e2) (w 0x17400580450e02 0xa8c26340bd817a 0x1e343d5849b1916 0x17d432b8b170f7e)) (q (w 0x401580bd0f86 0x254414d86d10d4e 0x3a4099818d1056 0x11438086f30c3e) (w 0x10fa05ec00b00ba 0x24ec6d4848706ee 0xa6c33c802b08b2 0x63402e86090bf2))) (q (q (w 0x1140008e4d0dfa 0x34600580bd116e 0x36a42778359090d 0x65c64586eb1046) (w 0x344073899f1716 0x2f437e8e4d116e 0xa6c33c80010056 0x1b8c33386090c3a)) (q (w 0x1c0420986f3031a 0x2f6005805d008a 0x22a414d86d107ad 0x18242fc86f31056) (w 0x2f4068c0450e02 0xd141cc40bd831a 0x2464d88f105e2 0x32e49d85090196))))) (q (q (q (q (w 0x65c0a7889115f5 0x294069804115e6 0x182430e85090196 0x1143798001031a) (w 0x2902065c05d017a 0x1dcc3b887790fea 0x208c524856681bb 0x2b54162819704e2)) (q (w 0x53e304861d0492 0x53c6d487d9090d 0x37409985f5186a 0x428487010196) (w 0xa6c36886a70cf2 0x104c02e8045017a 0x342000c18d0016 0x1292000c001031a))) (q (q (w 0x1292005c49b1bf2 0x1bc2022c49b0912 0x1f42000c0110002 0x10a402ec5cf101e) (w 0x2f64af823507e2 0x10a407a8313023d 0x2f44ac895f046a 0x12ac304862b0bf2)) (q (w 0x22342da84bb0aa6 0x247a065c07f0002 0x3c407581530382 0x26410180e70326) (w 0x51c1078241012e 0xc4450487290e86 0x1dc41c380fd0df2 0x1824315881b0ce6)))) (q (q (q (w 0x403f85af0126 0x28240eb40978196 0x24c304862b01fa 0x32c000807f0b5e) (w 0x2c343b84097812e 0xf8a04cc81b0cd6 0x127c34585eb074a 0x3c404c84890262)) (q (w 0x266020818102fe 0x1be41f8819717f2 0x21042258053092a 0x25c1c782ef0a12) (w 0x1b8c335861d0d6a 0x13ec2d7881b0c12 0x32c03f84ad0002 0x25c06585ba812f))) (q (q (w 0x37604b870081a3 0x1afc38180fb0b81 0x3d600088c7088e 0x384c0a8831f0f69) (w 0x22c4463844701ea 0xa6c36886a7095a 0x18242fc881b0ce6 0x1bcc068882b12a2)) (q (w 0x403f80970196 0x333417440d181ba 0xc2207ac95d0aa6 0x119c2b3803f07a6) (w 0x9c414b893b17a6 0x21c407a861902ea 0x34401fc6111352 0x25c37982ed01ba)))))) (q (q (q (q (q (w 0x34600080cb00fe 0x125443183f114b1 0x34406ec38f1082 0xbb437c881b0cd6) (w 0x403f80970196 0x344188834681a3 0x182436886730bf2 0x32c379829b1036)) (q (w 0xa5204bc001012e 0x4da065c0010b6a 0x406580d18036 0xfc40cb80988197) (w 0x21042258495152a 0x13ec0b6838f00a6 0x182430e881b0cd6 0x104c2da86e30d6a))) (q (q (w 0x32c2d784ad012e 0x2aec37940538002 0x28240498743041e 0x32c2d780530672) (w 0x42da86090c56 0x154c4ac80bc80a7 0x17e4315888d0976 0x24e02980010c12)) (q (w 0xa6c36888b107ad 0x18242fc881b0ce6 0x14c37980930e02 0x24c380803f0002) (w 0x25c029802b0de6 0xc4c06e403f8002 0x440d866b007e 0xfe04b80530826)))) (q (q (q (w 0xc4411a83470de5 0x19cc14d86d1007e 0x14c30485f91036 0x421a803f8002) (w 0x2e247054053824e 0x17543be88af04e2 0x3a400989aa8127 0x24c274804503a6)) (q (w 0x108c223807b0df2 0x1ad4304862b007e 0x42d780fd0dc6 0x36aa022c5b500a6) (w 0x8742a2409393fe 0xb6c37588551576 0x25442a40978002 0x3a404980970cda))) (q (q (w 0x114379814b09d2 0x182431585f90b6a 0xfc02980fd0b5e 0x34400040458002) (w 0x25e12c800080a7 0x71c24989cb15c1 0x64c30b82e107ee 0x1be41d088df07c6)) (q (w 0x1dc43b6870f012e 0x19cc3358001007e 0x1a044c240979036 0x1bea04cc4190926) (w 0x1a745f780bd8016 0x2640eb86f90b6a 0x25c0a584e901d2 0x18ac2fc86b50ae2))))) (q (q (q (q (w 0x142450486090dc6 0x11402985af0b6a 0x13d2022c03f0002 0x57c29184031a92) (w 0x13fc33086ab01d6 0x1e5c3d881330c3e 0x9143ba87cb0f8a 0x11fc037817b0136)) (q (w 0x19cc14d86d1007e 0x254430485f91036 0x104c00080451056 0x1adc557405380fe) (w 0x1be02284ab00a6 0x3a403789590e01 0x17e431584e90296 0x1be37980450c12))) (q (q (w 0x1c0203fc69d0011 0x1bc25d4097808a 0x26e300811c8133 0x1b4404d83d7012d) (w 0x17e440d86730536 0x14c37980450c12 0x298c486409b8132 0x1be432c8a8914f2)) (q (w 0x1824315881b0cd6 0x126c51d40cb8e3a 0xfc099812f0df6 0x3a404c882b12a2) (w 0x11402980970c3e 0x124a068c6f30136 0x155c01784f3007a 0x9c42b380950cda)))) (q (q (q (w 0x25c06883d70c32 0x1bcc03780990136 0x19cc14d86d1007e 0x430485f91036) (w 0xbe0178abe807b 0x13a44ac80e90125 0x18242fc862b0296 0x1cfc5b4834680df)) (q (w 0x206c339829b0da2 0x401e86090bf2 0x172049c6f3008a 0x12ec249806f07e2) (w 0x401e84e7130e 0x24c3798053008a 0xeb401780ca80bb 0xfc3e887b30b9e))) (q (q (w 0x14c379809300ba 0x2660008045007a 0x26e12988b70d99 0x1524265801705e9) (w 0x2542b38271058e 0x26c30f866d01d2 0x264037802f12ea 0x139c379809300ba)) (q (w 0x4022803f007a 0x1a745f7402f80a6 0x63c5a08012807b 0x263c04a866d01a6) (w 0x4425581c504b2 0x1cdc13f84bb0ae2 0x1bcc03a8045007e 0x40178571046e))))))))) (q (q (q (q (q (q (q (q (w 0x52c074803c80a7 0x18ac2fc84e912b2 0xfc25582590c12 0xf6000802f008a) (w 0x12ea02ec2390371 0xbc03a8053007a 0x3da029c6f30002 0x206c339829b0da2)) (q (w 0x172037c6090bf2 0xb1c1628197048e 0x19b404a895704e2 0x182430e806f0266) (w 0x25c2b8803d032a 0xfc03a86f300a6 0x39a01ec02f0002 0xfe27282cd1582))) (q (q (w 0x139c01f88771ad1 0x11401e801b1c9a 0x645c802f0002 0x1bd200dc09d01bd) (w 0x66c0be402f8002 0x182425b861d0256 0xd9a01ec0f309a2 0xfe37a836b00ee)) (q (w 0x29da022c95506cd 0x864379805384f2 0x86c3c5405d805e 0x1be00087870f0a) (w 0x1ab203ac68912a9 0xd9c03a82790a06 0x174037821903f2 0x1d614d863f0de6)))) (q (q (q (w 0x1c1a049c57d0449 0x1a24022407580ea 0x2660798ad6812f 0x80a04dc2190eea) (w 0x86404c409d81e6 0x45c17f83e48197 0x15f40cc80cb01a3 0x24343fd85dd0cd6)) (q (w 0x9e410c83fb1036 0x104c29b809b01bb 0x1d402e802f012e 0x7e404b407583f2) (w 0x1e143dd80cb0f0a 0x1c1c000805d00ea 0x1b0c25885ae80eb 0x1ad4304862b0536))) (q (q (w 0x404bc76b0dc6 0x1e0c2a685ae81eb 0x3d44aa85ca81ef 0x7e434480010f0e) (w 0x3ee1578a3681eb 0x13a207ec1590271 0x1e1a08bc6090c56 0x3da04bc001012e)) (q (w 0x25c2e58b690e7e 0x1d40fc80010ed6 0x3de54a8494812f 0x24a08ec38f12ba) (w 0x31b41fa827906f6 0x18fc10c872d0bb6 0xa6c36886c30d4e 0x24e40d866b07c2))))) (q (q (q (q (w 0xa6c0cb863f0ced 0xdac03b89c10ac2 0x86402e802b03f2 0xdfc049411f81ea) (w 0x25542b0843307c2 0x1a2402e84130056 0xa6c36180f503f2 0x24e08f881b0cd6)) (q (w 0x37c22884530645 0x3141bf81a308fa 0x1e5c13c8ab50cee 0x24c3ba87c70f62) (w 0xa6c31f86c30da2 0x86402e85b5023e 0x21d423b409381ea 0x19ac304862b0e26))) (q (q (w 0x19ac4aa86371036 0x86408e84131036 0xbc0fc86890dfe 0x17603a805d0126) (w 0xf403ac0f3022d 0x43b587870f16 0x177412b817c807b 0x18740008a3d0de6)) (q (w 0x182431580f303fe 0x17427d803d0432 0x1dd46b987c68127 0x18fc01e82190126) (w 0x25c02e84fb0536 0x86404c805c807b 0xf638386ff007a 0x4ea02ec2790e8d)))) (q (q (q (w 0x1dd443e850d0042 0x24e3158aba8043 0x2c8c12e80fd0a81 0xacc10a821102aa) (w 0x17e41bb84fb0126 0x82049c703038a 0x6844b6860d0422 0x43b58779049e)) (q (w 0x182430e829b0c7e 0x25e48086f48043 0x1bcc06fc4fb0002 0x3f613c86ca81eb) (w 0x8400081178dea 0x1462010c0f509f6 0x174a08fc3150a36 0x49e4ae84d7012a))) (q (q (w 0xf1c097c071075d 0xd9c03b88610252 0x1bcc01781c503f2 0x3cc10241318042) (w 0x71409cc787026f 0x182431580010ed6 0xcda0a5c1310277 0x17b42f3868d074a)) (q (w 0x3cc078814f8bde 0x192c10282150422 0x9e44308b230256 0x1ad40a586f3038a) (w 0x1824371862b0bf2 0x13ec01084130262 0x52e34c86ea8263 0x1afc27c898117a5)))))) (q (q (q (q (q (w 0x16d459041538b6a 0xf409881f902a6 0x36120a9c0f50826 0x255423040938126) (w 0x1824353809302ab 0x3d434481530536 0x4c401e81f9005e 0x14942bb80f88127)) (q (w 0x17242e385430a4e 0x124c24b844706ee 0x854108870f0856 0x2740d082170566) (w 0x43ba876b0ef2 0x18ac14d86d10d4e 0x409c409d8c12 0x3e60e286090c56))) (q (q (w 0x2740e28d110409 0x24c304862b0042 0x1e0a010c03d0262 0x16ba049c7d70bae) (w 0x146c5f440218042 0x243328bb4813b 0xc9416c83151252 0x20b42268377073e)) (q (w 0x4c634485b50ee2 0xe843f483f30989 0xc041f88b470df2 0x1dc4416844d0d82) (w 0x1dd409885b501e6 0xd5c27d81f90ee6 0xd840514131807a 0x245c36040a38f5e)))) (q (q (q (w 0xa6c368863f089a 0x21840bb82048273 0x7144808153897e 0x18ac27d802f0262) (w 0x1b92098c5af0c12 0x5663b986f913de 0x37a20afc3fd12fd 0x1dc20b6c42d10ba)) (q (w 0x17620bac77313c2 0x4ec43089a1013a 0x113420983a1038a 0xfc2da86f30df6) (w 0xdc00081f90262 0x4c401f86f3038a 0xde2d7800103f2 0x210201fc02b0361))) (q (q (w 0x16f41e0409d8856 0x1b442fc86730a66 0xa6c304881b131e 0xc4408286f3013a) (w 0xdc01f80010b6a 0xde2d7803d0042 0x1c4201fc2170cd1 0x1e1415784ef12aa)) (q (w 0x19ac02284130056 0x1a2407a80011036 0x1162d7803703f2 0x11204ec5b514a5) (w 0x7140a941318276 0x4c4304862b0de6 0x6c4814131808a 0x81410a821101e2))))) (q (q (q (q (w 0x9e4095898f1576 0x16d42ce81c510c2 0x19ac304862b03f2 0x4c409d84131036) (w 0x1bea022c037008a 0x1142d741318272 0x7140a980f8808b 0x3d4304862b0de6)) (q (w 0x14cc0c440f98b5e 0x29cc56d813b8f06 0x7e4344815482a7 0x3e420986f302a6) (w 0x401e8021008a 0x8401e804515b6 0x18ac09b817882ef 0x2b6c4c781c50c12))) (q (q (w 0x5dc590815304f2 0x29cc20980370002 0xf4010804501f2 0xfec22240218b5e) (w 0xf63008954806f 0x180448740458e22 0x86432540f98112 0x1bd40a9c707038a)) (q (w 0xada0bbc6f30002 0x5ee3248653032e 0x1bcc323863f00b9 0x1d3c245405d83f2) (w 0x636078820482fb 0x844591812b029d 0xccc13c8861042a 0x63e0bb85ae829f)))) (q (q (q (w 0x19e4368817d0575 0x4ac00d417d8c7e 0x18c40c6825d04be 0x375c125401b8c46) (w 0x2b4c50d412b8b2e 0x2c3c1419589da 0x66e01080010ed6 0xe6c2d484bd07dd)) (q (w 0x157c2b1820f0ae6 0x18ac24d81c51576 0x6c637186b50c12 0x161a0e9c9130f35) (w 0x25cc51c41d789d6 0x8d612587de8437 0x19f411bc2910011 0x8e4093819a8473))) (q (q (w 0x1b8c35a802101be 0x16ac0eb85a681bf 0x10b409580e70486 0x1be41d08b070e1e) (w 0x63c3b98771114e 0x1462095c5b50042 0xcbc341851f0986 0x4aa0ebc6870822)) (q (w 0x16d440d80df0cd6 0x75c0c788a70df2 0x37e00080210a6a 0x1e12095c4410ee5) (w 0x2b440d840938126 0x1be4480819a8363 0x1ad401084fb0362 0x1bd20d8c18f0dc6))))))) (q (q (q (q (q (q (w 0x6ec664423985e6 0x90619885170066 0x6ec2c680c917dd 0x18ac0d884a30472) (w 0x840c780010c12 0x37c2da812b038a 0x34c0c580128363 0x14640948263012a)) (q (w 0x1ad405e84a30482 0x63c01080010dc6 0x104c01585350b6a 0x2f606f81b10de6) (w 0x25743d681d7046d 0xc9c36b82d50002 0x153a05ec021017a 0x4aa06fc68f0d8a))) (q (q (w 0x25e27d8001012e 0xe842998b070089 0x1163c287830312 0x71420981930df5) (w 0x63c05e80970de6 0x6c0be40bd8b6a 0x19a41fc8211042a 0x9e40e2897f07e6)) (q (w 0x45c379401b889a 0xea43c141178002 0x17e435a818d029e 0x104c30486e30c56) (w 0x45c379812b838a 0x8425684fb0002 0x2f62da80bd022f 0x5640a7c42d0469)))) (q (q (q (w 0x2f4462838d0b6a 0x1120bec021031e 0x206c48081898cd6 0x16d40be84fb0002) (w 0x2f40c788c50df2 0x37e00080df0042 0x1dc436083f10d5d 0x63c05e85b50ee6)) (q (w 0x21320c5c0df0042 0x5ec342418d889a 0xfc420f848d117a 0x6c610f86af06ee) (w 0xd3c0ebcb8118e9 0x1c5c51c821b0d92 0x7dc01f850b0a2a 0x63422388e50362))) (q (q (w 0x6c613c84e5109a 0x19a11ac41f0d5d 0x2b441d78b81069e 0x19c455686c9043e) (w 0x3a439980950252 0x20d44a6825d0cde 0x18fc311863103fe 0x5ec1d586750db6)) (q (w 0x2c2411a8719042e 0x19e13c81c509ca 0x2c62f86410d71 0x19c37c81f70a16) (w 0x62c37a81b10f5e 0x2f42da80210002 0x153a033c0df031e 0x2a6c1a7868f03ae))))) (q (q (q (q (w 0x28e410d86c9061a 0xac0fb850b0a2a 0x139400080df00ce 0x19e0c78021017a) (w 0x1e0c388844d02bd 0x6c38c40df8f0a 0x53c06f803f0e2e 0x23141c6817d0df2)) (q (w 0x63c05e85b50002 0x7c200dc0670042 0x28bc6f280e70486 0x175c360837707e2) (w 0x37e27287850f06 0x28bc6f28a210e1d 0xa0c1bb83f10446 0x18542fb87e30502))) (q (q (w 0x1dcc3b8876d089a 0x400d80df0aba 0x16d40c7802103f2 0x4aa00dc067017a) (w 0x6c37984ad09f6 0x8400085b500ce 0x18fc31182048037 0x2ab40cb80e915c6)) (q (w 0x1bcc0e2895d0ea2 0x19e00d8141005e 0x19e03385b5022d 0x1a14107864902e5) (w 0x1134216848b1bca 0x1dac3b9877102b2 0xe3429685b50002 0x5ac1de8377118a)))) (q (q (q (w 0x63c033864d02c6 0x156205ec01b0042 0x1e143c1819b089a 0x1ac47240df8002) (w 0x1ae426818d0e2e 0x1ac40358df90f5d 0x2b8c593863f012a 0x2f406f8279007e)) (q (w 0x5ac37c88770936 0xc344a0838b032e 0x19346da88c506ee 0x19c2da83bd0a5a) (w 0x6c010818f03f2 0x16d408b8096807f 0x295406f4067807e 0x83c126841f0df2))) (q (q (w 0x16d43a9858b1aaa 0xddc1c5819715ca 0x13941de852d0c9a 0x7e4000803f00ce) (w 0x3840728021031e 0x49c379403f8036 0x153a033c03f005e 0x5ac43b868f1bee)) (q (w 0x19346da830d1282 0x40338117077a 0xfc00d8021031e 0x62440d40678b6a) (w 0x10dc005811e80d7 0x9e422683a10b92 0x1bec36886730d6a 0x104c14d881b0dc6)))))) (q (q (q (q (q (w 0x2c0c987ae8017 0x50437981c500d6 0x6c010818f0002 0x2e2da803f0826) (w 0x126c05081c70ac5 0x133c5f5830f0bfe 0x150c18b831d0872 0x36422683a1090e)) (q (w 0x1db43fa81750342 0x1dac3bc87730ee2 0x1a9c33986b50256 0xa6c40d86e30cf2) (w 0x13ec0fc80010016 0x6c0708021095a 0x19c2da803f0826 0x1d4c0488d548017))) (q (q (w 0x153c57280cf0b16 0xc340b588770d1e 0x13941de864d1b6a 0x39401f80670016) (w 0x840c780010036 0x4ec4b686388017 0x1bcc0e28311020a 0x242437c800101ea)) (q (w 0x840c7800b0b6a 0xa1c65789ae8037 0x260405d84930d06 0x1afc14884d70622) (w 0x400d86f30256 0x2c2da84ad09f6 0xce40fc8021031e 0x6e005818f0042)))) (q (q (q (w 0x240201fc1930f05 0xbc37980fd09f6 0x1ae2ae86f280cf 0xbc0108067031e) (w 0x16d40e2803e80cf 0x19c37984130002 0x25424c403f831e 0x269c21583d90123)) (q (w 0xc341cb8a2d16e2 0x103c06940979b0a 0x10ac04a89a7092e 0x4142308c490ffe) (w 0x1bcc0e280970002 0x16d401f801b00ce 0x4aa00dc18f0016 0x4379801b0b6a))) (q (q (w 0x19c01084ad09f6 0x2df44d78d688037 0x63c005801b09ca 0x357a005c5af0042) (w 0x3244df401b93ca 0x18243158021911a 0xfe4ae81c50016 0x3a403d82a50b95)) (q (w 0x2aec1028aa7021e 0x6431482a1002e 0x7e4000895d007e 0x71400586090c56) (w 0x19e10087ca807f 0x404a80ab10b5 0x2c4ae8020812f 0xc542238cb28043))))) (q (q (q (q (w 0x275462d80a18ac6 0x1e2c3bf87891316 0x1ad414d86790f0a 0x2ee41589510dc6) (w 0x375403384b10e0d 0x18ac14d86c303f2 0x19e37186b50c12 0x147429d85790035)) (q (w 0x1a9c24e855f080a 0x1ad40e2882b12a2 0xa6c31f860d0dc6 0x2a340d183048037) (w 0x6ac3cb84e10422 0xa6c353801b0666 0x12fa00dc58f1202 0x19c00d87c7034e))) (q (q (w 0x20ac4a8829b0c7e 0x18ac01080bb1202 0x40e280970c12 0x176200dc6f30016) (w 0x195c46989f10142 0x25c01080bb0036 0x1ad4304862b0002 0x2c41589510dc6)) (q (w 0x1b200dc6f3038a 0x23a447780cd12f2 0x8bc01c802d1b4a 0x2a9c08780e90106) (w 0x4143628017040a 0x98c12e809504e2 0x257400c81290c52 0x17e431581f90002)))) (q (q (q (w 0x1bcc0e2800b0c12 0x36a429d40198036 0x400d80190126 0x6c00c80b70de6) (w 0x6404989011626 0x254400086f30036 0x34a00cc00b1056 0x30d43db401b8122)) (q (w 0x8b43ce801b0082 0x1b8c35a881b0cb6 0x1a3a010c1c50056 0x25c069802d825e) (w 0x6437980350042 0x6600581f90002 0x1bd42e685bd0dd5 0x1bca010c6f30002))) (q (q (w 0x10641854035807e 0x22f426785ac807f 0xb7c19984b5041e 0xfc37c879d0fda) (w 0x158c2af839b0ae6 0x1b8c35a8691093a 0x2bac3c4403f838a 0x1e1c3c5877f0f06)) (q (w 0x54c01f86fe80cf 0xd403389010032 0x441589510042 0x1c0200cc6f30016) (w 0x2aec15a82110c9e 0x18ac0bb858f0e06 0x6437986f50c12 0x319200cc0010016)))))))) (q (q (q (q (q (q (w 0x262c134895b0a72 0x7e43c3878b0f12 0x182430e80010ed6 0x20ac4a886e30d22) (w 0x2ce2010c0190016 0xdbc3b640358266 0xc541ad83770082 0x2754630818305b2)) (q (w 0x1ddc3bc80f31286 0xa6c353877511e6 0x1b8c34886090c3a 0x64005882b12a2) (w 0x244c3e6403f8042 0x714099886080db 0x24409b87c48123 0x64010803f038a))) (q (q (w 0x6600586090c56 0x36aa010cc850dd5 0x21840cb81290192 0x714304862b097e) (w 0x24e0238008807f 0x1bcc000803f0de9 0x34c04b8044807f 0x4379802d0036)) (q (w 0x11640d866b0826 0x49c00d80c90025 0x18ac01786f3038a 0x6400584ab0c12) (w 0x61201fc03f0056 0x84404bc51d0506 0x68440c896d12c6 0x43bb876b0ef2)))) (q (q (q (w 0x1a9c31f8019095a 0x66005803f0536 0xbc081891b0f99 0x18242fc8019038a) (w 0x1c0200cc00b007e 0xbc379800b006a 0x1a8a00cc019007e 0x2164069403f8e82)) (q (w 0x2de6ea84708143 0x1bcc05dc29b0c7e 0x1bd205ec0010dea 0x2de14d863f016e) (w 0x3263c7876702a1 0x336016803f01a5 0x1e0c26d855301b5 0x1cac25d803d0c02))) (q (q (w 0x1e143c7823307f6 0x1b4438084130f16 0x332067c0010536 0x3754066c00b0002) (w 0x182431580cf01b3 0x2f400586f30032 0x4037878e819f 0x3743ea406f817a)) (q (w 0xcaa06dc6f308d2 0x1bc06d87bf0fca 0x1a9c05e87010826 0x400580cf0536) (w 0x1e2c064878480df 0x1bc25684690193 0x1a9c368882b12a2 0x2c38080cf0536))))) (q (q (q (q (w 0x36e00080190de6 0x1794068c19901a1 0x1f5440388dd04f6 0x4cc209802b01b6) (w 0x17e4361829d0cd6 0x254403784ad0192 0xa6c35386d11056 0x6437980bd0e02)) (q (w 0x33c000800b0c12 0x36c23487be81b7 0x254403784ad0192 0xa6c41586a70da2) (w 0x640008701019e 0x1c02037c00b0de6 0x1bc381858f1076 0x2c379802f0032))) (q (q (w 0x33e4b288dc8193 0xad42bf81bf0c95 0x14740f684830bbe 0x1bf4380870304f2) (w 0x376078820281b7 0xba067c0cf0e01 0x1bcc037858f01b6 0x1be064800b0032)) (q (w 0x135a064c6010aa5 0xfe4ae800b007e 0x16f438e883b0e3d 0x29dc1078c8281b7) (w 0x4215803d020a 0xbc03786f301b6 0x6405e858f0016 0x36c07e86f281b7)))) (q (q (q (w 0x1ba437b40db805e 0x89206fc4130dfe 0x1bdc376837f08be 0x7b44fc80c5078a) (w 0x1c0401f803d020a 0xbc38380011baa 0x1b4436186a70c7e 0x36c304862b0536)) (q (w 0x111c537403f8016 0x26a434d8b3505f6 0x1bc01f84610192 0xbc38386f30056) (w 0xfe381800b01b6 0x111c13c81ed0e01 0x15fa062c42b0926 0x19dc325851d037e))) (q (q (w 0x32614d863f0e02 0xad410b896f0e39 0x11846c283770192 0x163c03786f3018a) (w 0x1a9c0178019007e 0x1c0c00580db0536 0x64067802e8033 0x17c200cc00b0de6)) (q (w 0x24d40e181fb0086 0x182430e86a911d6 0x664286403f8422 0x3e45384043825a) (w 0x1df431d87731012 0x405b81f90002 0x2de04886f480df 0x457b806f0de6)))))) (q (q (q (w 0x2c14d863f03f2 0x4a463e8c1080df 0x31625f8861032e 0x7e437981c5005e) (w 0x326037800b0032 0xeac52a82810a51 0x1b8c348829b0c7e 0x84410a84e2819f)) (q (w 0x1dd40798043019e 0x43bb876b11e6 0x182430e80190a6e 0x10e00586e30d22) (w 0x1bd404880750f89 0x163c064804300eb 0x114005800100de 0x1c0400086f3016e))) (w 0x438016 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581242),(5,15772106807),(6,58830448975883),(8,1581239),(9,8523413693231168536719),(12,16107651127),(13,5239393266628748042273),(16,136904298659864),(17,479173070185680136428511368532915827367968),(18,23878683248332630254567439),(21,1761313),(22,1008911879244202017),(23,1523776),(26,34760565209918777680322593),(27,544998783340732503),(29,136901748514995),(30,10537345070),(31,2170413441764194269216076972023840),(33,1035951072080715831),(34,8264979077778179997729),(35,9597706286),(37,8486434621845811585070),(38,8523359635189950996526),(40,8634008573885799260206),(41,35738087784480),(42,927820147581829167),(45,614090803299794633977718489120),(46,9150422765828447789088),(50,1728719),(51,7342826558471408607628551009493056),(52,6899897521421925163148),(53,75264524642087970351357984),(54,72544182730521545141510176),(57,70730646958599258543751206),(58,70730646814484067447660591),(62,1117019163707097185),(63,1040424982209970222),(66,118209782038662),(70,75264524655616365983866994),(73,80273946492974),(75,61146921975065359761625190452133527600),(76,56628607377455),(77,69520097361607890431303727),(78,8670834459104164446240),(80,10537255046),(81,383879886651986940982241670878007843241994),(86,102816485187731),(87,6899906541816393212043),(89,1035928528602734689),(93,1116928445675659296),(94,136351924543520),(95,436884900130562074),(96,9150404799259365212192),(97,8264843990133142904864),(98,41377110008945444931796585114126106656),(101,544992184123187247),(102,93700015999179103626706977),(104,56826768709679001659074070569980141615),(107,9150666050926625734753),(108,767597786022730927736678105121),(110,1396146674501804039),(111,8486430074259611713569),(118,31131758528153741401669642),(123,123709018464398),(125,6937153601552074832632142178738240),(126,1080899648656629792),(127,1121499123834781831),(128,1040455771018895529),(130,105565599793213),(131,74961924054142260064706606),(132,127005942538378),(133,819747502366441519),(134,1035920284480225327),(136,8892384585907574980655),(137,6125540257300004097690147737665578),(142,132506252337198),(144,72542412189929220567097390),(145,8302007716803763339417),(152,9187460386756799979552),(156,9186915447903353266208),(158,8892366574258851520558),(159,95119232557102),(162,102815813951534),(163,12765664862997775097882),(164,113809990762630),(165,684582881515200544),(166,864788446778294319),(170,85771168522273),(174,75264524655623515695046702),(176,2434168957718266375670546225823776),(178,12987489698378708353056),(179,108203325485551235583762470),(182,9187564028380088311922),(183,8117486213078185050250),(186,67707889516568129596637242),(187,136351925035063),(188,8486484144393913065499),(189,1072090833036800216650649886766),(191,1360113478899417102),(192,1360113478899384334),(195,97318255845422),(200,75264524655623514420158579),(202,9187519004480456212649),(207,114861530536284879497953360),(212,106114751766574),(214,136902151053358),(215,579421832738861276574572347418),(217,74961665925839760250421337),(218,8892384612299746959553),(219,864792845160382511),(220,1080961228892078127),(229,34456378341592113233592338),(230,9187460449436949430387),(231,4888632700813504772400412660973600),(233,72543149586752627840245792),(234,119854485659731),(236,56826413423925238221193362),(237,569508639911113083534466506799),(238,103915459821614),(239,6368958884011645846577117779017768),(241,594278926746589214411564908576),(242,123616834501677389017579552),(243,106115490029747),(244,4243233075995502854223),(247,1396151622304055321),(249,1117012568784511008),(250,65893541421349664530628668),(251,75264524642109967228846195),(254,132503030833198),(255,1396146674501828646),(257,170428060852262),(258,170427993702438),(259,594278926599015239825683587153),(260,127005875298350),(262,1121499123901980838),(272,871584749101432031530571120672),(276,10335903790),(287,1035945575932190859),(296,819739804778512417),(298,96768164454446),(300,9187559536327413842035),(304,1414163272302936090),(306,106393515591103980252037152),(307,58337570698430879232106642),(308,7261682063566002567025611843829807),(309,67707889516590669651984416),(315,409863304178384925),(317,1414162722278776874),(332,75264524642091273853288628),(333,413),(334,28724166703),(339,517289347619380263718387602280466688049181),(340,9150422813657874776121),(347,1441187618913452080),(348,28992725175),(350,1441187618644951072),(351,7261870236195257180381788319965222),(352,827016490425814930981164548110),(357,869298093383794735),(359,34457559077345613054541851),(365,132506252402845),(366,8855473049823051710520),(371,114856808354500720858873916),(373,111228887008326351158304815),(379,569518312498405754068088193139),(382,1085468126852767790),(390,136903225057395),(391,8560329705972183662639),(392,136904298848413),(400,32039633637626512138633226),(406,129206509297710),(409,63225878478903),(412,9187564045425673248975),(413,15054128497742792220704),(415,36574249298940924623806496),(416,8634058125027579084846),(417,15200626076826045120544),(419,114860719424547719092600891),(421,8523413684433464639535),(424,69823804979453883109654575),(425,72544183117861903179186236),(426,58337570675911231357968430),(431,826971452515142071626267508750),(433,32342566095827116572925966),(435,123155503390753),(438,1121528812326428718),(446,7140022271288687837966529754488864),(449,9187564034978970435768),(450,126039150752949568481230926),(454,9187564045424532250829),(457,132506252378321),(462,9187564044321865908271),(465,9150638968851158327395),(467,2332742051094473960094833853136902),(471,9799065646),(473,1053944579802603566),(474,7121289991998250762394),(476,9597673518),(481,981886983817895994),(483,8486322022506594091054),(485,80273946525742),(488,7084387479601428234272),(490,102816149495854),(491,114860719424538918838427707),(492,66498742439654141279289496),(493,579425459663930110096673128494),(494,136905372475561),(495,1072111691360831840131811246127),(497,188022394642514),(498,188022394642502),(499,1585390228767113248),(500,132506856202409),(501,828762948562632750),(502,74961444416261848979669079),(511,75264524642109967228846272),(516,8486331036855090610223),(517,911198831170347113478928072752),(521,704545),(523,702628070041542716),(525,131953543487535),(526,1121528812796452979),(536,9150593980686123450457),(541,1558296054712582170),(542,1035925232282550319),(545,70729023460508926341382190),(546,63228026224727),(548,19109620058468685349271497615656173574),(549,132506252337328),(555,224306882388040),(558,1013427026764472460),(560,85772108046369),(561,75264524655623515695136815),(565,940931153109909556066077073440),(566,9187564034978500583605),(567,522480784801194034),(568,1441187618846343200),(569,63778184716348),(570,12987624806367529459744),(572,8486484171882576412759),(573,12765628834750780792858),(583,11806425149670160719904),(596,8597218666330316947502),(597,15705333875),(601,544998782669348889),(604,70730204160225928132247598),(605,1794162),(607,35738087718944),(608,132502762119214),(619,13892796462),(620,13208413748962376736809),(622,8560329684531908362287),(623,15053047625036465766440),(627,1085496168560730313),(638,1053939631060500527),(639,114860719424477891580616733),(640,8301976199303757439023),(641,11806425149670160793647),(642,1085484072321990798),(643,932341891298582574),(647,932341891499909166),(661,8523413693780991590447),(663,1080899648455303200),(664,1121528814205984817),(665,8043645193032022056987),(670,101709188136992),(671,1657386792527921200),(674,9150566931048664883227),(675,6936786505969716887691),(677,1585320401255989280),(679,123158188490785),(681,1053956124741550126),(682,11142698173774585708558),(685,8539508527291192037313336746631223),(690,16443531378),(691,481918149437284378),(692,544998783340732476),(693,106113409425454),(694,11806425149669288181789),(695,15235178610),(701,13651707627111436935255),(704,136905641074802),(705,136905640812658),(706,8338887703498350567538),(708,1855606206409343008),(712,940945655496914586780666634288),(713,8523413693231168675886),(714,36574175444396339576037408),(716,8633913987296025198638),(717,1693419988130136120),(719,62129386946608),(721,1080987620124246216),(727,1925234),(728,6368825186185023938097789209231366),(729,136902151200949),(733,128657491705971),(734,292766415063351321),(737,123155772538913),(738,208914994790460),(739,208914994659388),(740,208914457788476),(741,1116998272919207993),(743,9150638986442740015159),(744,424),(747,53332421509152),(750,35738154893360),(751,62129588273200),(752,508960090113040416),(753,96722588789153246367678496),(754,113643491624268673533354039),(756,8486466158039661658246),(759,224853617901608),(760,11142315338119445266446),(761,3449143),(763,53332488618016),(764,3547451),(765,1121528812863414441),(766,3186971),(768,10537230382),(769,1058472370162286638),(770,4464630029828141572125),(772,432),(773,3187043),(774,11806425149669825126432),(775,1085496166010282030),(776,614088989948012807706455433368),(777,103916399558813),(779,12618694466434170249307),(780,9150666030585996312623),(781,11142342363015744405542),(782,3547439),(784,11437526296992653131814),(786,12282052742),(787,614085967375191324302462369824),(789,3547447),(790,36269877760486248263516184),(791,3350841),(794,74962293200719308578742414),(798,8486466158589753491595),(801,36574249190831991028121632),(802,411078048215947592297046454630857218318378),(803,3383355),(804,3547457),(805,3758546994),(810,136903694753961),(811,1080992568462647392),(813,3514703),(814,544971293066715168),(817,74962256118053581148258392),(819,3449175),(821,3514711),(822,7896134311184134504495),(825,3514715),(827,1441187618846343216),(829,106394327545140722933628960),(831,13355951674954057736271),(835,129204093018158),(839,123158188458017),(840,3449191),(841,3481959),(842,886401642377635721902182293551),(843,8892371074009248358446),(844,292766964819165209),(845,74962256266689967145156760),(846,127005002620974),(847,3481963),(849,8633913987296629211182),(852,35738154827808),(854,8855473083357954768943),(857,1499274),(858,3449203),(861,105563586494497),(862,4464548963384440389657),(864,53332421574688),(867,8080651302515938771098),(869,1080899648723738656),(871,74962256262181963698995232),(873,886437612163876186140134916160),(874,96722588789153246367670304),(876,11806461178467112640544),(878,75264524637605818181296335),(879,1085496168627437740),(881,420),(884,3948067152569081397327),(887,1058472370632253579),(898,9150449851748313333792),(901,36574249231379233027620896),(902,8523328073703642333216),(906,4543789635498434097596882393235481),(914,103371644007129452095668311),(925,114363102224523),(927,132506252435609),(929,1080970025790406703),(930,69521389070625237620080840),(931,96723215973921764250345504),(932,126458199212111),(934,96722920708922994317451296),(937,1121523865061326963),(941,9150548930945954291766),(951,14020070494802197045277),(957,616564870211051010642616639692),(987,827014676889565655717609332750),(992,1085495068377948360),(1001,59487983428382150590640564383324520527),(1004,123155503587415),(1006,14832836817),(1008,684613668176363552),(1009,53332488683552),(1012,517964540790104090),(1013,9150666047626010296409),(1015,544988887333396512),(1016,1117005965138223182),(1019,83571004416057),(1025,53332220182560),(1026,517972787932479526),(1027,9150666047630171045977),(1028,9150593984536695742522),(1029,35737349390365),(1030,544988887400505424),(1031,66528171720760),(1035,100616656707630),(1037,428),(1038,9187564043225643262066),(1040,4464634545524142047297),(1041,11142315338119512449038),(1042,113812808974422),(1044,1085481323408703627),(1045,416),(1048,13577348635934796931113),(1049,103371644061172647422779471),(1050,114860719424482289627127837),(1053,36271980955053267146465312),(1054,136897050124345),(1055,517973337956999210),(1059,819733752497750062),(1060,74961001415156162498355282),(1061,3514721),(1063,9187564043225978830963),(1067,74962256307210263055564860),(1071,3099395317540793450536),(1072,35738087735338),(1074,616566985831266862540575596744),(1077,12618554794364931596367),(1078,8264798949191549976654),(1079,113809252540550),(1082,9150512885652033036366),(1083,9187564043225978699891),(1084,1121528813870080169),(1086,463901001410535438),(1088,9150593984536427307062),(1089,931005870987166365753912754266),(1091,1121514517064523893),(1092,132505044328562),(1094,14698537099),(1095,13893066891),(1096,136902151110825),(1097,911198831170329078187952701488),(1101,842267148361449518),(1102,12550627462),(1103,864771402401169472),(1104,11806461178467179749408),(1107,1121523315238363340),(1109,292766414593589277),(1110,70730425570698803507068954),(1111,66528171753532),(1113,886401642377635721902182555727),(1117,123708951339206),(1118,8043645190834743615543),(1119,299615645646305169030603210792),(1122,1121528813870309583),(1124,1062963874154029103),(1125,864793938631483456),(1126,1053928081825734717),(1127,1121528812863561843),(1128,1058451471387484224),(1129,8634112177563386011744),(1132,1499160),(1133,1121528813870227632),(1134,3947895998188907528239),(1135,5839142982),(1136,4243233075995502895183),(1138,123159933321309),(1139,91282754682809839562121230),(1141,481918149437308975),(1146,70730204160228680669446282),(1149,74962293200719305290121384),(1151,1859771),(1154,8633941019883402027051),(1155,616564265231168433073143865382),(1158,66527433523256),(1159,14429536390),(1160,1761418),(1161,508942495980576800),(1168,544988887400054809),(1169,8265123247398591406112),(1171,106115020071059),(1173,1666398390298755122),(1174,517972787932512298),(1177,8634112154473641828406),(1178,1747432393037717551),(1179,26391433527334),(1181,13892821131),(1182,8634112154473641590831),(1184,132505379938511),(1185,13208332681418425950255),(1186,4464630029828477116445),(1191,129206576603275),(1192,3416427),(1193,10268786822),(1197,91277847448039477437923375),(1198,13892706350),(1200,1085491220020134095),(1205,129205166727214),(1206,508942496047685664),(1213,123709018407069),(1215,34760196396652087829258272),(1216,136904298930380),(1217,113809789436038),(1220,13872496542762007986201),(1221,8634112159971199967296),(1222,9187577558973267247304),(1226,1040432681274720302),(1227,8043645193034236928064),(1229,134704403030131),(1230,1072090530805340806644345684000),(1232,53332421525578),(1234,1116998823077904536),(1235,15101264077),(1236,1117016417008984216),(1238,12987624840456080990240),(1240,15101296841),(1241,8265105217604838694970),(1242,14429937710),(1243,14564311239),(1244,792727003308638254),(1247,8633913987295756763182),(1248,11812266030),(1250,14698127495),(1251,134705007009907),(1252,1441187618644819997),(1254,34458333755015120319537184),(1256,12986944724889504055321),(1258,1630365194696540234),(1259,1121528813870252208),(1260,1499200),(1261,4888640139939974774716667598012592),(1263,1612416773058781282),(1267,14698127502),(1268,136902151184556),(1269,1085494518957400233),(1271,7896044216647773003834),(1274,1121528811319795827),(1277,1035913683047817277),(1278,1013429227197423765),(1279,132504104607790),(1280,8486475169637500305608),(1281,8486466158589753508040),(1284,1121523313761656947),(1286,75264118786712700137881800),(1288,36574249231377032057978909),(1289,136901614297260),(1290,1040445321497026649),(1292,132506252345520),(1295,1121523315976364201),(1297,8560329705974331457736),(1300,9187518998432672448654),(1302,131955691233486),(1305,134704738500723),(1306,12013617286),(1308,1121528814205984976),(1310,131954280636463),(1311,34760565381070958293868591),(1314,990898033444233364),(1315,1163291),(1317,8634058125577939419334),(1319,224854490456104),(1320,6125438744705404038538038238920710),(1321,8043645160598039691296),(1322,35737886392352),(1323,26297235985448724523532298),(1324,188029843734615),(1326,8117522241875204046988),(1328,8486511163792654278743),(1332,11142887365091109683214),(1333,9187564044875917402320),(1334,9187564043226247209074),(1337,136905372737755),(1338,53331682918429),(1339,35738154893344),(1340,1396182408629633049),(1341,4868357717034043433883951518048288),(1343,61481845719324408449308839558192717922),(1345,9187564043226247192749),(1349,132504104689837),(1351,508942495779250208),(1353,8486466127797655748697),(1355,508965588275159088),(1356,828762946549137454),(1358,14020070494803673833564),(1359,579425459663894030720105799722),(1360,6490987632594262360319798924501024),(1361,131957033476281),(1364,1441253589946695712),(1366,93469629595694),(1367,9150666051479267508390),(1369,132506252443860),(1371,481935193209544730),(1374,846825948758500339643409162319),(1377,544998784414605372),(1384,136903762043084),(1387,3758546982),(1388,1121523862913581171),(1389,136905372737693),(1390,105557143191584),(1394,123159598211278),(1396,1612416766616059942),(1398,1116992767508578336),(1399,132503232192558),(1400,842273747645841542),(1403,792356587177400502835592642592),(1404,1085496168560664777),(1406,4746653366473757432139193024839814),(1407,132505111232683),(1408,1540294300586926150),(1410,109412029908202684592807978),(1413,12987588814962026987552),(1415,103372308143979643743690822),(1416,7342801794834034060705374474338346),(1420,7600743172037384085561),(1422,1085496168627699915),(1423,114905475416096),(1429,9150512885651294593079),(1431,70730646877534465519370282),(1434,1080987620392681676),(1435,9150593986729276547159),(1440,100067437764751),(1442,1121530463137489065),(1455,106115557187752),(1460,132506251927705),(1464,123709890822301),(1473,12550643854),(1475,106114684625049),(1476,106115490029721),(1482,11585037213481465929757),(1484,1121502422705283248),(1497,9150666050929376960608),(1505,12482781245),(1507,117659959230603),(1508,101167352037514),(1509,8486511180284925698087),(1510,10268852362),(1512,1121528813870399654),(1513,123709555335325),(1521,1711429987989159996),(1522,1085473625686343726),(1525,1837521980254511180),(1526,106115490021547),(1527,8523413693231168536710),(1536,102815948431406),(1544,8486322025807008301102),(1552,119857237205085),(1558,6936818044912748806298),(1562,131956429406289),(1570,121510666248348),(1572,123709689503900),(1579,15101263953),(1581,12987016787981905813536),(1583,1121528814205984944),(1584,13577312603837364183087),(1585,1103505618395398300),(1586,13355929156955920621615),(1589,12618090917005437362255),(1596,12282118282),(1598,1121528814071316649),(1599,1117015863091470423),(1602,136904298659993),(1605,1117015867252736089),(1606,7896134288640320413774),(1617,1121502422637977753),(1621,100615851303058),(1633,4746653365566915461945481910894726),(1636,96768432914478),(1649,103371422700298190545748056),(1652,1117012564825276509),(1655,7121285483450149871763),(1657,12618117945200271351833),(1658,136903225057464),(1670,8486430115490425069607),(1673,126456051392551),(1683,9150620988537844391975),(1692,96722699510146236577939504),(1706,1121530463808970936),(1716,136905372737756),(1730,136904298856605),(1743,1117012562409168989),(1746,96768164479022),(1748,14630527069),(1749,96768433111086),(1750,1121528814071259185),(1752,927827290380312637),(1754,1121528813870096557),(1755,10469515325),(1766,100065759207481),(1768,1040432130646196270),(1770,136343804387383),(1778,1121528813870317752),(1785,1080992567254687822),(1799,9150639005135377129515),(1821,1532018),(1826,66497856833785376934101131)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2527455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bcc0e280c50175 0xbc00c800b03f2 0x6456d815480df 0xbc00d80470086) (w 0x6e0bb86f300de 0x2c00080750de5 0x2bfc608401b8036 0x2ba458e404386da)) (q (w 0x2504282837105b2 0x17144438a0280df 0xe242a8851b0692 0x162203ac16d05a2) (w 0x10c1bb829b0976 0x65c00c80bd0036 0xbc37981f9097e 0x1cf427f87b88123))) (q (q (w 0x2bdc3918b690e7e 0x6400581f90002 0x16f4238820f0042 0x18fc048802f0db2) (w 0x18242fc829b0da2 0x86379881b0ce6 0x414048c5330acd 0xbc02e8020816f)) (q (w 0x2ee00d84ba80bb 0x1c62062c0750e39 0x7c05180750272 0x7ec49a85f10bfa) (w 0x3142b388eb0386 0x1b4413c86090c3a 0x83c25f81970b7a 0xa6c31f84710422)))) (q (q (q (w 0x1ef409c87b2803f 0x1e5409c879280eb 0x2ec00f8075007e 0x6402e827908e2) (w 0x2c14d863f0036 0x7e01780210de6 0x8600c873f0dd5 0x843808adb07ad)) (q (w 0xbc00f805d0b7a 0xa6c36880190de6 0x206c33986090bf2 0x4a41e3401f8016) (w 0x254351801504c2 0xb406680d30566 0x17e431581f90002 0xbc00f800b0c12))) (q (q (w 0xad456b40218de6 0xad404c86fe805b 0xbc379802111ba 0x8600f800b0e02) (w 0x12ec01fc0df0df5 0x1c0408e8a1906ee 0x65c6ea867680bb 0x1bcc14d863f00ba)) (q (w 0x84017800b0036 0x1ba202ec019003e 0x1c0421586ff18ae 0x2b6c23086fb070a) (w 0xbc209800b1056 0x17425d801f023a 0x6e00c80210036 0xbc00d809b0ef9))))) (q (q (q (q (w 0x26e06587d080bb 0x3cc04d802d12b5 0x174304861d0dfe 0x6c00f800b005e) (w 0x2b6c53980b6805b 0x64000876b0f12 0xad404c405d8016 0x1c042b388dd02f2)) (q (w 0x2b6c53981050de6 0x17400580190002 0x7c010801b005a 0x5bc05285988037) (w 0x124c10183d301d2 0xf5c5b48b71178e 0x28641c883930e02 0x19cc2fc86d103f2))) (q (q (w 0x65c273802b1036 0x12ec14d863f0cee 0x1bcc13c821902f6 0x2f4017862b01b2) (w 0x6c00580190c12 0x293c26f401f8e0e 0x8407582028043 0x17742df880d0606)) (q (w 0x19ac304862b01a2 0x166c2be85e51036 0x26cc14d86c30432 0x6c25685370ee6) (w 0x7c209802b0032 0x16c2010c02f017a 0x36250800d01ba 0x6742b385ef0d1a)))) (q (q (q (w 0x237413c827b0332 0x86401081330666 0x17e4315801b095a 0x1c04017801f0c12) (w 0x182c00640218016 0xad40cc819d0ace 0x9e413d8035126a 0x843be8e0f11ba)) (q (w 0x18ac00d84ad0e02 0x2f400586090bf2 0xd7a006c02f003e 0x1bec13d8059004a) (w 0x12ec099856711d6 0xe4c38086f70776 0x65c50c844b06ee 0x1bcc19982790cee))) (q (q (w 0x17e414d863f0432 0x104c40d865b0c12 0x34017801f017a 0x3638380190016) (w 0x7e38883fd14a5 0x6c00c806b005d 0xba010c045001a 0x1bcc14d863f08e2)) (q (w 0xb5c57788da804b 0x355457c85810b06 0x2c012820f1bca 0x8400d8019001a) (w 0xd9c01e854e8043 0x8601780010042 0x146c62f819711b9 0x20ac4a886f318ca)))))) (q (q (q (q (q (w 0x84231849b0e02 0x6c005801903f2 0x29b2010c02f001a 0x139c6b48a6b10ee) (w 0x6c005800d0042 0x109440e400b8032 0x361bb894104ca 0x135a00cc00b0de1)) (q (w 0xcb400c401b8d46 0x1e244c589d48043 0x223435940258f16 0x141c0cb84be805b) (w 0xc5401283db0072 0x1bcc4a8808b0bd2 0x844ae80011056 0x9600c8087005a))) (q (q (w 0x8a201ac50f0885 0x22c1ed8039847e 0x64043802d0b5e 0xb445144025804a) (w 0x257400d4045914e 0x154a00dc2090b5e 0x12e201cc02b0072 0xe4012405d9986)) (q (w 0x15bc4ca40258042 0x6ec08083b30073 0x26fc6d2813f0242 0x824010895d155a) (w 0x9601280010032 0x16ea035c6270ee5 0x640108099805a 0x39c0fe80348043)))) (q (q (q (w 0x17201ac02505fa 0x161416b4085810a 0x17a4194888900ca 0xb404280350116) (w 0x942d78051094e 0x9600c802112ba 0x9201ac38f01ed 0x8400586f10036)) (q (w 0x22c37786248037 0x8600c80870032 0xdba012c05701d9 0x1b4c18a82d905d6) (w 0x1e3c4c58133125a 0x1dac3c587890f0e 0xa6c35380210002 0x14600d86e30d22))) (q (q (w 0x2a3a042c06d0eed 0x33cc38f409b8fee 0x24446809b0f6a 0x206c335808100f2) (w 0x6404580510df2 0x28439e40a38036 0x1df43ea81a11156 0x14600d80510146)) (q (w 0x22050c0011209 0x208c09a8775004a 0x1b2c04281e102ae 0x28f40bf80a10a5e) (w 0x144020804914d2 0x182430e80210002 0x21c00c40258036 0x239a012c02500a3))))) (q (q (q (q (w 0x1e415440a18082 0x29ea051c779151e 0xbc03c800b0136 0x6400d80250042) (w 0x26c41d87d48137 0x8404280250146 0x86017801b0032 0x204004893b0d75)) (q (w 0x40108079010e 0x1f437e40218032 0x8601080350032 0x84012c0490c49) (w 0x1912010c0510032 0x25b4547861d04e6 0x6a028c1a10c12 0x1f601786f301fa))) (q (q (w 0x8450a80010139 0x1cc449d8108810b 0x284432187ef041e 0x16d4045806b0df2) (w 0x640428021142a 0x1e438a8718810b 0x2143c282790aea 0x16d4045806b0002)) (q (w 0x1e4218406b8032 0x1ee43e18d9f12fe 0x16d404586f900d6 0x16bc0108019095a) (w 0xb6016801880d7 0x216016806b0b75 0x4cc028409b8976 0x12452c837280a3)))) (q (q (q (w 0x846d4870c813b 0x27343c2409b8136 0x2c00087730f7a 0x383c4ce8608814b) (w 0x29404d877d0f1e 0x1ac00d800b0002 0x2040a4406b810a 0xe84302872b010b)) (q (w 0x26e04380010f06 0x29638b89450e11 0x1f41c7894f0c49 0x2de00c806b010e) (w 0x28e00080a30ed5 0x26600c80b70131 0xbc53d805100d9 0x12b400d800b0146))) (q (q (w 0x640108099016e 0x1aa40cb8a1880a3 0x28e000876b00db 0x28c03680910f11) (w 0x12ec273897b020a 0x2dc04c8051071e 0x1ac010801b0002 0x14604380848043)) (q (w 0x1ae04380850a9d 0x408283c3115d 0x35403c80a480db 0x1bb4209806d0136) (w 0x1bc4028802d0b5e 0x1fa2036c00b0042 0x1df43dc854519d2 0x16bc209805100da))))))) (q (q (q (q (q (q (w 0x8400586f1005a 0x140c28e8590805b 0x1ddc3b587790342 0x291c2b3406d8002) (w 0x41403687010142 0x18fc35386d10c3a 0x6c000829b0c12 0x2c3788051005a)) (q (w 0x9401a402d8e0e 0x1bc4043806b005a 0x8600580010042 0xdc2012c1e1012d) (w 0x233c432402d963a 0x6201ac38f0dba 0xfcc19040518116 0x268404f806d87f2))) (q (q (w 0x11343f486c10bae 0x1e0c02886f911a2 0x13ec1ab80010ed6 0x1b2042c5af0b6a) (w 0x1fa436085d7004e 0xd5c3b88175089a 0x22c37c85b509f6 0x4c2013c0190b5e)) (q (w 0x21401380210b6a 0x223463c40278dfa 0x20400c80270b76 0x1e4132406d8032) (w 0x1be4004863d06ee 0x1b425d88890116 0x212c03e8019010e 0x21600c80811036)))) (q (q (q (w 0x2e5439580a71c89 0x2d141e785f901ce 0x160440e83d30d0a 0x12ec3c18941001a) (w 0x1e24004889f005a 0x21c00d83570ed6 0x234000829909ca 0x64013806d0976)) (q (w 0x1f404288c50df2 0x192455440918042 0x160434282791aaa 0x1240168941001a) (w 0x21c04886f30012 0x6403684bb004e 0x21446286f909ca 0x64040802100fa))) (q (q (w 0x19cc41a400d8dfa 0x1cac368829d0bf2 0x1e0c18886470572 0x2c000876b0eae) (w 0x16ec00d85b50042 0x43429e8bc8804f 0x4141c689810bf6 0x6c000894f0116)) (q (w 0x9c0438adb071e 0x1f40108019006a 0x8401a85bb001a 0x2f22013c00d00fa) (w 0x2c744b0843d0b42 0x280c31e8afd13b6 0x16bc25d88890116 0xe3c0138019010e))))) (q (q (q (q (w 0x84006801b00fa 0x1bc450f814c804f 0x6c00580010956 0xe3c4eb83391506) (w 0x1f40108027001a 0x46c2b28bd0806b 0xd40db814d1aaa 0x1f41c78a8313ae)) (q (w 0x6c000800d004e 0x8f4642400d8042 0x276418884610037 0x3400586f100d6) (w 0x16c006c0010042 0x8600c808b0df2 0x2982013c0791919 0x29d40118735007a))) (q (q (w 0x19e440180270bae 0x8e40d865b0536 0x27ba01ac00d1869 0x200c01180790daa) (w 0x3414d863f006a 0xbc27d80510df2 0x9c401405b8032 0x14400c8c35001a)) (q (w 0x6940f24027801a 0xfe40118a9708ae 0x9c1c085e118b6 0x1be42c9829b0cf2) (w 0x3402d84ab00a2 0x3322013c019005e 0x83c54c80470d0e 0x9c381405b832e)))) (q (q (q (w 0x1e438840278dfa 0x43bf85e107fa 0x14437c8019001a 0xff413a862c80d7) (w 0x167c08c81e11012 0x2a3c4b685e10b2a 0x1be400580210702 0x9c03581a100a2)) (q (w 0x6842ca81608043 0x74c3b6406d8702 0x8aa03ec027001a 0x5845f584d50c5e) (w 0xe042f0859f13a2 0x2a3c4b681e10686 0x212c03e81a10536 0x1ac010858f053a))) (q (q (w 0x2c00080510df2 0x8637e8703004e 0x9e00c808701ad 0x295436785e11631) (w 0x2463f8255032e 0x824040808700f2 0x1be4017800d004e 0x1bca013c01900a2)) (q (w 0x200c01183f11542 0xbc14d80350c7e 0x64013800d0df2 0x284c01c402380a2) (w 0x16640238dd1027e 0x2042d7808717de 0x6401380230412 0x8e010800d00a2)))))) (q (q (q (q (q (w 0xbc0d084bb03c5 0x3401180210002 0x2082010c6fd0e06 0x134445987f11be6) (w 0x1c0438385d10d26 0x3401785b50dfe 0x8e00c808b0df2 0x206c335886b0ded)) (q (w 0xd600686f6804f 0x9e37f800d004d 0xe63c988750e49 0xb7c55e8a931065) (w 0x1be2035cb0f0072 0x1c0c0118051004e 0x29fc18684908047 0x9e37186b50832))) (q (q (w 0x18fc368844708d5 0x1d544998647004e 0x106404585b50eae 0x8c006800b0002) (w 0xb541ec40238042 0x2cd44d8849500f2 0xa9a013c4650156 0x12d437684d30a72)) (q (w 0x1aa424e81a50346 0xb7c01381050e02 0x642da802f006a 0x1be401080010de6) (w 0x1b442e8869f0d26 0x1bfc00680230536 0x1dfc63587828043 0x1be443580348047)))) (q (q (q (w 0x206c33580190116 0x8638186ff0042 0x180463c40278976 0x17e41a3407d8102) (w 0x19cc14d86d10c12 0x16bc379807d1036 0x244c00c80270042 0x8601787030de6)) (q (w 0xa6c31f8bc30bc5 0x1c0c010801913b2 0x1c741138d388043 0x1e423040278fa2) (w 0x1f4048c02f010b 0x8400580978de2 0x2c03c86f08133 0x26c3fb86768137))) (q (q (w 0xa6c31f86f30e0e 0x2640178001147a 0x27e3fb87068133 0x18fc10783df004d) (w 0x9e14d86090bba 0x4050c0790d1d 0x29600580a38de2 0x2dc41a78cab14b9)) (q (w 0x20400d8cf5072e 0x1bc2053cd85145a 0xada05bc00b00fa 0x451e802f1786) (w 0x2c37880a7041e 0x8414d863f014a 0x1aec05b800d0132 0x404c80a50036))))) (q (q (q (q (w 0x8600580210de2 0x26638380870165 0x22c64586bd0dd5 0x1c1c017801900f2) (w 0xcc36340b38dfa 0x2acc24989c50012 0x2ac04089e7092a 0x408287e08067)) (q (w 0x119401940ab805e 0x6405580338042 0x1c1c05980210e7e 0x1e0c3b7872a8157) (w 0x14a05bc0010ed6 0x1c4205dc6f30fee 0x1be405d878319e6 0x840008b6905b6))) (q (q (w 0x2cc055881b0cd6 0x1bec13b86ec817b 0x14c11388d8818b 0x1b4405e80b70de6) (w 0x1c1c05580190536 0x25e005809700a7 0x28e00580a300a5 0x2c3c41982df1525)) (q (w 0x295c38940398072 0x33cc0e4845308a2 0x9e4441846f0b8e 0x2c3c00680010aea) (w 0xa6c33586c30da2 0x1bcc00e8001053a 0x104c01580870012 0x845b4802f0102)))) (q (q (q (w 0x14c37880a30066 0xce38380970016 0x14c000809b0d75 0x31ac38d40338066) (w 0x1d22029c7130e2e 0x22c37c80350fb2 0x2b942178752806b 0x12ac2858a39061a)) (q (w 0x22c01a84e507fe 0x8456d800100f2 0xd600680190066 0x22c37c847f0185) (w 0xd400c847f014a 0x8204bc6fd0136 0x25e04b803314e6 0x1cac3c18533028d))) (q (q (w 0x29da051c0010ed6 0x41405186a900b6 0x206c33986f90002 0x64040809700a2) (w 0x1aec04b85bb006a 0x16e04d80350002 0x169c20481eb03b5 0x11e204bc0210bf6)) (q (w 0xfc41f2409b87e2 0x1bfc37b809705be 0xbc0828a77041e 0xd400080510df2) (w 0xcc40d866b0032 0x1be202dc00d00b6 0x19cc23080978146 0x29400d8a731036)))))))) (q (q (q (q (q (q (q (w 0xcc00c805b0056 0x7da00dc0350042 0x342da84ab0116 0x16e010801b0066) (w 0x7dc354850b0a61 0x404b81050b76 0x206c3398021001a 0x6c00c805b00a2)) (q (w 0x1f02028c033006a 0x35a4539884f188a 0x6c2728051014a 0x6e0108033006a) (w 0x26400c40338976 0x2ec38340358dfa 0xd45b4802f00a3 0x130447d40358042))) (q (q (w 0xfac0408a99102e 0x1aa453b8197041e 0x842d78001020a 0x6c00c8035005e) (w 0x1c0409980c480b7 0xbc02d80978de6 0x6c2d78033006a 0x2cc5b48050806b)) (q (w 0x73c028c02f0042 0x6401080350036 0xbc02880970002 0xd600d84bb0b5e) (w 0x15f44c44051814a 0x6740cc81cb0dd6 0x159c0138059056a 0xa6c361870710c2)))) (q (q (q (w 0x2c37884130002 0x1bcc13c87010266 0x16bc5b4807d005e 0x2c01a86f100a2) (w 0x1bc2013c0210036 0x9c00580350122 0xff41bc82ce804f 0x19cc21d840d080e)) (q (w 0x113436085d71342 0x1ddc40d831b0e1e 0x1dcc3b68771007a 0xcc05285af001a) (w 0x130454c400d8036 0x65c10784430102 0xbc05284bf08e2 0x6c2d78033011a))) (q (q (w 0xa6c31f80210032 0x360068035804e 0xf637989cd00e9 0xbc05285af0016) (w 0x3400d80270066 0x29dc41e8472801b 0x2943b9877104d6 0x414019802f004e)) (q (w 0xf401a8001001a 0x29400d85af0016 0x36019802f004e 0xce26082fd01cd) (w 0xf4201ac0811531 0xd4107800115b6 0x342d7808d0066 0x6c00c84bb005e))))) (q (q (q (q (w 0xbc2308021004e 0xd411e800d15b6 0x16bc25d808d0066 0x9c00c801b0042) (w 0x17e409981de8067 0x182438081150332 0x1bcc0428a770d52 0x642d7802f0016)) (q (w 0x2b6c082801b0066 0x40108027001a 0x2e290885e8003 0x363dd8657107d) (w 0x1ef200cc5b90001 0x744000400d801a 0x8614580008037 0x2013c5b70001))) (q (q (w 0x2d4000402f8172 0xf605480008067 0x2028c26d0001 0xa3c00040598162) (w 0x1d6137800080b7 0x203ece3b0001 0x514000408d9802 0x25e14680008123)) (q (w 0x2051c1430001 0x227400040a58526 0x2ae46580008153 0x2058ca8b0001) (w 0x2e0c00040b3948a 0x2de5af8000816b 0x205ccc2d0001 0xd5400040bb83b2)))) (q (q (q (w 0x30e6518000817b 0x2062ccef0001 0x2bc00040c987aa 0x32e3098000815f) (w 0x2066c8790001 0x83400040cf89ba 0xee01d800081a3 0x2025c04b0001)) (q (w 0x2b400040d592d6 0x3662d98000815b 0x206dc89b0001 0xed400040dd84ce) (w 0x3ae09e800081bf 0x2076c9b50001 0x223c00040f1820e 0x136026800081eb))) (q (q (w 0x207bc60f0001 0x3fc00040f995e2 0x3fe47f800081fb 0x1f8a000c0690001) (w 0x1f2a034c6f90fb2 0x9c456e41018746 0x41613880748207 0x1d843ae8b050eb1)) (q (w 0x1e4c3e987b4820f 0x43e6f98b2e8213 0x45607584a90dbd 0x31f44f480b717c9) (w 0x1364527411793fe 0x1ecc450849d0676 0x1d743c987b90f62 0xa6c33c86090c92)))))) (q (q (q (q (q (w 0xdca08cc5d10d26 0xb624e802d13be 0x3f604680fd01b5 0x17208dc7e90df5) (w 0x25740258341002e 0x3b400c80270097 0x46608c878280bb 0x268208ec33f0fa1)) (q (w 0x4761d0811d0636 0xdf429b80f70232 0xa6c33c86f90442 0x1e5208fc0ed004e) (w 0x4863dd87af18d6 0x1743718667023e 0x47e07680190df2 0x1be2025c0ed0095))) (q (q (w 0x3b4013804b08f2 0x12041d08848824f 0x1be40938b3707f6 0x9c08f804b0e02) (w 0x199c090801901da 0x64013804b0dc6 0x47e03e80ed0df2 0x2a2090c44f08f5)) (q (w 0x180c025412780ee 0x1e464584448257 0x1f404c87af0f46 0x484397409981da) (w 0x4863d387a10f22 0x4b6019805918f1 0x26608f80190131 0xf1a08fc3fd08f1)))) (q (q (q (w 0x14c03880db0126 0x206c33586f9023e 0x1f400c812b01da 0x36e08f80528127) (w 0x24c335807700fa 0x3b437c812b1036 0x39a049c6fd0032 0x244359412f835a)) (q (w 0x29dc00f87808123 0x9c401a820f047a 0x4407680f900ea 0x1d200fc0910032) (w 0x32401d81970206 0x7c37e40c98022 0x24c04880c9010e 0x21c1ed401f8132))) (q (q (w 0xf2c664409181da 0x2440d78a55032e 0x25400880ed004e 0x1f410780590066) (w 0xcc02c803501fa 0x2640498019003e 0x7e04980110142 0x2e2201acb110f11)) (q (w 0x41c3b140918042 0x1d8c56187648127 0x36409740998ed2 0x25c05d40c9811a) (w 0x3f610b82bc81f3 0x1c1c624856b0071 0x125c4d380ed072e 0x40c1f883e28207))))) (q (q (q (q (w 0x1be409581090742 0x1744349881b0cd6 0xe2081c0ed004e 0x34c38383b912a6) (w 0x1bb2083c0ed0452 0x41c37c412f9392 0x9c40d866b0096 0x4c600c810781da)) (q (w 0x2543f484470925 0x42437c801f0262 0x9c2e886930096 0x1bc2084c0ed0032) (w 0x40c08483f10ab6 0x6437c801f0dc6 0x2f34060410381da 0x4540cb89ff035e))) (q (q (w 0x254019805900a2 0x41c07680270096 0x23a028c0190206 0x40e07680d30772) (w 0x34a028c05100f9 0x1a6a083c071075e 0x1e3a084c0ed1892 0xe403e40fb81f6)) (q (w 0x206c33581070032 0x3b437c84d70e0e 0x35606a80088073 0x3ea08ac1270071) (w 0x42400f40fb88c2 0xe4017812b007a 0x3dc07d4109822a 0x1be440d866b0212)))) (q (q (q (w 0x16406a803d01da 0xe4017812b0066 0x2f1a01cc11500a2 0x2f4608405181da) (w 0x6b406980c90206 0x65c07e86f0817b 0x1be400489c100a6 0x1824324881b0cd6)) (q (w 0x144076805d0032 0x41c05e806700a3 0x17401c85d10d3e 0x1bc2064c019004e) (w 0x14c03a82710d32 0x4a440d866b00c6 0x1c0c380851d153e 0x1a7c05e80670192))) (q (q (w 0x9c00c81070ba2 0x3b437c805d0072 0x8c3c3406780fa 0x206c33586f900a2) (w 0x1f4076805d0032 0x3ac0138117020e 0x2a011c03900ce 0x2a7c0e080ef02b6)) (q (w 0x27ec325820314aa 0xfdc34c8217119a 0x14c04980350802 0x1be41e3812908f2) (w 0x1824315881b0cd6 0x2e07685d10d3e 0xd66d886990e25 0x61c00d81050d51))))))) (q (q (q (q (q (q (w 0xdb402180e7032e 0xd4423401b81d6 0x1bd400d83770f6e 0x8c002800b0082) (w 0x1f456d8117020e 0x206c32d806701d6 0x3b400f805d0032 0xb1a002c0270072)) (q (w 0x39c005c0970352 0x6e01c80d9035a 0x14013802f0095 0x1cc445e89c88047) (w 0x1e0c55b872a8087 0x1a62025c7890efe 0x1bb2028c71d119a 0xd40218051156e))) (q (q (w 0x12c09386090c92 0xbc01e801b0046 0xd60138005012a 0x1d8c3938ab70eb1) (w 0xf401180350eba 0x9c0028095005e 0x9c409480b8800b 0x3114173810f015a)) (q (w 0xddc1cb84470f6e 0xfc424b89a70926 0x206c32d86f908f2 0x10403e829b0da2) (w 0x3b408380d304a2 0x6402e8005003e 0x11840d74023804e 0xf404a80ed024e)))) (q (q (q (w 0x49c230804a806b 0x8c04a803d0036 0x9c02e8019000a 0xd408386ba8037) (w 0x3ac03e8adb022e 0x1402e80190036 0x1600f8039004e 0x1409682290d66)) (q (w 0x6e5768856800b 0x1c2a00fc09701cd 0x1c9c440875f08b6 0x15a43c140238ed2) (w 0x24aa01ac65d0f0a 0x9c07b40398156 0x2e403089b88087 0x3340738db503fa))) (q (q (w 0x9c03e84ab02ba 0x3c403e404b800a 0x14e002808d00a3 0x1f4005c00b0099) (w 0x14202ec0ed000a 0x32c05c406181ca 0x2e2049c0e100cf 0x1bc204bc95d03ba)) (q (w 0x1c42e580ab83fe 0x9c403a80bb037a 0x17cc55780e90036 0x38401384ab0dc6) (w 0x14c076804d00ba 0x11841a9401b800a 0x1c1c138802700e2 0x6c11480b90012))))) (q (q (q (q (w 0x174076804d0126 0x1f400280530d3a 0x1fa00dc00500c2 0x1640198005011a) (w 0x1400d805100a7 0x14076800a8037 0x206c4258b0a8017 0x271c24840518032)) (q (w 0x16651684210b4e 0x169c10186171179 0x1c412680591336 0x77437880470012) (w 0x12ac5f780e90032 0x1b8c2f9881b0cd6 0x1a7404b802700a2 0x234029800b0036))) (q (q (w 0x3b402680e501c2 0x8143ab4047800a 0x1760a586f080b3 0x2952030c2b10155) (w 0x1744668061004a 0x6f4381807100b2 0x19c02380750176 0x1b8c07486a70be6)) (q (w 0x9c2558bef0536 0x38400d858f095a 0x23402980970d3a 0x3b4026800b01ca) (w 0x1c435d401b800a 0x8a405c8009014a 0x14c34e800b0036 0x1402680e5011a)))) (q (q (q (w 0x10c005c07d01da 0x29401a80228037 0x18843ae402384e2 0x1d40de803908de) (w 0x182431585750046 0x8e37c86e30d6a 0x9c40528a7703e9 0x133c3ad890c806b)) (q (w 0x1d40de8a2303fe 0x139c03885cb006a 0x12ac304862b0046 0x39404b80270032) (w 0x7f46d580e90e0e 0x8e076804d011a 0x29400c846103e9 0x8c03880b904e2))) (q (q (w 0x1a5c00487070036 0x23426080530096 0x1402680e501c2 0x2e03e800b01da) (w 0x9c4ae84ab0025 0x3b4026808d1ba2 0x1f4002800b0412 0x2b0c20b87b2800b)) (q (w 0x6e51985a48017 0x1e3c3ab86950f11 0x943e240238f0e 0x70410981fe806b) (w 0x10e267853e8073 0x11e010841b1731 0x1d2025c0211731 0x2942010c02103ce)))))) (q (q (q (q (q (w 0x18fc24781a10c1a 0x136304861d0536 0x2a3c4b686a70049 0x38c56c40258536) (w 0x14e068839d021a 0x1663e1854b0f71 0xcf441882b3117d 0x318428e8a9d1586)) (q (w 0x1e0c3dc87b30342 0xa6c36886a70f6a 0x102c630889280bb 0x34c007805480c3) (w 0x2fbc0ca810a80cf 0x994103867a80ff 0x1ef2046c6f91096 0x21bc0224093947e))) (q (q (w 0xb640ea88de808b 0x9c44684ab0696 0x1402286f90012 0x3fc1a8404580a2) (w 0x1c44914097800a 0x2ac01287bc8157 0x1bd40d080270032 0x140228703012e)) (q (w 0x9602884ad0b1e 0xbc400a80ff0999 0x1c2200ac051004a 0x1d3410b871f0ada) (w 0x11607a8008804b 0xb94026409780a2 0x2f2c3af87bd100a 0x9c00c80350156)))) (q (q (q (w 0x25b40d08a8f03c2 0x1be414d86a70dea 0x542c780050106 0x5604b870300ae) (w 0x9c00c88f506e9 0xc00bc04f002e 0x560288015006b 0x1e143c189970fd1)) (q (w 0x186c0948074809b 0x83c06880e90416 0x144b68a8f04e2 0x1bd438186090c3a) (w 0x5404380a9002a 0x13e24287ba802b 0x1c0403f85df08f2 0x68443e802701fe))) (q (q (w 0x1bc4209802b0dea 0x1c0c069800f0082 0x14600a80050032 0x3d402bc9530d1d) (w 0x34c0078051012f 0xf42a74051802a 0x2ac05080508157 0xd440114015802a)) (q (w 0x2a3c35640238956 0x1ec25585cb06a2 0x28f43824051804e 0x2b600a80050dea) (w 0xdc3c840b993b2 0x12b4036879f0f26 0x1404586fd01ae 0x6405c80ad002a))))) (q (q (q (q (w 0x27441240378e06 0x35c1bb84ad06e6 0x1e46458ce31006 0x19ac04586250092) (w 0xdc00c80151036 0xde0568087015a 0x1c04009804f0bbd 0x604074802701fe)) (q (w 0x156c37a81a110fa 0x6430486e30c3a 0x540158413000a 0x2ac37880d30082) (w 0x201c331404f806e 0xdc0158015009e 0x34c00780a1012e 0x241a00ac0370156))) (q (q (w 0x262c13480f3099e 0x1201bc7570f0e 0xb8c224404f88c6 0x3cc4a18711040a) (w 0x18ac34887871316 0x1dfc3c186090dc6 0x4ba036c7850eae 0x7341e680c7041e)) (q (w 0x1d1450082f70052 0x36a43f183f101a6 0x74013806d083a 0x7ba04bc6090c92) (w 0x25c3af87191796 0x1ec03686090c56 0x7401384ab009e 0x6400a80050012)))) (q (q (q (w 0x172428d88c8803b 0xddc37682851016 0xa6c36888e50bee 0x1aa46d680e680db) (w 0x405d8271014a 0x34c018802900da 0x47c37580270dea 0x9c25583ff0df2)) (q (w 0x234c47087bc8003 0xffc00087950f5e 0x1be400480270956 0x540028019003a) (w 0x206c33580da8003 0x1d7c04987ba803b 0x13c00e806d8f2a 0x1be400c80270956))) (q (q (w 0x1400080710106 0x640f94001802a 0x2fba049c6fd0002 0x47411040978222) (w 0x1bf440d884b0232 0x12ac04986f9012e 0x14dc0028019004e 0xfb2000c001002a)) (q (w 0x19a049c6f91916 0x4002809d8006 0x2b603c89ac8003 0x1e1205cc08b0001) (w 0x29dc4728551163e 0x9c4052816902e2 0x1acc07380a300ea 0x83c118823b0076))))))))) (q (q (q (q (q (q (q (w 0x12ac00281f700a6 0x5400080270032 0x2b437e40a58172 0x64052881b1096) (w 0x600080870002 0x12ac1a882d91279 0x20a44884087800a 0x5404383ef15a2)) (q (w 0x2960008065004e 0x1bf43758da91241 0x1ec05280ad8e0e 0x5a403a40a58032) (w 0x13c42a884fd029a 0x292c5018b1d0692 0x1dec46740b985f2 0xf9c1bb80b905a2))) (q (q (w 0x13c4c1800700c6 0x206c42584ab000a 0x9c00c8015014a 0x11400040b98002) (w 0x172c4078058817b 0x2e405e80711916 0x29440d884b0032 0x2962bd807480b3)) (q (w 0xd6000803500b1 0xd400080f50d65 0x1ebc05f87308003 0x48201ac8e50fd2) (w 0x206c33988ad0236 0x224054800080b3 0x1be401a804c8173 0x4017803d012a)))) (q (q (q (w 0x25c00a40018172 0x34c01384ab001e 0x28400280010056 0xd8c37f40158002) (w 0x10437884130dee 0x1c0400a80a101a6 0x2ac0008005004e 0x3c02b40158002)) (q (w 0x5405580f501a6 0x12c07340018002 0x28c50480158372 0x36400f80de806b) (w 0x4407280f8803f 0x282401a80150097 0x1400c890f015a 0x2b200ac00100f6))) (q (q (w 0x4400a804f0032 0x403d80270956 0x91c092801a802b 0xc400f88910caa) (w 0x2400dc0d301b2 0xb8c1d340358002 0xe458284d903d2 0x1eec46987c3100a)) (q (w 0x1e543af87af1796 0x254401a8019135a 0x20ac425862b0d22 0x5440d86090dc6) (w 0x9c38080050022 0x56041800100f6 0xdf42fb80c31841 0x206c61a86fd011a))))) (q (q (q (q (w 0xd637c829b0cf2 0x12ac00880970009 0xc400f40398002 0x37423a80d307ba) (w 0x24036811f0dd6 0x19e400c80350072 0x4400a86f90536 0x7e0008027000a)) (q (w 0x1be4255807f00d9 0x400880710126 0x7201ac0050032 0x24c01a808d009e) (w 0x206c00f80710032 0x9c25580150df2 0x1404e80010022 0x7604480a9002b))) (q (q (w 0x74472802700b1 0x5404a802f007a 0xfc415f86fe802b 0x18ac40d884b02ca) (w 0x7637186910c12 0x4a402382710175 0x7400687bf17c6 0x344c472829b0da2)) (q (w 0x3600887010de2 0x6cc3f581670e0d 0x2ecc039401d82ca 0x212c689800d003a) (w 0x1c0437186911036 0x12ac1a880190022 0x9c03d8011000a 0x400a80890292)))) (q (q (q (w 0xdc4194846c801b 0x1cec025804901ce 0x17dc1f883770012 0x764fa80890fc6) (w 0x1eec0378415057d 0x743af886d1796 0x1a44304862b06ae 0x640a488e50dc6)) (q (w 0x4400284ab06a2 0x3400a8089004e 0x21bc016401d8002 0x1f8c2fb81b306ee) (w 0x1c6200fc6e30d22 0x1d7c5e587c314f2 0x2394006801d003e 0x1c04304862b0292))) (q (q (w 0x1425583510032 0x9c03d80890022 0x360418001002a 0x3600680890151) (w 0x1eba00ec0450029 0x17c059401f9602 0x7a016c4471842 0x12ac1a582d91246)) (q (w 0x9c002881b0cd6 0x1c4008800d0df2 0x7e00c8001003a 0xe841f889071915) (w 0x1cc3d78ce3099e 0x19ac3af8bcb11a6 0x1a201ac6f91036 0x6400f8035005a)))))) (q (q (q (q (q (w 0x9c008801d00e2 0x5c000800d000a 0x19b2006c01501ea 0x2d045c340158056) (w 0x3c00882cb016e 0x2af43cf401d81a6 0x2423c801b07f6 0x1c400e801300da)) (q (w 0x6440d866b002a 0x4400280270956 0x34c00784130056 0x31200ac00d0002) (w 0x7e02d892717da 0x254c00882510b86 0x3c00a80f5146a 0x6006800101a6))) (q (q (w 0x239404a811b0825 0x34000802f007a 0x36259878e8003 0x1bc432480250de9) (w 0x29da00ac0050c12 0xdc10780259b6e 0xe441cd83830d22 0x233c5068a010dc6)) (q (w 0x106400a811117a2 0x1401384ab0002 0xb601286f4802b 0x14ba00ac0150b96) (w 0x1bc416d86f5042e 0x1400086eb002a 0xd66e68024802b 0x5404740398dea)))) (q (q (q (w 0x540038066802b 0xec03a4007800a 0x34407489370252 0x1b2c52a8271041e) (w 0xb200aca3d0dea 0x2b6c0fb8053041e 0x142558001002a 0x151c09480ae802b)) (q (w 0x202c14186ed0226 0x11e0f0827103f2 0x6402384ad00d5 0x1bd43658a550df2) (w 0x187440d866b147a 0x92023c08b0c12 0xc403a4025813e 0x82c01280b50196))) (q (q (w 0x1aa012c9eb17de 0x1bd437c80250032 0x5440d866b008e 0x1c04584ab0012) (w 0x1c0408005004e 0x106404383ee800f 0x1c03280270002 0x14401186ac802b)) (q (w 0x12400a85cb0c6a 0x14ac37180090d22 0x1c01384ab000a 0x26041808f0002) (w 0x237c16c834b006d 0x643c183a10c2e 0x206c33584ab000a 0x437c86e30d22))))) (q (q (q (q (w 0x40038311006a 0x1c4200ac009004e 0x2862006c757001a 0x3040cb8a3d0a02) (w 0x1c0028015001a 0x2600486f90002 0x240408045000d 0x1400b8066800f)) (q (w 0xb2001c0070006 0x124c24b830d16e2 0x4642842b041e 0x9c405240078006) (w 0x192435a86f50e8e 0x15401886090dc6 0x1dc00c807b0df2 0xc002807901a6))) (q (q (w 0x1c403b8045000e 0x12cc3dc40038006 0x349a003c75d0e2e 0x1824315820305ba) (w 0x40433f87d48013 0x8742e78b2b0f72 0xfc44db834b0012 0x254425580990b46)) (q (w 0x31241f480111056 0x2694073827100b6 0x6c018804b0042 0x64375800f00aa) (w 0x20c02280d30106 0x4069800f000a 0x168424b4009804e 0xd2c187874306d2)))) (q (q (q (w 0x2632006c0111412 0xbe445d898118c6 0x46248005001a 0x340c881b4801b) (w 0x1f42006c4ab0002 0x1b440058455033e 0xa6c00382710d4e 0xe3c38186190dda)) (q (w 0x64006861106ee 0x23c3368063003e 0x1401380090df2 0x4069800f0022) (w 0x12c1f881228013 0x154009803108f2 0x11437c84ab0122 0x1ec00e80270032))) (q (q (w 0x34c007800900e2 0x29a004c001000a 0x1bd42308503041e 0x182432480010e06) (w 0x2f1c01d807504e2 0x3c02a80310056 0x2400180d3000a 0x2b6c04286f48017)) (q (w 0x1545e380010016 0xac0698005001e 0x1322005c0090006 0x1c04074851d0086) (w 0x1043818a3d0aaa 0x1184065845c801b 0x139c4d486f505ae 0x2c3c16c800d13d6))))))) (q (q (q (q (w 0x45e3800b00d6 0xa401580190956 0x19ac069800f00aa 0x1a9c304861d053a) (w 0x104c01380050536 0x3432005c0090006 0x125c10183770f6e 0x3214215807f041e)) (q (w 0xac00c84ab0082 0x1824315829d0cb6 0x400580790de2 0xc069800f004e) (w 0x182006c0050012 0xe5c16083070696 0x196c2558a3d00ba 0xddc14d86a7053a))) (q (q (w 0x25c01f87008027 0x125c4d383770026 0x1bc4006855b07e2 0x64371800b00f2) (w 0x104c0158001000a 0xc069800f0082 0x2e01384ab0012 0x18443ee89fd02dd)) (q (w 0x1aec1888bd31352 0x3d400c802b0002 0x9c00480030016 0x3c00580f512a6) (w 0x26054800381a6 0xc01e86bb0071 0x2c09680028017 0x2c09380028017)))) (q (q (q (w 0x168c04d86f88017 0x39a006cc4904b2 0x33a007c3dd0162 0x3450487431546) (w 0xf462480050b46 0x4001802f0022 0x2c06c800f0016 0x124c1f88444800b)) (q (w 0x1be400387e9088e 0x1400080950022 0x224001802f0016 0xc09380030152) (w 0xcc00b80088003 0x3e80030002 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h8 h55 h59 h61 h72 h75 h79 h80 h95 h123 h125 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u62 := (R (R (R Z3917 u8 8) u72 72) u126 126)
  have good : Claims4 f s2527455 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1364 u11 11) u59 59),Z2232,Z3456⟩,⟨(R u79 (R u75 Z550 75) 79),(R u62 Z1513 62),Z2448,Z3762⟩,⟨Z952,(R u34 Z1810 34),Z2719,(R (R Z3913 u8 8) u72 72)⟩,⟨(R Z1154 u55 55),Z2019,Z2994,Z4068⟩⟩,⟨⟨(R u1 Z206 1),Z1410,Z2261,Z3553⟩,⟨(R Z639 u15 15),(R u63 Z1557 63),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3813⟩,⟨(R u82 Z1007 82),(R Z1875 u33 33),(R u62 Z2761 62),Z3937⟩,⟨Z1191,Z2076,Z3117,Z4114⟩⟩,⟨⟨Z300,Z1433,(R u125 Z2310 125),Z3615⟩,⟨Z695,(R (R Z1653 u80 80) u95 95),Z2630,Z3854⟩,⟨Z1053,(R u34 Z1918 34),(R Z2883 u55 55),Z4018⟩,⟨Z1239,(R u34 Z2128 34),(R u62 Z3197 62),Z4138⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R Z1471 u61 61),Z2356,Z3706⟩,⟨(R u82 Z906 82),Z1764,(R Z2671 u50 50),Z3882⟩,⟨(R u18 Z1094 18),(R Z1983 u55 55),(R (R Z2935 u59 59) u61 61),Z4044⟩,⟨(R u18 Z1299 18),(R Z2191 u59 59),(R u63 Z3272 63),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u75 Z1375 75),Z2239,Z3491⟩,⟨(R u79 (R u75 Z556 75) 79),(R u62 Z1520 62),Z2458,Z3771⟩,⟨Z963,(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61),Z3918⟩,⟨Z1161,Z2040,(R (R Z3012 u114 114) u126 126),Z4074⟩⟩,⟨⟨(R u65 Z221 65),Z1414,Z2267,Z3578⟩,⟨(R u79 Z647 79),(R u63 Z1568 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3827⟩,⟨Z1023,Z1882,(R Z2776 u50 50),Z3945⟩,⟨Z1210,(R Z2086 u33 33),(R Z3121 u123 123),Z4120⟩⟩,⟨⟨(R u79 Z341 79),Z1439,Z2330,Z3619⟩,⟨(R Z720 u80 80),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2644 u123 123),Z3861⟩,⟨Z1065,(R u98 Z1937 98),Z2904,Z4024⟩,⟨Z1254,(R u98 Z2148 98),(R u62 (R Z3201 u61 61) 62),Z4155⟩⟩,⟨⟨Z497,(R u125 Z1482 125),Z2370,Z3721⟩,⟨Z917,Z1779,Z2680,Z3886⟩,⟨(R u82 Z1113 82),Z1991,(R u125 Z2945 125),Z4048⟩,⟨(R u82 Z1319 82),(R u75 Z2200 75),Z3318,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1395,Z2243,Z3506⟩,⟨Z607,Z1532,(R (R Z2482 u111 111) u128 128),Z3787⟩,⟨(R Z969 u81 81),(R u98 Z1838 98),Z2736,Z3925⟩,⟨(R (R Z1179 u95 95) u119 119),Z2051,Z3086,Z4103⟩⟩,⟨⟨(R u65 Z232 65),Z1424,Z2273,Z3589⟩,⟨(R u79 Z656 79),Z1617,Z2598,Z3833⟩,⟨Z1037,(R Z1900 u97 97),(R (R Z2801 u114 114) u126 126),Z3951⟩,⟨Z1217,Z2106,(R u127 (R u125 Z3162 125) 127),Z4127⟩⟩,⟨⟨Z345,Z1444,(R u62 Z2335 62),Z3641⟩,⟨(R u79 (R u75 Z761 75) 79),(R u98 Z1735 98),Z2652,Z3873⟩,⟨(R Z1074 u81 81),(R u98 Z1948 98),(R (R Z2909 u119 119) u128 128),Z4031⟩,⟨Z1267,(R u98 Z2157 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4160⟩⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z1500,(R Z2380 u126 126),Z3735⟩,⟨Z934,Z1791,Z2691,(R (R Z3901 u8 8) u72 72)⟩,⟨(R u82 Z1120 82),(R (R Z2008 u111 111) u119 119),(R Z2962 u123 123),Z4055⟩,⟨(R u82 Z1329 82),Z2223,Z3331,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1401,Z2255,Z3539⟩,⟨Z627,(R Z1548 u126 126),(R (R Z2487 u80 80) u128 128),Z3800⟩,⟨(R u18 Z985 18),Z1855,(R Z2749 u119 119),Z3931⟩,⟨Z1184,(R Z2063 u72 72),(R Z3093 u59 59),Z4109⟩⟩,⟨⟨(R u65 Z239 65),Z1428,(R Z2299 u61 61),Z3595⟩,⟨(R u79 Z660 79),Z1629,(R (R Z2619 u55 55) u59 59),Z3841⟩,⟨(R Z1046 u17 17),(R u34 Z1906 34),Z2872,Z3957⟩,⟨(R Z1231 u72 72),(R Z2115 u97 97),(R u127 (R u125 Z3166 125) 127),Z4131⟩⟩,⟨⟨(R u1 Z423 1),Z1455,(R u62 Z2343 62),Z3684⟩,⟨Z793,Z1746,Z2656,Z3878⟩,⟨(R u18 Z1083 18),Z1965,Z2921,Z4038⟩,⟨(R Z1285 u81 81),(R u98 Z2163 98),(R u63 (R u62 Z3268 62) 63),(R Z1285 u81 81)⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),(R u62 Z1504 62),(R u63 Z2394 63),Z3758⟩,⟨(R Z941 u17 17),(R Z1796 u97 97),(R Z2699 u114 114),(R (R Z3907 u8 8) u72 72)⟩,⟨Z1140,Z2013,(R u62 Z2972 62),Z4061⟩,⟨Z1341,Z2228,Z3339,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1366 u11 11) u59 59),Z2233,Z3471⟩,⟨(R u79 (R u75 Z551 75) 79),(R u62 Z1515 62),Z2450,Z3763⟩,⟨Z960,(R u34 Z1811 34),(R (R Z2721 u55 55) u61 61),(R (R Z3914 u8 8) u72 72)⟩,⟨(R Z1155 u55 55),Z2025,Z2995,Z4069⟩⟩,⟨⟨(R u1 Z207 1),Z1411,Z2262,Z3572⟩,⟨(R Z640 u15 15),(R u63 Z1560 63),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3816⟩,⟨(R u82 Z1008 82),(R Z1877 u33 33),(R u62 Z2762 62),Z3938⟩,⟨Z1197,Z2077,(R (R Z3118 u123 123) u128 128),Z4115⟩⟩,⟨⟨Z316,Z1436,(R u125 Z2312 125),Z3616⟩,⟨Z716,(R (R Z1654 u95 95) u128 128),Z2636,Z3858⟩,⟨Z1057,(R u34 Z1922 34),(R Z2884 u55 55),Z4019⟩,⟨Z1247,(R u34 Z2132 34),(R u62 (R Z3198 u61 61) 62),Z4139⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R Z1473 u61 61),Z2357,Z3716⟩,⟨(R u82 Z907 82),Z1765,(R Z2673 u50 50),Z3883⟩,⟨(R u82 Z1103 82),(R Z1984 u55 55),(R (R Z2938 u59 59) u61 61),Z4045⟩,⟨(R u18 Z1302 18),(R (R Z2193 u11 11) u59 59),(R u63 Z3273 63),(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u75 Z1381 75),Z2240,Z3495⟩,⟨(R u79 (R u75 Z557 75) 79),Z1527,Z2459,Z3773⟩,⟨(R Z964 u81 81),(R u98 Z1828 98),(R u125 Z2731 125),Z3922⟩,⟨Z1167,Z2042,(R (R Z3016 u114 114) u126 126),Z4075⟩⟩,⟨⟨(R u65 Z225 65),Z1418,Z2268,Z3579⟩,⟨(R u79 Z648 79),(R u63 Z1571 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3828⟩,⟨Z1025,Z1887,Z2782,Z3946⟩,⟨Z1212,(R Z2088 u33 33),(R (R Z3122 u123 123) u128 128),Z4121⟩⟩,⟨⟨Z342,Z1440,Z2331,Z3620⟩,⟨(R Z721 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z2645 u119 119) u123 123),Z3862⟩,⟨(R Z1070 u81 81),(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128),Z4025⟩,⟨(R Z1259 u17 17),(R u98 Z2151 98),(R u63 Z3235 63),Z4156⟩⟩,⟨⟨Z498,(R u125 Z1491 125),(R Z2376 u126 126),Z3722⟩,⟨Z922,Z1780,Z2681,(R (R Z3895 u8 8) u72 72)⟩,⟨(R u82 Z1114 82),Z1997,Z2947,Z4050⟩,⟨(R u82 Z1323 82),(R u75 Z2205 75),Z3325,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1398,Z2250,Z3517⟩,⟨(R Z617 u80 80),Z1534,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3789⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),(R u125 Z2743 125),Z3928⟩,⟨(R (R Z1180 u95 95) u119 119),Z2054,Z3087,Z4104⟩⟩,⟨⟨(R u65 Z233 65),Z1425,Z2275,Z3591⟩,⟨(R u79 Z657 79),Z1618,Z2604,Z3835⟩,⟨Z1038,(R Z1901 u97 97),(R (R Z2804 u114 114) u126 126),Z3952⟩,⟨Z1223,(R Z2111 u97 97),(R u127 (R u125 Z3163 125) 127),Z4128⟩⟩,⟨⟨(R u79 Z346 79),Z1445,(R u62 Z2337 62),Z3661⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1736 98),Z2653,Z3874⟩,⟨Z1076,(R u98 Z1949 98),(R (R Z2910 u119 119) u128 128),Z4032⟩,⟨Z1273,(R u98 Z2158 98),(R u63 (R u62 Z3265 62) 63),Z4162⟩⟩,⟨⟨(R u75 Z541 75),Z1501,(R u63 Z2385 63),Z3739⟩,⟨Z935,Z1792,(R Z2695 u114 114),(R (R Z3902 u8 8) u72 72)⟩,⟨Z1126,(R (R Z2009 u111 111) u119 119),Z2965,Z4056⟩,⟨(R u82 Z1331 82),Z2224,Z3333,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z1403,Z2256,Z3540⟩,⟨Z628,(R Z1549 u126 126),Z2488,Z3801⟩,⟨(R u82 Z997 82),Z1866,Z2753,Z3934⟩,⟨Z1186,Z2064,(R Z3094 u59 59),Z4110⟩⟩,⟨⟨Z281,Z1429,(R Z2300 u61 61),Z3596⟩,⟨Z669,Z1630,(R (R Z2620 u55 55) u59 59),Z3847⟩,⟨(R Z1048 u17 17),(R u34 Z1910 34),Z2875,Z3958⟩,⟨(R Z1234 u72 72),Z2117,(R (R u125 Z3175 125) u126 126),Z4135⟩⟩,⟨⟨(R u1 Z424 1),Z1464,(R u62 Z2345 62),Z3686⟩,⟨Z796,Z1751,Z2664,Z3879⟩,⟨(R u18 Z1087 18),Z1971,Z2922,Z4039⟩,⟨(R Z1286 u81 81),Z2170,(R u63 Z3269 63),(R Z1286 u81 81)⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R u62 Z1507 62),(R u63 Z2396 63),Z3759⟩,⟨Z948,Z1799,Z2700,(R (R Z3908 u8 8) u72 72)⟩,⟨Z1141,Z2014,(R u62 Z2977 62),Z4062⟩,⟨Z1343,Z2229,Z3341,Z1343⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1367 u11 11) u59 59),Z2235,Z3488⟩,⟨(R u75 Z554 75),(R u62 Z1516 62),Z2453,Z3764⟩,⟨Z961,(R u34 Z1813 34),(R (R Z2722 u55 55) u61 61),(R (R Z3915 u8 8) u72 72)⟩,⟨Z1156,Z2028,Z3001,Z4070⟩⟩,⟨⟨(R u1 Z211 1),Z1412,Z2265,Z3574⟩,⟨(R u79 Z645 79),(R u63 Z1562 63),Z2525,Z3823⟩,⟨(R u82 Z1009 82),Z1880,(R u62 Z2767 62),Z3943⟩,⟨Z1200,Z2080,(R (R Z3119 u123 123) u128 128),Z4118⟩⟩,⟨⟨Z319,Z1437,(R Z2324 u111 111),Z3617⟩,⟨(R Z718 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2641 u119 119) u123 123),Z3859⟩,⟨Z1063,(R u98 Z1932 98),Z2898,Z4022⟩,⟨Z1248,(R u34 Z2134 34),(R u62 (R Z3199 u61 61) 62),Z4153⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R u125 Z1480 125),Z2359,Z3718⟩,⟨(R u82 Z910 82),Z1766,Z2678,Z3884⟩,⟨(R u82 Z1107 82),Z1985,(R u125 Z2943 125),Z4046⟩,⟨(R u18 Z1303 18),(R (R Z2195 u11 11) u59 59),(R u63 Z3274 63),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1389 u95 95) u123 123),Z2241,Z3496⟩,⟨(R u75 Z558 75),Z1528,Z2460,Z3774⟩,⟨(R Z966 u81 81),(R u98 Z1836 98),(R u125 Z2734 125),Z3923⟩,⟨(R Z1176 u95 95),Z2043,(R (R Z3017 u114 114) u126 126),Z4076⟩⟩,⟨⟨(R u65 Z226 65),Z1421,Z2269,Z3582⟩,⟨Z650,Z1606,Z2594,Z3829⟩,⟨Z1027,Z1893,Z2783,Z3949⟩,⟨Z1213,Z2093,(R Z3123 u128 128),Z4122⟩⟩,⟨⟨(R u79 Z343 79),Z1441,(R u62 Z2332 62),Z3632⟩,⟨Z722,(R u34 Z1719 34),(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨(R Z1071 u81 81),(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128),Z4028⟩,⟨Z1262,(R u98 Z2152 98),(R u63 Z3236 63),Z4158⟩⟩,⟨⟨(R Z509 u66 66),(R u125 Z1493 125),(R Z2378 u126 126),Z3724⟩,⟨Z924,Z1789,Z2682,(R (R Z3896 u8 8) u72 72)⟩,⟨(R u82 Z1115 82),(R (R Z2005 u111 111) u119 119),(R u125 Z2955 125),Z4053⟩,⟨(R u82 Z1325 82),(R u75 Z2211 75),Z3327,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z1399,Z2252,Z3521⟩,⟨Z618,Z1538,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3794⟩,⟨(R u18 Z981 18),Z1852,(R u125 Z2744 125),Z3929⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2059 u72 72),Z3091,Z4105⟩⟩,⟨⟨(R u65 Z237 65),Z1426,Z2283,Z3593⟩,⟨(R u79 Z658 79),Z1623,(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨Z1039,(R Z1903 u97 97),(R (R Z2805 u114 114) u126 126),Z3955⟩,⟨Z1226,(R Z2112 u97 97),(R u127 (R u125 Z3164 125) 127),Z4129⟩⟩,⟨⟨(R Z349 u72 72),Z1447,(R u62 Z2339 62),Z3680⟩,⟨Z789,(R u98 Z1739 98),Z2654,Z3875⟩,⟨(R u18 Z1077 18),(R u98 Z1950 98),Z2912,Z4034⟩,⟨Z1274,(R u98 Z2160 98),(R u63 (R u62 Z3266 62) 63),Z4163⟩⟩,⟨⟨(R u75 Z542 75),Z1502,(R u63 Z2388 63),Z3741⟩,⟨Z936,(R Z1794 u97 97),(R Z2696 u114 114),(R (R Z3903 u8 8) u72 72)⟩,⟨Z1129,(R (R Z2010 u111 111) u119 119),(R u62 Z2966 62),Z4059⟩,⟨(R u82 Z1332 82),Z2226,Z3335,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨Z194,Z1404,Z2257,Z3543⟩,⟨Z637,(R Z1550 u126 126),Z2499,Z3803⟩,⟨(R u82 Z998 82),Z1867,(R u62 Z2755 62),Z3935⟩,⟨Z1187,Z2065,(R Z3096 u59 59),Z4111⟩⟩,⟨⟨Z282,Z1430,(R Z2302 u61 61),Z3613⟩,⟨Z671,Z1631,Z2623,Z3848⟩,⟨Z1051,(R u34 Z1916 34),(R Z2880 u55 55),Z3959⟩,⟨Z1235,(R u34 Z2122 34),(R u62 Z3194 62),Z4136⟩⟩,⟨⟨(R u1 Z426 1),(R Z1469 u61 61),(R u62 Z2348 62),Z3688⟩,⟨(R (R Z798 u8 8) u15 15),Z1754,Z2665,Z3880⟩,⟨(R u18 Z1088 18),(R Z1979 u55 55),(R (R Z2933 u59 59) u61 61),Z4040⟩,⟨Z1288,Z2171,(R u63 Z3270 63),Z1288⟩⟩,⟨⟨(R u75 Z546 75),(R u62 Z1509 62),(R u63 Z2399 63),Z3760⟩,⟨Z950,(R u34 Z1800 34),Z2706,(R (R Z3909 u8 8) u72 72)⟩,⟨(R Z1151 u55 55),Z2016,(R u62 Z2978 62),Z4063⟩,⟨(R Z1362 u11 11),Z2230,Z3441,(R Z1362 u11 11)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u75 Z1370 75),Z2236,Z3489⟩,⟨(R u79 (R u75 Z555 75) 79),(R u62 Z1519 62),Z2456,Z3765⟩,⟨Z962,(R u98 Z1826 98),(R (R Z2724 u55 55) u61 61),(R (R Z3916 u8 8) u72 72)⟩,⟨Z1158,Z2039,Z3007,Z4073⟩⟩,⟨⟨(R u1 Z212 1),Z1413,Z2266,Z3575⟩,⟨(R u79 Z646 79),(R u63 Z1566 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3826⟩,⟨(R u82 Z1011 82),Z1881,(R u62 Z2768 62),Z3944⟩,⟨(R Z1205 u8 8),Z2083,(R (R Z3120 u123 123) u128 128),Z4119⟩⟩,⟨⟨(R u79 Z340 79),Z1438,Z2329,Z3618⟩,⟨(R Z719 u80 80),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨Z1064,(R u98 Z1936 98),Z2901,Z4023⟩,⟨Z1251,(R u98 Z2145 98),(R u62 (R Z3200 u61 61) 62),Z4154⟩⟩,⟨⟨Z491,Z1481,Z2368,Z3719⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1778,Z2679,Z3885⟩,⟨(R u82 Z1109 82),Z1988,(R u125 Z2944 125),Z4047⟩,⟨(R u82 Z1316 82),(R (R Z2196 u11 11) u59 59),Z3317,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z1394,Z2242,Z3498⟩,⟨(R u75 Z562 75),Z1529,Z2472,Z3784⟩,⟨(R Z967 u81 81),(R u98 Z1837 98),(R u125 Z2735 125),Z3924⟩,⟨(R (R Z1177 u95 95) u119 119),Z2045,Z3071,Z4077⟩⟩,⟨⟨(R u65 Z231 65),Z1423,Z2271,Z3587⟩,⟨Z652,Z1607,Z2597,Z3830⟩,⟨Z1032,Z1894,Z2795,Z3950⟩,⟨Z1215,Z2102,(R u127 (R u125 Z3161 125) 127),Z4124⟩⟩,⟨⟨(R u79 Z344 79),Z1443,Z2333,Z3639⟩,⟨(R Z723 u80 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2647,Z3868⟩,⟨(R Z1072 u81 81),(R u98 Z1944 98),(R Z2908 u119 119),Z4029⟩,⟨Z1265,(R u98 Z2154 98),(R u63 Z3246 63),Z4159⟩⟩,⟨⟨(R Z510 u66 66),(R Z1494 u95 95),(R Z2379 u126 126),Z3733⟩,⟨Z926,Z1790,Z2690,(R (R Z3900 u8 8) u72 72)⟩,⟨(R u82 Z1119 82),(R Z2006 u111 111),(R u125 Z2956 125),Z4054⟩,⟨(R u82 Z1328 82),(R (R Z2217 u111 111) u123 123),Z3328,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1400,Z2254,Z3538⟩,⟨Z625,Z1540,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3799⟩,⟨(R u18 Z983 18),Z1854,(R u125 Z2746 125),Z3930⟩,⟨Z1182,(R Z2060 u72 72),(R Z3092 u59 59),Z4108⟩⟩,⟨⟨(R u65 Z238 65),Z1427,(R Z2297 u61 61),Z3594⟩,⟨(R u79 Z659 79),Z1628,(R (R Z2616 u55 55) u59 59),Z3840⟩,⟨Z1043,Z1905,Z2859,Z3956⟩,⟨(R Z1229 u72 72),(R Z2114 u97 97),(R u127 (R u125 Z3165 125) 127),Z4130⟩⟩,⟨⟨Z406,Z1452,(R u62 Z2341 62),Z3682⟩,⟨Z790,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2655,Z3876⟩,⟨(R u18 Z1081 18),Z1958,Z2920,Z4035⟩,⟨(R Z1282 u81 81),(R u98 Z2161 98),(R u63 (R u62 Z3267 62) 63),Z4165⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z1503,(R u63 Z2390 63),Z3756⟩,⟨Z937,(R Z1795 u97 97),(R Z2697 u114 114),(R (R Z3906 u8 8) u72 72)⟩,⟨Z1130,Z2011,(R u62 Z2971 62),Z4060⟩,⟨Z1337,Z2227,Z3337,Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1407,Z2259,Z3546⟩,⟨Z638,(R Z1551 u126 126),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3806⟩,⟨(R u82 Z1000 82),Z1868,Z2756,Z3936⟩,⟨Z1189,Z2067,Z3111,Z4112⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1432,(R u125 Z2308 125),Z3614⟩,⟨Z694,Z1643,Z2624,Z3849⟩,⟨Z1052,(R u34 Z1917 34),(R Z2881 u55 55),Z4017⟩,⟨Z1236,(R u34 Z2125 34),(R u62 Z3196 62),Z4137⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z1470 u61 61),(R u62 Z2349 62),Z3697⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1763,(R Z2670 u50 50),Z3881⟩,⟨(R u18 Z1089 18),(R Z1982 u55 55),(R (R Z2934 u59 59) u61 61),Z4041⟩,⟨(R u18 Z1290 18),Z2172,(R u63 Z3271 63),(R u18 Z1290 18)⟩⟩,⟨⟨(R u75 Z548 75),(R u62 Z1510 62),Z2435,Z3761⟩,⟨Z951,(R u34 Z1802 34),Z2710,(R (R Z3912 u8 8) u72 72)⟩,⟨(R Z1153 u55 55),Z2017,(R Z2989 u50 50),Z4067⟩,⟨(R Z1363 u59 59),Z2231,Z3449,(R Z1363 u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
