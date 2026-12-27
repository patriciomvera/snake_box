import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2400178 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1482805) (lf 6510338135) (lf 10201415704)) (node (lf 5570453523) (lf 68723570860085) (lf 16040714415) (lf 12214640694)) (node (lf 1286289) (lf 14564335817) (lf 66528440393785) (lf 138552827412566)) (node (lf 11611234445) (lf 8929188018558074372242) (lf 2056431) (lf 11611234445))) (node (node (lf 11208417415) (lf 4353710855362368126998) (lf 958565) (lf 10469851164)) (node (lf 954848893111279762) (lf 4362592315) (lf 1085498367919587536) (lf 868410)) (node (lf 1859747) (lf 13758980237) (lf 2056315) (lf 835685)) (node (lf 96218744414351) (lf 3468384250458863616022) (lf 3309861) (lf 96218744414351))) (node (node (lf 13624500363) (lf 66524816023607) (lf 136904835670185) (lf 835619)) (node (lf 118209782145171) (lf 106115490054320) (lf 1099011914909499570) (lf 138551351017536)) (node (lf 56628003266567) (lf 936862535504150670) (lf 4722929499901061201980) (lf 133057014022256)) (node (lf 97318524526737) (lf 66526963769417) (lf 3187075) (lf 97318524526737))) (node (node (lf 113811198713999) (lf 136902151184553) (lf 1135039063399366828) (lf 11677769774)) (node (lf 50031738724379) (lf 1876181) (lf 9150688575524852891828) (lf 15369617486)) (node (lf 8560118009301034123400) (lf 132505178579089) (lf 1056891) (lf 8560118009301034123400)) (node (lf 8855234388183685070992) (lf 4501428942383386017818) (lf 131951059927056) (lf 8855234388183685070992)))) (node (node (node (lf 1597575) (lf 12685058227) (lf 6376054863) (lf 138548666662936)) (node (lf 10403111059) (lf 106115557138589) (lf 4722875450107926216784) (lf 131953610063926)) (node (lf 1581201) (lf 15638012041) (lf 4722911483303528431672) (lf 868442)) (node (lf 12684992653) (lf 14564368595) (lf 8658067553) (lf 12684992653))) (node (node (lf 900803498022609030) (lf 101717107957911) (lf 2007269) (lf 138548935098396)) (node (lf 1237015) (lf 4228341807) (lf 1085497268139327664) (lf 16912449594)) (node (lf 1482915) (lf 15906611405) (lf 8389615675) (lf 16242221170)) (node (lf 1071953480082866342) (lf 119311441748119) (lf 3227973) (lf 1071953480082866342))) (node (node (lf 112711552966797) (lf 101717107974297) (lf 4501501009324950700106) (lf 16241680498)) (node (lf 118209782145159) (lf 1663171) (lf 68727597867061) (lf 1597536)) (node (lf 819750800968704162) (lf 1712209) (lf 139105067245757) (lf 138554706460786)) (node (lf 132503030849705) (lf 119311441764505) (lf 10939924496) (lf 132503030849705))) (node (node (lf 11745222791) (lf 9150449853405433594008) (lf 7584211051) (lf 131953073193006)) (node (lf 1286173) (lf 56630151012359) (lf 8121147495) (lf 133054732320846)) (node (lf 58827831894059) (lf 1080978823360086160) (lf 1056831) (lf 58827831894059)) (node (lf 1466419) (lf 53332555816989) (lf 85772107743256) (lf 1466419)))) (node (node (node (lf 1335443) (lf 12416622741) (lf 576514084926357592) (lf 10469457948)) (node (lf 14161240211) (lf 139101174472861) (lf 132507192107241) (lf 12885426234)) (node (lf 105563586494608) (lf 112163810721930) (lf 136905641107641) (lf 16912449626)) (node (lf 4058562945784431853606) (lf 14832836821) (lf 8658034753) (lf 4058562945784431853606))) (node (node (lf 10403029131) (lf 101167352135846) (lf 4353927054535982366758) (lf 12886237248)) (node (lf 10268893319) (lf 4722659250934311747632) (lf 4501537041969656250418) (lf 12885639232)) (node (lf 1482925) (lf 4058707078566841499662) (lf 8255266907) (lf 16107044966)) (node (lf 1450033) (lf 118761685926038) (lf 3277139) (lf 1450033))) (node (node (lf 43433863553039) (lf 136902151184567) (lf 1941613) (lf 11677417518)) (node (lf 12416393367) (lf 1646787) (lf 136905641320629) (lf 1597546)) (node (lf 11879653543) (lf 62128917192781) (lf 139104664527069) (lf 11879653543)) (node (lf 106114751766673) (lf 136903762026649) (lf 105562780467216) (lf 106114751766673))) (node (node (lf 7600842263877932630150) (lf 4501284810151336230954) (lf 7449960551) (lf 12214288438)) (node (lf 121508719730843) (lf 118211393151111) (lf 7986896983) (lf 14362083414)) (node (lf 95669055742114) (lf 63228026216531) (lf 1007679) (lf 95669055742114)) (node (lf 100617462112403) (lf 68725987057693) (lf 10201022488) (lf 100617462112403)))) (node (node (node (lf 13355786375) (lf 9002857885867424759956) (lf 1859683) (lf 117658213859356)) (node (lf 117108525703317) (lf 1135012671898681516) (lf 132507057856721) (lf 737338)) (node (lf 811043) (lf 7315628109) (lf 136905573990584) (lf 16107044960)) (node (lf 97318524510375) (lf 16443416725) (lf 3162371) (lf 97318524510375))) (node (node (lf 11476787339) (lf 1515577) (lf 66528037642313) (lf 14362632278)) (node (lf 118207768879239) (lf 106115557171377) (lf 138005018468531) (lf 12885770304)) (node (lf 1368103) (lf 114912858300559) (lf 16913490162) (lf 16107044970)) (node (lf 62126769446959) (lf 66526963769431) (lf 3342701) (lf 62126769446959))) (node (node (lf 9731956871) (lf 106115288703129) (lf 139104396091597) (lf 113261375242286)) (node (lf 14564139161) (lf 1745097) (lf 139104933028053) (lf 16913031292)) (node (lf 12416589993) (lf 114912858316945) (lf 1139548161054703804) (lf 12416589993)) (node (lf 132504104607913) (lf 50033349713947) (lf 9664413712) (lf 132504104607913))) (node (node (lf 14027202705) (lf 1548349) (lf 7449927727) (lf 113261912113206)) (node (lf 1269903) (lf 14027399367) (lf 7986667575) (lf 14362165334)) (node (lf 1417261) (lf 118211795902611) (lf 909407) (lf 1417261)) (node (lf 819754100241744018) (lf 121510263619740) (lf 117657945423896) (lf 819754100241744018))))) (node (node (node (node (lf 1138823) (lf 3825639475) (lf 6510338127) (lf 131951596797976)) (node (lf 10134659219) (lf 68723570860077) (lf 131957436039342) (lf 15369420854)) (node (lf 1581213) (lf 15638077641) (lf 66527500640313) (lf 786522)) (node (lf 15906218155) (lf 1089987672217763986) (lf 2048238) (lf 15906218155))) (node (node (lf 13355901063) (lf 4353710855362368028694) (lf 1876195) (lf 131951865233436)) (node (lf 954862087250813074) (lf 4362592311) (lf 1085498367919587504) (lf 16107044922)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 8389615731) (lf 1876070)) (node (lf 131403384971431) (lf 4353854988144777773078) (lf 3326245) (lf 131403384971431))) (node (node (lf 7453250302387237781643) (lf 66524279136281) (lf 1080992018976014504) (lf 1335398)) (node (lf 12282159239) (lf 581699) (lf 1126033512673722546) (lf 13826023502)) (node (lf 100617059377319) (lf 1071971074416656526) (lf 4722929499900524331068) (lf 136355548954736)) (node (lf 132503030849709) (lf 53332287234073) (lf 3219847) (lf 132503030849709))) (node (node (lf 11745222795) (lf 136902151184537) (lf 1080994217999302828) (lf 15369355310)) (node (lf 10537361555) (lf 1026937276964864194) (lf 9298262528114529304756) (lf 13825261646)) (node (lf 1400875) (lf 132505178546321) (lf 1056887) (lf 1400875)) (node (lf 8855301943827497320592) (lf 1810525) (lf 133050571571216) (lf 8855301943827497320592)))) (node (node (node (lf 1204363) (lf 12148170901) (lf 53332555800657) (lf 10940022812)) (node (lf 12013723795) (lf 139101174472885) (lf 4722875450107926216752) (lf 133053121708086)) (node (lf 10537345169) (lf 1663051) (lf 4722911483302723125304) (lf 16107044954)) (node (lf 15906349229) (lf 14832804051) (lf 8658067521) (lf 15906349229))) (node (node (lf 900812294115631238) (lf 101717107859607) (lf 65427989127207) (lf 11678277678)) (node (lf 47832447000599) (lf 4228309039) (lf 1990771) (lf 13087801408)) (node (lf 1417385) (lf 8707854109071898132620) (lf 8255332459) (lf 16644874360)) (node (lf 1071953480082866318) (lf 119311441649815) (lf 3260741) (lf 1071953480082866318))) (node (node (lf 918820095555379338) (lf 136901614297269) (lf 4501501009324950700074) (lf 16644333688)) (node (lf 7896026202252887867526) (lf 1728707) (lf 112434528969722038816768052) (lf 1876163)) (node (lf 783718705347707014) (lf 62128917192783) (lf 139105067180253) (lf 138555109113976)) (node (lf 106114751783057) (lf 136903762043081) (lf 95667175669776) (lf 106114751783057))) (node (node (lf 13892706439) (lf 9150418326558640242840) (lf 7584211047) (lf 133052584837166)) (node (lf 10537361549) (lf 98530627489893313900199942) (lf 8121147479) (lf 136353267253326)) (node (lf 58827026554891) (lf 1080978823225868432) (lf 1007735) (lf 58827026554891)) (node (lf 63225878470707) (lf 68725718605853) (lf 10939990040) (lf 63225878470707)))) (node (node (node (lf 1597587) (lf 16443187381) (lf 576514084926357584) (lf 105563585773596)) (node (lf 14161436819) (lf 139100905971869) (lf 132507192107185) (lf 1597498)) (node (lf 319523) (lf 113263322349706) (lf 136904835801273) (lf 1876064)) (node (lf 4058562945784431853582) (lf 16443449557) (lf 8657969249) (lf 4058562945784431853582))) (node (node (lf 11476770955) (lf 101167352135830) (lf 4353927053985891008550) (lf 1597603)) (node (lf 12282175639) (lf 576496490592567352) (lf 138005152948435) (lf 12885688384)) (node (lf 1876141) (lf 4058707078566841466894) (lf 8255266875) (lf 16241279078)) (node (lf 35737416622125) (lf 118761685827734) (lf 3318163) (lf 35737416622125))) (node (node (lf 9731956875) (lf 101717107875993) (lf 68727060930667) (lf 105564793733166)) (node (lf 14563877015) (lf 1679555) (lf 139104664576213) (lf 16107724912)) (node (lf 12416524455) (lf 53331750363153) (lf 139104664527037) (lf 12416524455)) (node (lf 132504104607917) (lf 136903761928345) (lf 13087408144) (lf 132504104607917))) (node (node (lf 1187857) (lf 4501284810151336230938) (lf 7449960527) (lf 105565330604086)) (node (lf 14832345229) (lf 927851487757353094) (lf 7986896951) (lf 14362124374)) (node (lf 783720904639398026) (lf 63228026183699) (lf 974959) (lf 783720904639398026)) (node (lf 133602945179827) (lf 139103053717661) (lf 105563317338136) (lf 133602945179827)))) (node (node (node (lf 10134610055) (lf 1499191) (lf 63229100089443) (lf 10469720092)) (node (lf 117110136316053) (lf 1135012671898681500) (lf 132507057856689) (lf 786490)) (node (lf 1368227) (lf 14027432139) (lf 1121530463204868280) (lf 16241279072)) (node (lf 97318524477583) (lf 9003002018649834406036) (lf 3187075) (lf 97318524477583))) (node (node (lf 13624270987) (lf 35737953558581) (lf 66528037642281) (lf 1335386)) (node (lf 118209782161559) (lf 12953559225) (lf 1126034063570518226) (lf 131954281152576)) (node (lf 30239724216359) (lf 114912858267791) (lf 2072701) (lf 16241279082)) (node (lf 62125695688721) (lf 53332287348761) (lf 3285391) (lf 62125695688721))) (node (node (lf 113809185431687) (lf 136902151184565) (lf 139104396091565) (lf 117659421818926)) (node (lf 119309428007049) (lf 1876169) (lf 139104933028021) (lf 117661569302606)) (node (lf 15637815465) (lf 132505178595529) (lf 1139548161054572732) (lf 15637815465)) (node (lf 132503030800529) (lf 4501428942933745877066) (lf 9664462864) (lf 132503030800529))) (node (node (lf 7674638247921714299016) (lf 35738222026805) (lf 7449731119) (lf 117659958689846)) (node (lf 1237135) (lf 14564270279) (lf 2039929) (lf 131955757547606)) (node (lf 7315267629) (lf 133605092909203) (lf 909375) (lf 7315267629)) (node (lf 1089971177462849698) (lf 138553297895580) (lf 10201284632) (lf 1089971177462849698))))) (node (node (node (node (lf 1204359) (lf 7852236853) (lf 6376087639) (lf 133051108442136)) (node (lf 12013707411) (lf 68723570860061) (lf 1974385) (lf 12214648886)) (node (lf 1253521) (lf 15638143177) (lf 4722911483303528562776) (lf 1876058)) (node (lf 12685025453) (lf 1089988771729391762) (lf 8658067577) (lf 12685025453))) (node (node (lf 13356032135) (lf 4353710854812276670486) (lf 1908965) (lf 133051376877596)) (node (lf 954862087519248530) (lf 4362592303) (lf 1085498367919390896) (lf 16241279034)) (node (lf 1384611) (lf 15906513101) (lf 8389615723) (lf 1876074)) (node (lf 131403384938639) (lf 4353854988144777674774) (lf 3162419) (lf 131403384938639))) (node (node (lf 95117487743115) (lf 66524816023577) (lf 1117020815994978472) (lf 1335402)) (node (lf 14429642887) (lf 680003) (lf 2007157) (lf 14362894422)) (node (lf 100616656707719) (lf 1071971074416623758) (lf 139105067245805) (lf 138554572243056)) (node (lf 106114751783081) (lf 66526963769369) (lf 83572547584016) (lf 106114751783081))) (node (node (lf 13892706443) (lf 7084382990303170461848) (lf 1135037413527748780) (lf 11677777966)) (node (lf 10537361547) (lf 1630279) (lf 9298276040562678857908) (lf 13825294414)) (node (lf 58827026571307) (lf 1080978823360118984) (lf 1056879) (lf 58827026571307)) (node (lf 8855301943827497287824) (lf 53332555817045) (lf 136349106503696) (lf 8855301943827497287824)))) (node (node (node (lf 1335435) (lf 16443154611) (lf 4722803383716721393744) (lf 95667980976156)) (node (lf 14161207443) (lf 106115557073053) (lf 4722875450107926020144) (lf 136351656640566)) (node (lf 12953297049) (lf 58829979639883) (lf 136905641238745) (lf 16241279066)) (node (lf 8707709976289488486540) (lf 16443416787) (lf 8658034801) (lf 8707709976289488486540))) (node (node (lf 900812294652502150) (lf 100617327796375) (lf 4353927054535982596166) (lf 12215148598)) (node (lf 10268893331) (lf 1581121) (lf 4501537042520553046098) (lf 113262583201856)) (node (lf 1482921) (lf 1695823) (lf 8255332443) (lf 16913309820)) (node (lf 1071953480082833550) (lf 118211661586583) (lf 3293509) (lf 1071953480082833550))) (node (node (lf 918828892453732493) (lf 106115288719529) (lf 4501501009324950503466) (lf 16912769148)) (node (lf 1253401) (lf 1859779) (lf 139104933028083) (lf 835651)) (node (lf 819747502366670982) (lf 53331750412305) (lf 139105067180221) (lf 819747502366670982)) (node (lf 132504104607919) (lf 119311441666201) (lf 100065222246416) (lf 132504104607919))) (node (node (lf 113811198697607) (lf 9150449853405433495704) (lf 7584211023) (lf 136351119769646)) (node (lf 12684861595) (lf 118211393167559) (lf 8121147447) (lf 138552290541646)) (node (lf 58827831861259) (lf 1728595) (lf 1007727) (lf 58827831861259)) (node (lf 63225878437907) (lf 68725987057749) (lf 95667712540696) (lf 63225878437907)))) (node (node (node (lf 873787397950750854) (lf 16443220149) (lf 576514084926324816) (lf 13087506460)) (node (lf 7748434236364146507923) (lf 139100905906333) (lf 132507192074449) (lf 13825065018)) (node (lf 352291) (lf 1679437) (lf 136905574121688) (lf 835680)) (node (lf 4058562945784431820814) (lf 14564368533) (lf 8657969217) (lf 4058562945784431820814))) (node (node (lf 13624254603) (lf 101167352037526) (lf 1908841) (lf 13825761358)) (node (lf 14429659287) (lf 576496490592567344) (lf 138005152948403) (lf 15369502784)) (node (lf 1876149) (lf 4058707078016750108686) (lf 8255135803) (lf 16643981414)) (node (lf 35737416622121) (lf 118211594469526) (lf 3178861) (lf 35737416622121))) (node (node (lf 96216999387275) (lf 136901614297257) (lf 110016824868412175078228012) (lf 11677491246)) (node (lf 14563877013) (lf 1745091) (lf 139104664576181) (lf 16241942642)) (node (lf 11342766217) (lf 62128917192721) (lf 139104664395965) (lf 11342766217)) (node (lf 132503030833297) (lf 977398781112287384) (lf 113259361976336) (lf 132503030833297))) (node (node (lf 97316511015053) (lf 4501284810151336165402) (lf 7449960495) (lf 12214362166)) (node (lf 8117414155484147122316) (lf 963880284776317062) (lf 7986798679) (lf 15369683030)) (node (lf 94569476931722) (lf 102157552558725185994768402) (lf 974943) (lf 94569476931722)) (node (lf 133602810945683) (lf 139103053652125) (lf 13087473688) (lf 133602810945683)))) (node (node (node (lf 11208351879) (lf 65424633258023) (lf 125359560868002) (lf 10469769244)) (node (lf 117110136348821) (lf 1135012671898615964) (lf 132507057660081) (lf 1876026)) (node (lf 1400995) (lf 14832738507) (lf 136904768684216) (lf 16643981408)) (node (lf 131403519221927) (lf 1761367) (lf 3350935) (lf 131403519221927))) (node (node (lf 11476885643) (lf 35737953558569) (lf 136905372803273) (lf 786467)) (node (lf 12282159251) (lf 12953559217) (lf 1126034063570518194) (lf 133053792796736)) (node (lf 30239724199943) (lf 131405532684431) (lf 4722929499901061333084) (lf 16643981418)) (node (lf 62126769446929) (lf 66526426882073) (lf 3309941) (lf 62126769446929))) (node (node (lf 11745239183) (lf 136901614280857) (lf 132507057627309) (lf 11677679662)) (node (lf 7969822186296669536392) (lf 1745101) (lf 136905641074869) (lf 13825163342)) (node (lf 12416524425) (lf 114912858284177) (lf 1139548160517701820) (lf 12416524425)) (node (lf 132504104607889) (lf 4501428942933745877018) (lf 9664512016) (lf 132504104607889))) (node (node (lf 1204243) (lf 35738222026781) (lf 16175194319) (lf 12214550582)) (node (lf 10335993998) (lf 15638012103) (lf 66528440393833) (lf 133055269191766)) (node (lf 11879686315) (lf 1089988771796639938) (lf 778303) (lf 11879686315)) (node (lf 1089970077883973778) (lf 138553297830044) (lf 10201333784) (lf 1089970077883973778))))) (node (node (node (node (lf 1335431) (lf 12416622771) (lf 6376087631) (lf 136349643374616)) (node (lf 14161191059) (lf 68723839311901) (lf 62129856716849) (lf 12214681654)) (node (lf 1581209) (lf 14564270217) (lf 4722911483303528562744) (lf 835674)) (node (lf 15906250925) (lf 7852466261) (lf 8658067569) (lf 15906250925))) (node (node (lf 7305658333200028598407) (lf 101717107957927) (lf 1941733) (lf 136349911810076)) (node (lf 954862087519273109) (lf 4228341815) (lf 1085498367650955440) (lf 16643981370)) (node (lf 1417379) (lf 14027432077) (lf 8389615707) (lf 16108003440)) (node (lf 792729753094504590) (lf 119311441748167) (lf 3195205) (lf 792729753094504590))) (node (node (lf 112711552868493) (lf 106115288719541) (lf 61030211084363) (lf 16107462768)) (node (lf 14429905047) (lf 1630403) (lf 68727597867123) (lf 1597530)) (node (lf 100617059360903) (lf 1071970524325265550) (lf 139105067245789) (lf 136355683172466)) (node (lf 97318524493969) (lf 136903762043093) (lf 85771570872336) (lf 97318524493969))) (node (node (lf 113811198697611) (lf 9150449853405433594024) (lf 1957999) (lf 11677810734)) (node (lf 85772310036618) (lf 56630687948871) (lf 8121147507) (lf 131955220676686)) (node (lf 58827831877675) (lf 941365585509941392) (lf 1056863) (lf 58827831877675)) (node (lf 8855301943827363070096) (lf 68725987057755) (lf 138548129792016) (lf 8855301943827363070096)))) (node (node (node (lf 1597579) (lf 12685090997) (lf 436900847076180048) (lf 100066027552796)) (node (lf 12013756563) (lf 139101174472877) (lf 4722875450107657584688) (lf 138550679928886)) (node (lf 12953297041) (lf 113813212455051) (lf 136905641238713) (lf 16643981402)) (node (lf 1433647) (lf 14295916693) (lf 8658034785) (lf 1433647))) (node (node (lf 900812294652559497) (lf 828762948696850582) (lf 4353927054535982596134) (lf 1335354)) (node (lf 118207768879251) (lf 35738356260921) (lf 4501537042520553046066) (lf 117660629778496)) (node (lf 1876137) (lf 4058707078566841499718) (lf 8255332411) (lf 868454)) (node (lf 1071952929991475342) (lf 118761685926086) (lf 3211591) (lf 1071952929991475342))) (node (node (lf 1171471) (lf 106115288719513) (lf 4501501008774590709802) (lf 100067235512366)) (node (lf 101715094462613) (lf 11953940565911115726914) (lf 136905641320661) (lf 1597542)) (node (lf 819750800901554310) (lf 62127843434513) (lf 139105067049149) (lf 819750800901554310)) (node (lf 132503030849681) (lf 136903762043033) (lf 9664151568) (lf 132503030849681))) (node (node (lf 13892968591) (lf 9150449853405299277976) (lf 7584210991) (lf 138550143057966)) (node (lf 14832345243) (lf 118210990497927) (lf 7986896999) (lf 14362034262)) (node (lf 96218878664843) (lf 63228026200147) (lf 1007711) (lf 96218878664843)) (node (lf 92487031301390908245950482) (lf 68725987057741) (lf 100065759117336) (lf 92487031301390908245950482)))) (node (node (node (lf 11208302727) (lf 16443154581) (lf 576514084792107088) (lf 113260167282716)) (node (lf 86321931657363) (lf 864795044384964764) (lf 132507192074417) (lf 14362001466)) (node (lf 417827) (lf 7315497035) (lf 136905574121656) (lf 868448)) (node (lf 4058562945234340462606) (lf 16443482325) (lf 8657838145) (lf 4058562945234340462606))) (node (node (lf 10403045515) (lf 100617260679318) (lf 66528037642343) (lf 14362001443)) (node (lf 100615582834823) (lf 576496490592534576) (lf 134706483585203) (lf 12885737536)) (node (lf 1026919682631073954) (lf 114912858300615) (lf 16980599027) (lf 16912449638)) (node (lf 35737416622097) (lf 1777753) (lf 3244397) (lf 35737416622097))) (node (node (lf 113809185431691) (lf 136901614297241) (lf 110016824881924623227781164) (lf 13087653934)) (node (lf 119309428007061) (lf 1679561) (lf 134706483601589) (lf 16644595832)) (node (lf 15637749927) (lf 132505178595533) (lf 1139548161054703836) (lf 15637749927)) (node (lf 106114751733905) (lf 1117012018828214424) (lf 117657408552976) (lf 106114751733905))) (node (node (lf 14026940559) (lf 4501284809600976371738) (lf 7449927759) (lf 13087719478)) (node (lf 1269911) (lf 5973352521) (lf 7986798647) (lf 14362132566)) (node (lf 95668988559498) (lf 133605092925651) (lf 974911) (lf 95668988559498)) (node (lf 133602945163411) (lf 138553297895628) (lf 113259898847256) (lf 133602945163411)))) (node (node (node (lf 13355835527) (lf 4353710855362368127014) (lf 893029) (lf 10469818396)) (node (lf 810733705035423890) (lf 1135011022027194524) (lf 132506789224625) (lf 835642)) (node (lf 1466531) (lf 15906480331) (lf 1121530463204868280) (lf 16912449632)) (node (lf 131403519221903) (lf 4353854988144777773126) (lf 3178789) (lf 131403519221903))) (node (node (lf 13624369291) (lf 35737953558553) (lf 136905372803241) (lf 1335392)) (node (lf 14429642899) (lf 12953526449) (lf 1126034063570387122) (lf 136352327729216)) (node (lf 56628540203047) (lf 1071971074416656582) (lf 4722929499901061333052) (lf 16912449642)) (node (lf 106114751783085) (lf 53332287332377) (lf 3252619) (lf 106114751783085))) (node (node (lf 13892722831) (lf 106115288604825) (lf 139104127393965) (lf 11677728814)) (node (lf 1269787) (lf 1876173) (lf 9298276040563618513076) (lf 13825212494)) (node (lf 15637881001) (lf 132505178595473) (lf 1139544861982818492) (lf 15637881001)) (node (lf 7084346957107568115856) (lf 4501428942933745811482) (lf 9664544784) (lf 7084346957107568115856))) (node (node (lf 3422773267) (lf 68723839311931) (lf 16175194287) (lf 12214599734)) (node (lf 1286297) (lf 13490512009) (lf 66528440393817) (lf 136353804124246)) (node (lf 12684992683) (lf 963886882651390098) (lf 4722915986902753198142) (lf 12684992683)) (node (lf 1089971177395601554) (lf 6510338139) (lf 10201382936) (lf 1089971177395601554))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d362ed81bb0cbd 0x1d3e0dd81bd0ca5 0x1d3c2e581b90ba1 0x11b4201832e8e9f) (w 0x11b437147518696 0x464217475388d6 0xc0417141138226 0xd1c17c83428233)) (q (w 0x1d5e3a7848e8eab 0x1d66398846f0cc9 0x1d6423584790cd1 0x1d6e0db82b68eb3) (w 0x1c723aec13f0865 0x17fa3afc715086e 0xf143014761878a 0xd0a3b1c7430e32))) (q (q (w 0x1c523b2c06106b2 0xf5a3b0c7350ec2 0xf3417147678602 0x10dc2748504879b) (w 0xa94151864e8ed3 0x10dc0de848e8ed7 0x1dbe29a857e8edb 0x1dc639883550bb9)) (q (w 0x15fa3b9c1530465 0x1dde274877588d6 0x1de61518241043d 0x8ca3bdc139085d) (w 0x6c1a2477d8472 0x1e0618d81188eff 0xd741714783868a 0xcac171435d86b2)))) (q (q (q (w 0x1e1e18782e28f0b 0x11542d485bf0b6d 0x4fc0c84455859e 0x16de0dc82b68b53) (w 0x16fe38583e90c45 0x14223c4c27d0c45 0xd5420a478b8772 0x14c429986988f1b)) (q (w 0xa8415186708f1f 0x13a427586f68f23 0x11a423887308f27 0xffc20086ee8f2b) (w 0x1cd427a86fe8f2f 0x101438147998f26 0x19423cbc7970de2 0x1e6e15282a100de))) (q (q (w 0x1e7627584f90d19 0x1e7437f84ed0cf5 0x1e0e3c183468f3b 0x1e7e27484ed0d09) (w 0x1e7c34684f70e69 0x1d5e21b87568f3f 0x19423d0c1690325 0x10523d1c2a50542)) (q (w 0x17042d247a58772 0x7be09181ef0b3e 0x11122d2c0c701f9 0xc3c19f47a785fa) (w 0xac23d4c58106ae 0x84c27247ab84fe 0x1ebe0dc81908f5b 0x161426482810a7d))))) (q (q (q (q (w 0x129c19284a28503 0x5c01644c98b02 0xbe418083b28f63 0x1ed621b84308f67) (w 0x142a3dbc4e908e2 0xd5c17147b9886e 0x7e23ddc2f905e6 0x60c2ac47bd840e)) (q (w 0x9fc15947bf82fe 0x1f0e1e7851c8f83 0x1f1636286390029 0x1f1e327806f0cf1) (w 0x1b6433780630029 0xa8415a47c98c9a 0x1a442cb869a8f97 0x1f3e2c5871e8f9b))) (q (q (w 0x1f4638185970d61 0x18ee363863b0029 0x1b1e32686d90029 0x18c635586310029) (w 0x18fe31f86c90029 0x18be349862f0029 0x1b721e6c3c90799 0x1b7a3e9c63b00ca)) (q (w 0x197a3eac63f00ca 0x160a3ebc6df00de 0x120432947d98902 0xffc38247db8d5a) (w 0xffc38847dd8e26 0x142438e47df8e3e 0x109c21485568fc3 0x1bac27686788fc7)))) (q (q (q (w 0x19dc31680148fcb 0x1f9e0b781aa8c5b 0x1abc33d82410dfd 0x1fae1e785188fd3) (w 0x1ac23f6c157026d 0x1c723f7c36d07ba 0x1fc633f86b30482 0x1fce37884eb0e39)) (q (w 0x19bc3fac1bf026d 0x6aa3fbc72d0c9a 0x148c2a047f980de 0x1fdc0e2866e8ff7) (w 0x1bd431c81368fef 0x109c21485588c73 0x1cb432681368ffb 0x48c2ce85a28c9b))) (q (q (w 0x168e26685188b3b 0x1fb2396c1c50fe9 0x146428e842909a2 0x10a425e47ed8236) (w 0xffc31d47f58846 0x19431847ff8c7e 0x46c08f82369003 0x201603180fc9007)) (q (w 0xed2400c8010d59 0x194a403c2c70596 0x1bc07e48098556 0x1afc27386bc9017) (w 0x19fc276871c901b 0x20460e682c0901f 0x12f2409c4670b05 0x7343a24815899a)))))) (q (q (q (q (q (w 0x133428a48178cde 0x16342ca86be9033 0x16242c2871c9037 0x16342c9871c903b) (w 0x1acc2c786be903f 0x165c2c8871c9043 0x163c34648219042 0xb1c17a48238cfe)) (q (w 0x1a8429a8708904b 0xbd41a2478f8f1e 0x18a2413c0670902 0x187a414c27f04fa) (w 0x1a92415c69f04fa 0x52416c62504fa 0x52315c62b0cae 0x1bda401c8071006))) (q (q (w 0x52417c6db08ee 0x1c5a31ac6c30c6a 0x82c05248318836 0x1c542c787349067) (w 0x108c21484ba906b 0x20e63dd84a6906f 0x20ee1fa829501e9 0xf2441ec3790761)) (q (w 0x52e08d814a907f 0x129425183030889 0x11c423587389083 0x83425a81fc9087) (w 0x50c0e281ac908b 0x13d427786fc908f 0x1c642c787429093 0x10a428b484b903e)))) (q (q (q (w 0xc14253484d884a 0xc6c1b5484f8602 0x21461a283470602 0x214e32d83b90cd9) (w 0x215632f84750e2d 0x187438f83eb0e05 0xb6416e836a90af 0x216e3af848890b3)) (q (w 0x142242ec0ab0445 0xa1c159485f898e 0xa140b4827490c3 0x9b4096826890c7) (w 0x4ac098826a84d3 0x21960f5827284db 0x1192433c4510945 0x57c25384a3064a))) (q (q (w 0x140734869825e 0x21b60ac81de90d7 0x12ba437c1530291 0xffc3e9487183d6) (w 0x21ce0d881928fa7 0x9d243ac42708c9 0xa142a14877850a 0x21ee0f5822490f3)) (q (w 0x1c0a43ec169032d 0x166243fc6df080e 0x48c000859f0b82 0x17f20b2c16502d6) (w 0x1c743f881070486 0x6dc0c9416b8436 0x1fea2cfc57d0af2 0x166400045c1850a))))) (q (q (q (q (w 0xbe441240018b36 0x166e22985428b33 0x14fa3f8c0230689 0x90c1114881898a) (w 0x221611f82229107 0x16661a385990685 0xaca443c17d02e9 0x6c415b48898fd2)) (q (w 0x8fc12086069117 0x223e20d844e911b 0xb020a4c11b0291 0x224e0ec8891853e) (w 0x19b244ac12b025a 0x1b7244bc6a702d2 0x21fe43f83ff0806 0xb8a44cc3f10a81))) (q (q (w 0x7ac13b489b86b6 0x227e09f8196913b 0xada450c2850a81 0x6ec24748a38482) (w 0x22962bc856706aa 0x216a453c13f043d 0x58c0d7485b869e 0x9f415948a98272)) (q (w 0x22b60f5821e9157 0x10dc457c355091d 0x15f42bc889e9163 0x22ce1c984e0913f) (w 0x88a45ac13f0329 0x13142ad48b78152 0x157410a85569173 0x5fc0c281aa9177)))) (q (q (q (w 0x22fe0a881aa917b 0x11223aec41b0eb9 0xdb425848c188a2 0x90c08385f89187) (w 0xb02462c21b0fd2 0x127423148c7849a 0x229621b88a49193 0x1c1a20bc355082d)) (q (w 0x1f52465c71507fe 0x21fc196806b0fa6 0x1a641ff869a8fa7 0x233e1ff8708919b) (w 0xe5c2ae48d18e2e 0x2356055822091a7 0x18aa46bc4c70dd9 0x178246cc06b00de))) (q (q (w 0x6e446dc669036e 0x1d3c46d48dd831e 0x15d42b387b891b7 0x238622986c091bf) (w 0x3f2471c2430d7d 0x239e03588e58042 0xeca474c3ff0d61 0x23a435948eb85da)) (q (w 0x23b6229848c91d3 0x184a3b9c7730295 0x941da48ef850a 0xe4417148f18042) (w 0xc8c3d983b111e7 0x1bc240834291eb 0x74012834091ef 0x23ee176833e91f3))))))) (q (q (q (q (q (q (w 0x2006356806b1001 0xeca47ec03d0355 0x111247fc021004a 0x240625084a502b6) (w 0x21de2be856f10ed 0x19ca481c185052d 0x241611c8243046a 0x220a483c2f10769)) (q (w 0x1ada441c57d0aea 0x4ac137488f911e 0x242e0b486909213 0x138a486c38b05c5) (w 0x243e28a851d0426 0xa5a43bc16910ed 0x7a413b49118412 0x245626385069227))) (q (q (w 0x78e0f2812b03c5 0x64a0f2c17f034d 0x4fc217491780a2 0x246e21b848a9233) (w 0x992441c13f1105 0x57c221491d840e 0x123a48fc5150a32 0x1222490c5790ace)) (q (w 0x1bc1a3492388a6 0x1dcc11b49258902 0x17d42f580148ee7 0x249e26285088bd7) (w 0x13962aa821509c9 0x1b92092c1250029 0x24a637386ed0b36 0x15e42b38437091d)))) (q (q (q (w 0x24b626285409257 0x1c3a497c3930aad 0x19742fd87071106 0x1bbc07086189263) (w 0x24d61f585429267 0x24de2b7856708a6 0x1b0220ec4230839 0xff249cc5890b2e)) (q (w 0x12ea1fdc3fb05ba 0x9f43e543fd872e 0x24f629886669277 0x24fe28a815f0a31) (w 0x25061da82fb0761 0x1c2a4a1c5350e15 0x91c39649458a62 0x25260f88232928f))) (q (q (w 0x15fa396c72d128e 0x16242bf494789ce 0xf724a6c3ff1297 0x21824a7c53506e2) (w 0x164415948618b16 0x1196194846492a3 0x128a4a9c5950afd 0xbfc016495583b2)) (q (w 0x255e0ae80198032 0x129c250818708c9 0x256e186844e92b3 0x213c251845d05c5) (w 0x10dc1e2850a92bb 0x258629b855692bf 0x120445fc8bf035d 0xfc01b834292c7))))) (q (q (q (q (w 0x259e23d857e92cb 0xd124b4c4e90afd 0xd2c244496b80be 0x25be05483a492db) (w 0x10424b8c34d0661 0xf14208497387d2 0x25de1f3841092eb 0x52a4bcc34d0829)) (q (w 0xb9c1d2497b82a2 0x25fe1f3853c92fb 0x8d24c0c3f10821 0x15fa4c1c14504a6) (w 0x1da433449858a52 0x262603280fc930f 0x14524c5c3490825 0xf9c206498d8932))) (q (q (w 0x11dc21b896c881b 0x2646293857e931f 0x19924c9c43f0a2d 0xb9c1974987930e) (w 0xebc01183b0932b 0xd0c00f833e932f 0x266e1b384a69333 0xeba4cec1d90581)) (q (w 0xbd24cbc99705e6 0x8d217ac33f1332 0x52a4cfc0250046 0x268611882330042) (w 0x25b24d1c2570bd9 0xb9c1cf496d8b26 0x269e0ac8234934b 0x12f24d4c08d0465)))) (q (q (q (w 0x193a4d5c4d103e6 0x268e27c83bb1346 0xf724d6c01d0689 0xffc20649af81be) (w 0x26ce26689609363 0x110a4dac7590afd 0x26e628e89b782ae 0xf5a4ddc9b70469)) (q (w 0x26f61d783b50176 0x19722d6c5ad059d 0x91415949bf87ce 0x13a42c685049383) (w 0x5ec22a4505886e 0x11561f3841282f7 0x12924e1c3b70821 0xb9c21649c59316))) (q (q (w 0x14d407083de938f 0x272e15386509393 0x19ba4e6c0ff01cd 0x273e1f183e70aae) (w 0xb024e8c3e30825 0x10d425149d382be 0x275e03880fc93ab 0xcca4c3c9870cd9)) (q (w 0x8fc15b49d985ca 0x2776128851893b7 0x20ca3d8c1550f61 0x48420e4833810a) (w 0x7f608f81fc883b 0xdfa0a7c11b029d 0x10a4270437f8596 0x138e21484e289c3)))))) (q (q (q (q (q (w 0x5c21c1c2cb0705 0x4740ba4171823a 0x5ce08e817282eb 0xe021bec2cb06f9) (w 0xb2c1c243818596 0x53608d814c870b 0x1e9a0ffc11f03fd 0xb1c17947a7884a)) (q (w 0x137e21484de85e7 0x7e20fdc11f03f5 0x10a43d641f9823e 0x5de08e81768f5b) (w 0x118a188c2c90621 0xb241894463884e 0x1e0616487808627 0x1182221c4250885))) (q (q (w 0x10942224461884e 0x1ef608f87bc888b 0x236a422c11f1089 0x19446c48db855a) (w 0x21be08d886e91b3 0x221a459c4291165 0xe5c2724887823a 0xa06294828089cb)) (q (w 0x115a210c4210995 0xb141ba4457883e 0xbae16182ea858b 0x20ea1bac0af107d) (w 0x109c46440498092 0x1d9624087648997 0x1e3241dc0b71305 0xb1c3dd483f8b26)))) (q (q (q (w 0x1eae15087aa8f77 0x7ba462c8c50dfd 0x16443b44117822e 0x1da640388f483df) (w 0x218a464c2451209 0x4439648638a52 0x23d6293894c8e5b 0x209a3abc46b0ead)) (q (w 0xa9c1124827801e 0x45608a8164844b 0xf6a0b2c4010749 0x165c20849058a4e) (w 0x260e2018414929b 0x263a4efc3ff12ed 0xffc1ee498f8b26 0x1fbe47487ee93c3))) (q (q (w 0x257a41cc2c71071 0xa843e0495f8b1e 0x105e2c9841693c7 0xb3a091c5a10245) (w 0x16ac16745a18b4e 0x16862e185a0859f 0x16b2167c5bb059d 0x46c00a45a78b66)) (q (w 0x4a609480148237 0x52090c1210029 0x47c00a411d823a 0x49e0938014823f) (w 0x522d5c6430029 0x191c00a45ad8c92 0x16ee30580148b67 0x522e1c64b0029))))) (q (q (q (q (w 0x172400a460b8c8a 0x1e0038136802b 0x4da006c00d026d 0x18cc09b40118022) (w 0x1726166841c826f 0x1392319c1570f4d 0xb3409044e58852 0x4de36581368243)) (q (w 0x16aa265c3250995 0x1b542d645ab8d9e 0x16ce36985b28b5b 0x170a2ddc6150b75) (w 0x1b4430545c38dae 0x562e980148c17 0x1de22e9c58b0f55 0xaa4431461589da))) (q (q (w 0x19162c687568c87 0x277a323c003104d 0x37c3f746498b12 0x1b2e202894e8c97) (w 0x19b23abc4e912bd 0xc344ca477992d2 0x11c42bf47a788e2 0x194c128864e8f57)) (q (w 0x8a43de47ef854e 0x218e29b8582904f 0x8da4a7c0170295 0x1c08f495f803a) (w 0x14c42bf4995801a 0x279e18683da93cb 0xb024f4c3290949 0x30c4bd49eb8a1e)))) (q (q (q (w 0x1dca4f6c2330462 0x1f2a4f7c005011a 0xc341f049f184fe 0x27d605583a293e7) (w 0xff24fbc4591201 0xe3426143fd8716 0x11cc4f249f9897a 0x27f6239857e93f7)) (q (w 0xd1419f803b0621 0x129c0c3887493ff 0x27943334a018942 0x62c2314a038eb2) (w 0xa1449a4a058ab6 0x27f64fe8666926b 0xdfa503c08d06fd 0x10642614a098126))) (q (q (w 0x44003862a9417 0xdb425f4a0d801a 0xdb45054a0f83d2 0x2f41194a0b83d2) (w 0x284e1288a1183ee 0x15fa3bec1e90ef9 0x11f42c14a158a66 0x96c1308a0c942f)) (q (w 0x11442524a198cc6 0x1e8c3f74a1b8a86 0x3841ee47ef8ca2 0x271e23889c6943b) (w 0xc50fc8250689 0xbd41888a218076 0x2896296857e9447 0x15fa513c46d0911)))))))) (q (q (q (q (q (q (q (w 0x7408d4a2988da 0x28b612287b89457 0x287a4d2c3711349 0x112250fc00300ca) (w 0x8e415b4a2f8836 0x28ce01580dc9463 0xcba51ac52f0afd 0x1702197c473061a)) (q (w 0x13bc33245c187d6 0x1994277857e946f 0x281650285569473 0x11cc51c4a3b89b2) (w 0x9f415a4a398cce 0x27be04989ee947b 0x14b41ed4a3f8706 0x290e00f83b49483))) (q (q (w 0x103a506c6631419 0xdb44f34a45869a 0x29261868a2e948f 0xb8a525c0b50761) (w 0xf6a526c3f307ea 0x16742dc4a4f86da 0x24be1c8892e94a3 0xf6c172836d075d)) (q (w 0xe0a3a8c75114a7 0x29561d983af011a 0x295e17e82f90941 0x296625283030945) (w 0x12ea52dc0b50765 0x134e29b84d306ee 0x27f452ec4e90cc9 0x135425e49fd8cda)))) (q (q (q (w 0x29861a5841494bf 0xb12429c8530829 0x20625784ad0102 0x1224247831902f5) (w 0x14842c1417b886e 0xc6641980dc858b 0xaca244c4c50a09 0x24f432e44ad8472)) (q (w 0x25c04a450593fa 0x24f60478232812f 0x27f616c82f914a9 0x1972531c9910cb9) (w 0xc341984a658a62 0x29a61f8841294cf 0x104a433c1b110cd 0xbbc1d94a6b8696))) (q (q (w 0x29be12882c094db 0x7f2538c4590aad 0x29ce11b8235040e 0x3f41d9804f13b1) (w 0x29d61c4878093b3 0xb8a53bc43d05c5 0xb8a53cc3cb078e 0x46253dc3d307a2)) (q (w 0x145a08cc3910646 0x19aa53ec4db0496 0x92c28c4a25944a 0x2a0612a851c94ff) (w 0x2832541c1590a39 0x4b42714a8589b6 0xd2c4914a878886 0xa4c14a8a0c9247))))) (q (q (q (q (w 0x19742968a389513 0x13bc4d24a398cd6 0x29fe2688a7e934b 0x12ea545c56b07b5) (w 0xedc4bb4a8d949e 0x1832547c65f0cde 0xf8c1f4855b1512 0x2a2e1b68a8a9513)) (q (w 0x273c22c84830b05 0x195c20e84bb1516 0x14dc333830d065a 0x1334331865714f2) (w 0x19924e7ca390a0a 0x62c2ad4a9189ea 0x2a56548865a9527 0x273e32f8a8f139e))) (q (q (w 0x2a2c1968657132d 0x248c334843d07ce 0x199c18685730a0a 0x9fc3284923886a) (w 0x193c12886530a82 0x1474262866509ee 0xf9c2b585050a2a 0x248e54a866f1246)) (q (w 0x15ac32b841d1519 0x133429b8667061a 0x2a242828a391246 0x248c2668537127e) (w 0x197c2828a39139e 0x199c23989e50cba 0x116c2ac45058cba 0x12ec50484bc9247)))) (q (q (q (w 0x282627b857e939f 0x199251cc15b0885 0xe7a545c66708e2 0xbec17a439f86e2) (w 0x4642ab4a8d867e 0x2a56208865e951f 0x10b251bca370cd5 0xb943328a978836)) (q (w 0x1dfc1d94a99867e 0x136448f477f85e2 0x2a2c5124a9b85b2 0x2a2e1c682e2944b) (w 0x52a512ca371449 0x13641714a37887e 0x27d61dd89f4953b 0x104a51dca3b05c5))) (q (q (w 0x14ac3d54a9f86aa 0x2896512865c9543 0x2a8e16c82ed14a9 0x1fea552c0390685) (w 0x1eac33247fb898e 0x16862d085ae954f 0x16be147828b1419 0x156a554c2d907f1)) (q (w 0x80c08b4aab8b5e 0x80e0a58234822f 0xb0421a81b10915 0x16f42104aad8a2e) (w 0xc7447944218b4e 0x8141c384208b7b 0xe1e06083b0840b 0x133c25d442186f6)))))) (q (q (q (q (q (w 0x81429e48f386ee 0x104c17b83510a86 0x19842b5866708a6 0x298c33484ab0caa) (w 0x289432f866f0eb2 0x8a41d94205952a 0x13dc17e84bd0c9e 0x196c332891f083a)) (q (w 0x197c33186571346 0x133428a85190a6e 0x2a541db8a25040a 0x29944da42058cda) (w 0x1972102c667040a 0x8161028a5d1406 0x226a17bc38907a9 0x8a4260435186ae))) (q (q (w 0xddc26783b10a32 0xd6c21e8a009347 0xd0a4dac47d05c6 0x29761878a0380ca) (w 0xec247dc35b11f5 0x14943d54a6386f6 0x149455347ab8cce 0x29744da4a658cce)) (q (w 0x198c21089a30c56 0x1dfc3368657083a 0x141432c83b708fa 0x130404587bc954f) (w 0x2992557c3b10a32 0x19bc553864f09ee 0x268c5574aa78cca 0x268e4da8377099e)))) (q (q (q (w 0x195c20e8aa706ae 0x19b428286590cc6 0x29943374aa7876e 0x2a54553865b1522) (w 0x129a532c205144a 0x11f44314a9182b2 0x29942828659152b 0x27fa532c205144a)) (q (w 0x13a43d54aa785da 0x7e23d5c66f0cca 0x2cc1194aaf8412 0x27fc17e8a009563) (w 0x2ace1ad82d708fa 0x11f443187ab14c9 0x28942828659040a 0x1eae18e890c840b))) (q (q (w 0x81432f89bf0cdd 0x29961c48382921b 0x5ee20583c102f5 0x28921e0c32505c5) (w 0x261a55ac90d10c6 0x5ea4c3c4c5099a 0x14ec334875913ca 0x198432a8665121a)) (q (w 0x5ee102865f07ca 0x9541d489bb0a2d 0x118c16b8779127e 0xa4c14a837b03f2) (w 0x156c54484bb097a 0x14dc1f1866312c2 0xfa4306890d144a 0x195c20e865f040a))))) (q (q (q (q (w 0xf9633385310cca 0x261c33684e902f5 0x1994512890d099a 0x273c16e846282f7) (w 0x25842ad83e5052a 0x119c23e841d02f6 0x141432c8657156a 0x2434512853707c6)) (q (w 0x81432e83e90c1a 0x20fc2e5417b8cbe 0xf961b883a2840b 0x15fa282c3cd14b5) (w 0xbec4ff46558f32 0x157a330c47d05ae 0x129425082bd0a1a 0x145c24d82c08ef3))) (q (q (w 0x151422d854d1432 0x1de41f1840e921b 0x1624337890d076e 0x165c329858f0cda) (w 0x14624c3c5930cd2 0x261c50c89bb89b6 0x77450685cb069a 0x1294250815b03a6)) (q (w 0x19b42cb8653121a 0x19bc2c986690b1e 0x143455549878b12 0x136c2ad49e5887e) (w 0x116c0ec8a0d0b5e 0x27964f284a1094e 0xb8c2d783290ab1 0x195c182843f0a1a)))) (q (q (q (w 0x145a512c3910cc6 0x12842a8845b1432 0x165c32989e5144a 0x164c334858f0cda) (w 0x296e4c385890cde 0x15742ad84591539 0x195c21e843f0b5e 0x136c28f4a898cc6)) (q (w 0x116c0ec8a19141a 0x2a1254ec4a1094e 0x16bc252855903a6 0x126c50c82c0950b) (w 0x10fc2d78a8508b6 0x261c52d8a85953a 0x163c33685970ca6 0x162433785930cd2))) (q (q (w 0x10fc2d782c0930f 0x157a52dc49f0a26 0x74c2d78a0d09b6 0x46452d84a312aa) (w 0x296e48686630cae 0xc8c555c10906cd 0x16bc160850f0abe 0x2434181849f087e)) (q (w 0x14740e98a18956b 0x243452d8ab50946 0x15744aa85ae956b 0x28641c98516956f) (w 0x2adc22c845b05c6 0x195c18081191512 0x19b42cb86530cc6 0x19bc2c986690b1e))))))) (q (q (q (q (q (q (w 0xb8a55bc9870b12 0x16bc1918559072e 0xc0c24c843f1512 0x1562544c6630cae) (w 0x74c2d78a0d09b6 0xb0255cc4a312aa 0x286428f8abb8aa6 0x2a2455c849d08b6)) (q (w 0x19644c38ab5156e 0x163c33685970ca6 0x162433785930cd2 0x27ac2ac49878cbe) (w 0x10fc24884970b5e 0x136c28b49eb8b02 0x74c0ec8a19141a 0x286455d8516956b))) (q (q (w 0x145255bcab508b6 0xf7a55dc5570232 0x19440708abd87d2 0x4642ae82910c1a) (w 0x194c2b086630cae 0x2afe2c4866f0b2e 0xb8c1b889fd0cb5 0x15741f183231482)) (q (w 0x2afc28e82610b5e 0x2aec26684d90cd6 0x27ac55a8ab70952 0x261c2c08667061a) (w 0x194c33686690cde 0x165c2c785930b12 0x197433186570cbe 0x38436549878cb2)))) (q (q (q (w 0x2ade1b883da93d7 0x5ea520c3711481 0x24343bc4987930e 0xca4250477993ca) (w 0x198451289e585c6 0x1de41c886630cae 0xc7454c4a2588fa 0x128421a843d05c6)) (q (w 0x289429b890d0cd6 0x195c3bc83910cce 0x194c2b285630cc6 0x19bc2c7866d0b2e) (w 0x164c334847d0b12 0x28961f4840e8ef3 0x13642ad82910c1a 0xd6c08c8a5b05c6))) (q (q (w 0xedc3bc834906ae 0x194c32e86630cae 0x19bc2c7866d0b2e 0x164c334847d0b12) (w 0x28644dd8a0c8ef3 0x243421f84a503a6 0x157a52dca85153a 0x2436486893f0b5e)) (q (w 0x156c28f82610b5d 0x882486c90d1512 0x196a542c7690152 0x193c0f58a850d96) (w 0x194411c825101c2 0x198c29b85190cd6 0x116c50c46cb87c6 0x1b2c5448ab90a3e))))) (q (q (q (q (w 0x24341f9838b0c1a 0xd5c1ad82e309b2 0x19bc23e877914b6 0x1624329866d0cd2) (w 0x195c2cb858f0b26 0x19740bd85630cc6 0x14720bdc65f130e 0x143425043f384c2)) (q (w 0x1de60c385588d97 0x138a486c35514d1 0x296e28b89878726 0x1052542c2150a2d) (w 0x2f40fe4a898ad2 0x217a54cc231046a 0x172a42fc5770ad2 0x15a42084a9d953e))) (q (q (w 0x15a40848a9c9573 0x26fc32f866902f6 0x46a4dfc65f0cde 0xeca54ec021011a) (w 0x14c43434abb85e2 0x2b061f3894c957f 0x1a32561c0e30c59 0xfa42094ac5848a)) (q (w 0x2b2620a867e958f 0x1e0a565c3c50c91 0x241c17883b30712 0x2b3e1e2883e959b) (w 0x23b2568c3e70cf9 0x39456148ed88d2 0xeec20084149587 0x166e292859a95a7)))) (q (q (q (w 0x253256ac1b90569 0x13bc51a4ad787d2 0x44006862c946b 0xd342e64ad98d06) (w 0x2b760e681a895b7 0x2b6256fc3e913c1 0xe2425d4ad9800e 0x73c0d54ae18726)) (q (w 0x2b960db89f095c7 0x6aa573c49f0359 0xe241bf4ae98386 0x1a24234868695d7) (w 0x258c0a681ae95db 0x6b444381ae95df 0x2bce0fa84c095e3 0x1a1257ac1750351))) (q (q (w 0x6b257bc68708e2 0x1bc1a24af9839e 0x281e1c48a0695f7 0x260a57ec31b0621) (w 0x1a0c56c4aff869a 0x2c060ab814c95b3 0x2c0e2e6834d0cfd 0x2b6a582c1850949)) (q (w 0x2b6e32787c700ba 0x190a1f2c4f107c9 0xd3c2e64b0781c2 0xc341ef4b098d12) (w 0x36c0ae802e9617 0x36e0b4844a805f 0x16e178805b0681 0x243e4878a87123d)))))) (q (q (q (q (q (w 0x16da543c4510895 0x2a741d94b0d848a 0x4fc4424b0f875e 0x4ac0e188409623) (w 0x2c563af848e9627 0x21fa58bc31b06cd 0x40c3594b1980de 0x8fc1594b1b8c3a)) (q (w 0x9f42be8567163b 0x2c8653283b2963f 0x47a591c0c50c7d 0x3143cb4b258116) (w 0x2ca643d871a964f 0x2bbc0a6812b02e9 0x8340fc4b2b95e2 0x2caa596c4c30976))) (q (q (w 0xd12597caef007a 0x2cc64928afd95fa 0xf5c599c2510221 0x1d9606c82dd0eca) (w 0x2cd625181830021 0x1c6c59bc41b0865 0x1d9417183930982 0x1c4c2ba8579066e)) (q (w 0xbb417281390d92 0x2ce63cb887f1196 0x44400881c100f5 0xc841eb82510496) (w 0x2ce41a1831105ba 0x8cc1d880d90032 0x38c04780910286 0xbb408d841d165e)))) (q (q (q (w 0x1b243898b3105e2 0x2c6407e879710fe 0xafc08840198e2e 0x145a59dc2571673) (w 0x1d7c59d8233108a 0x6c438c84431242 0x26c12480dc9243 0x44400683c90137)) (q (w 0x24843dd81cd0386 0x258c03c814d0056 0xd243d989250356 0x3944b2803f007a) (w 0x160c00c80030016 0x3f43cb887f0e26 0xf457840199632 0x3f400c8921835e))) (q (q (w 0x29d41d940199632 0xbc44838925068a 0x1c6428e8b1494eb 0x7140e682bf0886) (w 0x2d42bc85670222 0x24941d582ed0362 0x10447b80790692 0x2fc31f81af035a)) (q (w 0x21fc00c8b270f2e 0x276c4744b279632 0x6b40d88b270206 0x2d42fe857d0ace) (w 0x643cb80c70cfe 0x22144744b279632 0x2a42ba857d0206 0x31c33f80b50bfa))))) (q (q (q (q (w 0x2c9c09c80190f2e 0x14dc49b87de9677 0x7342c187190e2e 0x15f413a81630356) (w 0x17f458f86b31632 0x8940f5871b016a 0x4e42ba80a90ade 0x2cec30e80e1164e)) (q (w 0x31c33f869b0e06 0x2ca2112c7970032 0xa1438f85830a6e 0x2a42ba857d044a) (w 0x1e5c00c80c70cfe 0x2cec30e8b270272 0xbec17940198d36 0x24de1da83b1044b))) (q (q (w 0x6600c848110fd 0x6aa58cc1bd13e1 0x51c5784b1f88fe 0x47408d81ae964f) (w 0xb1c16489249653 0x1bc0628a749677 0x1ec5994a758902 0xc8406c895707ae)) (q (w 0xc44443823305ba 0xbb419b84811656 0x28b4125870e9657 0x73c0e0870b0022) (w 0x36447481110bf6 0x2bbc0d582330e5a 0xec41db8b2b12c6 0x23c04888cb076a)))) (q (q (q (w 0x159c01f863b01c6 0x1bc07e84810aea 0x1c1420086ef14ea 0x2cce43f801907fe) (w 0x1e439680d90221 0x120457781ab0466 0x28b41af870a8e5b 0x15d42b388e90222)) (q (w 0x38c599870711ee 0x3f404883b1076e 0x1004377887f00de 0x2cf600c83ff0bf6) (w 0x4241238b3506d5 0x29e43878445167a 0x50c0cc80d90eca 0x2cec24082370466))) (q (q (w 0x2441d8872d05da 0x18ec07e80e3011e 0x29d459988f7124a 0xffc38284010dde) (w 0x2cbc43f806f0032 0x3f43828a750902 0xffc377887f00de 0x2ce2396c0190802)) (q (w 0x145c1eb476581b2 0x4440e688590886 0x1c2a59ac0790eca 0xf3c1ab870f1256) (w 0x8cc4228b35079a 0x1c1c59d85830eca 0x394005834905da 0x29d44928aef12c6))))))))) (q (q (q (q (q (q (q (q (w 0xffc38284010dde 0x6ac03c81b10032 0x120407e872d007a 0x21fc0378b3311ee) (w 0x2cd60e681109257 0xe0c105885901ba 0x89c2c184b903fa 0x2bbc0d780e50016)) (q (w 0x12040d580790056 0x2ccc49282ed11ee 0xf44b1870514ea 0x21fc03780fd0e5a) (w 0xffc377892b0762 0x23a2495c0190802 0x8cc11c82bf056e 0x2bbc0d581b11256))) (q (q (w 0x159c07e872d007a 0x29d4240806f0afa 0xffc38284010dde 0x532396c87f0032) (w 0x120403781ad02a6 0xd0c0208aee9257 0x127c28a4b338902 0x9940f382131673)) (q (w 0x1e415f815904d2 0x15f42b389da84d3 0x31c33e80b50bf6 0x10041ff86ef0e5a) (w 0xf1446f4b3d8032 0x110c28e870f0486 0x23a40e281cd0e16 0xbb41d58269167a)))) (q (q (q (w 0x2bbc0b78041124a 0x2d42fd84811196 0x18ec59981b10cfa 0x29d439680c7017e) (w 0x1bc20086ef0e0a 0x9a600c83ff10fe 0x2a42ba857d1109 0x4e433e80b50bf6)) (q (w 0x9a40378481035a 0x1bbc39680c710fe 0x221600c840107fe 0x237e26185371121) (w 0x40c46f887b0e19 0x4b40fc888511d2 0x24941d6814d083a 0x1a6409c816f0082))) (q (q (w 0x9a40d681ab1256 0x120403785750afa 0x31c33e80a91676 0x29d439680bf0c76) (w 0xffc38284010dde 0x1c5a00cc87f0032 0xb94218426982d2 0x25e1bd80968e5b)) (q (w 0xbc448383890765 0x1c641af85da90f7 0x88a442c1b9036e 0x113a46fc5750afa) (w 0x9a434d4b3d8616 0x2cfe13c827084d3 0x8dc11a824703f9 0x17e405f85ea9683))))) (q (q (q (q (w 0x2d1617284329687 0x237a5a3c1690b51 0x15e459b48df827e 0x8ca59bc13f0aea) (w 0x52c096815303fa 0x2c841da4b4994e6 0x2d2433e8b3705ca 0x197425587091196)) (q (w 0x2d2e00c80f707fe 0x42438788a50bb1 0x1f7c25e88e9099a 0x9d432181e904fa) (w 0x5a42b7857d04ee 0x229600c83ff0cba 0x6e42ec810911d1 0x22944654b4d8376))) (q (q (w 0x11f4384841d0e16 0x1f7a452c0df0b02 0x37c384864310c6 0x186c00c83ff0cba) (w 0x22941ff869901ca 0x186c34c8b4b0e1a 0x1ffc072880707fe 0x244c3b948a581ee)) (q (w 0x5a406f856f0afa 0x3dc452869b0cbe 0x42435949138032 0x6432f874d0372) (w 0x244c2d4867e9697 0x197c2bc857d02d2 0x1c645a580190d36 0x244e4528717114a)))) (q (q (q (w 0x1c6c5a48b370cfd 0x2d3e00c865f01ee 0x134c5a8cb070fbd 0xb9438b841d169e) (w 0x11f44b283470f76 0x187434d88cb1226 0xfc452865f0e06 0x1f7440387ff01ca)) (q (w 0x2d42452c01901ee 0x107438d84c30a6e 0x6432f88cb166e 0x19fc38b861d0e06) (w 0xb9400c8773100e 0x1f7a489c0f7076a 0x1c3426185370c86 0x19f44678b37083a))) (q (q (w 0x244c1ff865d0c36 0x232c3b983b505ca 0x2334071808f0122 0x201c06f8019114a) (w 0xa1c2cd48a581ee 0xd542ec810911d2 0xffc2b383f111da 0x1a644f888e8919f)) (q (w 0x159c467861b0206 0x1c3a467c3ff169a 0x156c26284cd03de 0x40c07680ef11d2) (w 0xca41fc41ef87fe 0x39a489c55b0ab2 0x232c46787df03de 0x160423e87090e16)))))) (q (q (q (q (q (w 0x1f741c1865d159a 0x1400188070032 0xecc1db890710f6 0xffc07b88a505e2) (w 0x21dc4f88b1a83df 0x6432f8b4b0ace 0x1334586871c90ef 0xe0c2fe88e90ab6)) (q (w 0x3fc08180ed01de 0x6432f857d0ace 0x1a6c43b871f01ce 0x21ec002800301be) (w 0x1c6438b8581120e 0x201c3898acd08fa 0x7be0f788a501ee 0x197c38b8b070d35))) (q (q (w 0x220c38e48778032 0x1c0c43b861c9107 0x7bc07e48778e3e 0x169446f867e914b) (w 0x2a400c865f03de 0x1acc0818876919f 0x2d42fe88cf047e 0x3f40f785a50cfe)) (q (w 0x2134395487783de 0xd544768708919f 0xffc2b381090bb2 0x2d42fd89db11d2) (w 0xffc2b3857d169a 0xffc00c865d0e22 0x2c360f780fd10ee 0xbae16185a105d5)))) (q (q (q (w 0x19f22d0c1b913b5 0x2c3443b89db87fe 0x19fa43bc1ef0b4a 0x7bc2d289db93b6) (w 0x220c1ff8930961b 0x2a6c1c148838032 0x2d141d749318752 0x106c09f85750af2)) (q (w 0x10c14781709637 0x46419283270aba 0x1e0c18785810682 0x3c1d583c714f2) (w 0x1c344988b1a966f 0xfe42ad4b45890a 0x247c28c82d70576 0x2a6c0818537099a))) (q (q (w 0x2c6c38d4b4b8fba 0x2fc4988b4507fe 0x21dc58687dd090a 0x176c1ff85d89263) (w 0x2cdc5a589309637 0x12140f780191106 0x23a443b87dd016a 0x15f458680a90b42)) (q (w 0x17ea43bc8d10ace 0x1972441c5fd07fe 0x21dc498c65f07fe 0x1ffc05a80191106) (w 0x7bc07e80bf018a 0x2c36106855890ef 0x232a498c0191261 0xffc385487790ee))))) (q (q (q (q (w 0x6c40c84b378e32 0x1c6c1ff870c968b 0x5ac1ff870e9697 0xd143d4889a82d7) (w 0xd0a3d4c00f08fa 0x1eec171889b861e 0x3c23e87a905da 0x2d3609f84308f53)) (q (w 0x15d42bc82e51196 0x24c40f785a513b6 0x7ac59f4b4f886a 0x14e45a581690abe) (w 0xddc1c6838b11a2 0x2d3c1a283af0932 0x16944ed856f0afa 0x160c3d4893103de))) (q (q (w 0x31405f87ff08fa 0x1f7443b8b37114a 0x2d3e20d842e967f 0x5aa59fcb3f1199) (w 0x5ae11c82430a3a 0x2d4638783ff0e39 0x232a5a9c10311d1 0x5ac1118931027e)) (q (w 0x276c2ba857d167e 0x220c05481ef0b4a 0x24c20b5c8a5016a 0x2d4412180a911be) (w 0x1f742c187a9078e 0x16944ed80b51106 0x31405f87ff03de 0x2cdc23e88a502d6)))) (q (q (q (w 0x77a0b5c8cb10ee 0xbf41d941ef86be 0x5a41384243860a 0x5ae0b5887e8f53) (w 0xed41d8801f0449 0x2d2400e8a72844b 0x23a446485b68fff 0xdd4441857d0ace)) (q (w 0x5ac3e9893101f6 0x1dcc45a89da86eb 0x2c6c46580930376 0x15f44988b370fa6) (w 0x17c02780190af2 0xcf41da847d00d6 0x159e0b580fb10fe 0x160a43bc0930761))) (q (q (w 0x1f4c0b545678ace 0x167c5a983fa8fa7 0xec2441c9310a76 0x8d4049825107ae) (w 0x1ac07d80190ee6 0x41c3e9816b10fe 0x44406c83b0914b 0x1dcc11a88a50126)) (q (w 0x13c00c889f13b6 0x21fc035805f01f6 0x232c49887d302d6 0xde41c883b0916b) (w 0x201c52688b49193 0x3ec3e988c90fba 0x1ecc55348b582d6 0x22d43ef48c985ae))))))) (q (q (q (q (q (q (w 0x17c58d804f1106 0x21fc2b385811192 0x24c40b4816b01f6 0x7dc3b947df91a2) (w 0x6444f89db1107 0x21fc03580fb009e 0x22d6465893102d6 0x44415d8a870abd)) (q (w 0x15be06c856f0af2 0x2cdc0ac815f094d 0x15bc081837504de 0x29e41718b511166) (w 0x23443ee805f100e 0xcec45a85811192 0x24c1d880d903e2 0x6443f806b0ee6))) (q (q (w 0x276c11a85670fa6 0x13c49888cb113e 0x421bac16b01f6 0xf5c08882550092) (w 0x3641ba82dd114a 0x7c404280930762 0x227c4ed8773046a 0x17c07c804f0032)) (q (w 0x24c43ee87d300d6 0x159c2c088c91196 0xdd60b580fb10fe 0x24c3b9889f13b5) (w 0x22d429c8375076a 0x3ec02780190fbe 0x1f4c0b5887f00d6 0x24c40b488cb0ace)))) (q (q (q (w 0x85c053437591a2 0x29e26080950726 0x276a10bc89f1261 0x41c053821703ee) (w 0xec42cf88e90206 0xdd420d8b4b06f6 0x3ec07c804f02d2 0x2c6c49885c90fa6)) (q (w 0x232c0b5887f00be 0x2342053c8cd11a2 0x15d42bc84330836 0x7dc5a588cb0272) (w 0x1dcc04983b505ca 0x29c08d8019029e 0x3ec403806b00ca 0x1f1200cc16b10fe))) (q (q (w 0x32a053c0c3017a 0x3f20b5c0030016 0x4e40c84217814e 0x8c40618b2486eb) (w 0x172425e4433846a 0x280417e83448acf 0x22422b7c47d06b6 0x4b42bac12b02a2)) (q (w 0x8cc11880c30296 0x167e0f482708af3 0x1e5a3e9c35b1049 0xc441a340198032) (w 0x1f7618e83108f2f 0x20923efc2fd1049 0x106c257487f85f6 0x11f421e84a09123))))) (q (q (q (q (w 0x22962c38984913f 0x175245ac2e70665 0xd3c24748cb8696 0x1dac4048672919b) (w 0x20262c98a608ed7 0x27d2468cae1139d 0x11b44b648df89f2 0x15f42b88abc91d3)) (q (w 0x178c0e586bc9263 0x3400385ac92db 0x6fc00349858e52 0x6fc4ca49db838a) (w 0x5fc0ba4a01838a 0x34003862e950f 0x1c31d4aa78d3a 0xa9c3174abd801a))) (q (q (w 0xa9c33e4b1b8c5a 0xaac4e54b378d32 0x2cfe0a681a69397 0x1c08e811b0351) (w 0x104a5a5c137001a 0x2d461a5857d0ad2 0x28aa5a9c3e90cf9 0x28ae0d581a9006e)) (q (w 0x24c25aac37113c1 0x445a54b57861a 0x2d661c583829697 0x2d6e14383eb0b35) (w 0x18c25aec5690b35 0x1ad4003800d0022 0x11fc0e18a2a96bf 0x2c4e23f8b1296c3)))) (q (q (q (w 0x2d8e25e89f90f59 0x6a25b2c0690c61 0xaa43484b6788fe 0xc9443a4b698ca6) (w 0x1a425b5c4a3094e 0x95c5b6c673054e 0x2dc618686b096df 0x1aec35e84371229)) (q (w 0x15a42c0847f16c6 0x1adc29d82390aee 0x245608386bf0b92 0x2db25b1c41b12b5) (w 0x131c4484b73820e 0x15c40f481f70d7a 0x95c35f86b70aee 0x2cc11b810716e6))) (q (q (w 0x23c11b4b7596e6 0x2d960318b6496ef 0x6b40b780690239 0x2de60e18b6708fe) (w 0x414309890d0ba1 0x194c5bc86bb01fe 0x15f42b486910552 0x3645254b7b8d56)) (q (w 0x2dd45bd86b296fb 0x2dcc124825316be 0xfac50e4b73820e 0x1a4435880ff0c26) (w 0x15c411384c106da 0x131c35e84c50afa 0x17240838b6d020e 0x2d5c3564b7596e6)))))) (q (q (q (q (q (w 0x184c35986b11662 0xc07e80ff01be 0x81c48a80b100d2 0x1dac0a68267004a) (w 0x13ec5b98153020e 0x2dee0708b56922b 0x2dfe07f86130d66 0x1aba5c0c1070d22)) (q (w 0x3643598a4b0f16 0x41c11c85770ad2 0x74037814a8f17 0x2e0c4d780fc9707) (w 0x1e2c309836d07d6 0x15c45c086ad01fe 0x24540a980b30afa 0x1e2e0838b7516e6))) (q (q (w 0x1ac248ac3b90d5d 0x1afa3c5c1070f16 0x1e2e083878b16de 0x299a4d7c34d0825) (w 0x299e2be857b069a 0x1e2e083878b0d71 0x2dbe0ac81530351 0x2d523d2c34d0f49)) (q (w 0x192c5254b738ae2 0x1acc1f48b730d5e 0x3fc06c80df0c26 0x192e083857101fa) (w 0x192c0378b7f0d59 0xaa432980b30d72 0x1a4435e86b1020e 0x1e2c36085830a6e)))) (q (q (q (w 0x107425e464b820e 0x2dd61c5837e8f17 0x192e083864b16d9 0x1ac2469c8d309c1) (w 0x1ac25c0c6af0f4e 0xaa43ed86b916fe 0x192e08386910c96 0xfe42ab4b7f8f46)) (q (w 0x15f42b48a689707 0x2e1e22d8b12970b 0x1aa45c3876d0d45 0x15ec2b4834d170a) (w 0xa8434f86a70d3a 0x1e6e3cd80fc8edb 0x3fc308876d0d35 0x1a5407e805d0b9e))) (q (q (w 0x2dfc34e80110f36 0x95c124864b0542 0x1a407e476d84a6 0x1f143d2863e8f37) (w 0x18d42e180151006 0x1a4031805d11b2 0xa942be856901fa 0x1e963b682570c96)) (q (w 0x27642be856910a5 0x197c1a6857d0af6 0x4142e588d90cb2 0x2dfe1f4865c90a7) (w 0x1db412b80d910a5 0x3f43d2864b054a 0x1e9653385cc8edb 0x2b6c2be8569158d))))) (q (q (q (q (w 0x19f432582a3054a 0x1db407e80ff0c1e 0x1db433f864b0546 0x346068864b0546) (w 0x1db60ac8153034d 0x137a429c7910c95 0xd5437344df91a6 0xfa431448d3869a)) (q (w 0x2d5c34c4b8587ce 0x37c35086950c22 0x120407f869b1713 0x1a7c45885ce9717) (w 0x15ec2b486a70d46 0x70434d88b18542 0x2e2c0d581b10386 0x95c068864b0542))) (q (q (w 0x2e2e06880f910a6 0x1e8a5c6c45f0ab1 0x425c5c64b1716 0xfa45b94b8f8d3a) (w 0x2e465c78aa696e7 0x92432582a11716 0x2e425c5c85304a6 0xd3c20a4b938542)) (q (w 0x41434a83b90b9e 0x6b435184810d36 0x1a5c0a3806916f2 0x1400486a70f46) (w 0x5f4150857d0ad2 0x92412b82531726 0x2e4e5c5864b10a6 0x15a434d83b912e5)))) (q (q (q (w 0x95c34b86a70afa 0x1a64071861110a6 0x2e2c01e8b930c5e 0x192e32582a101a2) (w 0x2df24e6c0051399 0x192c4e688030122 0x214c0598b8b007a 0x216447b40d181a2)) (q (w 0x94442083d71656 0xbcc0d1819902a6 0x4cc17d80c7046e 0x29e20d1c1110306) (w 0x42403d826f06b2 0x4c409981810346 0x6644ab8153100e 0xbec063823705e6))) (q (q (w 0x68e3ab86ba8303 0x38c0bb818102e9 0x3e404883b50762 0x31c0688803011e) (w 0xd660e787648303 0x92c3538a2d0d46 0xa842f8869f171e 0x38c06885770ad2)) (q (w 0x23c11b83b702a6 0x192e06380910762 0x1aea1acc3590761 0x92c35f83590f72) (w 0x15a432586b716be 0x54c07182390aee 0x8dc04883b1076e 0xd6606382bf011e)))))))) (q (q (q (q (q (q (q (w 0xd64325c1c10221 0xbcc24081ab057e 0xec417d80e301a2 0x6044018091076a) (w 0x232c20a4181818e 0xd662be8569107e 0x1d9632f82a90d35 0x1964333cb570ccd)) (q (w 0x20fa429c65d0c1a 0x6043b948cb8afa 0x6060638803011e 0x28b630889730d31) (w 0x1dca0c0c0f90301 0x16043c54b2b818e 0x2e2e2b88ade96fb 0x37c30986b10d66))) (q (q (w 0x24dc1b6818101ca 0x2e2c3084b8f818e 0xdb407280df0d36 0xa8434c80c7126e) (w 0x4425c7c181171e 0x12044b28a2b00f2 0x201c0688b2b171e 0x604072803d0016)) (q (w 0x1dca5c7c227018e 0xb8442c800d16c2 0x6aa5c9c03d0016 0xecc0a582f30902) (w 0xe241eb4b958f66 0x185a5cac7b3172a 0x189c30f8623131e 0x1c2c4c78706972f)))) (q (q (q (w 0x2e5c5c5870f0dba 0x2df426287e1131f 0x15dc2b481ab16c2 0x2e2c30647e181be) (w 0x1d945c482a90cba 0x340c684510fc2 0xd041c183d705b6 0x8e41db83a70712)) (q (w 0x39400580df100e 0x2e541b682270062 0xdc01e803f02a6 0xf725ccc0d1018e) (w 0x17a25cdc57d0ae2 0x17ea2f4c627078a 0x2e2c5cec70f078a 0xd3c5134b9f8bd2))) (q (q (w 0x2e7c36f85db0ebe 0x63422887e10ec6 0xb6416d8383001a 0x6ac47b847f05e6) (w 0x2e545cc83b31656 0x34411c856906da 0xf400580df100e 0x54c01880e5007e)) (q (w 0xafc1238251044e 0xdc5c782bb0212 0x24da3f0c0c70302 0x1dcc513c0c711ee) (w 0xed417d83d71726 0x91c08487e10762 0x54c1138b8f04a2 0x60401f880701a2))))) (q (q (q (q (w 0xaa442947e1818e 0x214e3b280df1712 0x214a595c7a316d1 0x25ca429c18101ca) (w 0x184434c86a7078a 0x3442be85690be2 0x19bc1a48a6896d3 0x19a423e845b12ca)) (q (w 0x6341f483c5082e 0x197430685ed0b96 0x2da41548a0d0cda 0x42415d876510a6) (w 0x2cac128824d057e 0xf4068857d0ad2 0x81c0c0803101ca 0x105e06387e1046e))) (q (q (w 0x192e15f864b16bd 0x61c2ac8b5b0d51 0x2a9c35086a3030a 0x192c15086110d32) (w 0x11fc2408937096e 0x1db40d781a70b02 0x8dc5398207082e 0xdc01e80e50fc2)) (q (w 0x3442b481810016 0x299c3504181818e 0x173c34a804f0d36 0x1694037869900ba) (w 0x90c22244178302 0x1d961a783328c97 0x1f862be856912f1 0x15f42bd834d13b1)))) (q (q (q (w 0x1ed438c4853818e 0x1acc12884a70e3a 0x15ec2bb88530e2a 0x8dc09c83b305ca) (w 0x214e06383b10126 0x129c37587570dcd 0x17dc37187d704a2 0x34411c88530d5a)) (q (w 0x3845c548538b4a 0x176408185c716b7 0x90c42985d10bb6 0x6940cd82f313fa) (w 0x10841b68093046e 0x1740c783b10766 0x1694031880300de 0x1762429c2a1018e))) (q (q (w 0x171c49b836d16b6 0x1742e885db0206 0xa8406385a500de 0x17ea4fec181082e) (w 0x1c3c38587070eae 0x11444c78b9701c2 0x129c0258011031a 0x8e408182470576)) (q (w 0x213c35d4b6981a2 0x17cc35b86bf0eae 0x1d9c16b82db16d2 0x34411c83d70c96) (w 0x54c1bc836d0542 0x16941128093046e 0x202435d4b69818e 0x1ad43568b5f12ba)))))) (q (q (q (q (q (w 0x2da4128824b0a26 0x54c0d081a50336 0x8941bc8093046e 0x17406388070afa) (w 0xa842d2806300de 0x114442d4b69876e 0x12c253818d0e32 0x8dc16b81a1034a)) (q (w 0xde404983d70ece 0x15ec2b482250c96 0x4412886df01a2 0x216e1268713048e) (w 0x2e2616e83670949 0x40c15f82bb10b5 0x214c4fe8b690d66 0x18c401806f00ba))) (q (q (w 0xa8406381810b4a 0x2d6c32f4417882e 0x214e154865d0c1a 0x1a9c34d83c50fc1) (w 0x216e2f886950b9e 0x24c08f806510a6 0x201c1d8877306da 0xdb442949fd818e)) (q (w 0x172c3f0865890a7 0x19a25adc2a90cbe 0xcec19e84a70eae 0x192c3328093076a) (w 0x197c5ad88d90ee6 0x8e4154866d0bda 0x93412880c701a2 0x24c19d83b48ccb)))) (q (q (q (w 0x19423e8803094e 0x299c34c48d9818e 0x1a8c46c86950d42 0x1dcc325869f0eae) (w 0x1a9c2e7804f018e 0x2d6e41f86a291b3 0x19942f888d90d35 0xafc08489fd076e)) (q (w 0x2cac0818251049a 0x8e40c085a5082e 0x81c11b418181a2 0x344595826f028e) (w 0x19964bc8694882f 0x2c3c1c4895d08fa 0x15f42b4802511e2 0xf1434e8003100e))) (q (q (w 0x23662f886a70d36 0x1a54350805114cd 0x25e625c8a170d32 0x25e448387e10d29) (w 0x8dc5a08b790ca2 0xf143ab86a311b2 0x424553869b0b9e 0x192c20b8247057e)) (q (w 0x1406388070472 0x1a7c35380d10be2 0x5d40d348d98302 0x5640a98b2b00d2) (w 0x25e6001812b049a 0x1a44fec0e701f9 0x2da600280031683 0x214c4838aff0cb1))))) (q (q (q (q (w 0x19b42f685cb078a 0x4241548b690cbe 0x3442b488d90206 0x6040638979082e) (w 0x23663ab86a290a7 0x1a9c5b4c69f0d36 0xf2c0174b8f8be2 0x1e12017c3b3004e)) (q (w 0xc4c099818306d2 0x107424088f302ea 0x69c0d6858108fe 0x23cc18987849727) (w 0x61c5788581083a 0x2e4c0f383690266 0x2a9c1508b5e83cf 0x3ac17781e686d3))) (q (q (w 0x201c088802f01de 0x3ae03480fd0006 0x79e1d885110975 0x29d4073810101d5) (w 0x3f41b4813316f2 0x2cac0a3806914e6 0x25e442982510496 0x201c0c08003000a)) (q (w 0x2db2075c0d1018e 0x2b442cd41818f22 0x1a3c33f860f050a 0x15a415386890d0e) (w 0x1a40318b1a85df 0x40c01e80e6883b 0x3f415f81a70f0b 0x214e075841d0302)))) (q (q (q (w 0x23ce55382a715b1 0x5bc58d80c510a5 0x107447981bf034e 0x3ac0c0825b04c2) (w 0x25e6240893690a7 0x1407e8af10122 0x19fa568c0bf0016 0x1e9634386790f4a)) (q (w 0x1a6c3508a670b9d 0x1e963d282a70d2a 0x2db634d83e90c21 0x13c03787a5166d) (w 0x3ac0c0810915a2 0xa9c34e47a590a6 0x1f82429c01115b2 0xf72568c3b1076e))) (q (q (w 0xdb459b80e107d2 0x40c307867f15a2 0x2fc0c0857d0ae2 0x1742e682a70f8e) (w 0xa9c0c78005167e 0x29e45c682ee8f8f 0xecc08182bb0a22 0x84012858108fe)) (q (w 0x1f1c20e8b3f0356 0x6fc33b86830f4a 0x96c13082a715b2 0x27f2177c0eb0302) (w 0x532568c11d0042 0x40c5688b8d800a 0x2b64177816f0342 0x96c13082a70cee))))))) (q (q (q (q (q (q (w 0xbbe3d280eb0302 0x20fa568c16f15a1 0x2d8435183b3076e 0x942e7857d01fa) (w 0x2e344798ad1167e 0x98412d81090d36 0xafc3d286930206 0x8417780eb0302)) (q (w 0x2e344798ad1167e 0x1a4c3d2825b04c2 0x3ac0c082bf0206 0x2b1c59b47a585de) (w 0x1e940378695069a 0x42430885cf0d36 0x6042be85690206 0x19c2177c0eb05de))) (q (q (w 0xbbc4e587ef0552 0x25cc59b42ef81d6 0xf14081860f0ad2 0xbbc34681810cfe) (w 0x3ac15380d10bde 0x1bc33247a58afa 0xf144e5857d0ad2 0x53400181748ccb)) (q (w 0x19940d64ac782a6 0x3442f8826d158e 0x199633889cb0d4e 0x199242dc06f10b5) (w 0x19963d282ef01d6 0x272c332885b0355 0xbbc03980eb0ce2 0x2d6a332c0d10f4a)))) (q (q (q (w 0x6042be8665039a 0xf1407586711396 0x1e942f882ef0d4e 0x19963d2869b01a2) (w 0x24da42dc03d02e9 0x11fc5b44ac786f6 0x3442f882390cca 0x19c44e582ef0d4e)) (q (w 0x173a177c0eb0f4a 0x6043d282ef0212 0x18c00a42ef81d6 0x25ca332c06900ba) (w 0x1e6a3d2c57d0ad2 0x31c401479b818a 0x2da60a3823695a3 0x28325c6c0050295))) (q (q (w 0x200a5c9cb5f054a 0x2e56063805300b2 0xb641c482f30765 0x3d40884b978706) (w 0x2e7e00f80fc9733 0x196430686670cbd 0x2c944eb46678cba 0x2e7e0628b9e9743)) (q (w 0x2e8e32e82ab0cf9 0x2e9632f82ab0cfd 0x1c425d3c3f112e9 0x2ea65c2861b07e2) (w 0x1bac3138b570e79 0x235e46b86e89757 0x2eb62bb85690a11 0x196a42fc3c510bd))))) (q (q (q (q (w 0x15625d7c67b0556 0x1441994bb1899a 0x2ae62be8ab89767 0x34415585ed0776) (w 0x2ed61778baf174a 0x2ed45d1c3e91745 0x2e9408182ab0c1a 0x2e8c2084bb58ed6)) (q (w 0xeec2b481030c1e 0x1dac5d28bb50bde 0x3441778baf0afa 0x172c15585cc9747) (w 0x2ed62408b30975f 0x156c2ac832908c5 0x2ee60e28136976f 0x1c6222ac35508a9))) (q (q (w 0x2d5e31186e716ae 0x215a5c0c57d1701 0x15a44ba48579752 0x10642254ba98afa) (w 0x15f42b48ba69777 0x6c01081ac977b 0x293419183f8977f 0xc144db4bc1872e)) (q (w 0x26e25e1c5170a32 0x2f0c271839305b2 0x123e237848e9373 0x8c25e2c2dd06cd) (w 0xe40ba4bc78332 0x4ac5b78bc9835a 0x15725e5c15902a6 0x28725e0c5591782)))) (q (q (q (w 0x11142544a1d8a6a 0x2f3e00c894c979b 0x145a5e8c5970565 0x2f4e26d855f041e) (w 0x27d6278837113e9 0x2c921b1c36305c5 0x8c411a806700da 0x13bc2164bd5835a)) (q (w 0x295400282f297af 0x645604bd98706 0x2f6e149855a9583 0x129a5eeca7915d5) (w 0x4c414e4bdf88fa 0xc744ff429b8536 0xa762c082f5104a 0x207438f858f0e95))) (q (q (w 0x24e43e786b297c3 0x293414a855e8f9f 0x205629b881497c7 0x2c6c5f2c2510461) (w 0x4dc08f811b06d2 0x2f9e23e84429637 0x2fa635383bd0be1 0x6c40e688af0d11)) (q (w 0x22be08485cd0cfe 0x16c420d8b7b0101 0x120416786790d0e 0xb8c3458583062a) (w 0x2a6c26685490d0a 0x2b6414f843f0882 0x19dc34185770ae2 0xaa432786810cea)))))) (q (q (q (q (w 0x85428e84c50c1e 0xa9c33d82ef0a32 0xc0128b0e8103 0x1f1c20e8b3f034e) (w 0xb04040812b02fe 0xbbc28e8435115e 0xeec1e183bf0cf6 0x15a41db81030cfe)) (q (w 0x19dc15086730af6 0x20615382a90c9e 0x20434683c50cfd 0x1472040c2a70bde) (w 0x46c21942cf84a2 0xee41de85fc877f 0x181c1dd871c877b 0xf142fc43bd877a))) (q (q (w 0x2e0435c43c38de2 0x16c604981fc883b 0x10c233ac20d096e 0x127c58f47c785ce) (w 0x1ab2457c3030886 0x2d3c35e4b0f924a 0x15ec2bb85370d72 0xeec3594b1f8542)) (q (w 0x2cfe15085f30d5e 0x146435f83c50d65 0x3ac1d882330cea 0xedc2f98b3f018e) (w 0x28aa59fc0810542 0x1e1616580910f0a 0x2d3e1de83c30dfd 0x23c1198b8184a2)))) (q (q (w 0x6ac1d8803d01ce 0xedc08180f901ee 0xfa450e47858f0a 0x15f4313871d17d7) (w 0x216447b82f297db 0xecc25c838305b2 0xef45f683c30762 0x39c422803f13ba)) (q (w 0x8cc2c18147011e 0xedc08180f7046a 0x2043c282bf039a 0x2d3a5f7c073167e) (w 0x160c047884513ba 0xedc07b82330762 0xafc5f7836d17e3 0x2fbe59f80810f0a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14351864145614343323654),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,95),(23,5050852365374812762992500056113287),(36,9334975834338937225364),(45,7933036814230610911367),(64,819738701038346299),(75,601703845423247139973876596883),(77,65289853396423623583121544),(83,963870935705796694),(104,12416393279),(109,36876296268389996135145519),(117,118209916624959),(137,531485236149411875),(138,2170465435547780508135207559380998),(139,282280554205729115229634494482),(140,1026942225639678146),(141,873790146729820294),(142,873792345753075846),(143,873796743799586950),(144,124804368777350),(145,14905419600110310195234),(146,873791246241448070),(147,873793445264703622),(148,873797843311214726),(155,107214464712872),(164,100067236446375),(165,95668787273862),(166,100066833784966),(167,100067236438150),(178,4353868498943659786262),(181,963870386017198219),(184,11678351531),(185,95669055742090),(186,11544125578),(187,11678343306),(189,95663820357678),(192,12886392895),(209,594269251760900024081905549337),(241,1080969475564880016),(242,6973661989615506342030),(243,619045284241096699665909751958),(247,596750272947444991838423187624),(252,100067639189650),(253,133053122248883),(254,133052988022930),(255,133053122240658),(257,6789226073525710930054),(258,52593586324489687966351406),(267,7896030706951422820438),(274,968389382431228047),(289,128107534688406),(308,6442836011),(310,1116994424628682904),(320,563016481123033141),(333,138551351550108),(334,621512700768937932344320868486),(354,1949819),(359,1121523865061171383),(373,247614002861602096447494873094),(375,14429921343),(377,113263121064070),(378,71938982410396519087276226),(379,977398781045178520),(392,13691871370),(393,13826089098),(396,534854176828931903333271257224),(407,3948026620171965292614),(424,8892357580805304344770),(428,7600707138843593867327),(430,8412670175645416308881),(433,72846193301957052991029393),(436,7084360466806669983807),(442,6161707950666083065898),(446,133055269994707),(447,117661972979858),(448,1089988771796639890),(449,133055135768722),(450,133055269986450),(451,972895731106373779),(463,35667554853156912508887110),(478,136349643120727),(479,7158165463545855164550),(480,8744783628215627874498),(481,963853891261898838),(486,8412692696941886718105),(498,4243174525351855054870),(505,1121523865061171369),(509,16913244316),(510,1126033512673812693),(518,38690238350587407987572816),(523,614076294751009676923738579007),(526,64684615363021712700997695),(528,1094493471136735379),(537,873799495061913738),(545,131957033337000),(546,136355079848104),(554,38690238422646651494293521),(555,13429788193594314162220),(560,138554573168812),(561,131957301805228),(562,1135037413527888044),(580,1103448436743397464),(583,4722875446807511826479),(598,833236304170303548),(612,1130536013192077488),(613,130306155094188),(617,1139544311555875029),(623,75567014414489848808702132),(624,1117027414004367540),(625,1135041812513849524),(626,136355885326525),(642,8412683683694915371161),(691,137455330025650),(695,9298244494472955633806),(698,76169447907695388718850204),(700,76169447907697038590328988),(716,8781614063219014484102),(717,4722929494952654897212),(718,15089887040847405711394),(719,6604483851631446155306),(720,38689795484596856280178713),(721,1139547611231617208),(722,118209782169742),(723,14942313105852063088706),(724,33249260347934903160397866),(725,80273610948710),(726,1089951383434608754),(727,9334921799940642766894),(728,133055068405939),(729,1080944184179867760),(731,4722875425365827190831),(733,702641815480746012),(734,8412710712439840768194),(735,1080949679992873053),(736,38690238436167345779466269),(737,1116972981198831736),(740,227),(745,562985691509096496),(756,9150287705671201398812),(757,684627416971264024),(773,80273610948714),(778,544971292731129894),(789,783706608773414958),(790,819735405792378934),(791,80273610948666),(792,864771402066083904),(793,136355079839911),(794,927821796849270862),(796,963869287847886934),(797,80273610948698),(799,80273610948704),(801,4612167936026263920666),(802,58034859457024725688836176),(803,7896143326083057836171),(804,68725987041368),(805,1117020815122301078),(806,1135006073687965820),(810,74961296599098386415337534),(816,1085486821168242889),(818,96217066496016),(819,7600842270469632933914),(826,16443400371),(867,1134987379708313724),(869,75264672261105151725215952),(918,7342335626572550955046),(934,783705507583754289),(935,864786795631353905),(936,35893516906349038996672578884435828810),(937,13825351791),(938,1071970524325290126),(939,4464621029226963206169),(940,16107552879),(941,4722659250934043238417),(942,292188609947429303470743019567),(943,136347026006112),(944,136349643227225),(945,1117024659184681049),(946,34156213111191290666688526),(947,1117012018828288152),(948,8412710711340798976150),(949,105565331505215),(950,833262149740863630),(951,38689980154717171209453627),(952,1080943082252017745),(953,824256600021844102),(954,38690127764709004070862910),(955,38690127778219802952974398),(956,9335178535356912246957),(957,6161744005855139651682),(958,100615380738099),(959,8781623074816718921863),(960,1026940026280878283),(961,589328375478400849638631948430),(962,589317796122938477439446351961),(963,68916594069877852527411339),(964,8855139778499468304443),(965,1126034063570256050),(966,4722875442960160981009),(967,123),(968,12214345791),(969,14362288247),(970,16107036779),(971,8781582536372087013514),(972,16644751479),(973,118209245298823),(974,136353804632183),(975,16644489335),(976,33249407921889691860066318),(977,11677474879),(978,436899197540098077),(979,32342566127358913182040143),(980,36876185380734129878220847),(981,8412710709141305884866),(982,1135043461982617785),(983,34156212980577554080808998),(984,109962371203209),(985,118211527385238),(986,36574359983911165934223398),(987,4464621031426389229606),(988,38690090871220856651710520),(989,8892357580805304279174),(990,101717040849042),(991,1139548161054187691),(992,4722929468561355661368),(993,1121523864993988761),(994,963850593868234838),(995,35667370430758768689668134),(996,9297816617319285096494),(997,576496490458341424),(998,12885958714),(999,16913006721),(1000,12885958746),(1001,8892294528761119432838),(1002,657604169670852686),(1003,78621524475950),(1004,16778911919),(1005,1076465869292830766),(1006,14832722058),(1007,128107467563142),(1008,436897547668676625),(1009,139105000005852),(1010,1117005969500332110),(1011,8781442908839042203787),(1012,9150548936445525671993),(1013,1121530462063755417),(1014,9187573042176412975271),(1015,1121498023718281262),(1016,8781587041617827709063),(1017,136353804116064),(1018,137455262802098),(1019,9298028306845622304814),(1020,1071970522580246698),(1021,4722929499351238279228),(1022,139105000005820),(1023,8929048386074810925199),(1024,864771402401169472),(1025,7932924192900087103622),(1026,96217603424395),(1027,14430003350),(1028,508960090515767375),(1029,113811198787734),(1030,1117025761380720704),(1031,136351656632416),(1032,1085473625686343855),(1033,2048111),(1034,1139547611231699122),(1035,9298028305192797995054),(1036,1139547611231748312),(1037,136352327802993),(1038,16644055165),(1039,16644055153),(1040,16644571265),(1041,136351656714294),(1042,117661167575174),(1043,101716839293074),(1044,1134992872366907451),(1045,85768752603197),(1046,1089956879381569597),(1047,117661569507414),(1048,63228831621216),(1049,116560246309013),(1050,16644055142),(1051,137455262802130),(1052,596759038582136550415133966470),(1053,100616656593031),(1054,972895731307430035),(1055,508960090515767313),(1056,74962293218737005824180392),(1057,16107036775),(1058,138005152424082),(1059,8781519474430888452238),(1060,133055269232743),(1061,16644964481),(1062,16711983288),(1063,1085498366644265136),(1064,72544330804451768110547086),(1065,6715425585332478959679),(1066,11677851744),(1067,16912711773),(1068,131955691233424),(1069,11544125595),(1070,35666521691354353029660697),(1071,37783396492990287110930457),(1072,562985691710423069),(1073,16980533486),(1074,36876480528639309231087642),(1075,1085498367650144305),(1076,76171219038323593962684585),(1077,85772309971079),(1078,7084382987553988771984),(1079,101717040808103),(1080,36876591452328370553446455),(1081,6530642832140206948366),(1082,138554371571884),(1083,972895729025728659),(1084,38690238463185095320100893),(1085,968391031765778567),(1086,33249407921889691792883726),(1087,119311374540934),(1088,9039481125597648617532),(1089,8965941874222230036614),(1090,7711671320714378879023),(1091,11879669898),(1092,5030567478077582940749641472786492),(1093,797207507151339576),(1094,1116976274834137143),(1095,475405851566330863492138532906),(1096,36876591452328371157786674),(1097,623994624701735413707848360092),(1098,9298244486775031799964),(1099,1116988373153439787),(1100,38690238463189493702164509),(1101,8781587041621451587723),(1102,36876480528638759206731802),(1103,9187564045973885411529),(1104,38690238463189493366611997),(1105,4722911454162846146608),(1106,37783285803525794504884283),(1107,35667111987164711735410735),(1108,1071952928111419431),(1109,4722659250934244638749),(1110,35667554709024130099240998),(1111,8597124086889448800398),(1112,74962255901834066434449456),(1113,1117027414004408500),(1114,33249260492067685570043918),(1115,5571448169104933314598),(1116,1139548159443697781),(1117,1139548160517701813),(1118,1071960626908471438),(1119,1071952929991499918),(1120,8744306190573187645514),(1121,7785075503138874343474),(1122,1117010361103884343),(1123,869298094457880745),(1124,1071974922707345558),(1125,508960090112909329),(1126,38689795687281930866655249),(1127,15369437304),(1128,9224471048769685364950),(1129,1080977166776803345),(1130,35666521691354353029759001),(1131,9298248997517256466510),(1132,72540013752867680019742745),(1133,1080959577744744497),(1134,1080943079768596527),(1135,3579091736498885025817),(1136,9298023766407791861824),(1137,9150449786876590481433),(1138,91819556847751),(1139,113810661916807),(1140,508966138500882511),(1141,972895730905194646),(1142,4722929494952654798896),(1143,7084252354570109820987),(1144,118211594215559),(1145,6715425585332478951487),(1146,4612217503663067455550),(1147,114363102478511),(1148,936862535503896711),(1149,8892402618450711232713),(1150,8781442908837834244235),(1151,118761685573767),(1152,74962293218737005824442568),(1153,864795044385005724),(1154,4612109407376003186762),(1155,968389382498336903),(1156,9150449853405299318936),(1157,864749956622573611),(1158,38690238422646651493785617),(1159,623997044361407790160098787528),(1160,864795044317855900),(1161,9335178535358522949788),(1162,7896071221203106996288),(1163,33248374904215516744073233),(1164,35667370430758769427669039),(1165,38690090848701209583083568),(1166,7084382990303103352984),(1167,9187577558973133029576),(1168,1071952929722949774),(1169,9335178535360469106861),(1170,113813011087535),(1171,9039481123398356762680),(1172,623994322949643622496663617596),(1173,7637785312514188632198),(1174,9039481125597648486460),(1175,1139548160517677269),(1176,3579078218551902052378),(1177,963856087936098331),(1178,38690238463185095252992029),(1179,968389382431228038),(1180,138551351058529),(1181,576496490391142429),(1182,828762947153215635),(1183,136905573990569),(1184,118211594494102),(1185,131949650640955),(1186,131949650641003),(1187,38690127778220902934364222),(1188,828762948898046099),(1189,37783433399996382519738430),(1190,436900847076180033),(1191,95668787273865),(1192,544971293200973880),(1193,36876591438814822623879230),(1194,8892402629997260972201),(1195,109413823348873),(1196,76171219038349435975999696),(1197,36876296263881448235851818),(1198,4888650044064862643525923624059053),(1199,824256598411174023),(1200,1139544862452711644),(1201,932341341543014542),(1202,1071971074416271499),(1203,38690127764698557099524143),(1204,38690127778218153685532734),(1205,1071971074416623761),(1206,8929021365024385925136),(1207,5571448186699267104838),(1208,33249039131134402605752334),(1209,4722803383716654284829),(1210,4722911471757179977753),(1211,4722929486155689451608),(1212,8818512056613516525702),(1213,97318457368710),(1214,35667112131297494145032214),(1215,38690238463189494440665179),(1216,4722929486155689426973),(1217,576514084523606095),(1218,8929034874177625145458),(1219,1135041812513890484),(1220,113809789468811),(1221,941322697374941276),(1222,9187577559523492823249),(1223,5030631855189906828417361349435418),(1224,38690238445171796456726590),(1225,1121530463808585897),(1226,68915929865480813025755282),(1227,7969961829224957935810),(1228,1071971074416656519),(1229,596759038582037466825352413328),(1230,1085473625686343849),(1231,109413756493959),(1232,828762948696916136),(1233,343046003006897066381027820848567604052162),(1234,34760417766588171598618703),(1235,824256049930616982),(1236,950360688727310483),(1237,9224493566767821938869),(1238,8781587041620982030471),(1239,4722803383716721319953),(1240,4722929486155488100432),(1241,1139547611231781084),(1242,623997044324460250020454170818),(1243,1080992018976014503),(1244,623997044361407790157951041703),(1245,1139547609419415733),(1246,74961333870937287085834423),(1247,9298239983174732726318),(1248,4722911454162846187545),(1249,977351494393905244),(1250,596759038729476269637852971100),(1251,35667259750294327170621519),(1252,3468402267055859392541),(1253,11677458487),(1254,85222419939463),(1255,9224471048769685340372),(1256,995365892903387216),(1257,1049444828667314345),(1258,1085498367919128681),(1259,62266099870727869073277062),(1260,534855082416361340200658010191),(1261,8412584591307564245127),(1262,1121530462130938039),(1263,576529478290464856),(1264,4501442453732627988506),(1265,576529476142719032),(1266,4888650044064862661540323073261762),(1267,36876185524866912287866959),(1268,8892402621749313249456),(1269,4243165518152532975645),(1270,828762948696940718),(1271,116010759078035),(1272,576529476142719024),(1273,36876185524866361928048666),(1274,34760196405659287016628249),(1275,626472622171621151705392586952),(1276,1126033512673747122),(1277,38689980141206372327481406),(1278,702644015040938122),(1279,1071971074416672966),(1280,564559297937638673671957897362),(1281,1071971074416656523),(1282,9335178535360402260172),(1283,119311374639255),(1284,38690127728674708889518135),(1285,1126033504149856307),(1286,810743601982406702),(1287,1126034063569346611),(1288,133603012305043),(1289,1121529910831538323),(1290,38689980154724318236360763),(1291,16779190479),(1292,9187347845151943131182),(1293,4888650036809388863586282358145084),(1294,3468402267056396263453),(1295,8781614063769106317451),(1296,71938982410396519154385035),(1297,71938982410396519221493954),(1298,3579091738698311139357),(1299,64987511373657061601960070),(1300,38690127764709003466760254),(1301,71938244396500788295458962),(1302,5755960665082306428986),(1303,36876480744838482845556810),(1304,833236304170303536),(1305,4381495706021261461097490666356870),(1306,38689869474257676955795515),(1307,9187564044322335940742),(1308,131957033337009),(1309,5132068675008003042503825859084482),(1310,4722659250934244573213),(1311,1089987672217673902),(1312,4243174525901812195402),(1313,968389378673074311),(1314,3579091739248066945041),(1315,63775338472162517446254671),(1316,302092130261716851470801526863),(1317,118761685926041),(1318,9335079443521531822237),(1319,7785075489943191248970),(1320,13466573562360965169186),(1321,534855081235517508008307933255),(1322,1089989871509602502),(1323,1085498367919333575),(1324,1085498367919333552),(1325,76171514204269013099806900),(1326,1071971074416681099),(1327,9335178534809706602674),(1328,4722875442960160981071),(1329,1094493471136465043),(1330,133055471313042),(1331,32342344752912631104413710),(1332,4722929486155689361437),(1333,4722875442960161013839),(1334,972895730502123655),(1335,1121502422705299632),(1336,9335178535360469369037),(1337,1089971726278901906),(1338,1026938926433427591),(1339,75264524651118265860980930),(1340,9187505488733838868674),(1341,9187505488733100589209),(1342,1139547610493149365),(1343,1121529912375042229),(1344,1121523865061089449),(1345,1121523865061040297),(1346,1121523863249158325),(1347,12684976266),(1348,436900846807679039),(1349,9039931532844889342146),(1350,71939093117883109200183490),(1351,626473226745202416263586521282),(1352,8892402627796627038377),(1353,9335178535360200933549),(1354,139104530342095),(1355,35667554925223303713710150),(1356,1089972277175812262),(1357,9335174029560946294997),(1358,950366185211486346),(1359,4722875442960161013777),(1360,38689980177242316977455166),(1361,1089989871509561545),(1362,8781587041621250498699),(1363,810742502202163258),(1364,121509726724252),(1365,941365585509941441),(1366,5050924164386044802047296578371692),(1367,103916064104594),(1368,101167352135833),(1369,138554640031945),(1370,626472924403049014521387925550),(1371,36876480672772091640733770),(1372,53332488683583),(1373,972895730904776839),(1374,8412526040113757700186),(1375,100063813263414),(1376,563003285842886721),(1377,819741454247182390),(1378,9150404751430072582169),(1379,8966086007002491936902),(1380,6715191355265532952630),(1381,563016480385097753),(1382,589328375404591348195609657479),(1383,4464621025928226742289),(1384,968374534997622918),(1385,576514084456497177),(1386,4722875425365827223599),(1387,3579091738698311016477),(1388,819754099772031030),(1389,6715258910908740976686),(1390,8892402606353935581350),(1391,4501442453182267760666),(1392,1126033512673779925),(1393,8892402596457995182222),(1394,4722929468561154236433),(1395,72846562331414117410455694),(1396,8892402596458196713614),(1397,119311374639250),(1398,131953610055734),(1399,71938724038868302507917446),(1400,1071952929722843274),(1401,9003105606938620502163),(1402,8781442908838975291530),(1403,12214722614),(1404,8892402596457726746766),(1405,1071971074416623791),(1406,8781582535822331199626),(1407,576514084523597841),(1408,128105319817350),(1409,819734302455095350),(1410,8892402629995650326701),(1411,4612167953619255418909),(1412,8855256889683039871030),(1413,36876185524866912287842330),(1414,9335178530958865768627),(1415,7453376424069739167808),(1416,292184981509560804576304766998),(1417,9150670557827808223405),(1418,74958123691557115952496688),(1419,941365585442832528),(1420,4722929494949836054545),(1421,616548547572438681579720589375),(1422,4722659250934311739417),(1423,626473527057601392374461194278),(1424,8929192521607073153170),(1425,968356942811578464),(1426,873796744135131270),(1427,8781474434034353389703),(1428,71938244391981243870298246),(1429,12886327359),(1430,9224466535823135129746),(1431,71938724038868301501284486),(1432,8781582533072008626314),(1433,62871780391758581818548358),(1434,8892127876879786115216),(1435,12214550591),(1436,9187577559522083479729),(1437,13893132463),(1438,7489927593560938135594),(1439,864774697312051259),(1440,6457063069813383970951),(1441,5608490317826732245016),(1442,6530642832140206948390),(1443,272379151208766886608579723311),(1444,8929048386074810925190),(1445,71939498793112749145948328),(1446,35667370430758767548620847),(1447,136353804386393),(1448,508960090381475903),(1449,819708464736944157),(1450,36876480686282890522845210),(1451,594273484292581298339702104090),(1452,133055739748498),(1453,8854874056227392274449),(1454,4612194984015327387708),(1455,864790096045736000),(1456,72844938756707061037490322),(1457,302092130261712345671345496106),(1458,864787345521631296),(1459,1085464278964977830),(1460,824256600088952967),(1461,9298244511517264707756),(1462,85768148836410),(1463,1071958427885191337),(1464,864749957629435968),(1465,34760196392146287500435482),(1466,121510397894802),(1467,824250001677009043),(1468,8892204438074592379026),(1469,32342344752912631104757789),(1470,1099011915781783730),(1471,783679667717914653),(1472,7896075759992878334041),(1473,76473782561670215755202716),(1474,1134992874514653275),(1475,9335169526511074402477),(1476,596759038729642945711932047504),(1477,3579078222949948563482),(1478,95668787273875),(1479,1117024659184238648),(1480,98967590600762),(1481,7084360467906450227263),(1482,968374534997680271),(1483,73147945137009541317279878),(1484,544751652661578232786224021644),(1485,414381199000592410),(1486,1116976276981891161),(1487,118210855911559),(1488,510089935692546072168654520454),(1489,101717040807999),(1490,100067235856447),(1491,38690238458675448512749593),(1492,544988887400308761),(1493,614080524921183406037548916762),(1494,544999332492337208),(1495,819750799357239312),(1496,9335178538109382787260),(1497,33248928387619565297066001),(1498,932353986262057098),(1499,9335178535360401997996),(1500,7195099482442733838508),(1501,8375371309099063795754),(1502,4612231007312841777177),(1503,1071953480082710663),(1504,626473226450018471840713294012),(1505,9187577558973132767399),(1506,959381633421082768),(1507,6789226075725338370219),(1508,8781442908838975332518),(1509,130854300278953),(1510,74962293209714411527602344),(1511,53332488683585),(1512,436884902144081976),(1513,9335174027362191507637),(1514,589322027769171531459642908838),(1515,4243246590093725286470),(1516,73147982048515389874880712),(1517,9335178535359059763357),(1518,75264044963705408988922002),(1519,1085495067505451184),(1520,16913465473),(1521,626471413061289044948746084509),(1522,1121502422369714342),(1523,1076488417939357864),(1524,1116976276444995642),(1525,3579091738697908314141),(1526,74959156740739994778853435),(1527,4827646811534331174137447309598737),(1528,589322934426642754282695360601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400178,get4 s2400178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d41e289dd0bc9 0x3dc5f885db0466 0xafc5f781cb0b8a 0x2cfc04083b70f0a) (w 0x2eae5d5871c8f0b 0x8d417281390861 0xf0c21b80eb0766 0xef43b087631756)) (q (w 0x3ae2bd8577076e 0x1c5c38c8b5d0e3d 0x2d76186873e8787 0x2eae2fb83bb0db5) (w 0x2eac5a88b570e71 0x9e414788570786 0xec416882c1132a 0x50c0ce808f041a))) (q (q (w 0x8d41198675136e 0x94442689dd059e 0xedc08180f701d6 0x3ae23f848101be) (w 0x1e125a8c20d0461 0x3ae59f808101d6 0x1e161d886750465 0x1c3c377825113ba)) (q (w 0x3dc38183c50776 0x2041db80eb0bf6 0x200c3e240eb967e 0xebc17e899696af) (w 0x138c21e8b889757 0x138e4ee82cf1372 0x2e2630283bb0e35 0x200a5c0c2ef1701)))) (q (q (q (w 0xec411980630126 0x2fbe06385a50f36 0x152425a818b09c5 0x83416085831696) (w 0x1bc0cd81a50286 0x213407e82350466 0x79414f44e393ba 0x4dc50041e5857a)) (q (w 0x79416081c5037e 0x8b410681fd099a 0x16042e484c283cb 0x6fc1bf82c1117a) (w 0x2d2a3f6c7ed099e 0x73423f8811117a 0x17ea5f8c84d1372 0x15f42b883bb156e))) (q (q (w 0x18742e0871e956f 0x15a45c48ab70e06 0x24cc49845c190ae 0x170437786f10c32) (w 0x46c02680430616 0x26dc0cc82d105ae 0x4c410a88110582 0xb3c0a184c517e2)) (q (w 0x79411887ed0186 0x2f407d8103109a 0x2d3c4ee810909c6 0x2045c080eb17de) (w 0x2c6a0ccc3b7167e 0x152416081bf001a 0x170626d884d0b06 0xb44147800d0235))))) (q (q (q (q (w 0x11fc0ce89b70582 0x50c0cc84db0b82 0x30c07d81e50462 0x42408184e3017a) (w 0x2d3c16789dd109a 0x2cfc0758b8117de 0xb02075c3b70102 0x6a20ccc1bf051e)) (q (w 0xcec17941e58072 0x277406387848b83 0xeec336865b0fde 0x2cac2f6865f078a) (w 0xaa41db808101d6 0x3ae0838b2a8103 0x1afc1dc85050d5d 0xb5c18482ff0a3a))) (q (q (w 0x8d40a181470056 0x2cc35586b5076e 0x146448a86be85ff 0x20cc1c783991496) (w 0x41407f82ff01ba 0x1acc0598233076e 0x3ac08380d10302 0x2cca040c0810542)) (q (w 0x7940d640eb80ce 0xbfe2c48ae483cb 0x14160ad81570359 0x17b63ef88af0689) (w 0x2cd22b7c2d70add 0x1e1603c836b079a 0x1f7e16b83110ea9 0x2ec23f6c43f16d5)))) (q (q (q (w 0x20fc39c47ef8a6e 0xb9c0b248338bbe 0xedc28e8b4e922b 0x15f42b889f2956f) (w 0x10941ea851495cb 0x2cce16d842905c2 0x2cfe0ec81d315b1 0x1e825c0c4750afd)) (q (w 0xb741ea4b8988ea 0x132a5f7c2d71763 0xb2c54e44cb830e 0x281e1d48a06953b) (w 0x11925acc09116b1 0x10944db4465884e 0x29e06380a6936f 0x1eaa2dec2c90b79))) (q (q (w 0x162c4f847ab8596 0x23b62c388ec97e7 0x227a4cac0111329 0x16143fd489f86b6) (w 0x166e2c3859a8ff7 0x2e1a5fac40507c9 0x3245b44b878266 0x214e42988f296d3)) (q (w 0x26923d3c4070f4d 0x13c41cf48f3880e 0x19861808660934b 0x85a4dfc019137d) (w 0xb2c5ee42178b4a 0x29ae2c98a6a97bb 0x36a466c46d1199 0x14a449a40db8a66)))))) (q (q (q (q (q (w 0x2a6e1708a9a926b 0x24aa577c48115dd 0xc075492b8006 0x2c662ca8b1881d7) (w 0x2f0a2d0c2a30b41 0x4cc5f14bc3909a 0x1fb609587ec97c7 0x28a24aec13312b9)) (q (w 0x162c2a04a298b26 0x27062c789c097ef 0xf6a1f0c40507c1 0xffc2094bf9880a) (w 0x22662c4889897f7 0x2b325fec2a50325 0x11fc2c14acd8012 0x30062c7841497ff))) (q (q (w 0x16da597c481165d 0x12042f645b7854a 0x300e1ff84108bdb 0x265247dc47d11f5) (w 0x100446f4995826e 0x269620289a491bf 0x29aa551c3cb1545 0x11d406d4a6b8806)) (q (w 0x30161ff8ad681b7 0x2c4a404c4031011 0x16542d04b138266 0x301e239895a8b43) (w 0x27ea201c4031451 0x162453449fb880e 0x27c62cb89f09453 0x2ad21cfc405073d)))) (q (q (q (w 0x1bc5984ab5839a 0x2a862778aa09813 0x16da202c4051481 0xc4e645b78b2a) (w 0x17b64b185ec939b 0x2eca231c18308c5 0x100620082e7069a 0x290a520c03f0621)) (q (w 0x51c5394a438036 0x15f42b48ac89767 0x128a564c2a70102 0x2a1c0d34c0b8a26) (w 0x303610a8b4a950f 0xa2c25185051695 0x141623f88bd0a9a 0xfa45aac0e116a9))) (q (q (w 0x2d562b88b54981f 0x3f4608c00310d5 0x9b613682c09827 0x6b40d78041110d) (w 0x221e1a484810686 0x2c260e581cd1611 0x1a241a781090b99 0x19e458481ad08fe)) (q (w 0xaa43278181110e 0x2c0a443cac9054e 0x2b2415381810212 0x2c260128b009607) (w 0x4242e683550cfd 0x129c60bc689182b 0x12041a28b090302 0x2b241a482a90c9e))))) (q (q (q (q (w 0x221c1538b030cf2 0x221c0e68c16910f 0xa9c154864f0302 0x2b6c33f464f9592) (w 0xa9c1548ac90c9e 0x62c5a58a0c854f 0x193e25384a5084a 0x172c32f834d0cb1)) (q (w 0x2602443c47f08fa 0x2ae2564c57d0ad2 0x197c3068b7f0102 0x2bd2581c2a90206) (w 0x2bd6423814300c6 0x2dfe123828b0581 0x2bd657a8c179696 0xd342f34c1988b6))) (q (q (w 0xd3430b4c1b8dda 0x20460d8ac90b8e 0x307e0c18174983b 0x23dc0d58c218082) (w 0xf544ee4c2380de 0xb7401e84450b4a 0x60c43a817505ae 0x15a449a8702984b)) (q (w 0x1294228871f0c3a 0x30646118c1d0692 0x129c25284251606 0xaa40848103110e) (w 0x2b22443c349054e 0x79460f4b038102 0x91c1604c1d8352 0x9341238b4a983f)))) (q (q (q (w 0x30a616b8874984f 0x30ae00780130c61 0x1adc09c8b1f0b05 0x307425384350542) (w 0x2cac23f8349094a 0x4143d84b1f910e 0xcc43a807b05ae 0x1740d5818302ea)) (q (w 0xd3435947b1983a 0x308c35687b10ba2 0x2cac23f8349094a 0x1ec644382a1163e) (w 0x1ac2443c0bd1291 0x3f403786ad11e6 0x15dc21a842e9293 0x106c25186b70af6))) (q (q (w 0x11fc0d681390d72 0x24407e442f8d6e 0x128c2878b1f8982 0x28440fb80d104de) (w 0x10bc35e4c23817a 0x172409881831846 0x6b40d5814302ea 0x2c595847f0542)) (q (w 0x22d435b442f854e 0x13c3d8857d0af6 0x2cac217806f0d5a 0x1bc49b442f8542) (w 0x8cc049808f01fa 0x2f421786af05de 0x2cac15382a1000a 0x308e0b286b2885f))))))) (q (q (q (q (q (q (w 0x15dc173896f01f9 0x1abc35b80810afa 0x51c318803d0b4a 0xa9c23f81ab035a) (w 0xa84595842f16ca 0x23dc3e98924985b 0x1f4c61686ac8fa7 0x18c401e80410b4a)) (q (w 0x2d940d681ab028e 0xa84595847f085e 0x15dc1d2442f854e 0x10543784c2d8afa) (w 0x15f42b48c2d185f 0x30c41738c2e9863 0x1ec4040857d0ad2 0x14645d883669863))) (q (q (w 0x309442084a514b2 0x2d2c282821516d6 0x4242c18c310e46 0x2a411580b30582) (w 0xa9c0d6842f108e 0x141623f81ab02de 0x1c5430f8b7b0e0d 0x8241194b7b8e5e)) (q (w 0x309c5a582c1184b 0xb7c212899a9863 0x14140848c3105b6 0x211c0d585a502de) (w 0x1416217847f054e 0x60c45e8a6f1081 0x11fc42381ab0266 0x16ac48a863e9337)))) (q (q (q (w 0x3f410b80a9017a 0x11fc0d681470a0a 0x141615380810aee 0x4242e587e10cbd) (w 0x2041548505122b 0x2c0c30b4505885e 0xa2c08186ed0dbe 0x266c6138b4b0582)) (q (w 0x1964370847f108e 0x10bc15382a90a0a 0x1bc451487008a0b 0x24c49b4c338c32) (w 0x30d617782331006 0x11fc0d5899b10b5 0x1416282842f054e 0x216e12682471419))) (q (q (w 0x2a2261bc08f03f9 0x1ec4544c0810afa 0x141461cc2a90cbe 0x2e365c681fc8a0b) (w 0x31c59480410fa5 0x211c0d58c31110e 0x6b40a38b3b1336 0x128a618c13508fa)) (q (w 0x2d2a61dc425084e 0x266c61d8c271862 0x141423e8c39108e 0x3092282c42f054e) (w 0xa9c12382c101f6 0x138a4cdc42f0a0a 0x3ec1b38c351762 0x1114128810701f2))))) (q (q (q (q (w 0x193c0c584a314b2 0x1a403782a70552 0x2d2c282805d00c6 0x193e2178c3b1336) (w 0x2a243eb88b50e29 0x9445898c191866 0x193c160810305de 0x15f42bd899b1696)) (q (w 0x13c3d882a70552 0x193e282842f1876 0x50c3d8c0fb0469 0x1414153864f049a) (w 0x2452282cc39085e 0x10bc23e86590102 0x10be154850508fe 0x141623f81431081))) (q (q (w 0x1112327c01b0469 0x226431f46599852 0x22f403480630f92 0xa7c14d8a13137e) (w 0xa9c154857101d2 0x13342628279085e 0x18c2dd47c9842a 0x26fc14f88bd00d2)) (q (w 0x1aba3ebca130206 0xbbc35b88b5916a 0x1744508834f122b 0x1bc02e8b650d5a) (w 0x2cac14c88bd009e 0x8543e487d70d76 0xaa42be857b099a 0x1f2621782a70542)))) (q (q (q (w 0xd2c2be85690819 0x103615080810d62 0x22f414c824b1785 0x1034356806f035a) (w 0x2cac43186c10d66 0xa9c21782a10d76 0x1ec40d6440d8f92 0x218c4df47d79786)) (q (w 0x1f2420682510fae 0x1036153842f0552 0x18c4268816f16bd 0x6ac0a181471786) (w 0x1f265088b65035a 0x2c0c30980e301f9 0xa8436086b30542 0x2d7c0d5816f0c62))) (q (q (w 0x51c26682550496 0x29bc59587c90456 0xa9c150842f081a 0x1d9617387649337) (w 0x1bc02e86ad0ba2 0x1adc4cd8a13809e 0x1abc35d857d0af6 0x29bc59587c905de)) (q (w 0xa84153842f081a 0x2f40fb82369337 0x2ec60d68b651607 0xa842be857b1425) (w 0x2c7c3184a139656 0x284c0d5816f0b92 0x2d7c113822b1336 0xbbc12582550d5e)))))) (q (q (q (q (q (w 0x51c21786bb0f92 0x29bc5958bb10d6e 0x103615082a7081a 0x15f42bd89150465) (w 0xa9c5b280bd009e 0x1ab402e85d1069e 0x1f261508b2b00de 0x24563578a130d6d)) (q (w 0x2f435b82250839 0x1ab402e85d1069e 0x1f2404982a700de 0xa845958b650d76) (w 0x83461b4225885e 0x1ae23e4c0fd0466 0x37c358837115ca 0xb9c4b782a101fa))) (q (q (w 0x1af4040857d0aee 0xa8411286b7081a 0x169401e8c349337 0xcb44cd86af018e) (w 0x6b40a381ab0542 0x266e59582a7044a 0x3024509c7df1049 0x2ec611982ef163f)) (q (w 0x3f401e8631011e 0xa8459582a7028e 0x309602085989833 0x306405e80c70c62) (w 0x6ac150899b0d5a 0xa9c11281ad028e 0x30343eb42259656 0x233c5378847117a)))) (q (q (q (w 0x145a4cdc25109f6 0xa2c2a48a9902ae 0x160c4cd89bf0b5e 0x29bc206842f0552) (w 0x16be11282a704a2 0x160c11a85491785 0x94415480fb137e 0x15244c3499b854e)) (q (w 0x1f5c2c184e3042a 0x29bc08480f901f6 0x29bc2d7899b04a2 0xa9c217840d044a) (w 0x9440d287b081f3 0x81432f4225854e 0x19a4206c109040b 0x204154857d044a))) (q (q (w 0x19741f48b54844b 0x183432f866b0cb6 0x4dc08d44e38552 0x50c5f8828f001a) (w 0x30c06380bd09c6 0x9444678a990f92 0x85408184fb054e 0xd6446985e08b5f)) (q (w 0xd662be8569082a 0xd641e1c8570785 0x16bc26689bf0902 0x89413c80810552) (w 0xf52112c1030212 0x4b40638a9915c2 0x17245e18443046a 0x277428b83050b02))))) (q (q (q (q (w 0xa9c1288107044a 0x3e4153842f14de 0x23c4a486bc844b 0x8d22d7cb6503ee) (w 0xd2c4c1466b9786 0x1aec04085690d66 0x3e415487db085e 0x1aba07cc2a1044a)) (q (w 0x89605480c712fa 0x1ae41548b710fb5 0x122425d47d78542 0x23cc1f086bd06da) (w 0x2042b880df0d62 0x1adc2e485810d7e 0x1f5c15082a90fb6 0x15f42bb896e8913))) (q (q (w 0x1f6c35b82e70102 0x8da3ebc2a10552 0x1f5c07e81a50b5e 0x1adc15380810912) (w 0x1ac2244c2a11656 0x25e406f836d13e6 0x8d40d2814701fa 0x122435782ef018e)) (q (w 0x15f42b887db0d72 0xa8459582a70552 0x28ac01e88028913 0x8cc11a808f028e) (w 0x47a2d7c2ef100e 0x6ac0a3803d1856 0x25260478b65035a 0x8cc11c87b90d6d)))) (q (q (q (w 0x1afc04085770ad2 0x10bc35d84891292 0xa841538b2b01f2 0x25be01e8a2a9293) (w 0x30c05e8c2b0c62 0x122459582a71292 0x3e421782a10d76 0xb941738b0e9293)) (q (w 0x6ac02086b7185a 0x2f43578b650c62 0x20405480c3018e 0x1aec2448b2b054e) (w 0x122607c842f0542 0x22d24c1c94901fa 0x15f42bd86b7186a 0x202c356834f054e))) (q (q (w 0x18c2e882a11656 0x260c027805d00d2 0x1aec59589490912 0x472244c42f0542) (w 0x15a43dc48b5817a 0x8e404089498aee 0xd3c20a87149307 0x15a44c185dd0dc6)) (q (w 0x17924c1c0810afa 0x1bac39a86ff0eca 0x3e42be857b1306 0x1c623b2c2ef009e) (w 0x1d942f086e70fc2 0x10bc040805d00de 0x6b415387b1035a 0x1ec604088ca8ecb)))))))) (q (q (q (q (q (q (q (w 0x232e37587e10bc9 0x17844c1c0810fc1 0x1b9c24481090e32 0x266e21787650902) (w 0x27ce2be857712f9 0x2044a483590e39 0x1c524a4c0f9085e 0x10bc040894906b2)) (q (w 0x8e4084899b0902 0x2a1a4a4c7650912 0x252411a82c101f6 0xd624a4c489054e) (w 0x1bc21acc42f0102 0x15dc1ac86df12fa 0x1b8a1acc0810afa 0x1694054835916f6))) (q (q (w 0x18c0d3803d01fa 0xa9c08181091292 0xd663b284810912 0x1b7a3b2c8870021) (w 0x1d7c38a86f10f8e 0x12043968afa8f8f 0x176c1a786df0e5b 0x15ec2bb875f0e2a)) (q (w 0x4241ac813901f2 0x1cb23afc3490912 0xd542f285d5086e 0x15dc3af87710696) (w 0x4e407c842f0af6 0xd24244810906b2 0x202c2d78a128e5b 0x1042d985af817a)))) (q (q (q (w 0x120457d88f70356 0x1c642f088d300de 0x51c21783490e5a 0x122408482a706b2) (w 0x10bc20a87188e5b 0x1cb42be85690102 0x1d542d288248ebf 0x2526020803d068e)) (q (w 0x6ac4a485af0235 0x51c03784811676 0x252460482a706b2 0x51c03784810356) (w 0x30d22d7c2a706b2 0x1f1a4bec0bd0016 0x1ed23e3c57b0aee 0x1f1a3dac57b0aee))) (q (q (w 0x15f42b4897d082a 0x51c09c80f90102 0x1d7c39682a706b2 0x2c8449b47c78b5e) (w 0xe0a4bec147018e 0x25f64be82f305b2 0x51c37880c7126e 0x1cb415383591512)) (q (w 0x1c0a4cdc7c70b5e 0x1c5436f871b11e6 0x1cb4040899b1512 0xb9c3da499b8b5e) (w 0x15a420a87150dbe 0x1cb409c80810afa 0x1ed61ac85af0ebe 0x2043da88cb0e39))))) (q (q (q (q (w 0x16bc244810901f2 0xf0c0cc800c8f6b 0x66438843c38e26 0x1c143848453001a) (w 0x9e41e18b8b131e 0xdb40f980df0582 0x31c49b82330b4a 0x50c07c842f05de)) (q (w 0x12240818359028e 0xa9c4cd85af0ebe 0x15f42b48c2f00c6 0x3e63da872d0102) (w 0x3e43e280a71869 0xd640a387c70f6a 0x187207cc5af054e 0x40c39680f9082a))) (q (q (w 0x1224040857d0ad2 0x2042be840c81f3 0x3e421786690912 0x7c411740f98552) (w 0x31c483820286b3 0x199c1b68a9509c6 0x19741f480e113c2 0x40c306865f0ae2)) (q (w 0xa9c0e9885b03b2 0xaa4150865301f2 0x80c4c0866e8407 0x197c040857d0ad2) (w 0xa8432981030c1a 0x4240f042038552 0x197a1e1c12d0262 0x19a40eb85cb0f62)))) (q (q (q (w 0x3e415086530406 0x74410241d78552 0x2042be81d7141a 0x194c10183c30cd2) (w 0x75e15480f90542 0x80e21981470235 0x81630989730d61 0x2042be85690202)) (q (w 0x30c20b440d8542 0x30c5944417854e 0x10342e8442f817a 0x25cc2ec440d8542) (w 0x15f42b481030b8e 0x75c07c81cb0102 0x80a206c355081a 0x1b7c59d82bf0eca))) (q (q (w 0x1acc0df81c50e26 0xa9c15085db069e 0x122620681d701f2 0xa8424481cb0d65) (w 0x122620681d701f2 0x138e20682a10d65 0x2a42d7cc2d0de1 0x2594172880b0b4a)) (q (w 0xd3c36f848115f6 0x18c27181cb0bb6 0x3e415380810912 0x1036206834903ae) (w 0x12262ed834f0dbd 0x8ca271c1f10461 0x8c22e5c517041a 0x18360f984d11786)))))) (q (q (q (q (q (w 0x6c42bd85691629 0x2a22329c40d01f2 0x44594465d881a 0x4dc4ed800d0ccf) (w 0x16aa334c1bf038a 0x6fc4ed800d0022 0x1adc123866f838a 0x442e1472d8e46)) (q (w 0x1cac3afc007001a 0x6fc12382510f63 0x23b436047b582b2 0x29cc3f787c78d72) (w 0xa9c31881470186 0x61c0c2840d0362 0x232e15081d701f2 0x3f411587d7035d))) (q (q (w 0xbbc35781d7054e 0x2b9435647d78542 0x1ac42cc86b906e2 0xc3eb80df007e) (w 0x5f417786af1196 0x1fbc35e81d716ca 0x92c5af8187030a 0xa8407c8159054e)) (q (w 0x3e420681b10f8e 0x1fbc47047c78542 0x1f1c0ce8a730d72 0x2d7c0c3818503ae) (w 0xa840ac82a70496 0x6c42bd840d091a 0x1f6a246c56901f2 0x123411581af083a)))) (q (q (q (w 0x75c1548b650e5a 0x2d7c0be82ef081a 0xa840ac82a70496 0x2ddc07e441d81f2) (w 0x67605e819f033a 0x2bc417782a11229 0x3e420e819d0016 0x1e9a0cfc1d7054e)) (q (w 0xa84246c6b9081a 0x1f1c58f86ac8f8f 0x67c0cd872d0d62 0x1074002800b033a) (w 0xbbc3da86bf0d5e 0x75c07c82a70542 0x67e05e893c833b 0x1bc101842f1016))) (q (q (w 0xf3c18c441d9676 0x1e408888590056 0x1694464896501ca 0x25244b180c70466) (w 0x1cb620e806f0006 0x2042be883f0d65 0xa8407c80790ba2 0x288417d851c8f6b)) (q (w 0x17b418787b513fe 0xc4a4872d0b32 0x1f6c356806f083a 0x75c07c82a70552) (w 0x2f0a154c2a1090a 0x1ed649b872d8cea 0x31c1198235028e 0x1f1e24281d7054e))))) (q (q (q (q (w 0xcb43e3848d0d5d 0x1adc15086b10552 0x67415086bf0542 0x80c00485c28553) (w 0x201a246c72b0eca 0x29e00487c5014e 0xdc45cd83e90c7d 0x16b42dd80e1014e)) (q (w 0x4dc31d860d0206 0x21343b282030012 0x67424282a7091a 0x75c15481c5037e) (w 0x2fd4378448d81f2 0x19743e3c71b0e06 0x183406380a90102 0x213400682a7090a))) (q (q (w 0x75c0e2848d037e 0x1976154819d01f2 0x1c723ebc5c90981 0x15f432e85e5107e) (w 0x3e415481cb0102 0x21643b3465d83ae 0x1bfc1858a270762 0xdb41b880e11262)) (q (w 0x40c0838bed0c4e 0x1c3c0e58003090a 0x340f987470e3a 0x71424681bf0e56) (w 0x8cc07c81d70552 0x1f6e0ce82a70cba 0x21345e1820d0019 0x197411a82330fb6)))) (q (q (q (w 0xaa40df81c5091a 0x75c07c82a7033a 0x13ec329419d890a 0x15f42b48415033a) (w 0x5920cec40d0102 0x2f4094416585ca 0x81c1258237082e 0x70c5af82a70866)) (q (w 0x75c0ce86bb0392 0x297a154c2a101f2 0x204616440d8a6e 0xa9c2d286af05ce) (w 0x3f220bc2a10d6e 0x308a20bc4170152 0x1abc15080810aee 0x135c260448d8542))) (q (q (w 0xd2420a86b289af 0x1ab424682e515f6 0x169407e80a9082e 0xa9c040857d0ad2) (w 0x184a20bc2a103ae 0x1acc07186b11262 0x2494185803f1652 0x37c1508c2b03ae)) (q (w 0x1e1406e448d882e 0x107410580e50222 0xac17780c70466 0xcdc17c83570fa6) (w 0x2d7c0e786b5054e 0x67435d81c90386 0xa8461580f903ae 0x8ca105c48d082e))))))) (q (q (q (q (q (q (w 0x7c45d842f985de 0x82c4b28b29085e 0x70c5af82a70d5a 0x75c0ce86bb0392) (w 0x105c1508c2b01f2 0x284410987d68417 0x15dc1cf448d83e2 0x244246439f8102)) (q (w 0x1ac4173839f0d7a 0xa9c5948c350d5e 0x7240e18b5f0d6e 0x3e40eb819d0d76) (w 0xcb420b82a11856 0xdb41f0448d8416 0x1ae42e4830d0982 0x8cc17c82130d5e))) (q (q (w 0x2d7c153857103e6 0x67435d81c90386 0x15c615080f903ae 0x75c153897d0709) (w 0xe7e173839e8ca7 0x194c1cf89370d5d 0x6bc35885710d7a 0x75c246800b007a)) (q (w 0x105c06f82a10d6e 0x82c112820b065a 0xa9c040857d0aee 0x8da105c2a10d6e) (w 0x2d940cd80bd03e2 0x70c5af82a70416 0x75c0ce86bb0392 0x1b02105c2a101f2)))) (q (q (q (w 0x51c154422587ce 0xa9c10580030012 0x1e94385420b83ae 0x20408187190c46) (w 0x75c10581cd033a 0x260c38c408181f2 0x72c2f084810dce 0x67407c82a10d76)) (q (w 0x2060eb808108fe 0x113207cc38d0761 0xee4564419d861a 0x82e030807a83af) (w 0x8ca150c1d9118d 0x37c4f042a78176 0x116c2ae42a986da 0x116c26f8922873f))) (q (q (w 0x12362628bac882f 0x6321a7c34f11d9 0x44090404b8096 0x4862118007001a) (w 0x3426fc0110235 0x106c2584571826e 0x189c1f5870e8ca7 0x9840e282c08cbb)) (q (w 0x2a34163833e8f0b 0x21661f3859a8fb7 0x29aa463c0250689 0x15a454f48cb87e2) (w 0x11fc571457d8afa 0x24565a7841091c3 0x146249ec41b0895 0x193a4a4c4d90722))))) (q (q (q (q (w 0xc0428e464f803a 0x6ec46649638606 0x196632c8b6a919b 0x2d0a4b9c0c10465) (w 0x17aa4bec39d018a 0x182a4c1c0bd0186 0x1c94008800d000e 0x44003811c931f)) (q (w 0x3400386349337 0x9d2513c6e10022 0x154c2514a2b8102 0x13dc48c4a5f8a2e) (w 0x2a2623a89198836 0x18d2546c49b0a2d 0xcfc00c863f148a 0x145c28c849f076e))) (q (q (w 0x54546855f07c6 0xb1c00780130592 0x227431646358012 0x2c6c54c80e102d2) (w 0x16b42dd860b0c76 0x18ae094862b154e 0x173c1a180510d29 0x6440ca8169009e)) (q (w 0x227254fc2ab113b 0x227654f86710102 0xdbc186835305d5 0xf7c207842d06e2) (w 0x13bc20d8141143a 0x1a042e6868501c2 0x19fc30786710d16 0x38413b41418032)))) (q (q (q (w 0x1ccc390811503d6 0x4ec34f861f0d9a 0x504155813f027a 0x246433e4115913a) (w 0x45608a870d0e0e 0x13c02883430dc9 0x1a1c040813f032a 0x4542ef872f0d42)) (q (w 0x11e423a872e822b 0x194208ac1150277 0x5060bd813d8102 0x28610c80d50141) (w 0x52431581ff000e 0x44100811481ab 0x5041db80d500fa 0x28dc271407d8032))) (q (q (w 0x10ca06ac0050022 0x18aa08ac64f11ca 0x3540738115146e 0x14843f781b100fa) (w 0x16f424f843507c6 0x10f41718315149a 0x252427d88cf0a2e 0x26740ee81d30c6a)) (q (w 0xb042af85590a32 0x31c1ea407d9022 0x28206acb4901a6 0x2c00680d503fe) (w 0x10f4526807d0006 0x252446785170a32 0x18d427d87ef0abe 0x267416081dd03a6)))))) (q (q (q (q (q (w 0x2045c4407d9022 0xb04546807c8143 0x45620d80da80fb 0x16aa0a4c231167d) (w 0x52427981eb1122 0x74c29581370236 0x1c4c2898f0c5e 0x136c4ca8011001a)) (q (w 0x1f42628429099a 0x1f616081d3133a 0x289c00a8a450c7d 0x64008800d000e) (w 0x14741f184db076e 0x124c2ae88cf0a2e 0x1f42c0849708fa 0x267416081dd03a6))) (q (q (w 0x1ea44c7407d89f6 0x14bc040847f141a 0x2043d4414983d6 0x28320ffc1eb0a5e) (w 0x5244c781ff15ba 0x261408e8b9104f2 0x46c0908995102a 0x233c008800d000e)) (q (w 0xa2c147813709f6 0x8c456c414980fa 0x44003811b0292 0x13ec467800d132a) (w 0x1f4145828f026e 0x5843e4814e8293 0x141ea8029017e 0x53e479869e8053)))) (q (q (q (w 0xd8403881070051 0xd4423f896305c6 0x133426c89550952 0x2c28b851d0aa6) (w 0x10fc09780050026 0xa60a481d900fa 0x297a0b0c4cd0a2d 0x11d422641ff88fa)) (q (w 0x7fa100c53302d2 0x5240ec807d087e 0x1a6c512869883ff 0x1c0a10cc0190c22) (w 0x24da175c6df061a 0xd4e001804301f6 0x4940628b9f0769 0x24da1a9c38306a6))) (q (q (w 0xdbe1c180e70006 0x19c2315c53304e9 0x219231ac0810556 0x3dc1b746518a5e) (w 0xf54169832706a6 0x2c5c28e817106ce 0x2554254847f12c6 0x7fc28b855309b2)) (q (w 0x1f4148828f020e 0x10fc0b0802903b2 0xd8417141ff8292 0x154c26c84a912c6) (w 0x10fc0ec812f00fa 0x23cc34a43538292 0x1a9434f86990d2e 0x1a064c9814886df))))) (q (q (q (q (w 0x18fc28e83b71449 0x3c1a4863b0b76 0x154c1a984a90012 0xa4400c81ff0d02) (w 0x10fc01481d900fa 0xafc25140298292 0x36c50c407d8b02 0x16ac20d8b911696)) (q (w 0x263c228849b0922 0x3400880070b5a 0x4842138995102a 0xa412d826108b6) (w 0x283455a8b668293 0x34003811d0236 0x109c22d8011026e 0x524014826104b6))) (q (q (w 0x16ac08a8b908293 0x263c40a85ad0292 0x344ca8011000e 0x109c228845b0242) (w 0x526014826104b6 0xaac27b813f1159 0x20544c28b9103ff 0x2b6411c811f0b56)) (q (w 0x98409b812104a2 0x26121a9c02904b6 0x1a063de881503fe 0x4841288ad90472) (w 0x1a74014825b04c2 0x96c1a980070e46 0x2e421a9c02904c2 0xd4c00687230d02)))) (q (q (q (w 0x4841288ad90472 0xd4e014825b04c2 0xae425185811705 0x109417082df0522) (w 0x5241a980110852 0xae6014825b04c2 0xae43f781ff0e51 0xd4c00887231722)) (q (w 0x96c56c81490472 0xae6014825104c2 0x73423f8c3b1695 0x98412d82b9141a) (w 0x1bc1b342b98052 0x140a681ad00ee 0x1a060a681e486a7 0x27d43e24865824e))) (q (q (w 0x16b431f862d075e 0xb2c16385f50c76 0x640a6886503ca 0x2efc5f18b409123) (w 0x296444880030012 0x157c0a0832306a6 0x2964252850f0a26 0x98413182510946)) (q (w 0x1fbc0e980190052 0xd4e0a482b9051e 0xd4c23f8ba302f5 0xd4e00c802904a2) (w 0x12a448c10307f1 0x14ac350404b82ee 0x13dc399489d8a5e 0x12a4191889091cb))))))))) (q (q (q (q (q (q (q (q (w 0x3c0bb489183a6 0x143c26c88909233 0xae414780290ab2 0x24640c648918292) (w 0x10c2079c0f317c6 0x1a2c399813f09ee 0x2d3454b86868863 0x13cc110491989de)) (q (w 0x1a7c342822183d6 0x10c631a84311232 0x246633881690d0d 0x3f2218c13b0861) (w 0xd1c1d78a410196 0x10c405483b09293 0x1944a482e5104a 0xd9c02580030016))) (q (q (w 0xc8c1fc838b031e 0x10d428980f30212 0x151c2518a59094a 0x94411c88910b02) (w 0x1fbc0e9802904c6 0x63c0a482b9051e 0x143c251404b86a6 0x12c2ae855f0b02)) (q (w 0x52415c81d3051e 0x163c2bf404b8052 0x1a340ff873481e7 0x1a9c3af82470293) (w 0x25d215cc2390e8e 0x1a6c2f883538b1e 0x20d420844318032 0x1d7e00c87150ec2)))) (q (q (q (w 0x6438d83530c09 0x1c5c1a986009123 0x10c43af8891022a 0x4542d543538032) (w 0x1c4c78b91130a 0xd4c12c800d0022 0xd4e00c81410572 0x189431081150c3d)) (q (w 0x1c1a3afcb6d07d2 0x1c243868699022a 0x1c6c08a87149123 0x2db43af89498e2e) (w 0x1d7e00c81411122 0x3400880070c7d 0x25264a4869a9123 0x18042f881150c09))) (q (q (w 0x30043b083c51327 0xae43af810d1292 0xae600c814106a6 0x1d1c35381ff0d19) (w 0xd4e3b08993078a 0x30043a381490d4d 0x97c126894906a6 0x6411c81410572)) (q (w 0x20427988ac8293 0x1d1c353868d04bf 0xd4e04088ac8573 0x6411c8c010571) (w 0x22b627383528ebf 0xf142f886050bde 0x4e411c875f0572 0x740ba81aa8573))))) (q (q (q (q (w 0x22b433f46058006 0xae434d871b0e3a 0x30745a5813904b2 0x16040a48c271796) (w 0x52622884270472 0x54c43786050299 0x129c1a4814882a7 0x12c03e845b057e)) (q (w 0x128a03ec5370b02 0x139c07941498a9a 0xae6389889084b3 0x3400880070b55) (w 0x2d1c38a46058e46 0x18d433f869b0e2e 0x2524433875f8276 0x16040a482c090cf))) (q (q (w 0x219c0a0414980fa 0x444c248678032 0x14dc2c0886690df 0x1bc2433c149039a) (w 0x2a40638ab707ca 0x41c0c88139046a 0x215432f808102d2 0x1c6c381869b0e2e)) (q (w 0x1f429b88670032 0x219e0a481cd0362 0x9dc0f483750461 0x22460b484750102) (w 0x38431382590c49 0x11d404080191122 0x1a3409f873484b3 0x9643cf819101e6)))) (q (q (q (w 0x20400c847502d2 0x41c4ba860084b3 0x1cf4310858f07d2 0x14dc290804b04b2) (w 0x219c00c81410362 0x1f40818149039a 0x1a541a6821880fb 0x41c21842198b9e)) (q (w 0x12c03e86a716da 0x204079407d8206 0x1a64387847509ce 0x12c03e87090e1a) (w 0x640a085370a42 0x1f60a481cd10ce 0x22920a4c0190afd 0x9fc2cd42598102))) (q (q (w 0x20413944318e2e 0x219e1c987ac84e7 0x22463e784db1041 0x229627984f90df9) (w 0x22b621484250a29 0x252646e874f0d75 0x2e24343813f0e5d 0x11d43724975832a)) (q (w 0x1d0a4c9c47b130b 0x10ca4cec5950b22 0x11dc19949f583ca 0x4c44844a0d85ce) (w 0x286629a83de9213 0xfb61f783ed0b4d 0x16da1f7c0b70469 0x26a426145a78472)))))) (q (q (q (q (q (w 0x19c0d54a2583ee 0x1b40a381ac9483 0x140628082b2948b 0x1406280856b0a81) (w 0x2fca52fc0d11561 0x1fa44a84a8d8362 0x20415947e98dfe 0x2a5e13f858b12a3)) (q (w 0x2a7e0e481c30c71 0x14a4558c0810afd 0x2b660408148956b 0x2fda56ec30d0891) (w 0x37c4054ae387ce 0xc0128c0895cb 0xdfa587c1af15de 0x9ca4fcc4c313f2))) (q (q (w 0x90454b4b1581be 0x1bdc27b8ab4962f 0x644a586f0956b 0x1bfc5a78c009637) (w 0x1462590c6f10032 0x142259fc4d104b6 0x161c22a4b41969e 0x2d0e499827288ab)) (q (w 0x1bda5a3c28504e5 0x1bda5a6c6f908e2 0x20458d4b559412 0x1bda58dc6970a52) (w 0x19ec58d8b7189ee 0x2c6437d4b1b969a 0x2c742fc4b7b88fe 0x8241038810963b)))) (q (q (q (w 0xa4c14a86389707 0x2e2e29a86ee9713 0x745804b9b9562 0x2ec6040876e9747) (w 0x1fa62ad84cd0fd1 0x2ac25dfc5971479 0x116c31c4bed8a5e 0x24460c5891097e3)) (q (w 0x1e2e29b84cd0f15 0x1a5c04080ff1639 0x1bc258ec6af0cf6 0x1abc58e8c0d8b2e) (w 0x3066040888a963b 0x308e2fc823f181a 0x133437f879d1681 0x1c0429b855b098a))) (q (q (w 0x4e41a94c279636 0x20bc03781ad06a7 0x309c37e88a508ce 0x9e461185f9047e) (w 0x1abc60680ff163a 0x2b62417c6970cf6 0x22944178c238a5e 0x17e411f8c270dfa)) (q (w 0x9e4606867b01fe 0x20be34b86af163a 0x2c762cb81b11275 0x26ca328c0810ca1) (w 0x22243c5c78b1222 0x2c6c38080810d8a 0x1a5c417861904fa 0x7ac5a148898d5e))))) (q (q (q (q (w 0x2224488c6fd0a5e 0x20bc30c827d0cf6 0x1fa2444c6af0d2e 0x2c6c38080810a6e) (w 0x1a5c417861904fa 0x308a3f4c8890d5e 0x1fa437e88a5169a 0x156a3f4c6970cf6)) (q (w 0x1aba417c537099a 0x1fa63f48889981a 0x28525a1c1eb04e5 0x119c37b86f909ee) (w 0x19ec04080190b06 0x30a62388a34984f 0x2d3c21e81530a3d 0x154422d8c1d0822))) (q (q (w 0xf8c23f884f14b2 0x6437a86c5149a 0x17e411f8c190de2 0x1abc3f4867b01fe) (w 0x54e34b8b1b0e02 0x229437c84691845 0x147e2c185370dfa 0x1bec28f846716a9)) (q (w 0x1bbc00c853502a6 0x1c0433d86970102 0x14dc48841539636 0x1fa613e89508a3f) (w 0x309c30c827d0a3d 0x54c58d87010cf6 0x1abc60686af0d2e 0x22965a7883e82a7)))) (q (q (q (w 0x148437c846901e5 0x41c4628b409223 0x1634488855b098a 0x1bc400c828b0dfe) (w 0x64378835513a2 0x6fc0e286390102 0x1bec2c681cb0bae 0x19ec34b86ff039a)) (q (w 0x1e740a98b1b0e02 0x2d5623f8bca93a3 0x2fc2606c5331561 0xd4c37e4bf196aa) (w 0x157c2c08537183a 0xb0446282130ab6 0x2c82109c6970516 0x30740ab84a70692))) (q (q (w 0x2c6c380847f0aae 0x41c4628b4f124e 0x18e437f86f10b1e 0x54c3ce8213051e) (w 0xd4e33d8b1b0e02 0x42408388a50bad 0xd4c37d86f10032 0xa4428f815313a2)) (q (w 0x1c040a9869704f2 0x22e21a9c67b1636 0x2d5437d8b411222 0xb0408388c504d6) (w 0x1bc42c7821306a6 0x19ec34b80810032 0x1bfc0a98b1b0e02 0x2452109c9d10f3a))))))) (q (q (q (q (q (q (w 0x64378858f020e 0x84c1f186ff02a6 0x2d345b88b9a8427 0x1bc402586fb0b26) (w 0x54c109867b0032 0x54e34b8b1b0e02 0x1bda109c1b917e5 0x874138435388f2)) (q (w 0x204256421d8322 0x196a28fc27f0b16 0x20410e479d86a6 0x22962c58ab4843b) (w 0x87613f85290439 0x1a5c00c879d1149 0x1abc38081530cf6 0x213c19482e28f3b))) (q (q (w 0x20413848a5894a 0x24ca462c1eb1173 0x24463ce86970206 0x40c30c86430df1) (w 0x54c32d86971222 0x2e023cec79d0e02 0x165c55849118102 0x2e2c23c84f7124f)) (q (w 0x19ec35786f10032 0x1bdc0a9865b0d2e 0x2ad622c82e293a3 0x28ea58dc4d906a1) (w 0x14dc16c82dd07fa 0x20407986fe9477 0x11e427b86f10032 0x2c8604981f881e7)))) (q (q (q (w 0x12c37d85930afd 0x1e7434b808101e6 0x13dc4e886f10032 0x54c32d867b08f2) (w 0x3ce34b8b8b0dee 0x19420a9c3911149 0x218430c479d84f2 0x2044e085f901fe)) (q (w 0x1bfc34b827f0de2 0x22961868a1890c3 0x1fea430c8610e01 0x1fee37e86ef07ce) (w 0x19524e8c5010afd 0x2c5407e4b418102 0x1b1410180630a52 0x8cc0f4869704fe))) (q (q (w 0x274258ac0f30166 0x196c1a986ef07ce 0x3cc0408a11162a 0x14a437885970032) (w 0x8e434b870104fe 0x1bfc43082450bf2 0x9fc37886ff0ff6 0x18e21a9c6970e02)) (q (w 0x29da2fcc24b04aa 0x1fee25284a708ba 0x1fec1b0c36106c5 0x286c2cb898a86c7) (w 0x1bbc1f389f10362 0x14a437885970032 0x218634b870104fe 0x9d4138807f022d))))) (q (q (q (q (w 0x6d40d982b30102 0x196c37c816917e6 0x204379886108fe 0x14a437885970436) (w 0x12ac34b870104fe 0x5bc31c407f81e6 0x80c33281430356 0x6f43068a1113ea)) (q (w 0xacc5f982390362 0x9fc2cb80810d8a 0xd4c03f86fb0d2e 0x45e38086f101e6) (w 0x45c138c2130cb5 0x1fc37d87010d2e 0xd2c0808c32822f 0x12045bd86db0bae))) (q (q (w 0x1a5c38086f10032 0x9c408b807f0df6 0x1fc37d86970e02 0x1be461486f680ff) (w 0x1bc42cb80190102 0x1abc03f86fd0d2e 0x45e0408a3480ff 0x26e2138c8491221)) (q (w 0x1bf213acbc3041a 0x5d45b34353928e 0x14cc1a9460d83ca 0x20437c8863169a) (w 0x1bc42cb80190d2e 0xd4e03f86af0dfe 0x143c5f188ab0c31 0x2a7c5f884a314b2)))) (q (q (q (w 0x1b1411c824b0bf2 0x3cc2cb86970102 0x1996424857e8c73 0x7dc1bf48618a6e) (w 0x12f42d184bb15c2 0x20433288ab899a 0x11c42e486970a66 0x251e37c80f30dee)) (q (w 0x14cc4a388610ded 0xd4c31c86f9169a 0x6434b80810df6 0x1fc35786f10b2e) (w 0x218627386fc8c73 0x1a5c29985971681 0xc1451c494788d2 0x29324e8c5a302c2))) (q (q (w 0x168c0b0882f060a 0x286e51a86fc93eb 0x136c22183050a31 0x199437b4a3594fa) (w 0x6443186970102 0x1be423486970a66 0x1bc42cb865b0c72 0x103231cc07f0d5e)) (q (w 0x294422b440d83e6 0x113c18b84569473 0x248c2fc40db81b6 0x1bd429b84cd13ea) (w 0x186433283178d8a 0x2043e5827904fa 0x1a5c299847901e6 0x14dc25688aa8ccb)))))) (q (q (q (q (q (w 0x9c407986970102 0x36a256c6970a66 0xc5c2dc86fd0836 0x9f413d86190b3a) (w 0x6d40d984ad04f2 0x172429981690cca 0x1bcc37b84790df2 0x165c07986970c6e)) (q (w 0x1bc400c84850a76 0x6ce0408a1a81b7 0x6d62668a3b139d 0x1bdc2e481b30a6e) (w 0x1bec23786c50dea 0x18e41a980db04f7 0x1bc42cb80190d2e 0x1bea06dc07f0d5e))) (q (q (w 0xc5e32d847f128e 0x14cc2cb87991221 0x1bc437c83170d2e 0x6d454c43178032) (w 0x2e2414982550286 0x6d607986c50dea 0x1be42998467124d 0x36c35780190d2e)) (q (w 0xf8c53543538de2 0xd4c424878b095b 0x1bdc2e486c5036a 0x160418b84810db6) (w 0x1bec35786f100fe 0x6ca0dac0db08fe 0x6ce37b86970b2e 0x6d40d984ad105d)))) (q (q (q (w 0x11fc24086fb0db6 0xc5c00c86f108ce 0x6ce357807f01b6 0x9e4040859f1029) (w 0x165c37b85c904e2 0x196c0b483170a66 0x36c37c86970366 0x1abc00c86f100fe)) (q (w 0x12442fc8160836b 0x160426687ef1246 0x3cc37b827b04e2 0x6d437c86970a66) (w 0x6418b81b30cb6 0x1fc35786f10b2e 0x2043ba407f81b6 0x824107823081b7))) (q (q (w 0x6d60408c288367 0x2ff2138c1431531 0x210c397427b80a2 0x149c38443178f2a) (w 0x148c38643538a4a 0x13ac27887468923 0xedc324867c8b3b 0x16e601980f48b3f)) (q (w 0x15061f385270a81 0x2fda248c5270921 0x215c20945f9898a 0x1d2429687108c6f) (w 0x196e1f386b08c73 0x15fa332c4690e15 0xd2c2f046f3862e 0x18e237ac8d30baa))))) (q (q (q (q (w 0xfc42be44918922 0x18e62c387188afb 0x1bf627c84f50d09 0x1e2e2bf89671309) (w 0x10541f3834d0db9 0xc141ea48438822 0x22ae28c85170722 0xd7c21f81db094d)) (q (w 0x223456285ee91a7 0x223447185f2924f 0x4dc006899a911b 0x136c12e851891c7) (w 0x251e26689ce84bb 0x259e29685310e75 0x26524c2c13b0afd 0x300a0edc1d503b6))) (q (q (w 0x1ca24cdc62107d2 0x14ac37449f5906e 0x1ca44374a1b8dca 0x28ee37a841490df) (w 0x9ea528c3e31385 0x11bc373427b836e 0x46c1184a7788f6 0x174254fc007001a)) (q (w 0x2fea562c6ad00a2 0xf9c3854b1587ce 0xf9c2ec4b4d8e8a 0x42da4b718bce) (w 0x173417f868e8003 0xe7e14a839e8b6b 0x2dee36e80e10c2d 0x189a30dca3d0c35)))) (q (q (q (w 0x189251ec60f09da 0x1c325c0c70d07d2 0x259e4b387090a56 0x1cf438483b91335) (w 0x2e2613c818c9337 0x2a7a5cdc1571531 0x225c39e4a9f932a 0x1f0e21f87c2912f)) (q (w 0xa9a5f8c00305e5 0x1c0a5fbc24903e6 0xbac38b4bfb8a6a 0x167443086fe97fb) (w 0x21861f387368b3b 0xd4c38885310e7d 0x25164a2873886a7 0x1b9a55fcabf0cf9))) (q (q (w 0x1baa601c6e508a6 0x19ea60cc6790482 0x19ee37e86f709ee 0x1cca37ec3e914d5) (w 0x212642486f709e2 0x16ca613c2a50569 0x30a600680070022 0x2daa4a7c155129d)) (q (w 0x1c22615c4a30316 0x1ef2616c73f07ce 0x30be25d84bd0126 0x194a3b2c765153d) (w 0x14c41b881eb09e2 0x2a7e29886b08ca7 0x15fa618c4d10a2d 0xfa43094c339656)))))))) (q (q (q (q (q (q (q (w 0x30e60c584a2986f 0x1a1261ec17d11c5 0x1a2a61fc4f309de 0x105a472cc3f11ca) (w 0x21cc1604c41851e 0x1ce4025873c90e7 0x1e7c2bf4c438e7e 0x1cbc20085de988b)) (q (w 0x1a7c20085ce988f 0x311e62385330803 0x3126147828b0241 0x312e35381690e79) (w 0x313638784ed0cf9 0x313e35385330e79 0x3146147828b0f61 0x314e098828b176d))) (q (q (w 0x315639785310e0d 0x18de25283490c6d 0x315e2c985890e89 0x316635181690e71) (w 0xa9a3b2c1370ec9 0x78218cc0bb0632 0x1cba0f0c12d0262 0xd4c2bf4c5b89de)) (q (w 0x19c427686a698bb 0x31861ab84a498bf 0x8d24cdc99b0df1 0x74c16040d381a6) (w 0x17ec29a85f098c7 0x1a2427687428bf7 0x17bc27b85fe98cb 0x2af60088abc98cf)))) (q (q (q (w 0x1cc2614c7271851 0xf143754c6985ce 0x14c45854c6b8bee 0x2af63828abc9617) (w 0x1712636c3c50d4d 0x31ac1a685e5078a 0x26ea635c4110826 0xf143a54c6f8496)) (q (w 0x31b42f84c718c12 0x10441f38c1a98db 0x20fc5a64c73882a 0x31c25a6c41116e2) (w 0x1c0263acc6b07ce 0x31ca63bc6090776 0x11d44cd4c7598ea 0x245642b89149337))) (q (q (w 0x1bbe37784f50e0d 0x1c0638084f50e6d 0x176263cc3bb0bfd 0x1d0a63dc6dd00a2) (w 0x2a62275c6fb09d6 0x196c3604c7d8366 0x26844d589948cb7 0x233c4ca49ab8b92)) (q (w 0x32064ca881498ff 0x5842d1830517cd 0x2b8422083d49907 0x2b82220c1610b46) (w 0xc1441783d51892 0x13340b085a31156 0x4c46204c498a6e 0x3216299872e9883))))) (q (q (q (q (w 0xec2220c5370881 0x9449b4c878726 0x23b2644c235076a 0x29aa645c3550376) (w 0xc1894c8d87ce 0xfec11a832b0296 0x62c1d48bdd092a 0x277428b828d0312)) (q (w 0x26840e986750582 0x94442685831356 0x6262c1848306f6 0x2dc43888b9d1085) (w 0xb02189cc6b18ea 0x12562c081d31872 0x210e33a8a0713b9 0xfda4d5c6750a2d))) (q (q (w 0x13a43534b718646 0xc1c1d94c398d3e 0xf5a4abc02d12ae 0x13a43994c7585ba) (w 0x13bc3a34c8f89ce 0x324e29c85829923 0x325635481690e7d 0x2d2264bca610dd5)) (q (w 0x231e53987ff118e 0x27bc53980251691 0x323c64887349933 0x1cc264dc57f1923) (w 0x13bc3744c9d89de 0x114c4bf4c9f8dc6 0x318e1478c6292ff 0x2f025c5cb8b0d2d)))) (q (q (q (w 0x116c0e984a90f66 0x265400387729943 0x328c1478ca09947 0x201c2e4840d0a6e) (w 0xfe2650c04b0c96 0x1c26f4ca58522 0x261226fc00d026e 0x281c25d4ca79922)) (q (w 0x1de63bc8bb69953 0x14dc2668ca90b45 0xed417d83d69953 0x13345e14cab8762) (w 0x32be18888f8995b 0x236635388d90d3d 0x52c4d0800503f9 0x146426d8a9902ae))) (q (q (w 0x2db434c4cb1859e 0x22cc07c84e09967 0x22ce2e48ca881f3 0x2a621bac16906e9) (w 0x52a65ac84d1372 0x55418c4cb7804a 0x2ec1d8823506ee 0x32e62488c9a8633)) (q (w 0x2e364d08b8d1531 0x93c2d18cad01a5 0x32ee1f4870c81a7 0xa6127802901a5) (w 0x1c8a069c1031229 0x13d437c491589d2 0x14443e46f98e5e 0x1a7c2ee86e3197b)))))) (q (q (q (q (q (w 0x175c65e86da997f 0x175e65f84f50d2e 0x13d439b88990c3d 0x1b6c49988a49133) (w 0x12ec26288990d2e 0x8d442188570dde 0xd4c37c85d70272 0x63c2bc813b0b92)) (q (w 0x285c0e98a6f04f2 0x31c0c48c888baf 0x6242eb857e8313 0x13ec63f813b142e) (w 0xd4c081857903e6 0x160431b45d7831e 0x74c537818b0bae 0x15e40f984fb18fe))) (q (q (w 0x85a2ebc18f0206 0x52c001864f01ce 0x28441ce80c7046a 0x63c2eb86550c6f) (w 0x175e1a981030276 0x1f82421c12b1125 0x62434a86970776 0x626040818f142e)) (q (w 0x173c0c485811389 0x62c30886a907e2 0x20455381d30582 0x15e40f988431422) (w 0x1a9a0c4c18f0206 0x18441f881891752 0x175c04085f10d52 0x40c2bc81f31086)))) (q (q (q (w 0x215c6354189831e 0x18445de86a68baf 0x1f8604085f10d52 0x83428b84971925) (w 0x22545c682090582 0x210e0c781030af2 0x40c42187e11971 0x1a8a0c4c13b0312)) (q (w 0x17c42e786a7159e 0x171c1aa86228fc3 0x184448686a29087 0x224e04086a90b9e) (w 0x1bee39884f50df5 0x186630f84f50c31 0x100634b84010d29 0x1a5a44cca690c31))) (q (q (w 0x15fa486c5f10776 0x12d428c48999132 0x120c51d8583076e 0x210a499c18f0af2) (w 0x1d124c0c4151302 0x173a3c6c5e70f1a 0x26043c649c596b6 0x102c45088428f1b)) (q (w 0x243428c84c51132 0x1d643c683b718ee 0x52a205c353031e 0x2f0c33a89070aea) (w 0x24cc20580c7046a 0x40c2bc81f30312 0x2d3c3c6440b831e 0x1e364b487368aeb))))) (q (q (q (q (w 0xd4c0c787590e96 0xdb45f58b9c9087 0x26041db85e90762 0x15d406388430fc2) (w 0x224c08181890816 0xb02205c1890206 0x32d42bc81e10412 0x15f435145799936)) (q (w 0x20435485cf0c22 0x15f43ac85788afb 0x62420584910206 0x6260838109031e) (w 0x34a205c8d90be1 0x34e0c4824f04a2 0x2e9c2dd4579818e 0x7dc2f585c30d8e))) (q (q (w 0x9440c7814b046e 0x6241278103049a 0x262c5ef457d8af2 0x192c15f824f0bae) (w 0x34c42b8579049a 0x34e081818904a2 0x24dc24184b90b05 0x1f86274873c8baf)) (q (w 0x2d346388b470bd1 0x175c03285a501be 0x7a4205857506a6 0x15f4069814b046e) (w 0x94411c818f0af2 0x6241278103049a 0xc03589fc81a7 0x34c0618313000a)))) (q (q (q (w 0x40c0c48251049e 0x217c35340d38212 0x2042f886a90d4a 0x34c2488239194e) (w 0x34e0c4824f04a2 0x6262f280510dd5 0xbe2189c5371565 0x63c4a442f9818e)) (q (w 0x15e605a897c8aeb 0x9da2bec0b31305 0x3c05342778102 0x175e391866e814f) (w 0x2832315c0810c55 0x101c19744098812 0x19be1ff8bea865f 0x3102421c47d11a5))) (q (q (w 0x14c4603485f8096 0x22662408c089127 0x246a2e5c24b0b95 0xffc22a48a18b1a) (w 0x1d6e152875a88ab 0x21e23d4c5330f51 0x30ec42045298a52 0x21e60638c349083)) (q (w 0x105a20ec4810839 0x14cc48844178262 0x8762b9821c91a7 0x28e246cc47b04f5) (w 0x30ec41c441f883e 0x244627a89c69073 0x64a284c58f0a11 0x2044ba491b88f6))))))) (q (q (w 0xac615282b09267 0x1fea451c2a31145 0x4cc1b147fb8266 0xf961ff83e486c7) (w 0x26e21ffc47510f9 0x4ac432487d909a 0x14062b1850090cb 0x29a13ac84d04e9)) (w 0x120457d40a78026 0x88604082209293 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,13466420430076284846086),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,95),(20,9335174031207864656025),(23,5050852365374812762992500056113287),(36,9334975834338937225364),(37,139104932995265),(45,7933036814230610911367),(62,1139548710609158337),(63,14362869846),(64,516155),(75,601703845423247139973876596883),(77,65289853396423623583121544),(80,481917598943272974),(83,13087727702),(104,12416393279),(105,76169447903163196956721199),(106,599228571062158454479219998854),(109,38690127764709004070862907),(117,936862534161784971),(121,14362787926),(124,9150688575523980214422),(137,531485236149411875),(138,4243237584543737667631),(139,4722884457306845331515),(140,1026942225639678146),(141,873790146729820294),(142,873792345753075846),(143,873796743799586950),(144,124806650757288),(145,14905419600110310195234),(146,873791246241448070),(147,873793445264703622),(148,873797843311214726),(155,107214464712872),(157,909359),(158,11677458478),(160,11677712430),(164,576527830432464958),(165,95668787273862),(166,100066833784966),(167,4243161012903638327354),(169,596759038434531075377449156784),(176,1139547611231748280),(178,7342335619424651501590),(181,963870386017198219),(184,11678351531),(185,95669055742090),(186,11544125578),(187,11678343306),(189,95663820357678),(192,12886392895),(196,9150512881256066572303),(204,1139516820946280621),(206,36876296268389995665547306),(207,101167351947411),(209,594269251760900024081905549337),(217,103916131229862),(218,4722884455657577889851),(235,4612231007314452668445),(237,8892357563211104788625),(240,1080963428250927248),(241,1080969475564880016),(242,1071953480082833547),(243,619045284241096699665909751958),(247,596750272947444991838423187624),(252,100067639189650),(253,133053122248883),(254,133052988022930),(255,4243215040154167599151),(256,486447588594638895),(257,7158165463547801387146),(258,58034195302167282692325440),(261,62871780364736984255660168),(265,563012080190840879),(267,824243403734728790),(268,7600761199081552543802),(270,309520977762821076142776508458),(272,517946396499173398),(274,9298023757610624966720),(289,128107534688406),(300,4612217505313207337019),(302,1139547609419391129),(303,517946396499173414),(308,6442836011),(310,74960522106096258035064984),(312,8929052894624254124201),(313,549472143847866394),(314,76171514204273408931684519),(315,549471593488007194),(317,4058639516323945988113),(320,563016481123033141),(333,138551351550108),(334,621512700768937932344320868486),(336,1085473625686335657),(339,968375087236792473),(340,7785224124124392816731),(344,4722659249834531618863),(348,98967590600800),(354,1949819),(359,1121523865061171383),(373,113256879095883),(375,14429921343),(377,113263121064070),(378,71938982410396519087276226),(379,977398781045178520),(380,118209782366271),(383,4612122903329330552849),(392,13691871370),(393,1130537113307701449),(395,1966191),(396,601704149019882718219608490137),(407,481935193277063238),(423,4612194984014454849553),(424,8892357580805304344770),(425,2064507),(428,6789226077373867409555),(430,8412670175645416308881),(432,8892357580805304238225),(433,616566986126356207178729496721),(436,7084360466806669983807),(439,1089988771392979002),(442,50476711734526233094258735),(446,133055269994707),(447,117661972979858),(448,1089988771796639890),(449,133055135768722),(450,133055269986450),(451,972895731106373779),(463,9335178533709792256157),(478,136349643120727),(479,7158165463545855164550),(480,8744783628215627874498),(481,1080970025589153966),(486,8412692696941886718105),(496,4501415429385480650778),(498,4243188036150737166358),(502,122408351372412926619615298),(503,828762947891437703),(505,1121523865061171369),(509,16913244316),(510,1126033512673812693),(511,3947882487389488463886),(512,64685132056519855172960303),(513,4501537040870077489214),(514,517964540790104138),(516,463918595744325646),(517,9150666008039900266552),(518,1139544311555612853),(523,76473782579687914745594029),(526,932346290217803914),(527,307042983687456028022492430370),(528,1094493471136735379),(535,71938244428025984411877514),(536,4612194977968013451323),(537,873799495061913738),(544,626472924476808980763803721880),(545,131957033337000),(546,136355079848104),(554,563012082338586641),(555,13429788193594314162220),(560,138554573168812),(561,131957301805227),(562,138554371711148),(580,927820695659610193),(582,1103448435065348152),(583,4722875446807511826479),(584,16913416315),(586,9261351020068693541037),(598,121503618965583),(612,1130536013192077488),(613,15906513073),(617,1139544311555875029),(619,8966135550450710519986),(623,1026919682631073959),(624,1117027414004367540),(625,828762948898177171),(626,136355885326525),(629,1117024663345487984),(640,37783396511001936975609916),(642,614091105974070521880817033383),(644,4464643554371925901368),(655,101713214709819),(660,4722929492202868924445),(672,4722929496601251242044),(691,137455330025650),(695,1135039611141693582),(696,8412526040113757872262),(698,1080969473349263407),(700,118207634554904),(702,100615448510488),(716,8781614063219014484102),(717,563012083009683516),(718,136355683942519),(719,977381183086927926),(720,508942495712141337),(721,1139547611231617208),(722,118209782169742),(723,101712409403439),(724,33249260347934903160397866),(725,80273610948710),(726,1089951383434608754),(727,7895638857495125418006),(728,133055068405939),(729,1080944184179867760),(730,623976791237723302306901311535),(731,62126769504303),(732,66497856824778177679360139),(733,702641815480746012),(734,1026942225639629000),(735,1080949679992873053),(736,941362286639046790),(737,1116972981198831736),(740,227),(741,1121523862846480534),(745,562985691509096496),(747,869293696008708198),(756,9150287705671201398812),(757,684627416971264024),(758,70427825131357038657519750),(764,9039467613147485446204),(765,10201554968),(770,98967590600806),(773,80273610948714),(774,8892402597008086761638),(778,544971292731129894),(780,117658214129692),(781,47152829736813112211234864),(789,481918149437243418),(790,819735405792378934),(791,80273610948666),(792,864771402066083904),(793,136355079839911),(794,12214329391),(795,73450176470303365899026588),(796,131950053400672),(797,80273610948698),(799,80273610948704),(801,4612167936026263920666),(802,58034859457024725688836176),(803,7896143326083057836171),(804,68725987041368),(805,1117020815122301078),(806,1135006073687965820),(807,101167351849095),(808,517946946456313882),(809,34760565381073157854027831),(810,74961296599098386415337534),(812,623996742093050396101248909480),(813,1135012665723953216),(814,1116978477884440669),(816,132505715466441),(818,131948845293658),(819,39549157744366023161490262293113553030),(820,71939498851661743459262606),(821,9187577558970179969174),(823,436899197137412125),(826,16443400371),(829,14362787959),(832,71937801674643019131871366),(867,1134987379708313724),(869,75264672261105151725215952),(887,14362271834),(889,8855013683211017109566),(890,1080977169931051089),(892,14362271850),(893,131955757604976),(894,508960090314367005),(896,138552827412599),(918,9187559528628751851687),(934,783705507583754289),(935,864786795631353905),(936,35893516906349038996672578884435828810),(937,13825351791),(938,1071970524325290126),(939,4464621029226963206169),(940,16107552879),(941,576496490189807633),(942,292188609947429303470743019567),(943,100062000971823),(944,136349643227225),(945,1117024659184681049),(946,8412544060560386654376),(947,1117012018828288152),(948,8412710711340798976150),(949,105565331505215),(950,833262149740863630),(951,38689980154717171209453627),(952,1080943082252017745),(953,824256600021844102),(954,38690127764709004070862910),(955,38690127778219802952974398),(956,9335178535360401998001),(957,6161744005855139651682),(958,100615380738099),(959,8781623074816718921863),(960,1026940026280878283),(961,589328375478400849638631948430),(962,1121502422705234089),(963,68916594069877852527411339),(964,8855139778499468304443),(965,62264402626140304176562223),(966,623960470001401362645093433406),(967,123),(968,12214345791),(969,14362288247),(970,16107036779),(971,8781582536372087013514),(972,16644751479),(973,118209245298823),(974,851243555451494426),(975,16644489335),(976,33249407921889691860066318),(977,11677474879),(978,436899197540098077),(979,3948067152569081397327),(980,3947882487940049682479),(981,1026942225236975816),(982,1135043461982617785),(983,34156212980577554080808998),(984,1116991675178483832),(985,118211527385238),(986,5050914267515486609700252560834694),(987,4464621031426389229606),(988,38690090871220856651710520),(989,8892357580805304279174),(990,101717040849042),(991,1139548161054187691),(992,4722929468561355661368),(993,9187564034427402395801),(994,963850593868234838),(995,1089988764011003926),(996,9039994568394855858318),(997,576496490458341424),(998,12885958714),(999,16913006721),(1000,12885958746),(1001,8892294527661272064134),(1002,657604169670852686),(1003,134156727763122),(1004,16778911919),(1005,8781627577866590478538),(1006,14832722058),(1007,1071970524257697930),(1008,136347428667495),(1009,139105000005852),(1010,1117005969500332110),(1011,8781442908839042203787),(1012,576496490391207965),(1013,1121530462063755417),(1014,9298280541963953766569),(1015,1139547611231781052),(1016,8781587041617827709063),(1017,136353804116064),(1018,137455262802098),(1019,9298028306845622304814),(1020,1071970522580246698),(1021,616566986126356214876518875309),(1022,139105000005820),(1023,8929048386074810925199),(1024,864771402401169472),(1025,7932924192900087103622),(1026,96217603424395),(1027,14430003350),(1028,62128917250127),(1029,113811198787734),(1030,1117025761380720704),(1031,136351656632416),(1032,1085473625686343855),(1033,2048111),(1034,1139547611231699122),(1035,9298028305192797995054),(1036,1139547611231748312),(1037,136352327802993),(1038,16644055165),(1039,16644055153),(1040,16644571265),(1041,136351656714294),(1042,117661167575174),(1043,101716839293074),(1044,1134992872366907451),(1045,85768752603197),(1046,1089956879381569597),(1047,1139547611231649980),(1048,63228831621216),(1049,8855085732007552729176),(1050,16644055142),(1051,137455262802130),(1052,72846562326912168661221510),(1053,100616656593031),(1054,972895731307430035),(1055,508960090515767313),(1056,9150670558927856730280),(1057,1121528812259319953),(1058,138005152424082),(1059,8781519474430888452238),(1060,16242098295),(1061,16644964481),(1062,16711983288),(1063,1085498366644265136),(1064,72544330804451768110547086),(1065,819754099772031039),(1066,11677851744),(1067,16912711773),(1068,4612194984015663161404),(1069,7121276478999942758446),(1070,35666521691354353029660697),(1071,9335178534260957520045),(1072,1134963187700703323),(1073,16980533486),(1074,589318098317499892950528835718),(1075,1135043461982658745),(1076,76171219038323593962684585),(1077,85772309971079),(1078,7084382987553988771984),(1079,1089970077414260850),(1080,36876591452328370553446455),(1081,477901681466575922854413811726),(1082,138554371571884),(1083,972895729025728659),(1084,7933027793832921579583),(1085,968391031765778567),(1086,76171514204273408931692711),(1087,119311374540934),(1088,9039481125597648617532),(1089,8965941874222230036614),(1090,7711671320714378879023),(1091,101167352160403),(1092,117660630130774),(1093,797207507151339576),(1094,1116998270905163831),(1095,475405851566330863492138532906),(1096,134703060787329),(1097,481939042305957930),(1098,9298244486775031799964),(1099,136351119769643),(1100,113812742463626),(1101,8781587041621451587723),(1102,1007731),(1103,1121528814205788361),(1104,4464621033075992485936),(1105,576527277119430704),(1106,32342234076958386618327066),(1107,35667111987164711735410735),(1108,1071952928111419431),(1109,9187577548526832779416),(1110,16711983320),(1111,8597124086889448800398),(1112,74962255901834066434449456),(1113,1139547611231355031),(1114,7158160953349493571718),(1115,5571448169104933314598),(1116,549472143847866410),(1117,1139548160517701813),(1118,1071960626908471438),(1119,1071952929991499918),(1120,8744306190573187645514),(1121,7785075503138874343474),(1122,4501523500931586908202),(1123,599234917775169003890102419602),(1124,1071974922707345558),(1125,563012082338488349),(1126,4722875446807444709393),(1127,15369437304),(1128,9224471048769685364950),(1129,4722897966455855734831),(1130,35666521691354353029759001),(1131,9298248997517256466510),(1132,355820107844632593),(1133,1080959577744744497),(1134,1080943079768596527),(1135,436896998114123801),(1136,1085463728873414798),(1137,1026919682631098536),(1138,16241836151),(1139,113810661916807),(1140,508966138500882511),(1141,972895730905194646),(1142,563012083009585200),(1143,7084252354570109820987),(1144,118211594215559),(1145,4243215057748501389391),(1146,4612217503663067455550),(1147,114363102478511),(1148,936862535503896711),(1149,1085485721589465289),(1150,8781442908837834244235),(1151,118761685573767),(1152,74962293218737005824442568),(1153,864795044385005724),(1154,4612109407376003186762),(1155,968389382498336903),(1156,1116998273120706712),(1157,864749956622573611),(1158,963853889651286074),(1159,623997044361407790160098787528),(1160,3948071662766516789327),(1161,9335178535358522949788),(1162,15368921207),(1163,33248374904215516744073233),(1164,100059182391339),(1165,2914864813214439653390),(1166,7084382990303103352984),(1167,9187577558973133029576),(1168,1071952929722949774),(1169,9335178535360469106861),(1170,113813011087535),(1171,1116992773347090489),(1172,623994322949643622496663617596),(1173,7637785312514188632203),(1174,9039481125597648486460),(1175,1139548160517677269),(1176,3579078218551902052378),(1177,6715110271228102172686),(1178,4722929492202801815581),(1179,968389382431228038),(1180,138551351058529),(1181,576496490391142429),(1182,36876480744838482845556778),(1183,136905573990569),(1184,118211594494102),(1185,131949650640955),(1186,16107135088),(1187,76473782584192063122358484),(1188,114363102445743),(1189,37783433399996382519738430),(1190,436900847076180033),(1191,11678310537),(1192,576496490458341432),(1193,36876591438814822623879230),(1194,8892402629997260972201),(1195,64986588856281901023961222),(1196,76171219038349435975999696),(1197,36876296263881448235851818),(1198,596759038582087010818897346733),(1199,824256598411174023),(1200,1139544862452711644),(1201,136903225057464),(1202,1071971074416271499),(1203,1982587),(1204,38690127778218153685532734),(1205,1071971074416623761),(1206,8929021365024385925136),(1207,71938244396500787288752267),(1208,33249039131134402605752334),(1209,968375087236792467),(1211,4722929486155689451608),(1212,8818512056613516525702),(1213,97318457368710),(1215,316950433490448341207379353691),(1218,4722915986901679194159),(1219,1135041812513890484),(1220,113809789468811),(1222,9187577559523492823249),(1223,98967590600810),(1224,38690238445171796456726590),(1225,13825335343),(1226,1026919683100868776),(1227,7969961829224957935810),(1228,1071971074416656519),(1229,74961296725202474583728175),(1230,136355549028417),(1231,109413756493959),(1232,828762948696916136),(1233,343046003006897066381027820848567604052162),(1234,517963990832963654),(1235,824256049930616982),(1236,950360688727310483),(1237,1121523864725553331),(1238,8781587041620982030471),(1239,4722803383716721319953),(1240,4722929486155488100432),(1241,1139547611231781084),(1242,623997044324460250020454170818),(1243,131957033336999),(1245,1139547609419415733),(1246,74961333870937287085834423),(1247,1135039060446134318),(1248,4464548950739855573017),(1249,977351494393905244),(1250,8855085727059549028410),(1252,3468402267055859392541),(1253,11677458487),(1254,10403127431),(1255,9224471048769685340372),(1256,9335174031211018780849),(1257,1049444828667314345),(1258,1085498367919128681),(1259,62266099870727869073277062),(1260,534855082416361340200658010191),(1261,8412584591307564245127),(1262,1121530462130938039),(1263,576529478290464856),(1264,4501442453732627988506),(1265,576529476142719032),(1266,4888650044064862661540323073261762),(1267,36876185524866912287866959),(1268,8892402621749313249456),(1269,4243165518152532975645),(1270,828762948696940718),(1271,116010759078035),(1272,563003284097818672),(1273,3800425643785434161174),(1274,137454323122290),(1275,626472622171621151705392586952),(1276,9224466535823403532434),(1277,4722897966455654572094),(1279,1071971074416672966),(1280,564559297937638673671957897362),(1281,1071971074416656523),(1282,9335178535360402260172),(1283,14564352151),(1284,38690127728674708889518135),(1285,1126033504149856307),(1287,1126034063569346611),(1288,133603012305043),(1289,71938982405888517386354822),(1290,38689980154724318236360763),(1291,16779190479),(1292,3468402267055859392538),(1293,133054732394574),(1294,3468402267056396263453),(1295,8781614063769106317451),(1296,71938982410396519154385035),(1297,71938982410396519221493954),(1298,9224466535821390307475),(1299,927840490828922958),(1300,563003286044147741),(1301,549472143847800858),(1302,5755960665082306428986),(1303,36876480744838482845556810),(1304,833236304170303536),(1305,4381495706021261461097490666356870),(1306,76473745650139080577949864),(1307,9187564044322335940742),(1309,72543149884024840413495384),(1310,1116992773615968284),(1311,1089987672217673902),(1312,8781582520977380950155),(1313,118211594018951),(1314,8781582524825738797191),(1315,63775338472162517446254671),(1316,302092130261716851470801526863),(1317,118761685926041),(1318,9335079443521531822237),(1319,7785075489943191248970),(1320,995414823251222622),(1321,534855081235517508008307933255),(1322,1089989871509602502),(1323,1085498367919333575),(1324,1085498367919333552),(1325,76171514204269013099806900),(1326,1071971074416681099),(1327,100617260572735),(1328,4722875442960160981071),(1329,1094493471136465043),(1330,133055471313042),(1331,32342344752912631104413710),(1333,62128917282895),(1334,972895730502123655),(1335,1121502422705299632),(1336,9335178535360469369037),(1337,1089971726278901906),(1338,1026938926433427591),(1339,131955220668463),(1340,9187505488733838868674),(1341,9187505488733100589209),(1342,1139547610493149365),(1343,1121529912375042229),(1344,1121523865061089449),(1345,1121523865061040297),(1346,1121523863249158325),(1347,6973661989615036383370),(1348,4243233079294842822703),(1349,9039931532844889342146),(1350,97315168198715),(1351,626473226745202416263586521282),(1352,8892402627796627038377),(1353,9335178535360200933549),(1354,139104530342095),(1355,68723839295544),(1356,1089972277175812262),(1357,1139547611030290645),(1358,116009685147786),(1359,105561371533376),(1360,4722884455657577889854),(1361,1121529362552316105),(1362,8781587041621250498699),(1364,121509726724252),(1365,941365585509941441),(1366,5050924164386044802047296578371692),(1367,103916064104594),(1368,4722915986902753198139),(1370,76473450488747293545136322),(1371,1044952773643403353),(1372,53332488683583),(1373,972895730904776839),(1374,98967590600794),(1375,12214820918),(1376,563003285842886721),(1377,819741454247182390),(1378,7600923328665922953231),(1379,8966086007002491936902),(1380,563003285641355293),(1381,563016480385097753),(1382,71939498950755776856178823),(1383,4464621025928226742289),(1384,968374534997622918),(1385,576514084456497177),(1386,4722875425365827223599),(1387,3579091738698311016477),(1388,576527830432464955),(1389,6715258910908740976686),(1390,36876296268389996135407695),(1391,4501442453182267760666),(1392,1126033512673779925),(1393,37783433390982036036526140),(1394,113811198754843),(1395,72846562331414117410455694),(1396,8892402596458196713614),(1397,119311374639250),(1398,131953610055734),(1399,7637771797866612899974),(1400,1071952929722843274),(1401,9003105606938620502163),(1402,626469599377254082491616452780),(1403,12214722614),(1404,8892402596457726746766),(1406,8781582535822331199626),(1407,576514084523597841),(1408,128105319817350),(1409,133602945056915),(1410,8892402629995650326701),(1411,4612167953619255418909),(1412,128106460790951),(1413,3948026620722459303962),(1414,9335178530958865768627),(1415,8781582524275915833486),(1416,292184981509560804576304766998),(1417,1117025214578155693),(1418,576529478290464848),(1419,563016478237351991),(1420,563012080190840849),(1421,626472924550663518751311913154),(1422,797190464721084445),(1423,71938982405875323246821510),(1424,116010692018355),(1425,968356942811578464),(1426,873796744135131270),(1427,8781474434034353389703),(1428,71938244391981243870298246),(1429,12886327359),(1430,9224466535823135129746),(1431,7637771797865606267014),(1432,8781582533072008626314),(1433,136904567341208),(1434,8892127876879786115216),(1435,12214550591),(1436,9187577559522083479729),(1437,13893132463),(1438,7489927593560938135594),(1439,1121529912375124149),(1440,74961296599098386415337531),(1441,4501523500931586908186),(1442,6530642832140206948390),(1444,8929048386074810925190),(1445,71939498793112749145948328),(1447,136353804386393),(1448,1103483076057931942),(1449,819708464736944157),(1450,132503567720617),(1451,6752183951195412414550),(1452,133055739748507),(1454,1134975281925840971),(1455,864790096045736000),(1456,72844938756707061037490322),(1457,302092130261712345671345496106),(1458,864787345521631296),(1459,1085464278964977830),(1460,968374537145409671),(1461,9298244511517264707756),(1462,85768148836410),(1463,1071958427885191337),(1464,138553297895633),(1465,34760196392146287500435482),(1466,121510397894802),(1467,824250001677009043),(1468,8892204438074592379026),(1469,927827290380263451),(1470,1099011915781783730),(1471,1139516820879220912),(1472,1089956879381831773),(1473,1085473625216540847),(1474,1134992874514653275),(1475,1139547061341249709),(1476,8707655931444491026493),(1477,14362304598),(1478,8929052894624254116008),(1479,1117024659184238648),(1480,98967590600762),(1481,7084360467906450227263),(1482,968374534997680271),(1483,73147945137009541317279878),(1484,544751652661578232786224021644),(1485,8929273571555952459945),(1486,1116976276981891161),(1487,118210855911559),(1488,510089935692546072168654520454),(1489,128105319817359),(1490,100067235856447),(1493,8597155634079757615298),(1494,544999332492337208),(1495,819750799357239312),(1496,4722897968105123438651),(1497,8929048386624566739079),(1498,932353986262057098),(1499,9335178535360401997996),(1500,7195099482442733838508),(1501,8375371309099063795754),(1503,3578961118364252373021),(1504,626473226450018471840713294012),(1505,1121530463741477031),(1506,959381633421082768),(1507,6789226075725338370219),(1508,8781442908838975332518),(1509,130854300278953),(1510,74962293209714411527602344),(1511,53332488683585),(1512,436884902144081976),(1513,9335174027362191507637),(1514,589322027769171531459642908838),(1515,4243246590093725286470),(1516,73147982048515389874880712),(1517,9335178535359059763357),(1518,9187505488733570433170),(1519,1085495067505451184),(1520,16913465473),(1521,76473561164692741804105885),(1522,1121502422369714342),(1523,1076488417939357864),(1524,1116976276444995642),(1526,4722897970854976274491),(1527,119311374590104),(1528,113263121064075),(1529,68723839295536),(1530,517963990832963606),(1531,1094492919233421465),(1532,4501419935184466886730),(1533,8255176763),(1534,13825212491),(1535,16779190447),(1536,544988887534731344),(1537,1080977168656080974),(1538,436899197540114461),(1541,75264524673640662379733168),(1542,4722897968105995878459),(1543,36876480686282340498366493),(1544,10470252679),(1545,85771974459527),(1546,869294791224598582),(1547,5132038958098465443771321981173928),(1548,9150512902143969075257),(1549,9298086833846011830353),(1550,1071987015254663334),(1551,869298094457921712),(1552,15906463915),(1553,576525631207882811),(1554,71938982405873124223574150),(1555,576496490458251311),(1556,1080962878159519856),(1557,9298244511517264814256),(1558,138545579434077),(1559,9224471048769685102774),(1560,1121529913448792245),(1561,58034859384967681742323806),(1563,7084252339178893434944),(1564,16643973178),(1565,132507124932784),(1566,1026919682966642856),(1567,12214788211),(1569,869262905857409130),(1570,74960116007477669004034110),(1571,43525867900618074002939951),(1572,626472924476754926023403176088),(1573,136347495292971),(1574,136351656632410),(1575,16644006008),(1576,9335169500120178032760),(1577,9335178535360402038965),(1578,1007718),(1579,138554572284001),(1580,131948911910955),(1581,7986897002),(1582,9297735538780486221886),(1583,136351656632378),(1584,8892402629995583348912),(1585,1139543209829400749),(1586,1117024661198004336),(1587,100065759649816),(1588,1080925489059192903),(1590,1116976276981882938),(1591,1139547609419407541),(1592,9298275989428407902297),(1593,623984044792780619264933191768),(1594,1117012018358452376),(1595,9298122867041077305433),(1596,684603224963620951),(1597,927820694115704847),(1598,1089975026022015142),(1599,6789212565475876470904),(1600,626472924476817994559859818664),(1601,76473745663680117640462504),(1602,8255225915),(1603,1103500120501665942),(1604,7933045820878902190230),(1605,4612194984015662800913),(1606,563012082338586703),(1607,16241336439),(1608,16644980855),(1609,16913416430),(1610,138546786983979),(1611,614080523888165746706309955672),(1612,8929174500610487468182),(1613,74962329616766514150228030),(1614,131949382230128),(1615,133054732361806),(1616,42041764588987667476736490867946487958),(1617,68915524037108442636550294),(1618,9335047913376606331069),(1619,74962329616766513076224047),(1620,9335174031210079256727),(1621,9150553451042148909206),(1622,9335174031211018780839),(1623,7674777891947433508999),(1624,626472924439870445075238936750),(1625,10469744698),(1626,76171514204273408931717300),(1627,109413085282471),(1629,1089933788496764957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1502450c46b1141 0x101c58545418b12 0x1ea604087a8880f 0x24ca4bac081177d) (w 0x164445149338276 0x54e61d81529147 0x14021b1c1d506c5 0x120458f45018aee)) (q (w 0x260616c8bc492fb 0x47a45ac0c31169 0xfa42e3498380ca 0x10442df883f0bb2) (w 0x262e0c188e28b8f 0x32ca4dcc0e115bd 0x266c4e3c4111562 0x2d3c081859d12ce))) (q (q (w 0x1604252459d820e 0x171a20bc45b082e 0x171a4cdc1090206 0x9440818cb1076e) (w 0x34c2ce804b0212 0x78460f459d831e 0x2d044e245c78516 0x4240838b4f08ce)) (q (w 0x27f6069859d10c6 0x27144fe85331065 0x20ce0838b4f0212 0x14cc5c58c470dc9) (w 0x14dc50b84011682 0x1674431810908ce 0x1102200c83301a6 0x944419cc490b92)))) (q (q (q (w 0x34c2ce81070802 0x16763378b9c8803 0x17a463683b106da 0x40c063899b076e) (w 0x17724cdc401020e 0x31b24e2c5e509d2 0x2e6a2cec5e90b3a 0x17a6325812d049a)) (q (w 0x16c611985b11911 0xaec65184270ab1 0x27f607c85b1049a 0x307c11984931619) (w 0x217c4fe82470516 0x17a403e8583142e 0x9cc07086208927 0x13a430f45e991a6))) (q (q (w 0x17a62f489b90c4e 0x17a43848c7b07fd 0x16743c782190102 0x12dc09c891304f2) (w 0x14dc119823503d2 0x8661b685c909a6 0xaec65084291225 0x285c6558219049a)) (q (w 0x1724249853709a6 0x266c08381090206 0x63c0698401018e 0x160c2a48a6e8433) (w 0x2f0c5c6833d02a2 0x24c2d28ba1076a 0x7f4002800b011e 0x8d4119839d014e))))) (q (q (q (q (w 0x12c2e380c704a2 0x12c11a8cad0212 0x34c0c7821904a2 0x1c5a069c401018e) (w 0x2ac434d421988a6 0x63c42a8353067b 0x124e06987f30803 0x1c642378bed0d35)) (q (w 0x10d4254459d8e36 0x2154295833c8bd3 0x1c6c3f9818f0e2e 0x285438b499b81a6) (w 0x119c34d808113fb 0x1fcc249899b10c6 0x6ec1a7449381a6 0x173c29a85d8869f))) (q (q (w 0x1c7c291833c9337 0x34c0c788550e36 0x148c025859c8a47 0x1002291c0d30926) (w 0xa4419440181a6 0x124c12885230802 0xa427a87148053 0x12ea014c0d30de2)) (q (w 0x114c45044018596 0x148e55886a28927 0x1a5a2cecab10d51 0x384314483397d2) (w 0x1a641f58610941b 0x28e64b3857e942b 0x29a6354859b0d41 0x1ee65f487b90d3d)))) (q (q (q (w 0x1c1a553c08118b9 0x69a559c61f01c2 0x40c14f4adf81f6 0x173c41f869a853f) (w 0x1a6a57dc0810d46 0x2bec585c6970772 0x11dc3734b0d8102 0x1cd258fc7530e62)) (q (w 0x2d06353874301b6 0x1a9a5a3c3b917e9 0x75c3084b4d9562 0x20434b86a90d36) (w 0x1cec238873283af 0x1cfc23887368e67 0x196632c884096b7 0x2e2e38a84770dbd))) (q (q (w 0x2e86420818b0cb1 0x6c42eb8493131d 0x1bca249c1c51852 0x5040e58afb0f1e) (w 0x41c5a787990052 0x1a5c3dc86a28baf 0x15fc3cc80810d4e 0xd4c1608239049e)) (q (w 0x1ee618b87990bae 0x1a540a1848117a9 0xa2414688e91722 0x114c34981d70d36) (w 0x20435086a30d52 0x1a9c351869f086e 0xa40a085d70102 0xd4c2bf87b90576)))))) (q (q (q (q (q (w 0x2e820ebc3170f32 0x11fc0e68811112a 0x1a6c53386948baf 0x1a64084806f0b9e) (w 0x15fc02780810d42 0x60c0d583530f32 0x91c1268b4b1082 0x11fc0e68c3b0bae)) (q (w 0x19640ab860c8f73 0x1ee2306c47f16d6 0x11c434f47b98206 0x11c43104a678d42) (w 0x11c43844ba18c3e 0x24d45d04ba78e0e 0x299c0818ba716b6 0x183458984510f72))) (q (q (w 0x75c0148141039a 0x175c146860c8053 0x5040e681d79022 0xb1c16a89bc8baf) (w 0x124e0df84928f73 0x26f654c81511719 0x124e0c784930fed 0x2040a080d30d35)) (q (w 0x120447486948fef 0x324592869b03ca 0x1a4c0a18231046a 0x2ef650a85429753) (w 0x9e45d48b91051a 0x10dc1a984930582 0x20435486a108a6 0x2282249c0290fee)))) (q (q (q (w 0x2ef23fbc4530362 0x1fdc16082790512 0x1a8422983530926 0xc5c2bf80810d52) (w 0x96434f428986a6 0xa2618b82890e6e 0xa0c09183ed0e29 0x10ec21c853f0a7a)) (q (w 0x1c84366864109fa 0x1c1a091c28109d2 0x1c52140c52907d6 0x43c2ff85dd159e) (w 0x48c2454283821a 0x6c422984e90d3e 0x1c1a091c4e90e5e 0x166c38a83ed87ce))) (q (q (w 0x1cbc09182c104f2 0xc5c14484e90e6e 0x13a4291412386a6 0xc5c09182898e62) (w 0x8e45c7412386a6 0xc5c12c8123049e 0x48e1a983170b3a 0x13a414082830c3d)) (q (w 0x1cbc22984e90d3e 0xa2409184e90e6e 0x14a2091c353062e 0x1c3a140c6270cba) (w 0x17943a5871d08aa 0xa043534283821e 0x1d2c3a1873d08a6 0xa0414187428503))))) (q (q (q (q (w 0x283c50e41238246 0x4b4138428184e6 0xa340df82c084e3 0xa2627482588507) (w 0x1c5438b84e911a5 0x1c740a080d30d36 0x28221cc14101a6 0x11cc371443b8362)) (q (w 0x124e23f8c928917 0x10e227ec24d04e1 0x1302249c1230926 0x1ecc1718377190e) (w 0x89c403864b094e 0x2c4c22e8c1d0456 0x175c2e4860d049a 0x30ec0c780290926))) (q (q (w 0x48c21c847f039a 0x48e21b88cc8053 0x124e0408b0d0d4d 0xc5c3cc81090afe) (w 0x42451d452392ce 0x14a44fe869a8a53 0x4240838b4f0926 0x218c24083170f32)) (q (w 0x124e01485230872 0x1c6a291cbc90351 0x1a8a294c69b0a5e 0x14bc353453d8a5e) (w 0x167658586a68a7f 0x1d5a2ebc1cb15f5 0x1a6c5c881990472 0x18362f886a70d3e)))) (q (q (q (w 0x2e44306824f0331 0xa404085d716fe 0x32442bf843909fa 0x1d0408b86a28baf) (w 0xc5c4b385d70e62 0x1a6c53086948baf 0x218c24086f30102 0x183601484390bae)) (q (w 0x1832320cbfb0d35 0x2984371460d8f1e 0x10e42eb88630902 0x13a464b464b8052) (w 0x175c43184810c96 0x192e30680290872 0x197638a84e90e39 0x16fa306c60d0c96))) (q (q (w 0x104420a86f5021e 0x218c240860d0e32 0x175e01484390bae 0xa9c1d881e91185) (w 0x17c420d80bb049e 0x259c352869f0d42 0xedc18b83c51562 0x124c4b38c910bae)) (q (w 0x259c6488317067a 0xc5c6488967169a 0xc640cc8b908c1b 0x2ac42f8824f021a) (w 0xcf401483b7078a 0xc640cc8994867b 0x1d84127810d054e 0x2d3218cc3b70e46))))))) (q (q (q (q (q (q (w 0x189a19ec78f067a 0x1bac38786fd0206 0xc6419e84e90e3a 0x1834431840d0902) (w 0x10e424985c9062e 0x1d0218cc5d70052 0x50c5508c29081a 0x2ec1278199046a)) (q (w 0x1ce435187630102 0x175c18c85c90e62 0x93e01484390926 0x2bd218cc0e1080d) (w 0x73423f8b871876 0xa6014824f0872 0x1dea127c0511235 0xb2c3dc433d8832))) (q (q (w 0x20464d441985a2 0x124e0a181e48873 0x32aa2ebc1f712e5 0x7dc06084bf0726) (w 0x1952306c37b0842 0x16da325c73508d6 0x9fc2a046cd848a 0x1d5e12287568e43)) (q (w 0x1a44351869f0be2 0xd123b1c0290102 0x16aa030c0611426 0x27023bdc5b308d6) (w 0x1cdc35b85ff04fe 0xd4c3798c3909d2 0x2d5a379c7630052 0x6f445847638176)))) (q (q (q (w 0x29ca3dcc1050b9e 0x2bea3fbc2370126 0xa2434848a1820a 0x1ada144c6b70d82) (w 0x192434c48b192d2 0x13a41f685009187 0x1e34461827f0afe 0x22841a983171162)) (q (w 0x1eda1f6c0290de6 0x1a7c11a86a10272 0xb9404080d10d46 0x1c1a3c6c0bb0766) (w 0x13a427f827f15c6 0x13fe1a9857f1872 0x15fc27f84e90e6d 0xd2c19742898512))) (q (q (w 0xd4c18b828889ff 0xedc1dc807f0f1a 0xa2601486f307da 0x1c2c274831711e9) (w 0x1e3414487450e62 0xfb41db83b900fe 0x2ca2144c0290de6 0x17408843ed9676)) (q (w 0x17c4122840a8de7 0x20434888a10102 0x1ee4636440b8052 0xa4348840b0102) (w 0x102e04086a30102 0x17123c6ca9f0d71 0x1ede2db883f048a 0x1ae2366c6cd0bfd))))) (q (q (q (q (w 0x1a444b487b98a66 0x230e3ac86b71143 0x16dc12285fb12d1 0x1c1c602861e93fb) (w 0x1edc08089fd141f 0xa40638b4f1186 0x2cc205817b0eb2 0x200409185d0943b)) (q (w 0xf142fd41238d6e 0x1ede27487b70afe 0x1ede3db87610829 0x191434f89750c3d) (w 0x5ec09187b701fe 0x14c03286f50e9e 0x2c3ac802901fa 0x1b344fe817a8247))) (q (q (w 0x1e3c4a9464582f6 0x102c09146cd89d2 0xa44504123943a 0x1d6420580290d6e) (w 0x18bc29a863a8e9f 0x28b429a861a8c77 0x9144cd85fb0216 0x25a40dc85b7107e)) (q (w 0x108431d461b82f6 0xedc1dc807f12ce 0x186e01489690c36 0x14dc30681f7012d) (w 0x1dbc3c98c8f0182 0x108204bc7070d3e 0x30143c98c8f076e 0x1c1c04b861f12a6)))) (q (q (q (w 0x186c34f85ab190a 0x1d3c09187590512 0x42c3b840978816 0x301430f8645082a) (w 0xa446189690e0e 0x9da085c40b0eb2 0x48e3b9816903d2 0x1d8403f80bb0e5e)) (q (w 0x25a434f810b0772 0x25c06f817b0eb2 0x315204bc0290816 0x230c3ac80970d9a) (w 0x1fa04bc0290816 0x42e1db83b90762 0x102c3ac894312d1 0x25e04b87310d46))) (q (q (w 0x1adc34887b90ee9 0x31543ab85fa8c37 0x1e6430d83170afe 0x18c07e85a50166) (w 0x186e04b840b0052 0x22c42bf84e9141d 0x1dc420946458052 0x187c383810507d2)) (q (w 0x39432289690ec2 0x1b3624083468c8b 0x1e3c30d840b0c89 0x1d8c2f5461b862e) (w 0x183406b80948c8b 0x7dc1bd84210bae 0x3042bf8c8f0a6e 0xa244b485ab0caa)))))) (q (q (q (q (q (w 0xada306c61b0816 0x1832243c415090e 0x334137460d862e 0x19141df81250252) (w 0x1a52066c39d0832 0x1e3c30646458a5e 0x16ac3bd89688c1b 0x1d8661b86b08e9f)) (q (w 0x1dc4371848100c1 0x42c6008a610692 0x18343a780910112 0x102c04b861b0eee) (w 0x121c2bf40618052 0x121c4318c8e890f 0x1844b989790472 0x24408587770d6e))) (q (q (w 0xa43a7808f0112 0x186c04b840b0512 0xcf426140618c1a 0x148421b8967046e) (w 0x24462a856b0ada 0x18431d808f0112 0x25a2030c61b0c1a 0x102c0308731062e)) (q (w 0x1dd2030c061128a 0x1d0c04bc66d054a 0x25d2144c0290d7e 0xcf6353866d0372) (w 0x1bac466842b0329 0x16942f2804f00ca 0x6e4152846b0202 0xa243cc80290d7e)))) (q (q (q (w 0xcf431387350cda 0x1843a180290d7e 0xa404b86be8513 0x32440608882812f) (w 0xa242e180970f32 0x25e03087350e86 0x1692144c0611681 0x1e6404b840b80c6)) (q (w 0x2f440542898512 0x2043258742890f 0x9ba2b6c0610d4e 0x2540a1821101ae) (w 0xdec2eb8421046e 0x326c06bc0c103ee 0x20414485c30ada 0x11ac01480970d4e))) (q (q (w 0x25e03087430e6a 0x25e04b8061189d 0xa2635380810c95 0x1bac2408b1d0355) (w 0x394313833d0dfa 0xf401b80290d7e 0x1d0c04b870f0d4e 0x14dc433433d80c2)) (q (w 0x17242b6c4c30982 0xec406d89731922 0x23c39a87430512 0xcf42e180910112) (w 0x313c03086a7012e 0xd5c026406180c2 0x1adc23886b8809b 0x36e0208aa4812f))))) (q (q (q (q (w 0x2d6a144c05511c1 0x182a19ec57f12ee 0x1ae2306c5ab08e2 0x186e35b86bd1542) (w 0x186c15b81b11071 0x1d3e4b487068c97 0x3f41b880a90745 0x102c031807f0b3a)) (q (w 0xa40408b2b0d4a 0x11f41a347639922 0x5043b18ca68edf 0x1dde5cb89368eeb) (w 0x1ccc5a380a91009 0x1d8c205807f0afe 0x1d8e01487751922 0x70c06e82490019))) (q (q (w 0x11fc14481ab0056 0xa459586548eeb 0xb8a32ac1410276 0xa4619477b93ee) (w 0x14023dbc1410276 0x1ee61f3850184fe 0x13c2ee81b71235 0x26e430f85a50202)) (q (w 0x11f449b86e306da 0x1adc03080c710c6 0x1ee439b81690052 0x30e427486b70e5e) (w 0x50459586550f6e 0x2ae232ac7630052 0xf9c2bf840b0b3a 0x11fc4318a670d52)))) (q (q (q (w 0x2041dc833c9073 0xcf4205807e867b 0x11fc43180291072 0x1adc3dc8736867b) (w 0x218c19e8c3909d2 0x184014865508fe 0x1942d2433d8ec6 0x124e0e484928cab)) (q (w 0x4ec0148b2b1935 0x27bc26147638282 0x15b4210483983ee 0x3342eb81f713de) (w 0x17243b187b70f26 0x2eb23c9c33d0052 0x1aa42638541055e 0x15fc04086910d4a))) (q (q (w 0x18bc243836e855f 0xc7c480436f8102 0x27fc19f82d705be 0xee41b78c9a898f) (w 0xa419e879300fe 0x11dc24386e486df 0x18343c9854188e2 0x121c37147b7867a)) (q (w 0x18343db872f08e6 0xdbe3c9833d06de 0x1ab23dbc9770d51 0x121c37688d70e42) (w 0x1924354472188ee 0x324401482ae90cf 0xf9c3908736855f 0xabc01488670822)))))))) (q (q (q (q (q (q (q (w 0x1c862438878855f 0x3346488a670afe 0x1e4c1b784390052 0xd5c3bd4439867a) (w 0x2d54138477b85ba 0xe5404a81f10c0a 0x1dec17183790762 0x1cbc23986e31192)) (q (w 0x2e1c21c85410e46 0x1064030847f055e 0x1e4c19e80cd0182 0x1a8204ac36f0052) (w 0x1a7c35287211542 0xabc040864a855f 0x1fdc4b986330472 0x42c1d983790126))) (q (q (w 0x3340608095076e 0x11fc19e802906de 0x1eda04ac0610f26 0xabe030847f10c6) (w 0x1bb21b7c6490d8d 0x2ac423b8977090e 0xcf4157879906de 0x18423f809510c6)) (q (w 0x25dc39b42af8f26 0x18423f8863055e 0x332157c793012a 0xee415740d781ae) (w 0x1e4c04a80d700fe 0x157a04ac029067a 0xabe0fe820d0412 0x2e9c34c80810e9d)))) (q (q (q (w 0x7240a181a8867b 0x25419e443988fe 0x3ec21740958f1e 0x192e4c281408a83) (w 0x2d22390c0931351 0x9f4515474f93de 0x1adc28087368f27 0x1cba280cc3909d2)) (q (w 0xd4419f448b8916 0x2ffc24887628f6f 0x1f12248c53900c2 0x259c4e34763819a) (w 0x30145d047c59922 0xa410287c5174e 0x18bc3068ab0840b 0x324404a820501ca))) (q (q (w 0x11dc372420592ce 0x442245c48b08e2 0xa24170838f0eea 0xe0c0a1847d0eaa) (w 0xfc01b803d01ca 0x42c53987771692 0x1fc1db80c70ec6 0x18401482050772)) (q (w 0x2dcc308410b812a 0x15fc04086a50d32 0x8164b38c9100fe 0x3640ba88e10221) (w 0x1dcc1d88b8700de 0x23c0058973126e 0x36607180910112 0x1ccc5338c0f1741))))) (q (q (q (q (w 0x36403f8205174e 0x124406f806101c6 0xa404a810b12ce 0xfc01b859881b3) (w 0x1a4408a86bc8217 0x192a102c6b90d6e 0x31ca248cb2b0f1e 0xdbc01e82890216)) (q (w 0x8e4284428988fe 0x2442608233098a 0x218c144808f0112 0x1fc1dc849108fe) (w 0x1840148799067a 0x1e3c2e480d9012a 0xa2601484908113 0x13a439780c70245))) (q (q (w 0x25406f82891872 0x48e3c781410112 0xa261b481f305f1 0x15fc5d3864916b5) (w 0x2184383433d8f1e 0x31c21b7c4e90a02 0x25a1dcc64d17ee 0xee42bf8a6713e2)) (q (w 0x2d840d88289067a 0xdc01e84930356 0x10643c78095019a 0x11fc431836f0112) (w 0xa403080d90246 0x3362b68972806f 0xdc04780910842 0x172406c80950112)))) (q (q (q (w 0x1ae45b186ac806f 0x326a044c6bd0d62 0xa435f82a5189e 0xdc39a866d08f2) (w 0x1bac0c4891a812b 0x1d2c431847d112e 0x6dc04a86a713e2 0x19b415280610bca)) (q (w 0x36601480370d7e 0x16943138b4f15ad 0x3640298101020a 0x170c38780290d7e) (w 0x19243a54053806e 0x2d3c1f2874710c6 0x201437f80a90166 0x170c029847f0816))) (q (q (w 0x14e01b870f00c2 0x14c05e88830129 0x1d1c2968b4c812b 0xdc39a84771922) (w 0x1a9c3cc8aa681b3 0x11dc06c80d710c6 0x25423f84870dd6 0x18438780530016)) (q (w 0x14e01480370e6a 0x256159877d04e5 0x131a06bc2450eb5 0x1bc1f640d988fa) (w 0xec1a241238902 0x19a43f3800c8513 0xdbe0f984d6867b 0xcfa1dcc0a301e9)))))) (q (q (q (q (q (w 0xeba19fc2c70592 0x9ba1f2c2cb058e 0x47c1df82370166 0x47e09481250236) (w 0x1282092c08f0b49 0xbca1f6c425084e 0x2c64338441985fa 0x1c9a243c68f0b9a)) (q (w 0x2fc53144918b6e 0x135e0018310898f 0x12f2280c5f90a29 0x142628c893f123a) (w 0x882296c1691455 0x4c596456d8156 0x1f022e1c2cd0596 0x1ac07e45f9847e))) (q (q (w 0x1d8e27686868c97 0x179c3768c95049d 0x1dd64468672849f 0x246a3beca0d0e21) (w 0x6c1d947c182d2 0x148428047c5803e 0x1f9e49382b28a03 0xecc25c8633046d)) (q (w 0x161c3a148618762 0x13a437145858b0a 0x2c6435848678dd6 0x27c2441c5d90e16) (w 0xc8c19484a50362 0x14045d5838b07ee 0x17dc13f89c10dd6 0x16041f186df0d5a)))) (q (q (q (w 0x1aca280c0810a6e 0x17de35f85f31596 0x2042fb827f0fcd 0x31c43045f78f9e) (w 0x1ac45ce8bce8fcf 0x1f9c2fb88618e06 0x13dc35b45f78a6e 0x644f347e78ce6)) (q (w 0x1c5c4f886b8911b 0xecc3e282f29143 0x2282179c0c70b4a 0x282438347c5911a) (w 0x6c417987c50cfa 0xe2c1fb8329094a 0x10f4245899706da 0xf8c1f689590bee))) (q (q (w 0x3bc04085810a42 0x40c07f85010f9e 0x140600c853707f6 0x404280898116e1) (w 0x27ea280c53707f6 0x294c19745f789ee 0xcbe00c830d0a42 0x1cfc38f83e31836)) (q (w 0x140408087110dda 0x24a2280c53707f6 0x22c63e786ad04fe 0x1c64461cb190bb5) (w 0x1bd419748cd8d66 0x6f445048cd919a 0x233435c87390bbe 0x148445881011106))))) (q (q (q (q (w 0x1acc21887189107 0x22861a5832e8863 0x14041fd83e31105 0x22843a248838a6e) (w 0x1c7c39f86ed0e22 0x140429b83e31106 0x220e08183fa8a03 0x140628088a18a6e)) (q (w 0x173a197c34d065d 0xfec1f1832f0202 0x1a6c35086950d32 0x54a197c5370a02) (w 0x1c7c3598323151a 0xcbc1c8858107ee 0x37c20345018a6e 0xf8c218871e9163))) (q (q (w 0x2722280c5010a6e 0x228428048cd8032 0x96600c82588a03 0x6446bc93914a1) (w 0x24e600c89c29253 0x14dc2808929065d 0x24a600c84108a03 0x14023b1c7630e79)) (q (w 0x104434d45019142 0x162c19783b707c6 0x14dc28086a90d22 0xfda197c8a10032) (w 0x14dc19782d505a6 0xcbe4338ab085ab 0x140600c80811321 0x1764450c16911b1)))) (q (q (q (w 0x175617f85d49287 0xb641fb49538202 0x254c1fd497785ae 0xb545ff81410dbe) (w 0x17724a9c6ad0032 0x6dc2ef85cd0bee 0x1c223e2c0810f8a 0xbcc1b687c51286)) (q (w 0xf8c0778101132e 0x1f3c4bb83fb06a6 0xb545ff814112a6 0x282c1ed47c58032) (w 0xc340b487a9089e 0x644d749438032 0x261608085d092f3 0x1f3c1fd83e312f2))) (q (q (w 0x1f164a987c50d66 0x10441e280ff0be5 0x6435f86b30f9e 0xfec08187c492a7) (w 0x179c0db824e8f8b 0x291c39f424f8102 0x1f143768711132e 0x644bb835307c6)) (q (w 0x1ab423986b88f8b 0x1c2423986dc9353 0x26e619189e8935f 0x270636f84070e2d) (w 0x252a4e1c4f70cf9 0x10fc540494b8032 0x1afc27486b6938f 0x2c7c2c28aa693d3))))))) (q (q (q (q (q (q (w 0x166c3b149f78032 0x3bc17949fd98ca 0x9fc1f189fd1413 0x254c4fb897707f6) (w 0x254e3e283fb07c6 0xa43cf87c513ed 0x644a987c50b0a 0x254e1bd81f88b0b)) (q (w 0x27de3e28b1f0a01 0x27f639c83190c45 0x282e37184f70cf1 0x283639784f70d0d) (w 0x209a3f3c27f0fcd 0xf8c4964a0f8116 0x16143e28353123e 0x265c1c583f705be))) (q (q (w 0x27dc50487e712ee 0xa9a2c2c97707f6 0x22b448f42a784ae 0x161c2c586ba8fcf) (w 0x161644187c50b0a 0x12ec25e825b12a5 0x1a2248fc9dd0a32 0x1732496c73109ee)) (q (w 0x12b4381497789ee 0x1f142c2870b0dba 0x104e00c8412895b 0x1cfc18680190ea1) (w 0x1c441a983e30e3e 0x12b437687c50e8a 0x161613f8942895b 0x10c210cc2190e31)))) (q (q (q (w 0x13a439844319252 0x1f1620887028ea3 0x643e784110dbd 0x1acc2c287169287) (w 0x1f3c5ff81410822 0x641a989430916 0x12b41db87cf0862 0xf8c3e283e305aa)) (q (w 0x6425687cf076e 0x270c38344319106 0x10c446b871e8b0b 0x1a3a218c019095a) (w 0x40c21844ad89ee 0x5a4315443187f6 0x2dec30b86e504fa 0x31c596462b8d5a))) (q (q (w 0x1562441c4c70762 0x303246bc4a91206 0x2ac2481c6e510ce 0x189a4a1c0190f1e) (w 0x270e415827d09d2 0x250a1eec01907b9 0x1f8439749438f3e 0x1cf407088a48fc3)) (q (w 0x267435d48a58c4e 0xc643b1481b9036 0x2042bf8c4d147a 0xeca2bfc0190f1e) (w 0xbcc06380e717e2 0xfe416b857f05e7 0xf8c31585c909a6 0x5044c984c71042))))) (q (q (q (q (w 0x15fe00c82d517fe 0x643818b9d0821 0x264c41089028c57 0x279c3f049038032) (w 0x218400c83e30292 0x218607f882107c6 0x1724441836d1206 0x2ffc0a089930afe)) (q (w 0x1e3c218808105aa 0xc6430e457f8032 0x28f437e880e8633 0xbac4e4490398ca) (w 0x644cec7170c3a 0x1b7433786169393 0xbcc62249f78dbe 0x172426983f905ae))) (q (q (w 0x20843c784310102 0x642bf8b1f098e 0x64410832e9413 0x2c7c3c7808110c2) (w 0x220c1b68a090afe 0x130a197c2d50b92 0x15fe1d88b2d0116 0x2ec23a1c7510e85)) (q (w 0xb5c55447518032 0x220e48a872a90c3 0x1b7a48ac0c914d9 0x1c5c18cc7030632) (w 0xbcc3de84bc9413 0x168c26684c70b92 0xb54218832f10c2 0x12f41bd8826943b)))) (q (q (q (w 0x293412185c91756 0x22b42d182d5143a 0x10c419784cd0a2a 0x164c2cb86ba865f) (w 0xa2c17981f8904f 0xdec25e84d31226 0x10c419785c90976 0x12ea50ec86105aa)) (q (w 0x218c2e48b7d12a6 0x28ee2e484ba945b 0x2874529c103065d 0x1b7c2c786ea943b) (w 0x2f344e984a894c3 0xae42c787b094c7 0x298c0ec81d314db 0x204c4308bc11286))) (q (q (w 0x135427285510852 0xb541978431143a 0xa840638ca08aa3 0xb541978bff0aa2) (w 0x10c450e84e50852 0x18ac481814889cb 0x265c1b689f7020e 0x2041f1884b0052)) (q (w 0x139416a88130f1e 0x13964308019065e 0x5a444b858f0e2d 0x1c0a2a8c0190282) (w 0x1392409c70f0b1e 0x172448f44e594a6 0xb5419784e5099a 0x2084208432f8862)))))) (q (q (q (q (q (w 0xedc1f189c90032 0xf8c41087c5065e 0x139600c832f076e 0x1c5c36f808113f5) (w 0x1f1427487148f8b 0x29423e2c8210e3a 0xcbc3e280191042 0x1c141e6862a8f8b)) (q (w 0x13941fa88210f8a 0x1396197843107c6 0x2672315c7890d75 0x1394081801907c6) (w 0x1e24528832e8f13 0x229453047c58032 0x1e241f187c50b1e 0x139627281030032))) (q (q (w 0x1c3c381858f14a1 0x139600c832f09ca 0x144c21f8bff0c6d 0x8241bd88d703f2) (w 0x244c2e488150976 0xc8c16a8431099a 0x13941c883f90652 0x209c20841f9865e)) (q (w 0x27241db81f90032 0xa020fcc3e3065e 0x27f4373428181c2 0x19aa194c9290b26) (w 0x28b412885c91952 0x1046266804b18a6 0x27240fc804b0651 0x139421883b707c6)))) (q (q (q (w 0x253435841f9865e 0x7e438183b707c6 0x19f2194c019065e 0x172427b8ca9046a) (w 0x9840b081570e0e 0xa3c3858abd0806 0x1c0c194804b18a6 0xb5448981f90dba)) (q (w 0x133419783910102 0x5863c7843109ca 0x1b8441b8a470e49 0x1e3c0b08a4d0e0a) (w 0xf2c21882d507c6 0x58600c832f09ca 0x7e600c85350501 0xe740b080a70b85))) (q (q (w 0x2cac4fd416185aa 0xca61528ad48503 0x1a542e789790d35 0xa0661c8280865f) (w 0x162c1f18101065d 0xfec0b086910d52 0x100e3ad85da865f 0xcba1edc01907b5)) (q (w 0x1bb2197c3fb0206 0x1c7a1fdc6df0b12 0x43413542198432 0xe2c1c88996821b) (w 0x139600c878a8863 0x162e398813f0d11 0x170e62b86390e3d 0x1a7a31bca6b0d45))))) (q (q (q (q (w 0x6043e686a10bee 0x58433886950d32 0x1405789368bef 0x293c4cb8b2d07ae) (w 0xb541f185c90862 0x1a64350830d0f1e 0x6443081610d2a 0x1042057c5f70206)) (q (w 0x17dc057832f05aa 0x104637980fc815f 0x3202218c15913a1 0x293c51d45f78242) (w 0x16445ff82808c73 0x18dc34886950d4e 0xb5434d869507c6 0xa060b086a10d32))) (q (q (w 0x18de00c853113cd 0xa4379c58f0d35 0x2bc14080190d4e 0xf8c31c40af82c2) (w 0x1a84186878f099a 0xcbc05786950d32 0x2be00c816105aa 0x2ba140ca070465)) (q (w 0x1d1a057c1610d26 0x1a3216ac4ed09e6 0xb5616a868b09ce 0xcbe37584730e79) (w 0x13b637684730e7d 0x20fa20ac0190829 0x641ef46398032 0x103e00c840e87bf)))) (q (q (q (w 0xe8a1d2c0190749 0x641d043a38032 0xcc600c83308743 0xcd2199c0190665) (w 0x6448243358032 0x1e2e00c89d88f13 0x45a3e2c0191451 0x640bd41178032)) (q (w 0x20de00c8aa082f7 0x50241fc0191801 0x6450c41418032 0x235e00c8990914b) (w 0x6d2469c01911a5 0x644b441b58032 0x34e00c80d29207 0x25c2482c0191471))) (q (q (w 0x64014491f8032 0xde00c80368053 0x18230dc0190c35 0x6402940618032) (w 0x1d0402587488033 0xfca029c5930b12 0x98452d83f3887e 0x250e025812d087e)) (q (w 0xb8c166c2cd0801 0x1f8c4d984cd08b2 0x7cc63f44018a6e 0xa0614084c0929b) (w 0xc344b4c3eb1199 0xcd6173833492e3 0xe2c28c891d097d 0xc3ee44bf899e))))))))) (q (q (q (q (q (q (q (q (w 0xa762c0829d05ea 0x5323eec0e11455 0x96c5a5491d803a 0x2e8c0d5499184c2) (w 0x278c352499d96ce 0x278e1f3897893b3 0xcc24f3c21b11c9 0x23dc51f49f7861a)) (q (w 0x31c1d887ab0716 0x92c5a8851893fb 0x28761c683829433 0x15dc2b1882d0565) (w 0x25ce0f889729453 0x2eca41ec0c11079 0x255a516c0050192 0x1140d3807b0456))) (q (q (w 0x92c12b886f02de 0x28b64f3868b145a 0x2a2a51cc0c91575 0x28fe28e8519087a) (w 0x834523c19910dd 0x5ec11a823304ea 0x15dc38d856301a6 0x293e4f3868b04a2)) (q (w 0x854537863912d9 0x158c35e80d302f6 0x1c6c2bb89e70d16 0x291c4c3496d876e) (w 0xf2c221851712da 0x158c069817b1092 0x94424285770e36 0x25b64f3868b0d7a)))) (q (q (q (w 0x5ec11a8143149d 0x15dc38d856301a6 0x31c4f3868b04a2 0x1a2c35e89dd090a) (w 0x8d2523c84913ce 0x25b40a18849018e 0x34c0bd8251148e 0x279c34585630d7a)) (q (w 0x1af24b6c5770e36 0x279c34585630052 0x8ca4b6c96d148f 0x104a527cb83018e) (w 0x129465d8a518692 0x21bc141818b0c4a 0x250c5378849149e 0x11fc0e68a4704a2))) (q (q (w 0x34c0bd896d0e82 0x1a2c2bb85630d7a 0x16b24b6c71b13ce 0xeac28e4a478182) (w 0x294e0638848949f 0x202a52dc9e70d16 0x120420e806f11fa 0x24dc390877691fb)) (q (w 0x296c11a814711fa 0x23f64f3868b1092 0x16b407289750c49 0x21242d286a5033e) (w 0x1c6c11a81470336 0x6c44f3868b12da 0x23f44f3868b14a6 0x23f60648a468b5b))))) (q (q (q (q (w 0x1b543948a790761 0x16b411482270fee 0x291e42489e70d16 0x291c024882d17a1) (w 0x15dc0fe808f010a 0x21bc11c896d0e36 0x1a2c2d682550496 0x23f4424482d93ce)) (q (w 0x23f64f3868b046e 0x144c1d9883d0f75 0x70c22d84a50946 0x90c2214a4788fe) (w 0x12433786248487 0x21bc36a872905c6 0x1a9438d82550496 0x18964f3868b0b5a))) (q (q (w 0x189417684ff0dd1 0xb941b68091010e 0x1c6c1d98a9b0762 0x291c386873b0e82) (w 0x1ca4125886f028e 0x16b412a822b1092 0x28a227fc9e70d16 0x13fc1e5851117c6)) (q (w 0x92c43782390daa 0x21244b685ad04aa 0x13fa312c9e70d16 0x2124312845f14f2) (w 0x16b412a824b10de 0x1ca436a89e70d16 0x20b447e81470236 0x13fe4f3868b0daa)))) (q (q (q (w 0xd92312c27917a1 0x634192822b0f66 0x1540228a2d034e 0xadc0d881bd0bc6) (w 0x15dc2b1847f0e82 0x13fc0b7896d0472 0x16b412a824b10de 0x222a022c9e70d16)) (q (w 0x16b411c85770ac6 0x18c0d5405592da 0x954125886f02de 0x69e4f3868b0b5a) (w 0x1540d380451091 0x6aa022c7d909fe 0x8e42bb85631116 0x18c2c0896d0b5a))) (q (q (w 0x21bc27f816f008a 0x1a2c2d682550496 0x8e42bb862513ce 0x1164b6871b0b5a) (w 0x8e402ac56313b1 0x1143a4896d0b5a 0x69e23f8ae8808b 0x2e02022c0451921)) (q (w 0x18e449485e30202 0x24a21b2c71b0ac6 0x116c58244ff8ac6 0xecc64c83b08b5b) (w 0x1a2c52d80451092 0x18961db85e393ce 0x25b2386c9ef118d 0x28dc28b405580aa)))))) (q (q (q (q (q (w 0x7c411c89870866 0x1dcc46380550016 0x11f41a8870d120e 0x296c02286d50e52) (w 0x21241e389e70d16 0x15629d8c910bc6 0x1c3600289ef126d 0x1ffc07e80df0129)) (q (w 0x15dc2b186a504fe 0x154386896d0ad6 0x1a2c0228a5b1092 0x8e43ad405593ce) (w 0x296c0228b488e77 0x23c2416c9e70d16 0x296c4168a730706 0x32441e389e70d16))) (q (q (w 0x2e32416c8490bc6 0x7c4250843f0a26 0x1c343b9847d06a2 0x1d2422c882d000a) (w 0x32441e38a7900aa 0x11436a87291092 0x178c4f3868b14b6 0x1141b28740808b)) (q (w 0xedc20a40458c4a 0xd96237814880ab 0xa22f1c0690359 0x18c0d342cf859e) (w 0x1a2e005896e8c4b 0x14e2c780530e8d 0x24a236ac95f0ee5 0x106c59e47418776)))) (q (q (q (w 0xd0c02680428e8f 0x1360b1895a8087 0x1d260d788bf0299 0x18c21b5c07906d5) (w 0x1a42416c0c5017e 0xf8c1ed488b8102 0x19be1b8866e91e3 0x199a000c00108ad)) (q (w 0x29222bc00d000e 0x292c05a80dd010e 0x21c1d840a58222 0x38c00880bf0092) (w 0x12422b81de8ccf 0xe0c1d880fb01ee 0x29407f86670146 0xae2051c3e50f9e))) (q (q (w 0x28a052cb5f0b2e 0x1dfc171802b1122 0x14641a8843d087e 0x1f3c45685a30a3a) (w 0x292051c47d07ca 0x199e22d85151122 0x23f63e7889f087a 0x257e075806f15e1)) (q (w 0x21b4052824b029a 0xd4423e81590efe 0x208405183e5115a 0x13c4fe893292db) (w 0x5ec18e87cd0686 0x25b42d681c30abe 0x128428781b10ad2 0x56447e82e308b2))))) (q (q (q (q (w 0x22b41a8847d0f9e 0x25b641080a307ca 0x1fbc10781850149 0x23f4171845912da) (w 0x208445680a302b2 0x2ad2051c7cf07ca 0x28c5ef84a5087a 0x11f441088ad06a2)) (q (w 0x1aca051c3e50f9e 0x209e41387190b2a 0x2a6c3e740a38146 0x153c2c1481b9036) (w 0x25b63e7881b08fa 0xe6c0678083013d 0x22143af40838762 0x7fc339409f8b2e))) (q (q (w 0x27c067c6b70d7a 0x5ec1d68c99013f 0x1f342b4833b0356 0x219404f817a8677) (w 0x8e42b482650172 0xecc06387cd014a 0x25b404183790676 0x2f8c2d6818502fe)) (q (w 0xb6410780a508b6 0x8e449f83e508fa 0x172426984d90a32 0x1f3c051881b1042) (w 0x1c6c0ff867e8107 0x165c067409f8e2a 0x33e0bd80b9813e 0x92c094814d03ca)))) (q (q (q (w 0x1264052877f0f9a 0xe2c2af845b0936 0xf9423e856906f2 0x146411c893f0a2a) (w 0x20842e484d309b2 0x19ca19dc7cf1036 0x19fa3afc6bd0442 0x1d7c2cb871b0442)) (q (w 0x2a428c82390f9a 0x20c19d83b1018e 0x208426c85c909a6 0x292041c7cf0146) (w 0x1f3c2af85ad12e6 0x16b40ef40a3904e 0xfd405182ae89a7 0x144c21f82330222))) (q (q (w 0x29e41a884a10a1a 0x218c06383cf078e 0x28e413847d0f9e 0x4d409781330149) (w 0x2cbc1d580fc855f 0x1d7e53a894900de 0xc741a1804f1265 0x5ec0ef85ad0abe)) (q (w 0x143421f80a30ebe 0x116425284a10362 0x1f3c2b48a7906a2 0xabc413847d078e) (w 0x165c35540838106 0x20c3e640a38d92 0x1a42041c8210146 0x78a3afc6a70b22))))))) (q (q (q (q (q (q (w 0x145240dc48108fa 0x221624f835109b2 0x5f4499c0db02e9 0xabc051888482fb) (w 0x206c0be88270f9e 0x27ac30e417d9042 0x1af240dc5970e36 0x206c442c61313d6)) (q (w 0x116c0bf87ef0f9a 0x30924b6c3e30f9e 0x5c40ba800300ce 0xd6c526896d00cf) (w 0x28c3e880831112 0x1f3c0be847d1876 0x1ada4b6c821104e 0x157a4b7c7150b2e))) (q (q (w 0x19c4c3c45b02fe 0x28c1a884d912da 0x1f3c413847d1876 0x25b60be88210106) (w 0x116421e831105e9 0x12945ef833f01b6 0x5f44b6882708fa 0x5f63e780831042)) (q (w 0x25b640d88cd0c25 0x276638b85970d71 0x1acc35e866f0c25 0x1fe4296817a93cf) (w 0x279c2cb861d01c2 0x146410780a517c6 0x10fc3e68a170a6e 0x5f42b485610946)))) (q (q (q (w 0x1f44041888908fa 0xd5c17184d91672 0xabc1ad87cf0146 0x263413c89d91042) (w 0xd6c1ab82e309b2 0x1f3c41080a3055e 0xf8c526881a82fb 0x26343f7855f0f9a)) (q (w 0x28c1ab82e309b2 0x2214157835b0f9e 0x157c3e683e3149a 0x22240be898d0fde) (w 0xb8c26c87d10106 0x28c157835b06ae 0x2f7a0bec7cf1042 0x288a296c43f02b2))) (q (q (w 0x12945ef8459087a 0x29240dc47d067e 0x22163e785ad041e 0x143c2ac829d0abd) (w 0x11f419f843d0936 0x199c250429d9036 0x20c23e8885053a 0x20840be852d0f9e)) (q (w 0x106c2cb871a8ccf 0x15942b0844b040a 0x1f344ec816912de 0x19fc2cb8672840b) (w 0x27f624d851c93d7 0x8f411d841f0229 0x165c31e871b0cfe 0x1af432986728477))))) (q (q (q (q (w 0x5ec5c680b90476 0x136c05281790386 0x27644b785190f9a 0xc4418a88890fa2) (w 0x128417a843f1442 0x199c2d189fd113e 0x11f40be833f1036 0x1f3c29d8569090a)) (q (w 0x5e641388210106 0x33a0bec52d0a39 0x8e42b487cd1796 0x1c6c2cb86bc819f) (w 0x11f429688848477 0x1984413423d9042 0x6bc0bd441f82f2 0xcfc04182f48c7b))) (q (q (w 0x19fa17ac41f08fa 0x2e3405c8653847e 0x165c2fe87f902f6 0x1f34251851313ce) (w 0x261c2af8be3030a 0x15a4098812b08b6 0x28c23e841f0f9e 0xe4c3e880831112)) (q (w 0x194c04f466782f2 0x17f43fc817b1342 0x1f3403389e70b2e 0x2942af82090526) (w 0x145c21f8499093e 0x222423e87cf0ad2 0x128c2a68582813f 0x1f3c10780a502b2)))) (q (q (q (w 0x74125814c8ca7 0x2d5460e81ab014a 0x95412580a48d7b 0x1af40bd89878172) (w 0x157c24e87cd00ce 0x27c11c85130ca6 0x1f4423e85690cce 0xe4c1ab8a7b0232)) (q (w 0xabc17a80a306a2 0x20843e7808302f2 0x279e29b84ba8d7b 0xe4c1c485c90d7a) (w 0xabc05182f506a2 0xbd641381790f9e 0x157a35ec47d104d 0x1284286843f09a6))) (q (q (w 0x1f3c1ab84591036 0x27a269c1790106 0x1f3c24e886d1366 0xc445108a7b0d62) (w 0x134c17183930106 0x107c35a86bd0b7a 0x12760bc82f50592 0x11442a684bb0409)) (q (w 0x3421f849d0946 0x1f3c07a8293052a 0x20c08580350b92 0xe241c983110006) (w 0x63c26982e3072a 0x107c35a86bd0b7a 0x4440bc82f50592 0xb2441384d314f6)))))) (q (q (q (q (q (w 0xbd435a85bd0d7a 0x20840c7841f02f2 0xf840118ae4840b 0xdc42b0894910fe) (w 0xb741f0c4010476 0xc2c3e78a210622 0x1ac404186af0d7a 0x107c0bc82f50b7a)) (q (w 0x15a435a820502f6 0x29f4006449d904e 0x22fc457862515de 0xce418880030082) (w 0x1f3c413849d06ae 0x8140bd82f50d7a 0x81641085690d6a 0x157c04f85130ca5))) (q (q (w 0x199c20d844908a2 0xe241e889e70476 0x15942b087810726 0x208435e830b0f9e) (w 0x25bc3e88083104e 0x107c0bc82f50b7a 0x165c15787170b92 0xf84269409f840a)) (q (w 0x27c510831105ba 0xabc44487d10b7a 0x1f3c35e8821104e 0xc2c20f81790106) (w 0xd7c413408385ea 0x285c413409f8106 0x92c11c80b882f3 0x20843e680a50a32)))) (q (q (q (w 0x56c0ea81cf02f6 0x152c2a384a50942 0x1f3c29b80830ad2 0x209c04f81790b02) (w 0x146411e855e82b7 0x12940ea80a51122 0x210c0bc85810f9e 0x20c04f815b1042)) (q (w 0xcec1cd41d5904e 0x145428c829d0422 0x15342a280a505c6 0x23f40ea845b08b2) (w 0x20c0ad88211086 0x5e42c0833f0f9e 0x56e41382af013e 0x29e417289a51111))) (q (q (w 0x160419f845913fe 0x56c1db82af013e 0x5e429b823b0fa2 0x75641388210f9e) (w 0x29e443f84d70fb5 0xd0a102c33f13fe 0x113c185832b00ea 0x5ec20d8169040a)) (q (w 0x75425281cf12de 0x20843e689d90476 0x20c2b485650ac2 0x5e42c087cf0a6e) (w 0x56c41382af013e 0x5ec02787a080eb 0x73c1a187cd13b2 0x1d40a985bd0362))))) (q (q (q (q (w 0x209c157815b0cc2 0x27c0bc8581067e 0x1d62b485650106 0xfd44e485970111) (w 0x15942b08a7902c2 0xabc41080750f9e 0x5a41f187d10146 0x165c36f408393b2)) (q (w 0x10b2044c0750d5a 0x27e20d85650ac6 0x15841b981ed0961 0x59c000415b8ac6) (w 0x15840ad895b02da 0xba4089853b0aca 0x15942b1809f0586 0x22441384850f9e))) (q (q (w 0x128421a84490836 0x222453c831508b2 0x15942b0841b11e6 0xabc41383b70f9e) (w 0x22418688210146 0x29e40b08a708003 0x133429b8ae1139e 0x1f3c3e880010476)) (q (w 0xabc413882100ea 0x25bc4ec85c90146 0x8ec26688d08003 0xedc3e787d111e6) (w 0x27e44480891042 0x1ef2000c0010f99 0x81c04980a504aa 0x20843e7881513ce)))) (q (q (q (w 0x145c11c89870227 0x11fc0bd85c91042 0x6143e68569104e 0x29e40418a7082b7) (w 0xabc41087cf013e 0x25bc2e485810146 0x15a4413847f02f6 0x45411d409f8f9a)) (q (w 0x1f3c3e6809f099a 0x5ec4ec896f1042 0x15a4413800108fe 0x15942b08adc813f) (w 0x251c4b641158836 0x1f44041830d1112 0xb8c1f183f50f9a 0x12a428683050aae))) (q (q (w 0x22405182af1042 0x5ec4ec896f0b92 0x24bc2b4882708fe 0x42c0809f08a2) (w 0x56c2ac40838f9e 0x209c24b85810f9e 0x158c2b0887082b7 0x5844de89ea82c3)) (q (w 0x25bc11d841b0f9a 0x2b142cb85da82c3 0x14440b0416780a2 0x11fc4ec84c5099a) (w 0x20c0ad84db104e 0x2084000809f08a2 0x1d40b340018f9e 0x1f044ec40838112)))))))) (q (q (q (q (q (q (w 0x1f4204fc0890ad2 0xd24044856513ee 0x25ba0adc00113b2 0x222404483b711e6) (w 0x279c11d87d1078e 0x28c1b083890726 0x208415788270002 0x20c0b0c5c90f9e)) (q (w 0x2f4c052415b82b6 0x1f3c24f81c30392 0xcc20b3c8271042 0x15940d5816d809e) (w 0xc34026817988fe 0x59c4ec841b0fa2 0x1004192823b12de 0x5ec0b0898106ce))) (q (q (w 0xd2408c830102b6 0xabc05180890002 0x15942b08821104e 0x603a87cf0ad2) (w 0x1362b2856116c5 0xc34026816302f1 0x56e4938774809b 0x19ca0b0c27d0ca1)) (q (w 0x251a0bcc68d0b22 0x2c444b741cf8a6e 0x15a42b185fd13d6 0x2a406381d58b2e) (w 0x5ec0008a4b0762 0x2224413856917fe 0x1b120f6c37106da 0x1d7435b423d87ca)))) (q (q (q (w 0x5ec2b285630d72 0x41d782e50ad2 0xec406386730587 0x45ff81ed0d5e) (w 0x7b61b8836d104e 0x265a174cbab0a29 0x1f3c174854514ae 0x41d7858100ea)) (q (w 0x1d7c0ad822085d3 0x2a406382e902f2 0x8f403f8a4b0762 0xdb4413800103da) (w 0xf944cb417986e2 0x2a40ea82c283db 0x5ec00089eb0762 0x31c5258bff0ad2))) (q (q (w 0x28ea0eac0010762 0x8ec161c537099a 0x5e441082e98f9e 0x1b520bcc7d106da) (w 0x27bc1c085a5018e 0x14740bd82390172 0x440c856908fe 0x2f0217ac7cf1042)) (q (w 0x1f32180c4a114ae 0x155418082f585ea 0x24c28a8a550a8e 0xe2c5ac837d0706) (w 0x440c80a3055e 0xbd2180c7cf1042 0x13641c180930122 0x440c85810aae))))) (q (q (q (q (w 0xbd618087cf1042 0x13643e083610105 0x5ec28a87cd13b2 0x128425181b102ce) (w 0x1f3c2b4830105ea 0xabc41088270002 0x2f641be42f58146 0x2e41bc82f28603)) (q (w 0x1e9c14a817b1112 0xd2424f80a5009a 0x157c11c8885041e 0xc0416e84d9147e) (w 0x1d42b487cd13b2 0x1f4405182af0002 0xbd44b7843f087a 0x20844d9823b104e))) (q (q (w 0x1364180404d8f9e 0x155c2c0804c8173 0x1d43e789b30172 0x209c17a843d0002) (w 0x14dc180404d9042 0x2bc2e489468173 0x1341c580b90602 0x1d43e782f5087a)) (q (w 0x13641088270002 0x43e781130b45 0x28bc11d40b99042 0x25bc2e484d90172) (w 0x15942b0843d05c6 0x28c15788270f9e 0x2e64ec830d1042 0x440c81150475)))) (q (q (q (w 0x2e44b787cf1042 0x114422d845913b2 0x1f4441387cf009a 0x6142f48bd6809b) (w 0x22ec44480a505ce 0x1f3c2b281d50aba 0xba44b789d90836 0x2e64138821009a)) (q (w 0x10d45d589111111 0x1d405c85810942 0x276420d80a30002 0x208402682e912de) (w 0x1e9c44440b9904e 0x403a8bab0227 0x27a03ac96f0146 0x13640bd83630106))) (q (q (w 0x14540d88167014a 0x1f3403a84a317a6 0x43e785690b02 0xd240518821104e) (w 0x20e0ea811280eb 0x1f4405c834900ea 0x13417489d912de 0x1f4203ac8271042)) (q (w 0xba44ec896f0106 0x20e4138821009a 0x42c080cf0a39 0x2a0c254409f9042) (w 0x271c04f80830692 0x12ac0008075087e 0x209c410804d05d2 0x15844ec830d11e2)))))) (q (q (q (q (w 0x2762000c7d102f2 0x25bc00084511492 0x20843e8804d05d2 0x3f2000c5650ac2) (w 0x140388773011e 0x222026c0bd0016 0x2e4c0a440018002 0x13bc1b4814880e3)) (q (w 0x181430680758a56 0x34003898f10de 0x116c29684db0022 0x2064250851d0a2a) (w 0x20e23e83ed0002 0x14ac2778b4b00e1 0x1814306881510de 0x340038995131e))) (q (q (w 0x116c24d81210022 0x10fc23e83ed0002 0x1d443740718106 0x1814306860b102a) (w 0x440068007132a 0x10fc1f680010242 0x292a03ac47d0106 0x14642af82650716)) (q (w 0xc3c2d282e309b2 0x1944b283431442 0x1c403a85ad024e 0xfb4041843d087e) (w 0xe1c14e408988fa 0x25ec3f78a9913de 0x241204fc47d094a 0x5ec09d88e50002)))) (q (q (q (w 0x20c044809f0ed6 0x1d42d687ef0386 0x22623e8071094a 0x1dac0bd813b1209) (w 0x212425281c30002 0x16b43f780890efe 0x27e038847d00ea 0x70c2d6829d13d9)) (q (w 0x11f4252847d0efe 0x224002809f03fa 0x1c403a85ad0fde 0x522038c08308fa) (w 0x52203ac1410276 0x257c03a40898002 0x414e877f029a 0x92c4728181087e))) (q (q (w 0x136c28c820f12ce 0x27e23e808300e2 0x12fc051ca4d1225 0x92c04f8537105e) (w 0x136c12e8519041e 0x20c21e843f00e2 0x1a62038c47d07da 0x1c2041c6a5080a)) (w 0x522038c47d067e 0x10a458d409f89ea 0x38418588a4814b 0x33e23887168173)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1572993),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,9150409303963135377505),(20,136352395354240),(23,5050852365374812762992500056113287),(27,9150409292967616389217),(33,328071750443618247747761920272737848377483),(34,16241320050),(36,9334975834338937225364),(37,139104932995265),(38,927842140230410384),(41,1089977221353717857),(42,119305602342992),(45,7933036814230610911367),(48,9150666025084814098529),(51,1071974372951294123),(56,76473745654660274069299392),(58,783696712094892094),(62,1139548710609158337),(63,14362869846),(64,516155),(65,1089921693197615162),(68,864758206584176702),(74,3712052378170168827655000110358554),(75,12885811264),(77,65289853396423623583121544),(79,4722915982504236867646),(80,481917598943272974),(81,5132068673496403014598174654873788),(82,76473745672688416541237442),(83,13087727702),(87,133605495595214),(92,914281307998478365),(102,5030639288877022623496438497558675),(103,7449927776),(104,12416393279),(105,869295341987176495),(106,599228571062158454479219998854),(107,4722911454161839267857),(108,1117025212699369670),(109,1071971074416402571),(117,936862534161784971),(121,14362787926),(124,9150688575523980214422),(133,8781614063215860342918),(134,74960522092585459421347997),(139,576523981604839483),(140,1026942225639678146),(141,873790146729820294),(142,873792345753075846),(143,74960559017599351705911430),(145,932341339932147846),(146,968374537212289166),(147,873793445264703622),(148,873797843311214726),(155,107214464712872),(157,909359),(158,11677458478),(160,1425454),(164,576527830432464958),(165,95668787273862),(166,100066833784966),(167,4243161012903638327354),(169,72846562277375322143342768),(173,1116998272919207993),(176,4243043903368260198426),(178,7342335619424651501590),(181,963870386017198219),(182,644075225222864970),(184,11678351531),(185,95669055742090),(186,11544125578),(187,11678343306),(189,11677450286),(190,75264524646608068895432873),(192,12886392895),(196,9150512881256066572303),(204,1139516820946280621),(206,36876296268389995665547306),(207,101167351947411),(209,594269251760900024081905549337),(211,1085463729074946190),(217,103916131229862),(218,576523981403512891),(231,9335174031210079502548),(235,76171477306255823361933487),(237,8892357563211104788625),(240,1080963428250927248),(241,1080969475564880016),(242,1071953480082833547),(243,619045284241096699665909751958),(246,972895731106562248),(247,596750272947444991838423187624),(252,619043773083218630849585438749),(253,133053122248883),(254,133052988022930),(255,4243215040154167599151),(256,486447588594638895),(257,7158165463547801387146),(258,75264413948129777884455116),(261,62871780364736984255660168),(265,563012080190840879),(267,824243403734728790),(268,138554572120160),(270,309520977762821076142776508458),(272,517946396499173398),(274,9298023757610624966720),(286,14497112150),(289,1080992018103337110),(295,76169927342866526766587951),(300,563014832191553595),(302,1139547609419391129),(303,517946396499173414),(308,6442836011),(310,74960522106096258035064984),(312,1089972277175771305),(313,549472143847866394),(314,76171514204273408931684519),(315,549471593488007194),(317,4058639516323945988113),(320,73753441132045027646038194),(321,869295894897729693),(324,8781587041621317828747),(333,138551351550108),(335,1135013221654495404),(336,1085473625686335657),(339,1121514516997619865),(340,7785224124124392816731),(344,4722659249834531618863),(348,98967590600800),(353,139104933011666),(354,1949819),(358,137455330025667),(359,1044953873759264896),(362,136355683680375),(373,113256879095883),(375,14429921343),(379,977398781045178520),(380,118209782366271),(383,4612122903329330552849),(392,13691871370),(393,1130537113307701449),(395,1966191),(396,7600761178740520353851),(404,576522879072960559),(407,136353267253359),(409,495439944778039310),(410,4058747614811778531342),(414,589328374592813001318297878667),(415,130855844044995),(423,4612194984014454841361),(424,8892357580805304344770),(425,2064507),(428,6789226077373867409555),(430,8412670175645416308881),(432,8892357580805304238225),(434,4722915986902954262575),(437,1080978823225868465),(439,8966135550450710536373),(442,50476711734526233094258735),(447,117661972979858),(449,133055135768722),(450,133055269986450),(463,9335178533709792256157),(464,396364601467912214),(465,531473140380483606),(466,531473140380385302),(476,4462655056206179551408873255616652),(478,136349643120727),(479,7158165463545855164550),(480,8744783628215627874498),(481,1080970025589153966),(486,8412692696941886718105),(493,549489738181656650),(494,549489738181656602),(495,549489738181591066),(502,132507124932816),(503,828762947891437703),(505,1121528812863496361),(509,138552290582606),(510,1126033512673812693),(511,3947882487389488463886),(512,76473745663681218024734920),(513,5313238806761574957103),(514,517964540790104138),(515,481935743771074586),(516,463918595744325646),(517,968374536943911051),(518,1139544311555612853),(519,53332488683600),(520,7084337940011500634262),(521,70375254491216),(522,70375254458448),(523,626472622208528139655235109037),(524,128106930692230),(526,932346290217803914),(528,1094493471136735379),(535,71938244428025984411877514),(536,9335174031211018723497),(537,873799495061913738),(540,1085468127255675049),(541,797195961876471822),(544,626472924476808980763803721880),(545,131957033337000),(546,136355079848104),(554,563012082338586641),(555,589328374629706489465985630350),(560,138554573168812),(561,131957301805227),(562,138554371711148),(579,9297978747454216478774),(580,927820695659610193),(581,1687663),(582,1103448435065348152),(583,4722875446807511826479),(584,1080989809012834351),(585,8892402600856377434251),(586,9261351020068693541037),(598,1135007169977966695),(611,133605160050835),(612,1130536013192077488),(613,15906513073),(623,1026919682631073959),(624,1117027414004367540),(625,828762948898177171),(626,7600635086198767337519),(629,1117024663345487984),(630,138552290541679),(638,1089977224978096297),(639,65427452166232),(640,4722929497701635285051),(642,614091105974070521880817033383),(644,5071218968805922857408191012454552),(655,101713214709819),(657,1071953480082882726),(660,16241352800),(662,9187564030580655333545),(670,131949650665584),(671,136347697217651),(672,8781523978030515675274),(680,1116988373757026347),(691,137455330025650),(694,4243142982560129671193),(695,1135039611141693582),(696,8412526040113757872262),(698,1080969473349263407),(700,118207634554904),(702,100615448510488),(703,75566829861466423732879542),(706,12214788186),(709,1080963973643624487),(716,8781614063219014484102),(717,563012083009683516),(718,136353803870266),(719,977381183086927926),(720,508942495712141337),(721,1139547611231617208),(722,118209782169742),(723,101712409403439),(724,33249260347934903160397866),(725,80273610948710),(726,9335137999663073304749),(727,7895638857495125418006),(728,73147945114479450767392918),(729,1080944184179867760),(730,623976791237723302306901311535),(731,62126769504303),(732,66497856824778177679360139),(733,702641815480746012),(734,1026942225639629000),(735,1080949679992873053),(736,941362286639046790),(737,16913399937),(739,76473413397076021429518480),(740,227),(741,1121523862846480534),(745,562985691509096496),(746,510074822127205710385287487535),(747,1094492919300546707),(753,1071953480082833543),(757,684627416971264024),(758,70427825131357038657519750),(763,76473745663674068514472104),(764,38690238206454625577918489),(765,10201554968),(770,98967590600806),(774,80273610948719),(778,544971292731129894),(780,117658214129692),(781,1089976671530385470),(786,1085463729074946187),(789,8855301932278463569979),(790,819735405792378934),(791,80273610948666),(792,864771402066083904),(793,136355079839911),(794,12214329391),(795,481935743771099215),(796,62128917250065),(797,80273610948731),(798,8781415882291394625582),(799,80273610948704),(800,1007712),(801,4612167936026263920666),(802,113257952993358),(803,7896143326083057836171),(804,68725987041368),(805,113809789468807),(806,1135006073687965820),(807,101167351849095),(808,517946946456313882),(810,968387731620315275),(812,76171477306280561836654760),(813,1135012665723953216),(814,16643973216),(816,132505715466441),(818,131948845293658),(820,71939498851661743459262606),(821,9187577558970179969174),(823,4243188036150669828125),(826,16443400371),(829,14362787959),(832,71937801674643019131871366),(837,8781523974182225010827),(867,1134987379708313724),(869,75264672261105151725215952),(870,932356186829086862),(874,824256600021844111),(887,14362271834),(889,8658034746),(890,1080977169931051089),(892,14362271850),(893,131955757604976),(894,508960090314367005),(896,138552827412599),(902,7933027793835337629843),(912,116010826260627),(918,9187559528628751851687),(921,16241279087),(925,833236304170180625),(928,576514084792098841),(929,136355548946544),(931,61357486868970853215559722),(932,8781469930436605100166),(934,783705507583754289),(935,8929174491813790269574),(936,576525630872182843),(937,13825351791),(938,1071970524325290126),(939,4464621029226963279897),(940,16107552879),(941,576496490189807633),(944,864776896872423488),(945,136351656632426),(946,8412544060560386654376),(947,1117012018828288152),(948,8412710711340798976150),(949,105565331505215),(950,833262149740863630),(951,1085481323207377038),(952,1080943082252017745),(953,824256600021844102),(955,8929192518855072825478),(956,9335178535360401998001),(957,5132063720829920474770026316497090),(958,1134992876326314011),(959,8781623074816718921863),(961,589328375478400849638631948430),(962,1121502422705234089),(963,68916594069877852527411339),(964,563000537063768138),(965,65289927052778483911098447),(966,12885909568),(967,123),(968,12214345791),(969,4501298320399321505818),(970,16107036779),(971,8781582536372087013514),(972,16644751479),(973,118209245298823),(974,851243555451494426),(975,16644489335),(977,11677474879),(978,436899197540098077),(979,3948067152569081397327),(980,481918149437308975),(981,1026942225236975816),(982,1135043461982617785),(983,34156212980577554080808998),(984,1116991675178483832),(985,118211527385238),(986,5050914267515486609700252560834694),(987,596759038434490537482842063042),(988,37783396511004687499534395),(989,8892357580805304279174),(990,101717040849042),(991,1139548161054187691),(992,32341680539510592244146190),(993,9187564034427402395801),(994,68725986951197),(995,1089988764011003926),(996,9039994568394855858318),(997,576496490458341424),(1001,8892294527661272064134),(1002,657604169670852686),(1003,134156727763122),(1004,16778911919),(1006,4501415414540529909789),(1007,1071970524257697930),(1008,16643973226),(1009,139105000005852),(1010,1117005969500332110),(1011,1121530463741739208),(1012,576496490391207965),(1013,1121530462063755417),(1014,9298280541963953766569),(1015,1139547611231781052),(1016,8781587041617827709063),(1017,136353804116064),(1018,137455262802098),(1019,1089987120582672534),(1020,1071970522580246698),(1021,616566986126356214876518875309),(1022,139105000005820),(1023,8929048386074810925199),(1024,864771402401169472),(1025,7932924192900087103622),(1026,96217603424395),(1027,14430003350),(1028,62128917250127),(1029,113811198787734),(1030,1117025761380720704),(1031,136351656632416),(1032,1085473625686343855),(1033,16644055130),(1034,1139547611231699122),(1035,9298028305192797995054),(1036,1139547611231748312),(1037,76473745654659174557671600),(1038,16644055165),(1039,16644055153),(1041,136351656714294),(1042,117661167575174),(1044,1134992872366907451),(1045,85768752603197),(1046,968379483135492160),(1047,1139547611231649980),(1048,63228831621216),(1049,1117010365533331514),(1050,16644055142),(1051,576523981403512894),(1052,9224466535821323124883),(1053,100616656593031),(1054,972895731307700371),(1055,66526963761232),(1056,9150670558927856730280),(1058,138005152424082),(1059,8781519474430888452238),(1060,16242098295),(1061,16644964481),(1062,16711983288),(1063,1085498366644265136),(1064,72544330804451768110547086),(1065,819754099772031039),(1066,11677851744),(1067,16912711773),(1068,4612194984015663161404),(1069,7121276478999942758446),(1070,35666521691354353029660697),(1071,9335178534260957520045),(1072,14832705692),(1073,16980533486),(1074,589318098317499892950528835718),(1075,136353267245134),(1076,76171219038323593962684585),(1077,85772309971079),(1081,477901681466575922854413811726),(1082,138554371571884),(1083,972895729025728659),(1084,7933027793832921579583),(1085,968391031765778567),(1086,76171514204273408931692711),(1087,119311374540934),(1088,9039481125597648617532),(1089,16644874359),(1091,101167352160403),(1093,12885426239),(1094,4501487489728901693519),(1095,475405851566330863492138532906),(1097,481939042305957930),(1098,9298244486775031799964),(1099,136351119769643),(1100,113812742463626),(1101,8781587041621451587723),(1102,1007731),(1103,1121528814205788361),(1104,3947959051882494025745),(1105,66524816007216),(1106,414381198463688730),(1107,35667111987164711735410735),(1108,1071952928111419431),(1109,9187577548526832779416),(1110,16711983320),(1111,8597124086889448800398),(1112,698116772289273935),(1113,1139547611231355031),(1114,873798944500670602),(1115,5571448169104933314598),(1116,549472143847866410),(1118,1071960626908471438),(1120,8744306190573187645514),(1121,5313225305310622130235),(1122,4501523500931586908202),(1123,599234917775169003890102419602),(1124,1071974922707345558),(1125,563012082338488349),(1126,414381198463688733),(1127,15369437304),(1129,576525630670594095),(1130,35666521691354353029759001),(1131,4722929497701635285054),(1132,355820107844632593),(1133,1080959577744744497),(1134,1080943079768596527),(1135,436896998114123801),(1136,1085463728873414798),(1137,1026919682631098536),(1138,16241836151),(1139,113810661916807),(1140,508966138500882511),(1141,972895730905194646),(1142,563012083009585200),(1143,7084252354570109820987),(1146,4612217503663067455550),(1147,114363102478511),(1148,936862535503896711),(1149,1085485721589465289),(1151,118761685573767),(1152,74962293218737005824442568),(1153,4722915988552020713534),(1154,1089941486487584830),(1155,968389382498336903),(1156,1116998273120706712),(1157,864749956622573611),(1158,963853889651286074),(1159,623997044361407790160098787528),(1161,9335178535358522949788),(1162,972895730502393991),(1163,33248374904215516744073233),(1164,100059182391339),(1165,2914864813214439653390),(1166,100066833784975),(1167,4058720588815631785998),(1168,1071952929722949774),(1169,9335178535360469106861),(1170,113813011087535),(1172,70375254491224),(1173,7637785312514188632203),(1174,131953610121328),(1176,3579078218551902052378),(1177,1071971074416410795),(1178,4722929492202801815581),(1179,968389382431228038),(1180,119305602343004),(1181,576496490391142429),(1182,36876480744838482845556778),(1183,136905573990569),(1184,118211594494102),(1185,1121529364297031849),(1186,16107135088),(1188,114363102445743),(1189,4612235522460495913022),(1190,73449032767664997121982584),(1191,11678310537),(1192,576496490458341432),(1193,8966086009753418760371),(1194,8892402629997260972201),(1195,64986588856281901023961222),(1196,76171219038349435975999696),(1198,596759038582087010818897346733),(1200,1139544862452711644),(1201,136903225057464),(1202,1071971074416271499),(1203,1982587),(1204,562999986166915101),(1205,1071971074416623761),(1208,4612167953620597694493),(1209,968375087236817043),(1210,436884901942657053),(1211,819734305005428752),(1212,576514084792033297),(1213,97318457368710),(1214,7896138804887351804038),(1215,316950433490448341207379353691),(1216,117112015798416),(1217,7637825843259553996934),(1218,105563652882448),(1220,113809789468811),(1221,1067478468093370536),(1222,9187577559523492823249),(1223,98967590600810),(1224,616566079062971041391935086764),(1225,13825335343),(1226,1026919683100868776),(1228,1071971074416656519),(1229,9664684048),(1230,72846562331399274070663338),(1231,109413756493959),(1232,828762948696916136),(1233,343046003006897066381027820848567604052162),(1235,824256049930616982),(1236,113262583472192),(1237,1121523864725553331),(1238,8781587041620982030471),(1239,13825335386),(1240,4722929486155488100432),(1241,1139547611231781084),(1242,623997044324460250020454170818),(1243,131957033336999),(1244,1085498366912733360),(1245,1139547609419415733),(1247,1135039060446134318),(1248,927794305971216410),(1249,9150287687527111827515),(1250,136349106495504),(1251,1121528812863414441),(1253,11677458487),(1254,10403127431),(1255,9224471048769685340372),(1256,9335174031211018780849),(1257,1049444828667314345),(1258,1085498367919128681),(1259,62266099870727869073277062),(1261,8412584591307564245127),(1262,1121530462130938039),(1263,576529478290464856),(1264,4501442453732627988506),(1265,4722929486155488026641),(1266,4888650044064862661540323073261762),(1267,1139544862452629714),(1268,136352327721024),(1270,828762948696940718),(1272,563003284097818672),(1273,3800425643785434161174),(1274,137454323122290),(1276,9224466535823403532434),(1277,4722897966455654572094),(1279,1071971074416672966),(1280,564559297937638673671957897362),(1281,1071971074416656523),(1282,9335178535360402260172),(1283,14564352151),(1284,927827291588493371),(1285,113261912449102),(1286,12214788202),(1287,12416606359),(1288,133603012305043),(1289,71938982405888517386354822),(1290,85770296336442),(1291,16779190479),(1292,1121515066753458342),(1293,133054732394574),(1294,134706416476306),(1295,8781614063769106317451),(1298,9224466535821390307475),(1299,927840490828922958),(1301,549472143847800858),(1304,833236304170303536),(1305,4381495706021261461097490666356870),(1306,76473745650139080577949864),(1307,9187564044322335940742),(1308,972895730905047175),(1310,1116992773615968284),(1311,616566985757439349450776002744),(1312,8781582520977380950155),(1313,118211594018951),(1314,8781582524825738797191),(1317,118761685926041),(1318,9335079443521531822237),(1319,9187523502031762817175),(1320,114907555831900),(1322,1089989871509602502),(1324,1085498367919333552),(1326,1071971074416681099),(1327,100617260572735),(1328,136353267327054),(1330,133055471313042),(1331,909370),(1332,1134969234678841402),(1333,62128917282895),(1334,1116991675178483841),(1335,1121502422705299632),(1336,9335178535360469369037),(1337,1089971726278901906),(1338,1026938926433427591),(1339,131955220668463),(1340,9187505488733838868674),(1341,9187505488733100589209),(1342,1139547610493149365),(1343,1121529912375042229),(1344,1121523865061089449),(1346,1121523863249158325),(1347,6973661989615036383370),(1348,4243233079294842822703),(1350,97315168198715),(1351,626473226745202416263586521282),(1352,8892402627796627038377),(1353,9335178535360200933549),(1354,139104530342095),(1355,68723839295544),(1356,1089972277175812262),(1357,1139547611030290645),(1358,116009685147786),(1361,1121529362552316105),(1365,941365585509941441),(1366,5050924164386044802047296578371692),(1367,103916064104594),(1369,85768752554011),(1371,1044952773643403353),(1375,12214820918),(1376,563003285842886721),(1377,819741454247182390),(1378,7600923328665922953231),(1379,8966086007002491936902),(1380,563003285641355293),(1382,71939498950755776856178823),(1384,968374534997622918),(1385,576514084456497177),(1388,576527830432464955),(1389,6715258910908740976686),(1391,792729753094504599),(1392,1126033512673779925),(1395,72846562331414117410455694),(1397,119311374639250),(1398,131953610055734),(1399,7637771797866612899974),(1400,1071952929722843274),(1401,9003105606938620502163),(1403,12214722614),(1404,8892402596457726746766),(1406,8781582535822331199626),(1407,576514084523597841),(1408,128105319817350),(1409,133602945056915),(1411,4612167953619255418909),(1412,128106460790951),(1415,8781582524275915833486),(1417,1117025214578155693),(1418,576529478290464848),(1419,563016478237351991),(1423,16107815023),(1424,116010692018355),(1425,968356942811578464),(1426,873796744135131270),(1427,8781474434034353389703),(1428,71938244391981243870298246),(1429,12886327359),(1432,8781582533072008626314),(1433,136904567341208),(1434,8892127876879786115216),(1435,12214550591),(1437,13893132463),(1438,7489927593560938135594),(1439,1121529912375124149),(1441,4501523500931586908186),(1442,6530642832140206948390),(1444,8929048386074810925190),(1445,71939498793112749145948328),(1447,136353804386393),(1449,819708464736944157),(1450,132503567720617),(1451,6752183951195412414550),(1452,133055739748507),(1453,16912449647),(1454,1134975281925840971),(1455,864790096045736000),(1458,864787345521631296),(1460,968374537145409671),(1461,9298244511517264707756),(1462,85768148836410),(1463,1071958427885191337),(1466,121510397894802),(1467,824250001677009043),(1468,8892204438074592379026),(1469,927827290380263451),(1471,1139516820879220912),(1473,1085473625216540847),(1474,1134992874514653275),(1475,1139547061341249709),(1476,8707655931444491026493),(1477,13825335392),(1478,8929052894624254116008),(1480,98967590600762),(1482,968374534997680271),(1484,544751652661578232786224021644),(1485,8929273571555952459945),(1487,118210855911559),(1488,10469892124),(1490,100067235856447),(1491,909402),(1495,819750799357239312),(1497,8929048386624566739079),(1498,932353986262057098),(1499,9335178535360401997996),(1500,7195099482442733838508),(1501,8375371309099063795754),(1504,626473226450018471840713294012),(1505,1121530463741477031),(1507,6789226075725338370219),(1509,130854300278953),(1510,74962293209714411527602344),(1511,53332488683585),(1512,436884902144081976),(1517,9335178535359059763357),(1518,9187505488733570433170),(1520,16913465473),(1521,76473561164692741804105885),(1522,1121502422369714342),(1523,1076488417939357864),(1527,119311374590104),(1529,68723839295536),(1530,517963990832963606),(1531,1094492919233421465),(1532,4501419935184466886730),(1534,13825212491),(1535,16779190447),(1537,1080977168656080974),(1538,436899197540114461),(1541,75264524673640662379733168),(1544,10470252679),(1545,85771974459527),(1546,869294791224598582),(1547,5132038958098465443771321981173928),(1548,9150512902143969075257),(1550,1071987015254663334),(1552,15906463915),(1553,576525631207882811),(1555,576496490458251311),(1556,1080962878159519856),(1557,9298244511517264814256),(1558,138545579434077),(1559,9224471048769685102774),(1560,1121529913448792245),(1564,16643973178),(1565,132507124932784),(1566,1026919682966642856),(1567,12214788211),(1569,869262905857409130),(1573,136347495292971),(1574,136351656632410),(1575,16644006008),(1576,9335169500120178032760),(1577,9335178535360402038965),(1578,1007718),(1580,131948911910955),(1581,7986897002),(1583,136351656632378),(1584,8892402629995583348912),(1585,1139543209829400749),(1587,100065759649816),(1588,1080925489059192903),(1590,1116976276981882938),(1591,1139547609419407541),(1594,1117012018358452376),(1595,9298122867041077305433),(1596,684603224963620951),(1598,1089975026022015142),(1599,6789212565475876470904),(1601,76473745663680117640462504),(1605,4612194984015662800913),(1606,563012082338586703),(1608,16644980855),(1609,16913416430),(1610,138546786983979),(1614,131949382230128),(1615,133054732361806),(1618,9335047913376606331069),(1620,9335174031210079256727),(1621,9150553451042148909206),(1622,9335174031211018780839),(1623,7674777891947433508999),(1625,10469744698),(1626,76171514204273408931717300),(1627,109413085282471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222089c76b02f5 0x1d6c00a40898276 0x4008800716be 0x14840444115824e) (w 0x285c29b88e50302 0x2c240018b308113 0x145424f81ad1602 0x44c0378b3b014a)) (q (w 0x442044c47d0112 0x49e5a5812197c6 0x28dc01280030f2d 0x30c539416788fa) (w 0x20f45684179800a 0x320c0c3110b32 0x59c0bc81810242 0x92c28a89c708fa))) (q (q (w 0x4520c0c51904ae 0x4844ca4115817a 0x19403581150daa 0xd4409381410302) (w 0xd5c1ad835f08fa 0x26344e388ad0a6e 0x92c11c8515093e 0x22450b851904ae)) (q (w 0x8f456985f4822b 0x146412b81150d92 0x45604483490002 0x195c00a873b1719) (w 0x3c00986ab1676 0x45426d80a50012 0x285c29b8089138e 0x1c6000807106be)))) (q (q (q (w 0x1a5424581170dd1 0x1a52044c6e30a6e 0x224491827912a2 0x31bc51385190472) (w 0x308c34a4089938e 0x133464f86e90916 0x1c400086ad0112 0x29624581488113)) (q (w 0x97459041158a42 0x133428484bb097a 0x282c35682a3022a 0x403880890cf2) (w 0x1ab41518148822b 0x1c404486791416 0x226038848b0002 0x2242e481151435))) (q (q (w 0x3064356408980e2 0x4862c38148822b 0x30c2093c20f1509 0x24740d4418184b6) (w 0x136c5db41a98356 0x1fb40d441d58262 0x97623a81488477 0xa762a1844707bd)) (q (w 0x522157c3510ff5 0x11e42d442e988f2 0xbd61f488cc85e7 0x1a1a180c4770291) (w 0xd3441f4315880e 0xd1417d85bc8657 0x212c01443318686 0x1cfc1f586208677))))) (q (q (q (q (w 0x1a9c120869086b7 0x203c06387f286c7 0x2f8442f884a86d3 0x116c42043718002) (w 0xf445743738256 0x17b21bec06f12ca 0xc1be85a500ce 0x4b4037824b083a)) (q (w 0x2c04573437d8262 0x5d4037800301b6 0x22bc58489488703 0x1bc1be8381035e) (w 0x1121c0c131025a 0xc14221438789de 0x9540a282348737 0xf861c8891287a3))) (q (q (w 0x54a1f2c3b71011 0xe1c0a441538232 0x107e3ac814887eb 0x1712216c8310e29) (w 0x13c402244478776 0xa9444544978292 0x12a60008149093b 0x12ee37a84890e31)) (q (w 0x2cca25fc3ab1049 0x34a269c84d04ae 0x73461d44d78b1e 0x1ec426b885a8a13) (w 0x135e12682470572 0x1d92052c3530149 0x14ae27d8251119e 0x2a622a2c8d30e2d)))) (q (q (q (w 0x1a6a218c1510862 0xffa2a2c0d30a8a 0x1a6c2ed871700a2 0x1556504869a8a8f) (w 0x1544379459190ae 0x12c1fd4597912e 0xa0453f45a994c2 0xa0612581f309a2)) (q (w 0x40c65984130d35 0xa8c44585690102 0x104a2f4c8f70692 0x1a6c1aa85691966) (w 0x40c04085cf0d46 0xa8c44581cb039a 0x37c49886988beb 0x243420a460b8102))) (q (q (w 0x182e305880b017e 0x20431780251131 0x17d40d58041035a 0x129a329c06f0902) (w 0xd541a286a31612 0x173c308860b0692 0x1a6c0848103020e 0xc2c2fa81ad0ca6)) (q (w 0x20403784810bd2 0xa8c445821b0ad2 0x17a404086948bd3 0x20434d45e99396) (w 0x19c424e856901a6 0x4f62f48081027a 0x17a424ec0810ce1 0x21fc1c987828bd3)))))) (q (q (q (q (q (w 0x6428e83938a2e 0x1040d785ed0456 0x31c0618569007e 0x1bc59d8481085e) (w 0x15dc0b28924807f 0x1a6c03f890d007e 0x2a406380b30d3a 0xfe09e85e90102)) (q (w 0x10740b2c0030215 0x17d6405848101a2 0x3940718b271651 0x120459d85f50222) (w 0x29422fac06f1016 0x107407289651966 0x20434d85f505de 0xfc40584810ad2))) (q (q (w 0x172a01fc13d0bd2 0xb3a2fac48106fa 0x1bc59d837d0726 0x1074001884d0902) (w 0xb3e063802904a2 0x213420e833d0bea 0xfc423802904a2 0x120403785e90ad2)) (q (w 0x1204085403f827a 0x2d3c00c85ae8217 0x2524172887f0a3a 0x6bc2f680790456) (w 0x42c2cc80410ff2 0x30c06380b3085e 0x1bc59d85690152 0x1e44b2433d8902)))) (q (q (q (w 0x24321c9c4810d16 0x1a6404787a505f2 0x51c08d869b0c22 0x2ddc594442f8102) (w 0x1204405842f10d6 0x4040828b3b00de 0x2cec19e880b0726 0x1a542f4813d007e)) (q (w 0xeac43f403f8102 0xd0c2658bc0827b 0x13d4090433d8eaa 0x1b8c49b86ed0db6) (w 0x12d418b87d90dce 0x31fc0cc835304ea 0x50c0a3820d0cea 0xfc11a82330cd6))) (q (q (w 0x486014825109f6 0x2f0a217c22d15bd 0x300c2178be51102 0xd4c376827902fe) (w 0x9440df81990582 0x522217c1210052 0xd4c1c385af807e 0x1b8c51384db09a2)) (q (w 0x9440a18bc30ea6 0x17a621786e70052 0x8342fac39b0a2d 0x714500860b9432) (w 0x22c3618251109a 0xa7a329c02917ca 0x6cc63e85c91952 0x10bc2f486530582))))) (q (q (q (q (w 0x10be090802904a2 0x17a65a581430a45 0x17a4329c17f0ff1 0x120442685c90502) (w 0x195e01482510582 0x2f0c2a482151969 0x944160865718fa 0x32d232bc7d90052)) (q (w 0xb3e0148251059e 0x2a6450c839b14f9 0x19a21cdc02904a2 0xe6c5e1819b09b6) (w 0xa4128884d059e 0x19a2167c1c50902 0x2f945e1819b09a2 0x7140df82cf129a))) (q (q (w 0x48421784810cae 0xa4128884d09f6 0xb1c16483468243 0xd1c18d8344838b) (w 0xa412889ec858f 0x152414f42c9845a 0xb044d08bc30256 0x8b401482510592)) (q (w 0x4b40a5429f8b06 0x1bc2010c021053e 0x14cc063814909ea 0x119c38a869b0e2e) (w 0x86010817b01a6 0x1a6c13c87a90e2d 0x14dc2668778853f 0xa144408aac8593)))) (q (q (q (w 0x40c30e871f0432 0x1a6c38c87170a66 0x1d6416480d304a2 0x94453781e11532) (w 0x5ec01081090052 0x2f940f480d3053e 0x860bd80210052 0x1c5c38c846f06e9)) (q (w 0x94401082350e9a 0x34c38c869b0052 0xfc090810902f6 0xa3c0e88a6e8043) (w 0x1c5c02783fe8243 0x5ec09c87c90d36 0x50c5e18cad046a 0x164c126803f046a))) (q (q (w 0x31c3e341d18042 0x55c6568a81076e 0x2a40108593049a 0x22cc54c41e183a2) (w 0x4b40e881e1053f 0xa7c11a41d1849a 0xd020f0c24d025a 0xbec38585bf0172)) (q (w 0x1c6406a80fb12c6 0x2e605e86230d46 0x8cc06ac1e90f51 0x9e414884d90172) (w 0xb045e18cad1502 0x5140a8815702f6 0x1a8c39c81e10286 0x93401f81d10dce))))))) (q (q (q (q (q (q (w 0x2e42e180208173 0x8205cc0211096 0x94451a41d19096 0x6c462c819083c3) (w 0x66409c8a6f02f6 0x7846148a99051e 0x170c128856510c6 0xa3c4e88a6e83c3)) (q (w 0x170c2e38c29171a 0xfc37381e10902 0x94405c81090042 0x320c5c641e183a2) (w 0xa7c4318b8c853f 0x42436f82510b8e 0x7842c981d10172 0x28d451341e18042))) (q (q (w 0x2a62167c2510332 0x218c51a80070ae2 0x7840cc82cf0902 0x744128884d0172) (w 0x2f9418289b68173 0x6060f98b3f0302 0x8601080b90b85 0x5e407d84bf0689)) (q (w 0x6cc0f98a6f093e 0x145c21e89dd08fa 0x285c11a808b108a 0x2e6010825117ca) (w 0x1a6c38189690c39 0x1df445241b38b12 0xc2c0d986a90e22 0x3ec06180c70b32)))) (q (q (q (w 0x74c160828d10ae 0x2f9411a80b918fe 0x8423e84fb04a2 0x31c37840b997c2) (w 0x34c38a854509ea 0x2e40148251046a 0x172c24f88c68173 0x11f411681f103e6)) (q (w 0x26820d9c25113da 0x9440d98a6f0412 0x193c1ab81668367 0x12540c58a37094a) (w 0x11f453789a118fe 0x59e12884fb142e 0x21340b381d309bd 0xa20b3c1b304a2))) (q (q (w 0x2e40b381b397c2 0x2e6010803f02f6 0x52e0a58cb71359 0x2e40ec87ed0365) (w 0x179205cc02108fa 0x225a0b3c5db0b1e 0x314443941d18096 0x78602580290aca)) (q (w 0x11f419e87471069 0x1b5c39585650ac2 0xa3602580290e7a 0x8d406384050dfd) (w 0xd141a186330616 0x1f4387849f07d2 0xb040f0804f051a 0x218c029858f18a2))))) (q (q (q (q (w 0x786025802908fa 0xa360968b9b00f9 0x189c0e881e10b06 0x11f4431817b0b1e) (w 0x12c26b80290206 0x9e43ee870283a3 0x12c01485610542 0x1f520f0c0210d36)) (q (w 0x10a167c0fb06b2 0x4a411a80f7167a 0x11f44bd82cf09c6 0x30c60940438d92) (w 0x10b402140f780d6 0x77407b87170e36 0x18740f082b916fe 0x218c26b817103a2))) (q (q (w 0x40c2b2856108fa 0x12c0148597007e 0xdca021c0210172 0x12c23e804303a6) (w 0x34a021c0210172 0x5ec02186df0b52 0x8ca021c021007e 0x7a40d580b981f6)) (q (w 0x2dec515827302c6 0x1484128847f0206 0xa4537827917fe 0x10c34a81cd0b52) (w 0xdcc5f040f78042 0x94412680291696 0x11fc0e68c3b048e 0x7860cc8c1683a3)))) (q (q (q (w 0x204423f837d024d 0x2d2a123c1b303a2 0x30ec0f082470ca6 0x7340e8881108fe) (w 0x4b409585e883a3 0x73423f8c3b03a2 0x86010804301ee 0x129a021c0010b5d)) (q (w 0x245207bc43f08fe 0x1c20e8c2e314f2 0x11f43db407194f2 0x91e213898a83c3) (w 0x124a029c0530001 0x13344f3424d88fe 0x2260258088859f 0x217dc4810ff1))) (q (q (w 0x165419443058b52 0xca6007868a8637 0xbca19ec16f0c49 0x2430642f38556) (w 0xdd612884d686b3 0xda1bec08107fd 0xa943d740378b1e 0x54e61d8152854b)) (q (w 0x24021cdc3ed12b1 0x1ff45e043ff87da 0x10be4f9803e880b 0x186a0aec15d12ad) (w 0x11fc4ce44939116 0x127e04087c0892b 0x28fa09bc13708ad 0x13c41d244578596)))))) (q (q (q (q (q (w 0xc0627a8300874b 0xe4a1c0c47f0701 0x1bc4be4393801e 0x138e2c6850a89af) (w 0x243a285c47d0ef5 0x20404a4545915a 0xab400082b4812b 0x4f6011813c855b)) (q (w 0xda15ac00f06b1 0x11bc152403789f6 0xd660008492854b 0x42a249c08b10ed) (w 0x92c51a410b8006 0x142e169850a8a93 0x2052060c0c10e19 0xbec0bd45718b92))) (q (q (w 0xadc2db858d8362 0x1d541e083428b2b 0x16a602881968783 0xae22e3c9170bb5) (w 0x154e22d85530542 0x802306c0e10c39 0x8062ab869b08a2 0x1a6c2cb87dd0c39)) (q (w 0x154c2ae82790522 0x197c20682eb0402 0xcb45ff85c90e2e 0x6cc01485610042) (w 0x154444942018e06 0xa2c15c869b09fa 0x15722a8c7170042 0x1c5c17585511182)))) (q (q (q (w 0x80442f871b085a 0x1584010832d0e06 0x163c0d980290aca 0x171a100c0291096) (w 0x845bf81b103ba 0xa3415c42eb8282 0xa362c0886318c6 0xafc20b81091301)) (q (w 0xaec22d855f09c2 0x165c175828d06ea 0x212c43185690aca 0x6cc2c080290b1e) (w 0xdd6010832d0402 0x7345bf8b870bd1 0x212c2c7871306ea 0x8042c080290366))) (q (q (w 0x6b403b83668403 0x14144dc8a59094a 0x1604010832d039a 0xa4425807d084a) (w 0x2aaa03bc1b30a96 0xafc20b89b914b2 0x165c175828d0572 0x152c2a782a100ee)) (q (w 0x84196871d0402 0x15a42b2858110c6 0x1de0d980291096 0x159448f81090bc9) (w 0x622146c30d0b1e 0x163c196828d0212 0x2dfc5c38b4a851b 0xa340bd84fd039a))))) (q (q (q (q (w 0x1dc2c7870f1886 0x2074425807d084a 0x6cc4318569103e 0x1de01085810052) (w 0xa3438742bf97fe 0x1c7415f866d0e7a 0xa3619d80210052 0x6c42b285970325)) (q (w 0x2dfc0ee85db00a2 0xafc0bd80210366 0xa42b4828d0b1e 0xc8c5e642bf8676) (w 0xff408183f910c2 0xae41b881d308b6 0x163c2e482bf0402 0xcec0d9828d0052))) (q (q (w 0xa4418c407780ee 0x1a6c38b80770542 0xcec01481b30b1e 0xcb4146820107c6) (w 0x28440b40298042 0x2bc4b040778362 0x28621484270e52 0x4b401482510861)) (q (w 0x8062a482b88367 0x8419684890811 0x1c52146c1090b26 0x14ac01442a18b26) (w 0xbae0968548857f 0x26da146c28d0541 0x1fbc2d842a185fa 0x841968131030e)))) (q (q (q (w 0x8040148251018e 0x31c11a82bd02a2 0x2d220c3c02904a2 0x5140a18cad009a) (w 0x29bc5bf828f18fe 0x31c1198235030e 0x13ec010832d0212 0x170c378802904a2)) (q (w 0x61e146804d8b26 0x4840bd80510bb5 0xa412880210332 0xa3665482348243) (w 0x9442e4844109f9 0x14432f82010052 0x48408381090bb6 0x15a401480210e3e))) (q (q (w 0x161c2c9804d073a 0x1442f0404d830e 0x13f40a1828c8243 0x9440cc82bf0b92) (w 0x120c43141878052 0x944010832d1532 0xc341ef42018052 0x310c38585bf01c2)) (q (w 0xa427d80210e32 0x1a8c29d80e90ac2 0x188a074c5c3009a 0x136074804d0206) (w 0x152415f81991719 0xa412889d10366 0x14a404083f481d3 0x34c656869b0e2a)))))))) (q (q (q (q (q (q (q (w 0x2c7c02681410402 0xcb4014825116fe 0x3a45bf81870042 0x1bc427a825881d3) (w 0x12dc11683b50d36 0x4ac43e89a1196e 0x1c64010847b0262 0x26fc06987150e3e)) (q (w 0x9445e1804d01d2 0x253413a41878052 0xa412884fb1342 0x284431f41b381d2) (w 0x6cc096814510fa 0x34c0148251030e 0x10cc02680e9137e 0x34c364802904a2))) (q (q (w 0x4b6074804d137e 0x94465a84fd0c15 0xa45f2812d01d2 0x6ce5438a6e830f) (w 0x13ec467864f13b6 0x4b40c3818104a2 0x6cc01442018052 0x9660df8bb88367)) (q (w 0xefc12c80fb0365 0x22c0c381810402 0xa41288be5046a 0x12d405c4187825a) (w 0x160c537821510fa 0x2f0c07481a50336 0xa40968251030e 0xa41288a248173)))) (q (q (q (w 0x16cc46585ba834b 0x16040d2863f0d8e 0xa0c0df8a6f117a 0x9440108181057e) (w 0x51c0a180e90052 0x2e409685c9030e 0x18e41db85448173 0x18fc2d9801505a2)) (q (w 0xb040e588870236 0x2e443e821509ba 0xa41288bc301d2 0x2e60968187028e) (w 0x31c11987b50469 0xa41288021065a 0x1bc205cc0b90006 0x1c52096c0210dfa))) (q (q (w 0x8409684f50dfa 0x40c30c412d8df6 0x4b605c86ef025a 0x1c7c34d85010e05) (w 0x1a843d3869e8303 0x52404086990d2e 0x2e409681810dea 0x2c7c074804d06a6)) (q (w 0x31da026c021065a 0x13205cc4151296 0x4242f3404d8212 0xdf439f40e980a2) (w 0x13402586a901d2 0x34a096c0290042 0x4242a340d38b12 0x34c34d80810042))))) (q (q (q (q (w 0x1da096c139025a 0x121463e82c101d2 0x1cfc35482510042 0xa4026804b01a6) (w 0x74c0ec894c80ef 0x134014825109f6 0x29bc13c87a881d3 0x1cfc03b80e981d2)) (q (w 0x13402580d30d52 0xa40968be503d2 0x2f940f480e880ef 0x1dc09680290d36) (w 0x31f421d82c081a7 0x14434d825101a6 0x4b401481090bb6 0x1dc38b802100ee))) (q (q (w 0x46c0fb853880ef 0x260443a84a481a7 0x277406383d505ba 0x49c10a8233087a) (w 0x6ac45e88e31706 0x13ec4678021065a 0x41c084881108fe 0x5040e68103112a)) (q (w 0xa4128804b00ee 0xb4c06940e9809a 0x62c2528a5906ce 0x8cc11a8b83057e) (w 0x3a432780fb00c6 0x20440848103112a 0x50423f81cd17fe 0x944010832d00ee)))) (q (q (q (w 0x86014804d0096 0x1cfc2ef82ff0e2d 0x2b0434c40298f52 0xa6014869b0d52) (w 0x2902026c1b7093d 0x91435340638902 0x9fc13940778be2 0x17444f885e681a7)) (q (w 0x2a4c2ab40e98b9e 0x4b64bb85dc8237 0x1c420a8c151134d 0x16245fe418196ba) (w 0x61e2e183050302 0x26520d2c4ad0e6d 0x205441789b30316 0x6ce1b186708357))) (q (q (w 0x1adc35f81a30be5 0x13dc34f41a38d66 0x62c4d941cb8ce2 0x3a42ed418b905e) (w 0x806646869881d3 0x1aa210acbf30e3d 0x9164148611050e 0x1c92128c4d517b5)) (q (w 0x52212cc7050a62 0x11d456c4273812e 0xa0e23586b684eb 0x2792143cc690dcd) (w 0x3ca146c3910232 0x1a8a03fc07f0042 0x72407b42bf8696 0xb4618480dc81ef)))))) (q (q (q (q (q (w 0x23ea169c43709c5 0x11f417683510512 0x175c28884c08513 0x1724066842103ee) (w 0x33621081f706f6 0x1a82184c46b0e45 0xf7a18cc6a308d2 0x11cc310433b81c2)) (q (w 0xdc6266893e86c7 0x1ab21b1c3630c2d 0x17da13ec61704fa 0x14563437586e2) (w 0xefe09681488723 0x176c29284730b12 0x2042e743df8042 0xefa1efc3df07eb))) (q (q (w 0xfd4000852508e6 0x83c2fb43bf87be 0x20bc2d18371115a 0xddc1e483b087bf) (w 0x5a410e81488793 0xfd66178518843b 0x2622204c06f161d 0x26a40a4441792ca)) (q (w 0x522210c88b0002 0x10b6445800113d2 0xfba1efc18b07bd 0xf1441f43ef84ae) (w 0x10c635f80b50be6 0x1ada21bc5370cb5 0x10ee01086af09ea 0x10e010832d0085)))) (q (q (q (w 0x4196803f04b9 0x30c325425d8042 0xfc139446b81be 0x1e340108001065a) (w 0x8d2139c43b0042 0xd04011843b91f2 0x1d60e180748913 0x2664252845d0621)) (q (w 0x10ea22ec47d0006 0x2bc221dc4890036 0x120403681470006 0xc8c18e89988913) (w 0x14641cc82e2863b 0x134c53d80dd12c6 0x2dc004814b058e 0x51400e848904ae))) (q (q (w 0x5e1f78017004a 0x6341db82790051 0x78c19383250a3a 0x258c1ae82e317ce) (w 0xfc0bd80090042 0x5dc426847d065a 0x3fc14d401d8006 0x5dc01081e3031a)) (q (w 0xc8418f81050006 0x21f4267801d0876 0x83414f884d09be 0x8cc0f4847d1786) (w 0xfbc0a28017016e 0xc4412b848904e6 0x21f4267801d0876 0x7a4106829f09be))))) (q (q (q (q (w 0x11f4119884d1786 0x95c1f78145002e 0x12240018273016e 0x1a7c1098736802f) (w 0x7603f86fb09ea 0x2eca014c78f0085 0x6c3f84043800a 0x1cdc13f82b08037)) (q (w 0x6c403a84f50d3e 0x954431800708ba 0x267c0bc82390496 0x40358345004a) (w 0x9cc23e83ed0042 0x12240bd878f00fe 0x2b3203ac32d007e 0x1d406480b780d6))) (q (q (w 0x1c4a03ac47d07da 0x28e41db8a79082a 0xd2401080010012 0x17120a2c07506ae) (w 0x100c20a83bb0eb6 0xd7c1a480210002 0x5ec03f827300ea 0x5c196803f0912)) (q (w 0xba42ff414b828a 0x1c520bcc07f0776 0x133c424817905d2 0xcb401f83b70a32) (w 0x6363c780210002 0xfc38a84f505d1 0x63420a878f065a 0x5ec1a8814b0472)))) (q (q (q (w 0x1fc24480171666 0xfc03a8349028a 0x840008009065a 0x1fc00b8c7880eb) (w 0x420a83b71472 0x51603a87710042 0x52e11989b71355 0x1d400480030866)) (q (w 0x89c2c08566831b 0x63401788510a22 0x241c178807500d6 0xbe51c83cb0192) (w 0x4196803f1461 0x636010807511b6 0xf2c0c6814b0469 0x1fc51c80c9120e))) (q (q (w 0x5140c7807509ea 0x5143c7841e828b 0x84000832d007e 0x1bea0a2c075031e) (w 0x63c3ac80290b6e 0x2e220a5c23900ea 0xc7c15b82b30362 0x29e41ae804700b6)) (q (w 0x21ec0bb8491000e 0x9540a58a390192 0xcb401f82390496 0x8400080090006) (w 0x5160a2818f00ea 0x241c11a872d0465 0x30420a5c0750192 0x51442641778202))))))) (q (q (q (q (q (q (w 0x103445581aa831b 0x212400e84cd0882 0x6340a580170052 0x63c3ac81450b92) (w 0x147c38f401780ea 0x29944d9814b0d36 0xd7402d85bd063e 0x32443d8907000a)) (q (w 0x1c4c51c8a790796 0xfc244817b002e 0x299200ec009065a 0x241c51c8005005e) (w 0xa200ec01d0192 0x1c5400e86f109ea 0xcb401f817b002e 0x5e03a84890eb2))) (q (q (w 0xf9c36083d10355 0xa0423589e107c6 0x15ac1c386b10b92 0x8435b86b30d6a) (w 0x9cc064890706da 0x1e3c12e401d802e 0x1224196803f02f6 0x5c01086b9003a)) (q (w 0x761a880d8802f 0xa5a014c4811489 0x310a017c55b0236 0x16e000858f0b12) (w 0x115c1c6830f03c1 0x1d6007884d075e 0x2dac0018b0103c9 0x1fb40d4817f02ea)))) (q (q (q (w 0x36623f8811039a 0x12a208dccb70765 0xedc27f414588f6 0x63623486208297) (w 0x5ea0f1c21b0f3d 0x283c3eb420d8b42 0x1da41a884cf0a32 0x87435b425d8232)) (q (w 0x70c0e9821d82f6 0x15ac2b985770ac6 0x130214dc1b109ee 0x26e214fc519141e) (w 0x134417186050536 0xe6c21f829f099e 0xbb439b8a0d0b92 0xcb41d783b10112))) (q (q (w 0x1b3c057825d08fa 0x1143cf84f70e46 0x86c27c80f309e6 0x18140fa8982853f) (w 0xb3c26087370536 0x9741988a0d0b92 0x10fc53c831d02a6 0x11f4367828d0a1a)) (q (w 0x1c8c2798045015e 0x13e407983cb09ee 0x54e10d879f053e 0x7d618e8a790efd) (w 0x16ac14487ab1405 0xdec1bb835103ea 0x3cc057847d02a6 0x1c8c279804509f2))))) (q (q (q (q (w 0x86c3cf84f70d9e 0x11f41ab8a5c82a7 0x2242e489a283eb 0x3cc0fa825d94f2) (w 0x1c8c279804509f2 0x86c3cf84f70d9e 0xcb412e41f5865a 0x2da12ec6cf0e46)) (q (w 0x3cc27b87230036 0x2bca05bc21b09f2 0x14b428b428d86f6 0xa361468605087e) (w 0x3dc0ec81b10439 0x134428686050992 0x15cc2bb8563051a 0xb7420087370ad6))) (q (q (w 0x16ac2e48a0d05ae 0xd5c0a98a17016e 0x13cc022879f04ba 0x11f410d84f901e6) (w 0x1fea10ec4f703ea 0xd5c23e86cf0536 0x54c16e84010e6e 0x13dc12e8a0d05ae)) (q (w 0x11427c80f30f3e 0x5f214dc21b09e6 0x8742688605087e 0x2dc2d5829b051a) (w 0x7d412e83570b92 0x13e407984f708fa 0x86c3cf84f3008a 0x10fc548851c816f)))) (q (q (q (w 0x8e413f8bd082fb 0x134459f85190d6e 0x1c542bb817d0c0a 0x13cc02283df0e6e) (w 0x13dc10d879f02a6 0x16141f3888c82fb 0x1724506857f06da 0xf7c39b817d0b02)) (q (w 0x1b8c27980450ad6 0x13e40798715016e 0x13dc10d879f02a6 0x16141f3814a82fb) (w 0x1141e384010e6e 0x1c540be83cb09e6 0x1e7c0a984f901e6 0x2aca0a5c4f70436))) (q (q (w 0x16141f383dd01fe 0x15ac1e78a4b06da 0x1cdc27c80f30e2a 0x1e7c0a9814b0316) (w 0x13dc27980450436 0x15dc2b185f882fb 0x54c0a5818b0e6e 0x13dc27980450f3e)) (q (w 0x5f610d817d18ce 0x1b8c1f384071419 0x62c39b8715016e 0x1143cf81530296) (w 0x2de10d84f709e6 0x1adc05b81031565 0x13dc10d858502fa 0xf1c1bb81ec816f)))))) (q (q (q (q (q (w 0x2c5439b414b85b2 0xd240a9856307be 0x13cc022879f0e2a 0x15427b821b016e) (w 0x2dc38a83490ac6 0x15610d858509ee 0xf7c39b8c8d0e29 0x1b8c2c28055125a)) (q (w 0x1143cf80af09ee 0x86c27c80f309e6 0xedc4d88584816f 0x1b8c02a892d0696) (w 0x86c05b87150ac6 0x49c4a940b789ee 0x172421a82cf097a 0x20bc266845111d2))) (q (q (w 0x2dc0d285371366 0x3cc37180af0e2a 0x24b4279804509f2 0x13dc10d879f00aa) (w 0x12f41bd8aae816f 0x49e2668537059e 0x3cc27980450b92 0x54e10d879f09f2)) (q (w 0xf1c0a980a3105d 0x1c8c27c80f30796 0x133429b84f70d9e 0x86c3cf84f3008a) (w 0x54e2e483f48147 0x11426685370146 0x28e10d879f09e6 0x1e7c27981530089)))) (q (q (q (w 0x1c541f389390436 0x1cdc10d85850ac6 0x1c520bec4f70146 0x16142b183b713be) (w 0x86c27b80a30e6e 0xbb418189fe83eb 0x7d43f3851505ae 0x13e4079817d0b02)) (q (w 0x2dc10d879f00aa 0x5f61f38714816f 0x15ac2b1897f0e29 0x86c2c28055125a) (w 0x2dc26280a30e6e 0x28e10d8a0d09ee 0x18c205bc127105d 0x49e36385b30426))) (q (q (w 0x1c520fac1011185 0x215c1ed421d98f2 0x173c4f1869a84bb 0x20401f85690202) (w 0x1dc24684c0851b 0x7cc1b688330d4e 0x4dc5fc80830502 0x150403f824d067a)) (q (w 0x149c06380b301f6 0x204349869d0f22 0x7cc4fc408388fe 0xfc45888048537) (w 0xac6203803e853f 0xac615880df01f9 0x1a443c833500fd 0x20c14f82b1009e))))) (q (q (q (q (w 0x1e4434f832d0af6 0x222c1468081142a 0x20e2e4803f061a 0x2854041859b0d45) (w 0xa3429d82450102 0x29ac34d40839116 0x20404186a0851b 0x18d40a040839656)) (q (w 0x215c4bc8bae853f 0x15a40818109174a 0x20c010803f0a76 0x3f40818c108563) (w 0x5fc24a42e9818a 0x1e9c1a683be85e3 0x1a8401f869f0212 0x1a6c041802101e6))) (q (q (w 0x362181c2ef0102 0x2854146431d8042 0xc0c18e86a30206 0xac4041853b007e) (w 0x31b4564428d8102 0x40c083869b0c22 0x20e14680830102 0x1a020ebc53b03ad)) (q (w 0xbc40d481750006 0x204461581d70fda 0x75e23f80210a76 0x149c29d85890171) (w 0x19ec2aa80b98106 0x226417488570916 0x684010853b0206 0x98c5e58b09029a)))) (q (q (q (w 0x60c252834902de 0x30ec4c88021092a 0x18720d0c47f03ae 0x1c5c34d86df12e2) (w 0x10641d9867b0172 0x40c03780fb0916 0xd240d08af100d2 0x12540b78183094a)) (q (w 0x8413189910a26 0x2e60eb847f1876 0xba20d0c0810d49 0x2be459a41d780d6) (w 0x1ccc0a44263835a 0x259c02981a1008a 0x14e526855e808b 0x55e09581570a45))) (q (q (w 0x68636680411769 0x20942cc80410fbd 0xac60a38036851b 0xcea022c0450e35) (w 0x4fc1be42e987d6 0x30ac1368b6a8607 0x9b6010847f039a 0x2292144c2d90511)) (q (w 0x12c301431d87ce 0x18242c785930c0e 0x164c33f43218b12 0xc842fe43278d12) (w 0x1c2c2c987028643 0x31642c982688663 0x9a60a085970096 0x16e38b859300b5))))))))) (q (q (q (q (q (q (q (q (w 0x9a434d85891929 0x16c0b4818f0002 0xae42c4864c84d3 0x1c542c48736866b) (w 0x179c2c485da8677 0xdf64538834869b 0x21c3c8a70675 0x10d454443218642)) (q (w 0x19fc2c4868e8733 0xbcc1cdc0010042 0x6421dfc1b10676 0x6460d885690aca) (w 0x208c0c8813f1069 0x8413483bf0096 0xf2e2e183bf8002 0x212c16483c303f5))) (q (q (w 0xefc0c780010042 0xe6441a42c98796 0x15a42b1837c8733 0x12c00080211046) (w 0x4160823903d2 0x2eec167437d8592 0x1fbc22887bd0126 0x8402d85650ac2)) (q (w 0xdf40fd80011096 0xb0410382690042 0xe1a1bec2c90002 0x8e41cd85690ac6) (w 0x7a400082c90582 0x19d41d842c986fa 0x1a6c2c786a686fb 0x1a6c2c486a8870f)))) (q (q (q (w 0x7ec04982c2877f 0x8442585c3155e 0xe1a0fdc2090002 0x7a42b0804b1172) (w 0xefa1e1c00104f2 0x9e40f485611172 0x9a416481fb0786 0xfec2d4834c8593)) (q (w 0x7643f6847d0212 0x2f8413485690aca 0xf0e1cd813f0002 0x16442c486370e21) (w 0x215c50b83cb87f6 0xb24261836d00b6 0x14450b83fa87a3 0xefc1cd805b0606))) (q (q (w 0xc0e0008109069a 0xbde25982f70a31 0x1441fd81c5055d 0xf6e0cb8be1009e) (w 0x130426884cf066a 0x9a42b4856505ee 0x17241cd813f0592 0x1604615843d109a)) (q (w 0xabc0f642f797c2 0x12cc2868335047a 0x10f42c084d1099e 0xf6a0f6c39d17c2) (w 0xd3413485690aca 0x215c1e5805a847b 0xd4420b8128855f 0x8f419a82af03ae))))) (q (q (q (q (w 0xe24165836d06f6 0x7b428c84c10752 0xc0c2c08c2b05ee 0x4fc5f082c9109a) (w 0xaf41e185c90736 0x4241a681030576 0x231402241298002 0x9e413485610252)) (q (w 0x2312094c3bf0736 0x41c09441d78ac2 0xcea094c33b0002 0x96c16081b105e6) (w 0x9a4000812917c2 0x217407941ed8736 0x13042c0823d06ee 0x842b48563097a))) (q (q (w 0x40e9839b0592 0x8f45448044847b 0x41c11c850f0642 0x4fc0e981090582) (w 0x10fc2e4833b066a 0x2f8402d8435084a 0x7b409480010736 0x114423e84a2855f)) (q (w 0x1584227844b030e 0x74c20d805b0aca 0x12ac4a183350676 0x45f0805b04d2) (w 0xec20c3c2af03da 0x2ac07983d10966 0xe6c00080210152 0xc8411e85110446)))) (q (q (q (w 0x40c16081070472 0xcd409981d30212 0x158c09f83c30b92 0x41cd8be10ad2) (w 0x61c02281ed0252 0x12ac64941298676 0x4ac0868c62830f 0x43602580210262)) (q (w 0x74e364858f0dad 0x720f6c8630089 0x7622282d905fa 0x211ec28b14d9) (w 0xa3c11e428b820e 0x644160423d8002 0x20d409f81ff0472 0x12c411823d04d2))) (q (q (w 0x64600080210252 0xa3e0948a950609 0xa3c0228191070d 0x64609480010096) (w 0x84411839912a9 0x20d2147c0010096 0x158422882af927a 0x4025805b0aca)) (q (w 0x4a41828a95008a 0x2a54022828f04d2 0x16c182847d0322 0x296420241918252) (w 0x4240b3428f894a 0x15a42b2819700a2 0x844118835027e 0x4a402582690322)))))) (q (q (q (q (q (w 0x274c03e41298002 0x1a6a09fc00103b2 0x18720b3c6a30b26 0x1120c8c6230b26) (w 0x164c15c41978ae2 0x4a442541d99852 0xaee08480008573 0x205402281ff0d45)) (q (w 0x1c520ffc5c90e62 0x63c2c9874d05e6 0xaec010832704d2 0x7fa15dc1290002) (w 0xc9c16482c10472 0x42e182bb0042 0x59a0ffc1290572 0x15840ff8279118a))) (q (q (w 0x114010832704d2 0x170c16485c9102a 0x2d1409482b90002 0x15a42b282bb0b16) (w 0x4a413480010042 0x1c542c987308253 0x9a6070833083ff 0x164c36442b984ee)) (q (w 0x135462942bb8da6 0x15b407942c18a6e 0xbce12d81d88593 0xbde38885890e05) (w 0xc0e36485890db1 0x4130825b0669 0x413082f2860b 0xbce05789b284c3)))) (q (q (q (w 0x2102198cab717e9 0x74c23f828f027e 0x4a40bd884b039a 0x11209fc0010ad2) (w 0x6a40b18863127a 0x842b28561106a 0x11fc00081cd00b6 0x11442b4812902f6)) (q (w 0x1120e9c84b027e 0x2dbc4318163055e 0x16c09f845103a6 0x1584425847f1022) (w 0x15a4094817b0aca 0x96c4dd413f8002 0xa3e081800083a7 0x1314257841b03fd))) (q (q (w 0xc9c0f585630ac2 0xabe00080210096 0xb9c14385930dbd 0x29e407980ab074a) (w 0x16042ac81ff08be 0x12c15d8021064e 0xedc0008133027e 0xbec08383210352)) (q (w 0x6fc09f80210f0a 0x42b4812902f6 0xdb41d782c88157 0x110c20d82fd0962) (w 0xabc055851503fe 0x158c2b0804503d6 0x8e40b3805b064e 0x12c08383210332))))) (q (q (q (q (w 0x5ec09f80210f0a 0x2ae00085690252 0x14dc000802102a5 0x133441783e1099a) (w 0x4fc14780ab0a6e 0x6442b082b88157 0x12c19381eb051e 0x1140008021027e)) (q (w 0x2ac0b182470fde 0x4a40bd87850262 0x4fc02581670ad2 0x17d40e940ab8002) (w 0x2ac13081d909b6 0x15a4094817b0f0a 0x2ae000813f0096 0x2aa09fc001057a))) (q (q (w 0xf6440941538f3a 0x106c0a984490962 0x15942b1856103d6 0x128c41a845100b6) (w 0x4fc425847f02ae 0x8f42b4812902f6 0x212c23f81ed0156 0x16e2b4812902f6)) (q (w 0x7ec2b8879d0089 0x4055805b0096 0x16c025819104d2 0x16e00080ab0522) (w 0x84411804b064d 0x59a02dc05b0002 0xe1c000805b0096 0x2ae5f0805b80b6)))) (q (q (q (w 0x4a40bd81cd0b85 0x4fe02d80010ad2 0x8ea0a9c05b0b85 0x8409f815308fe) (w 0x42b4812902f6 0xcd20abc0ab00b6 0x16c0008b3f07e6 0xefa0b3c0ab02a6)) (q (w 0x5fc0b3804503ae 0xe6c0ab816304f2 0x158c46a416780b6 0x7ac11c828b0642) (w 0x59c408839b077e 0x4a40bd805b0002 0x17020c8c1530ad2 0x4e41d981ad003e))) (q (q (w 0x3cc110821f0152 0x842b181eb0322 0x296425282390736 0x96c123805b077e) (w 0x73423f81570f0a 0x5ec0a981671022 0x2ac00085690252 0x2de447f8864803f)) (q (w 0x7c0228303098e 0x16c182802108fe 0x5ec0e681671022 0x54c00085690252) (w 0x31dc207401f8156 0x215c05c871f003e 0x1294251834905ee 0x20443c2825b048e))))))) (q (q (q (q (q (q (w 0x11fc145810302ce 0x5ec0008153039a 0x2ac02d85690252 0x302c408401f82ae) (w 0x5ec000817f0306 0x55c05585690252 0xc1406c401f803e 0x4a40bd8021003e)) (q (w 0x2ac02d80010ad2 0x170a000c05b0b86 0x5ec09f800108fe 0x602d85690252) (w 0x11c439e401f8292 0xe44022405b8e6a 0x36600088d68157 0x1aa2094c0010539))) (q (q (w 0x404f40838106 0x48609086e6813f 0x16ba09fc0011845 0x427241498002) (w 0x55e25581fc82a7 0x1120b3c1f30089 0x1304022417f897a 0x66600082b68323)) (q (w 0x10520dfc4ab0705 0x449441d38002 0x76629b804483af 0x141a0f9c4cd0089) (w 0xddc02241fb8002 0x7fe255838483fb 0x11210fc4b70089 0x42a1423b8972)))) (q (q (q (w 0x96e0008412847b 0x112130c4ab0a71 0x7dc0224269899e 0xa1e00082b283ef) (w 0x2032145c0010f95 0x2584022428f8956 0xabe2558a54853b 0x112159c00113f5)) (q (w 0x456c42b79422 0xaee1fe80448573 0x11215ec0011269 0x408b42c9939e) (w 0xb9e5708044822f 0x11217bc4ab1545 0x12ac5a442fd8626 0xc162558a728607))) (q (q (w 0x1ffa189c0011275 0x79c02243218956 0xc9e2558b5883cf 0x20da19ac001091d) (w 0x2054022433b8002 0xdde3f78044869b 0x6d21bdc00111a5 0x20bc02241b58002)) (q (w 0xe162d180448707 0x1d421c3c40d0089 0x2fdc02243918002 0xe6e000875a8733) (w 0x21221d2c001184d 0x448143bf8956 0xf2e2558c908787 0x3e21e8c4ab0b61))))) (q (q (q (q (w 0x12ac64f40f98956 0xf6e656804487b3 0x14a2138c4ab04e1 0x12ac1ac43dd8956) (w 0xf8641c804486b3 0x252030c00100c1 0x12ac3a740958002 0xfbe25587f687db)) (q (w 0x621f9c4ab0eed 0xdbc02240198002 0xb5625582d486df 0x1121fdc00112f1) (w 0x7e402240af815e 0xff6263804483f3 0x1120e7c1cf0089 0xb3402242cf859e))) (q (q (w 0x100640c8044859b 0x1fa2202cb3f0089 0x4180440d8002 0x12ac00084968603) (w 0x104e0008594881f 0x29220ac4ab14c9 0x1fd402240a58002 0x106e2558a1c8833)) (q (w 0x112140c2810089 0xdd4022418b8316 0x946128804486eb 0x9d20d5c1ab0089) (w 0xdc402242758002 0x336066804486e3 0x2c5205bc0b70089 0x40bc44358002)))) (q (q (q (w 0xa6e14d804482f3 0x100a06bc00101ad 0x41b244038002 0x107e000841e86cb) (w 0x1d0221bc4370089 0x12ac021443b8002 0xf7e1ef80448087 0x1121e4c3c90089)) (q (w 0x457f43f587ea 0x52e0a58044887b 0x600084ab1209 0x11221fcb030089) (w 0xb0402242c38586 0x11617980448583 0x3740aa81050055 0x89c0458085000a))) (q (q (w 0x2ec1e7837c8117 0x37612b87eb054e 0x55c045808505a1 0x22e12b8c6f0a3a) (w 0x9a067c0cf0e29 0x32ac1eb83a7060e 0x556233801e804f 0x7a151c2a31115)) (q (w 0xa8c00f42d18916 0xc1e095886885e7 0x7a1becb1f003d 0x11cc00f43d7987e) (w 0x2b4431644418546 0x71c0e0800c8887 0x11260728804838f 0x112e34a84730d41)))))) (q (q (q (q (q (w 0x19e2227c8b71009 0xf42dc445d8566 0xf64245814888bf 0x67449e870688d7) (w 0x12360b1852108a2 0x7340f28b0116d5 0x123e00185810042 0x1484235848b0919)) (q (w 0x316c15c86a088d7 0x11ae290848b08d6 0x7a04ec09d01e9 0x11d40bd448d8a42) (w 0x20c34c44918af6 0x112c0ce40838102 0xdfa24ac6a10d2a 0x2c2e481910b4a))) (q (q (w 0x81c43a82dd0f5a 0x7642c08bcb048e 0x5d401e803902e2 0x184a24bc46b0306) (w 0x12ae35c86ad12e2 0xd6c30b8a3d0565 0x12ac122823d07d6 0x84422f8495092e)) (q (w 0x2f2c123820f08ca 0x5c40ec80830b02 0x58c235818302ea 0x1184247852108a2) (w 0x60c0b8817503b2 0x604226420f88d6 0x83c276873f0dda 0x7640b184510a42)))) (q (q (q (w 0xf0c383420f88d6 0x83c4d780830a42 0x7a108c46b03b2 0x59c5e3435b989a) (w 0x160412682470cb2 0x764230817102ea 0x26bc1ad43eb8306 0xfac0ec80830a42)) (q (w 0x1a1a1adc46b0422 0x6743f2444d88ba 0x26a20cec5730ec6 0x11760d881cd0ba6) (w 0x5c2227c139089d 0x112c0c1846108ba 0x112e23581d909da 0x1134225844f03c9))) (q (q (w 0x1604290819d003e 0xf40b8816308a2 0x764041818302ea 0xd6c235821107d6) (w 0x45415986b88423 0x5c42268241091e 0x20c0c1817508c2 0x84411c83eb03b2)) (q (w 0x1144290819d08d6 0x84411c83eb02c6 0x313415c411588d6 0xfac08a89af0d32) (w 0x11ac29082110472 0x1a3410783ea822b 0x1a9c38782b300aa 0x118408a86eb0e7a))))) (q (q (q (q (w 0x11ac0ec80830306 0x6762e48280822b 0x5343398a8d1839 0x160402a868f091e) (w 0x91c0ce81750006 0x21d4192817101ee 0x60c0ec8461022a 0x91c0ce81cb08d6)) (q (w 0x21d4192817101ee 0x60c0ec8461022a 0x20c29082d108d6 0x5ca08ac46b03b2) (w 0xc7c06d834300de 0x60c2c0887506ae 0x3843c94173822a 0x188419d861e841f))) (q (q (w 0x7c1078a668423 0x1a1a107c3590422 0x88c34242118446 0x56c05482110676) (w 0xe541c780990762 0x160404e80f50bd2 0xcec38340998796 0xf2c04c820f0e12)) (q (w 0x79409c859900e2 0xf0424c84cb00fa 0xf4019803901b6 0x5c46108003001e) (w 0x15342a5845902ea 0x1604290817303b2 0xfc0c18163084e 0x24ca019c115065a)))) (q (q (q (w 0x4540198463064a 0x1c22019c5810306 0x45c0ec40398cca 0xf638386990072) (w 0xfa04cc317003d 0x173204ec081029e 0xfa40eb40f5887a 0xedc5a981d6822b)) (q (w 0x31d208bc60f0cfe 0x1604365414f85ae 0x183a0b8c55d0abe 0xf8c12d417392ea) (w 0x83e0c282988307 0x317a0a4c32d0291 0xfa41b1421180aa 0x285c0224299935e))) (q (q (w 0x13cc0ec845b03c6 0x11610d84f901e6 0xc7e15182b3803e 0x128c196850d0111) (w 0x1942192c4670916 0x4ec00f433b81be 0xd6e0a9811286b3 0x7a1b1c63b0571)) (q (w 0xad400f439588f2 0xa8c02282b58026 0xd6a1e0c89d0096 0x5c44ae83510386) (w 0x114099821b0a1a 0x136444e804b0546 0xddc2af83c10b02 0xcb4168417188b6)))))))) (q (q (q (q (q (q (w 0x1141cf81710112 0xddc44e804b0546 0xb420b8c29508b6 0xa5422d8377113a) (w 0xa8c0228089065a 0xad408c435b8096 0xf060eb86c8856b 0xf04526889f05a1)) (q (w 0x5c41f1835b076e 0x12c1bb82a3113a 0xa54022845b0266 0xa563c7801e82e3) (w 0x44c09d82a3008a 0x43410d8171170e 0x318c083826a821b 0x4ac098821b0096))) (q (q (w 0x9ae2c0837282e3 0x466430811907fd 0x21c1938b9f1465 0x292c1d9838b037e) (w 0x6142af88610232 0x2d407c880704d6 0x43422d8133020a 0x4c413381d90b02)) (q (w 0x21e0b8812b0436 0x1a8207cc52105e5 0x124438486210cde 0x86c07980f910aa) (w 0x7640b8810d008a 0x74a043cb87010e 0x9d408940f9876e 0x5c4290831e8233)))) (q (q (q (w 0x4c458984908263 0x1034350413188b6 0x56c09886210d72 0x5c4086821b010e) (w 0x70c248801e810f 0x99e0e181188263 0x582031c16f00c5 0x188435c86a101c2)) (q (w 0x7640b8810d0e12 0x143415a855e82df 0x4cc17884410112 0x14840b882a3008a) (w 0x12940b7821b010e 0x4642c0845b0946 0x86c2908171008a 0x5c4022826702de))) (q (q (w 0x21e0b7821b0a42 0x14840438a67003d 0x21e0b882a3008a 0x2274022817105e5) (w 0x2a3c044411994ce 0x70c5898325094a 0x11dc23c86d10226 0x119c22d813308e2)) (q (w 0x187c0b086b682df 0x43410d816f1566 0x46608c808702e2 0x464151889d0565) (w 0x1834381411982e2 0x5be070870e82c3 0x189a0fdc24103f5 0xedc1fa416f82de))))) (q (q (q (q (w 0xf8c0f985c903ae 0x5541b942678316 0x9ae0b882a3008a 0xddc2d684670571) (w 0x17241fa427588b6 0x62c0f98275056a 0x4cc10d878f04d6 0x21c0b882a3008a)) (q (w 0xc8c1ff418b8232 0xfe408c886106ee 0x6142ae8559072e 0x434043845b0316) (w 0xa8c022878f02aa 0xa8c14a418b82e2 0x5c4022846704d7 0x7ec09889d484eb))) (q (q (w 0xa8c35386a10f1e 0x9d40b8804508b6 0x62c0b886910316 0x4c4133869a8263) (w 0x464043821b0316 0x99c0d982868263 0x60a0c5c6910d36 0x21840958bcd0692)) (q (w 0xa744918185021a 0x46409884c508b6 0xbec2484183810e 0x58438b82f31382) (w 0x1efc3c781830e06 0xf8c086818b030a 0x1314491845b053a 0xa8c04381190262)))) (q (q (q (w 0x58610d804502e2 0x62c38181f90c39 0x99c22d829d07c6 0x86c09884c502c2) (w 0x21c0b882a3021a 0x4ec13541318232 0xc8c5e681c30226 0xddc1cb886107f2)) (q (w 0x4c413c855d0ab2 0x4340b880870232 0x86c095845b008a 0xca425f8804808b) (w 0x1bc17d841d0342 0x3182014c84f0052 0x116c251408788b2 0x95412585130c0a))) (q (q (w 0xe0430240298052 0x74c1a480f7094e 0x1c540148685008a 0xedc245849108ce) (w 0xa639784730112 0x3de2af82790515 0x3dc1f18bcf0e29 0x1a1453e849b0d3e)) (q (w 0x11cc04483b7047e 0x72430284db0362 0x12c35b80290386 0x6643978491062e) (w 0x1adc01481b10af6 0x14a07bc3170096 0x1c1c602861f0526 0xf4c53d871508b2)))))) (q (q (q (q (q (w 0x181426d80f70bfe 0xedc01481c90386 0x1c8c02580890d6e 0x124423983170d9e) (w 0x2fc59140298e5e 0x2fe57b83d680a7 0x3ca07bc34903a5 0x19dc27882d514f2)) (q (w 0x127400f410d8d06 0x2274086811395ee 0xa7c44e80be821b 0x46661f8000817f) (w 0x29d433c810101e9 0x2fc33f8683076e 0xeac4a440f5822e 0xd2456d867901fa))) (q (q (w 0x4042e681d3087a 0x2fc0c7867f076e 0x2fe08b80f51586 0x45c05f80ff07a9) (w 0x2fe08682dd05ae 0x176a07ac46d0d11 0xcac2e7410d888e 0x1b02084c1090d36)) (q (w 0x1c9a08bc24511de 0x11c400f41318a12 0x5c6040869c82c3 0x11c43924183803e) (w 0x13bc12c8182830b 0x2c844fa41838c0a 0x30ea0c5c1350832 0x19345af847f151a)))) (q (q (q (w 0x1a7409a8133025e 0x30ec0f786e08367 0x4bc233847b0942 0x5ec21384250266) (w 0x10620f7c1710366 0x1e40ef40d581aa 0x109c21284a11876 0x1e60d98133025e)) (q (w 0x4d409781330305 0x2d7c13f80d50307 0x1a740998135025e 0x1604392817102f6) (w 0x19340d981ef00f2 0x1e60998135025e 0x28206ac4ef0e45 0x60c0ec82c9142e))) (q (q (w 0x1e417084290846 0x1e40c2872280f3 0x60e0ec818a80f3 0x220c00b86550885) (w 0xb24050872506f6 0xa743fe829701e2 0x10a4211813502f6 0x5c421382e10266)) (q (w 0x86c20c81f70d3a 0xb22078c1d90316 0x10a421184810142 0x7b407881d905c2) (w 0x3c606480428143 0x11a4050813f0d39 0x35403c87270e4a 0x216438240a18142))))) (q (q (w 0x9fc03c87270e26 0x4bc5af80a10c9a 0x1c9434e8133026a 0x1f4184872680f3) (w 0x214c2468079084a 0x4bc09a80210266 0x32943f1407d80f2 0xb8416f807d0ffa)) (w 0x13cc0c1407d80f2 0x1e4010868300fa 0xfb 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,64878904459326),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,136903090692231),(12,1116993323237687393),(13,1071971074416238727),(14,74962293196214608231678120),(15,67078129041470),(16,1581239),(19,5030574912670249091632906623893639),(20,139104931930214),(23,76473782561661418319806620),(25,16846266539),(27,100614307520609),(28,16107036762),(30,139105067204698),(31,639039),(33,824254949143666803),(34,139104395567159),(36,9334975834338937225364),(37,139104932995265),(38,32341680553021391058903054),(41,118207634554976),(42,132499137585207),(45,16643981423),(48,1117024661265236065),(49,932341891634405515),(51,1071974372951294123),(56,5132066196709630052102306700738752),(58,5050926654774266365506549070626955),(59,1116976274834145337),(60,1876160),(62,2072805),(63,1753174),(64,516155),(65,2064447),(67,9335137999663006326960),(68,1139547611097399374),(69,5132066189152183310392660258373747),(74,55313890820066290302410778),(75,12885811264),(76,131949583581246),(77,65289853396423623583121544),(78,517963990832963647),(79,549499634591653950),(81,7986438199),(82,138552290492478),(83,13087727702),(85,968387179649851506),(87,121510464962674),(91,76473745587108479151554674),(92,616566985941803188153041789019),(95,119309226369078),(96,968387181864665235),(102,118209782112370),(103,909408),(104,12416393279),(105,4612235493320014839834),(107,544971292194054161),(108,563014831990071358),(109,1071971074416402571),(110,136903627563161),(116,1135012668877701136),(117,936862534161784971),(120,968374536943755379),(121,14362787926),(122,1080963973576777782),(123,14026547288),(124,14563418192),(132,869261254442213434),(133,963884131456082059),(134,684626314170916880),(137,100063746375734),(138,53332421574685),(139,1135012669683114043),(140,100063276548158),(141,7969961809431198228630),(142,873792345753075846),(143,74960559017599351705911430),(144,8855364976076176875535),(145,932341339932147846),(146,968374537212289166),(147,623994322433215862025000280111),(148,309521886154502435021900972058),(150,100065222778896),(152,1071982618349002864),(155,71939498793112199188775054),(157,909359),(158,14564253847),(159,64878904459323),(160,1425454),(162,864758206583922735),(164,113807641722990),(165,1121514519011115122),(166,100066833784966),(167,136354006147224),(168,100617193595030),(169,927808601366970415),(170,131399827767358),(171,98968060182643),(173,1116998272919207993),(174,7932933201199121899654),(176,549504032906731582),(178,1071974372951154827),(179,100617462112370),(181,963870386017198219),(182,644075225222864970),(183,1116978477548396571),(184,1876031),(185,55011880613501526771941424),(186,11544125578),(187,10403061895),(188,529884280496825145638911459375),(189,11677450286),(190,68726322602075),(191,1126034062429274226),(192,138546787246155),(195,16913383539),(196,9150512881256066572303),(198,85769491177500),(200,1099002567986659442),(203,139104932479090),(204,35738289111088),(206,136901480063090),(207,101167351947411),(208,932353986262294670),(209,9150666030033823858744),(210,138550679928951),(211,1085463729074946190),(212,8781469930986696687784),(213,626472923923406661850783613042),(218,63229100089403),(223,116562393710707),(226,130855776837774),(227,8412526042863006523531),(229,12214788154),(231,9335174021863425343602),(232,616563056268892237742038507655),(233,6510280784),(234,9335178538109181067445),(235,6510313560),(236,16980598898),(237,8892357563211104788625),(240,72846193301955953345216706),(241,16643973175),(242,1071953480082833547),(243,619045283613857858813426843762),(246,16980492402),(249,139104933027954),(250,5792840651227070472251),(251,100617327632498),(254,118211795902578),(255,117661905338483),(256,563012082338488378),(257,7158165463547801387146),(258,75264413948129777884455116),(261,62871780364736984255660168),(262,6419975880147105931289),(263,1135012671898681521),(264,1117025210953818167),(265,563012080190840879),(266,1134959887018057776),(267,824243403734728790),(268,138554572120160),(270,83569729544279),(271,134704335839346),(272,517946396499173398),(274,9298023757610624966720),(285,138002870722674),(286,563017030879117372),(289,1080992018103337110),(290,138548934615101),(291,130304208887976),(294,1085468127255666827),(295,76169927342866526766587951),(296,9335178522162302787698),(300,1876091),(301,6510313552),(302,9297861641767800684618),(303,517946396499173414),(304,16913490035),(305,72846562070181698247786638),(308,136905641074802),(310,76171477306277264442646680),(312,828762948495548531),(313,117661637206080),(315,549471593488007194),(317,4058639516323945988113),(318,7600923335263932358715),(320,1121520564311597170),(321,105560700477504),(324,72846193315466752160186507),(325,35738154917936),(326,71938982405888519332544646),(327,1116998268691046464),(330,7919747134),(332,927827292595167325),(333,75566202618106577855594610),(336,131957033328807),(337,12885418039),(338,508942495175229478),(339,1121514516997619865),(340,7785224124124392816731),(342,35738289143856),(343,972895731240714355),(344,824254950284402785),(347,101167351881842),(348,67078129041467),(349,1126024166489366642),(350,563009333156601885),(351,1080917242319331386),(352,1139542660073562226),(353,139104932741234),(354,1949819),(355,1071970524526592142),(358,137455329632370),(359,1139547610090717298),(361,4464643552723061112888),(371,1126024166220931186),(372,4612235507614672707613),(373,1139547611030020277),(375,14429921343),(378,436899196600541213),(379,1121514518608420979),(380,118209782366271),(381,113811266068650),(382,1130536011514323058),(383,4612122903329330552849),(384,549495785227149374),(385,6752292039786029432947),(386,824250001341431923),(387,9298244511514110591145),(388,15368855663),(392,13691871370),(393,35738087718941),(394,6715029224029075980314),(395,1966191),(396,16107036730),(397,62126769537071),(398,4612122917623988445210),(400,6752292039786029506675),(407,136353267253359),(408,574468862548852259710541946902),(409,495439944778039310),(410,508963937866612783),(413,698121168188039223),(414,132502896615563),(415,130855844044995),(422,1139547610090455154),(423,4612194984014454841361),(424,8892357580805304344770),(425,2064507),(428,67078128648239),(430,8412670175645416308881),(432,8892357580805304238225),(433,5387070839946965008443),(434,549504033309048879),(436,136349576257632),(437,1080978823225868465),(439,8338887703498350567538),(440,1139547609419292786),(442,76473745596113477034147954),(446,1080977168454828094),(447,117661972979858),(448,9187564044324550647983),(449,1139547609687883890),(450,1139547609419415666),(451,1139534962821079154),(456,64878568759355),(457,932341340536184971),(458,549504032637960239),(460,968374537346556018),(461,35737886384145),(463,9335178533709792256157),(464,396364601467912214),(465,531473140380483606),(466,35738154827823),(476,4462655056206179551408873255616652),(478,136349643120727),(479,14362271859),(481,549505682375499838),(484,968391028141899890),(485,16643973235),(486,8412692696941886718105),(488,64987363691607635306659955),(492,113257684557902),(493,9335174029557993103474),(494,8255332448),(495,1139547609688113266),(496,9224389950987553628274),(498,119304595710031),(502,7785350253504818626675),(503,950360137830416499),(505,7933027775691516592243),(509,53332488609809),(510,118761685409906),(512,1139547610493419634),(513,648571127262019631),(514,1121515067424546930),(515,481935743771074586),(516,1071970522982899882),(517,968374536943911051),(519,549502383840485438),(520,7084337940011500634262),(521,7637717720579176906808),(522,119311172780147),(523,1071971074416230539),(525,134704335569011),(526,932346290217803914),(527,1080959576268783678),(528,927847084542836800),(534,1116998268892332096),(535,463919145969770518),(536,74961333780832852032225344),(537,873799495061913738),(538,68725987041360),(539,9261130278809323151424),(540,1085468127255675049),(541,53332488675353),(543,100616455217266),(545,968354193495605302),(546,136355079848104),(548,96217804750987),(550,7600878278377810149430),(554,563012082338586641),(555,75264524628593670587252920),(579,9297978747454216478774),(580,113811735830663),(581,1687663),(582,137996629033022),(584,11677851755),(585,118761685672083),(591,3947959048583220944910),(596,864758206584176687),(597,62266763962507974419152955),(605,131955220938833),(612,1130536013192077488),(619,963884131455942790),(623,1026919682631073959),(629,1117024663345487984),(645,76473708761178723652837576),(670,131949650665584),(671,136347697217651),(695,1135039611141693582),(698,1080969473349263407),(700,118207634554904),(702,100615448510488),(706,12214788186),(710,932338585515204654),(712,138552290803808),(716,8781614063219014484102),(717,563012083009683516),(718,136353803870266),(719,977381183086927926),(722,118209782169742),(723,101712409403439),(725,80273610948710),(729,1080944184179867760),(730,623976791237723302306901311535),(731,62126769504303),(735,1080949679992873053),(740,227),(741,1121523862846480534),(746,510074822127205710385287487535),(753,1071953480082833543),(756,71939498806625747118448812),(757,684627416971264024),(758,70427825131357038657519750),(765,10201554968),(770,98967590600806),(778,544971292731129894),(780,117658214129692),(789,8855301932278463569979),(790,819735405792378934),(791,80273610948666),(798,8781415882291394625582),(799,80273610948704),(800,1007712),(801,4612167936026263920666),(802,113257952993358),(803,7896143326083057836171),(804,68725987041368),(805,113809789468807),(806,1135006073687965820),(814,16643973216),(816,132505715466441),(826,16443400371),(829,14362787959),(874,824256600021844111),(887,14362271834),(892,14362271850),(893,131955757604976),(894,508960090314367005),(896,138552827412599),(912,116010826260627),(929,136355548946544),(932,8781469930436605100166),(939,4464621029226963279897),(940,16107552879),(944,864776896872423488),(947,1117012018828288152),(950,833262149740863630),(951,1085481323207377038),(952,1080943082252017745),(953,824256600021844102),(963,68916594069877852527411339),(964,563000537063768138),(965,65289927052778483911098447),(966,12885909568),(967,123),(970,16107036779),(972,16644751479),(973,118209245298823),(975,16644489335),(977,11677474879),(980,481918149437308975),(985,118211527385238),(988,37783396511004687499534395),(989,8892357580805304279174),(990,101717040849042),(993,9187564034427402395801),(994,68725986951197),(1001,8892294527661272064134),(1002,657604169670852686),(1008,16643973226),(1011,1121530463741739208),(1014,9298280541963953766569),(1021,616566986126356214876518875309),(1024,864771402401169472),(1025,7932924192900087103622),(1027,14430003350),(1028,62128917250127),(1029,113811198787734),(1032,1085473625686343855),(1037,76473745654659174557671600),(1042,117661167575174),(1045,85768752603197),(1046,968379483135492160),(1049,1117010365533331514),(1053,100616656593031),(1065,819754099772031039),(1067,16912711773),(1072,14832705692),(1075,136353267245134),(1085,968391031765778567),(1087,119311374540934),(1093,12885426239),(1095,475405851566330863492138532906),(1098,9298244486775031799964),(1101,8781587041621451587723),(1102,1007731),(1104,3947959051882494025745),(1105,66524816007216),(1108,1071952928111419431),(1112,698116772289273935),(1114,873798944500670602),(1116,549472143847866410),(1124,1071974922707345558),(1125,563012082338488349),(1132,355820107844632593),(1134,1080943079768596527),(1135,436896998114123801),(1136,1085463728873414798),(1139,113810661916807),(1141,972895730905194646),(1142,563012083009585200),(1146,4612217503663067455550),(1147,114363102478511),(1156,1116998273120706712),(1157,864749956622573611),(1158,963853889651286074),(1164,100059182391339),(1165,2914864813214439653390),(1168,1071952929722949774),(1170,113813011087535),(1173,7637785312514188632203),(1174,131953610121328),(1179,968389382431228038),(1183,136905573990569),(1184,118211594494102),(1186,16107135088),(1188,114363102445743),(1191,11678310537),(1202,1071971074416271499),(1205,1071971074416623761),(1208,4612167953620597694493),(1209,968375087236817043),(1213,97318457368710),(1218,105563652882448),(1220,113809789468811),(1223,98967590600810),(1225,13825335343),(1229,9664684048),(1242,623997044324460250020454170818),(1243,131957033336999),(1249,9150287687527111827515),(1250,136349106495504),(1254,10403127431),(1259,62266099870727869073277062),(1268,136352327721024),(1272,563003284097818672),(1282,9335178535360402260172),(1283,14564352151),(1286,12214788202),(1289,71938982405888517386354822),(1291,16779190479),(1295,8781614063769106317451),(1301,549472143847800858),(1308,972895730905047175),(1313,118211594018951),(1319,9187523502031762817175),(1327,100617260572735),(1331,909370),(1332,1134969234678841402),(1333,62128917282895),(1336,9335178535360469369037),(1338,1026938926433427591),(1339,131955220668463),(1340,9187505488733838868674),(1341,9187505488733100589209),(1342,1139547610493149365),(1355,68723839295544),(1357,1139547611030290645),(1358,116009685147786),(1369,85768752554011),(1375,12214820918),(1378,7600923328665922953231),(1382,71939498950755776856178823),(1384,968374534997622918),(1397,119311374639250),(1398,131953610055734),(1399,7637771797866612899974),(1400,1071952929722843274),(1403,12214722614),(1406,8781582535822331199626),(1411,4612167953619255418909),(1412,128106460790951),(1417,1117025214578155693),(1419,563016478237351991),(1423,16107815023),(1424,116010692018355),(1426,873796744135131270),(1428,71938244391981243870298246),(1435,12214550591),(1437,13893132463),(1441,4501523500931586908186),(1447,136353804386393),(1450,132503567720617),(1451,6752183951195412414550),(1453,16912449647),(1458,864787345521631296),(1460,968374537145409671),(1461,9298244511517264707756),(1462,85768148836410),(1466,121510397894802),(1468,8892204438074592379026),(1474,1134992874514653275),(1475,1139547061341249709),(1477,13825335392),(1480,98967590600762),(1482,968374534997680271),(1484,544751652661578232786224021644),(1488,10469892124),(1491,909402),(1498,932353986262057098),(1518,9187505488733570433170),(1527,119311374590104),(1529,68723839295536),(1535,16779190447),(1544,10470252679),(1546,869294791224598582),(1558,138545579434077),(1564,16643973178),(1565,132507124932784),(1566,1026919682966642856),(1567,12214788211),(1569,869262905857409130),(1573,136347495292971),(1575,16644006008),(1578,1007718),(1581,7986897002),(1590,1116976276981882938),(1591,1139547609419407541),(1605,4612194984015662800913),(1606,563012082338586703),(1614,131949382230128),(1623,7674777891947433508999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400178 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8434184f70e45 0x214c24680a180f2 0x4d403c80210266 0x4c424840d5825e) (w 0x1e439280d508d2 0x96400f40d58b02 0x2840b887270612 0x30ec0ee83668143)) (q (w 0x109416f82db0942 0x4c603c80a1084e 0x1934392852502a9 0x4cc30284f700fa) (w 0x198c1558135025e 0x284196813108fe 0x1e603c80210d06 0x1b8405080d5142d))) (q (q (w 0x1e3c0a4407980f2 0xa243c381e080fb 0xd741a040a180f2 0x2d3c1d1405780ae) (w 0x15e03c805681ab 0x45e08b82450d21 0x2814097c353003d 0xfc2c084670cf6)) (q (w 0x262098c2dd065a 0x6ba099c32d007e 0x28c0e541358342 0xf8c1ef81a48293) (w 0x60e063807e82e3 0x120417d806300cd 0xb741b5864680cf 0x2ca4033837f05b2)))) (q (q (q (w 0x234165848100de 0x1c52033c0c70186 0xe343f3409f813e 0x234503837f05b2) (w 0x31c0618061030b 0x60c3c78759013e 0x19e196803f00ce 0xe8204fc2390461)) (q (w 0xeec1b680a905ca 0x520c5c57d0306 0x62c4b580158736 0x48c0bd806708fa) (w 0x2c9404f832d007e 0x2a7406382730596 0xeec07b808d0186 0x5e204fc1830afa))) (q (q (w 0x74c1dd85ff09ea 0x1e3c196803f0692 0xd41c78b9882f3 0x25941a1837f16ea) (w 0xab413c817900ca 0xcb401f8073036e 0x74a039c47d0042 0x4361a4835f021a)) (q (w 0x5e61bf82d9143d 0x31c059808d021a 0x27c033847d0306 0x640ff8280821b) (w 0xcf409b810b0b92 0xfc039817b049a 0x60c06180b3065a 0x27c032806708fa))))) (q (q (q (q (w 0x1e4086808d018e 0x7b4112843a80e7 0x11f401081ff0d62 0x8404680730be6) (w 0x19c0c180c70166 0x19c23e859880e7 0x30c039832d0faa 0x5e204fc08d018e)) (q (w 0x19c23e80c7066e 0x30c04680730c7e 0x100c0bd409f813e 0x115c28a82390bda) (w 0x42e03c832d007e 0x42c1de83690745 0xd440208389071a 0xd143b782c706be))) (q (q (w 0x1f54359863f013e 0x60c033847d00e6 0x8405980c3018e 0xdb416580a9065a) (w 0xc42033c079011a 0x1ce0b5837f05ba 0x27e033808d073a 0x42e196803f0825)) (q (w 0x13cc38b81610e29 0x1c6405081fd0cfe 0x14c020878f0216 0x8fc04f80f3075a) (w 0xfc33f86b30bfa 0x14e03382cb065a 0xdb405480d501e5 0x4e431e409f80ce)))) (q (q (q (w 0x10400f82230276 0xfc1ab83390622 0x3560f1847d065a 0x25ac0bd803b0029) (w 0x35400ac949068a 0x234054832d007e 0x78c04f83ad018a 0xfc00a403b88fa)) (q (w 0xd640bd4015865a 0x13cc1328381013f 0x7f422b8515127e 0x541a88357071a) (w 0xfc06283a9075a 0x19c04682cb065a 0x5603c803b08fa 0x5ac035802315f9))) (q (q (w 0x23400a803b8196 0x563c7847d00ce 0x17340cc839b0b19 0x194020834506be) (w 0xfc06283ad0c5a 0x11f4033808d065a 0xeec07b801a81ab 0x17bc06a80f30196)) (q (w 0x14c033808d002a 0x23401d401588fa 0x17aa00dc47d00ce 0x146403a862d047e) (w 0x6c06283a9075a 0x23400a823902b6 0x25c47a401580ce 0x10c401f80890d82)))))) (q (q (q (q (q (w 0xd2435881fd09e6 0xeb441683450142 0x11f402982cb0752 0x19cc046832d1002) (w 0x3ca00dc067002a 0x17cc339801b11be 0x14c033836d002a 0x48c106862c802b)) (q (w 0xfc2d9882d0af2 0x314033808d065a 0xee3c781328037 0xd5412d845502e1) (w 0x1d661f879f025a 0xf7c5c287890349 0x16143cf810110c2 0x7f41718075187e))) (q (q (w 0xec2c2892d187e 0xb2c1d4801b061e 0x14c185806706da 0xc4200ac079002a) (w 0x6e033801502d6 0x6c029c2dd06fd 0x1ca00ac08d002a 0x4ca00dc067011a)) (q (w 0x262039c78f142e 0xfc07d834506a2 0x1e3c1d682cb065a 0x6c039858100f2) (w 0x18b427b85aa80e7 0x16141ef825c80eb 0x40c43081030f3e 0x1cc03a830f05c6)))) (q (q (q (w 0x2341b682cb055e 0xea4062830b00ce 0x6c00a878f075a 0x2bbc04f401580f2) (w 0xc440328041187e 0x1e3c00a82dd03fa 0x314033832d007e 0x4ec25440158036)) (q (w 0xfc33d8aef02f6 0xc440208065065a 0x19c05881070f1e 0x23400a80b500a6) (w 0xdfc16c8824802b 0x6e04683ad0046 0x16ac27b84790529 0x5ec033808d0c5a))) (q (q (w 0xfc00a801b124a 0xfc0974053865a 0xfc0aa4073865a 0x6c0328347065a) (w 0x1ef41a64099802a 0x6ec47681a5070a 0x24b40fe8057025a 0x264506879f0cf6)) (q (w 0xd041a485c90f1e 0x23416580650ede 0x24940bd8a0700ce 0xcb401f80150036) (w 0xdfc1c681308133 0x3141a3876f16ea 0x23404c805300d6 0x14e00d801500ce))))) (q (q (q (q (w 0x19c61f846700e5 0x106c2c0847d140a 0x14c0df838b05ba 0xe542d54073811a) (w 0x1cc1a3806500ea 0x14c44e81ff018a 0x5400d892502f6 0x19c046832d007e)) (q (w 0x6e2e48190802b 0x1eea029c07905c5 0x1e41e6406780f2 0x4603c801080e7) (w 0x1a006c0790019 0x1e44da400780f2 0x23603c8a7880eb 0x29d204cc07914f5))) (q (q (w 0x1e4566409f80f2 0x32e03c83508143 0x142a06ac07917b9 0x1e40ed40f380f2) (w 0x3ee03c836081ef 0x812085c079026d 0x1e461e410d80f2 0x4be03c835c825b)) (q (w 0x137a098c0790bd1 0x1e4038413380f2 0x4de03c81d080e3 0x6aa0aac07906e9) (w 0x1e400e415b80f2 0x1e603c81c6803b 0x8433f80550571 0x154238871480ab)))) (q (q (q (w 0x24ac0ba40558e2e 0x15434d416185f6 0x1fb40a640558c82 0x7a0b5c0210096) (w 0x1a6c04086410146 0x1c6423480210cfe 0x35202ac71700aa 0xe9c43f40a3861e)) (q (w 0xf7c538808c81ab 0x26120b8c1f303b2 0x5e619684ab069e 0x223c0bc81ed0d81) (w 0x14d423d830d02d2 0xcb40c784830d76 0x51629a814482f3 0x1fc0b8c0af02e1))) (q (q (w 0x1aac0a289e909ea 0x5a444786b7065a 0x5e429a847b061a 0x5e61f383fa828b) (w 0x12ac08086b30ba2 0x51619681450d82 0x275a02cc05901f9 0x38c00580050202)) (q (w 0x63c20f417b817a 0x62e04086a28307 0x31b43538109007d 0x1a6c040804b020e) (w 0x29aa084c0830102 0x2cdc081869b16da 0x8401f80810d46 0x20cc21741098212))))))) (q (q (q (q (q (q (w 0x344103826e8323 0x1dc16940d1846e 0x222c2bb80810d4e 0x27434c40778212) (w 0x7c41f9409d8102 0xbe4177804307a2 0x19c401f832d018e 0x222c3d182a30102)) (q (w 0x2042ce40438212 0x2cc04582348357 0x1a6c4868a5f04ae 0x2741db81ab0106) (w 0xa8c338804300fe 0x62a021c0810212 0xf7c5bc83e314d6 0x1e8c01f8c6f02aa))) (q (q (w 0x19c421f86931116 0x20c08482a30102 0x2de40ce8b908117 0x10fc349888b0f46) (w 0x42415180810ce2 0x274404818a813b 0x1a6c04583b7007e 0x20a01fc0810086)) (q (w 0x59c5c8833d07b6 0x1a4c15b82030466 0xa8c04086710086 0x22e084888b0f46) (w 0x8b404ec1970105 0x20433880430116 0x272045c1090546 0x10c01f808b044e)))) (q (q (q (w 0x20408482a30ce2 0x222c15887a2807f 0x1a6c08482a30ce2 0x10e040803f0d4e) (w 0x8d2045c0c3006d 0x1a9c021808b01a2 0x204338869b007e 0x20a01fc1090546)) (q (w 0xfc12a82710586 0x222c3d182a30ce2 0x1fa021c0810212 0x2a405980c70322) (w 0x19c401f8143046a 0x42444587a30546 0x178c08e40838102 0x1a4c21c824d08fe))) (q (q (w 0x204338803f0286 0x42444587a30546 0x20cc03b869e8117 0xa8c338825504a6) (w 0xbbc040803f0212 0x10c04140778316 0x10e04080770d3e 0x10c12681430865)) (q (w 0x19c401f888b0f46 0x42404086930546 0x222c3d1804316aa 0x8ba021c03f0212) (w 0x22c45a809316aa 0x1a4c21c824d0392 0x204338803f0286 0x42444587a30546))))) (q (q (q (q (w 0x1dc041408b8086 0x31c0c240838116 0x50c34f8083046a 0x19c444587a3007e) (w 0x1dc08482a30102 0xc0401fc0430116 0x1de01f801e8087 0xfc06c40818916)) (q (w 0x22e10e86f68107 0x1dca04ec03f0231 0x11e403b40d1831e 0x42601f840e81b3) (w 0xdf208cc31700ed 0x1da08ec03f128a 0x1c2c29a8317193a 0x334496801e82ab))) (q (q (w 0x1c2c29a831702aa 0x1bec00f4155807e 0x5543858535062e 0x2f4055401f807e) (w 0x7e00f86a28157 0x64a0aac03f0329 0xfc0cc4185807e 0x64601f891a8317)) (q (w 0x2920c9c03f0785 0xfc1b240a5807e 0x601f8000832b 0x11320a9c03f02a5) (w 0xfc0c14197807e 0x60e3c78076807f 0xa0a0ccc46700ed 0x86c0a441ab8042)))) (q (q (q (w 0x6ce10d82108293 0x1c20dbc0211829 0x8408f40718096 0x6ee23f8262823f) (w 0x1da0dfc6fb00ed 0x29a435141c789ea 0x74609d80768397 0x76e2e5824b149d)) (q (w 0x1da084c10900fd 0x4ac0a641dd8796 0x1a2424386728257 0x7945848b6a829b) (w 0x79661f807683c3 0x2820f7c3071129 0x2bc2036c06d0902 0xc52181e70b02))) (q (q (w 0x1f9c1f2871e83cf 0x13a43a5847f0e8a 0x87c16b85830e6e 0x52c0f381370476) (w 0x8d439b84e90e96 0x1b645b481470b92 0x1b60d2806d0dda 0x1b603680c90349)) (q (w 0x4de19a842b02a9 0x2820aac0e5022d 0xdc412141a58192 0x242c35c41e78802) (w 0x6360c6862283e3 0x2bc20fcc3630c5d 0x1da095c1750256 0x22a413b41fb8cf6)))))) (q (q (q (q (q (w 0x29dc03b41ff8c2a 0x81e0f18076840b 0x8361d984150769 0x502108c14900ed) (w 0x564096421d95e2 0x14a096c1ad035e 0x6a0acc8071282 0xeba0d6c1fd04d2)) (q (w 0x1e3403b4223802a 0x89e14c81d6844b 0x129c408815f0039 0xd5439c81cd0096) (w 0x30b4148810f0bbe 0xd2437284810da2 0x188200ec1d303ae 0x76384801d022a))) (q (q (w 0x7419682270305 0x91c0d4401d8206 0x98405c84050946 0x12c3f68bff1886) (w 0x84242847f039a 0xf1408c873d0e12 0x41c300801d076e 0x760108a0d0f1e)) (q (w 0x283409d82c500ed 0x7600e81410042 0x8400e8a0d0331 0x70c0a0401d8f1e) (w 0x43e0d381408173 0x1a5208ac3bf0305 0x33c03b40438086 0x1d14234873e82bf)))) (q (q (q (w 0x2063c780808333 0x19e430788cb0d11 0x62e0de818a834f 0x1da0d5c1ab00ed) (w 0x228c34741bd95da 0x3d433c41c397e6 0x4d6240813481eb 0x8d20ebc47f0281)) (q (w 0x32401b42278562 0x8be3cf80768193 0x4b611382b10259 0xac40968167046d) (w 0x8c62448140825b 0x89a11dcbff0281 0x23ac02940c98192 0xafc34a422780e6))) (q (q (w 0x91612589728487 0x9540a183a90469 0x56e1ef815b059e 0x9c2123c8d90bb9) (w 0x71c03f424b84aa 0x1b7c2368718838f 0x4a6142812884a7 0x89a00ec01d0e2d)) (q (w 0x14c17680730446 0x4663c781188447 0x6f2113c4550e6d 0x2afc0894255957e) (w 0x96647b81408227 0x74279879500ed 0x2c84167425d913a 0x1e3c1084263869a))))) (q (q (q (q (w 0x384094819884cb 0xe42df81d9031a 0x11a418c85830206 0x9743c7826508ce) (w 0x6ea01cc055003a 0x2274108405580de 0x9e45598b428253 0x299c0e681611022)) (q (w 0x227409484710922 0x114081801d0042 0xe423e81ed0072 0x7bc2b784448253) (w 0x11f40e6806f04da 0x4a41a9821082c3 0x5ac60888e6831b 0x12440e6805502c2))) (q (q (w 0x41c0818129031a 0xe600e803908fa 0x1e3c01c848b0421 0x840f781a88073) (w 0x5a40a0847f039a 0x101c397405582c6 0x462083c7071566 0x50c0a041298292)) (q (w 0x51e0a381408287 0x502034c0690281 0x63c0ef41498392 0x5ae0d7814082c3) (w 0x5020c6c18f0eb1 0x66c0a0405d80ba 0x1be03781408333 0x5020cdc18f0905)))) (q (q (q (w 0x7040a041a98902 0x6ee5778140835f 0x5020e0c18f0605 0x27c0a040eb81d6) (w 0x7265948140813f 0xc820e6cb130281 0x2cec0a041df831e 0x8465c3814083df)) (q (w 0x50212ecb650281 0x2da40a042678eda 0x9b6405814084d7 0x502101c2030281) (w 0x23840a04271883a 0x82e105814084e7 0x50213ac7d30281 0x17b40a0427789ae))) (q (q (w 0xa0e0c783e084f3 0x502143c18f07d9 0x9340a042898816 0xa460c7897a849b) (w 0x502149c18f129d 0x63c36a42958822 0x3060c780c0852f 0x502085c10b0281)) (q (w 0xcf40a04299976a 0xa7e1c08140853b 0x502151c3930281 0x10240a041318262) (w 0xab63a481408557 0x50208dc18f0235 0x6840a042af8f36 0x1e603c81408343)))))))) (q (q (q (q (q (q (q (w 0x502031c0630281 0x11240a041238246 0xace49081408563 0x5020bdc18f02f5) (w 0x1b40a0418f83c2 0x4ae095814080db 0x502064c0c90281 0x56c0a041e18496)) (q (w 0x4d609a814082b7 0x502096c12d0281 0x7fc0a040f181e2 0x8416082628283) (w 0x10e021869e83ff 0x1e7c61f804b03fd 0x19c42e4867d0722 0x1f12025c0210072))) (q (q (w 0x84081860f036e 0x14cc02a8a2a836f 0x40c30780e1050a 0x7434781b70d12) (w 0xe401086710cfe 0x8401c804b0cfa 0x76010803915ee 0x1a42010c79f0225)) (q (w 0x9b201cc01d027e 0x8840a080a901be 0x15600e82248097 0x88a081c01d0951) (w 0x2a6c02941138792 0x192209fc2f7011a 0x78c02a408b8116 0x98c10481d480ab)))) (q (q (q (w 0xacc1364141869a 0x25c02a41b780de 0x22741034055803a 0x12a0f1ca6703ab) (w 0x122c037824103d6 0x4a40eb805500b6 0x12e0ea81e3113a 0x12c09481d703d9)) (q (w 0x4a40d981028097 0x12c09d878f0096 0x4e405481b68097 0x299c09d825f0442) (w 0x15623381ed0916 0x524250829f131d 0x26422c808706ae 0x1b4402a823f0c02))) (q (q (w 0x122c23b84710112 0x7404b813b0052 0x119c0258129008a 0x2a5c5ad402984ca) (w 0x299c00e80970052 0xc2c1748ba6808b 0xfc412d834904b2 0x8fc30080ff1742)) (q (w 0x7404b8a67008a 0x4ec014835316b6 0xcec136404b8916 0xab402085aa80ab) (w 0x2d405880ad04ea 0x12c23885ff00aa 0x9fc022823f00de 0x25c09d8a670916))))) (q (q (q (q (w 0x9942338b5b019e 0xa4094821b003a 0x75c05c87fa808b 0x2d6c58b805a8097) (w 0x299c00e80970052 0x32c075405584ca 0x8c146812b035a 0x22e406f81e904da)) (q (w 0x2d6c13f83531456 0x7404b8a670052 0xaac0d0816303de 0x4ec245806f0436) (w 0x154094826508ce 0xa60de8023808a 0x38c09181470439 0xac4136806f0352))) (q (q (w 0x8c3cf8254808b 0x1c540c9871c80ab 0x1e3c118806100b7 0xa204bc31700aa) (w 0x6ea014c78f187e 0x8f204cc1a90256 0x11c10540ad87ce 0xb408881af025e)) (q (w 0x37417b804505ba 0x5c00e80c7027e 0x1bc175810b03de 0xcc2016c1a903c2) (w 0x9e405480b30456 0x594020826d02d6 0xb403f82770b32 0x5c0d48583007a)))) (q (q (q (w 0x6a4014818700de 0x18c098402d812e 0x19d428d403d8352 0xf3c11a83b1136e) (w 0x11e15382570176 0x1a3c13f84530159 0x160c33e81d90d0e 0x19cc33886890cfe)) (q (w 0x1e3c0d48023003a 0x11c0884063805a 0x48c02288c90546 0x7406680c70b4a) (w 0x11600b806f0352 0x44413483f70771 0x54059822d0036 0x9b4107807902d6))) (q (q (w 0xf40208035061e 0x166413b800b02ca 0x7b42e48281008a 0xb40378063002e) (w 0x6e04b81a9003a 0xb6011801d0299 0xd60d48a130531 0x1a1434381b50ce1)) (q (w 0x6c40c740458046 0x1a340e681c302ea 0x8c338801d0ce6 0x36c0d680ca808f) (w 0x27c45c809903d2 0x2afc33b80770cf6 0x19c4347827f15ee 0x11c0b1801d0ce6)))))) (q (q (q (q (q (w 0xaac03781a10066 0x8c2c1804503b2 0x4ca019c1a90036 0x4d4087827914fa) (w 0x166401a887f0082 0x10600d82310352 0x42c18782451005 0xb1c0258343027a)) (q (w 0x10403883c706ae 0x106118801b0352 0xac08880730135 0x31c2d282a301ca) (w 0xae0f7805300de 0x92407182730221 0xac138812302ea 0x23240db81430266))) (q (q (w 0x6a400e80c70b4a 0xae118806f0036 0xd40b2801902bd 0x8c41e5878f0352) (w 0x2324079802a8033 0x1bc0d48019018e 0x61c019801b0422 0x10404440198352)) (q (w 0x6411d81e104c2 0x6c196806f03de 0x2e401e40198066 0xae00d824d001a) (w 0x71401a80cd0391 0xa8c08840358352 0x31c2d283990562 0xdbc029403d80de)))) (q (q (q (w 0x9b418782fd002a 0xf40b285990536 0x172401a800b0056 0x6a400d801d0462) (w 0xcc00c81ef00de 0x1e7c55f84a88017 0x2c0c6801d0046 0x30c0bb80588033)) (q (w 0x34404781c08037 0x772015c0c70b4a 0xce005878f031a 0xd605e81f701a1) (w 0x10b201ec01d03e1 0x1e3c005818d003a 0x3944e1828a8083 0x33406384431312))) (q (q (w 0x1d0c61c87990372 0x10401980230076 0x9a019c00b0032 0x3fc0a78767195e) (w 0x1e6451c887b01ce 0x30c035864b007e 0x2c0198003000a 0x8ba00cc0190f1e)) (q (w 0x2c011868508f2 0x9c0118abe804f 0x2c09d807c804f 0xd5c08981108067) (w 0x262420b80e506be 0x33406388070886 0x7401983cb0f32 0x9c00c847d0046))))) (q (q (q (q (w 0x6943cc8032807f 0x11f4013803f00d6 0x11bc04e40198032 0x9e00580230d12) (w 0x2a6a01fc1d90281 0x15a020c1d905ce 0x540f380d50146 0x5600b82cf0082)) (q (w 0x11e5758b7507bd 0x73a029c1170635 0x8a41d840418082 0x9a428c81ad03fa) (w 0x3e202bc075011a 0x34402f84930ee2 0x1c54063802b0382 0x2c01d84ef077e))) (q (q (w 0x9e00c8027002e 0x16603580c50141 0x1a24109803f0d1d 0x8c00e86730ce2) (w 0x172401380190016 0xf3c0728110807f 0x110c0f38989002a 0x10414182cd018e)) (q (w 0x8c00e81d903e6 0x5600c80170016 0x40406f86430c25 0x31c22185d11312) (w 0x13d403f8c8b019a 0x1ae435986b70d82 0x8c00e86910d76 0x5400c80170016)))) (q (q (q (w 0xec01385c9007e 0x5541f381ca8083 0x19403f85a50d32 0x1a6c354862f09ea) (w 0x6400b801d0d3e 0x9c2e4803f002a 0x55404a40638076 0x31c2d2806b81be)) (q (w 0x49c03280410f1e 0x9c2e4801500c6 0x2c00c803f002e 0x5f42cd406f803a) (w 0x1c0437784f504fe 0x1bc03f86fb0df2 0x172401f801500c6 0xd4020803b004e))) (q (q (w 0x2c013803f002e 0x19ec06c40158032 0x11e404e40278d0a 0x7b201dc0230d0a) (w 0x11f41968089017e 0x226a01fc0230032 0x7a40d680750196 0x19403b8c3f0f52)) (q (w 0x1a1c23a867708fa 0xff2020c68f04fe 0x10431681e50b3e 0x1a1c23a847d00b2) (w 0x19fc01f80270d1e 0x8c00e86730ce2 0x6400a878f0016 0x1240a88160804f))))))) (q (q (q (q (q (q (w 0x21404780870222 0x344143815900be 0x3741e3802b0382 0x5c005801d018e) (w 0x7b400c832d0112 0x95c219402b88fa 0x43450f829117de 0x74c1a4833f1036)) (q (w 0xedc00b800b0056 0x9c19680890cc2 0xae00a847d0032 0xac00a847d030d) (w 0x15c1ab8416807f 0x31c06680a70886 0x10600b847d073a 0x1ac435b84f50105))) (q (q (w 0xbfc2ee40498d82 0x1a7c2d58a1f06be 0x12401984f50e02 0x160c17e8017003a) (w 0x1fc005813b08fa 0x9c015803f0082 0xd40118019002a 0x6401380170016)) (q (w 0x10403f400b807e 0xcc27784f503da 0x5423e80230e2a 0x2e00580270032) (w 0x140a380c30609 0xb408081a6802b 0x5e00580230d1e 0x6634a89f10dd9)))) (q (q (q (w 0xc34048816d0b49 0x31c49b870707e6 0x60c1ec84ef18b6 0x2442d2805d0976) (w 0x2c58f893707e6 0x42401480c701e2 0x9e3c7800b163e 0x2c07880c707e5)) (q (w 0x173408081728053 0x19c453b891904f6 0x2c01381b90cf2 0x8c344801d0ce6) (w 0x9c53b80388057 0x654013402d8016 0x202428183348067 0x14bc32282430b6e))) (q (q (w 0xb40dc80330a7e 0x8da016c00b004e 0x4e40278305024a 0x6e462582a5030a) (w 0x7401684e7051e 0x31c005802714ee 0x814013402d8056 0x642019c78f0016)) (q (w 0x184c0808575158a 0x1ab401e86b10dfa 0xd6013801d0016 0x76c0ab85a70465) (w 0x31c182820d0542 0x1a5413e828a8073 0x67a01ec00b003a 0xf943c5403f8b4e))))) (q (q (q (q (w 0x5ec01e834b007e 0x31c0058a770072 0x7402940398372 0xb401c8034807b) (w 0xca016c02b004e 0xb6016807f09e2 0x18ac019c0df0129 0x23745ca81010b4a)) (q (w 0xd6063801f0d76 0x29dc25d81210665 0x18ac1d240398dce 0xb9401a80390202) (w 0x1aec01380c7041a 0x2c00f86a3003a 0x7e015802d0a7a 0x14f40058a770211))) (q (q (w 0x7e0168027003e 0x12ec2ed80510665 0x1872015c6df14ee 0xb94015402d8626) (w 0xb40bd8101041a 0x19fc005869b018e 0x7435981b90046 0x424013801f0e32)) (q (w 0x9c53b801f07ba 0x27340d1401f8016 0x1afc03080c90472 0x7c055825d0b4a) (w 0x8c00e86730016 0x8c0d58672804f 0x1b2015c78f003a 0x2b441c186b108aa)))) (q (q (q (w 0xac407780ed0ba2 0x2ac12e85a50202 0x7433980c70016 0x1d84535402d8046) (w 0x1ab4013802b005a 0x9e00f801d0016 0x13d4015c78f0841 0x7435b802700fe)) (q (w 0x172405b40278016 0x15400b800b015e 0x5d41334017803e 0x59c4e6890904de) (w 0x1a4157826b0406 0x7406680610006 0x56a016c39d014e 0x1aa201ac2eb0b92))) (q (q (w 0xe600586950402 0x745ab806b0511 0x34a01fc0c7073a 0x9ac03680df03d2) (w 0xd401c803f055e 0x2c0668119015e 0x5c016878f004e 0x2afc0fd4017803e)) (q (w 0x5c005802301ea 0x62c082899a8073 0x315462787570bf6 0x24101823900ee) (w 0x1843cc8003000a 0x5c013800b163e 0x24c02340038072 0x7cc16185c902fe)))))) (q (q (q (q (q (w 0x3234371400583b2 0x46427a87010dde 0xc002807f0016 0x1ae2001c01f002e) (w 0x1a4435686b1028a 0x16001800b003a 0x6200bc19b03d9 0x89c38340198016)) (q (w 0x46400c8051026e 0xf408084bb01d2 0x7400281b9002e 0x2c0018a77003e) (w 0x30c034812c8007 0xb4275811c800b 0xc344801f0016 0xbd431140198046))) (q (q (w 0x1d1421a84bb0202 0x2bc3858035061a 0x1a2435181bf0dce 0x643c7801f0046) (w 0xc39c800b163e 0x15d4090849e8033 0xc3417a86230202 0x1a8c00e870b0e72)) (q (w 0xc00c800b0dce 0x19040e387148007 0x66001800b04a6 0x86415e81f50c39) (w 0x2bc38180350e3e 0x190402d80190e32 0x94c00e86b30d36 0x8c001867f0016)))) (q (q (q (w 0x5c10a4019803e 0x6e400f800b0d36 0xc35987190032 0xabc5684003803a) (w 0xfcc0128304802f 0x2c06380c1041a 0x46c11a4019877e 0x7e12b83cf0f86)) (q (w 0xf2c005848b0001 0x9600580428003 0xd9c1d985130991 0x66402580670f66) (w 0xde41f78011042e 0x24dc12280e30e42 0xe7406380290562 0x540f0823b0016))) (q (q (w 0x4040008003013a 0x2c245878f0212 0x1da013c03b0023 0x4401389930032) (w 0x452008c78f0016 0x122c000804501ba 0x24414a40018016 0x740638029126e)) (q (w 0x20200ac0150016 0x1140058015077e 0x272000c0010022 0x5600580011326) (w 0x663c781d10001 0x20ac0ef80330b49 0x31c06086b70d3e 0x7400c83bf09de))))) (q (q (q (q (w 0x4008878f0016 0x8c0104001802a 0x2e2c00280368023 0x1dc2338993065e) (w 0x1600580010022 0x177441d80d70bfd 0x1e01b84e9000e 0x1c2f281890099)) (q (w 0x94411d839f0fc2 0x27a4433800303b2 0x1e640578c39003a 0xaca003c00b0002) (w 0x5600b8069028e 0xc0eb82b1023e 0x1ee43834017818e 0x1d2a00cc4e90e6e))) (q (q (w 0x1c00c85e505fe 0x40461c801d13d2 0x143cc80cd002e 0x1e00880010f1e) (w 0x5e49b821f01a1 0x236400b801b1389 0x1f841c38169005e 0xc0ec823b0b92)) (q (w 0x1e6405780c710ce 0x30e432e80070016 0x43c7800513d2 0x25200bc01d0022) (w 0x270c00b801902de 0x1e64063865d000e 0x1e3c00289e91872 0x173a002c011003a)))) (q (q (q (w 0x1e34c86a902f2 0x1b7c2ed88a10e2d 0x1c440c082f48023 0xfec2e640178c52) (w 0x76434783e70202 0x19e400080030476 0x8c33e867f0016 0x5c408085b48033)) (q (w 0x19cc00280010006 0x19fc0058671003a 0x65a00cc0190046 0x6433d80230016) (w 0xc5200cc0230cfa 0x183c33e83e901c2 0x19e4338867f0032 0xaa00cc0230016))) (q (q (w 0x3f2010c01d0016 0x334063825d1162 0x1ac401084f500fe 0x1ab411d84370d6e) (w 0x400c86b90016 0x1ac2010c01d0006 0x1acc35c8021028a 0x2c00e86910d5a)) (q (w 0x9e08082468043 0x6401180150885 0x2ac00ac00303ae 0x400580c70562) (w 0x40400340298032 0x4001800502e2 0xae00586950d36 0x1e3c015802500fd))))))))) (q (q (q (q (w 0xae02382ce804b 0x75c0f6800b0149 0x73a016c0010006 0x7cc01785c90576) (w 0x2c00e817103b2 0xc0028001033a 0x54c016401d8032 0x22a016c78f0016)) (q (w 0x1bbc380871501fe 0xa40f6807f09ea 0xb4001800103ae 0x5c42e4802a8053) (w 0x1400080030016 0xac2ea824e8057 0x2c00c802902f6 0x1692017c021004a))) (q (q (w 0x1ea406f81e9052e 0x177c2ec830d063a 0xce13f80c711b2 0xcc0b482ff0bbd) (w 0x84127802f0067 0x2c0bd802b004a 0x4401480190202 0xa401280210202)) (q (w 0x9c37140118016 0x1fc37c84f502d2 0x9401680210022 0x32008c00b0052) (w 0x52006c29d049a 0x5600c8001019a 0x13d437181070d3d 0xb4005801500fe)))) (q (q (q (w 0x34008801d10ae 0x640028001033a 0xaa42d2400d8006 0x1c00d8b95126e) (w 0x215c3c786950d32 0x2c008801d0b22 0x640638001019a 0x1b7458386e4800f)) (q (w 0x8d200ac6170dda 0x3dc03d815d0526 0x2d5c06885a50062 0xcc00d8b9501f6) (w 0x7c0038015002e 0xe74063814b019a 0x342c8819d0042 0x14008801d0016))) (q (q (w 0x600180010032 0x13d437189710d3d 0x1bbc37c87010c32 0xb4005800100fe) (w 0x7e2000c011003a 0x1b0c36784f508ee 0x4c568807f0016 0x433b8009001e)) (w 0x46 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h79 h80 h93 h95 h109 h111 h112 h115 h117 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2400178 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1288,(R u63 Z2388 63),(R Z3935 u117 117)⟩,⟨(R u1 Z426 1),Z1507,(R u127 Z2852 127),Z4042⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1836 98),Z3075,Z4123⟩,⟨(R u82 Z1108 82),Z2114,(R u127 Z3254 127),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1364 u155 155),(R u34 (R u18 Z2561 18) 34),(R Z3956 u117 117)⟩,⟨(R Z507 u66 66),(R u63 Z1557 63),(R Z2906 u128 128),(R (R Z4060 u93 93) u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1938 98),Z3124,(R Z4141 u115 115)⟩,⟨Z1167,(R Z2192 u171 171),Z3495,Z1167⟩⟩,⟨⟨(R u65 Z239 65),Z1401,Z2693,(R Z4005 u115 115)⟩,⟨Z554,(R (R Z1654 u95 95) u128 128),(R Z2962 u123 123),Z4078⟩,⟨Z936,(R Z2006 u111 111),(R Z3200 u190 190),Z4162⟩,⟨Z1211,Z2240,Z3866,Z1211⟩⟩,⟨⟨Z336,Z1438,(R Z2801 u117 117),Z4026⟩,⟨Z628,(R u98 Z1742 98),Z3015,Z4107⟩,⟨Z1021,Z2053,(R u63 Z3232 63),Z1021⟩,⟨Z1231,(R Z2302 u173 173),Z3914,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1319 82),(R u63 Z2399 63),Z3939⟩,⟨(R u65 Z443 65),Z1538,(R Z2880 u184 184),Z4046⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1841 98),(R Z3094 u188 188),(R (R Z4128 u109 109) u117 117)⟩,⟨(R u82 Z1119 82),(R u98 Z2145 98),(R u63 Z3267 63),(R u82 Z1119 82)⟩⟩,⟨⟨(R Z189 u66 66),Z1370,(R u98 (R u82 Z2587 82) 98),Z3960⟩,⟨Z512,(R u63 Z1568 63),(R Z2911 u128 128),(R Z4064 u93 93)⟩,⟨(R u82 Z903 82),(R u98 Z1948 98),(R u63 Z3128 63),Z4148⟩,⟨(R Z1177 u95 95),Z2200,Z3635,(R Z1177 u95 95)⟩⟩,⟨⟨Z293,Z1423,(R Z2721 u181 181),Z4012⟩,⟨Z558,(R u98 (R u65 Z1692 65) 98),Z2978,(R Z4086 u112 112)⟩,⟨(R Z965 u115 115),Z2011,Z3210,Z4166⟩,⟨Z1215,Z2253,Z3899,Z1215⟩⟩,⟨⟨(R u79 Z343 79),Z1443,(R u63 Z2808 63),Z4030⟩,⟨Z671,Z1765,(R u63 Z3023 63),Z4111⟩,⟨Z1038,(R Z2062 u112 112),(R u63 Z3236 63),Z1038⟩,⟨Z1235,Z2333,Z3918,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1328 82),(R (R Z2458 u16 16) u176 176),(R Z3945 u93 93)⟩,⟨(R u65 Z450 65),Z1542,Z2886,(R Z4050 u93 93)⟩,⟨(R (R u80 Z829 80) u112 112),(R (R Z1903 u109 109) u117 117),Z3113,(R Z4132 u109 109)⟩,⟨(R Z1151 u151 151),(R u98 Z2154 98),(R u63 Z3271 63),(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1389 u95 95) u123 123),(R Z2619 u179 179),Z3988⟩,⟨(R u79 Z543 79),(R Z1628 u160 160),(R Z2938 u185 185),(R Z4069 u109 109)⟩,⟨(R u82 Z910 82),(R Z1982 u167 167),(R u63 Z3138 63),(R Z4154 u115 115)⟩,⟨Z1182,(R (R Z2219 u111 111) u123 123),Z3703,Z1182⟩⟩,⟨⟨Z310,Z1427,Z2753,(R Z4018 u93 93)⟩,⟨(R u80 Z597 80),(R u98 Z1730 98),Z2995,(R Z4094 u117 117)⟩,⟨(R u82 Z997 82),Z2025,Z3220,(R u82 Z997 82)⟩,⟨Z1222,Z2265,Z3903,Z1222⟩⟩,⟨⟨Z349,(R Z1469 u157 157),(R u63 Z2817 63),(R Z4034 u93 93)⟩,⟨Z707,Z1790,(R u63 Z3030 63),(R Z4115 u112 112)⟩,⟨(R (R Z1071 u93 93) u117 117),Z2076,(R u63 Z3240 63),(R (R Z1071 u93 93) u117 117)⟩,⟨Z1264,Z2345,(R Z3924 u93 93),Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1337,Z2488,Z3950⟩,⟨Z498,(R Z1548 u93 93),Z2897,(R (R Z4055 u93 93) u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),(R (R Z3120 u123 123) u128 128),(R Z4137 u112 112)⟩,⟨Z1156,(R u98 Z2163 98),Z3317,Z1156⟩⟩,⟨⟨(R u65 Z232 65),Z1394,Z2664,Z3996⟩,⟨Z547,Z1643,Z2957,(R Z4074 u117 117)⟩,⟨Z917,Z1988,(R (R (R Z3175 u93 93) u109 109) u117 117),(R Z4158 u117 117)⟩,⟨Z1191,Z2229,Z3817,Z1191⟩⟩,⟨⟨(R u79 Z331 79),Z1432,Z2793,Z4022⟩,⟨(R u80 Z610 80),(R u98 Z1736 98),Z3003,Z4102⟩,⟨(R u82 Z1007 82),Z2041,(R Z3225 u128 128),(R u82 Z1007 82)⟩,⟨Z1226,Z2294,(R Z3908 u109 109),Z1226⟩⟩,⟨⟨(R u80 Z399 80),Z1500,(R u63 Z2824 63),Z4038⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1826 98),(R u63 Z3037 63),(R Z4119 u117 117)⟩,⟨Z1076,Z2094,(R u63 Z3244 63),Z1076⟩,⟨(R Z1282 u93 93),(R (R Z2377 u109 109) u112 112),Z3929,(R Z1282 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1290 18),(R u63 Z2390 63),Z3936⟩,⟨(R u65 Z434 65),Z1509,(R (R Z2855 u115 115) u117 117),Z4043⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1837 98),Z3091,(R (R Z4124 u109 109) u112 112)⟩,⟨(R u82 Z1109 82),(R Z2115 u109 109),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1366 u155 155),(R u98 (R u82 Z2577 82) 98),Z3957⟩,⟨(R Z509 u66 66),(R u63 Z1560 63),(R Z2907 u128 128),(R Z4061 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),(R u63 Z3125 63),(R Z4142 u115 115)⟩,⟨Z1168,(R Z2193 u171 171),Z3496,Z1168⟩⟩,⟨⟨Z244,Z1404,(R Z2696 u115 115),(R Z4006 u115 115)⟩,⟨(R u79 Z555 79),(R u34 (R u1 Z1663 1) 34),(R Z2964 u123 123),Z4080⟩,⟨Z948,(R Z2008 u111 111),(R Z3201 u190 190),Z4163⟩,⟨Z1212,Z2241,Z3868,Z1212⟩⟩,⟨⟨(R u79 Z340 79),Z1439,(R Z2802 u117 117),Z4027⟩,⟨(R u79 Z645 79),(R u98 (R Z1745 u66 66) 98),Z3016,(R Z4108 u115 115)⟩,⟨Z1023,Z2056,(R u63 Z3233 63),Z1023⟩,⟨Z1232,Z2329,Z3915,Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1322 82),Z2446,Z3942⟩,⟨(R u65 Z446 65),Z1539,(R Z2881 u184 184),Z4047⟩,⟨(R u80 Z814 80),Z1852,(R Z3096 u188 188),(R Z4129 u109 109)⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),(R u63 Z3268 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1375,Z2603,Z3982⟩,⟨Z522,(R u63 Z1571 63),Z2912,Z4066⟩,⟨(R u82 Z906 82),Z1955,(R u63 Z3135 63),Z4150⟩,⟨(R Z1179 u95 95),Z2205,Z3637,(R Z1179 u95 95)⟩⟩,⟨⟨(R Z295 u66 66),Z1424,(R Z2722 u181 181),Z4014⟩,⟨Z562,(R u98 (R u65 Z1694 65) 98),Z2989,Z4090⟩,⟨(R Z966 u115 115),Z2019,Z3211,Z4167⟩,⟨Z1216,Z2257,Z3900,Z1216⟩⟩,⟨⟨(R u79 Z344 79),Z1444,(R u63 Z2811 63),Z4031⟩,⟨(R u80 Z699 80),Z1768,(R u63 Z3024 63),Z4112⟩,⟨Z1039,(R Z2063 u112 112),(R u63 Z3237 63),Z1039⟩,⟨Z1248,Z2339,Z3921,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1329 82),(R (R Z2459 u16 16) u176 176),Z3946⟩,⟨(R u65 Z452 65),Z1545,Z2889,(R Z4052 u93 93)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1904 u109 109) u117 117),Z3117,(R Z4134 u112 112)⟩,⟨(R Z1153 u151 151),(R u98 Z2157 98),(R u63 Z3272 63),(R Z1153 u151 151)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1390 u95 95) u123 123),(R Z2620 u179 179),Z3992⟩,⟨(R u79 Z544 79),(R (R Z1629 u16 16) u160 160),Z2944,(R Z4070 u112 112)⟩,⟨(R u82 Z912 82),(R Z1983 u167 167),(R u63 Z3139 63),(R Z4155 u115 115)⟩,⟨Z1184,(R (R Z2221 u111 111) u123 123),Z3756,Z1184⟩⟩,⟨⟨(R u79 Z328 79),Z1428,Z2755,Z4019⟩,⟨(R u80 Z598 80),(R u98 Z1731 98),Z2997,Z4096⟩,⟨(R u82 Z998 82),Z2029,Z3221,(R u82 Z998 82)⟩,⟨Z1223,Z2269,Z3905,Z1223⟩⟩,⟨⟨Z353,(R Z1470 u157 157),(R u63 Z2820 63),Z4035⟩,⟨(R u80 Z712 80),(R Z1795 u115 115),(R u63 Z3031 63),Z4116⟩,⟨(R Z1072 u117 117),Z2083,(R u63 Z3241 63),(R Z1072 u117 117)⟩,⟨Z1265,Z2374,Z3925,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1341,Z2499,(R Z3951 u109 109)⟩,⟨Z501,(R Z1549 u93 93),Z2898,(R (R Z4056 u93 93) u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1932 98),(R Z3121 u123 123),(R Z4138 u112 112)⟩,⟨Z1161,Z2166,Z3318,Z1161⟩⟩,⟨⟨(R u65 Z233 65),Z1395,Z2665,(R Z3998 u109 109)⟩,⟨Z548,(R u80 Z1644 80),(R Z2959 u123 123),Z4075⟩,⟨Z922,Z1991,Z3177,(R Z4159 u117 117)⟩,⟨Z1192,Z2230,Z3823,Z1192⟩⟩,⟨⟨Z333,Z1433,Z2794,Z4023⟩,⟨Z611,(R u98 Z1737 98),Z3004,Z4103⟩,⟨(R u82 Z1009 82),Z2043,(R Z3226 u128 128),(R u82 Z1009 82)⟩,⟨Z1227,(R Z2297 u173 173),(R Z3909 u112 112),Z1227⟩⟩,⟨⟨Z402,Z1501,(R u63 Z2826 63),Z4039⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1827 98),Z3071,Z4120⟩,⟨(R u18 Z1089 18),Z2106,(R u63 Z3245 63),(R u18 Z1089 18)⟩,⟨(R Z1283 u93 93),(R (R Z2378 u109 109) u112 112),(R Z3930 u109 109),(R Z1283 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1306 18),(R u63 Z2394 63),Z3937⟩,⟨(R u65 Z440 65),Z1510,Z2859,(R Z4044 u115 115)⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1839 98),(R Z3092 u188 188),(R Z4126 u109 109)⟩,⟨(R u82 Z1113 82),(R Z2116 u109 109),(R u63 Z3265 63),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1367 u155 155),(R u98 (R u82 Z2583 82) 98),Z3958⟩,⟨(R Z510 u66 66),(R u63 Z1562 63),(R Z2909 u128 128),(R Z4062 u93 93)⟩,⟨(R u82 Z901 82),(R u98 Z1943 98),(R u63 Z3126 63),(R Z4144 u117 117)⟩,⟨Z1174,(R Z2195 u171 171),Z3553,Z1174⟩⟩,⟨⟨Z276,Z1413,(R Z2697 u115 115),(R Z4008 u117 117)⟩,⟨(R u79 Z556 79),(R u34 (R u1 Z1668 1) 34),Z2965,Z4082⟩,⟨Z951,(R Z2009 u111 111),Z3208,Z4164⟩,⟨Z1213,Z2242,Z3895,Z1213⟩⟩,⟨⟨(R u79 Z341 79),Z1441,(R Z2804 u117 117),(R Z4028 u115 115)⟩,⟨(R u79 Z646 79),Z1746,Z3017,(R Z4109 u117 117)⟩,⟨Z1027,(R Z2058 u112 112),(R u63 Z3234 63),Z1027⟩,⟨Z1233,Z2330,Z3916,Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1323 82),(R Z2456 u176 176),Z3943⟩,⟨(R u65 Z447 65),Z1540,(R Z2883 u184 184),Z4048⟩,⟨(R u80 Z815 80),Z1866,Z3111,(R Z4130 u109 109)⟩,⟨Z1126,(R u98 Z2151 98),(R u63 Z3269 63),Z1126⟩⟩,⟨⟨(R Z191 u66 66),Z1381,(R Z2615 u179 179),Z3984⟩,⟨(R u79 Z539 79),Z1606,(R Z2933 u185 185),Z4067⟩,⟨(R u82 Z907 82),Z1958,(R u63 Z3136 63),Z4152⟩,⟨(R Z1180 u95 95),Z2211,Z3639,(R Z1180 u95 95)⟩⟩,⟨⟨(R Z299 u66 66),Z1425,(R Z2724 u181 181),Z4016⟩,⟨Z565,(R u98 (R u65 Z1695 65) 98),Z2992,(R Z4091 u115 115)⟩,⟨(R Z967 u115 115),Z2020,Z3212,(R Z967 u115 115)⟩,⟨Z1217,Z2258,Z3901,Z1217⟩⟩,⟨⟨Z345,Z1445,(R u63 Z2814 63),Z4032⟩,⟨(R u80 Z700 80),Z1777,(R u63 Z3025 63),Z4113⟩,⟨Z1043,Z2064,(R u63 Z3238 63),Z1043⟩,⟨Z1254,Z2341,Z3922,Z1254⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1332 82),(R (R Z2460 u16 16) u176 176),Z3948⟩,⟨Z455,Z1546,Z2891,(R Z4053 u93 93)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,(R (R Z3118 u123 123) u128 128),(R (R Z4135 u112 112) u115 115)⟩,⟨(R Z1154 u151 151),(R u98 Z2158 98),(R u63 Z3273 63),(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1392 u95 95) u123 123),Z2647,Z3994⟩,⟨(R u79 Z545 79),(R (R Z1630 u16 16) u160 160),Z2945,Z4072⟩,⟨(R u82 Z914 82),(R Z1984 u167 167),(R u63 Z3140 63),(R Z4156 u115 115)⟩,⟨Z1187,(R (R Z2222 u111 111) u123 123),Z3810,Z1187⟩⟩,⟨⟨Z329,Z1429,Z2778,Z4020⟩,⟨(R u80 Z604 80),(R u98 Z1732 98),Z2998,Z4098⟩,⟨(R u82 Z999 82),Z2031,Z3222,(R u82 Z999 82)⟩,⟨Z1224,(R Z2271 u112 112),Z3906,Z1224⟩⟩,⟨⟨Z382,(R Z1471 u157 157),(R u63 Z2821 63),Z4036⟩,⟨Z722,(R Z1796 u115 115),(R u63 Z3035 63),Z4117⟩,⟨(R (R Z1074 u93 93) u117 117),Z2086,(R u63 Z3242 63),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1271,Z2375,Z3927,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1356,(R (R Z2537 u115 115) u117 117),(R Z3952 u112 112)⟩,⟨Z504,(R Z1550 u93 93),Z2901,(R Z4058 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1936 98),(R (R Z3122 u123 123) u128 128),(R Z4139 u112 112)⟩,⟨Z1162,Z2170,Z3328,Z1162⟩⟩,⟨⟨(R u65 Z237 65),Z1399,Z2690,(R Z3999 u112 112)⟩,⟨(R u79 Z550 79),(R u80 Z1646 80),(R Z2960 u123 123),Z4076⟩,⟨Z934,Z2003,(R Z3198 u190 190),(R Z4160 u117 117)⟩,⟨Z1202,Z2233,Z3848,Z1202⟩⟩,⟨⟨(R u79 Z334 79),Z1436,Z2795,(R Z4024 u109 109)⟩,⟨Z615,(R u98 Z1739 98),Z3007,(R Z4104 u109 109)⟩,⟨(R u82 Z1010 82),Z2044,(R Z3227 u128 128),(R u82 Z1010 82)⟩,⟨Z1228,(R Z2299 u173 173),(R Z3912 u115 115),Z1228⟩⟩,⟨⟨Z406,Z1503,(R u127 Z2840 127),(R Z4040 u109 109)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1828 98),Z3073,Z4121⟩,⟨(R u82 Z1103 82),(R Z2111 u109 109),(R u63 Z3246 63),(R u82 Z1103 82)⟩,⟨(R Z1286 u93 93),(R (R Z2379 u109 109) u112 112),(R Z3931 u112 112),(R Z1286 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1316 82),(R u63 Z2396 63),Z3938⟩,⟨(R u65 Z441 65),Z1516,Z2869,(R Z4045 u117 117)⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z1840 98),(R Z3093 u188 188),(R (R Z4127 u109 109) u115 115)⟩,⟨(R u82 Z1115 82),(R u34 Z2131 34),(R u63 Z3266 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z139,Z1369,(R u98 (R u82 Z2586 82) 98),Z3959⟩,⟨(R Z511 u66 66),(R u63 Z1566 63),(R Z2910 u128 128),(R Z4063 u93 93)⟩,⟨(R u82 Z902 82),(R u98 Z1944 98),(R u63 Z3127 63),Z4146⟩,⟨(R Z1176 u95 95),Z2198,Z3633,(R Z1176 u95 95)⟩⟩,⟨⟨Z289,Z1421,Z2703,Z4010⟩,⟨(R u79 Z557 79),(R u98 (R u65 Z1689 65) 98),Z2966,(R Z4084 u109 109)⟩,⟨Z960,(R Z2010 u111 111),Z3209,Z4165⟩,⟨Z1214,Z2252,Z3896,Z1214⟩⟩,⟨⟨Z342,Z1442,Z2806,(R Z4029 u117 117)⟩,⟨(R (R Z669 u93 93) u109 109),Z1763,(R u63 Z3019 63),Z4110⟩,⟨Z1032,(R Z2059 u112 112),(R u63 Z3235 63),Z1032⟩,⟨Z1234,Z2332,Z3917,Z1234⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1325 82),(R (R Z2457 u16 16) u176 176),Z3944⟩,⟨(R u65 Z449 65),Z1541,(R Z2884 u184 184),Z4049⟩,⟨(R u80 Z817 80),Z1882,Z3112,(R Z4131 u109 109)⟩,⟨Z1129,(R u98 Z2152 98),(R u63 Z3270 63),Z1129⟩⟩,⟨⟨(R Z193 u66 66),(R Z1388 u95 95),(R Z2616 u179 179),(R Z3986 u93 93)⟩,⟨Z542,Z1607,(R Z2934 u185 185),Z4068⟩,⟨(R u82 Z909 82),(R Z1979 u167 167),(R u63 Z3137 63),(R (R Z4153 u115 115) u117 117)⟩,⟨(R Z1181 u95 95),(R (R Z2217 u111 111) u123 123),Z3644,(R Z1181 u95 95)⟩⟩,⟨⟨Z300,Z1426,(R Z2726 u181 181),Z4017⟩,⟨Z594,(R u34 (R Z1729 u2 2) 34),Z2994,(R Z4092 u115 115)⟩,⟨(R Z969 u115 115),Z2021,Z3213,(R Z969 u115 115)⟩,⟨Z1218,Z2259,(R Z3902 u93 93),Z1218⟩⟩,⟨⟨(R u79 Z346 79),Z1446,(R u63 Z2815 63),Z4033⟩,⟨(R u80 Z701 80),Z1781,(R u63 Z3029 63),(R Z4114 u109 109)⟩,⟨Z1052,Z2070,(R u63 Z3239 63),Z1052⟩,⟨Z1259,Z2343,Z3923,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1334 82),(R (R Z2461 u16 16) u176 176),Z3949⟩,⟨Z486,(R Z1547 u93 93),Z2892,(R Z4054 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1911 34),(R (R Z3119 u123 123) u128 128),(R (R Z4136 u112 112) u117 117)⟩,⟨(R Z1155 u151 151),(R u98 Z2160 98),(R u63 Z3274 63),(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1393 u95 95) u123 123),Z2652,Z3995⟩,⟨Z546,(R (R Z1631 u16 16) u160 160),Z2948,(R Z4073 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1985,(R u127 Z3151 127),(R Z4157 u115 115)⟩,⟨Z1190,Z2223,Z3813,Z1190⟩⟩,⟨⟨Z330,Z1430,Z2779,Z4021⟩,⟨Z607,(R u98 Z1735 98),Z3001,Z4100⟩,⟨(R u82 Z1000 82),Z2040,(R Z3224 u128 128),(R u82 Z1000 82)⟩,⟨Z1225,(R Z2275 u112 112),Z3907,Z1225⟩⟩,⟨⟨(R u80 Z388 80),(R Z1473 u157 157),(R u63 Z2823 63),Z4037⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 Z1810 34),(R u63 Z3036 63),(R Z4118 u115 115)⟩,⟨(R (R Z1075 u93 93) u117 117),Z2093,(R u63 Z3243 63),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1277,(R (R Z2376 u109 109) u112 112),Z3928,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1363 u155 155),(R u34 (R u18 Z2560 18) 34),(R Z3955 u115 115)⟩,⟨(R Z506 u66 66),(R Z1551 u93 93),Z2904,(R (R Z4059 u93 93) u115 115)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1937 98),(R Z3123 u128 128),(R Z4140 u112 112)⟩,⟨Z1165,(R Z2191 u171 171),Z3488,Z1165⟩⟩,⟨⟨(R u65 Z238 65),Z1400,Z2691,(R Z4000 u112 112)⟩,⟨(R u79 Z551 79),(R u80 Z1649 80),(R Z2961 u123 123),Z4077⟩,⟨Z935,(R Z2005 u111 111),(R Z3199 u190 190),(R Z4161 u117 117)⟩,⟨Z1210,Z2236,Z3854,Z1210⟩⟩,⟨⟨(R u79 Z335 79),Z1437,Z2799,(R Z4025 u112 112)⟩,⟨Z618,(R u98 Z1740 98),Z3013,(R Z4105 u112 112)⟩,⟨(R u82 Z1011 82),Z2047,(R Z3229 u128 128),(R u82 Z1011 82)⟩,⟨Z1229,(R Z2300 u173 173),(R Z3913 u117 117),Z1229⟩⟩,⟨⟨(R u1 Z423 1),Z1504,(R u127 Z2841 127),(R Z4041 u112 112)⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1829 98),Z3074,Z4122⟩,⟨(R u82 Z1107 82),(R Z2112 u109 109),(R (R u63 Z3247 63) u191 191),(R u82 Z1107 82)⟩,⟨(R Z1287 u93 93),(R u63 Z2385 63),(R Z3934 u115 115),(R Z1287 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
