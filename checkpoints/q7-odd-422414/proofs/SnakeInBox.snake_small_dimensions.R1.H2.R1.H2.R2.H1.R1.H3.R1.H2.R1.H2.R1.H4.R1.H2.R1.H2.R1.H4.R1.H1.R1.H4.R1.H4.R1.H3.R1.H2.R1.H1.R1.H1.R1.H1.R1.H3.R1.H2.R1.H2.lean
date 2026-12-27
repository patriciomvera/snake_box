import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12416622741) (lf 423388948413939744) (lf 102265050841116)) (node (lf 7674566190327676371080) (lf 16980091053) (lf 9298226494919463764140) (lf 131953878499386)) (node (lf 121506572230805) (lf 1053955576127045770) (lf 9298262528114529304756) (lf 121506572230805)) (node (lf 15637749927) (lf 14832803989) (lf 909407) (lf 15637749927))) (node (node (lf 10134610055) (lf 100617260679318) (lf 65427989127207) (lf 12483584058)) (node (lf 954848893111279762) (lf 12617908384) (lf 131957436268750) (lf 15369617486)) (node (lf 14966513807) (lf 114912858300615) (lf 4722911483303528562744) (lf 14966513807)) (node (lf 1053944578863022218) (lf 999917328870719638) (lf 3162431) (lf 1053944578863022218))) (node (node (lf 10403029131) (lf 16711622809) (lf 4501501009324950503466) (lf 13825065006)) (node (lf 118209782145171) (lf 1876173) (lf 1085498367650955440) (lf 835674)) (node (lf 1319065) (lf 7583965201) (lf 8389615675) (lf 1319065)) (node (lf 1450033) (lf 136903761928345) (lf 100065222246416) (lf 1450033))) (node (node (lf 1171471) (lf 102816283967642) (lf 68727060930667) (lf 12214550582)) (node (lf 7969714099905612644488) (lf 13490512009) (lf 2007157) (lf 16912449638)) (node (lf 1482921) (lf 118211795902611) (lf 139104597410012) (lf 1482921)) (node (lf 133603213615283) (lf 138553297895628) (lf 100065759117336) (lf 133603213615283)))) (node (node (node (lf 1597575) (lf 9002857885867424759956) (lf 576511335744536608) (lf 10469720092)) (node (lf 10134659219) (lf 9298010295745849426076) (lf 7584211047) (lf 13826023502)) (node (lf 6936696433977169445004) (lf 14832738507) (lf 8121147479) (lf 6936696433977169445004)) (node (lf 12416524425) (lf 4353854988144777674774) (lf 1958111) (lf 12416524425))) (node (node (lf 13355901063) (lf 12416639157) (lf 1908841) (lf 1335386)) (node (lf 47832447000599) (lf 1630403) (lf 4722875450107926020144) (lf 133054732320846)) (node (lf 122056529363086) (lf 8781650092566125297862) (lf 136905641238713) (lf 122056529363086)) (node (lf 15906218155) (lf 8120901719) (lf 3342661) (lf 15906218155))) (node (node (lf 13624270987) (lf 4501284810151336230954) (lf 131407546245291) (lf 1876014)) (node (lf 7896026202252887867526) (lf 56630151028807) (lf 4501537042520552914994) (lf 16643981402)) (node (lf 10805813393) (lf 114912858284177) (lf 8255266907) (lf 10805813393)) (node (lf 16174686381) (lf 67626206978131) (lf 117657408552976) (lf 16174686381))) (node (node (lf 9731956871) (lf 68723570745373) (lf 139104396091627) (lf 128655075131446)) (node (lf 1269787) (lf 15638143177) (lf 112434528969722038816768052) (lf 138554169589866)) (node (lf 1876149) (lf 1089987672217763986) (lf 1056891) (lf 1876149)) (node (lf 133602945163411) (lf 1826911) (lf 117657945423896) (lf 133602945163411)))) (node (node (node (lf 1335443) (lf 4353710855362368028694) (lf 1053967672365564066) (lf 131951865233436)) (node (lf 12013723795) (lf 1432179320012849198) (lf 7449960527) (lf 1597542)) (node (lf 8117414157133615890572) (lf 14027432077) (lf 7986896951) (lf 8117414157133615890572)) (node (lf 1400875) (lf 119311441649815) (lf 1056893) (lf 1400875))) (node (node (lf 92919001325703) (lf 16711622839) (lf 136905372803241) (lf 16107462768)) (node (lf 10268893319) (lf 11953940565911115726914) (lf 132507192074449) (lf 15369683030)) (node (lf 18143888220177) (lf 8781650092566125265038) (lf 136905574121656) (lf 18143888220177)) (node (lf 12684992653) (lf 8120901705) (lf 3244397) (lf 12684992653))) (node (node (lf 7453250302387237781643) (lf 103916399648939) (lf 131407411962027) (lf 16241279022)) (node (lf 101715094462601) (lf 118211393151111) (lf 134706483585203) (lf 16108003440)) (node (lf 1400995) (lf 1080978823360118984) (lf 4722929499901061333084) (lf 1400995)) (node (lf 132503030800529) (lf 1810525) (lf 128652524994576) (lf 132503030800529))) (node (node (lf 13892706439) (lf 16980091067) (lf 139104127639725) (lf 138550679928886)) (node (lf 12550643867) (lf 50033081294923) (lf 139104664576213) (lf 136355683172466)) (node (lf 100616656707719) (lf 14564368595) (lf 1056831) (lf 100616656707719)) (node (lf 8929043885775664726162) (lf 6376087639) (lf 128653061865496) (lf 8929043885775664726162)))) (node (node (node (lf 9597689991) (lf 828762948696850582) (lf 1876195) (lf 376867)) (node (lf 14161436819) (lf 12416589985) (lf 7449731119) (lf 16644595832)) (node (lf 10805764239) (lf 1695823) (lf 2039929) (lf 10805764239)) (node (lf 129205167022219) (lf 8191327264458147414166) (lf 3162371) (lf 129205167022219))) (node (node (lf 900812294115631238) (lf 16711622837) (lf 1117020815994978472) (lf 12214255662)) (node (lf 118207768879239) (lf 1679561) (lf 132507057660081) (lf 133055269191766)) (node (lf 10805813401) (lf 5436465169) (lf 1121530463204868280) (lf 10805813401)) (node (lf 4058562945784431853606) (lf 136903762043081) (lf 83572547584016) (lf 4058562945784431853606))) (node (node (lf 112711552868493) (lf 846779546229620890) (lf 1071986469458493610) (lf 12214362166)) (node (lf 119309428007061) (lf 5973352521) (lf 134156727763122) (lf 15704342630)) (node (lf 1384611) (lf 50033618231379) (lf 139104664527069) (lf 1384611)) (node (lf 63225878470707) (lf 68725718605853) (lf 138548129792016) (lf 63225878470707))) (node (node (lf 97316511015049) (lf 139100906021021) (lf 132507057627309) (lf 12482986042)) (node (lf 837755303000948874) (lf 113813212455051) (lf 139104933028021) (lf 837755303000948874)) (node (lf 7046766631) (lf 14832836821) (lf 1007679) (lf 7046766631)) (node (lf 12685058227) (lf 1827031) (lf 138548666662936) (lf 12685058227))))) (node (node (node (node (lf 1138823) (lf 16443187381) (lf 576512435524665376) (lf 13087506460)) (node (lf 7674638256168252850316) (lf 16980091037) (lf 9298240007367613317292) (lf 133053390143546)) (node (lf 103914386186381) (lf 1679437) (lf 9298276040562678857908) (lf 103914386186381)) (node (lf 12416589993) (lf 1761367) (lf 909375) (lf 12416589993))) (node (node (lf 11208351879) (lf 1515577) (lf 4353927054535982596166) (lf 1597603)) (node (lf 954862087250813074) (lf 12349472928) (lf 1974385) (lf 13825261646)) (node (lf 87971266216078) (lf 114912858267791) (lf 4722911483303528431672) (lf 87971266216078)) (node (lf 7315267629) (lf 1777753) (lf 3178821) (lf 7315267629))) (node (node (lf 13624254603) (lf 136901614182553) (lf 4501501008774590709802) (lf 14362001454)) (node (lf 12282159239) (lf 1876181) (lf 1085497268139327664) (lf 15704342618)) (node (lf 1319057) (lf 132505178595533) (lf 8255332459) (lf 1319057)) (node (lf 62125695688745) (lf 1117012018962530504) (lf 102264245534736) (lf 62125695688745))) (node (node (lf 43433863553039) (lf 1548349) (lf 68727060930637) (lf 12214640694)) (node (lf 7969822190145161576596) (lf 14564335817) (lf 68727597867123) (lf 131957099724906)) (node (lf 1876137) (lf 133604958691475) (lf 139104597409980) (lf 1876137)) (node (lf 133602810945683) (lf 121510263619740) (lf 102264782405656) (lf 133602810945683)))) (node (node (node (lf 1204363) (lf 1499191) (lf 1859683) (lf 15369207836)) (node (lf 10403094675) (lf 4228341815) (lf 7584211023) (lf 14362894422)) (node (lf 8117288054694580748428) (lf 15906480331) (lf 8121147447) (lf 8117288054694580748428)) (node (lf 15637881001) (lf 122610110882003) (lf 1949918) (lf 15637881001))) (node (node (lf 13356032135) (lf 136901614297269) (lf 66528037642343) (lf 1876131)) (node (lf 10268893331) (lf 1663171) (lf 4722875450107657584688) (lf 136353267253326)) (node (lf 122056529330318) (lf 8191291231262545068174) (lf 136905641107641) (lf 122056529330318)) (node (lf 12685025453) (lf 5973401625) (lf 3318163) (lf 12685025453))) (node (node (lf 11476885643) (lf 4501284810151336230938) (lf 130307900334283) (lf 835630)) (node (lf 1253401) (lf 56630687948871) (lf 4501537041969656250418) (lf 16912449626)) (node (lf 10805780625) (lf 132505178595473) (lf 8255266875) (lf 10805780625)) (node (lf 132503030833297) (lf 4501428942933745877066) (lf 9664413712) (lf 132503030833297))) (node (node (lf 113809185431687) (lf 12685107381) (lf 132507057873101) (lf 131953610063926)) (node (lf 50031738724379) (lf 14564270217) (lf 139104933028083) (lf 133057014022256)) (node (lf 1026919682631073954) (lf 1089988771729391762) (lf 1056887) (lf 1026919682631073954)) (node (lf 133603213598867) (lf 778331) (lf 10201284632) (lf 133603213598867)))) (node (node (node (lf 1597587) (lf 4353710854812276670486) (lf 1089996469384528034) (lf 133051376877596)) (node (lf 14161207443) (lf 12685090993) (lf 7449960495) (lf 15705071722)) (node (lf 10805797015) (lf 15906611405) (lf 7986798679) (lf 10805797015)) (node (lf 58827831894059) (lf 122609976631447) (lf 8658034801) (lf 58827831894059))) (node (node (lf 92919001391241) (lf 136901614297257) (lf 132506789159081) (lf 16241680498)) (node (lf 12282175639) (lf 1646787) (lf 132507192074417) (lf 14362132566)) (node (lf 2214830105) (lf 8781650092016033906830) (lf 136905573990584) (lf 2214830105)) (node (lf 15906349229) (lf 8120901657) (lf 3309941) (lf 15906349229))) (node (node (lf 86321394720907) (lf 103916399648923) (lf 129207851638955) (lf 16643981358)) (node (lf 119307280507017) (lf 927851487757353094) (lf 133605898215603) (lf 16242221170)) (node (lf 1466531) (lf 941365585509941392) (lf 4722929499901061333052) (lf 1466531)) (node (lf 16174686353) (lf 6241869909) (lf 131951059927056) (lf 16174686353))) (node (node (lf 927820697673220230) (lf 103916399665309) (lf 130307900154029) (lf 13087752250)) (node (lf 102814874558603) (lf 58829979639883) (lf 139104664576181) (lf 138554706460786)) (node (lf 100066833784994) (lf 14832804051) (lf 1007735) (lf 100066833784994)) (node (lf 8929061900174174208146) (lf 6376087631) (lf 131951596797976) (lf 8929061900174174208146)))) (node (node (node (lf 10134560903) (lf 101167352135846) (lf 1908965) (lf 1335342)) (node (lf 86321931657363) (lf 103366442483872) (lf 16175194347) (lf 16913031292)) (node (lf 14966595735) (lf 4058707078566841499662) (lf 66528306077785) (lf 14966595735)) (node (lf 837764100167843978) (lf 999917878962176150) (lf 3350935) (lf 837764100167843978))) (node (node (lf 900812294652502150) (lf 136901614280857) (lf 9150666052578913616040) (lf 12482723886)) (node (lf 118209782161559) (lf 1745097) (lf 1085498367919587536) (lf 136353804124246)) (node (lf 10805813393) (lf 62127843434513) (lf 8389615731) (lf 10805813393)) (node (lf 4058562945784431853582) (lf 119311441666201) (lf 85771570872336) (lf 4058562945784431853582))) (node (node (lf 112711552966797) (lf 103366643826858) (lf 1062978719843958954) (lf 13087719478)) (node (lf 101715631349897) (lf 14027399367) (lf 1099011914909499570) (lf 16107044966)) (node (lf 1417379) (lf 63228026216531) (lf 139104664527037) (lf 1417379)) (node (lf 102816619602099) (lf 8389369885) (lf 85772107743256) (lf 102816619602099))) (node (node (lf 114910844559503) (lf 12685058205) (lf 139104127393965) (lf 15369453626)) (node (lf 121506840682651) (lf 129206509461643) (lf 136905641074869) (lf 121506840682651)) (node (lf 11879653543) (lf 16443449557) (lf 974959) (lf 11879653543)) (node (lf 12148170901) (lf 1827023) (lf 10940022812) (lf 12148170901))))) (node (node (node (node (lf 1204359) (lf 12685058197) (lf 576512435524599840) (lf 113260167282716)) (node (lf 7674638256168252850312) (lf 139100905971869) (lf 1957999) (lf 136351925076026)) (node (lf 121508719730843) (lf 7315628109) (lf 8121147507) (lf 121508719730843)) (node (lf 11879653513) (lf 4353854988144777773126) (lf 778303) (lf 11879653513))) (node (node (lf 13355835527) (lf 66524279136281) (lf 4353927054535982596134) (lf 13825761358)) (node (lf 954862087519248530) (lf 680003) (lf 62129856946257) (lf 128656685744206)) (node (lf 999887088542466190) (lf 113813078204559) (lf 4722911483302723125304) (lf 999887088542466190)) (node (lf 11879686315) (lf 5973401685) (lf 3227973) (lf 11879686315))) (node (node (lf 10403045515) (lf 9150418326558640242840) (lf 131407546245347) (lf 737326)) (node (lf 14429642887) (lf 1026937276964864194) (lf 1990771) (lf 16107044954)) (node (lf 88521223381137) (lf 114912858316945) (lf 8255332443) (lf 88521223381137)) (node (lf 62125695688721) (lf 977398781112287384) (lf 13087408144) (lf 62125695688721))) (node (node (lf 9731956875) (lf 68723570860061) (lf 68727060930605) (lf 15369420854)) (node (lf 7969822190145161576584) (lf 15638077641) (lf 68727597867093) (lf 133056611369066)) (node (lf 1482925) (lf 133605092909203) (lf 139104597278908) (lf 1482925)) (node (lf 102816619585683) (lf 138553297895580) (lf 13087473688) (lf 102816619585683)))) (node (node (node (lf 1335435) (lf 4353710855362368127014) (lf 63229100089443) (lf 10469818396)) (node (lf 12013707411) (lf 4228341807) (lf 7584210991) (lf 1597530)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 7986896999) (lf 8117414157133615939732)) (node (lf 15637749897) (lf 119311441748167) (lf 8658067577) (lf 15637749897))) (node (node (lf 7305658333200028598407) (lf 12416639145) (lf 108807751488355205353373736) (lf 1335398)) (node (lf 100615582834835) (lf 1728707) (lf 132507192107241) (lf 138552290541646)) (node (lf 122056126677134) (lf 8781587041621250719886) (lf 136904835801273) (lf 122056126677134)) (node (lf 11879686285) (lf 66526426882073) (lf 3309923) (lf 11879686285))) (node (node (lf 13624369291) (lf 4501284810151336165402) (lf 130307900334251) (lf 15704342574)) (node (lf 101715094462613) (lf 118211393167559) (lf 134706483716307) (lf 1876070)) (node (lf 811043) (lf 132505178579089) (lf 8255135803) (lf 811043)) (node (lf 11879653521) (lf 4501428942933745877018) (lf 15369109520) (lf 11879653521))) (node (node (lf 13892722831) (lf 12685107373) (lf 132507057873069) (lf 133053121708086)) (node (lf 10537361555) (lf 15638012041) (lf 136905641320661) (lf 136355548954736)) (node (lf 1368103) (lf 1744981) (lf 1056879) (lf 1368103)) (node (lf 6863008549520194945170) (lf 778327) (lf 15369175064) (lf 6863008549520194945170)))) (node (node (node (lf 873787397950750854) (lf 101717107957927) (lf 827491) (lf 136349911810076)) (node (lf 12013756563) (lf 12685090977) (lf 7449927759) (lf 16107724912)) (node (lf 10805797007) (lf 14832738445) (lf 7986798647) (lf 10805797007)) (node (lf 102815948431499) (lf 118211661586583) (lf 1056889) (lf 102815948431499))) (node (node (lf 110511187435657) (lf 136901614297241) (lf 136904835670185) (lf 16644333688)) (node (lf 14429659287) (lf 1679555) (lf 132507057856721) (lf 128657222615126)) (node (lf 2214830097) (lf 1712209) (lf 1121530463204868280) (lf 2214830097)) (node (lf 15906218125) (lf 136903762043093) (lf 3252619) (lf 15906218125))) (node (node (lf 112709673787531) (lf 103916399583387) (lf 1071986469458690250) (lf 16912449582)) (node (lf 119309428007063) (lf 963880284776317062) (lf 134156727894226) (lf 16644874360)) (node (lf 1859747) (lf 1080978823225868432) (lf 4722929499901061201980) (lf 1859747)) (node (lf 1080961228892078224) (lf 8389369947) (lf 133050571571216) (lf 1080961228892078224))) (node (node (lf 1187857) (lf 139100906021045) (lf 139104396091597) (lf 113262180548666)) (node (lf 12550627475) (lf 50033081278475) (lf 134706483601589) (lf 138555109113976)) (node (lf 92370185240710) (lf 16443416787) (lf 1007727) (lf 92370185240710)) (node (lf 7852236853) (lf 6376054863) (lf 133051108442136) (lf 7852236853)))) (node (node (node (lf 11208302727) (lf 101167352135830) (lf 1941733) (lf 12214255651)) (node (lf 99516339658901) (lf 12617973936) (lf 16175194319) (lf 117661569302606)) (node (lf 10403111055) (lf 4058707078566841466894) (lf 66528306077753) (lf 10403111055)) (node (lf 1053944578930204834) (lf 972895731106496662) (lf 3178789) (lf 1053944578930204834))) (node (node (lf 900812294652559497) (lf 12416524441) (lf 1925227) (lf 548910)) (node (lf 12282159251) (lf 1876169) (lf 1085498367919587504) (lf 138552827412566)) (node (lf 1319069) (lf 7583965261) (lf 8389615723) (lf 1319069)) (node (lf 4058562945784431820814) (lf 136903762043033) (lf 10939924496) (lf 4058562945784431820814))) (node (node (lf 918820095555379338) (lf 103366643826842) (lf 1071985919098699946) (lf 113261912113206)) (node (lf 119309428007049) (lf 14564270279) (lf 1099011914909499570) (lf 16241279078)) (node (lf 1482915) (lf 50033618214931) (lf 139104664395965) (lf 1482915)) (node (lf 100617462112403) (lf 139103053717661) (lf 10939990040) (lf 100617462112403))) (node (node (lf 114910844559497) (lf 16980091061) (lf 9298240007368016167116) (lf 12483084346)) (node (lf 86322065875085) (lf 927853687049044106) (lf 9298276040563618513076) (lf 86322065875085)) (node (lf 12416524455) (lf 14564368533) (lf 974943) (lf 12416524455)) (node (lf 16443154611) (lf 6241853521) (lf 10469359644) (lf 16443154611))))) (node (node (node (node (lf 1335431) (lf 16443220149) (lf 576512435256164384) (lf 117658213859356)) (node (lf 7674638256168252833928) (lf 139100905906333) (lf 7584211051) (lf 138550948364346)) (node (lf 121508719730837) (lf 14027432139) (lf 8121147495) (lf 121508719730837)) (node (lf 15637815465) (lf 4353854988144777773078) (lf 4722915986902753198142) (lf 15637815465))) (node (node (lf 11208417415) (lf 66524279021593) (lf 4353927053985891008550) (lf 14362632278)) (node (lf 1237015) (lf 811075) (lf 4722875450107926216784) (lf 131955220676686)) (node (lf 122056529363094) (lf 131405532684431) (lf 136905641238745) (lf 122056529363094)) (node (lf 12684992683) (lf 5973401673) (lf 3293509) (lf 12684992683))) (node (node (lf 11476787339) (lf 1531963) (lf 131407546245323) (lf 827438)) (node (lf 14429905047) (lf 1630279) (lf 4501537042520553046066) (lf 16241279066)) (node (lf 10805813401) (lf 132505178595529) (lf 8255332411) (lf 10805813401)) (node (lf 11879686289) (lf 1117012018828214424) (lf 113259361976336) (lf 11879686289))) (node (node (lf 113809185431691) (lf 68723570810909) (lf 110016824868412175078228012) (lf 12214648886)) (node (lf 7969822190145161560200) (lf 14027399305) (lf 68727597867061) (lf 136355146301546)) (node (lf 1876141) (lf 963886882651390098) (lf 139104060407996) (lf 1876141)) (node (lf 133603213631667) (lf 138553297830044) (lf 113259898847256) (lf 133603213631667)))) (node (node (node (lf 1597579) (lf 4353710855362368126998) (lf 106994141370980030466244642) (lf 128653330300956)) (node (lf 10403111059) (lf 4228309039) (lf 7449960551) (lf 1876163)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 7986896983) (lf 8117414157133615939724)) (node (lf 8560118009301034123400) (lf 119311441748119) (lf 8658067569) (lf 8560118009301034123400))) (node (node (lf 84122371432583) (lf 12416639129) (lf 136905372803273) (lf 15704809578)) (node (lf 118207768879251) (lf 1859779) (lf 132507192107185) (lf 14362034262)) (node (lf 1318945) (lf 8781650092566125297806) (lf 136905574121688) (lf 1318945)) (node (lf 15906250925) (lf 8120901717) (lf 3309929) (lf 15906250925))) (node (node (lf 13624500363) (lf 4501284809600976371738) (lf 130307900137643) (lf 16107044910)) (node (lf 119307817394327) (lf 118210990497927) (lf 134706483716275) (lf 15705350250)) (node (lf 1368227) (lf 132505178546321) (lf 2072701) (lf 1368227)) (node (lf 16174686377) (lf 4501428942933745811482) (lf 9664512016) (lf 16174686377))) (node (node (lf 13892706443) (lf 12685107357) (lf 139104127639757) (lf 136351656640566)) (node (lf 10537361547) (lf 1663051) (lf 136905641320629) (lf 138554572243056)) (node (lf 56628540203047) (lf 7852466261) (lf 1056863) (lf 56628540203047)) (node (lf 8929061901273753084066) (lf 778319) (lf 10201382936) (lf 8929061901273753084066)))) (node (node (node (lf 1105927) (lf 101717107957911) (lf 958565) (lf 138548935098396)) (node (lf 14161240211) (lf 12685025441) (lf 7449927727) (lf 16241942642)) (node (lf 14966595739) (lf 8707854109071898132620) (lf 7986667575) (lf 14966595739)) (node (lf 129205167038635) (lf 999917878962176198) (lf 1056881) (lf 129205167038635))) (node (node (lf 900803498022609030) (lf 12416622745) (lf 1080992018976014504) (lf 16912769148)) (node (lf 100615582834823) (lf 1745091) (lf 132507057856689) (lf 131955757547606)) (node (lf 2214797329) (lf 7583965263) (lf 136904768684216) (lf 2214797329)) (node (lf 8707709976289488486540) (lf 119311441764505) (lf 3187075) (lf 8707709976289488486540))) (node (node (lf 95118293082253) (lf 102816351084699) (lf 1071986469458690218) (lf 102266795671606)) (node (lf 101715094446217) (lf 1646665) (lf 134156727894194) (lf 16913309820)) (node (lf 10773348927599370633250) (lf 1728595) (lf 4722929499900524331068) (lf 10773348927599370633250)) (node (lf 1466419) (lf 6241869853) (lf 136349106503696) (lf 1466419))) (node (node (lf 97316511015053) (lf 139100906021037) (lf 139104396091565) (lf 117660227125306)) (node (lf 12550627467) (lf 129206509478091) (lf 139104933028053) (lf 12550627467)) (node (lf 100066766635142) (lf 14295916693) (lf 1007711) (lf 100066766635142)) (node (lf 12416622771) (lf 14967038159) (lf 136349643374616) (lf 12416622771)))) (node (node (node (lf 13355786375) (lf 101167352037526) (lf 2007269) (lf 12215148598)) (node (lf 117108525703317) (lf 12617973920) (lf 16040943823) (lf 13825163342)) (node (lf 14966546583) (lf 4058707078016750108686) (lf 4722911483303528562776) (lf 14966546583)) (node (lf 1053936882281627786) (lf 999917878962077846) (lf 3326245) (lf 1053936882281627786))) (node (node (lf 9597722763) (lf 16711622825) (lf 4501501009324950700074) (lf 1597486)) (node (lf 14429642899) (lf 1745101) (lf 1085498367919390896) (lf 1876058)) (node (lf 10805780625) (lf 7583965257) (lf 8389615707) (lf 10805780625)) (node (lf 4058562945234340462606) (lf 136903762026649) (lf 9664053264) (lf 4058562945234340462606))) (node (node (lf 918828892453707914) (lf 103366643761306) (lf 1941613) (lf 117659958689846)) (node (lf 6789122479188201341064) (lf 15638012103) (lf 133605831098546) (lf 16643981414)) (node (lf 1417385) (lf 133605092925651) (lf 139104127525053) (lf 1417385)) (node (lf 133602945179827) (lf 139103053652125) (lf 10200924184) (lf 133602945179827))) (node (node (lf 6493974569610265067656) (lf 12684992669) (lf 8855504637150434525356) (lf 128655343566906)) (node (lf 103914386186389) (lf 1053954476615417994) (lf 9150688575524852891828) (lf 103914386186389)) (node (lf 11342766217) (lf 16443482325) (lf 974911) (lf 11342766217)) (node (lf 12685090997) (lf 576512435524665424) (lf 100066027552796) (lf 12685090997))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bde244848b0d45 0x108a37cc2e30589 0x123432546fb8a0e 0x125c32746fd8db6) (w 0x109a37ec6fd0912 0xecc2f746ff82de 0x1bb41d985f28e03 0x1c161a2832e8e07)) (q (w 0xf1a380c7010dbd 0xeec162470785c6 0x10ac283851e8e13 0x1c362a685868e17) (w 0x1c3e36d83410b9d 0x1152388c17d0439 0xcc2389c2ab055e 0xc1c37c47158042))) (q (q (w 0xd2416247178662 0x16d42d84349868a 0x119e15884670b4a 0x96a2d2c16f0371) (w 0xf5c30845b183ce 0x4dc20345b58d8a 0x2e41cf47198682 0x15242a586788e37)) (q (w 0x141c28486b28e3b 0x1c8624786da8e3f 0x1c8e1f583ed0d5d 0x1c7c36f85130d75) (w 0x142428b866e8e3f 0x1aec285865e8e4b 0x1c5c19947278e4a 0x141c28586668e2f)))) (q (q (q (w 0x19bc28a86de8e53 0x64c0dd47298e52 0x1cb61d484068e57 0x1cbe0a981eb0029) (w 0x140a398c0c70259 0xb8c1cf47338406 0x10ac292473585b6 0x1ce60fb81ec8e6f)) (q (w 0x1cee0d381a90ac5 0x136239ec4690975 0x8dc0b5473f89d6 0x1d0e05a812a8e83) (w 0x190c3a2c0b5024d 0x2cc05a865e8e8f 0x189c00a4749824e 0x73c151474b8d16))) (q (q (w 0x1d3e14181108e9b 0x1d4633c853f0d0d 0x18a634686290029 0x1d4e31b869b0029) (w 0x188633986210029 0xa223aac0ed01de 0xa7c15187578356 0xac42cd85a88eb3)) (q (w 0x6bc150459b8b3e 0x16a614085670b3f 0x1c223a0c23d0e81 0x1bc34f4709876e) (w 0x88c108475b8c52 0x18ae31580148ebb 0xfac35f475f858a 0x1d8e1f586ca8ec3))))) (q (q (q (q (w 0x1d9620e841f0ac1 0x1d9e35e85090de9 0x19723b4c1d90425 0x523b5c6ab0a16) (w 0x37a3b6c65b0c3e 0x19c23b7c22f0166 0xea433747718a2e 0xef429947738cbe)) (q (w 0x1dde0c0816a8eeb 0x3dc3bcc06f0251 0x1b5c31b87408ef7 0x1d023bec26d04e2) (w 0x195c332861f04da 0x195c147863a8eff 0x19743bd80148f03 0x155230fc65b0c3e))) (q (q (w 0x189c0b547838a76 0x54c12d46278d62 0x107c2b1478582a2 0x1e143a08787883a) (w 0x1b5c31b816a8f0b 0x8dc11e87850c6f 0x19c414786548f13 0x1e3605581268f17)) (q (w 0x13ac299478f81ea 0xa740d2825a8f23 0x13bc3bb479384da 0x53c2998537083e) (w 0x106420f84d68eef 0x1dbe0a0876e8f2b 0x96a3cbc27104b9 0x18a23ccc25d0096)))) (q (q (q (w 0x1bc320479b87d6 0x53c0a982208f3b 0x3dc07a86288f3f 0xaa415683a08f43) (w 0x1e961fd812c8f47 0x135a3d3c4850b15 0xfb420247a989d6 0x1eb61ad83cc8f57)) (q (w 0x19ba3d7c4eb0a5d 0x72415047b18b2a 0x2923dac2810f67 0x41e1028381020e) (w 0x1b0a3dbc2a905a9 0x1c7638e867f0a9a 0x1ac2083c089020d 0x1b02358c6d50a12))) (q (q (w 0x523dcc6dd06b6 0x523ddc61b0c7e 0x2923cfc7a30f3e 0x1ef604583810202) (w 0x189634486250029 0x1b7a3dfc1fb0149 0x107c26a47c18b2a 0xd841cd47c38832)) (q (w 0x53c0ba4361876e 0x12f417284388f8b 0x165437647c7897e 0x76c12d47c98b2e) (w 0x107c29847cb84d6 0x79410e47cd8836 0xba426040ad815a 0x1c8437147cf85c6)))))) (q (q (q (q (q (w 0x1234243864c8e43 0xea432947218e42 0x6cc22c47d18c86 0xafc1aa47d3834e) (w 0x138c29147d58576 0x1f6605482108faf 0x1f6e13281930499 0x1f760af81650489)) (q (w 0x129a3efc1d90495 0x4e409347e18856 0x79412e47e3816a 0x1f9e0be81728fcb) (w 0x1fa6330816f0d81 0x15423f5c3b30a45 0x7fc14447ed88c2 0x1fc60e081ba8fdf))) (q (q (w 0x523f9c1c50951 0x12023fac0c5017e 0x7fc12e47f7883a 0x64c0df47f983ee) (w 0x9840d3819e8ff7 0x16dc2cc47fd84ba 0x1e8403485ca8b33 0x20060e081bc8fff)) (q (w 0x37a2a9c2630aa5 0xdf4052480380f2 0x37c072826b100b 0xbac01c4807853e) (w 0x30c05e80149013 0x203611287ea9017 0x5ca407c2250421 0xa2414e4173829e)))) (q (q (q (w 0x584409c1cf1023 0x64c329481582be 0xfbc34f48178d0a 0x98c2aa481987d6) (w 0x20761a382c49037 0x155240fc16f037d 0x1064209482184ca 0x1c4095441382aa)) (q (w 0x12fc17283529047 0x7142554825897a 0x209e2c0856f0682 0x832414c46908ad) (w 0x13842b0482b82de 0x20be1bf83e2905b 0x1582418c1d90419 0xdec27f483388d2))) (q (q (w 0x20de0b781bc906b 0x84241cc1fd0ac9 0x8b414e483b814e 0x20fe0e6807e907b) (w 0x1022413c42b104d 0xfac3ad44098682 0x1d6e40c831900e2 0x1b0a420c3eb0d81)) (q (w 0xdfc2b3484387d6 0x211e2708522908b 0x1492424c0710f75 0x5443fe484b8852) (w 0x9c42b247fd84c2 0x213e0e084a8909b 0x6e2428c3ad0a49 0xc9c2c548538326))))) (q (q (q (q (w 0x215e1f4858a90ab 0x1f1242cc4610951 0x10ac29047118e22 0x9c01583a08a43) (w 0x21761bc82c490b7 0x217e18687350736 0x2186011802b0655 0xe6a431c2cd0651)) (q (w 0x61c21c486585ba 0xe82433c4bb097e 0x15f4407486985a2 0x117c2a8480f8b0a) (w 0x21b61b982c490d7 0x14bc29b82030a01 0x21c60b7842490df 0x76426448738852))) (q (q (w 0xc86190839690eb 0x10da407c16f101d 0x21de29785330316 0x12aa43cc1870a6d) (w 0x1184253487b8382 0x1c46388822090fb 0x177400a487f812a 0x211c26c45dd8bca)) (q (w 0xa8c0ff82a0908f 0x5840b281d51103 0x73401d80809107 0x168a442c0650106) (w 0x615880010b32 0x1ce40f681f9053d 0x157410385028b33 0x5660ac80148abb)))) (q (q (q (w 0xa8414f81830489 0x221e03281288b47 0x882444c27f0221 0x10ac255488b83ce) (w 0x223e0f38260911b 0x58411481750435 0x2246136825e82eb 0xa7a2cdc59b02ad)) (q (w 0x1552449c2a30356 0xdec2b0489589c2 0x224c0c381d4912f 0x226e15185311133) (w 0x1b2244ec4eb0ac1 0x19142f586c1101e 0x1abc0758606901f 0x190c1f88644913f))) (q (q (w 0x104620c84109143 0xf9a451c3ef0c81 0x101a1f2c3e5057e 0x1c2438d43e78682) (w 0x22961bf84d48e37 0x229e21a83b90a5d 0x22a6297818b0a65 0x1952432c8650741)) (q (w 0x142c40648ab8aca 0x22be0f384de915b 0x161a0eec1dd0439 0x16442c348b18a0a) (w 0x1eb245ac3eb1167 0x134427f48b78a9a 0xc4c24048b983fa 0x22ee270851e8903))))))) (q (q (q (q (q (q (w 0xc6a45ec1cf0979 0xea45fc48b066e 0xa7a00fc01f05c2 0xd6400048c1828e) (w 0x6bc240400186ba 0x110a1acc4c10976 0x81c12d435d85e6 0xce420348c383fa)) (q (w 0x10ac1d98524918b 0x20c00c803a918f 0x11419748c9810e 0x12642c348cb809a) (w 0x233e2838586919b 0x135a468c13f0255 0x14fc32248d383ce 0x235e19b84a691ab))) (q (q (w 0x23661ea853f0aa1 0x74c0b5827d0905 0x162414f82a30fa6 0xe2246ec03311b7) (w 0x23862ef88df8152 0x190c31c850b07d2 0x4fc09148e387f2 0x4fc46d48e580ca)) (q (w 0x101c19c85bf0066 0xfa415f86490c36 0x236e1fc85190fa2 0x2394473c0a70711) (w 0x190c31c850b07d2 0x61415148e987f2 0x236c09788e90072 0x190c3e882cb11c6)))) (q (q (q (w 0x1464320864b07f2 0x1d043e9859e91b7 0xec06d859f8b12 0x192430d88db0312) (w 0xb2c1d688de81b7 0xfa42ef83f90c86 0x1d0631c850b0c96 0x1fc04084b906a1)) (q (w 0x238e19c831a91b7 0x17f42cf809f01bd 0xce4203812f026a 0x192430d88e50b7e) (w 0xb2c3e888e707d2 0x36c3a083f90c86 0x1464320864b07d2 0x195206dc6390a16))) (q (q (w 0x11b40b5474188d2 0x22a443b81f711cb 0xfa41c448e78a66 0x177a474c6390a2a) (w 0xb2c47483bf0152 0x239c1d183b50c86 0x192430d84ed09b2 0x193a474c64b0c72)) (q (w 0x164c2c687418e82 0x23a432980db11d7 0x16443a040db8c82 0xfec06d48ed8b2e) (w 0xed447384d881b7 0x10ac46b48ef89da 0x236c2cf88dc91e3 0xe8c1df88e08b3f))))) (q (q (q (q (w 0x186c27684d911ce 0x192c28a83e90c92 0xf5c20148e18c72 0x3bc32285fd11e7) (w 0x16fa47bc3e911eb 0x3bc2fe81350b3e 0x192430d80a90bbe 0x167e09780450082)) (q (w 0x23e609980ef0bf9 0x1f4447b859f0711 0x1d022cfc64307d2 0x161c37d853f0856) (w 0x23ee29f865491ef 0x190c16588e10b3d 0x18e428a82bf07f2 0x192c1fd864101b6))) (q (q (w 0x190c16588e081b7 0x36c475865311de 0x186c32583fb0c82 0x66444740db8c92) (w 0x23861d984028b3f 0xa8a47ec3d50805 0x10a421148ff839a 0x125428982310a62)) (q (w 0x135420589018596 0x1904321864b09da 0x240e06d83f907f6 0x241603281430245) (w 0x29c48288c50b7d 0x144c1f4838907d2 0x1f4432186410596 0x24260bd87c4920f)))) (q (q (q (w 0x177c11782a3043e 0x4bc48285bf026e 0x62403e82a29217 0x14c46d88850076) (w 0x4dc09985bf0bfa 0x242c05981210bbe 0x14e48382bf025e 0x192c1fc83fb1206)) (q (w 0xa0c14f407d81b6 0x192c27689009207 0xfa43e888f4920f 0x236c11788dc91eb) (w 0x3bc2fe81350b7e 0x192430d88f90bbe 0x23d409780450082 0x102c1fd8641120e))) (q (q (w 0x190c03e804b08ba 0x36c2c482bf07f2 0x154c12f407d91da 0x192a06dc61b03da) (w 0xfe432988eb00a6 0x1954475853f01b6 0x13d427684f10ca6 0x191426a84df09c2)) (q (w 0xbec027804d0896 0x14e22f800b00fa 0x190403ec2cb0711 0xefc2ef80a907f6) (w 0x239c28b864b0746 0x13b447784d90c86 0x36e30d83e90c92 0x1cbc26f844d04c1)))))) (q (q (q (q (q (w 0x125438686448aa7 0x18ec14583fb0c82 0x142c31f83e90aa6 0x15422a9c64b0ca6) (w 0xf6c20148db87aa 0x195446c864491bb 0x136446cc4e109e2 0x117c2a9809511cf)) (q (w 0x186c31f8053002a 0x7a447340db81b6 0x117c47680db0c72 0x186c31f8053002a) (w 0x36e24a858680a7 0x9e42fe45538c96 0x239e1ea83d70caa 0x190a475c3d51156))) (q (q (w 0x135420586411202 0x23bc1fd864111d2 0x192c324861b09da 0x13c446d865491d3) (w 0x13c447d88ef89c2 0x23ae1e888ea91eb 0x5aa47dc26f1181 0x5c412d84f50fa6)) (q (w 0x79c445844d09b2 0x8b40b544f5915e 0x5b4327821f08da 0x186c21184270856) (w 0x1d02480c5070c92 0x100c20383d5066e 0x102c0ef89008e83 0x153447784d509b2)))) (q (q (q (w 0x191440584f50c76 0x117c31f86490c36 0xb2c24a80030b12 0x13d631c86410c86) (w 0xa8a405c5410b0d 0x1a40b580850312 0x193c2df846d03a6 0x4bc19a83370672)) (q (w 0x23ac0f0874107fe 0xfa447a86490c36 0xa2c47b474188be 0x136420587410c76) (w 0x117c32288f509aa 0xb2c24a850707d2 0x23023a0c6410c86 0x1d0427a48ef8506))) (q (q (w 0xfec1fc86530fa2 0x14e325805311d2 0x14c22588d909a9 0x193a029c8ed08be) (w 0x127c2c544f58e16 0x236621586fa8e83 0x21da474c64f0dfa 0x14ca472c8a911ca)) (q (w 0x34403f48f78e72 0x23a6474864a9203 0x1012483c06f0259 0x14fc2c3490b866a) (w 0x243e1ea83fe921b 0x125447849118caa 0x244e222858a91e3 0x10c4298491589aa))))) (q (q (q (q (w 0x117c47a8914922f 0x24560cc872e91eb 0x14e02988f50c89 0x23a247ac037031d) (w 0xbec00a49198816 0xe5c1cd82d30122 0x13d627a864a9237 0x129a48ec12f0251)) (q (w 0xa41cd491f866a 0x941944921872e 0xcd41ff4923865e 0x249e3248876924b) (w 0xb1c2d6840f11d1 0x1ac2d383310b56 0xd0419e85bf0562 0x186431e8335067e))) (q (q (w 0x62c151433f8c8e 0x4ac00c80e09253 0xf641e7492b8162 0x24be0e7829c925b) (w 0x14a498c5970c9d 0xb4c1cb405391da 0x13842a848ed9242 0x19542c784d51267)) (q (w 0xca449182d4926b 0x248c0378014926f 0x24e631f861b065e 0x24d249dc93309b1) (w 0x11ac327845f1226 0x11bc32a83d50a7e 0x192431f8053058a 0x24fe1d183fe927b)))) (q (q (q (w 0x194a4a0c64910ee 0xcdc4a087e18fc2 0x24d426783fb0c82 0x1bf4325864f0b1e) (w 0x19541ea83eb0a7e 0xfdc16a832c926b 0x10a425342d58b12 0x11ac22f89349287)) (q (w 0x18fc02982c508de 0xf5449d893d0c92 0x11ac327858f08be 0xb1423786550a7e) (w 0x14e324863f00a6 0x86c10e80270f89 0x90c4a18536926b 0x14e02986449277))) (q (q (w 0x250249ec58f11ad 0x2506327859709a2 0x135a499c5971265 0x24cc2c584451282) (w 0x117c3a08641066e 0x24e2499c64f00a6 0x24e631f893706ca 0x24ca4a0c2350bbd)) (q (w 0x11bc32a853f07aa 0xdd443b493387d6 0x192449982c506e2 0x1902499c0530c7e) (w 0x250e24f893d927a 0x19544a189391279 0x14c22f846f061e 0x24cc329842b0dfa)))))))) (q (q (q (q (q (q (q (w 0x235a49cc64b0c9e 0x247c49b48d78b2e 0xd7c46b8641093e 0x194c2158939058a) (w 0x193c37e85971266 0x14c22f863f0c92 0x8e4472491f8c96 0x1924472c61b0a66)) (q (w 0x16441f589249267 0xb2c1c2493987aa 0x24dc4a1c641127b 0x144c49987d11272) (w 0xd7c1b883750c86 0x11a42358655058a 0x18fc324891f0936 0xfac325805306ae))) (q (q (w 0xdd41b88926923f 0xfac1e5492780a6 0x129c19f864e9267 0x235c32082fb002a) (w 0x165c49386530856 0x131430d864f0dfa 0xdb4223845f087a 0x18fc18582c506c6)) (q (w 0xcfe32580530c92 0x195429f83d50795 0x247c177833f08d2 0xcfe029835707d6) (w 0x5aa1b1c3ed0709 0x21dc2ef84ef1276 0x127c49b436d8756 0xcfe19f8644888f)))) (q (q (q (w 0x5aa48fc49b0b15 0x1344277821d0466 0xe2c162887708e6 0x194c31c835f0726) (w 0x144c28385150c86 0x14c31f86490c36 0x1f821c9c33f0c96 0x23542a884e110ee)) (q (w 0xcdc237865507aa 0xe2c3208645058a 0x18fc32483f706be 0xcfc325805308be) (w 0x1f8632785970dfa 0x1f4246ac3fb067d 0xb2c1b183a306da 0x11cc46a8641066e))) (q (q (w 0xd5c22f86490c36 0xe4c37e864b00a6 0x1f84321864f0b2e 0x235c1fd864086c7) (w 0xdd443b86530856 0x19241b182c506e2 0x192c029845f0c7e 0xd8e37e864f067e)) (q (w 0xb141ba837111c9 0x192431f836308d6 0xfec4a1436d80a6 0xfa41ab836d0fa2) (w 0xd7c3218513067e 0x18fc1b1846b058a 0x14e32580530c92 0x190419fc33707fd))))) (q (q (q (q (w 0x135a1b6c3d506c7 0x18e21c9c4ef03be 0x1f8628b83ab1282 0xffa46ac3eb121d) (w 0x13ac2b088e587a2 0xfac02988d50caa 0xcdc31f88ed0746 0x249e24f864f0c82)) (q (w 0x1012488c89d1221 0x186c3fa493787aa 0x4cc20147f58c7e 0xf441ef85fd1273) (w 0x249c2c5493b913a 0x14542c349278c8a 0x250e3a088ec9283 0xd8a493c3f9124d))) (q (q (w 0xfb432783a30e82 0xfb41ff49458c86 0x61c21b4947866e 0x9040a085370546) (w 0x251c4a4c3ab0bbe 0x19244a287410c82 0x19141ea86430c9e 0x25163278597124e)) (q (w 0xe8c22388a106c5 0x21dc1e88309061a 0x251432a84eb113a 0x249c324863f058a) (w 0xd8e029864f0b2e 0x14dc4a2c181086d 0x13bc0ef84d89297 0x253e4a2821e929b)))) (q (q (q (w 0xf544a383a31291 0x1904321864f0c92 0x165c493894987f6 0x254632283630c9e) (w 0x1904001804705a9 0x116412889470336 0xc2418687d30746 0x158c26c887707a2)) (q (w 0x254432a84eb113a 0x249c32183630b12 0xb14029861b0b2e 0xb5632786490c7e) (w 0xffa1b1c5a70561 0x1912493c3370b26 0x2546493894787aa 0x190445188ed0746))) (q (q (w 0x194c327863f0e82 0x7f4281495385aa 0x111a4aac4d509be 0x249c32082f7124a) (w 0x164c31f87d107aa 0x111e32183f10ca6 0xb12493c2cb0df5 0xb54327863f088e)) (q (w 0x111e32289530c92 0xe5c1d080b5078d 0x115420586fb058e 0xb14029849f05ee) (w 0x1bee32986490c7e 0x164c20588bb09a9 0x193c325842b0a0e 0x1c2c1e8882c9177)))))) (q (q (q (q (q (w 0xe8c416c59307fe 0x1bec32088ed066e 0x1bf431f805307d6 0x193c16a86530856) (w 0x111e22386550c96 0x190416588bb11d1 0x192c3e887410df7 0x147a45dc6430ca6)) (q (w 0x254e21585070b26 0xb5432284471175 0x68e0d18466888f 0x129c25583b1075e) (w 0x164c323863d105a 0x1bea233c6550856 0x194c32587d107f6 0xb5422383f90c86))) (q (q (w 0x109c0bc842c85ab 0x247c16a41798846 0xe6c05785de885b 0x5aa223c3a30766) (w 0x7e43e984bb0862 0x13642b18309061a 0x1bee24d84eb113a 0x10b2416c3fb0859)) (q (w 0x74c2df48bb87f2 0xfa425f83ff0672 0xfa424d8957924a 0x1bec32a83d50b22) (w 0x1924029863f058a 0x103c0bc46fb8c36 0x169c2d585ad0b5e 0x1bec1d383a50562)))) (q (q (q (w 0x22ec32185130596 0x18f44168641092a 0x10f426286470c32 0x10b425183030c96) (w 0x18fc16282d50a32 0x16541ff41798c92 0xe9614185668563 0xf541eb86550bfa)) (q (w 0xc341fc87d10562 0x5e43298867066a 0xb14029842d07d2 0xb5424d86490c7e) (w 0x31c47b41798c8a 0x127c00a84590332 0x248447680911236 0x18fc30d83b50736))) (q (q (w 0xe8c1bc891085ab 0x193c4988877066e 0x192424f849b0c82 0x22842c584ed00a6) (w 0x13b426c805305aa 0xfe416ac64502f2 0x16241f48956874f 0x14cc12085de885b)) (q (w 0x190421683a30756 0x13b4029894907f6 0xe9c32182d502f2 0xb2c21143a787aa) (w 0x153407583ce885b 0x1f4c31d82ef0b4f 0x22a42fe816b04ee 0xf441bc83dd03f2))))) (q (q (q (q (w 0xe9c32a889d0ac6 0x136402986490c36 0x16241f4817909da 0xa040b542d585aa) (w 0x158c1bc81f91152 0x186c2c88655113a 0xe9e27684d90c92 0x14c1d382d50c89)) (q (w 0x249443342d582f2 0x126c43343a789ea 0x1c2c19a864f0b5f 0x1d0447687d10562) (w 0x14c31f864907aa 0x138416a86530c96 0x5e4278865506f6 0x18fc4a1461b8c8a))) (q (q (w 0x5e41bd861b1142 0x126c4a8864e8c37 0x194c3a086410b16 0x158432a83a305aa) (w 0x14c30d817906f2 0x1c2e145863a8df7 0x193c321842b124d 0x127c24d864111da)) (q (w 0x194c325863f090a 0x186c26a840b05aa 0x228a30dc58b0df6 0xd5230dc61b0e82) (w 0x4d4201435580da 0x115402782fc8df7 0xb1c474482d88ae 0xb2c48c84d49143)))) (q (q (q (w 0x158432a48a38c96 0xac445dc3d107aa 0x219c19a864511ef 0x192432087d11146) (w 0x190c2c483e90ca6 0x194c2ca861b07f6 0xe9a451c05305aa 0x19543e8864507aa)) (q (w 0x192445184e109e2 0x165430d858907d2 0x14c0bc82d50ca6 0xe9e1e8840482f3) (w 0x165430d83f902f1 0x9720bcc2d50ca6 0xa7216ac0f104de 0xcd447b461b8316))) (q (q (w 0x11409548a390ce 0x24462c488f7824e 0x194a48cc0730259 0x9c10d44f589ea) (w 0xfec2c5491b843a 0x24c61188532924f 0x1efa209c2af0825 0x554208408d811a)) (q (w 0x7ce0a981f28823 0xd9a0bbc14f02ed 0x107c27f4367855a 0x140620f850089ff) (w 0xda20f8c15303e1 0x5440cd4369855a 0x6760a8819c8337 0xbf20cfc151033d))))))) (q (q (q (q (q (q (w 0xab41b542fd8556 0xb4e15482d286d7 0x7ba27ec41f09f9 0x54c0f641ef82a6) (w 0x1cce20f873283db 0x682281c41f0a05 0xaac17f41a182a2 0x11fe20e847e85ff)) (q (w 0x10da180c2ab0601 0x106c21d44378836 0x120e20e84828877 0x10e223ec41d08f9) (w 0x54c39c44398836 0x1efe03788488e73 0x20d23f3c14f0fcd 0x107c45c4835883e))) (q (q (w 0x15761bf855c9093 0x103a20bc41709d1 0x8bc3bf414d829a 0xd860578360881f) (w 0x22b2274c3f710d1 0x165c38c477f8b2a 0x1df63be87888e33 0x16623c4c22f0f01)) (q (w 0x165c1f3459982a6 0x217e3d1885e90d3 0x5d23edc5410fb5 0x14fc45a417582ba) (w 0xe261f68388915b 0x23f245ac3ef080d 0xa9400048b987d6 0xa962cb88f08003)))) (q (q (q (w 0x231a478c3eb0799 0xeac46f48c78b2a 0x250e28b858691bf 0x1022158c3a90561) (w 0x16740ab44098b2e 0x16dc2d0829082af 0xd8e2d583628523 0x520a7c14f0029)) (q (w 0x55400a415d82ba 0x5460a8801482ab 0x520a9c1530029 0x18b400a415b82b6) (w 0x168631980148b3b 0x522d5c6310029 0x18d400a45b78bf6 0x18b631780148bf7))) (q (q (w 0x5aa00ac5bd0029 0x340b54007800e 0x46008816a801b 0x5320b5c62302d5) (w 0x18aa0a6c415054e 0xabc20842a78d1e 0x16f61ba8848882b 0x5522aec41f0ab9)) (q (w 0x1a3c0b54155855e 0x1676348859c82d7 0x16aa2d0c6970b41 0x180c2db45ab8d2a) (w 0x17ee34c85fa8b6f 0x52301c6930c59 0x9c43c240158b8a 0x188e14687da8b8b))))) (q (q (q (q (w 0x22e2315c3ef117d 0xfc445b462d8b22 0x18c628388c68c5f 0xac2319c51711bd) (w 0x233c32942b187ea 0xa2c11886388c6b 0xa2c06386388d1f 0x1f6e10b87388f0b)) (q (w 0x54a424c09909ad 0xd9a45bc00d000e 0x161a424c4d51092 0x15242c348b9891e) (w 0x231e07585fc917f 0x12fa46fc2f30795 0x14a414e49498626 0x86c061890892a3))) (q (q (w 0x12c0cf4957843a 0x14049871092b3 0x2c04b87fc92b7 0x257e28988b892bb) (w 0x177a4b0c0a9070d 0xdcc452485190a2 0x135c1ba84de914b 0x259624888be92c7)) (q (w 0x161a4b3c7210b0d 0x12417f49698922 0x1fda4b5c3310652 0x25b625d84c1035e) (w 0x25be2b281b308fd 0x42a4b8c53d0b0d 0x42e0778129007e 0x1c4b9c27f0541)))) (q (q (q (w 0x25de049836692eb 0x9b44bcc047033d 0x25ee094825d04c2 0x1eea4bec50b0b0d) (w 0x25fe0068011000e 0xa8411e82370392 0x13624c0c649053e 0x1407c498386ae)) (q (w 0x7a405e821c930b 0x26261388566930f 0x754268817b0435 0x8c415188931136) (w 0x262e29e89669137 0x26360e082630541 0x25fa4c7c49d0b15 0x26463248239047e))) (q (q (w 0xf32347c68f0c75 0x117c253499381d6 0x265e3be829e932b 0x18ea427c45f109d) (w 0x1514458499981e2 0x267624585869337 0x4aa49ec35b1279 0x138c32a499f80d2)) (q (w 0x1194231859a9343 0x147443d82a288c7 0x6ac0ea44658446 0x149228ec2a3053e) (w 0xa82232c51f08ca 0x161a28fc1c904da 0x25bc2b0459b8a8a 0x25be23684bc90f7)))))) (q (q (q (q (q (w 0x256a4d1c22d03a9 0x81c2b3495b8132 0x269e2a283ca934b 0x28a4d4c22f1181) (w 0x26ae088810f0116 0x11524d6c0250741 0x133445149af8612 0x5e402986530c92)) (q (w 0x19244bf48a38936 0x10024d8c1ab12ff 0x141c32549b38672 0x219c1868832936b) (w 0x237a4dbc49b099a 0x239c2b349b986ae 0xcfc32748e787a2 0x115418388669377))) (q (q (w 0x14c324863f105a 0x125432549bd8936 0xfe405a839a937f 0xf741ef82c49383) (w 0x27161fc858a9387 0x225a4e3c3570795 0xe2c2c5489786f2 0xe5c04983689393)) (q (w 0xd5c1e649cb873e 0xa824e7c0e9139b 0x17f414189d183a6 0x4bc09b81330b7e) (w 0x275615c882c93a7 0x275e16f82db0975 0x276625f82e50979 0x154a4edc0b5073d)))) (q (q (q (w 0x13524dac653136a 0x135a4eec4f106be 0x27860ef89df89e6 0x1cf24f1c12f080d) (w 0xc140d1473d8936 0x68e21584a70956 0x254a182c4e30fd9 0xcdc20347ed89c2)) (q (w 0x279e138825e93cb 0x276427984331361 0x11a4419873d0ace 0xac419a83370c9e) (w 0x191424d846911ce 0xe141e483fe8563 0x193c19b864b0596 0x18ec2b981790562))) (q (q (w 0x19542a286510a9a 0x19142a4864d0a7e 0xf2645189bc8563 0x192a451c5730709) (w 0xd5c45189b18596 0x190c4da86530562 0x27544de42b18fa2 0x18fc2348833099a)) (q (w 0x1f4448f89ba93ab 0x26d432285490c9a 0x158a4f4c2b107a2 0x3c412e89eb899e) (w 0xaec1f1882d04f2 0x18fc23483c90572 0x16244dd86450632 0x193415883d113d2))))) (q (q (q (q (w 0x152431d86510caa 0x19142a685450a7e 0xe5a158c9b50fa2 0xba439e43c993ae) (w 0x11a41e489d785c6 0x89431843c98936 0xffc1e981a293d3 0xecc4e085de8347)) (q (w 0x193c19b81a30746 0x5e416b83c90c96 0x1954322863d0c8e 0x27521e9c6510c9a) (w 0x239c1ff49d58936 0x14fc32a854d0c76 0x22841cf49ed866e 0x177c2d6814d016a))) (q (q (w 0xec41d783b306c6 0xb1418189ed0746 0x191c324863f00a6 0x2754327835f0c7a) (w 0x194c2ba82b107a6 0x14fc32a85490c9a 0x26d432285450ca2 0x78426b48a18632)) (q (w 0xe8c4ed49ed89e6 0x9824f7c3b30bbe 0x1334268845b009a 0x1eec22f85610332) (w 0x68c4f782cf054a 0xcdc45082d70c96 0xf4c1b289d50c9e 0x194c18c863d0c8e)))) (q (q (q (w 0x153431d82b10aea 0x14fc32a85450ca2 0x26d432285490c9a 0xb120d1c2b107f2) (w 0x5e44de835f136e 0xa9623486490c7e 0x9e416bc4cd0ac5 0xaec1e483e3105a)) (q (w 0x126c23482a50572 0xc0c23342a58c7e 0x14c1af864b058a 0x194c324863f02f2) (w 0xf4e32786510c9a 0x3ce0cc80f304bd 0x177c1b2871b0f76 0xffc1d183b3072e))) (q (q (w 0xae415d83e304f2 0x194c324863f07a6 0x195432682a507a2 0x53447443d38ca2) (w 0xebc18183630b5a 0xd7c4dd82c50762 0x191c324863f02f2 0x152432686530c7a)) (q (w 0x3ca0a6c5450ca2 0xd9422340f384f2 0xf8c4dd80f30f76 0x53415c82bb059e) (w 0x193c19b83d3058e 0x15d43298319054a 0x14fc32a854d0c76 0x151432885490c9a))))))))) (q (q (q (q (q (q (q (q (w 0xf4415889b50c8a 0xfe415840f38346 0xb5c41640f381e6 0x68e04a821c829b) (w 0x2572152c45f0985 0x6944ac42b18132 0x41c07342d784ba 0x97a083c29f01ca)) (q (w 0x272a181c26d032e 0x86a16dc2bb05b6 0x152432243af83ce 0x111e179831a87a7) (w 0xa8a233c3db0809 0xcdc20245ad83a6 0x19409b85be905b 0x1d1c09487f50bbe))) (q (q (w 0x22860978643024e 0x36e325850d01b5 0x7ca474c2310539 0x2576110821f03ee) (w 0xb124dac42f0589 0xb124dbc3b9076a 0xa8a4dec3c1077e 0xc3437c49d58482)) (q (w 0x10bc43746f986f2 0x1404299486f8576 0x27c6120853693df 0x27ce27c822b0a61) (w 0x27d623882770acd 0x27de27c82750ac9 0x27e612f809503e1 0x11242ad89fb84b6)))) (q (q (q (w 0x27fe2cd865093fb 0x1402500c22b0a65 0xa1c2b34a03840e 0x8cc29b4a0588e2) (w 0x282627c897e940f 0x21f2505c0a90c71 0xa1c4bf487d866e 0x11ec2b34a0d850a)) (q (w 0xf5c50285fc88f7 0x143449e4a0f87a2 0x19142a280da927b 0x126c4a740db8ca2) (w 0x190c31c838f1392 0x192432585130a2a 0x284617481790a5a 0xe8c4e4849b1375))) (q (q (w 0x144c32183b902f2 0xf5406d80f30c96 0xb7c1cb49bb8c8a 0x13bc50049c982f2) (w 0xf2e2b983ca9403 0xf3407488a10809 0x193c19b89c906ae 0xe0c4e285890936)) (q (w 0x19541ea89bb0ae6 0x144c3214a1381b6 0x96a509c64b1426 0x192a50ac1e7032e) (w 0x14dc11886390a2a 0x26ec0798a13142f 0x23c24ddc6450caa 0x9dc1ef863b118e))))) (q (q (q (q (w 0x22742b188bb06ae 0x8cc237817912fe 0x18e44db83b913e6 0x192c28985150c86) (w 0x192431f8a110a62 0xf8a463c4eb0ae6 0x272443b835f0572 0x158c2c4849b050e)) (q (w 0x25fc238889d138a 0x22a429786491402 0x190c31c84eb118e 0x191432585130a2a) (w 0x231e07980db1376 0x10444ddc9c709a9 0x15cc06d89c78c7e 0x19341ea852705e6))) (q (q (w 0x26ec06d49c981e6 0x72c2614a1187aa 0x21ac26141cb88f2 0x16fc0e5897f03a2) (w 0x15cc48783350672 0x13bc1ea833f0c9e 0x15cc06d8a1109c2 0x3cc31f8649136e)) (q (w 0x18fc20882f30746 0x192a0e5c9c90c9a 0x72c0e8c6430a26 0x17f20e5c8c70caa) (w 0xf441eb8565141a 0xf2e1ab83ca90d7 0x11d4487c4a10b15 0x13541c583cb1176)))) (q (q (q (w 0xbcc18c863f0822 0x192431f89b70c9a 0x74406d80f309d6 0x15920e5c8c70396) (w 0xfe447648bb8366 0xf541e583190c7e 0x3cc43e864f085e 0x10a432682f30af6)) (q (w 0xf2c50b80f28797 0x25fa1e5c1d10caa 0x158a2bdc1ff0502 0x21f619b857b132a) (w 0x19341798573138d 0x3cc06d83cb09d6 0xf2c27588a910d6 0x231c07980db0396))) (q (q (w 0xf2e0d681108397 0x1912463c1e704b9 0x14fc2a941cb8396 0x72c2a949958396) (w 0x19544ca86448aa7 0x11bc49d85de932b 0x192431f89b7077a 0x36c4ca80f30746)) (q (w 0x177c0f38a0a9277 0xd5c0bc84d90782 0x1534451863b0712 0x192c16585530746) (w 0x265407984eb0396 0x191449d864301b6 0x12440e588be8aa7 0x72e32285530c9a)))))) (q (q (q (q (q (w 0x22742b1827907c5 0x22a443e455389d6 0x14bc4df84290a66 0x265406d81cb09d6) (w 0x11dc2b1487d81e6 0x193c4c8857b1147 0x13ac29988a910fa 0x3cc06d81cb132a)) (q (w 0x3ce136829c81b7 0x17f20e5c1e71269 0x4ec094487d827a 0x1d04320493b80da) (w 0x61c21b499581b6 0x272623582c4938f 0x23e403687f50255 0x4bc09b88a10b7e))) (q (q (w 0x228603681288feb 0x177a1c2c35b0709 0xe0c3fa48f9826e 0x1944286864a8feb) (w 0x28460d4819a9417 0xe7a27dc4fb0a65 0x27fa38ac2d10e2a 0x13dc43b49ff8f4e)) (q (w 0x19c3dd4a138576 0x282c4ff406b80d6 0x285e21887c493ff 0x158a50cc4f70589) (w 0xeac4b04a1b88e2 0xd0409a840492c3 0x27fe4ff8644943b 0xcba2cdc6fd0b35)))) (q (q (q (w 0x138c3c14a1f808e 0xa0413e897e9443 0x289615d83e29447 0x1542513c27104b5) (w 0x129627183ff094a 0xa7a514ca230ac9 0x8c414f4a2b8292 0xd8c2d98416945b)) (q (w 0xb4401987c486c7 0x2ec1cf821f01ca 0x177c1de812f046a 0x14544b340338fea) (w 0x190432580330c72 0x8d6326853d01b6 0x190c325851312cd 0xffc1a085bf046a))) (q (q (w 0x2654326853d0806 0x8d6329864f0caa 0x158c03581b50101 0x26442bd82ed06ca) (w 0x14bc454887709aa 0x16fc1de84110a66 0x1fd419a83410bbe 0x18fc20183ff025e)) (q (w 0x193c06d86410c92 0x194c11a899509d6 0xc2442e406b93fe 0x105e45f864c846b) (w 0x192c28988bf0c89 0x1934390806b0c86 0x262c326406b932a 0xa840e3877c8af7))))) (q (q (q (q (w 0x105a2d9c271053e 0x36c320858b093e 0x191432585070dfa 0xd8a035c06b082f) (w 0x154419e81f506de 0xb7c19441f58aae 0xd7c27684d4867b 0x2ec44d839a86c7)) (q (w 0x4bc3fa80330bbe 0x101416c81f48067 0x1d0432684610066 0x145428986390c86) (w 0x131431e86470ae6 0x192c32983a30c9e 0xcc4ca857a8067 0x27fc06d86410caa))) (q (q (w 0x85c1cf403380d6 0x145416f84d70c72 0x190c32588770822 0x14cc324863f0fc2) (w 0x27fc01984eb0a5e 0x2654329806b0746 0xcc1e989668067 0x129a019c9950c9a)) (q (w 0x1c12035c5510a36 0x105c01940bb85ee 0x7d64c786408067 0x1932019c03301b6) (w 0xd0c40e42d99172 0xf4e1a3886286df 0xb1220bc3650735 0x146e23489d7112e)))) (q (q (q (w 0x7b22bdc1830981 0x4f4150463d83f2 0x1f86059821c8e0b 0x21b23fac1eb04c1) (w 0xa0c4c0481d8612 0x177c09781350bfa 0xfec019486393a6 0xe2019c0db0c82)) (q (w 0x251c32a486d80f2 0xdc41b448978066 0x115c17d819a9137 0x11a450788e708aa) (w 0x166c16c88b9893a 0x19442a2864b0826 0xcc44b86451416 0x132216cc0db0c82))) (q (q (w 0x2824435459b89c2 0x229c02948bf941e 0x194c275889d117e 0x19141e881d10a0e) (w 0x194c4a9864e80a7 0x239c27084eb08d2 0xcc2a6863b11d6 0x746325889705b2)) (q (w 0x5e421983470e79 0x20cc2b384cd141a 0x17f41e888b908d2 0x14c2c3417987ae) (w 0x5e432581d10dfa 0xcc44b82d90c8a 0xca2029c0db0c82 0xb141c6830f0616))))))) (q (q (q (q (q (q (w 0x21ac26a88a71152 0x194c4ee84eb113a 0x18fc28985070c86 0x123c2c383d10c92) (w 0x190431f864b0822 0xcc44b82d901b6 0x1914029864d0a92 0x138427584f482f3)) (q (w 0x190c4af864a83a3 0x36c320817907ee 0x1914029864d0a92 0x13ac454886a80a7) (w 0x13d61fb858a82f3 0x19141d181790fa2 0x14c019889705b2 0xe92029c0db0c82))) (q (q (w 0x1bf421584a708be 0x17f444b83d10c9e 0xcc32583fd07ae 0xe3c4a7853082f3) (w 0xae431a88a90466 0xa1c1b281ed08fe 0x23ac26a84d7050a 0x19242b0856510d6)) (q (w 0x17f444b82d907a2 0x18fc208803307ae 0xa1632685490c96 0x13ac0e881790ca5) (w 0x11fa0bcc2d9112e 0xa1c42481d1857e 0x5e42b08565050a 0x121424f849d0822)))) (q (q (q (w 0x36c320863f00a6 0x17f444b82d907a2 0xce019864507ae 0xe1a029c8690b7d) (w 0x1c244ed40db86b6 0xa1638f858682f3 0xb661668365072d 0xe121d2c0bd024d)) (q (w 0xb744b543858a1e 0x18d624e82b90a36 0x14ca39eca23053d 0x149c514486b89f2) (w 0x13e42b248978862 0x11dc0e7897f1446 0x225e44b84bb0982 0xb1451183130ac5))) (q (q (w 0x18fc17484310a4e 0x14c245cc3790c92 0x12ec2ac84771322 0x165432988971172) (w 0x164432a85970c9e 0x159423a8a18917f 0x10bc2188a230ace 0x14e2475c6490c7e)) (q (w 0x73c4c8897f09f2 0x253e25d84c108ee 0x12fc2b181c91411 0x264414e495f9446) (w 0x288c4af8477096e 0x22fc4a7c94f0862 0x165c32785950ca6 0x288a45fc5910caa))))) (q (q (q (q (w 0x14c24afc567117a 0x11dc162899106f6 0x1be4475895f08ea 0x194c324863f05c6) (w 0x19542cb864f0b2a 0xb124afc8bf0b22 0x288c186856306fe 0xb9425a843111d6)) (q (w 0x158a25ac6490c7e 0x724511897f09f2 0xa72475c4bd117a 0x264429c89678ab6) (w 0x12d447584b908ee 0x165432988bf12be 0x164432a85970c9e 0x288c4a885628973))) (q (q (w 0x12b621884ad0966 0x26444bf84f90a61 0x14c245fc1c9039e 0x22fc23b899112ce) (w 0x158437c852e92a3 0x259e1eb83ce92bf 0x9c42fe863b01d6 0x18fc37c85670506)) (q (w 0x164432a85690c92 0xd6c16d864292d7 0xf4418689a7058a 0x14dc11f8a230ace) (w 0x13ac27b865112d6 0x22fc4a884c312be 0x126c32682f3095a 0x194c32786550972)))) (q (q (q (w 0x18fc2ca85970b22 0xb6e32086450c92 0x1592256c0eb0c5d 0x13cc2b1462f89e6) (w 0xb6e16d8032917f 0x254616283130975 0x192431f86351172 0x194c24e889706f2)) (q (w 0x193c2c886550b2a 0xf5c20046358b2e 0x159414185fd112f 0x16fc162886309ee) (w 0xd2c1a183470df2 0x18fc1d18635066a 0x165432986450c92 0x165c32785910caa))) (q (q (w 0x218e23b89908c6b 0x13dc25a88eb0a72 0x253c1a18347058a 0x193c32a849d0c6a) (w 0x16542cb85910ca6 0xb6c01986490c7e 0xd0e11f853685b7 0xb6c01985890971)) (q (w 0xd1e0d785628067 0xa8a25ac2030ac5 0x12e629682e9138e 0x17f231ac34108cd) (w 0x23ae09e88b991ba 0x253e09780330ae2 0x12e61d186550972 0xa8c475c12f11d5)))))) (q (q (q (q (q (w 0x10ec0c3818b12bf 0xe8c32a80330ae2 0x140221dc4b905d2 0x25ae29884b986f6) (w 0xa740a481d502ca 0x19542b888b9053e 0xcc14f812f0746 0x262c0e680529317)) (q (w 0x4bc14e83a30c9e 0x71c4bf498b853e 0x13bc43485bf039a 0xe8c327898b0a62) (w 0x10ec14f812f053a 0x265610385309317 0x7ca4d3c57113c5 0x274e10d821f017a))) (q (q (w 0x18ec14589d78c72 0x17f41ed86fa93b7 0x7342df89db04de 0x253c32a46fb82f6) (w 0x6ac37d897e929f 0x19542b8894f0546 0x1bee01989950746 0x17f44a7c3db0aa9)) (q (w 0xcc2bc8571027a 0x26c41c449db84c6 0xe244d8879c93c7 0x190c3dd80ef0252) (w 0x87c3c280a70186 0x18ec1458639130e 0x5ec4a785fd04de 0x276c15181ab12fe)))) (q (q (q (w 0x265437d853109c2 0x15e42b8898b04c6 0xe8c32a80330afe 0x1c642df443b8876) (w 0x177c1d181430df7 0x71c37d47858482 0x9b42ef87850542 0x10ec34789910482)) (q (w 0x10ee1d1864f0066 0x10ec1fd836d0c89 0x195432780330ae2 0x524029436d8746) (w 0xcc2b888b9025e 0xe8c029c29f025e 0xa2c0bd89d68877 0x9bc13d863b12fe))) (q (q (w 0x2cc09547858356 0xf6c3c1479d8c72 0x194427187850bfa 0x1e0e13180330ae2) (w 0x190432583371119 0x7042c185710e82 0x21a23c2c0330546 0x16fc45cc0b311f2)) (q (w 0x5ec0e68639043e 0x9ec31d897f0516 0x23e60d5803304de 0x23e42fe83db0aad) (w 0xa8c3c2864d08c2 0xe8c01985790ae2 0x15c421d88eb04c6 0x10ee32983a30066))))) (q (q (q (q (w 0x14e1d180530c9d 0xcc2bc85710aa9 0x18e23c2c3db04c6 0xfe41b88367130e) (w 0x7e431d84d90516 0x4d443448eb84d6 0x23ac4bf81cd0b7e 0x6ac019878509c2)) (q (w 0x17f41d186530f06 0x10923c1c3a311f2 0x1e0c4af47858816 0xcc2b8843b00a6) (w 0x1f5a029c3a30c9e 0x149221dc57f0ae2 0xe8c019857f0ae2 0x8b431c47838446))) (q (q (w 0x9fc31d897f0516 0x28823ebc1ff04de 0x1b409548eb8ae2 0x1e0c215864a91f3) (w 0xdb432980530c9e 0x139423140538caa 0x1e742ef436d89ce 0xa2c1fd806d0266)) (q (w 0x9ac13d863b0bfa 0x19042df81cd12fe 0x100c1ff83370682 0xa7c15181ab0ae2) (w 0xd0420244638066 0x21e44bf44e58b7e 0xa8c0d58533040e 0x1e428e44e7853e)))) (q (q (q (w 0x1e0e072812b030a 0xecc1fc85df016a 0x118c27386530fa2 0x118e32782a3128e) (w 0x190a273c5710805 0x50c272479d8756 0x139609780330ae2 0x195402984630c9e)) (q (w 0x17f2231c655128e 0x18e4099828b1332 0x25fc11b82290bbe 0xfec03681c70252) (w 0xcdc1a086410b7e 0xa840c1840307fe 0x26424afc0330ae2 0x20a4c5c68f04da))) (q (q (w 0x8f4036897f0362 0xcdc2df85df0c82 0xffc09a8133066a 0x7fc3eb85fd0806) (w 0xcc2b8895f0526 0x10123ebc64f128e 0x177c2df8341026e 0x15c44c88241038e)) (q (w 0xddc052495f8066 0x9400c839901c2 0x4ac07880f70f76 0xfe405a87470f1e) (w 0x8bc31c828b0c76 0xecc1d485df046e 0x257a1bbc6530fa2 0xddc4c582a1128e)))))))) (q (q (q (q (q (q (q (w 0xdde32780330fae 0xddc27283db10f9 0x14c32a864f08c6 0x9c049814e80a7) (w 0xe66062812c86ef 0xf5c33882790bfd 0x1524334446387aa 0x19a4248865c89cb)) (q (w 0x1f5e076876c8e8f 0x21a243ec1910375 0xecc2f04947825e 0x2d42f0495f8cde) (w 0x266633787730766 0xb441cf83710e2d 0x121c42c49d789d2 0x1f5e07787d690b3))) (q (q (w 0x276e1d583ed080d 0x2fc2f083ab0cbd 0x150432b49ff8156 0x97c0fc82609413) (w 0x44006876c9417 0x231432e4a0d8cca 0x28661eb88f0941f 0x2832514c3fb0f4d)) (q (w 0xdc426a4a0d800e 0x123431c4a2f86f6 0x28ce1b883669463 0x18e251ac3fb0e81) (w 0x28e632e8a378932 0xdc44bb4a3b9452 0x22d619c88b492ef 0x96a51ec5650ce1)))) (q (q (q (w 0xf6451e4a3f83c2 0x3d43b64a3d87a2 0xc2c17e4a4181ee 0x2832521c45d08ae) (w 0x8f41514a0d8cca 0xa7a523c1cd148b 0x292e13d8a49846e 0x9724b9c1c712e5)) (q (w 0x9ec14f4a4d83d6 0x20c0c2801e949f 0x9ec506401f8102 0xbb44644a5184fe) (w 0xffa0c6c087031a 0x13bc26b42ed8b2e 0xfbc1764a5383c2 0x19bc2cb806b066e))) (q (q (w 0xe7a035c337090a 0x206a176c12b004a 0x7040e182a106da 0xec420284ab025e) (w 0x165c331861d0cb2 0x18e419b83ef090a 0x1ac33786670856 0x70e0a182a280d7)) (q (w 0xfbc19b806b07fd 0x251c2e0406b8b2e 0x1274507436d8286 0x50c2e0836d0cd6) (w 0x12d4506436d825e 0xa8414f81cf095e 0x67a1d8c51f04e2 0x7dc4bd825b01ee))))) (q (q (q (q (w 0xa8414f81cf141a 0x12d628f849b0b12 0x3a433082f31259 0x19742bc858912f6) (w 0x19c424d8669093a 0x12d413785ff0762 0x206e2bf85228cb3 0xf6440d84e11375)) (q (w 0x2440f8866105e6 0x88c32c8253024e 0x17fc50681cf0546 0x19c425a826f04d6) (w 0xec432e86690822 0x196c24e849b0a3e 0x199a1d8c5790b12 0x195c1d8866b0e6e))) (q (q (w 0x16142bf828d06da 0x28321d8c6390cde 0x96a25ac26d04d6 0x197232cc25f012a) (w 0xd0419b85c100da 0x36e28780da925b 0x28324a3c2f3079d 0xf24ddc237047a)) (q (w 0x10fa01ec0dd0312 0xfa44c74a0f8326 0x295e0b681bc94ab 0xe7a52cc1fd03e1) (w 0x54a1bbc39706ee 0xd4a52dc0910042 0x226c1cf4a5d860e 0x2986048815294bf)))) (q (q (q (w 0x137c26a81fd03d9 0x2996206842694c7 0xe6c533c2dd05a5 0xecc2044a698742) (w 0x31405f862894d7 0x1d6c038887e94db 0xfa4063812b024e 0xe82537c7231032)) (q (w 0x49c04b885590aa 0xfa4037875b14da 0x1d72538c7231032 0x5bc3aec57d0b0a) (w 0xfa409580a70c8a 0x1d0442986c294e7 0x19e453982a30382 0x4ac09480c50f42))) (q (q (w 0x29bc330816f14e2 0x16141f486451082 0xfac39188190b02 0x13a41b8839e90a7) (w 0x284422a4a6f85a2 0x2fc0934a1188ba 0x17a405f85dc94e3 0x109e163842694e7)) (q (w 0x5bc2be858114c9 0x299422e86c294cb 0x87253ac3eb0c8a 0x1f140b0817d03e6) (w 0x29d4330817d92ba 0xccc16386c10826 0xfac026804b07d2 0x214c089879b01ee)))))) (q (q (q (q (q (w 0x297c1d04a75898a 0x5f43308a65058e 0x29d424f86c31082 0xfac32283e9098a) (w 0x214c089879b01ee 0x1b2441385ca94eb 0x1d8c26b84eb0286 0x1614127862303ae)) (q (w 0x19140c988530aee 0x50c2e5424f87d6 0x2102413c1c50aef 0x1b0c20886c5049e) (w 0x93e074849f093a 0x215a53bc38d10ed 0x19e453a86c7049e 0xfa43d183eb0c12))) (q (q (w 0x44c3cd80f701de 0xfa43a0424f90a6 0x1b1a42bc3eb0d86 0x10f4532841109be) (w 0xfac322866110ae 0x210438883a1058e 0x1e8c1278095012e 0x93e1f488530226)) (q (w 0x15bc42c83410aed 0x15de1f5882707d6 0x158c42bc31307c5 0x135c1298a658aca) (w 0x13ac4a986c894eb 0x4f407c8a7509c2 0x1b1442085770ec6 0x1d0424e86c30822)))) (q (q (q (w 0x1d841b4864513ae 0x29bc00280030f46 0xb441cf83a309d2 0xfa44298113049e) (w 0x7142e1424f87d6 0x15de3e686d48823 0x216438b849f0d85 0x1d8e3468391076a)) (q (w 0x129c3a084610d85 0xd043b185370852 0x15bc1f481430b96 0x209c3ae83eb0b02) (w 0x29ac36483eb014e 0x50c30485cb07b6 0x1b2c2f5816f027a 0x214c09787610c8a))) (q (q (w 0xfa409680b507d6 0x10a421244a7849e 0x15be1f58660884b 0xfa41278731094e) (w 0x93c398856e894f 0xfac407475d87d2 0xe3c50983688ec7 0xfa42138396901f)) (q (w 0x10340b7857d0b02 0x9c4140819c884f 0xc3c188856700a2 0x26dc17c832b0df2) (w 0x109a2bec00f0722 0x109e25186c7101e 0xae414a83e30ac9 0x4f427588770a66))))) (q (q (q (q (w 0x203e3b08a1310a6 0x1d8405f83eb084d 0x172a213c4a70eba 0x203c213482787d6) (w 0xfa421e87630afa 0x1d8405a84a3049e 0x109e3ae80a7094e 0xfa421387411085)) (q (w 0x129e1f58644884f 0x2fc062879b084e 0x93e12783e9025a 0x2102213c1fd0ac5) (w 0xfac362424f849e 0x1d760e081b88afb 0x15f23b0c1c901e5 0xe7a127c24f14aa))) (q (q (w 0x28423b1c2e905be 0x93c40c479b8936 0x203e0c98248849f 0xe841cd802514cd) (w 0x5f4011895c9087 0x11242de856293af 0x15ba52ac25f04ba 0x2640e28711106e)) (q (w 0x15f43ad88271082 0x1842c08585094e 0xe8424e807100da 0x4641f48819064e) (w 0xfa42c58853049e 0x129e1e3839a849f 0x15be06180bd0e95 0x15f6001800b0191)))) (q (q (q (w 0x29823adc56f0259 0x209e10f821b0186 0x2042127c24f0e45 0x584391c15f02f6) (w 0x87410d80c30f8a 0x210627187ea9023 0x214e05580b10c51 0x1eda4e4c7cf1391)) (q (w 0xb743db4a6785be 0x29d6077812894d7 0x234a263c40d098d 0x9440f648d389d6) (w 0x158c18481f908b6 0x212253cc46f0ac2 0x26453c82ad136e 0x28bc27584d709aa))) (q (q (w 0x10742a981ec94f7 0x29e45178a7b02d2 0x13ac26b84d50132 0x11c413b856294f3) (w 0x1ce40fb841b116e 0x29e429988a90a5e 0x135c26a82ad0132 0xc2c22e4a7989d6)) (q (w 0xe2c4244a7b88ae 0x1ab4316869e94fb 0x2a06127803294ff 0x61c29682510539) (w 0xba421b816103da 0x2a0e26b84d50132 0x2a16377862d0d89 0x2a14543c59713c9))))))) (q (q (q (q (q (q (w 0xa8c09783a314fe 0x61c2968a791032 0xb1453d849f086e 0x13541568a2f05d2) (w 0x258240cca830836 0x20ac16d49618a2e 0x29fe147805285b7 0x4aa16dc51505b6)) (q (w 0x17ac38c81270ffe 0x3c40934a83825e 0x2a0c1ea83d70c2e 0xcdc1ff8407025e) (w 0x19743358a838b2e 0x2a0c36d4a898e72 0x1d0454482db0d46 0x21241de838f0716))) (q (q (w 0x14c41118739049e 0x2640eb8a791032 0x28bc1d184d709aa 0xe2e24588d685b7) (w 0x247a40cc1830a61 0x135451782db14fa 0x126c236845685b7 0x198428b86ae91af)) (q (w 0x1341fd82fc94fb 0x115c0d9845d04be 0x7dc45b819714f6 0x26429987391152) (w 0x14bc20d82ad09ae 0x2a0e2c584d505b6 0x54a544c04d05f9 0x6cc12f80f7018a)))) (q (q (q (w 0x9b40db4a8b8e72 0x235c43b87631516 0x7dc45b8739032e 0xab404c88a90a66) (w 0x14bc20d84d709aa 0x2a2e541858905b6 0x6ac22d8a8904bd 0xbf2544c197035e)) (q (w 0x2a2c0da845b0086 0x21dc15c849f1512 0x1ce40cb88d71506 0x22a429981f7116e) (w 0x135c26a82ad0132 0x10e16d852f0836 0x1a9c36d82cb063d 0xaec0218848836b))) (q (q (w 0x22dc0cb88d710ee 0x14bc39c81f70836 0xab416d85331152 0x10e26b84d50132) (w 0xb6e2c2857912cd 0x1b4c00680070b41 0x117c1e88988863f 0x3400386209507)) (q (w 0x1c3144a898cf6 0xa3c3854a8b801a 0x2a3614686388e17 0x103e117870b081e) (w 0x2a3e2c28579079d 0x23c2548c3d70cc1 0x5041504a9386b6 0x9b4147897e952b))))) (q (q (q (q (w 0x5041508a97896a 0x2a6611e8237045e 0x103e54c840f1529 0x2a32544c0111511) (w 0x2a661178a8d8516 0x2a6e20f82c31091 0x97445b81f10832 0xb6a54ec16b07f2)) (q (w 0x239c50e42db85e6 0x3c432285fd00a6 0x193c2c2857104be 0x6bc0e385bf1302) (w 0x199a473c97f034a 0xa3c2c18571111a 0x208e1fd8822911b 0x208c32e833b1119))) (q (q (w 0x170412f8a410162 0x69428f81c70cd6 0x239c14789bb0cde 0xa641498a990f12) (w 0x8dc117840f0382 0x97a207c23d0482 0x22360ca878981ee 0x13fa473c37306d1)) (q (w 0x159c4c0c56306fe 0x135c4b187329533 0x130418787f6953f 0x10341ae4aa1897a) (w 0x2a9604a82209547 0x111a553c3390809 0x111e2c285830672 0x96a475c3d911d5)))) (q (q (q (w 0x26044fa4aa983fe 0x267a4c0c27708e2 0x9dc4fd4aab827e 0x2abe1b98366955b) (w 0x67a422c84509fd 0x6a40cf4ab18e76 0x2ace558837f0ace 0x158245dc8bb0ac1)) (q (w 0xf5c322456187c6 0x2ade22385c0956b 0x13f2554c1f71551 0xd0435344fd908a) (w 0xf5c30b48458672 0x53c1104ab987aa 0x2af62c288689577 0x31c1fc887f0f3d))) (q (q (w 0x17f409985de90ff 0x2b060638710957f 0x2b02561c5791431 0x2b0c2fe4215842a) (w 0x2b0c33c4ac18c8a 0xf32562c28d0c02 0x176a563c5850af2 0x17aa564c6150766)) (q (w 0x1932565c6c90766 0x19142fe864105b6 0xd5c5628ac0959b 0x21fc07780e914d2) (w 0x23ca562c3f9018e 0x180433c86850766 0x103c2c285710bc6 0x195419a8466959f)))))) (q (q (q (w 0x193c24e84771196 0x6dc1eb83b30812 0x19142fe85df0b7e 0x2b3c146897f0ca6) (w 0xa640a18295158a 0x16142b88231045a 0x104077804b081e 0xfe4022812b025e)) (q (w 0x85411081f710fe 0x1d8c21c4215818e 0x16142b888c48813 0x17f40758ac290ff) (w 0x21fa462c28d0c8a 0x170c34288cb8766 0x1bc46285e30cea 0x1c441ab809902a6))) (q (q (w 0x31c1fc87a30736 0x2b161ab88c49587 0xa342df887f0c81 0x2b46318864e959f) (w 0xe8419183270982 0x1c44204864b0132 0x194c2ef8acf0f7e 0xfe42078223051a)) (w 0x2b3e1168231018e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028466291749516060052333485178886),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,62871485144761566481203340),(25,6308741166),(30,977391082718494857),(33,9187577560622870315190),(41,138554571997230),(53,5030629372055129704895658058178614),(62,35667112131297494145032214),(70,116560246309013),(86,842274297670213779),(93,71939757236698009872507022),(109,4243174525351855054870),(121,102816686669997),(131,8154433759264942268552),(133,8191345248616529952907),(166,42041764581562445830614278864973086908),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,14315123789751604543522),(172,873791246241448070),(173,873793445264703622),(174,873797843311214726),(181,107214464712872),(185,12215189671),(186,100617462104198),(187,12215181446),(188,68916963040788673359003801),(190,8929061901821495361670),(198,70427603630808318149271692),(205,102266125508746),(206,128655344107691),(207,128654404575370),(208,128655344099466),(209,828762947153215635),(218,594273482669258805506912894990),(225,12349472913),(229,1094477526137757864),(232,1080994218402029740),(238,828762948898046099),(246,837769598330101906),(247,1089973376620331187),(248,1089971177462849682),(249,1089973376486105234),(250,132506049953838),(266,64986625826348284874113087),(282,8412710712439840768194),(295,95),(322,74961296599098386415337534),(328,1751934893556154414),(338,1085495067505197165),(339,125903880405126),(344,128657021952147),(361,113263121064070),(362,12550815901),(363,8633923006042299834539),(364,73450434868853180309512339),(365,3948013102774872154138),(374,8191327264454791577735),(382,113263389532298),(383,128656552321162),(384,128656686538890),(385,129205167038618),(386,316950433490470860305430569052),(399,8929034874177625145458),(400,67103352950441144355512523),(414,71939683449722264924799177),(415,4722875441310759321679),(417,136904768684201),(419,1139544858761240749),(420,8412670175645416308881),(426,8855378521515850530959),(428,623994626362167588914137374928),(430,36876296263881448235851818),(432,999917329071677587),(433,1121529913046393045),(435,117661972979858),(436,133055135768722),(437,133055269986450),(438,72240033061966838525263926),(439,8892357580805304344770),(443,67103352950434546278785162),(450,4243174525351855054918),(452,531473140380385302),(453,62129655578703),(457,1121529913046130869),(460,999917325112164487),(466,999899733328871571),(467,995365892701945888),(471,1094477526137757862),(472,614090499518461942408474460214),(484,76473450479736795956920521),(485,66497856851808571939332244),(489,72846562281877822192042185),(498,16913244316),(499,4722875441310490427409),(516,9150634521333335392406),(519,12416393279),(520,6862837375892594237487),(521,1982691),(522,1917155),(523,8966117537701803770003),(530,8596714223584733315110),(531,1139540460714762419),(534,35667370430758769427931215),(539,131957033337000),(540,136355079848104),(541,4612231017210124427320),(547,3948013102774872055822),(561,6973711533054328791094),(562,3245502485808684309093100383043664),(563,4722929484505482002461),(573,1139531665762648237),(574,1135039063399416012),(575,1080994218401956012),(576,9298226494919463903404),(577,1135039063399170220),(594,21270183535853054260200140719111503960),(595,614085362801592058547415482518),(598,4243165518152532975645),(602,851283146125410358),(604,1135041812513890484),(611,36876591452328371157786674),(626,1053942376617959478),(627,423388948413800480),(628,968389382498336903),(634,15973671119),(637,1121515068766748853),(638,9150688575525389566132),(639,1117027414004367540),(640,1135041812513849524),(641,1135043461982617780),(653,76473450479740094625972418),(654,1080965076914274448),(655,132503701921952),(656,38690090871222506590363704),(681,76473745663678468708729019),(686,136355885326525),(688,9335151509362712346780),(695,963870935705796694),(699,15369437304),(701,8892402627796627038377),(702,963870386017198219),(716,837769598262837394),(717,9039454100151123722290),(718,80273610948710),(719,8966176068551893532811),(720,1089951383434608754),(721,9150431837357522288792),(722,33249260347934903160397866),(723,3468402267055859392541),(724,139102986281120),(725,1080944184179867760),(726,132503500488849),(727,74962293209729256813887688),(728,1094478076094898346),(729,9334894762398550466684),(730,131951865233501),(731,702641815480746012),(734,136355885244595),(738,1139513522478481561),(750,684627416971264024),(765,1116972981198831736),(769,1053922586415644778),(781,128105722544297),(783,549701901440111325013126791222),(784,837749804301860922),(785,4612167936026263920666),(786,927821796849270862),(787,963869287847886934),(788,80273610948698),(789,62127709175822),(790,68725584363552),(791,1139544311153000629),(792,544997684231471129),(793,423386198426705945),(794,38690238422644998065594385),(795,1135006073687965820),(798,851282596369686674),(812,103366643761299),(839,1121498574212292654),(856,136354811527287),(891,13825351791),(892,1026942225639678146),(893,5313171251669196193817),(894,1966191),(895,35667370426252419142180911),(896,136349643227225),(897,1117024659184681049),(898,12617908381),(899,1117012018828288152),(900,8412692696941886718105),(901,12482764855),(902,38689980154717171209453627),(903,131951059845201),(904,100617260548230),(905,130857723322563),(906,71939277594334893908287623),(907,4827778053430401524721642693476494),(908,508958440845156369),(909,564567761230140812156959137927),(910,15704998011),(911,16644751479),(912,16108044399),(913,76169189653278356785127580),(914,136351656632407),(915,136353804632183),(916,16644489335),(917,33249407921889691860066318),(918,4722911470107442675744),(919,8965991420966902775942),(920,999917327058419854),(921,1135043461982617785),(922,999917328803635350),(923,38690090871220856651710520),(924,837771247731761298),(925,139104596893867),(926,1139511872070090798),(927,1139547611231568050),(928,15772401871),(929,999917325514907790),(930,999917325514915993),(931,1053955574717079606),(932,8191075029340083896374),(933,963850593868234838),(934,132503500562592),(935,9335043381186522153100),(936,138550948356154),(937,1134987379708313724),(938,837755852756664378),(939,9298010295745849467036),(940,9297996783847455588508),(941,67103279019318870619013206),(942,6530642832140206948390),(943,64080595611984007657504902),(944,132503702012077),(945,1049460773398061206),(946,16980418780),(947,1135043459901522039),(948,35667554709024130031992854),(949,1117005969500332110),(950,819735405792378934),(951,100615582810248),(952,1135007169977966679),(953,1117010367546597430),(954,1121530462063755417),(955,9187573042176412975271),(956,999912927468404875),(957,999912929280393355),(958,842274846687830140),(959,66528238559257),(960,102266795712570),(961,594278322209793343362256019606),(962,8375353294700285845542),(963,16980418748),(964,103366643761291),(965,138550679928895),(966,999887088542490771),(967,999901932352118931),(968,1139547611231617208),(969,102816686686381),(970,16309330098),(971,139100771729562),(972,103366643826827),(973,8892389113698807398538),(974,117653717237785),(975,67103315912804819283296390),(976,102814740168794),(977,122060220686486),(978,113809789468814),(979,1818735),(980,1139547611231699122),(981,576511335677427744),(982,36876480672772091640733722),(983,1139547611231748312),(984,136351656714294),(985,132503769030816),(986,139104395567264),(987,117661167575174),(988,133047752777811),(989,80273610948654),(990,121508115734677),(991,113809252540462),(992,16644055142),(993,16309330130),(994,11275657350),(995,74962293218737005824180392),(996,16644964481),(997,102816619602090),(998,16711983288),(999,1085498366644265136),(1000,136353803870254),(1001,1071985917487980717),(1002,131955691233424),(1003,819741454247182390),(1004,35666521691354353029660697),(1005,837771247530205330),(1006,1116994424628682904),(1007,36876480528639309231087642),(1008,101167352135833),(1009,999917325313589401),(1010,846779546565034131),(1011,12416630951),(1012,100061598310439),(1013,4722911483303528169497),(1014,1103448436743397464),(1015,9298010295746184970396),(1016,6530642832140206948366),(1017,38689795687284129957011473),(1018,1094477525197996179),(1019,1135037413930401964),(1020,102816753819802),(1021,33249407921889691792883726),(1022,1053945129088532618),(1023,842258352066740240),(1024,6530642832140206915598),(1025,455615435328185125307208048783),(1026,977380085656101010),(1027,463045191184095245005942309000),(1028,977373487780929670),(1029,38690238445171796456489019),(1030,4722911483303528161305),(1031,36876185380734129878220847),(1032,9297996783847657062556),(1033,623994624443480996675914637468),(1034,9298244482926741102748),(1035,1116994970223206443),(1036,1121530463204548777),(1037,4722911482202137550904),(1038,8412710709141305884866),(1039,33249260347934903093248014),(1040,38690238463189493366611997),(1041,113810192121991),(1042,72846562344923268971364496),(1043,873799495061913738),(1044,9335137999664885547178),(1045,35667111987164711735410735),(1046,4722875441310759247904),(1047,134705007132828),(1048,35667554709024130099240998),(1049,1139544862318485724),(1050,1117027414004408500),(1051,33249260347934903160397838),(1052,1139531664621740211),(1053,5571448169104933314598),(1054,103366375375017),(1055,6235720152578331345032),(1056,38690238458686994794348569),(1057,8191322758109472145551),(1058,131955220422673),(1059,601702334265841999153923293240),(1060,1099011914909532372),(1061,8596759265629327523896),(1062,139104597278907),(1063,8744553898448700424272),(1064,376372462033626819477109145646),(1065,84122774093914),(1066,8191322758109539254415),(1067,130306960687260),(1068,4722929494952654798896),(1069,999917328870465671),(1070,8412710712439907877058),(1071,68916963067816319242608790),(1072,8191291231262544814215),(1073,9335174030111305834542),(1074,999917328870744214),(1075,74962293218737005824442568),(1076,508958440845213713),(1077,1139547609419415733),(1078,7379494858986439647366),(1079,76171514204273961640591561),(1080,35667370430758769427669039),(1081,70424282919606135317520431),(1082,36876591452328369479704631),(1083,9187577558973133029576),(1084,1121515066820534441),(1085,9335151511563212128460),(1086,6309281903255759478798),(1087,396360202146021393),(1088,12148146336),(1089,131953543348368),(1090,515043508537341656271177212038),(1091,999887088542425227),(1092,8117346603139205333132),(1093,1094477526070509718),(1094,103366643785867),(1095,1094477526070542490),(1096,102815948423322),(1097,12349448352),(1098,9039481125597648486460),(1099,3468397761807367012381),(1100,8855486595260711436432),(1101,133055471313042),(1102,1139547611231781084),(1103,963856087936098331),(1104,999912927468404881),(1105,1139544862318100653),(1106,133605831188693),(1107,1121530462063894697),(1108,136905573990569),(1109,1098999267974938670),(1110,563014831990071358),(1111,1094498968359362743),(1112,38690127778220902934364222),(1113,4612235522460495888446),(1114,576509136116908049),(1115,68915929865480813025755282),(1116,55313927673037985872723985),(1117,139104597278893),(1118,1085498367919587497),(1119,1139544312226742453),(1120,103366442328217),(1121,134702725243050),(1122,85767410409531),(1123,1094478076094898330),(1124,515043509127709532471063355532),(1125,4464467884845037723665),(1126,38690127764698557099524143),(1127,38690127778218153685532734),(1128,999883239983292558),(1129,9335174031210079281335),(1130,576529477887787088),(1131,1085496717980573866),(1132,4464621033075656900678),(1133,4722929499901061333083),(1134,4722929484506018873373),(1135,36876185524866912287866959),(1136,4722911470107777826841),(1137,4058707078016749674510),(1138,995365892702011472),(1139,133055739748498),(1140,136901815623856),(1141,37783396492986988576079901),(1142,67103352950441144154128578),(1143,139100570230937),(1144,549489738181656602),(1145,4722789871268302946333),(1146,4706014259679983407852216439144582),(1147,122056529330315),(1148,999912927468372113),(1149,102816686514329),(1150,4722929484506220658720),(1151,101166412464273),(1152,458091013175300982749267083404),(1153,139100570255517),(1154,84672462856331),(1155,999912927065718923),(1156,11879637126),(1157,941322697173598240),(1158,38690238445171796456726590),(1159,131957100626126),(1160,131402378166411),(1161,130307900334302),(1162,73450914385104509913620614),(1163,1121530463808585897),(1164,67102983740807103183405190),(1165,101167352135815),(1166,122056126611489),(1167,16175161566),(1168,999917878962176135),(1169,8781650092566125297799),(1170,941322697173598296),(1171,1949903),(1172,128104917180576),(1173,8191327234217752035463),(1174,819733754846781494),(1175,132503769120937),(1176,136905573990583),(1177,549489738181656650),(1178,101167352135848),(1179,4722929484506220593184),(1180,4722789871818058735641),(1181,999912927267078289),(1182,34760417766588171598618703),(1183,977351494192562256),(1184,38690127728674708889518135),(1185,38690127728669760617431095),(1186,1080992018976014503),(1187,36876185524866912287842330),(1188,8892402621749313249456),(1189,75264487735105522429788327),(1190,1121529911972389045),(1191,4722929499901060939805),(1192,4888650044064862661540323073261762),(1193,544999334170386520),(1194,76171477315282266889027794),(1195,101167352135857),(1196,128654404575387),(1197,14161469587),(1198,8929061901822569136274),(1199,1116992773347287094),(1200,423386199232012313),(1201,133605831123122),(1202,38689980141206372327481406),(1203,4501428942382848778266),(1204,38690127764705704931876926),(1205,76171514204269013099806900),(1206,76171219038350535755956428),(1207,8892402629447505019053),(1208,38690238445171797329166398),(1209,95118494507153),(1210,68915413338626302529478791),(1211,119311374639255),(1212,128654404575375),(1213,8634076128429630292122),(1214,38690127778218153081290807),(1215,98967590600750),(1216,76473708765686170228523181),(1217,134156727500883),(1218,837755303000883335),(1219,133603012305043),(1220,139104060407995),(1221,1121500223479734318),(1222,10737918001),(1223,16175055055),(1224,136901614207022),(1225,36875705900513246224801821),(1226,1121523863249158325),(1227,6936818039413848350844),(1228,1116992773280178230),(1229,38690090857708407898202174),(1230,38690127764709003466760254),(1231,999887088273989767),(1232,1134973634403524654),(1233,8855270421928841937040),(1234,1139545411738632373),(1235,725131222959390783),(1236,103366375219353),(1237,544757697290793403921059741836),(1238,8191322758105713991815),(1239,8781713157805590683853),(1240,47834057990190),(1241,3468402265406927274001),(1242,75264524651118265860980930),(1243,9187505488733838868674),(1244,63775338472162517446254671),(1245,833265998165647414),(1246,9187505488733100589209),(1247,7449731118),(1248,118761685926041),(1249,9335079443521531822237),(1250,1949911),(1251,131957033337009),(1252,4888650045576278222003587914416304),(1253,8929224049554385174726),(1254,7785075489943191248922),(1255,7785224124124191490139),(1256,132503768924305),(1257,8929061902373466046630),(1258,136901010129049),(1259,8929061901821495361679),(1260,1085498367919333552),(1261,576508586428203033),(1262,1139544311555875029),(1263,1139544311555596466),(1264,1139544311555612853),(1265,4353827965996720570390),(1266,4722875441310490812448),(1267,139100771664026),(1268,544997684231462937),(1269,9335147005764091478195),(1270,1139544311555645621),(1271,76171514204260216671240372),(1272,136904768684185),(1273,1139547610493149365),(1274,1139539913106481325),(1275,1139547609687875765),(1276,73146948904729977818603690),(1277,8929070911221921120426),(1278,5132056293491953151427970235547828),(1279,819738155175059510),(1280,1121529912375042229),(1281,1135041812513849533),(1282,1139539913106366621),(1283,1121523865061089449),(1284,837769594638655542),(1285,102816485294234),(1286,819754099772031030),(1287,36876296268389996135145519),(1288,8781708649256550088842),(1289,9335174029560946294997),(1290,8966176069101918019757),(1291,1121528814004134022),(1292,549489187821428762),(1293,1139544861915447469),(1294,4722875441310758838289),(1295,71939277558301698439864459),(1296,4722929499351238279228),(1297,139100905865262),(1298,121509726724252),(1299,139100771729578),(1300,1695855),(1301,103366442328209),(1302,136901815623840),(1303,133605831155925),(1304,100063142338614),(1305,119311374639250),(1306,1925327),(1307,100063007858742),(1308,113261912383542),(1309,12214722614),(1310,73751411791970360027955229),(1311,1094478076094881962),(1312,842273196279382070),(1313,8781708649256818393226),(1314,96768365953177),(1315,92919471218833),(1316,103366241026201),(1317,99516541018265),(1318,1094478076094660755),(1319,101167217770653),(1320,851280396406726710),(1321,1121529913046163637),(1322,626472622097820655264481108122),(1323,6161707950666083065870),(1324,1103514961828012178),(1325,873796744135172234),(1326,941365585442832528),(1327,73148203409443723760812178),(1328,873796744135131270),(1329,8966135548799832473746),(1330,1139544860371943580),(1331,128107467563142),(1332,8191322758109472145542),(1333,119311374540934),(1334,118207634554970),(1335,8191322759758806696071),(1336,999917325514915987),(1337,5608490317826732245016),(1338,999887088743727243),(1339,616567892894579963586707783879),(1340,9335174031210683580598),(1341,1071985919098724522),(1342,117659958960218),(1343,1135039053801447479),(1344,507950),(1345,139100771164253),(1346,1135039055009611808),(1347,508958440845598752),(1348,8412553066109837049914),(1349,8412526040113757700186),(1350,12214329403),(1351,414381198463721498),(1352,100061799694365),(1353,4501523518525920698394),(1354,12617908377),(1355,6973711533060167893055),(1356,9335169527061367193780),(1357,133606032556246),(1358,4523442863593091300092845504020626),(1359,9298276039463032791218),(1360,76171219038350535755694252),(1361,302092130261712345671345496106),(1362,824250001677009043),(1363,4722789871817454780433),(1364,102816753819818),(1365,999883239983292551),(1366,76473487157030168680571050),(1367,121510397894802),(1368,1139544861848199306),(1369,9335106460720444039306),(1370,6241501213),(1371,450653699577397649488442998798),(1372,138548934844507),(1373,58639654561363699512197254),(1374,508955140632608785),(1375,85772107890721),(1376,702606626074771482),(1377,2765586444309592328421962810330833337262268448),(1378,116008946229307),(1379,414381199000592410),(1380,1116978479696125980),(1381,136349643128921),(1382,8634004053785443680282),(1383,292673577661526360646753082831165150683168),(1384,8854982147564103909401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130404c83230741 0xfe4037849d0f3e 0x111c33c4ad3818e 0x340db846d0cfe) (w 0x1cc33a803f008e 0x19f4318868115a6 0x31c1fc87110812 0x1a142e1867b00c2)) (q (w 0x2b0c1d18acf0bc6 0x8b414c8143052a 0x4bc09e82310452 0x88c10a8731024e) (w 0x85606383f9081e 0x19d433f8063088d 0x162c4c786790936 0x170c31886810c76))) (q (q (w 0x178c1fc82230286 0x2b0e33e8685081e 0x2b1427488b50c81 0x194c2ef85bf0766) (w 0x2b0c09e8143051a 0x31c2078571025e 0x2b4432548b5842a 0x1a02562c6530bbe)) (q (w 0xaf44ba4acf8c62 0x12824bac40f078e 0x6940d781c908b6 0xae415e82fd000e) (w 0x3e44ba858b078e 0x210c1cf84d306be 0x208c0958127004a 0x103c110895d116a)))) (q (q (q (w 0x8a4002800307f2 0x22d60638215045a 0xd5c561813d1189 0x22d4011885b0256) (w 0x85610a80c707f2 0xe7c01683b90079 0x23162688a76916b 0x197210ac2310429)) (q (w 0x18024bac669156e 0xe8c43f4a7787ae 0xecc38c4ab78736 0x2b4623484bc9587) (w 0x2b4e33386310cd5 0x29c256ac2151519 0xd945344ad781da 0x85456a878095b3))) (q (q (w 0xfe407a8a70842b 0x216c0158a5e8f03 0x198416d866894e3 0x1b2216dc65d0bfe) (w 0x25d433048cb9196 0x2b56063879e92eb 0x2b6e11c823f000d 0xe7c01682eb0079)) (q (w 0x194034879e807b 0x210a56ec0c707f2 0x297e038802514be 0x162a56fc0f70f3e) (w 0xa3c4c84ae188a2 0x8fc11c8231141a 0x45401e81529323 0xc0c32c825b01ee))))) (q (q (q (q (w 0x8c41fc87e7032e 0x25d201ec2950286 0x1f9c45a4ae380c6 0xfe407a811502b6) (w 0xe3c1c681430462 0x3dc10a8991055a 0x111c32648b5842a 0xa3c2df86450c82)) (q (w 0xab40a8807112ea 0x97c158804700c2 0xe3401e88b5025a 0x8c410a83f9071e) (w 0xab414a81431322 0x22d6012812c807b 0xac40a880c5073e 0xfe412f8197032a))) (q (q (w 0x2b8c32e42b1855a 0x2b344bac28f0b82 0x3a44c88231032e 0x2b3414782da95c7) (w 0x96c46281f085b7 0xb4457182db123e 0x3d41cf815b059e 0xac4074811301ee)) (q (w 0x8c410a83f9007a 0x50c4c881670472 0x97201ec2ad052a 0x29843d242b183e2) (w 0x1e9615482d1064e 0x22d2462ca611231 0x1e9446288b5818a 0x13523d2c3f90552)))) (q (q (q (w 0x31429581f102aa 0x1e941d08397017e 0x162c12f825d032a 0xfe445a47a587f2) (w 0x8c43d28214916b 0xa540a189910472 0x2adc32e47a5807a 0x158c029828f0b82)) (q (w 0x13a416d891f08e6 0xe6c0ad852b136e 0x44c07b80f50f46 0xa5401e87a501d2) (w 0xfe42c2812f0286 0x26440b38231042a 0x134c02184a0807b 0x14ac1b4858b04b6))) (q (q (w 0x941d0839f06e2 0xfe406288230256 0xa3c3dd42db8f02 0x97c07b82db1482) (w 0x147c3c082a1034a 0x8544c8826d0462 0xb6c09e803c85b7 0xafc1b484a6807b)) (q (w 0x232c2e542db8572 0x1e7a239c69f0bd6 0x103c3ee80c7111a 0xa5401e821507f2) (w 0xac63fc82b0894f 0x1e96322828f0cc1 0x11c1cd888f06d1 0xaf41618731078e)))))) (q (q (q (q (q (w 0x8a43cf800d01ee 0x22361fc80c7045a 0x1934029844703e9 0xdb20fac5850b7e) (w 0x1942326c28f1332 0x177c32a86531082 0x103c111857f0ae2 0x1eec147876c9083)) (q (w 0x16142b8864c911f 0x194c55a88e08c9b 0x4b432685df0bfa 0x3dc12f80470b16) (w 0x15c4253888d111e 0x8541fc840f0b0a 0xa5409e812f007a 0x1784569866e894f))) (q (q (w 0x127c5688ac5051e 0x1f74122819f0316 0x1fe412f825d03ca 0x1936005840f0446) (w 0x19c4446c3db11c1 0xa3c2f085ff0cde 0x4bc20785850ae2 0x1f9607a87e49197)) (q (w 0x29343f288cb1081 0x2fc09680730c9a 0xfe4253800b01ea 0xa6409e803d042a) (w 0x194a253c2950286 0x177c2fe8655111a 0xf420785850ae2 0x1052326c13d025e)))) (q (q (q (w 0x96c54f87e588a2 0x1b2a420c1e70b16 0x246655c860907b6 0x3a448c88f108e5) (w 0xda41b8839f116a 0x50c097840f0af2 0x232c0628841000a 0xfe401e813d0c9a)) (q (w 0xd5c10a8295094e 0x266648c840288e7 0x15c423989210746 0x129c09e812f0b0a) (w 0x138c2ea447387f2 0x15c42914a418bb2 0xecc21d4ab58afe 0x13a453783688877))) (q (q (w 0x1934465884108e6 0x4f401e821507f2 0x129c0628005052a 0xf1c1bc856488e7) (w 0xe8444582dd106a 0x2622326c85b1242 0x96c1f180070352 0xf1c0f382b9057a)) (q (w 0x216e002837106d2 0x88447385bd0ac9 0x216c1cf802b1116 0xfe411682290c9a) (w 0xdb2326c0c5000a 0x16142b8828f12be 0x97c52a819e86db 0x216e1ab8ac101d2))))) (q (q (q (q (w 0x2484189837907c5 0x138442d85630aca 0x177c32983b3156a 0x162c32687dd06da) (w 0xf41fc840f0446 0x129c0018295027a 0x158a239c21508e6 0x75410184a7895e)) (q (w 0xda444587dd048a 0x8c1d0839f06e2 0x3140958069004a 0x19360c1878107f2) (w 0x216e1fc8ad5111d 0x3dc094804704bd 0x67c48f81d49197 0x162a490c183034a))) (q (q (w 0xa84465885b0c9a 0xf41fc840f04e2 0x193610a84730f02 0xe841cf88411135) (w 0xf42078aa90b46 0x4ac012864d0f02 0x85423983f9018a 0x210449082a09083)) (q (w 0x31409580690006 0x1052420c47307f2 0xa3c1d8489b8936 0xda426b889b00a6) (w 0x8841d183710e66 0x15c42c583a1073e 0x19421d8c2230b0a 0x17f432a865311d6)))) (q (q (q (w 0x210412983b08e67 0x4ac09380250046 0x1e0401e83f9018a 0xec6326821508e6) (w 0x1614029849b03e9 0x19aa0fac7a50b16 0x15e44ba806b0936 0x19c43d285ff07b2)) (q (w 0x7d4147861f051e 0x9bc032806f00c2 0x31c2c581291196 0x1e0442d80f7024e) (w 0xec4326803d07f2 0x100a01ec21508e6 0xa3c336406b957e 0xd5c1ad84dd0ca2))) (q (q (w 0x19ac147864e83eb 0x197c1478642842b 0xd6c26c86508763 0x11ce3d283b106ae) (w 0x2b1c1e883d91155 0x11ce3d285fd08e6 0xccc333807d0cb9 0x2b1c0fa845108a6)) (q (w 0x17fc33783ad147a 0x67c239828f0bc2 0x29c1d885850afe 0x47407880e90afa) (w 0x23c06480290f4a 0x80c11c87f904b6 0xf4207816503ee 0x4a452d825880fb))))))) (q (q (q (q (q (q (w 0x4a452d825c83eb 0x25fc28f805284b3 0x11ce2c282a10306 0x9144bf84eb068d) (w 0x103c23982a10306 0x60c0d2897e88e7 0x11cc0f8825b0542 0xf42be8259011e)) (q (w 0x11ce31f840f00fa 0x21a2326c4eb0ac5 0xc72420c5850756 0xb2c19d885b80c6) (w 0x852455c5850b06 0x3c42ff81311082 0x71c2e081f5051e 0x60c506851f034a))) (q (q (w 0xa3c32d85e10542 0x15f41d8807d08e6 0x2a7203ec03d081e 0x97c0c18091034a) (w 0x47c150825d0ff2 0xeac46e407d80fa 0x17842ff8671023f 0x7d620785850ae2)) (q (w 0x177c2fe811f0ca9 0x6a432681f5051e 0x103c2c285711322 0x26c4320411f84be) (w 0x22f422783330712 0x15fc56287d10936 0x7d60c5840f0446 0xccc1c482cb0cb9)))) (q (q (q (w 0x18c433588bd089e 0x178433787730cce 0x62c0fa828f06da 0x47c3ee8245033e) (w 0x24406482b10052 0x88c2bf825d04be 0x1fe409780a70762 0x464089840f0afa)) (q (w 0xf403e813d0236 0x47e2c284e680fb 0xa3c2ef83ab025e 0x7d601e83b1081e) (w 0x7d4158c3d70f49 0x7d609e828f0bfa 0x4f42ff82b10805 0x17841d58571025e))) (q (q (w 0xf41d8858503ea 0x24e42ff41f5881e 0x9140c182a104de 0x17841d585850ae2) (w 0xac601e83b1081e 0xdb615081a504bd 0x11ce11f8991096a 0x60c15084630561)) (q (w 0x103c3fc8473048a 0x4cc47942b18cc2 0xeac15880f10bfe 0x16142b885e10cc2) (w 0xac601e83b1081e 0x16142b883ab00d5 0xf41d8840f0bbe 0xf5c158828f01e2))))) (q (q (q (q (w 0xa3c07887a50bfa 0x22f4029406b8562 0x25ec26e8451089a 0x1ccc40d87f509c2) (w 0x25fc04983ad0316 0x9ac0648a610ca6 0x262c137827104da 0x15f403e802104c6)) (q (w 0x16142b881270252 0x18fc01e83b10446 0x103c158828f0bbe 0x15fc4f1406b80d6) (w 0xa3c2ef83ab0152 0x1ac1fd8641081e 0xac4147803d0762 0x1ae158828f0c8a))) (q (q (w 0x1d0203ec8cb04b1 0x9ac54b42598242 0x73412c80728563 0x1f44bd82a30562) (w 0x4c530812100d6 0x7341584121911e 0xfec151829f00e6 0x4860358121024e)) (q (w 0x17044ff813310d1 0x14c14785ff0bc2 0xac40e781cd042a 0xa7c055826f04e2) (w 0x1ac2c281230546 0x1eaa090c88f0242 0x17fc2e0892d026a 0x73c10a8053051e)))) (q (q (q (w 0x9bc13882b11572 0xfe4151829f0762 0x15c4091812700d2 0x9663d2806b0b0a) (w 0x199c2e088ab0cb9 0x73410a8053051e 0xa7c13882b1039e 0xec409483fb0546)) (q (w 0x161412c80c50042 0xd043d5425980d6 0xa3c2ff85c1026a 0xfe402983b11572) (w 0x9bc231c5850ae2 0x1012239c21504e2 0x15c43a485e10262 0xcec2ff83d90b0a))) (q (q (w 0x199c45582150f4a 0x9bc31c85c10cba 0x11cc094806f042a 0x1e2c15881cf039a) (w 0x1e9403582a304e2 0x73c53f82590242 0x9c403585850546 0x486035829f0562)) (q (w 0xec212cc4630429 0x18741ab80011086 0x197417882f50cc6 0x2a3c2c28579079a) (w 0xb2433340018256 0xf6419d8001063a 0x160c2ff85c10cba 0x4ac03082150b0a)))))) (q (q (q (q (q (w 0x1e942c2882314fe 0x1702000c78b002e 0xa3c2e0401780c6 0x161402942c98b7e) (w 0x31442083b085e3 0x48407b80f5111e 0x3a400082c9042a 0x3d444781cd04b2)) (q (w 0x3c415881cf01ee 0x1e94138806b0546 0x17fc16481310242 0x73c0e682f1051e) (w 0x9c4158806b0546 0xa3c2f0812101e2 0x96400080b105e2 0x1ac15181cf039a))) (q (q (w 0x3d444780f101d2 0x48413887a501ee 0x201406f40018562 0x486058803101ca) (w 0x60358001053d 0x11fa035c26b053d 0x61406f41318626 0xac61a0893684b3)) (q (w 0x260a08fc3d1023d 0x2a41c442f189c2 0x16142b888e085eb 0x11ce11f82a288c7) (w 0x136226ec40b087d 0x1592273ca4d012e 0x2232098c5630262 0xf8a30ec5850ae2)))) (q (q (q (w 0xdfc4e1863f861a 0x14cc17489448cc7 0xaec4a547338a62 0x1406399850106f6) (w 0x104a3b9c48d0955 0xd4070478b899e 0x2016138829c8feb 0x206e23489a51065)) (q (w 0x198e2b186630acd 0x130a419c54d1325 0x9d42b144398872 0x8fc402484189f2) (w 0x22ae2348562911f 0xb4a1a7c34f0589 0x23ae1b489cb000a 0x161a479c9b71465))) (q (q (w 0xf442b34921891a 0xcac2c4832c925b 0xcb624e84c08657 0x1bd249bc23101e5) (w 0x86a49cc5910b2a 0x103c07149458462 0x257e11885369297 0x17da4bac14f104d)) (q (w 0x17a24bdc3a90756 0x8b415149838766 0x2f455283a49317 0x264e04c81f29323) (w 0x1aea4d2c1fd09a2 0x20ca4bdc97b1306 0x45c2c5483387ae 0x26c617986e89307))))) (q (q (q (q (w 0x278e2f383ab0d39 0x27fe1cd89a50439 0x23b251ec79f0e95 0x17c252ac39705be) (w 0xeac2fa4a5b8756 0x31c1fc89fe94ff 0x194c321868f1262 0x2a342ef83b30756)) (q (w 0x1a3e14682470746 0x6ac102818512fd 0x252c072829f0546 0xe8c31c81410166) (w 0x1a3c145828d081e 0x14c41bd89c88517 0x28f2347c5371542 0x31c39880f701ea))) (q (q (w 0x27262188aa09297 0xb7e1cb82df0a6d 0x17444ffc8690dc5 0x2a3e1658388947b) (w 0x2a5e1d1853712f5 0xb0c20d83c50a5d 0x1d2254ec2bd083e 0xa7a3a4c65f07f2)) (q (w 0x2ade1208aa584de 0x2b060e781c91419 0x2b1633583370cb9 0x1dca4b3c54d12cd) (w 0x7345064ac78b2e 0x124c2c34acd838e 0x1cae249872a95a7 0x2b5605580b10ed9)))) (q (q (q (w 0x2b8e15c82bf0789 0x239a4bbc38f12ed 0x107424048e7812e 0x26fe24c89be8903) (w 0x1cc22b7c0c70add 0x8bc4dd473187f2 0x292e0a38a4a9377 0x8d2572c14b148d)) (q (w 0xab440e42358556 0x2ade0a38ab6903b 0x24ea56ac0b315a9 0x163c42c493b87f6) (w 0xf4e1fb83d290b3 0x29ba45bc011116d 0x16345104a6f87ee 0x2b9e1f880da9443))) (q (q (w 0x2b42555c0b11555 0xfcc49e4ad18936 0x1c561fb8714927b 0x14a437c2bd10dd) (w 0x1cc43ad4053849e 0x23ce15688f28eb7 0x2602416c5971059 0x152c507498182ca)) (q (w 0xb7e1dc82de941f 0x255238dc0090e35 0xfb431949558f86 0x284e1618a128c67) (w 0x1cca0bcc3f902f1 0x58409047338f9a 0x27260af89c88243 0x22c2442c0031109)))))))) (q (q (q (q (q (q (q (w 0x165c4ce48b18b1a 0x253e2c8894e933b 0x1292574c595080d 0x164c23244a58b02) (w 0x16061f5840288cb 0x115422b804f05f9 0xf4e24e83d295d7 0x258245bc16b116d)) (q (w 0xfc41c2496187da 0xb661fb82d8870b 0x139a1f8c3ef1059 0x124c50744e783d6) (w 0x283e1f78a86905b 0x252a090c0050241 0x50c442494b87f2 0x22c629d88b0910b))) (q (q (w 0x25921f7c3ef1339 0x15b4252496587e6 0x536156814c894b 0x216a4cec1a908fd) (w 0x216e1f682cb0672 0xbfa543c2030539 0x19ec5444aed809a 0x258c28184d69513)) (q (w 0x26b601089ac95df 0x2882244c48911b1 0x3ac54948d987b2 0x2a4a578c3d71527) (w 0xc4c24a938af2 0xa72579c12d130b 0x6cc4bf4af58fba 0xce42df4af7897e)))) (q (q (q (w 0x6c40d984c3031a 0x2bdc24e897f0c82 0xa84440840f045a 0xcd4546828d0546) (w 0x2be61fd898e95ef 0x50c2df83390c82 0xa7257bc28d15ee 0x176257dc22904fa)) (q (w 0x181257ec6ad0672 0xa7257fc5bb0672 0x2f40ee4b018452 0x16142b883fe83bb) (w 0x2c160fc821c9607 0xb04583c41d15d5 0x2c2e08d82a29613 0x2c36116822912fd))) (q (q (w 0x269a587c09503e5 0x269e57b828b0b0a 0xa8c2078abf080d 0x2bdc14585850ae2) (w 0x2c324d3c9a7051a 0x4f415182a104fe 0x269e546828d134e 0x2bde0f980050f89)) (q (w 0x2c4620d841d0979 0x2c4e35682cb0dc1 0xe9258ac021043d 0x46c10f4b1781da) (w 0x2c6e04b84de9633 0x4b410e81fd161d 0x19141eb8a92961f 0xa342fe86510c86))))) (q (q (q (q (w 0x1bee37d85de9527 0x54258ec13710fd 0x1cdc2ce4b1f817a 0x2a3a590c5fb0b56) (w 0x7740084b238afe 0x2f40d183a483bb 0x2c961eb85ca8347 0x49a593c8a51091)) (q (w 0x269c0294b298166 0x2c32595c28d0a9e 0x2cb615182a10502 0x2cb40a081430df5) (w 0xa2c2c28b2b0caa 0xa344d3864f151a 0x1154027819a8df7 0x4f448149a788ae))) (q (q (w 0x2c0e1458b029207 0x288c595cb0d053d 0x14c0a181cd038e 0x128c1a085bf1447) (w 0x5ec45c821e965b 0xa2c2c28b0d03aa 0x16fc54686fb0946 0x24b402948b9851a)) (q (w 0x288c45c81ab035e 0x1bec5468b2d1606 0x274a45cc4a3051a 0x4f4527492d82f6) (w 0x293e0fc88109447 0x25fc511873d053e 0x1bec0e48b0d039e 0x1cf61468247151a)))) (q (q (q (w 0x7f410e80c302e9 0x2c342c584af0ac6 0x2a340e481cf12fe 0xa3439e86fb052e) (w 0x5d446e865482eb 0x4d414585850ae2 0x73c4bf8a230bfa 0x16fc54681c9161a)) (q (w 0x5d614686fb03a6 0xfe410e81df1525 0x288c39e81750236 0x7240e78b0d12fe) (w 0x5d614686fb151a 0xa340ba88b90c9d 0x115c53d848282eb 0x3400885fa8517))) (q (q (w 0x1e8a146c6d5000e 0x243a5856f07f2 0x1bee16383888907 0xe6a39ec3b31569) (w 0x72449b48b986ea 0x2a36047825c926f 0x1f2c549c95904b9 0x26223e5c26b02ca)) (q (w 0x73c41e4ab588d2 0x12fc278863e907b 0x2cb60f38a9e9607 0x2bba597c4770acd) (w 0x13f44514b31882a 0x6a412d4b3388ee 0x72c0bd83ae966b 0x1b4c27186d68397)))))) (q (q (q (q (q (w 0x138c18f4b378daa 0x3400885fb0ea6 0x6da59bcb37000e 0x55202ec47d00ba) (w 0x1064003800d0022 0x11f60ed88b6836f 0x5ac0068011029d 0x132e20684ca9673)) (q (w 0xcf621b82e50679 0x287259dc3db07e1 0x116a50ec5850ae2 0x73423e4b3d8826) (w 0x9c10e4b3f838e 0x8725a0c1e7075e 0x9c0b88b4388fa 0x2d1e4bd8402968b))) (q (q (w 0xe843d182dd10b9 0x16c44c0485d8736 0x13fa5a4c26d032e 0x7460988a9903a2) (w 0x2d2e27b83790a65 0x14da58ac0231629 0x2a625a6c2e505c6 0x8725a7c1d1035e)) (q (w 0xbc42aa40c18182 0x25ac4af42f1879a 0x100a5a9c43116a3 0x14fc2aa4b558752) (w 0x14c425c853696af 0x1f6611287d896b3 0x2d6e1158233036d 0x178a5aec27504b9)))) (q (q (q (w 0x29ca5afc1750002 0x1772539c383018a 0x17725b0c0bd0186 0x1c2f6800d0022) (w 0x1c3014b638bda 0x2d963678011001a 0x2d9e008800702a1 0x8b45b4c1b715dd)) (q (w 0x1c3124b6b8462 0x2db63508011001a 0x2dbe351816f0cb9 0x12f2126c1750499) (w 0x21c25b8c5310ab6 0x21c6249840d0a2a 0x2dce2b184b70a61 0x2dd624b84930db1))) (q (q (w 0x2dde01981750c75 0x33c5bcc0c70789 0x5d43954b7b82fa 0x2dce5b9829c8e57) (w 0x2b02416c40d1059 0x131c2ce4b7d8436 0x53c5be851103b2 0x18840e4854302d6)) (q (w 0x5444148b6504b6 0x440068007063e 0x13e40db88b702d6 0x2dcc270841f09d6) (w 0x2dce14e81c9125e 0x1c5b689b30029 0xe8c1278011001a 0x14dc1e8812f09f2))))) (q (q (q (q (w 0x159c2bb829f0a62 0x2dcc259849d095e 0x24bc14e81d30392 0x203c5b2492f8a32) (w 0x151c0ba849b12fe 0x5d440749b383b2 0x2d944bf81d90a8e 0x2a2413189b31052)) (q (w 0x1ea418f815104e2 0x3400381b7116e 0x5ac28c85770022 0x26ce497827d0502) (w 0x53c4d9821b1419 0x3445b8011000e 0xa040b585190aee 0x5da4d9c92f04fa))) (q (q (w 0xdc05f818f161e 0x1cc0a08005078a 0x16245a682c5069a 0x13dc45e84c306de) (w 0x14c429b855b09d6 0x9c400280130016 0x24bc218847302c6 0x14c201bc9b3039e)) (q (w 0x12745b8418f89d6 0x26cc0e7892f0862 0x180444b8678961f 0x4645344b71849e) (w 0xe82028c00300a2 0x1440ac80c5116a 0xc534405186d2 0x195a45ac36901f2)))) (q (q (q (w 0x1f7a5b9c175051e 0x44c45a47df8a8e 0xf1415a831100a2 0x297429b819d06a6) (w 0x22f42618589169a 0x2c3c298855b09ee 0xa0c14082710282 0x73c497847315a2)) (q (w 0x26cc218818f006e 0x2d341a682c480a3 0x24bc2ad84f70986 0x26cc21881cf02c6) (w 0xc4648b89b2833b 0x16dc29b83a3112d 0x2400783350c52 0xc442ad819d0986))) (q (q (w 0x4bc141824f00a2 0xdc0e7892f08e6 0x218c01bc9b30862 0x20b45138a8880a3) (w 0x16840a880510b3a 0x440038b650f52 0x6dc0b5800d116e 0x107422f846908ee)) (q (w 0x14601b823f0472 0xa3c28a816f1061 0xc4624d8828833b 0xc7c513819d1511) (w 0x54c0a8859d0f52 0x6dc1188a0d0446 0xdc11c823f02d6 0x1ea40ce831e9053))))))) (q (q (q (q (q (q (w 0x88c12388638e72 0x8fc0db8231141a 0x158a44bc0370472 0x225c33d88b584e2) (w 0x20a4003841f0d9a 0x14401b823f0472 0x22d44318a889053 0x20a4006841f0d9a)) (q (w 0x8c450680510446 0xdc11c823f036e 0xb0414185609053 0x20a4008841f0586) (w 0xdc11c823f00a2 0x19340ce86d28ac3 0x1b3445a8a890ac2 0x88c4148011083e))) (q (q (w 0x8fc11c8a0d00a2 0x8e44bf80370462 0x2b9a2b0c037047e 0xf8a414c0a90756) (w 0x150c33f4863827a 0x145436e48978a8e 0x130c1868862922f 0x14a427b81c90542)) (q (w 0x158414080370ac6 0x1444107486380a2 0x218c2b3492f83b2 0x14602885610502) (w 0x23822b0c5950b0d 0x218e12785e30b2a 0x184c307882d0c19 0x16dc09a801491c3)))) (q (q (q (w 0x3400880071367 0x4d409985b8961f 0x5d4288883096fb 0x2dfe0ba81ba9063) (w 0xffa5c0c00d0029 0x18c18d4b83849e 0x44003859c8637 0xa7a5c2c6cd001a)) (q (w 0x4418f4b8784fa 0x19d419c8b70863f 0x2dc630085c3026a 0xcb25c4c24f0b0d) (w 0x50c1504b8b8696 0x92e0ba824a971b 0x1f625c7c1910371 0x2e40a84b9182de))) (q (q (w 0x46c14f4b93815e 0x21d61ad8874972b 0x2e5e20f841b0a5d 0x2e6624c84930d49) (w 0xabc15682b712a9 0x2e6e0f384d892ab 0xc725cec1c70541 0xf3a18ec2cb092a)) (q (w 0x25ec20343cf8a9a 0x4a4077874a973f 0x1f603e81269743 0x3b43c64ba381e2) (w 0x2e9e28a86b2974b 0x221a5d4c53f0d5d 0x4f403e488781de 0x202a5d5c26f01e2))))) (q (q (q (q (w 0x5d42c3480b82ea 0x11ac17b8458975b 0x2ebe0ba8b8885ef 0x48a5d8c8ad0d5d) (w 0xd9a5d9c0ab01da 0x92a5dac4df12c6 0x9fc3134bb781d2 0x8e42994bb984f6)) (q (w 0x25ec2914bbb89de 0xac62c782b0977b 0x2efe0ba858f1711 0x4225e0c2650495) (w 0x15343574bc3835a 0x37c00e8808978b 0x2f1e0ff820501c6 0xf8a5e4cba70cbd))) (q (q (w 0x5d43864bcb86e6 0x2f3e2a38bac979b 0x1f7a5e8c24f1799 0x152c35a47df82ea) (w 0x2f56275856497a7 0x15925ebc1d90495 0x5045224bd98406 0x2f6e1e88b46948b)) (q (w 0x189a5eec54d07dd 0x125c3594bdf8502 0x1f3c18982c497c3 0x6342614be3897e) (w 0x2f9e0ba824897cb 0x74c5c54be983b2 0x202e2c8880a9717 0x190c0ba8be10b0d)))) (q (q (q (w 0x164412786770a82 0x2e9e32f8ba70d7a 0x2f7a569c17515a5 0x165c2c34bdf84fa) (w 0x2fae212818e97c3 0x2fb60ba85610d75 0x1ada5f7c09903d9 0x125c5f6805117c2)) (q (w 0x197c33b81750a2a 0x2e9e1278ba70c86 0x1aca5f6c4f10ac9 0x240c3034ba7974e) (w 0x19dc5e28ba697e3 0x2f1624d84be974f 0xde45f14bf388d2 0x2fd6131824a97c7))) (q (q (w 0x4b25fbc2f3079d 0x6bc22c4bb7976e 0x11e44da4bf9834a 0xd3a23cc4bf0982) (w 0x7f4280434d869a 0x7fc2b1434f8e66 0x2f6c2b249b58406 0x2fee28286b897b7)) (q (w 0x271a5fec1750509 0x271e3c8818f05d2 0x63c5ea82e91385 0xba42994bff8f22) (w 0x27ce4f984f9086e 0x4c21d3c3a70acd 0x10ac3b94c0189f2 0x30161e883f09807)))))) (q (q (q (q (q (w 0x301e0fc81ff0435 0x30260de816d13a5 0x862605c0d30101 0x2f1e0fc8161178e) (w 0x189a347c68f0979 0x8a41168bb9173a 0x7345dc4c0d974e 0x3036606829f0546)) (q (w 0x2e72607c2311269 0x8a4116862717be 0x7345ef4c11974e 0x2f7e608829f0546) (w 0x304629e853f0d85 0xea435583390f55 0x14ec3634c138806 0x142428786f0982b))) (q (q (w 0x30663168628982f 0x44003800d1575 0x306e23e8abb82d6 0x1b7260ec1a904bd) (w 0x2d5a60fc5130a1e 0x14fc60a4b5787aa 0x14f429d86e4982b 0x1bfe16586fe9843)) (q (w 0x1a8a611c4310d1d 0x309e24c8c25892e 0x2ae655c83db0c11 0x14ca614c9190809) (w 0x1b2a2cdc3a30b36 0x175a615c6f30a8a 0x304e60984030752 0x30b624884870d4d)))) (q (q (q (w 0x30be30a8aff0e59 0xf6c37a8afd0e59 0x308a396cc13185e 0xcdc2e94c13839e) (w 0x2242422c8450b8e 0x30aa611c0f3034a 0xf6c50e4c15982a 0x145c28986669857)) (q (w 0x161c4668c24985f 0x309619c869e919b 0x30c6201840707aa 0x14c41bc82e90789) (w 0xf1429b4c338a66 0x30de0cb88d6986b 0x30e60198b990b0d 0x2d9e0b5800d16cd))) (q (q (w 0x14ca61dc41d0ac5 0x212211dc4f90476 0x215c3264c3d89d6 0x22a40db485797aa) (w 0x1b9261fc4eb0f52 0x20da620c5450a92 0xf5c2c04837892e 0x2cd613b8b348b03)) (q (w 0x27e2621c061037d 0x96a4fcc1650352 0x1b4c18f4a939526 0x307613b8c1c988b) (w 0x1a92623c845080d 0x2cba624c69f0a92 0x12343534b2f84ee 0x307454c4c4b8932))))) (q (q (q (q (w 0x1e1c12e88b703ce 0xb0c1f18764983b 0x9dc60e4c4d8582 0xf543624c4f82be) (w 0xf542e54c518dde 0xc341a94c538bb2 0xe7262ac9d9097e 0x102c439439d85a6)) (q (w 0x315e287861290e7 0x1b2a62cc0eb0495 0x1c742c34c5b8a82 0x317e284870c98bb) (w 0x30fa630c8dd0c01 0x142c30a4c3f916e 0x2cd45b34c638bfe 0x27e445b4b3584b6))) (q (q (w 0x2a4a4fcc787166a 0xefc42b4b3583c2 0x150c36348578f22 0x24d2632cc410d86) (w 0xdf40464c6788fa 0x2d72046c0e501be 0x2e021bec00d08fa 0x22da5aec0070022)) (q (w 0x740464b8183fa 0x7605b891b043e 0x2364ec8a5d097d 0x11ea05bc8b71269) (w 0x274a23dc28707be 0x14dc3c88a5d8302 0x5fe0bf821e98d3 0x1b9a62dc54d18b5)))) (q (q (q (w 0xc1694c6b902e 0x31be13b8a1498db 0xa1e23882870c99 0x542638c3a315cd) (w 0x31ce12d87991236 0x1b0263ac3fb0d3d 0xc743704c77863a 0x290e2c48a4298f3)) (q (w 0x2fee60b8bfb0d75 0x3d460bc4151769 0x2f2263dc1e704ba 0x30bc32f4bc98a2e) (w 0x15243744bc99792 0x382608cc110d96 0x1b12617c3790702 0x198263ec6e30a92))) (q (q (w 0x145c37f44e589ca 0x1bbc29f86c48dff 0x340db8a4298ff 0x1af2640c3fb16ce) (w 0xf5c1f847718ee2 0x1c00885b69907 0x315c3034c85801a 0x1c00885aa98af)) (q (w 0x3bc3014c87801a 0x12f40d98aa09913 0x115c0d389a69917 0x26439c4c8d8b12) (w 0x135a647c4d509ae 0x1e6a648c4d517de 0x1e6e157800f0556 0x96a649c4eb0e65))))))))) (q (q (q (q (q (q (q (q (w 0x143c26549eb93d6 0x5fe0bf80e48997 0x114e229844b13d5 0xfba4f5c4ef0a61) (w 0x50414f4c958a12 0x32661f18566992f 0x61c64dc1a516cd 0x14442868666993b)) (q (w 0x327c48b866c993f 0x2d9261ccc39122f 0x1b92650ca890a96 0x225e44b86830a96) (w 0x22da651cc651871 0x9c43c381d1039e 0x1ae42a186b4994b 0xd762b4835c994f))) (q (q (w 0x165c0c9840d0d4e 0x32a62cb86810d8a 0x32a4655c271192d 0x14437586db0dc6) (w 0x1aaa654c5971732 0x1b24206859506ba 0x1bc46558595102e 0x165465487c10dce)) (q (w 0xd7665180331732 0x245c5cc88970b0d 0x9c44fc8a98902f 0x1bc40ce868493f3) (w 0x32a61408b329947 0x1ec43e085951945 0x8f411b89f9102e 0xcc1ae82230482)))) (q (q (q (w 0x5940fe8a9286bb 0x14c41df84b91406 0x150c37444b993e2 0xd7461c853b102f) (w 0x1b944b886f293f3 0x245c0198b9913f2 0x9b45b346e586ba 0x2a8a4b8c25d04c2)) (q (w 0x27e636586870326 0x10344fc84250971 0x1bcc35686e902de 0x2e642c886710dc2) (w 0x24e41208569122e 0xd76019835d0dca 0x2d3a25cc1cd1511 0x90411b877d1666))) (q (q (w 0x9c42a782a1053e 0x1b8c02886e68dcb 0x169c34049f98dd2 0x259a551c6110b6a) (w 0x144342861501d6 0x58421b49679546 0x13ac0c783c11922 0x2a8e12080510f22)) (q (w 0x30e645b80111769 0xa8411e841f0392 0x292c14189031922 0x3172651c14107f2) (w 0x1ca4655c0331732 0x32b61ae84151546 0x1742657c7290b0d 0x170a658c6d910b6))))) (q (q (q (q (w 0x152c42dc67d10b6 0x152c3524cb19962 0x14843734cb38cea 0xe22290c6d90dc6) (w 0x259a1c4c2cb0752 0x1aac65186c905e6 0x165c2ca87c90dce 0xd7420a8aa3195a)) (q (w 0xa0413e81b692cf 0x26ec285828c9547 0x1982651c237047a 0x3282656c6c90a16) (w 0x4c265ac28104fa 0x1b0265bc16504fa 0x8345b7816f128e 0x19744a3866096df))) (q (q (w 0x1486394852116de 0x2dbe37385490d91 0x1ad465cc0630639 0x1aba65dc6d90ba2) (w 0x152436085cb1972 0x148462483f91976 0x3a40eb84e1108a 0x22441e88a27116a)) (q (w 0x16a40e381a5035e 0x88c120877d0a3e 0x153c019829f0542 0x22dc549452184e2) (w 0x2cd4624c1cf0392 0x31545974b358392 0x2cd4402877d08ee 0x9c43c3854f0b12)))) (q (q (q (w 0x1b642a486c0965f 0x259c0a0852098ab 0x2cbc0a582a08a43 0x2cbe1388787166a) (w 0x1f241208ab710ad 0x259c1388521165e 0x22dc5da452186ba 0x259e1fc8c3890af)) (q (w 0x259c27781f909ad 0xa7c20a81c9039e 0x2cbe12087cd13aa 0x135a61ccad31511) (w 0x32ee0fc8cb9840e 0x317261ccc3916c9 0xcc5cc83f90e4e 0x19fa597c35d165e))) (q (q (w 0x5045974cbd8a82 0x18dc20a8cba965f 0x275414f81cf0392 0x24e40a08cbb8482) (w 0x14841ae8b2f0b22 0xfe40f68bb4965f 0x2c0398bb2997f 0x259c0e68cbf000a)) (q (w 0xa7c4ea81ab0f9a 0xd7420a8a4b0482 0x37c03c8122997f 0x33061b38977012e) (w 0x330e2a5853d0d0d 0x14cc26c83bf1981 0x7e4102851d0eea 0x32fc144816109de)))))) (q (q (q (q (q (w 0xa7c4ea81ab06ba 0xefe2908b2f0482 0x32fe2cb85910ddd 0x32fc1df87271955) (w 0x19a21dfc521165e 0x1b8a655c6570a96 0xefa660c6810326 0x32fc61443bf87f2)) (q (w 0x4bc0a3814b108a 0x148459783bf198b 0x106c1a9896c877f 0x74c4b6c2bd0582) (w 0x9bc52582a11892 0x6dc4b34b2f8b12 0x2c444408a4512cf 0x9ac59a4cc78b12))) (q (q (w 0x6dc54d4b3582d2 0x73c59a8a9b92ce 0x331e28f83f9198e 0x2db41ed8aa70029) (w 0x2c3c0088007001a 0x73c0e98b35190a 0x9043e68cbb13aa 0x2202587cb2f0a3e)) (q (w 0x22dc5b44b2f966a 0x2c44151823d166b 0x25b445b4b698b12 0x73c0e981b715de) (w 0x2c3a5b4c58916d2 0x2cbc5b48cbb0b22 0x14841ae81410a3e 0x9ac5244b0f877e)))) (q (q (q (w 0x29141368a9a965f 0x2a6e1fc8b2f0542 0x21145b4c93f13e1 0x9b44b381cd030e) (w 0x1f3455b829f1232 0x2a6c5978cbf0482 0x2ade65f85869537 0x2a6c3938c111732)) (q (w 0xefc1ae803307f2 0x2c3c6628521161e 0x9f4524435d8a42 0x9240eb87e0877f) (w 0x1486059821e8493 0x2d9454481930491 0xa0413183bf196a 0x1482124c22f053e))) (q (q (w 0xa8c124852182f6 0x2fec2c34249845e 0x5840b281d48fc3 0xcc0a082489537) (w 0x52c2d6424986ba 0x8bc0a082a2961f 0x16244b64cb586ba 0xa5c0598bc692db)) (q (w 0x924587896d016e 0x8bc65a81cf0392 0xd741178c9706ba 0x1b4419b8858996b) (w 0x2dc5b68b650c6e 0xa7c0d58a471496 0x8bc0a582a30382 0xa240598b049977))))) (q (q (q (q (w 0xa7c15181ab1976 0x9241ae822f0296 0x148428e4249996a 0x5ec10f4cbb8546) (w 0x8bc0a08cba998b 0x104620886809977 0xd7465a82491975 0x73c4b68c1a8493)) (q (w 0x2cbc151851f0dca 0x2c3c0a080b3198e 0x9241ae86e5845e 0x2cfc48282a6996b) (w 0xa8c00e821d04a6 0x5040598cbb053e 0x7611788fb015a 0x2b61ae8249196a))) (q (q (w 0x5040008b7316ed 0x7e40bd80b68493 0xa8c10e821f0356 0x19ec0a080b3053e) (w 0x1b941aec40f02ea 0x2b4124835d003a 0x9f46268c80803b 0xa8c14f81ab11de)) (q (w 0x6dc20e8c8c815b 0xbc42ea435d9902 0x316c2c880eb17ae 0x17042ec85bb0b96) (w 0xc7430642f18b86 0x1eac2c88c788dcb 0xce403186e5026a 0x1eae5d389190066)))) (q (q (q (w 0x31d435685911219 0x2f2448c82f10f56 0x292c0fc8033184e 0x741fc80ad06ba) (w 0xa7c0d582630492 0xbc615181cf161e 0x174c2e5851717b9 0x19f23d5c5c30b82)) (q (w 0xc7436d48ef863a 0x31dc4778bcd0b2e 0x2f823d5c7ab00c6 0x19d43538c750a9a) (w 0x291c4228bc90f56 0x312c1fc80ad174e 0x92401982f1003a 0x1d4662d8750815b))) (q (q (w 0xfe45e487ab8b0e 0x32fc12480331896 0x2d9a056c0ad05e2 0x6dc646828b083a) (w 0x2343e942f18b12 0x30a2046c58908da 0x50405648ef908a 0xd7423687c6815b)) (q (w 0x16240e98b8d1622 0x241611b823d0482 0x2c44150808d1901 0x10744d3408d8b12) (w 0x724486c1b71902 0x16240a08905011a 0x1bca482c237047a 0x1a0a59fc5470a82))))))) (q (q (q (q (q (q (w 0x14ee59f86870a76 0x241605689050039 0x1fc183803506a1 0x202c35643518106) (w 0x1840da862b0cea 0xbbc0d88ba706a2 0xd7414085890fa6 0xa8400e8237047a)) (q (w 0x9240198c4b0282 0x90448283f90e4e 0x4d42eb41b5815a 0x1cb41ff83a90c2a) (w 0x24640da8351908a 0xa841ae827f0502 0x741fc8141174e 0x24143e48237047a))) (q (q (w 0x161a0dac0ad0482 0x1624486462b995a 0x1c9c62585869017 0x4240668122921b) (w 0x243259fc0ef0092 0x2cfc17e847b0ea2 0x24143e482490066 0x9041fc82930532)) (q (w 0x8dc4058bf9035a 0x16240da80ad047a 0xc24417490d803a 0xd42417c5a90ac6) (w 0x2fe4486882f1232 0x2e9c40581af038e 0x8f400e858907f2 0x90448287c9046e)))) (q (q (q (w 0x2b40da82930532 0x147c5888c80815b 0x52c0e98a47165e 0x2cbc04641b58b12) (w 0x2360da8141148a 0x2c220dac53f0b95 0x5045978c81036e 0x73c0e4882f8b12)) (q (w 0x236056801d011a 0x504417826d053d 0x2436056801d120b 0x1724584c13507e1) (w 0xd4435b86070d3a 0x2fe452184531232 0x3c407b89fb038e 0x9b418181970542))) (q (q (w 0x16241fc8141105e 0x14fc36043518f92 0x90411b835088a7 0x234056801d121a) (w 0x29140c38b6886a3 0x9c465f88fb1232 0x291c422823d053e 0x6d42ec482f8282)) (q (w 0x18c58486e4836b 0x24365d486bc8dcb 0x2adc63f81b50dca 0x4d457446e58e4e) (w 0x18142e3869d0752 0x211441786e50d56 0x246452383f91896 0x50414f827111f6))))) (q (q (q (q (w 0x924019808d047a 0xd72046c0ad06a2 0xa7c10e81ab03f2 0x8bc0a080b30546) (w 0x74482801d011a 0x32ea00ec08d045e 0x745728a45039e 0x12342d5401d811a)) (q (w 0x2b613f82f0811b 0xbc60b284f30261 0x2e721a8c53f0d7d 0x9f405b46e584da) (w 0x61c402482f8502 0x290e0e4829c920b 0x159200ec3fb0039 0x15343414ab79866))) (q (q (w 0x151c3634b098a8a 0x178a597cb090cf2 0x1bb259fc5eb0a9a 0x1fe25b4c66b0a16) (w 0x14542f74ba981e2 0x15142fa4bd78bc2 0x153432b4bdd8bd6 0x8a41464be18cc2)) (q (w 0xa8414f81c7039a 0x6dc42b4c298292 0x4454548578022 0x1b463688c869517) (w 0x316e2f383b30d55 0x2e724a3c549128d 0x1afc5454b9d8292 0x11dc0e488249517)))) (q (q (q (w 0xa0c2c4847b173a 0x20961d9868488f7 0xe9e0d78845074d 0x16e263bc28308f6) (w 0x316c19c85d70766 0xa8263cc403080a 0x2d2408b8c7b169e 0x2c0c2b34c7b983a)) (q (w 0x11dc45181c91666 0x2e32451c2810b12 0x31dc1504b03838e 0xa0458183fb027a) (w 0x25ec4518c4698ef 0xdc1d388e8990f 0x2c0c63b8c870462 0xe9e1fd83f90502))) (q (q (w 0x32044b38c410fc1 0xf44368876500a2 0xeac2038403066e 0xe9c5b18a8b0c4e) (w 0x2db23f0c3f9003a 0xfec00e87e1074e 0x7f40288bda874f 0x46c0a1821d1536)) (q (w 0x8a413e8b01053e 0xe9e1fc801d074e 0x13f429185b10d09 0x6bc0d2856309c2) (w 0x15fc0ba813d0542 0x5d45b847e18502 0x25ec3f088a318f6 0xfe400e82230462)))))) (q (q (q (q (q (w 0x1f861408b0307f6 0x19dc2f183ab16e1 0xa7c08b8c231147 0xa0458187e11206) (w 0x5d41fd83f9003a 0x2f6e5b38a268fc3 0x9c4620c78708fa 0x1f860ba87e11512)) (q (w 0x76c028897b16e1 0x46c0a1821d1536 0x9f45808903053e 0x740ba87e10452) (w 0x33123f0c3fb07f2 0x8b414f829d0236 0x23fe0a188fe98ef 0x1a7433a8c5f0d55))) (q (q (w 0x31ee1fd83f918ea 0x101c19c8b2515fd 0x9c44818c7b18f2 0xe9c11688ff18ee) (w 0x2c9600e83fb184e 0x23fc5928037188d 0xfec61383a7045a 0xe8c634897a806f)) (q (w 0x8b463b8271006e 0xfec61383a702c2 0x228a01bc01d07f2 0x31dc48188ff04e2) (w 0xdc0ba87e1045a 0xde1fd83f9003a 0xe9e2f481370b91 0x75442288e50b51)))) (q (q (q (w 0x228e2e68b5c8fc3 0x1f8423d8b63026e 0x74118897b0452 0x11ee09782830542) (w 0x30345458c5f1511 0xfe423d81c71852 0xfec1148c270462 0xdc09782830542)) (q (w 0x1f860788c1c88f7 0x8c4114828308f6 0x176c09b85ba88f7 0x4cc6424b2596fa) (w 0xa045814b5d96c6 0x31345928b5d16fb 0x74114847b183b 0x3134417447b806e))) (q (q (w 0x11ec417c903053e 0x2c9223dc037025e 0x30a6116890311fe 0x178c5ce81370b85) (w 0x30a414187e11512 0x8a460e82310452 0x11ec0ba882f1852 0x7401b812f1852)) (q (w 0xf545ce8636806f 0x101c201833918a6 0x17e41d986f488f7 0x209641285e28fc3) (w 0x20be5458b9d0b95 0x101c20183d515f9 0x303c0fe80b6983b 0x30a649887cd0392))))) (q (q (q (q (w 0x184262fc1df1269 0x314263dc6ef07b6 0x31462018c5310d2 0x320663c83d50fc1) (w 0x321e2fc83ab0d79 0x32d60e381d30da1 0x17ca60ecc811839 0xfc259dc5db1676)) (q (w 0xeac35b8c819232 0x189a59dcc871676 0x5242394cbb8a12 0xebc5a84cc5839a) (w 0x8b40b0817b030e 0xab44578b50998f 0x16246098431055e 0x8b40b1815f02c2))) (q (q (w 0x316c19b87029993 0x2da665c403080a 0x1f3414f8a2304fe 0x2da666c13d0462) (w 0x9fc65a835d12da 0xa7c51182a304de 0x333e251813d07f6 0x1a7c13f8339105d)) (q (w 0x25ec20383fb1516 0x11ea417c3f9003a 0x25ec356863704fe 0xfec41788fd003a) (w 0x8a41fc801d12f6 0x20be6668ccf08f7 0x20bc47ec22d0e99 0x21645b2482f827a)))) (q (q (q (w 0x70431b8b6d066e 0x9bc13f86d1015a 0xfec14f8a230546 0x20bc666847b027a) (w 0x1abc28986c0815b 0x61c54b8c5088f7 0x2b411688ff0546 0xfe400e813d105e)) (q (w 0x12fc0a18352815b 0xafc14481ab0546 0xba440883c503f2 0x138422f89310a62) (w 0x98c11885550aae 0x26660568998905f 0x23a2668c3ab0bdd 0xe8c6438c29105e))) (q (q (w 0x742c487511332 0x2b448c83fb07f2 0x9ac5ca482f8462 0x24dc23e80b7043a) (w 0x2d1c11887cd105e 0x2b448c83f9003a 0x1b2428486ae905f 0x30a608b825c972b)) (q (w 0x334e34f80630b95 0xfe45008a331299 0x266459d89e2929b 0x20bc05683f9003a) (w 0x9b405b482f87f6 0x79c280499984d6 0x11cc08d821f043a 0x58c0b08cc9198e)))))))) (q (q (q (q (q (q (q (w 0xa245a38a01845a 0x20bc0b0815f18ee 0xfe400e80ad1232 0x17a428785f4815b) (w 0x25342c38c570266 0x74c14481dd1896 0xa7c1518b250356 0x7411887cd199a)) (q (w 0x2b409783fb07f2 0x1ac41f741dd8ea2 0x333c05b8b6d0da2 0x25361fd83f91446) (w 0x6ac527ca4f0511 0x2b4097829f0546 0x179c09986049677 0x6ac4a68b3a98af))) (q (q (w 0x2b4097829f0546 0xc7a4a6c1dd0ea2 0x2e644b688b1166a 0x7244058637051a) (w 0x1b4218fc3fb03a6 0x189c5b6828d192a 0x17ac1ea85f89017 0xffc59dcc53026e)) (q (w 0x2c0c64ac97b108a 0xfec150831f1016 0xfe400e8751025e 0x33264588c44863f) (w 0x18dc1468b351732 0x12fa1aec3fb06ba 0x24960d98919124a 0x1624588835d04fe)))) (q (q (q (w 0xc7c1fc801d12f6 0x17cc099861086bb 0x2cd438f83ee966b 0xd74405827f18ae) (w 0x2534114831f0526 0xfe400e875103ba 0xa7a0eec0ad07f6 0xc7e11887cd1332)) (q (w 0xa3459684991991 0xd7631b81b716da 0x69459280f104bd 0xa84114835d1606) (w 0x182a1aec12f053e 0x202e5ae8b630266 0x2536137826b04da 0x740ee831f06ba))) (q (q (w 0x776056812f07f6 0x61c4228a9707fd 0x23fc1518b3b039e 0x2b409781dd045a) (w 0x2b600e83f907f6 0x25b20eecc0713a5 0x6dc160841d15d6 0x308c0ea81db116e)) (q (w 0x46c08b8143043a 0xfec2c4829f053a 0x4f4078836c863f 0x2e741148a8886bb) (w 0x9ec544436d853e 0x18042e1836d04fe 0x4bc2f18133026e 0x11c034875e86db))))) (q (q (q (q (w 0xaf416082c30b9a 0x85c0f288b70246 0x4dc07882d504be 0x4bc5b1816b1016) (w 0xd7459241238452 0x253418f81231606 0x5d400e882f06da 0xeac58e4123815a)) (q (w 0x178c33a86770b86 0x2c94201431f82ea 0x9bc4bd835d9232 0x31dc47f831f1402) (w 0xfe41fd8123045a 0x28a056c01d015a 0x43e084810f0702 0x22da01bc0370159))) (q (q (w 0x2b644d89350726 0x48e0e381c91089 0xa6a18fc577116d 0x32f21b6c149038e) (w 0x5242d643939986 0x1d7e0a489d08b5b 0x1ea2417c2831455 0x10d41e2494d916e)) (q (w 0x25b60c78791145e 0x2f541e28aa3145d 0x63c3c88c3305d2 0x247c38e499989d6) (w 0x2c760b28ca89457 0x2d7624d8469134d 0x28525cecb1d0826 0x205c3794ca984da)))) (q (q (q (w 0xe4c37448179842 0x30862c383939986 0x87c1d0802b14d1 0x330e1a08858997b) (w 0x33361a081c510b1 0xfc2606c1491819 0xc1804ccf87aa 0xf9410f83170f8a)) (q (w 0x6cc1c788f30962 0x24c4298827f0362 0x24d40e489a5053a 0x8c43e6858b015a) (w 0x2b62c584a106ca 0x314c3658acb1861 0x2f0a180cc79183a 0x2daa258c27f0532))) (q (q (w 0xdb25e1c229116e 0x25dc498436d84fe 0x26942984c1d934a 0x87410f8cbd0302) (w 0x335620a8a9e9863 0x1a124b9c14912e5 0x2cc266bc67d0a0e 0x8a45b54b3182c2)) (q (w 0x336620a8b2c96d7 0x336e0f3821d0462 0xa3266ec977115d 0x1b72664c6371992) (w 0x1bc266fc5050a0e 0xdc48f4ce18a1a 0x1a1c0c986e899c7 0x2574015817c99cb)))))) (q (q (q (q (q (w 0x24dc633495d92b6 0x2a2a673c2310f9a 0x338436f4ce98c5a 0x76c3e54cdf99be) (w 0x1b444f28b6c8f97 0xaec17489ee93cb 0x24d40ed8b51086e 0x29044a949ef8462)) (q (w 0x1c3e2eb870f0ba6 0x2d4a520ccdf0b0d 0x290a5a9c22d02c2 0x2f4c33b4a438502) (w 0x130c39a866297a7 0x2aea39ac4770392 0xa0439a4abb916e 0x1e8c44d89e11576))) (q (q (w 0x1cd62c580510812 0x1d942b1828307c5 0x338620f82c1083a 0x135241cc27d1071) (w 0xd1c0984ceb92ee 0x13ac6758790868f 0x286e1408a1a99d7 0x33b633a854d0d3d)) (q (w 0xe6c1d082dd078d 0xae417f886099df 0xb441bb83c70e0e 0x88438882d18006) (w 0x2b3c33e43778f46 0xaac38b47078d0a 0x1c5e41c81f28e23 0xa0423884fd1435)))) (q (q (q (w 0x24d400281f289fb 0x13e44e981810f8a 0x19e2567c95f0a66 0x22e427f4a7794ee) (w 0x2d040a844ff906a 0x2d9c156895b045a 0x32a422889e1115e 0x97402587870942)) (q (w 0x20d613885b103ce 0x87410f817b08f9 0x22e61388787100a 0x33aa4f0c22d1575) (w 0x130a654c741082a 0x12344584a5d94ba 0x33ce5a98ce699e3 0x251266cca1519b1))) (q (q (w 0x1c67ac011029e 0x9fc006816b116e 0x6bc0ea4cf79496 0x1c46388833299f3) (w 0x33ee30a8a210c25 0x33de3e68cf71181 0x17cc2fa8cf10bed 0x81c4744cf18bf2)) (q (w 0x24843764cfd9536 0x33dc0c389d49243 0x33fe5258b51028e 0x34063e6850113a5) (w 0x10ac1a081c50ee5 0x340e01587c48ee7 0x274a520c53b1481 0x2b4a57bc93515ee))))) (q (q (q (q (w 0x1742682c6cd0a0e 0x3212683c5c315a6 0xd0463d460b8c16 0x1c3e20184070e1e) (w 0x9c43c3876118cd 0x31ee5a6866298cf 0x24d445b8d05063d 0x9fc0e78a8916ca)) (q (w 0x4f4511829f0546 0x1b6428986b4990b 0x342603187fa9a0b 0x342e33e85cf0d46) (w 0x19dc2e48d090d39 0x1832684cd0b0a26 0x342e28986e1129e 0x19dc34e889f17ed))) (q (q (w 0x11ec26a84e11a16 0x5b410f8c1d1232 0x10541c98d051a12 0x98c408891f16ea) (w 0x11ee4c781c911d2 0x2b606380ad1979 0x263c056847b0b0d 0x77c28c831f16ea)) (q (w 0x247c1c98c851022 0x3e43ad447b806e 0x87c3e28003162a 0x1d6e4c38383018e) (w 0x32145ba847b050a 0xa1601b891f0726 0x21fa23dc15f1025 0x2b433a86770756)))) (q (q (q (w 0x170c0ba891f131e 0x20440ef847b02ea 0xdc48f8393190a 0x2b42318684815b) (w 0x178c343860107b6 0x77c23d828502ea 0xe4c6428b251022 0x31e2056c037123e)) (q (w 0x1a12142c919164a 0x178c34386010c3a 0x73c57b446382ea 0x11ee09e8a230546) (w 0x187657e83db15fd 0xdc29884b30b15 0x2bdc0fc829d03fa 0x12ce23d8811102a))) (q (q (w 0x2c9425984631481 0x338c5ba80ad08f6 0x118e5d68a88815b 0x170c3428ac30d01) (w 0xeac35b447b8bc6 0xd0430844b38be6 0x296c35a48138b76 0x180431a8680902b)) (q (w 0x18d60ba86870b86 0xae441383e10215 0x13b41e280a30566 0x288c4c3853112be) (w 0x227e10f80c7027a 0x29064228c95080d 0x2a5c01b8741113e 0x61c0bd821f018e))))))) (q (q (q (q (q (w 0x2b409e851d0546 0x296e0778778913f 0x162c15984a1104e 0x14c44af84ed078a) (w 0x307610f80c7027a 0x178c34081371579 0x1c7c683858702ea 0x2a5c44f8393183a)) (q (w 0x61c0bd821f018e 0xdc09e82a30a3a 0x181a44fc0ad0dfa 0x19d255ec60d0a26) (w 0x311a42dc67710b6 0x2c9405680370e82 0x30c43ad4c1d913e 0x119c55e4c31818e))) (q (q (w 0x178c1d5867688cf 0x119e2338586957b 0x30746438abd0a82 0x2b44228b250dfa) (w 0xdc44f87411862 0x30760ba885a8a83 0x2b437e8c310a82 0x150601b8741113e)) (q (w 0x31c3ad8723043d 0x15045cf881103be 0x2b401b8741108a 0x243a2a0c89f164a) (w 0x2374409475b806e 0xf9c3774b9f880e 0x21a434043e78bb2 0x2e7c1f34c318b86)))) (q (q (q (w 0xff4410881287cf 0x176c1d5860687fb 0x13841fe84669027 0xe8c6438abd0a66) (w 0xe4c59286fd07ce 0x13a439187c487fb 0x31c10f8733134a 0x77c056875b07fa)) (q (w 0xff62a0889f1022 0x2c94233c97b07cd 0x1bd446786e08e47 0x2b2a3adc3930dfa) (w 0x2b241cd83571066 0x1d6c23d8b9f0746 0xdc1fe8723018e 0x150444f8b25015a))) (q (q (w 0x2b444f8b250c6a 0xa8c496851c87fb 0xff4056813d1446 0x2a6c0fc829c88f7) (w 0x16e22a0cd011022 0x1c0438183b30ee6 0x337c38786359242 0xff429d80ad0a82)) (q (w 0x14c21fec47b164a 0x1a022a0cb5119fa 0x1a1c2e186011856 0x2b423d83fd02ea) (w 0x3bc58a8974815b 0x1e8c1fec1270256 0x25d223dcb17018e 0xff64c383fd0186))))) (q (q (q (w 0xa8c51181cd02d5 0x50c1b6888707fa 0xa240ef881087fb 0x50c14f82a3038e) (w 0x1c0601b80ad07fa 0x5aa387c0c3133d 0x1d6e1b68cc51446 0x17ec27189530b39)) (q (w 0x25d460683ab0eb6 0x16b42d585a108f6 0x50c58b870f110e 0x2c5c44387530bba) (w 0xdc05681430e1e 0x71c52745ad8e02 0x1d6e0a18a2d0546 0x17ec408c3db1441))) (q (q (w 0x20862d087530b6e 0x100c0998cfb0c2d 0x227e48c897b19e2 0x1a1430088d90cf1) (w 0x227c0ba86870d06 0x74c1448b05018e 0xa7c1518263038e 0x1c042d6875b0286)) (w 0xad815a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,102816552321087),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,6715263404610951700495),(14,14966530142),(15,62871485144761566481203340),(25,6308741166),(27,1004403330808266799),(30,14429921343),(33,9187577560622870315190),(40,16980582641),(41,16913399854),(46,343044507442768502263795587876567878074506),(53,102816686710944),(62,8191228170421394473114),(70,8855094756801476681775),(86,623978001639669800234180657199),(91,8412544060560386654376),(93,71939757236698009872507022),(96,968375087236792467),(109,4243174525351855054870),(121,102816686669997),(131,8154433759264942268552),(133,8191345248616529952907),(135,465519862336850895076083253388),(143,121501940965408),(144,6789163015433541066887),(145,113261577347153),(152,9335151511563211866284),(166,5132051340522759500807407088009404),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,14315123789751604543522),(172,873791246241448070),(173,873793445264703622),(174,873797843311214726),(181,107214464712872),(185,12215189671),(186,516155),(187,12215181446),(188,8412683683694915371161),(190,8929061901821495361670),(191,65288783485260751829147798),(198,70427603630808318149271692),(199,1139547611231748280),(205,102266125508746),(206,4243215040154167599151),(207,128654404575370),(208,128655344099466),(209,999900284628238483),(218,138548129783824),(219,124806650757288),(225,12349472913),(229,1094477526137757873),(232,626472622208523650349258932396),(238,8929075414271926919334),(246,837769598330101906),(247,1089973376620331187),(248,1089971177462849682),(249,1089973376486105234),(250,101717040701503),(266,131953610063935),(282,1026942225639629000),(285,1139547609419391129),(292,100065826553919),(293,549472143847866394),(294,549472143847800858),(295,95),(300,55617118610871343442477204),(322,623996740801408969040743891038),(323,9335174031210683146397),(325,76171182144862937689718954),(326,1116991675178483832),(328,1751934893556154414),(338,1085495067505197165),(339,125903880405126),(344,4612194976868434444305),(356,100065222320144),(360,41210814502890011578762189938395119751),(361,113263121064070),(362,12550815901),(363,8633923006042299834539),(364,8966090515553747280019),(365,614091407688958056772104536210),(367,9187478466036227449016),(374,8191327264454791577735),(376,9335147007963584495797),(378,4353827965996116664345),(379,8892402629445827535018),(382,113263389532298),(383,128656552321162),(384,623996740801390950243113877536),(385,129205167038618),(386,316950433490470860305430569052),(392,1139543212648317098),(397,33248928387619565565501457),(398,3800452665383265624078),(399,6789212565475876470904),(400,67103352950441144355512523),(405,936862535504150670),(406,1085495067505451184),(414,72544330876517609090138280),(415,4722875441310759321679),(417,136904768684201),(419,9335151511563211866289),(420,8412670175645416308881),(422,8892357580805304238225),(423,623997044361407790157951033511),(424,15368953979),(426,8855378521515850530959),(428,623994626362167588914137374928),(430,76168082704498952174813272),(432,999917329071677587),(433,1121529913046393045),(435,117661972979858),(436,133055135768722),(437,133055269986450),(438,101166680875153),(439,8892357580805304344770),(443,41210814502890011578762183891819364502),(446,626466575550026989830371754123),(450,517963990832963654),(452,4464643547224429158422),(453,62129655578703),(457,138554170097787),(460,999917325112164487),(462,65289927305010855409795206),(466,999899733328871571),(467,963853892805378081),(471,1094477526137757862),(472,117659958689855),(479,139100368928921),(484,76473450479736795956920521),(485,66497856851808571939332244),(487,3468402267055859392538),(489,1085485721589465289),(498,16913244316),(499,623994321105041276018415566880),(503,549504033309188158),(504,62128581632032),(510,8966117520107470299281),(516,9150634521333335392406),(519,12416393279),(520,8855274904080005603375),(521,1982691),(522,1917155),(523,8966117537701803770003),(530,8596714223584733315110),(531,1139540460714762419),(534,35667370430758769427931215),(539,131957033337000),(540,74962293209714411527602344),(541,4612231017208446648345),(547,3948013102774872055822),(553,8389615718),(561,3772973896683362361718803778093150),(562,396177386931305599133721231440),(563,41875712499082457755135753243744518176),(569,136901010202784),(572,5050916750347700426100897631043757),(573,8191322743814277562525),(574,8412557571359201657000),(575,1080994218401956012),(576,1135037413930541228),(577,878302542450212950),(580,544997684231815238),(594,309521886523473356839325499480),(595,9335151512113303224497),(598,4243165518152532975645),(600,6826092539524871831700),(601,1080981568514555993),(602,851283146125410358),(604,6862999540671202861114),(611,36876591452328371157786674),(613,36876480731324933842026546),(622,8375371309099063795754),(626,128655075270710),(627,1099011912359174291),(628,968389382498336903),(634,15973671119),(637,1121515068766748853),(638,9335169527061300019373),(639,74962440810696296556298390),(640,623997044361407790157951041703),(641,1135043461982617780),(653,76473450479740094625972418),(654,1080965076914274448),(655,132503701921952),(656,828762948629766297),(669,138554706968699),(672,623997044361407792356974321808),(681,76473745663678468708729019),(686,136355885326525),(688,4501550554418611208254),(695,100615448510550),(699,15369437304),(701,8892402627796627038377),(702,963870386017198219),(704,576510785988329501),(716,837769598262837394),(717,616549754653358691810852618290),(718,80273610948710),(719,8966176068551893532811),(720,1089951383434608754),(721,9150431837357522288792),(722,33249260347934903160397866),(723,3468402267055859392541),(724,139102986281120),(725,1080944184179867760),(727,74962293209729256813887688),(728,1094478076094898346),(729,9334894762398550466684),(730,131951865233501),(731,702641815480746012),(734,136355885244595),(738,1139513522478481561),(750,684627416971264024),(765,1116972981198831736),(769,1053922586415644778),(773,810742502202245148),(781,128105722544297),(782,9298086840444423741521),(783,549701901440111325013126791222),(784,837749804301860922),(785,4612167936026263920666),(786,927821796849270862),(787,963869287847886934),(788,80273610948698),(789,614073270333257064481047658558),(790,68725584363552),(791,1139544311153000629),(792,544997684231471129),(793,47833453879321),(794,337599987908727328408350583441833389965359),(795,1135006073687965820),(798,851282596369686674),(799,121510263660700),(806,1139547611231781052),(812,103366643761299),(817,76473265980763713637466300),(839,41875732783975197844542025782923755692),(856,136354811527287),(872,1080962878159519856),(882,102815948341393),(891,13825351791),(892,1026942225639678146),(893,896281202939060246),(894,1966191),(895,33249260510082084012220463),(897,1117024659184681049),(898,12617908381),(899,9150666026728980676633),(900,8412692696941886718105),(901,12482764855),(902,38689980154717171209453627),(903,999899733328797831),(904,589328375662890811123247399054),(905,130857723322563),(906,8781623074816718921863),(907,9335142493365619548306),(908,508958440845156369),(909,68916963040788673358667911),(910,15704998011),(911,16644751479),(912,16108044399),(913,5111781310923151581437469878386782),(914,136351656632407),(915,136353804632183),(916,16644489335),(917,481917598943272974),(918,5111781300645142238344178561638432),(919,8965991420966902775942),(920,118209782169742),(921,1121530463741477031),(922,5132051341429158659068601939853462),(923,38690090871220856651710520),(924,837771247731761298),(925,139104596893867),(926,544999330814558233),(927,1139547611231568050),(928,15772401871),(929,999917325514907790),(930,999917325514915993),(931,1053955574717079606),(932,6715335503443319767094),(933,963850593868234838),(934,132503500562592),(935,9335043381186522153100),(936,16912957563),(937,1134987379708313724),(938,837755852756664378),(939,9298010295745849467036),(940,9297996783847455588508),(942,6530642832140206948390),(943,132503768899729),(944,132503702012077),(945,1049460773398061206),(946,16980418780),(947,1135043459901522039),(948,35667554709024130031992854),(949,1117005969500332110),(950,819735405792378934),(951,100615582810248),(952,1135024766056366199),(953,4722911480553876611089),(954,1121530462063755417),(955,9187573042176412975271),(956,999912927468404875),(957,999912929280393355),(958,842274846687830140),(959,66528238559257),(960,118210050654355),(961,594278322209793343362256019606),(962,8375353294700285845542),(963,16980418748),(964,103366643761291),(965,16443531443),(966,999887088542490771),(967,999901932352118931),(968,1139547611231617208),(969,102816686686381),(970,16309330098),(971,139100771729562),(972,103366643826827),(973,132506923327674),(974,117653717237785),(975,67103315912804819283296390),(976,102814740168794),(977,122060220686486),(978,12214550591),(979,1818735),(980,1139547611231699122),(981,76169189401042688831897662),(982,36876480672772091640733722),(983,1139547611231748312),(984,136351656714294),(985,132503769030816),(986,139104395567264),(987,117661167575174),(988,133047752777811),(989,80273610948654),(990,121508115734677),(991,113809252540462),(992,16644055142),(993,16309330130),(994,11275657350),(995,74962293218737005824180392),(996,16644964481),(997,128655411306677),(998,16711983288),(999,1085498366644265136),(1000,136353803870254),(1001,1071985917487980717),(1002,131955691233424),(1003,819741454247182390),(1004,36574359866791184122036249),(1005,837771247530205330),(1006,1116994424628682904),(1007,517946946456313882),(1008,1135043455740772441),(1009,999917325313589401),(1010,16040878251),(1011,12416630951),(1012,100061598310439),(1013,4722911483303528169497),(1014,1103448436743397464),(1015,9298010295746184970396),(1016,6530642832140206948366),(1017,38689795687284129957011473),(1018,65289410570967669760229521),(1019,1135037413930401964),(1020,102816753819802),(1021,33249407921889691792883726),(1022,1053945129088532618),(1023,842258352066740240),(1024,6530642832140206915598),(1025,455615435328185125307208048783),(1026,139100771778736),(1027,463045191184095245005942309000),(1028,977373487780929670),(1029,6641602578040793268257),(1030,4722911483303528161305),(1031,36876185380734129878220847),(1032,563016481592803357),(1033,963856092365529116),(1034,1053959970750283865),(1035,138554707361915),(1036,1121530463204548777),(1037,1139543212648267957),(1038,1026942225236975816),(1039,33249260347934903093248014),(1040,623996742129574539048894119996),(1041,113810192121991),(1042,1116994972370542650),(1043,873799495061913738),(1044,517963990765592601),(1045,35667111987164711735410735),(1046,4243237584543737667631),(1047,139100570230929),(1048,517946396499173414),(1049,423388398255300637),(1050,76473524289240434176647351),(1051,3800308532600855977998),(1052,139102986346675),(1053,5571448169104933314598),(1054,132503769112745),(1055,6235720152578331345032),(1056,1139547610761617589),(1057,8191322758109472145551),(1058,131955220938833),(1059,601702334265841999153923293240),(1060,1099011914909532372),(1061,8596759265629327523896),(1062,139104597278907),(1063,8744553898448700424272),(1064,376372462033626819477109145646),(1065,84122774093914),(1066,8191322758109539254415),(1067,8966144558197707735208),(1068,563012083009585200),(1069,64685132245689732092608559),(1070,68916963067816319242567830),(1071,68916963067816319242608790),(1072,8191291231262544814215),(1073,6862873409089941487648),(1074,999917328870744214),(1075,74962293218737005824442568),(1076,508958440845213713),(1077,1139547609419415733),(1078,7379494858986439647366),(1079,9298280542513911234761),(1080,4243233079294842822703),(1081,70428304345846849644978223),(1082,302093037177474007727421743159),(1083,9187577558973133029576),(1084,1121515066820534441),(1085,9335151511563212128460),(1086,6309281903255759478798),(1087,396360202146021393),(1088,12148146336),(1089,131953543348368),(1090,7674746338161263214731),(1091,999887088743751819),(1092,8117346603139205333132),(1093,1094477526070509718),(1094,38690238458673795084558361),(1095,1139547607473193129),(1096,102815948423322),(1097,12349448352),(1098,9039481125597648486460),(1099,133056611958907),(1100,8855486595260711436432),(1101,16175194339),(1102,1139547611231781084),(1104,999912927468404881),(1105,810742502202146832),(1106,133605831188693),(1107,1121530462063894697),(1108,136905573990569),(1109,1139544862318485692),(1110,563014831990071358),(1111,1094498968359362743),(1112,4612231017211601076286),(1113,4612235522460495888446),(1114,139104597409979),(1115,1026919683100868776),(1116,9334894775594703487126),(1117,139104597278893),(1118,1085498367919587497),(1119,1139544312226742453),(1120,103366442328217),(1121,134702725243050),(1122,549707644280561925062374015110),(1123,1094478076094898330),(1124,515043509127709532471063355532),(1125,999902483919929483),(1126,62264402626140304176562223),(1128,999883239983292558),(1129,9335174031210079281335),(1130,576529477887787088),(1131,1085496717980573866),(1132,4612231017210325729309),(1133,4722929499901061333083),(1134,4722929484506018873373),(1135,36876185524866912287866959),(1136,73148645865532480597385244),(1137,4058707078016749674510),(1138,995365892702011472),(1139,133055739748507),(1140,136901815623856),(1141,599230082367074495295177474248),(1142,67103352950441144154128578),(1143,623994322949769735383273947168),(1144,549489738181656602),(1145,9187505488733570433170),(1146,4706014259679983407852216439144582),(1147,122056529330315),(1148,999912927468372113),(1149,102816686514329),(1150,132503433453728),(1151,12349415569),(1152,458091013175300982749267083404),(1153,16980050077),(1154,1139538811380236457),(1155,999912927065718923),(1156,11879637126),(1157,941322697173598240),(1158,138552827404374),(1159,131957100626126),(1160,131402378166411),(1161,130307900334302),(1162,73450914385104509913620614),(1163,16241836151),(1164,16912711773),(1165,101167352135815),(1166,122056126611489),(1167,16175161566),(1169,8781650092566125297799),(1170,41875570517255916987893018218673717336),(1171,1949903),(1172,128104917180576),(1173,8191327234217752035463),(1174,73146875104243433854083241),(1175,4243030392569445408790),(1176,136905573990583),(1177,549489738181656650),(1178,101167352135848),(1179,1121528810917257389),(1180,16913465473),(1181,113809990828177),(1182,4243215057748501389391),(1183,977351494192562256),(1184,38690127728674708889518135),(1185,38690127728669760617431095),(1186,136901480038566),(1187,3948026620722459303962),(1188,8892402621749313249456),(1189,7932942225440269975638),(1190,626472924476817994559859818664),(1191,563017031415726109),(1192,4888650044064862661540323073261762),(1194,138555110088899),(1195,101167352135857),(1196,128654404575387),(1197,14161469587),(1198,8929174500610688868502),(1199,136904768684215),(1200,47834259185689),(1201,133605831123122),(1202,4722897966455654572094),(1203,8966144563145510060200),(1204,38690127764705704931876926),(1205,76171514204269013099806900),(1206,626472924476808980763803721880),(1207,8892402629447505019053),(1208,8412557569709867073690),(1209,11611119761),(1210,7158165463545855164550),(1211,14564352151),(1212,128654404575375),(1213,136353804386393),(1214,38690127778218153081290807),(1215,98967590600750),(1216,9335169527061300076717),(1217,15973228699),(1218,102265051635847),(1219,133603012305043),(1220,139104060407995),(1221,100617126486176),(1222,10737918001),(1223,16175055055),(1224,999899733731573907),(1225,1089987120784113843),(1226,1121523863249158325),(1227,6936818039413848350844),(1228,76473745663666372201480344),(1229,38690090857708407898202174),(1230,1080994218401956011),(1231,999887088273989767),(1232,1134973634403524654),(1233,8855270421928841937040),(1235,8781713157805590397100),(1236,103366375219353),(1237,544757697290793403921059741836),(1238,999917328870269063),(1239,8781713157805590683853),(1240,9298212923638247186507),(1241,5756041755717075517473),(1242,139104060121269),(1243,9187505488733838868674),(1244,63775338472162517446254671),(1245,101716369547318),(1246,9187505488733100589209),(1247,909391),(1248,118761685926041),(1249,9335079443521531822237),(1250,1949911),(1251,9335174031211018780849),(1252,76171514199768713148104873),(1253,8929224049554385174726),(1254,7785075489943191248922),(1255,7785224124124191490139),(1256,132503768924305),(1257,8929061902373466046630),(1258,136901010129049),(1259,8929061901821495361679),(1260,1085498367919333552),(1261,576508586428203033),(1262,1139544311555875029),(1263,1139544311555596466),(1264,8412548564160014024854),(1265,963883580156223566),(1266,4868288390580594797715380146733088),(1267,139100771664026),(1268,544997684231462937),(1269,1121529913448792245),(1270,1139544311555645621),(1271,76171514204273409133043880),(1272,136904768684185),(1273,76473745650139080577949864),(1274,1139539913106481325),(1275,1139547609687875765),(1276,1053910490579599466),(1277,8929070911221921120426),(1278,5132056293491953151427970235547828),(1279,72544182730537490006147089),(1280,9298280532064926621865),(1281,1135041812513849533),(1282,1139539913106366621),(1283,1121523865061089449),(1284,837769594638655542),(1285,102816485294234),(1286,819754099772031030),(1287,62128313196576),(1288,8781708649256550088842),(1289,1139547611030290645),(1290,8966176069101918019757),(1291,1121528814004134022),(1292,549489187821428762),(1293,139104597401773),(1294,508957339655839761),(1295,71939277558301698439864459),(1297,12349513885),(1298,121509726724252),(1299,139100771729578),(1300,1695855),(1301,132506050838651),(1302,136901815623840),(1303,133605831155925),(1304,100063142338614),(1305,119311374639250),(1306,1925327),(1307,100063007858742),(1308,113261912383542),(1309,12214722614),(1310,72544182901680873319104544),(1311,1094478076094881962),(1312,41875712499082459599810160614699679832),(1313,139104395657389),(1314,11812544665),(1315,92919471218833),(1316,103366241026201),(1317,12147990681),(1318,1094478076094660755),(1320,851280396406726710),(1321,1121529913046163637),(1322,70428120319816607574114498),(1323,6161707950666083065870),(1324,1103514961828012178),(1325,999912927468429451),(1326,40214035517578754756249343699296059561),(1327,73148203409410185166446727),(1328,873796744135131270),(1329,8966135548799832473746),(1330,1139544860371943580),(1331,128107467563142),(1332,8191322758109472145542),(1333,119311374540934),(1334,118207634554970),(1335,968391031765778567),(1336,73148203409419531283742855),(1337,968357492902936600),(1338,999887088743727243),(1339,102265051127866),(1340,9335174031210683580598),(1341,1071985919098724522),(1342,117659958960218),(1343,1089954680358510679),(1344,507950),(1345,139100771164253),(1346,1135039055009611808),(1347,134702792351920),(1348,837768498281513018),(1349,98967590600794),(1350,846779546229465235),(1351,4353895520541424082966),(1352,100061799694365),(1353,1053945679448522924),(1354,12617908377),(1355,1044952773643403353),(1356,9335169527061367193780),(1357,131953543487632),(1358,136904567341208),(1359,9298276039463032791218),(1360,76171219038350535755694252),(1361,139103456174248),(1362,102816686538909),(1363,4722789871817454780433),(1364,102816753819818),(1365,122056059527303),(1366,76473487157030168680571050),(1367,121510397894802),(1368,1139544861848199306),(1369,9335106460720444039306),(1370,1139543212648267963),(1371,76473745668169972097417368),(1372,138548935106653),(1373,8412539555310954938518),(1374,963872585039945786),(1375,85772107890721),(1376,1085467577835462710),(1377,544997683627237393),(1378,1080977172481056822),(1379,508963937866612783),(1380,1116978479696125980),(1381,136349643128921),(1382,819754100107386934),(1383,76473745659163872220086455),(1384,1139543212648366256),(1385,38690127764705704931713071),(1386,84122774093878),(1387,999917325514940563),(1388,73450434864344629054169222),(1389,1121521663957368967),(1390,968374534997680271),(1391,4908892834447809662251129562611855),(1392,129207851794603),(1393,119311374590104),(1394,11342651537),(1395,517963990832963606),(1396,544987237864570912),(1397,8781713157805590560972),(1398,128656552321179),(1399,9298276039463032750258),(1400,4501523517975896219677),(1401,8191192124029706289287),(1402,9150431837357253959832),(1403,8929061902373466046632),(1404,1974479),(1405,139100503318704),(1406,1135020365459718225),(1407,927827294809628700),(1408,103366375415984),(1409,12617883793),(1411,8781708650907428307148),(1412,133053390217307),(1413,122607895969943),(1414,101717107900462),(1415,132503500431505),(1416,132507124932784),(1417,1135020364117237831),(1418,101167351849095),(1419,999899733328896147),(1420,1004403884255658145),(1421,1094498966211616915),(1422,1139547061408899245),(1423,7158160953349493571718),(1424,5030631837055355568521905342971960),(1425,3800425643785434161174),(1426,85772108693537),(1427,1099011914909589718),(1428,999899733328871577),(1429,846777346803630126),(1430,76171477315281164759933111),(1431,16241868923),(1432,9298276039463569604777),(1433,76473708765689468830515373),(1434,1080949682677350433),(1435,76171477310752275358351477),(1436,8412526040113757872262),(1437,1134990678645514273),(1438,1090000867967975594),(1439,102264782938136),(1440,1094477526137757831),(1441,68915671629080378624770198),(1442,68915671629080378624761991),(1443,74961296707188074933354528),(1444,9335169523209788121261),(1445,1139547609755197624),(1446,136903225057464),(1447,626472622208523650349258932401),(1449,9298280542513910964393),(1450,4722911470107778277408),(1451,576529479565533244),(1452,9298280542513306992820),(1453,1121521114201645228),(1454,9335137998015013798060),(1455,819743103312715800),(1456,824242304827080728),(1457,810742502202212376),(1458,1053941280395296874),(1459,1026919682631098536),(1460,1117024661198004336),(1461,9298253489576172994732),(1462,927840490828922958),(1463,136355146326136),(1464,7600896313670597541946),(1465,102266795712559),(1466,15704383535),(1467,12483018798),(1468,8006841801074392891543),(1469,4908880454141202072609517921779846),(1470,16979959953),(1471,4058549434985549742094),(1472,1103507265045233832),(1473,70374918914128),(1474,98967590600806),(1475,139100570427552),(1476,576527830432464958),(1477,132506722099345),(1478,12617908369),(1479,6309281903255759478822),(1480,299617156619161784526542594073),(1481,7932973744041330139274),(1482,136353804116058),(1483,16711983320),(1484,128656685785135),(1485,1099011913835569335),(1486,9335169527061703123130),(1487,594258372277186325195833147424),(1488,549710060877723473718491005014),(1489,8191228170421394473117),(1490,999887088743817363),(1491,117660227911766),(1492,102816753819805),(1493,122058811334813),(1494,4722915986902753198139),(1495,576527830432464955),(1496,7895769478379678122046),(1497,720662262310920334),(1498,1094498968627724434),(1499,67100917651412253384597554),(1500,963874235381686358),(1501,136905506881717),(1502,614082942625284724699192787000),(1503,4612235522460697346107),(1504,4612235490020875804698),(1505,76171292780263892996948136),(1506,1085497268340654256),(1507,467996952189899587335354499216),(1508,14362787959),(1509,121510196510876),(1510,4722897968105123438651),(1511,4722897970854976274491),(1512,576525630872182843),(1513,1053959973032124502),(1514,1139547611231649980),(1515,100065759649816),(1516,1139531664621772981),(1517,76472970648195005167272104),(1518,133051108515864),(1519,9335016373882610393174),(1520,102266796204086),(1521,596759038434531075377449156784),(1522,596758433233548811791408177292),(1523,549472143847866410),(1524,4501523500931586908202),(1525,5132066197312469211528637899882534),(1526,1139544311153205436),(1527,950361788171845811),(1528,1139528365817643036),(1529,1139543212648169648),(1530,851247403742150682),(1531,32342234076958386618327066),(1532,1071985917487882413),(1533,136355683942519),(1534,74961296599098386415337531),(1535,626472924476817976968210743453),(1536,76473745650166568704188588),(1537,38690090848697359412887599),(1538,121503618818080),(1539,103916131229862),(1540,40212919856297233820629624792371552270),(1541,537328847096122237376208683148),(1542,963872585375948886),(1543,136901480038568),(1544,16913350779),(1545,5111783787106347375099480628363433),(1546,16913416315),(1547,1094503366674235538),(1548,5387070839947434590240),(1549,68915671624575129729958038),(1550,64685132245689732092649519),(1551,16241320023),(1552,623992508823044435406704328766),(1553,102816686645402),(1554,113255738122257),(1555,13825335343),(1556,1004406083547447457),(1558,131955220668523),(1559,8154420235271450837128),(1560,72542412014243199729483808),(1561,9187577548526832779416),(1562,75264192524147749270519960),(1563,1085496717980688557),(1564,38883691850605472644798075316978040879),(1565,139104597352636),(1566,9335174031210079502548),(1567,626472924476817989062301679784),(1568,76471494908670757804802216),(1569,5276264235127957438502),(1570,1089970077414260850),(1571,72543149884024840212119584),(1572,72846414734931985530519729),(1573,131955220668463),(1574,16980418716),(1575,76473708517959602951004314),(1576,76171181721465739985748000),(1577,138548129538064),(1578,15704481894),(1579,927827295346475041),(1580,4501415414540529975325),(1581,1117005967486820430),(1582,70729023212776857545719870),(1583,1094475876803190952),(1584,460560847444055917306306838560),(1585,1116992773615968284),(1586,16242262139),(1587,9335137971623916134568),(1588,626472923480504640305651679401),(1589,1117021362931564587),(1590,113263121064075),(1591,9335147005211651268781),(1592,977344347165614102),(1593,58639839069355527435075730),(1594,14966014030),(1595,122608164462761),(1597,626472924218563568183016915128),(1598,131957099815024),(1599,138554572234864),(1600,1134992875588280352),(1601,508956790973792285),(1603,1135024764043100249),(1604,8633783376859517468778),(1605,76171219038350535755800752),(1606,8707921672963121193146),(1607,9003105606937009922230),(1608,9003105606937009897652),(1609,9335174031211018780839),(1611,12617973913),(1612,9335115467371016847516),(1613,1026919682966642856),(1614,1049464069583937707),(1615,12214788211),(1616,8633913994994351669371),(1617,1116994423957430391),(1618,5132063721132004171058664059576492),(1619,1089999767046414422),(1620,76473745663670771791626391),(1621,1053944579600900150),(1622,136351656632410),(1623,74960116007477669004034110),(1624,579412158749386345370910056495),(1625,1053955574985613390),(1626,810745250981224560),(1627,1139544862251368629),(1628,1094498966950027442),(1629,7896017206049890050167),(1630,67103316034432798098382998),(1631,16913399937),(1632,8855491099955487432747),(1633,563012083009323025),(1634,136900540342417),(1635,9298280512273448837289),(1636,5111781311526360184714160065200190),(1637,614090802635468669987196731424),(1638,563012083009314833),(1639,563012081935835168),(1640,83569729544279),(1641,927820694115704847),(1642,9298276039463569662130),(1643,136351925067834),(1644,623996742166612164927531966637),(1645,9298253516514476351638),(1646,8966135552648190288023),(1647,16644980855),(1648,16980418772),(1650,9298212957725321977899),(1651,1121528810917257384),(1652,6641602578038712369184),(1653,9335174031210079256727),(1654,113262180917326),(1655,74961592138866218084008086),(1657,9298280542513910997175),(1658,41376846238571189365592172508507881606),(1659,9187307311655382392985),(1660,1080994214576455824),(1663,76171514204242622538817689),(1665,13356040359),(1667,4746544404475157462779471243632656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4c2db82651041 0x31c09545ad8c42 0xfbc62b470195ba 0x27523adc403166a) (w 0xe2410ccf702f6 0x1d5a01cc0e502fe 0xf0c51689d51042 0x1e7c15982b70072)) (q (w 0x87c58a897503be 0x4ac0228987043a 0xe60a080b3024e 0xacc15b83c301c5) (w 0x25d423d81f303f6 0x4ac022821d162a 0x33fc58b80b3024e 0x2f1c3ab417f8282))) (q (q (w 0xe40bf829f0546 0x3e201cc0b30282 0x2f020fdc98707fa 0x18843a985b703ae) (w 0x11407481a3043a 0x5fc29d81270256 0x11401c8aab03f6 0x50405981270256)) (q (w 0x306201cc037015a 0x543a983b3026e 0x8c411785dd0bf6 0xdc09e8b170072) (w 0x43c13f8b6a815b 0x49c0948217007e 0x2c5c117822901de 0x48c1ff417f827a)))) (q (q (q (w 0x1c1ea827f0542 0x8a43b386b1172a 0x2b40618823045a 0x25ec01b813d02fe) (w 0x48e01c8231045e 0x19fa0fdcb990f55 0x170c33c8675088e 0x208c48f81fb02ea)) (q (w 0x30c09e812b00c2 0xdc01c817f015a 0x8bc4bd81231482 0x2b406188230462) (w 0xdc09e803902fe 0x9fc1e582a08247 0xaf41f0800703f7 0xd7c1e380a30572))) (q (q (w 0x8a4091839f135a 0x2c5c1168231045e 0x4f4061812b004a 0xdc01c817f015a) (w 0x48e38385e2815b 0x8c401b891f19a9 0x85c4bd83e70072 0x2b45928231018e)) (q (w 0x16da0bfc039045e 0x17742fd8753111a 0x8c43e2822103d2 0x8bc0568b25045a) (w 0x30821e5c17f0072 0x318434343fd923e 0x2dd438f83fd02ea 0x2b4592823112f6))))) (q (q (q (q (w 0xdc48f8039045e 0xa14485832c87fb 0x102414c822f164a 0xff448c817f045a) (w 0x2b401b80390462 0x2c943a08300850b 0x1f845e08ac8865b 0x1bc39880e918a2)) (q (w 0x1c8c3a8832d121e 0x1f1411081d70246 0xdc0bf83cb050a 0x2c9411682310446) (w 0x48e01c822f015a 0x5fe38f8c1d0b0d 0xa16592898f0601 0x3e40968071121d))) (q (q (w 0x140618285065a 0x8bc01b81230006 0x48e05680390462 0x2dd41c9898f02fd) (w 0x1f144c843cb923e 0x11407c43fd800a 0x102606381270256 0xff405682310796)) (q (w 0xdc01c822d0246 0xf2c20487228797 0xdc056812307fa 0xe41168231045e) (w 0x2a84284884a815b 0x74c4b98bb9051a 0x48c49287ee8247 0x74c4e8822312f6)))) (q (q (q (w 0x25540ad8bc28247 0xa9e153822d0462 0x1fc04182e70075 0xa9c10b89108077) (w 0x247c0918415153e 0x1c3c118822f0452 0xe411683fd0e02 0x48e01b80ad0286)) (q (w 0x71c31b880b19d1 0x221c09480410076 0x1c7c0918b2100ca 0x1c3c1fe870112f6) (w 0x88c01b80ad0286 0x8b4118822f0452 0x5d445840ad8072 0x16842fd86210ea6))) (q (q (w 0x1a0c21d86848247 0xa9e0ba85e30d0e 0x263c48f8b9902fd 0xa120bfc53b006e) (w 0x8c4117813d006e 0x18d41f342e78072 0x4f41538cdf05ce 0x8c41178223025e)) (q (w 0xb9e056853b0072 0x48a1e5c27f0f65 0x5d4664408d811a 0x43c625827f1512) (w 0x3bc094803f00de 0x5fa046cb17011a 0x5fe01c8231015a 0x31c1fe89d70255)))))) (q (q (q (q (q (w 0x30c4118a408813 0x25ec0bf8723011a 0x8a401b82e70812 0xe41168231045e) (w 0x125c2ce417f815a 0x1c3c58b88870246 0x12141fe812285cf 0x6cc01d87c700ca)) (q (w 0xb9c3f781670362 0x8c411789d103a6 0x1c3c0568039045a 0x48e01b817f0286) (w 0x2360a1870f0119 0x4ac48c806d0eb5 0xa9c0a1853b017a 0x8b40bf8123011a))) (q (q (w 0x25ec11180370452 0xe41188bfb045e 0x123466442e7815a 0x10401d81c7196a) (w 0xb9c2d680650252 0x23415381430e1e 0x8a4116817f0246 0x8bc11880ad006e)) (q (w 0x50c20480390446 0xe411680ad02fe 0x1fdc2614039806e 0xf1415c8b4d0077) (w 0x25140e584310eee 0x2cc1188ce7126e 0x336c5778963018e 0x162c48f87cb1136)))) (q (q (q (w 0x36c314408d83ce 0x2f405385a10ade 0x175c03186aa815b 0x48e1848aec81b7) (w 0x29ca00ec3e90039 0x2cc5b0417f816a 0xb9e1208ca2854f 0xa421f4c1cd1969)) (q (w 0x3c241429182ea 0x111e1c1894a8877 0x2ea18ec3f50639 0x127c17b40bb893e) (w 0xfd61f5883285ef 0x2ae223dc1391765 0x14458e44838a9e 0x13f60b284fc8b5b))) (q (q (w 0x2a3209dc13b110d 0x10c460746358122 0xac61f582b08d63 0x1bfa380c165189d) (w 0x152c40746ff892a 0x1c8e0288b528e0f 0x1f1a3abc5930ee5 0x59459947679622)) (q (w 0x1eae28587d88ee7 0x2b4a3d9c54510e9 0x8cc63447c78a96 0x1f8614788368fb3) (w 0x11e23f7c5950a45 0x16445ab447982ce 0x1fee24987fa901f 0x132a410c5070a49))))) (q (q (q (q (w 0x1f3428044cb8a86 0xd3e3e6834e8a03 0x1cb22a1c0511825 0xfe420443ed87da) (w 0x1a3e588868e8813 0x1d0a1f5c3eb1335 0x1d0e0a0872d87f2 0x10ea124c5850491)) (q (w 0x5d4497443b8026 0xfce1f989468b0b 0x1eca383c1750e0d 0x5843ec47b38a2e) (w 0x12962ba84a48fb3 0x2f8a0fac1f50001 0x58c2a148339622 0x50c09e82848a87))) (q (q (w 0xdc01c808d19e6 0x204430542858282 0x73c31b8c45051a 0xa8c131826f04d6) (w 0x2ef2408c51f053e 0x8a44dd828d166e 0x82c4088223045a 0xdc0468cf319be)) (q (w 0x204601c82850a3e 0x1e040938adf0255 0xa1440880c7106f 0x23601c8037011a) (w 0x167c027832b0941 0xacc16e8b4d12ea 0x1ddc39984ed078a 0x9b413083af1682)))) (q (q (q (w 0xa162c581e704ba 0x162c14287e515dd 0x44c12e826104d6 0x50410e89870232) (w 0x44c66d428583ce 0x2dac14a8a1504ba 0x23ba142c1e7050a 0x225443b43af893e)) (q (w 0x246462883a3190e 0x23a413183af102e 0x15044f78cc7086a 0x4f40978a9d0b16) (w 0x23414281410286 0xf9a142c0370072 0x25ec0a1813d025e 0x23414283af8282))) (q (q (w 0xf9e0618b1e850b 0x87c3a0834f0601 0x8c41d74435843a 0x119a142c285011a) (w 0x119a1d7c1270166 0x2346284467811a 0x17ec1d4874a8b3f 0x167c1d180e50032)) (q (w 0x3d423380b30256 0xe401b83af01ee 0x25e21d7c285011a 0x4a414d825f034a) (w 0x201a233c0f104de 0x4ac07b89b30032 0x2c94059878f024e 0xe401b8467075e))))))) (q (q (q (q (q (q (w 0x226415143af850a 0x2341d785418a82 0x25ec05643af850a 0x4a409380650166) (w 0xc142d040ad8e1e 0x17ec30185ab0ea6 0x205c05680f701ea 0x4cc2db43058e1e)) (q (w 0x49c1d28065054e 0xc12153c70f0252 0x27ba182c4671232 0xc141d2c2a3198e) (w 0x23401c8037075e 0x2cc5a34305850a 0x1d4a1d7c919024e 0x119e07a80f7173e))) (q (q (w 0x25ec23380c30869 0x2341428305075e 0x119a182c039006e 0x3dc2fd874b0752) (w 0x48428e443581ea 0xebc182843508cf 0xa140468039006e 0x3dc23389b2860b)) (q (w 0x2c94059878f024e 0xebc2a08304875f 0xe4142808d154a 0x2d543a54305806e) (w 0x2b407b80f50bf6 0x1eb42d040ad8e1e 0x3dc07a87a10e96 0x305405682a701d2)))) (q (q (q (w 0xc141d2870f1232 0x23401c8037154a 0x72c15142a7850a 0x72e1428039054e) (w 0x43c15081ad03a9 0x8b4078826f162e 0x2341ae822f0452 0x72c118822f12f6)) (q (w 0xa9e01c8037050a 0x202c182c26d1605 0x8a41168919015a 0xe40e5822f0462) (w 0x2b601b8285054e 0x3c416a8217024d 0xa1401c8037015a 0x69415040ad8396))) (q (q (w 0x79c5b5826d0b62 0xe414281cb015a 0x53c0378300815b 0xe0c21d8731162a) (w 0x87c0a08143025e 0x53e063821d03ca 0x31c08a8a71088d 0x8740f2814f0397)) (q (w 0x76c28080c7043e 0x53e063821d043e 0x7943cf80710941 0x97c2c5825d008e) (w 0x3322142c731018e 0xb6c110825700ba 0xa1407b80f50396 0x50c09e80c70e42))))) (q (q (q (q (w 0xa64114822d0282 0xcb414a8231007a 0x50c0a0814f0462 0x23401c8037027a) (w 0xe401b8837015a 0x336202ec0ad018e 0x8745b5823104da 0x2b4063805d03ce)) (q (w 0x11242c540398072 0x76c6528a9900bb 0xdc4f3825d034a 0x96a046c03904e2) (w 0x2a640d7819f194a 0x16ea056c2710f96 0x16d443485cb07ae 0x2d2445c414f8806))) (q (q (w 0x23408980f7015a 0x3262046c039100a 0xae44138199133a 0x14dc27b83c50566) (w 0x2d9c0bd81870a62 0x9c43c389e71846 0x1444028141027a 0x2cf443084a0854f)) (q (w 0xad4184830d02a6 0x6942b38b4b07c6 0x22e410f821d035e 0xa9c08980f701ea) (w 0x234028858b1536 0xe41388037100a 0x2d9a046c143027a 0x11dc0a742a78352)))) (q (q (q (w 0x25ec153825b08fa 0x8b411482311532 0x4f40a18141011a 0xe41388787025e) (w 0xb6e45b8bda811b 0x2b411682291692 0x232c14f82a1145a 0xdc1388787011a)) (q (w 0x2a6c5a7408d8072 0xc060758a18815b 0x31143058af11511 0x24d2196ca8b0c4e) (w 0x1b0a1aec56303fa 0xf5c36086c7105a 0x100c53b83a591c2 0x225c196835d08be))) (q (q (w 0x4bc0568a43039e 0x5044bd8143027a 0xd760468039053a 0xd741d7cb9d029d) (w 0x4f4097808d0072 0xd760a0897b0286 0xcd452e845f0749 0x25ec201840714ee)) (q (w 0xd7413e814f052e 0x4f40a1814112f6 0xcb401c808d025e 0x9f409e808d112e) (w 0xd7601c835d0502 0xcb21d2c3af0071 0x8a414a814f0ee6 0xe9444b835d045a)))))) (q (q (q (q (q (w 0x4f4097808d0072 0xd760a0897b0286 0xcb21d2c74113c9 0x23444b814f039a) (w 0xa0413e82a31206 0xcb601c835d053e 0x38c022808b01f1 0x25ec05981270256)) (q (w 0x23401b832d0746 0xcb601c890306ba 0xe8c4bd80b30f05 0x1ef438b43af8546) (w 0x2cc09382190116 0x5ec0c28b250ede 0x9f41518903039a 0xcb42318435853e))) (q (q (w 0xdc14f827d0502 0x225c1ae8bfb0072 0x52196c721011a 0x4400680070682) (w 0xf442d487650da2 0x118a223c403080e 0x2fec223846396fa 0x111e4bd8721112e)) (q (w 0x119e2e181370bc5 0x2c9414180ad0541 0x8a4117844708c6 0x225c390832d045a) (w 0xd745fd808d0072 0x13f449683a4815b 0xebc151808d015a 0xd7414f827d006e)))) (q (q (q (w 0x12345e7432d8072 0x10d43688a89188a 0xdc14f827d065a 0x13f41ae8bfb011a) (w 0x2c82196c039015a 0xa840ea870f0276 0xe944058283162e 0x8b4114822f12f6)) (q (w 0x2b427e832d0446 0xd745fd8039006e 0x9f40e78c38815b 0xcb614f8a430546) (w 0x8b411487b51871 0x2b45ce8897065a 0x23401c8bfb06ba 0x2b3c1d1814e815b))) (q (q (w 0x1440a182311206 0x53e01c808d015a 0xcb613e8a9b1601 0x9f44e9817b15ed) (w 0xd761188a2d0546 0x2b41ae812f029d 0x2ed2046c039011a 0x16c412e80f50fca)) (q (w 0x341a056c27103ce 0x1c7c0a7c7c713fe 0x5044bd835d9862 0x162c056812f0286) (w 0xe9601c808d006e 0xe9421ac54b1479 0x2b40a1812f1862 0xe404680370b16))))) (q (q (q (q (w 0x238a1d2c14112f6 0x111e2e1867500c6 0xa320a7c14f1861 0x32c435244639976) (w 0x216c5fe854b17a6 0x2b40a18485131e 0xe404680370b16 0x247c62343a5874a)) (q (w 0x4bc4bd83a50e82 0xe9601b81410286 0x2274280c4450829 0x13ac4cc8c3312da) (w 0x162c0a083a50462 0xe9601b8039011a 0x232c2a0c1a5033d 0x167e13885b10542))) (q (q (w 0xe404683a506ba 0x167c6188435006e 0xdc01c808d074a 0x25ec11783ae86bb) (w 0x10d60e6898a875f 0x2c922ddc229170d 0x240c151851d0a42 0x2c8410b88228a43)) (q (w 0xff408780ef176a 0x88c38f84150942 0xa0c15081d5035a 0x1484116822f164a) (w 0x16ec2c583af06ba 0xdc01c808d074a 0x1c3e25782a086bb 0x2a2438bcca11759)))) (q (q (q (w 0xd743da871f11fa 0x167c2dd858b090a 0xdc01c808d074a 0x2a24231871686bb) (w 0x167c1ae8b7d086a 0xdc046858b090a 0xd7601c83a50b76 0xa840ea88e51409)) (q (w 0x8b41178b250506 0x1d044228c470a42 0xe941ae891f075e 0x2a2a1d7c0370072) (w 0x2db40ba83ef0a9a 0x2df421a86d11512 0x247c38f8835075e 0x2342c5835d0e82))) (q (q (w 0xe41d285bb006e 0x1444e382a286bb 0x2341d2835d0462 0x239c42e408d8072) (w 0x2a642b28313050a 0xcb4142c0c709fe 0x12821aec2710f0e 0x2acc07a879f05a2)) (q (w 0x222c2d8825d0096 0x9c42c5835d03ce 0x50c1c1843b018e 0x337c0a7435d8282) (w 0xd7444b8143025e 0x53e01b8039011a 0xe6a1d2c3f51595 0x53c1d1839f12ba)))))))) (q (q (q (q (q (q (q (w 0xe4046835d018e 0x1bc5db414f806e 0xa5410f82d10f3e 0x75c2688a6504c6) (w 0x33bc1b2871d06ee 0x105461884a113ba 0x4bc1c1843b018e 0xd740a08143027a)) (q (w 0x23401b814f0b16 0xd5c1d2414f8072 0xe8c56488250736 0xe401b835d029e) (w 0x50409e808d018e 0xb464f088b8829f 0xdde13887871692 0x172c36487570d89))) (q (q (w 0x2bcc53443af8d82 0xe9441244639086 0xd5c62383a59592 0x53c3a0837708c6) (w 0x31c01c8037065a 0x50c09e812f011a 0x1e1c168414f8282 0x1cd43b942d184e2)) (q (w 0x1e1c3e582d102be 0x32f2168c91f04e2 0x2aea290c21d1326 0x148411682951876) (w 0x12bc21344ff89fe 0x8a413e8b01043a 0x162c4c785ad09fe 0x3ac307442785a2)))) (q (q (q (w 0x1832125c7c70496 0x92c18086150a0e 0x1b0c66987fa8497 0x1c745b881750496) (w 0x5b45328263074a 0x87410f81d709a2 0x92e1ab841513ba 0xa5439a841f14c9)) (q (w 0x263c677824b045a 0x4f420a842713ba 0xb4448f81410286 0xe404680c7029e) (w 0x72c611414f806e 0x87c10e88b903ca 0x215446241cb818e 0x2c04a80990e62))) (q (q (w 0x10ec0e581f3000a 0x31c118821d0706 0x324c0a18051065a 0x53c1188051043e) (w 0x2340638039006e 0x6bc56e89a2829f 0x2a643c0829f0542 0x68a0f9c5bb04e2)) (q (w 0x4ac20489d7045a 0x4ac0f9824b818e 0xddc2cf41f3818e 0x1e7a180c5bb018e) (w 0x4ac02281a3162a 0xa820d1c0c7024e 0x1344141856319f2 0x26b4011822101f2))))) (q (q (q (q (w 0x4ac0228add0f3e 0x68c11680c7024e 0x8b40f9830107fa 0x4141f140238346) (w 0xb0420e87650ac6 0x92c39a89dd083e 0x8c3da82d1036e 0x8b406381270b76)) (q (w 0x68c11880238346 0xdc01c808d029e 0x17542a385c2806f 0x53e2a385e2811b) (w 0x68e2f8854b0bc5 0x7ce2e1854d0b95 0x1742110c2ad09a9 0x92e0c98cc1038a))) (q (q (w 0xbf2180c22900d5 0xdde59e8457093e 0x185a1d2c48d0379 0x3467a43fd81d6) (w 0x331c0b5831f000e 0x8c43e6851904d6 0x1ac4298416b8356 0x102611881f9040e)) (q (w 0x11c4153847d144d 0x109e3c38a99169e 0x310219dc33b0639 0x9c42d882a1034a) (w 0x5d462e44578b76 0x183407586c089ff 0x1ac601b80528b3f 0x1912144c13d0511)))) (q (q (q (w 0x194432a85fd11b2 0x1b6c24a86a68e2f 0x9b44bf46f78dee 0x1cf238fcb7704d6) (w 0x18642718157044e 0x99c13486510c8e 0x138c4a780330522 0x194432a85df0bfa)) (q (w 0xcc32985790416 0x55e01b8141027a 0x2caa113c7170ca5 0x2dda133c8fd0e3e) (w 0x55c35882670a3e 0x2cc449a4157806e 0x247c20a81e7165a 0x55c358803716ee))) (q (q (w 0x1b6c0e285ce82af 0xa461a08c5284d3 0x3e22fec03716ed 0x195230cc1271222) (w 0x12443514647806e 0x88c11788508d63 0x1f2c0e88b4f01e6 0x194c327842b04e2)) (q (w 0x190c3e88b2281e7 0x1d0432088b9014e 0xcc07984fd161a 0x192c0ab80370c86) (w 0xa12019ccdf006e 0x3ce13887870f96 0x55c01982990395 0x2c041168c408397)))))) (q (q (q (q (q (w 0x3cc27e81cb100a 0xce0ab82710066 0xc0414f822d084d 0x55c13880330542) (w 0x115c1ae80ac8067 0x12c3a0819f02be 0x79c2d8883504ba 0x55c13880330b16)) (q (w 0x31041148c668067 0x3ce138883d0ee6 0x54406182d10159 0x137c02582ad12b6) (w 0x79c2d8841504ba 0xcc079891f0b16 0x1b02019c15704e2 0x135a056c67d0a9a))) (q (q (w 0x158c0db841d116e 0xea414640f39436 0x151c62241578c4e 0x151c33e41cb9512) (w 0xb462a38680850b 0x1192180c5470d09 0xf5c364435d866e 0x192e07583f2884f)) (q (w 0x115a019c0330bf9 0xa8414f8b4f045a 0x30238bc5bb04e2 0x10ac41040c183d2) (w 0xa2e0a8828a83d3 0x9de12f827706f9 0x65613b819506f9 0x54213bc2791745)))) (q (q (q (w 0xdf612f825d03ca 0x1c7e35485450d3d 0x3dc07a80f10b6d 0x19d4386869e8ee7) (w 0xbec24f832e8e1b 0x1534314478380ce 0x1534362479f8c42 0x1f1e0a281088f5b)) (q (w 0x1f2e071880901bd 0x1b223d6c7ad0d01 0x2ca23e8c6850a9a 0x13c50f47e58272) (w 0x202624e8332900f 0x204618881a716b9 0x205e33e84950ce9 0x1a92358c6b10db1))) (q (q (w 0x1ac6358848f092a 0x2c6a410cc250b95 0xd2c3c1482d812a 0x29bc1b484e88f07) (w 0x1452f44e9800a 0x1260248330906f 0xca2425c7410829 0xe5a428c2a90556)) (q (w 0x12ea42ac2ad0552 0x2d9a42dc41b083a 0x3144cf48618392 0x105e05f841690eb) (w 0x208a145c15b0515 0x268432848878162 0xa2e0aa828a9117 0x223607a80f70b55))))) (q (q (q (q (w 0x298a2c2c0a90b09 0x225615782ad0026 0x17fa44cc46915d5 0x188e33886690c46) (w 0x1ba435683f30d95 0xff61fe86ca913f 0x233e616848b0dc5 0x960128021073d)) (q (w 0x1bb21fec3fd113d 0x259246cc58d0b1e 0x93c46f48e18a16 0xe7c01282d291cb) (w 0x100a398c0c70e62 0x171c2f38c5b026e 0x25f437348ef849e 0x18aa485c24f0cd2))) (q (q (w 0x5d4477890b11ca 0x2592477c24f1732 0x93c202490b8a2a 0x169e12785a6880b) (w 0x1bba488c24f0805 0x32fc2014921867e 0x8e45114925849e 0x24be0628a60925b)) (q (w 0xf824a3c419160d 0x1ca4a5c2b90576 0x93c553494f804a 0x4ac077894e92a7) (w 0x27124a7c0b5024e 0x4e44a749558936 0xcc477494f87f2 0x91c5bb87511272)))) (q (q (q (w 0x73c23948ef849e 0x164409b895292b7 0x1c0068b63002a 0x23bc496895b16da) (w 0x4f41e58417129e 0x632477c3f9123e 0x2e3426181050e8a 0xc3418a88ef03a6)) (q (w 0x22941ab83e10582 0x247c240841511da 0xf941e8813d0796 0x1762082c3f91296) (w 0x93c3568afd0636 0x23b44dc86e88637 0x41435686cb123e 0x91c3a883d107f2))) (q (q (w 0x2522082c24f1296 0x1d7c2e04481861a 0xe4133474594a2 0xc3418985ae84cf) (w 0xc245fc848091df 0x99e12782669293 0x173c5c281d31101 0xf2c13387450a2a)) (q (w 0x2441ce474592b6 0x27540c6439d800a 0xc340e981490986 0x19820a4c3150626) (w 0x253e2c3818d8a2a 0x1ce2459c24f1165 0x13644988533073a 0x1a921cec37306fe))))))) (q (q (q (q (q (q (w 0xbb2467cc2d119e 0xe7c39882d301f6 0xe45bb42d3818e 0x25761fc803285db) (w 0x2ebc3948965849e 0x236412387510dee 0xd940f648d9820a 0x25f60e287e092eb)) (q (w 0x18424c3c0650c05 0x1972325c6e30c96 0x19a24c5c6a30a2a 0x1f6a36cc6d90a2a) (w 0xfe416947db8122 0x21de5cb887685a7 0x8fc2508c9b08b5 0x1554131829f0542))) (q (q (w 0xf84266881d0626 0x21dc1ce88ed09c2 0xf944a5813d125a 0x1d441e883f90b16) (w 0x23645cb8105048e 0x135c11c8974873b 0x1336498853309aa 0x236636d85150cd5)) (q (w 0x21e611f887908e5 0xe72498c5150b81 0x2504338439d8b22 0x93c370817505a6) (w 0x1d441f2894b197e 0x414377848b048e 0x1bda082c39d0d5a 0x20ca169c48510ce)))) (q (q (q (w 0x27344d6439d8936 0x26b24a0c24f0c4a 0xfcc1e6860306ae 0x1e9c3158941049e) (w 0x49c07480ef01da 0x51c0198743016a 0x5d41e883c7049e 0xde44a583e50ea2)) (q (w 0xf3612381050b22 0x4f44ad83cb16d9 0x25cc5b6462b925a 0x249409b85c7198a) (w 0x18ae49685e70c56 0x207c492c0630029 0x2d940038193141a 0x345bb8267170a))) (q (q (w 0x5244ad83cb0022 0x93c160824702ea 0xfa466288c884cf 0x17cc48881370ba6) (w 0x164419f892d027a 0x24b43158267049e 0xc5418683d1027a 0x2362315c7a70b22)) (q (w 0x23261278591067e 0x252c1f283a30c55 0x18ae1de837907c2 0xf324a0c33f0d89) (w 0x49a1e6c1050c56 0x1d0c05a8843139e 0x262c2c3462b849e 0x2646127859102ea))))) (q (q (q (q (w 0x24b466289731709 0x23245c449938b9e 0x1bdc1d181751322 0x2ddc1278591006e) (w 0x1d441278247123e 0x91c1e683d1020a 0x6360c686c0879b 0x227a1e6c3f90799)) (q (w 0x4e405a812701d2 0x16bc377489f87f2 0x227c370850707de 0x5d41e883c70dea) (w 0x1be435682470ea2 0xc4c36b894b07ca 0xf34082837907c2 0x24b413389208b5f))) (q (q (w 0x1ba424883d1027a 0x2dda133c24f0d5a 0x99c65f81490636 0x1ba41798491048e) (w 0xe8c12786ad0d96 0xc6e28a867084cf 0x1ab424a8b890c8e 0x2dfa323c175049e)) (q (w 0x70432a80630322 0x126c1ce85d908b2 0x1be43238cbf0292 0x125418986d7046a) (w 0x16bc13386e10d5a 0xf341f2894b07c2 0x91c3a8810506f2 0x93c12384fe820b)))) (q (q (q (w 0x1b9c0758bf684cf 0xb3c38d439d8c2a 0x3e4636839e879b 0x100a27fc731018e) (w 0x318a2d7c24f1596 0x1812323cb691906 0x137a1fac69f07ea 0x2461cd8a630122)) (q (w 0x181604d80af01c1 0x1b5e234849b13b1 0x7b238dc2b91449 0x2774532827d09fe) (w 0x105426a836509ae 0x13fe38d8105048e 0x1cc636485930d89 0xa0c09e870f0b15))) (q (q (w 0x99e39482668e1f 0x414141870f0ac5 0xd1c382489f89fe 0x41444f84ff0506) (w 0x227e2ca86aa89ff 0x186e21c861b0985 0x724464c5950519 0x99c30d8921839e)) (q (w 0x107c3d3871b0cc6 0x13fc279855d0ab2 0x31c39a4267820a 0x107c1338559907a) (w 0x99e08284ff0aba 0x1cd630c80b50b45 0x5042d786471711 0xd5c1fa8735025e)))))) (q (q (q (q (q (w 0xf443e4803311da 0x91c3d3871d02ea 0x99c27f84f30aba 0x93c082858b082e) (w 0x40407042678e36 0x2d40bc812705c2 0x270c1ef813d0b46 0xfd62ca8c6a85c3)) (q (w 0xb822d7c5950d91 0x41413384f30aba 0x1f22133c4ff083e 0x157413380330ab2) (w 0x93c08284ff083e 0x13fe3e48bd084cf 0x186405a888514d9 0xebc2acc58b0286))) (q (q (w 0xf8c186831509fe 0x1ca4476836506e6 0x2ddc48f8c4b0e36 0xebe127824704ce) (w 0x251c0a683c90589 0x3ca0a6c4690936 0xf260b48163083e 0x13fe1278c4b1799)) (q (w 0x1b2436284890d81 0x244163840b09fe 0x1f241238b77072e 0xf741418729029a) (w 0x99c08283af07be 0x11144ef414d849e 0xb842c58599136a 0xa0c1e4813d1206)))) (q (q (q (w 0x99c1d7814d06ca 0x1f220a6c247020a 0x99c0a68033123e 0x10520a6c3f9049e) (w 0x8e40db82679436 0x13ac3c888a9099a 0x5360828247029a 0x146a1d7c71b11dd)) (q (w 0x2da2244c49b128e 0xcfe127876b067e 0x240c38789b50b45 0xeba266c283027a) (w 0x18aa27fc51b07be 0xe8c1e88403025e 0xde438d83c70a9a 0x227a28dc24f029a))) (q (q (w 0xf4428d8595073a 0x1c6c1e3801d049e 0x13321cec14d06f2 0xe74011c13d0046) (w 0xf7c38483f9020a 0xe7408282830f0e 0xcfc2c3439d829a 0x1f24467854d02ea)) (q (w 0xe743e4895d049e 0x93c0a683a307a2 0x1f240198cae867f 0xebc16983f9049e) (w 0xf8c160830d0626 0x5341bc81750e36 0x135a169c33f0a9a 0x13cc4da81f7088a))))) (q (q (q (q (w 0xa0c481858b0b46 0xcc201812f073b 0x1c241fc824f0f92 0xf7c14184890792) (w 0x4141e8833f05a6 0x118a169c14d0746 0x172c2ac80b506ca 0xe8c1e88403026a)) (q (w 0x91c36485950df2 0xc5438d83c70c12 0xb4c35f837907c6 0xcfe1fc824f029a) (w 0x32b41f780230d89 0x93c36485950066 0xcfc1ef870907f2 0x1a7c12381750e3a))) (q (q (w 0xb4c082814d0d7e 0x8c27f89408047 0x1afc34f86c90b2a 0xe8c08283d105a6) (w 0x100a011c24f029a 0x2cd2169c24f18ae 0xb4c20183ff066e 0x192c35342d3849e)) (q (w 0xf4402882d30b2e 0x8c08283bd0746 0x87c33042d3829a 0x1b0420a851519d6) (w 0xfbc11f818f0302 0x32dc14086c51516 0x2994169869f00a2 0x13ac0a6837902ea)))) (q (q (q (w 0x91c38e81050046 0x1f0c4dc86ce85a7 0xb4c4e186bf0d42 0x41412383d10e3a) (w 0x93c0a680230772 0x50c1f4847285a7 0x10042cb88450da2 0x11ca19fc24f0806)) (q (w 0x2c9440583c9839a 0x286c13e833f025e 0xef427583a300a2 0xb4c275837914ca) (w 0x53401183d1020a 0x270c141878685a7 0x53401183b905a6 0xadc1f04023820a))) (q (q (w 0x10ec44a4105856a 0x8e1c182470046 0x53621c89290985 0xb4e4af843119cd) (w 0xcfe230858f0aa1 0xffe2e7816f0b81 0x19d433f88e10cad 0x1cbc3fe44038d0a)) (q (w 0x3c41fc87e288c7 0x2dcc28588ac8913 0x12445bb80390cae 0x1a1c2c686750cfe) (w 0x8c342824f0046 0x219c2c48baa899b 0xf84160830d0626 0x133420a88a51296))))))))) (q (q (q (q (q (q (q (q (w 0x52422344cd87ca 0x2ddc24882f307c2 0x52612786750cfe 0x522223c5910d59) (w 0x8c20a88a51756 0x120227fc3e5099a 0x13fc16085891892 0x5241378a5307c2)) (q (w 0x8c2668415114a 0x1e944a7414987ca 0x1b0432285910072 0x1a7c36586c30922) (w 0x5261278c110292 0x912160c3f91755 0x3c41cc4147828e 0x52425089c48733))) (q (q (w 0x133607d82a08293 0x335c01c8b730b0d 0x1a142c68b770932 0x8c33a86870ea2) (w 0xde447644ff849e 0x93c466451b86e6 0xe6601283988aa3 0x984139845115dd)) (q (w 0xe6448a427384ba 0x23b413984d308b6 0x3c4244858b078e 0x146c1f083130612) (w 0x5244a584ff07ca 0x5bc335414987f2 0x2e3c22d42738db6 0x145438585868733)))) (q (q (q (w 0x19f432b8591049e 0x8c3438751102e 0x25221f0c3e50582 0x164417644898936) (w 0x31ca176c24f0d0e 0x30417681e704de 0x8c0a483e10462 0x242c33e40c187ca)) (q (w 0x1c2c20141498cfe 0x1a142ca86570cf2 0x1c2c0a442ed8046 0x1a042cb86750cf2) (w 0xbb401180c100a2 0x21a0a4c0230cae 0x9f454482a30312 0x10445c68b7d0286))) (q (q (w 0x1a0419b84ab0382 0xc541d786810856 0x146c1f18b77061a 0x1a142ca86750cf6) (w 0x30433e88170e36 0x5241fc824f0046 0x8dc1dd82e085db 0x270c09e8903073a)) (q (w 0x8c33d81490506 0xb861fc80c105da 0xf4438d893f10ed 0x1a0419b859709d6) (w 0x3ca176c24f00a2 0xa0c4538bff0472 0xb8427582ed1386 0x8c33d86750292))))) (q (q (q (q (w 0x93c2b041498182 0xbb605a88d085c3 0x17aa1cecacb0fdd 0x332a1d7c5f10a92) (w 0x168c097824f0f92 0x73c0e482da87c3 0xf8c18683130c36 0x105428d84a113da)) (q (w 0x30413887870b16 0x12ae38d81490807 0x111451384cf1169 0x9c41f0445188a2) (w 0x5044cb43e1923e 0x65c138854f07c2 0xf8c189830908b6 0x12ac22889ed13ba))) (q (q (w 0x3040a4858b07a2 0xb061fc81490582 0x271a1f0c1cf10c1 0x6dc4a644518306) (w 0x126c21884ba8957 0x156638d887689ff 0x22d43c38313136e 0x13ac0a4805104e2)) (q (w 0x279a2aec0c10582 0x3cc1538347099a 0x229c297842f0472 0x1e1c4e189b717fe) (w 0xf7c1ee82790aa6 0x52416084eb0aba 0x152446f40f38182 0x16540194149849e)))) (q (q (q (w 0x3cc1fc824f0d0a 0x1c6c20142c18046 0x3ec22b44038582 0xcc3e4883d0806) (w 0x9c407981e704ba 0xfe412780c10582 0x162c48f88348807 0x304160840307f2)) (q (w 0x25dc10e42c181e6 0x10546378b5b0f22 0x13ac46981e71736 0x1a042cb85fc8807) (w 0x3cc160840300a2 0x30612780230182 0xf8c1e380d511f5 0xadc15988550f46))) (q (q (w 0x135427583f9056a 0xabc1568673020a 0x23aa011c0230182 0x30601188ed0a36) (w 0x3ce28585110de1 0x3cc33685050cdd 0x416127840681e7 0x1002160c24f0e31)) (q (w 0x93c1c34401849e 0x100e1278868870f 0x250a203c24f1161 0x93c5744457849e) (w 0x14161278ac2899b 0xf3a28dc24f16ed 0x93c4b443cf849e 0xde12780368aa7)))))) (q (q (q (q (q (w 0x238a01cc24f0071 0x93c46e455d849e 0x161e127875a8ac3 0x1c32019c24f0065) (w 0x2aa410e424f849e 0x1bca23ecc1b08fa 0x165c2c886eb00a2 0xd0e21883428b1b)) (q (w 0xd0a27dc23909f5 0x584218823f12d6 0xabc11045fd80a2 0x13ac23a82c50443) (w 0xc7a23ac765113a 0xf642d3461983be 0x72423c43d985e6 0xff61fe868688f3))) (q (q (w 0x169e30682650cf9 0x339c49a81f915ed 0x15c42b681ba8c37 0x9c411c89fa8c57) (w 0x8441b4647900a 0x147403c89d48c97 0x2d40a0874301ca 0x1b1a03cc241077a)) (q (w 0x2fc2d040e587aa 0x4f453a812b018a 0x82c48b467987f2 0x1a861ba83688cff) (w 0x2a02386c3f90735 0x15fc2b5870f806e 0x10da2bfc67f0cda 0x394379467f8ec6)))) (q (q (q (w 0x1c662b5891081cb 0x168239ac3f9131d 0x2e0a3adc06900ca 0x12345c44763866a) (w 0x1f0e2bf8b888ed7 0x27540e087e10db9 0x1f8e2bf82e10de2 0x19b43f18bab165d)) (q (w 0x17d424c80b30492 0x1bc09b86510d52 0x4ec53a85d500c2 0x16823f1c12f0d2e) (w 0x1b723f7c0b10156 0x15fc2cb82250e6e 0x2c0c4968c448dbb 0x1bac36e86f1198a))) (q (q (w 0x29fc33685f513a2 0x311233cc6790d72 0x9fc13d8103107e 0x4a4061801b0cf2) (w 0x1754097875b0b42 0x1f8c3f785f5026e 0x42403b8b8c8037 0x10a4152855680ef)) (q (w 0x1bac11285250ec6 0x33142c883ef0de2 0x3114379853b039a 0x9fc13d826f0506) (w 0xa3c2bf807704c6 0x1de49d86a90ca2 0xf44086828301c9 0x19b40948a7f00ee))))) (q (q (q (q (w 0x22405e808f0d72 0x4dc2ea801b017e 0x4bc3f187ef0bea 0x74c4808b0e8037) (w 0x2262cb876a80ef 0x5d403b86eb0ca2 0x3dc0208b090d06 0x1fbc03281290d8e)) (q (w 0x4cc09a85f50baa 0x4bc2bf801b0c26 0x8f411b8c448037 0x6c0978126811f) (w 0x38437c808681cb 0x240c45986f2821b 0xb8437842a58afe 0x1aa424c82a50482))) (q (q (w 0x2cbc03881750ca2 0x3b407885a10d06 0xa9609580450afe 0x2df44ea89391711) (w 0x194424c857f038e 0xfbc375455782ea 0x5d42ab808f161e 0x1aa407a8683165e)) (q (w 0x4d42ea806d0eb6 0x39409582a50c26 0x39600d812f0afe 0x49c076875b0255) (w 0x4dc09985d50c26 0x4bc00d80e50bea 0x3965d786828037 0x1aa4152c4991711)))) (q (q (q (w 0x17d60a081268aaf 0x16362ca858d0de1 0x48a33cc2330439 0x48e198832b093e) (w 0x1302341c5451711 0x1b762c484311032 0x14cc379c1ff0ac9 0x6c4043473789f2)) (q (w 0xc2417e475b8356 0x1d8e55489fa85fb 0x31623b5c0a915cd 0x215447647e383b2) (w 0x65607b81948fdf 0xf3e07582ef079d 0x1c4e23487130cc5 0x115622a830715d5))) (q (q (w 0x1b82127c175049d 0x312c5c4445388a6 0x81c0fc84d8902f 0x20d609985e89033) (w 0x74c30382a3045e 0x8be0978ba7181a 0x20d6303823d1069 0x2204151826f0c4e)) (q (w 0x4bc0e986e513a2 0x1c3c5d3422f845e 0x1af42c7867702ea 0x8bc35b812f17be) (w 0x4cc5d48606845f 0x9ac14f82370bd2 0x20d233bc22f025e 0x73415082a304de))))))) (q (q (q (q (q (q (w 0x8bc37286770c4e 0x11ec5d0422f825e 0x4d4303801d025e 0x11ee11783a70b92) (w 0x2e9c33bc26f04bd 0x1d2c02280470fca 0x181c00e8ba508f6 0x8bc1d385c9026a)) (q (w 0x3fc4d4447b825e 0x3c400c8ba70ede 0x11ec05885f50256 0x4d41d38607003a) (w 0x8be11785c9025e 0x3821d3c3d11221 0x21c04280fd0042 0x145c3344085805e))) (q (q (w 0x7fc4ca40fd8d6a 0x181e1a0840488f7 0x23fa3b7c23913d5 0x9b431347e5847e) (w 0x741e2483584d6 0x20fe2468a80906f 0x1aba430cbc91711 0x1a72433cb890a92)) (q (w 0x1abc3a5888707e6 0xd9a434c0e901ee 0x20d414f4885812e 0x2fc241ac14311fe) (w 0xac420286bd07ae 0x22961a08597045e 0x1abc45288350b91 0x26f43c84835974e)))) (q (q (q (w 0x229e2a286ae914b 0x1b92458c09903e1 0x116a466c77d0296 0x208c3c586b505fa) (w 0x289c45a88690162 0x6940d783d10e96 0x16a43c788cb00fa 0x1df400e81410542)) (q (w 0x9c42a788350d16 0x18c4359407d974e 0x20d435d85e90446 0x19343b1407d80fa) (w 0x329a22dc1a5035e 0x19343b18b89032e 0x189c5d382711792 0x1562318c23f0472))) (q (q (w 0x191c1d18bd509d6 0x165c31881a90806 0xc142e4845b0e0a 0x1f411f82390c4e) (w 0x128c1178ba704e2 0x20d4321848d0762 0x12341d8886080fb 0x1f435e858f0c86)) (q (w 0x156403e890c8ab3 0x181c54184a880fb 0x138439e45598682 0x18c60b28c008b1f) (w 0x9d613a88c30ac5 0x125c5c488a70d71 0x190c1d88bc90d66 0x1fe423489588d17))))) (q (q (q (q (w 0x1aea35cc9b51552 0x164435e80510b2a 0x1a2e345807d0d6e 0x190c249859510cd) (w 0x62c56886b50762 0x2f2431381cf053a 0x14435d8ba704e2 0x1a72313c07d0d6e)) (q (w 0x16543b3849d12a6 0x26240a583d10b92 0x147c0e48a430fba 0x2e9c117815f08ee) (w 0x1f435b80510d76 0x13642738aae80fb 0x78427984e7909a 0x1a2c138807d0c4e))) (q (q (w 0x1be436e407d974e 0xdcc44245c99152 0x1a2e3c280428c4f 0x2ec22d2c4970b49) (w 0xa3c03e86bd1792 0x2a4a03ec65f092e 0x59424d889b1972 0x1f4359465f83c2)) (q (w 0x432b407d8c86 0x92c208469d82ea 0x326a125c1bd037e 0x1046150829f0306) (w 0x19c22b0c5910ac1 0x12545c446b580a2 0xcc416e82348dbb 0x2b9c3624331865e)))) (q (q (q (w 0x1d2e2888bae8e7b 0x8c4516816b0545 0x1d9e1d682f482d7 0x31123bec3a91221) (w 0x31123c5c1c9039e 0xa8414f81830406 0x1fd60a287f4906b 0x10421e6c2b90799)) (q (w 0x97c09e89030ff2 0x2a2a13cc0f104f2 0x1c7a430cc450a8a 0x1752433c337146a) (w 0x12a4434c3410286 0x262422f85750ad2 0x213441a8ab50dd6 0x305463289f504e2))) (q (q (w 0x1fac37844a9965e 0x80c5ee8c45111e 0x70414e8223011e 0x21344fa84e10952) (w 0x2cbc2b9856904e2 0x2e32047cc65182a 0x15a420244a984e2 0x1baa3f5c08f07a2)) (q (w 0x319419a8bf310ce 0xf442b48405182a 0x1b5c3894867811e 0x21a437546d797e6) (w 0x9d414f84690fd6 0x9c463289fb0ec6 0x1942389cb2f182a 0x1c4e2b48713006e)))))) (q (q (q (q (q (w 0x1bac0e686070ba9 0xf44369878b16ce 0x1c4c0cb8867011e 0x23e2b48b2f18ca) (w 0x52c2eac80d17b9 0x210427088350de2 0x30541388573116a 0x2a0401b866d032e)) (q (w 0x15e45978c650e26 0xcba3c5c08f0ad2 0xcdc38f83fb00da 0x113c22487eb066a) (w 0x219c25181d50f16 0x2cbc6328713032e 0x1752227c08f02c2 0x1bc414f84e10282))) (q (q (w 0x11a402886b9116a 0x19b4047844f0dd6 0x1c4c0cb8a81006e 0x15cc2bc856904e2) (w 0x23e6328c15165e 0x2f7409982790c25 0x1b4c60a8b2f003a 0x104200dc08f0036)) (q (w 0x11f2047c29f03ee 0x1d8c118822d09fa 0x6c2a286bf18ca 0x113e60a8b2f04e2) (w 0xa7c08a887d13cd 0x1842bc8a810aea 0x11f660a8b2f04e2 0x1b2456885050d89)))) (q (q (q (w 0xc0c430823f0316 0x45414c85cb17ba 0x151463281430282 0x141660a8b2f0036) (w 0x10444f3811d089d 0x1afc23e81f70a0a 0x2cbc138801b0a8a 0x62c568447d982a)) (q (w 0xc0c0e288610d8a 0x31945c681150b96 0x15e4540801b0a8a 0x9c40e0829d0542) (w 0xa740fb8b2f182a 0x2cbc138847d0382 0x1ae40ea4303982a 0xa8420880750306))) (q (q (w 0x151435f81150ffe 0x65c138825d0036 0x31945978c15144e 0x1d43f8880480eb) (w 0x2a042ba8a270322 0x305459780610af2 0x9c459740758606 0x6643c44303982a)) (q (w 0x214c0a0812a88fb 0x1d400d8545003a 0x2cbc632830308fa 0x11f41f38b4280eb) (w 0x31940cb868d0606 0x6c2a286bf165e 0x8640b887a08a0b 0x5c4413421984ba))))) (q (q (q (q (w 0x86412b837d0bab 0x151434683e70a0a 0x3194181847d0036 0x1a342ea4219965e) (w 0x151410c86590c52 0x3194181847d0036 0xc244fa437d965e 0x11c459e841306ee)) (q (w 0x96c0ed837d1516 0x6c2a28c150432 0x2cbc632830308fa 0xa7c0a181d48433) (w 0x5840b288ab100a 0x96c32c89fb14b2 0xc0c5978c65182a 0x1d74402437d8432))) (q (q (w 0x30542ba86c102de 0x86433085791502 0x6c2a2837d0322 0xe743644219965e) (w 0x1c7c63a874086fb 0xf9e00d854518ca 0x80c430823f06f9 0x88c03a857309c2)) (q (w 0x1d600d85450432 0x158c362845f0fe5 0x172c19c80751156 0x31942ba85690286) (w 0x15e4540801b0a8a 0x1d61f38c150606 0x96c3b18217089d 0xdf610c8303165e)))) (q (q (q (w 0x1b241c5842b0d81 0x26d411c86c508be 0x65c03a84110d72 0xc0c10c83e706fa) (w 0x1afc6328c15165e 0x283a00dc01b0a8a 0x52c04340758746 0xc0e37c88328433)) (q (w 0x18a41ad859b15cd 0x85c05381d70a1e 0x15bc0f381e50b42 0x339a1bec1e70036) (w 0xeac2dc43e78e46 0x141600d8b88889f 0x1b0a061c0c306f9 0xf9a1bec6c7098e))) (q (q (w 0x2b9c32243e783ce 0xe1a263c6510c86 0x1ada2a2c6dd0f72 0xdc2c685970e7a) (w 0xe8c0f383e7014e 0x32fc01b456f818e 0xa743ea8a028b37 0x10dc0c38143100a)) (q (w 0x1bc1fd8129169a 0x279c2cd45a181ee 0x1684195804f0bab 0x14cc1f380f700de) (w 0x131c2b7853714ce 0xc10b81e7014e 0x652027c0c70186 0x257c3e6859b120a)))))))) (q (q (q (q (q (q (w 0xe8c1f380c3042e 0x1e742ef4195809e 0x2cc063804f032a 0x6562ea8052809f) (w 0x85c0ed8c23116d 0x243a263c0c301ee 0x9c463b456f87ce 0x13c263856f1402)) (q (w 0x106c1e28534809f 0x13c15e841f0586 0x13e05980c7042e 0x6c264835b06f9) (w 0x6644f381948167 0x30c07b83e7009e 0x30e2cb8036809f 0x656119843116b1))) (q (q (w 0x8cc0ca834f043d 0x13c0ed81e7116e 0x85e08b8c22832b 0x9b46118117053d) (w 0x194c4458522869f 0xfe44bd8bfb006e 0xd3c11182311272 0x1c5a1a7c01d03ce)) (q (w 0x16b44c08701022e 0x8c410b8a2c86fb 0x79c136834f06fa 0x1e1c63b88b6842f) (w 0xd3e10b81db04e2 0xd3c01cc9390071 0xf9e1a7805306fb 0xf9c41e803712fd)))) (q (q (q (w 0xd3c49c821703b6 0x79c1be822687cf 0xf9c1378263069e 0x8c42bb8194844f) (w 0x85c1a782270a32 0x87408d816a842f 0x1eea113c231042e 0x1e6431a85ab0186)) (q (w 0x246c113827100a2 0x89e10b8231043a 0x1eec2fd8595006d 0x87411387990c6a) (w 0x2c2a1a7c2171236 0xd3c13580b702f6 0x85c10e821b0f26 0x165401b86488437))) (q (q (w 0x86e113821b0daa 0xd3e2ca80371619 0x86c11381670daa 0x8a41a7828c86fb) (w 0x45c208434f845a 0x25c41a7826d04b6 0x86c114822d06fa 0x8a10bc217044e)) (q (w 0x87210dc58909ea 0x4bc48842278236 0xe4c3588b8886fb 0x89e0fe822687cf) (w 0x14641188577016d 0x85c144829c898f 0xa5c63b42898462 0x14642bb80b70512))))) (q (q (q (q (w 0x23f42cd42898462 0x2dc10b851b0512 0xa2611885190aee 0x13d60bd845113a5) (w 0x14427a8b190545 0x85c28c8577016e 0x2c2a291c2890462 0x33045f345358462)) (q (w 0x75c01b85970d02 0x14428d85350cf2 0x225c118829d04c6 0x156c2098c8d042e) (w 0xa7429187331926 0x2dc144805109ea 0x8c428c8577042e 0x148e0e381c28513))) (q (q (w 0x87c0e0806314ad 0x46c47485d30d4e 0x32fc1408b7d07f6 0x224c2b8856d0186) (w 0x8c410b851b006e 0x246457e84008a6b 0xfec291813d190e 0x4bc29a8a4307f2)) (q (w 0xa2401b85911126 0x7410b851b0462 0x85c01c851a8513 0x159c24083528803) (w 0x100423b89d9097e 0x7242c483fb171a 0xd4c140840086a7 0x1aec06d831c86a7)))) (q (q (q (w 0xdc3e0889f099a 0x87c0c084c1066a 0x23f447f812f0236 0x240c62680b7039e) (w 0x85c28d85890072 0x741fc897b07f6 0xe61448353069e 0x146c01c87c9006d)) (q (w 0xff201cc289042e 0x288c48c80370b22 0x146c1fd80390452 0xd6c26540b7842e) (w 0x1f0436486e70d76 0x77c01b85950b1a 0x46c1fc821d03ae 0x146c05b85bb00a2))) (q (q (w 0x2de01c8229042e 0x16ec13e82271155 0x317a0efc0390452 0x12dc580422782c2) (w 0x14c4209861b134e 0x5940b08589044e 0x46c51642278452 0x89c0fe8207043a)) (q (w 0x85c05b81df0802 0x111a05bc0390452 0xf8a08dc89f00a2 0x1594417846f1696) (w 0x13e4318832d0ac6 0x8a43e48cbf04fa 0xbd201cc0b70072 0x7844bf41df8756)))))) (q (q (q (q (w 0x72414b81cf1526 0x89e57c805283fb 0xa261478641051e 0x21ac29b8c9d13f5) (w 0x194c01e829d0f22 0xe8c1d583b30762 0x9c412485df0c92 0x193a14bc1750c76)) (q (w 0x4bc02882f58806 0xd3e0ba863b0002 0x9c44fd83e1169d 0x2a4c1d3883886a7) (w 0x15c41a7835302ca 0x50c2df812f0c92 0xf414e82970002 0xd3e0ba863b04e2))) (q (q (w 0xa741a781fd05e9 0x50c2df812f007a 0x5d431d82710002 0x163c1a342f5852e) (w 0x5d431d827103fa 0x7f40fa880483fb 0x412485df044a 0x82c14781750c76)) (q (w 0x194c08f8bd483fb 0x9c4000812f03fa 0x28d414b81750c76 0x1e9208fc28f0416) (w 0x2a408f865115ce 0xa2414b82f500fa 0x190412485df146a 0x48a08fc20b051e)))) (q (q (q (w 0x242401585670c7e 0x22e410f812d035e 0x79402784f70f7e 0x23a44ab849f068e) (w 0x9e4118858b00a2 0x19242b8803304e2 0x19040ba863b07f6 0x47c31c8641044e)) (q (w 0x28b4138816a8057 0x7962b8803682d7 0x17044c78a1d0cd5 0x17fc54883fb0286) (w 0x79432e869d027a 0x29aa08fc11f0056 0xaac19941e58722 0x6ac59c41fd8552))) (q (q (w 0xd1a113c4350546 0x6ac18f428989d6 0xa8c0bd851c852f 0xbd60a188f88553) (w 0xa8c21a81f9052d 0xa5e1188519145a 0x28b21a7c11f0e1d 0x8c43e685bb044e)) (w 0x8740138cbf0286 0x9e1a78231128a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,102816552321087),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,6715263404610951700495),(13,1982587),(14,1826969),(15,62871485144761566481203340),(17,133605495595214),(18,999917878961627271),(19,9187559513235186131022),(21,5235007534),(25,136354341511296),(27,12281970735),(28,14966775937),(29,623994626214584615929455706284),(30,14429921343),(33,9187577560622870315190),(36,71939277558301698507194507),(39,1121499123834839191),(40,16980582641),(41,16913399854),(46,130307900293291),(53,102816686710944),(58,119304595562528),(59,72843684279018760680095884),(60,1121528263040368793),(62,14362787926),(66,4381515510643743258064598974210183),(68,549504033309048879),(70,1089973374069727248),(71,1026924081147371680),(72,601707171592830304607492587702),(86,12483256422),(89,599233705528525591038957117490),(91,16175063223),(93,8670969627573977489550),(96,67103537422388229656084674),(97,12281847855),(109,9150512881256066572303),(114,73146874852008315455422574),(121,136355683680375),(126,1053959972763656298),(130,70374650413088),(131,8154433759264942268552),(133,8191345248616529952907),(134,310374242490502703344517289643383903584392),(135,465519862336850895076083253388),(141,132504976629838),(143,639039),(144,6789163015433541066887),(145,67103537386355034053369998),(152,9335151511563211866284),(157,122056327962763),(163,74960226931168380869419165),(164,481935743771099215),(166,74962293209714411527602336),(167,837753101829955608),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,9150548929847785488473),(172,873791246241448070),(173,873793445264703622),(174,873797843311214726),(181,136901748514976),(185,12215189671),(186,516155),(187,12215181446),(188,8412683683694915371161),(190,8929061901821495361670),(191,118207634554904),(198,12214788186),(199,1139547611231748280),(202,76171514141193877023252652),(205,102266125508746),(206,4243215040154167599151),(207,128654404575370),(208,128655344099466),(209,1053944577587634200),(218,138548129783824),(219,124806650757288),(225,12349472913),(229,8929061900173704495227),(232,626472622208523650349258932396),(238,8929075414271926919334),(239,531472589483597849),(242,119310367514758),(244,4722911480553876947000),(246,837769598330101906),(247,1089973376620331187),(248,1089971177462849682),(249,102264246067216),(250,102816753827903),(253,990887036516016276),(254,1071978770997993614),(266,131953610063935),(267,14966808759),(268,7674638252319962136712),(269,133605629862103),(272,16376553667),(279,14362001441),(282,1026942225639629000),(285,1139547609419391129),(292,12215066687),(293,4868357717035150229519525099126798),(294,549472143847800858),(295,62266542475474453322645563),(300,55617118610871343442477204),(307,139104597336237),(308,1080943082251624495),(313,1080963973643624487),(314,1139540460647653546),(315,9335052407079487930525),(316,139103523266717),(322,102262836715622),(323,9335174031210683146397),(324,76473745663680669208248497),(325,623994324130717167960246534278),(326,1116991675178483832),(328,1134986278518628433),(331,1121496924542992529),(338,4722915986900672561199),(339,1067478468093370536),(340,1080965076847165584),(344,563012081935450129),(352,62128312754193),(356,100065222320144),(360,1080966173405634672),(361,1121528812863447223),(362,12550815901),(363,8633923006042299834539),(364,8966090515553747280019),(365,9335079424828491792552),(367,9187478466036227449016),(368,549505682912428094),(371,101716369547383),(374,999917325045080206),(376,9335147007963584495797),(378,122059683446929),(379,1085496716705767594),(382,121509860958346),(383,128656552321162),(384,1116994970424639603),(385,72846562308902719162171568),(386,12550774929),(392,1139543212648317098),(397,1135007169977966695),(398,463918595744325646),(399,6789212565475876470904),(400,67103352950441144355512523),(405,936862535504150670),(406,1139542659402473616),(408,589328375662908828270603133070),(413,4169428079254035374094),(414,72544330876517609090138280),(415,4612235521361185693788),(417,136905372663977),(419,9335151511563211866289),(420,8412670175645416308881),(422,8892357580805304238225),(423,12281970766),(424,15368953979),(426,8855378521515850530959),(428,623994626362167588914137374928),(430,396177386931305599133721231439),(432,999917329071677587),(433,1121529913046393045),(435,117661972979858),(436,133055135768722),(437,133055269986450),(438,101166680875153),(439,8892357580805304344770),(443,73148720008358026915692682),(446,88519276724312),(450,517963990832963654),(451,531473140380483606),(452,4464643547224429158422),(453,62129655578703),(457,138554170097787),(460,4787230566592020137043128014463014),(462,74959009171305850418708536),(466,4169243410226689130510),(467,121504625524768),(471,128653062004760),(479,139100368928921),(484,136900540366993),(485,132502762291357),(486,8412715214939821908103),(487,914281307998478365),(489,1085485721589465289),(492,4612167953620597694493),(496,1085492866602901675),(498,16913244316),(499,76170960639791920487252030),(500,98967925956720),(501,4722911481653858361406),(502,623996740801408964641623302176),(503,549504033309188158),(504,62128581632032),(505,481935743771074586),(506,1117021362931638315),(511,819734300173066256),(513,62128312811537),(514,70374918848544),(515,563016481593212990),(516,1121528811051475125),(519,12416393279),(520,1026924081214480544),(521,1982691),(522,1917155),(523,1094496769738989715),(530,8596714223584733315110),(531,136347495669789),(534,35667370430758769427931215),(539,131957033337000),(540,74962293209714411527602344),(541,13087727702),(547,138552290582606),(551,684626314170916880),(552,9335174031211018723497),(553,16912441446),(554,8781713157805590585550),(555,4722915982503162921015),(557,626472922447491476327232839853),(561,73450877491616360816525446),(562,396177386931305599133721231440),(563,837753103238774817),(569,136901010202784),(570,76473745663681218024734920),(572,75264524673627467636293805),(573,136904768463029),(574,129205234262155),(575,1080994218401956012),(576,1085498366912733360),(577,10470006877),(580,1085496717645291693),(594,37783396492999086425473112),(595,9335151512113303224497),(596,139100771713169),(597,76473745663674068514472104),(598,4243165518152532975645),(600,6826092539524871831700),(601,1080981568514555993),(602,851283146125410358),(604,6862999540671202861114),(611,1121496924610199720),(614,66526359715872),(622,8375371309099063795754),(626,128655075270710),(627,76473561196225635374555314),(628,1089989321216409735),(634,5132066196405848931071673605955753),(637,136903694917813),(638,1139547061408850093),(639,9187564045975697359017),(640,16040960227),(641,1135043461982617780),(642,1089941486487584830),(653,1523758),(654,1080965076914274448),(655,132503701921952),(656,4908892834448510652052674541158550),(669,138554706968699),(672,128654740119690),(673,75264524673617570420850857),(674,4908660073610352626157795536257046),(680,7600635086198767337519),(681,4722915986902551748670),(683,599225243416750193356694863919),(684,626454181883344853116773466129),(686,495439394686246926),(688,68725382578205),(699,15369437304),(701,8892402627796627038377),(702,963870386017198219),(703,16241320050),(704,576510785988329501),(706,4243142982560129671193),(707,39881018436209064592321533520886038590),(710,16241401970),(716,837769598262837394),(718,80273610948710),(719,85768752554011),(721,9150431837357522288792),(722,3800308532600855978026),(723,837755300987322429),(724,139102986281120),(725,1080944184179867760),(726,139104463233197),(727,16644055130),(728,1094478076094898346),(729,9334894762398550466684),(730,131951865233501),(731,702641815480746012),(733,139100503318688),(734,136355885244595),(738,1139513522478481561),(740,616567892931473456132844437673),(750,684627416971264024),(762,122056126701718),(765,1116972981198831736),(766,136905439977641),(769,1053922586415644778),(770,65289927079803932852248712),(771,576522880884670481),(773,810742502202245148),(780,73449032767664997121982584),(782,9298086840444423741521),(783,549701901440111325013126791222),(784,837749804301860922),(785,623992508675596551167242788890),(786,927821796849270862),(787,121510397894811),(788,80273610948698),(789,580990743364321294),(790,68725584363552),(791,1139544311153000629),(792,9335174029561348718773),(793,47833453879321),(794,103366643605651),(795,1135006073687965820),(798,851282596369686674),(803,76473745659147929032982698),(805,1089993170043920519),(806,1139547611231781052),(815,1094507216642728117),(817,76473265980763713637466300),(827,102815746990234),(831,8855486616153982566550),(833,4722897970854976249918),(837,41377170878458687751457939011954073638),(839,5111783787106347393113879137878188),(846,100066296062006),(848,134706416476306),(856,15705161839),(858,1121528810581229622),(860,9335137971623983227052),(872,1080962878159519856),(875,76473450493254742536847536),(876,128655075237994),(878,4722915986902283313214),(882,102815948341393),(889,1139544860908789941),(891,16107815023),(892,1026942225639678146),(893,896281202939060246),(894,1966191),(895,3800470679781707800623),(897,1117024659184681049),(898,12617908381),(899,481918149437308975),(900,8412692696941886718105),(901,12482764855),(902,118761685926038),(903,12281970750),(904,589328375662890811123247399054),(906,8781623074816718921863),(908,65427116589088),(909,14832705692),(910,15704998011),(912,16108044399),(913,1121529364296949929),(914,136351656632407),(915,136353804632183),(916,16644489335),(917,481917598943272974),(918,118208238657678),(919,8965991420966902775942),(920,136355549028442),(921,1121530463741477031),(922,16174997711),(923,1139547609688113333),(924,837771247731761298),(925,139104596893867),(927,1139547611231568050),(928,15772401871),(929,14429659278),(930,623997044324153975003920916496),(931,1053955574717079606),(932,6715335503443319767094),(933,4722915985253485469751),(934,132503500562592),(935,9335043381186522153100),(936,16912957563),(937,1134987379708313724),(938,837755852756664378),(939,544997684231397393),(940,9297996783847455588508),(941,7674696810111240904840),(942,6530642832140206948390),(943,132503768899729),(944,132503702012077),(945,8929070911222122463402),(946,16980418780),(947,4464643538427195088921),(948,35667554709024130031992854),(949,4243161012903638130713),(950,819735405792378934),(951,136905507012789),(952,1135024766056366199),(953,102814740168732),(954,1121530462063755417),(955,9187573042176412975271),(956,999912927468404875),(957,999912929280393355),(958,576527278931632160),(959,66528238559257),(960,118210050654355),(961,8892389111500119351435),(962,8375353294700285845542),(963,16980418748),(966,999887088542490771),(967,999901932352118931),(968,1139547611231617208),(969,102816686686381),(970,16309330098),(971,139100771729562),(973,132506923327674),(975,837749804301860987),(976,102814740168794),(977,122060220686486),(978,12214550591),(979,1818735),(980,1139547611231699122),(981,4464503913093844484121),(982,131953878589552),(983,1139547611231748312),(984,136351656714294),(985,4280162589091381600311),(986,139104395567264),(987,117661167575174),(988,133047752777811),(990,121508115734677),(992,16644055142),(993,8928800659505587011646),(994,11275657350),(995,56825306493165181198278796),(996,16644964481),(997,455612715245090992391564951686),(998,16711983288),(999,1085498366644265136),(1000,136351925100664),(1001,1071985917487980717),(1003,819741454247182390),(1004,9335174016363987919017),(1005,102266997989527),(1006,1116994424628682904),(1007,517946946456313882),(1008,463901001410535438),(1009,36876480659243698424832029),(1010,16711491729),(1011,12416630951),(1012,100061598310439),(1014,1103448436743397464),(1015,8191327264458147479752),(1018,65289410557456870878118033),(1019,1135037413930401964),(1020,102816753819802),(1021,3947882487389488463886),(1022,1053945129088532618),(1024,6530642832140206915598),(1025,455615435328185125307208048783),(1026,139100771778736),(1027,8781650092566125043851),(1028,8892330556458291216526),(1029,6641602578040793268257),(1031,68727262109756),(1032,9335137998015013822650),(1033,963856092365529116),(1034,1053959970750283865),(1035,72543149811963949249708079),(1036,133604757184693),(1037,1139543212648267957),(1038,1026942225236975816),(1039,33249260347934903093248014),(1040,113259362074705),(1041,113810192121991),(1042,1116994972370542650),(1044,517963990765592601),(1045,35667111987164711735410735),(1046,133605830647955),(1048,517946396499173414),(1051,1004422028278268104),(1052,139102986346675),(1053,5571448169104933314598),(1055,7584211006),(1057,8191322758109472145551),(1058,131955220938833),(1059,601702334265841999153923293240),(1060,1099011914909532372),(1061,15235530959),(1062,139104597278907),(1063,8744553898448700424272),(1064,1071978771065200835),(1066,122060287959235),(1067,8966144558197707735208),(1068,563012083009585200),(1069,132507124932816),(1070,68916963067816319242567830),(1071,68916963067816319242608790),(1073,6862873409089941487648),(1074,999917328870744214),(1077,1139547609419415733),(1078,7379494858986439647366),(1079,9298280542513911234761),(1080,4243233079294842822703),(1081,70428304345846849644978223),(1082,999917325514842247),(1083,1121530463741739208),(1084,136903694557344),(1085,9335151511563212128460),(1087,396360202146021393),(1088,12148146336),(1089,131953543348368),(1091,113810192146567),(1092,8117346603139205333132),(1094,1080966725309087856),(1095,1139547607473193129),(1096,102815948423322),(1097,12349448352),(1098,133603750527158),(1100,76473450493254742402777292),(1101,16175194339),(1102,1139547611231781084),(1103,136353267327054),(1104,999912927468404881),(1105,810742502202146832),(1106,626472924476817982466171535513),(1108,136905573990569),(1109,1139544862318485692),(1110,563014831990071358),(1111,1094498968359362743),(1112,1089987120515678387),(1113,563017031550353470),(1114,139104597409979),(1115,1026919683100868776),(1116,9334894775594703487126),(1117,139104597278893),(1118,1085498367919587497),(1119,1139544312226742453),(1120,103366442328217),(1121,134702725243050),(1122,549707644280561925062374015110),(1123,1094478076094898330),(1124,1116991675178483841),(1125,999902483919929483),(1126,842274845412696188),(1127,131957100494959),(1130,576529477887787088),(1131,1085496717980573866),(1132,131953610121328),(1133,4722929499901061333083),(1138,4501487489728901693519),(1139,133055739748507),(1140,136901815623856),(1144,549489738181656602),(1145,9187505488733570433170),(1146,4706014259679983407852216439144582),(1147,122056529330315),(1150,132503433453728),(1151,12349415569),(1153,16980050077),(1155,999912927065718923),(1160,70374918914080),(1161,130307900334302),(1163,16241836151),(1164,16912711773),(1166,122056126611489),(1167,16175161566),(1168,1117025210820075649),(1169,8781650092566125297799),(1170,44131105699797614385815567),(1171,1949903),(1173,8191327234217752035463),(1174,16711590045),(1175,968380584526274698),(1176,819734305005428752),(1177,549489738181656650),(1179,1121528810917257389),(1180,16913465473),(1181,113809990828177),(1182,4243215057748501389391),(1186,136901480038566),(1189,16913244361),(1192,4888650044064862661540323073261762),(1193,576511335140163601),(1194,16175161559),(1195,101167352135857),(1197,136905372278944),(1200,47834259185689),(1201,133605831123122),(1202,136353871749248),(1203,8966144563145510060200),(1206,626472924476808980763803721880),(1207,8892402629447505019053),(1209,11611119761),(1210,73450176591902205642440883),(1211,14564352151),(1212,128654404575375),(1213,136353804386393),(1214,4169428061659701846030),(1217,15973228699),(1218,102265051635847),(1219,8633733831765856927850),(1220,139104060407995),(1221,113261912449102),(1222,10737918001),(1223,16175055055),(1225,136899734585360),(1237,544757697290793403921059741836),(1239,8781713157805590683853),(1240,9298212923638247186507),(1241,5756041755717075517473),(1242,139104060121269),(1243,9187505488733838868674),(1245,101716369547318),(1246,9187505488733100589209),(1247,909391),(1248,118761685926041),(1249,9335079443521531822237),(1250,1949911),(1251,9335174031211018780849),(1252,76171514199768713148104873),(1253,8929224049554385174726),(1256,132503768924305),(1257,8929061902373466046630),(1258,136901010129049),(1260,1085498367919333552),(1261,576508586428203033),(1262,1139544311555875029),(1265,963883580156223566),(1267,139100771664026),(1268,544997684231462937),(1272,136904768684185),(1273,76473745650139080577949864),(1274,1139539913106481325),(1275,1139547609687875765),(1276,1053910490579599466),(1277,8929070911221921120426),(1278,5132056293491953151427970235547828),(1283,1121523865061089449),(1284,837769594638655542),(1285,102816485294234),(1286,819754099772031030),(1287,62128313196576),(1288,8781708649256550088842),(1289,1139547611030290645),(1291,1121528814004134022),(1293,139104597401773),(1299,139100771729578),(1300,1695855),(1301,132506050838651),(1302,136901815623840),(1303,133605831155925),(1304,100063142338614),(1305,119311374639250),(1306,1925327),(1307,100063007858742),(1308,113261912383542),(1309,12214722614),(1311,1094478076094881962),(1313,139104395657389),(1314,11812544665),(1315,92919471218833),(1316,103366241026201),(1317,12147990681),(1318,1094478076094660755),(1320,851280396406726710),(1321,1121529913046163637),(1322,70428120319816607574114498),(1324,1103514961828012178),(1325,999912927468429451),(1328,873796744135131270),(1329,8966135548799832473746),(1330,1139544860371943580),(1338,999887088743727243),(1340,9335174031210683580598),(1341,1071985919098724522),(1342,117659958960218),(1344,507950),(1346,1135039055009611808),(1347,134702792351920),(1348,837768498281513018),(1349,98967590600794),(1351,4353895520541424082966),(1353,1053945679448522924),(1354,12617908377),(1355,1044952773643403353),(1356,9335169527061367193780),(1357,131953543487632),(1358,136904567341208),(1361,139103456174248),(1364,102816753819818),(1365,122056059527303),(1366,76473487157030168680571050),(1367,121510397894802),(1368,1139544861848199306),(1371,76473745668169972097417368),(1374,963872585039945786),(1375,85772107890721),(1376,1085467577835462710),(1378,1080977172481056822),(1379,508963937866612783),(1382,819754100107386934),(1386,84122774093878),(1387,999917325514940563),(1388,73450434864344629054169222),(1389,1121521663957368967),(1392,129207851794603),(1393,119311374590104),(1394,11342651537),(1395,517963990832963606),(1399,9298276039463032750258),(1402,9150431837357253959832),(1403,8929061902373466046632),(1404,1974479),(1405,139100503318704),(1407,927827294809628700),(1409,12617883793),(1415,132503500431505),(1416,132507124932784),(1417,1135020364117237831),(1418,101167351849095),(1426,85772108693537),(1427,1099011914909589718),(1434,1080949682677350433),(1437,1134990678645514273),(1438,1090000867967975594),(1439,102264782938136),(1442,68915671629080378624761991),(1446,136903225057464),(1447,626472622208523650349258932401),(1453,1121521114201645228),(1455,819743103312715800),(1457,810742502202212376),(1458,1053941280395296874),(1459,1026919682631098536),(1462,927840490828922958),(1463,136355146326136),(1464,7600896313670597541946),(1465,102266795712559),(1466,15704383535),(1468,8006841801074392891543),(1469,4908880454141202072609517921779846),(1470,16979959953),(1472,1103507265045233832),(1473,70374918914128),(1474,98967590600806),(1476,576527830432464958),(1477,132506722099345),(1478,12617908369),(1480,299617156619161784526542594073),(1481,7932973744041330139274),(1483,16711983320),(1484,128656685785135),(1490,999887088743817363),(1493,122058811334813),(1495,576527830432464955),(1498,1094498968627724434),(1501,136905506881717),(1503,4612235522460697346107),(1506,1085497268340654256),(1508,14362787959),(1509,121510196510876),(1512,576525630872182843),(1514,1139547611231649980),(1515,100065759649816),(1516,1139531664621772981),(1520,102266796204086),(1522,596758433233548811791408177292),(1523,549472143847866410),(1524,4501523500931586908202),(1525,5132066197312469211528637899882534),(1526,1139544311153205436),(1527,950361788171845811),(1530,851247403742150682),(1533,136355683942519),(1535,626472924476817976968210743453),(1537,38690090848697359412887599),(1538,121503618818080),(1539,103916131229862),(1540,40212919856297233820629624792371552270),(1541,537328847096122237376208683148),(1544,16913350779),(1547,1094503366674235538),(1551,16241320023),(1553,102816686645402),(1555,13825335343),(1556,1004406083547447457),(1559,8154420235271450837128),(1561,9187577548526832779416),(1562,75264192524147749270519960),(1563,1085496717980688557),(1566,9335174031210079502548),(1567,626472924476817989062301679784),(1569,5276264235127957438502),(1573,131955220668463),(1578,15704481894),(1579,927827295346475041),(1580,4501415414540529975325),(1585,1116992773615968284),(1586,16242262139),(1592,977344347165614102),(1594,14966014030),(1597,626472924218563568183016915128),(1598,131957099815024),(1599,138554572234864),(1600,1134992875588280352),(1601,508956790973792285),(1603,1135024764043100249),(1604,8633783376859517468778),(1605,76171219038350535755800752),(1606,8707921672963121193146),(1607,9003105606937009922230),(1608,9003105606937009897652),(1609,9335174031211018780839),(1611,12617973913),(1613,1026919682966642856),(1614,1049464069583937707),(1615,12214788211),(1620,76473745663670771791626391),(1621,1053944579600900150),(1625,1053955574985613390),(1627,1139544862251368629),(1628,1094498966950027442),(1631,16913399937),(1632,8855491099955487432747),(1633,563012083009323025),(1634,136900540342417),(1638,563012083009314833),(1639,563012081935835168),(1640,83569729544279),(1641,927820694115704847),(1646,8966135552648190288023),(1648,16980418772),(1650,9298212957725321977899),(1653,9335174031210079256727),(1654,113262180917326),(1655,74961592138866218084008086),(1660,1080994214576455824),(1665,13356040359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f240138143052d 0x165c1a74027869e 0x87c65489d2844f 0xcaa14bc22d02c2) (w 0xb7436285b5079e 0x1a045bd8119169a 0x1c1a05ec0bd0c22 0x13dc05e821d03ae)) (q (w 0x324c50382630506 0x2a04154829d0e66 0xa5c0b8817b0302 0x1a9c34087410dc6) (w 0x8b4013811f044e 0xd3c3e4834f197e 0x4663e4834e817b 0x2bdc14089c711d1))) (q (q (w 0xd3c65f832d0da2 0x46411880bd004e 0x32da013c34f0b2e 0x301c14f40bd89f2) (w 0x72418f41198452 0x9a08cc1190546 0x24e40194227931e 0xa5e2ca85d6845b)) (q (w 0x23f43da85bb1191 0x46c01b42a980a2 0x9c08f8a81044e 0x9c01c870e804f) (w 0x8a44ab4027823e 0x48a0edcafb03b6 0x308c58a898918f6 0x5ec68187c5035e)))) (q (q (q (w 0x255c027821f1172 0x23a42cb86a70d2a 0x1e1c1a787c90462 0x89e013821704e2) (w 0x89e1138cbf069d 0x13e4a2804f043d 0x226c66e42298462 0x1f340288195043a)) (q (w 0x89c49b82290eee 0x162a18fc231004e 0xc7e013831f042e 0x2d1418f87230f89) (w 0x8c43e68229126e 0x9a114c227004e 0x263c44f4027842e 0x89c11480270066))) (q (q (w 0x55415688ae804f 0x594556422782a2 0xc7e038812c8453 0x3042196c2230419) (w 0x25945da434f84e2 0x3d4608864d082a 0x2a4c0d488c70ad2 0xd4e632834f0b62)) (q (w 0x211a153c41d054d 0xbc21adc38706ae 0x152c2e842f184fa 0xd4c38e43918b86) (w 0x73411e829a86a7 0xae0158a808763 0x13521e7c3f9082d 0x86c59343fd89d6))))) (q (q (q (q (w 0x52e0a583b08437 0x241a176c3f905d9 0x4e45d243b187f6 0x100614785a48273) (w 0xc7a20bc5970c0d 0x21fc08f431f87f6 0x12de0ba87fa886b 0xd62181cb110605)) (q (w 0x215452a435990b6 0x132e3c386628983 0x207a291c23f0a85 0x2e5c61f4535892e) (w 0x15be28786828a87 0x212170c50905c1 0x144c36e4085828a 0x166e0b286b88b1f))) (q (q (w 0x300a22dc1ab08b5 0x215406045a18b26 0x16962488bbe8183 0x7922dac56b0e89) (w 0xaf41e641e58052 0x148e0af8522879b 0x14d20f4c59303d1 0x126c44c4535851e)) (q (w 0x175611589f28b7f 0x16d22d2c53f0b49 0x8dc00345b580a2 0x8941ad4607847a) (w 0x6a43268b6f075a 0x15cc2b48255033e 0xd4c27280a918ca 0x289c60880f7075e)))) (q (q (q (w 0x67e60887971822 0x67e0cf834f1529 0x67c0d2834f1525 0xe0c60b8c64833f) (w 0x1c740cf826101ea 0x95613884e6833f 0xd6e34685490d25 0xb142b283130c99)) (q (w 0x9c43d0825c875b 0xe72273cc110e3a 0x14642b98ab109c2 0xe7602583af044a) (w 0x25e420887b51105 0xfe43a181411556 0x1e54273839d075f 0x1394632819f00fa))) (q (q (w 0x9c412e8a2706a6 0xeba1cec71d1822 0x105441643af84e2 0x1f43ca83af0c06) (w 0x12c6328353033e 0x1c74513827104ba 0x1f743c9404b9822 0xe742a4804b1526)) (q (w 0xd4c608871d04e2 0x10543d4404b8a32 0x30440258b6f033f 0x18c0df404b98ca) (w 0x14e01b805286a7 0x85c1cec0370a35 0x175a1d7c5950066 0x16542b6855d0286)))))) (q (q (q (q (q (w 0x50c06d44e785e6 0x1b242ca831909ce 0xcc154891f0dce 0x2dc11680270ca6) (w 0x1bb40618652845b 0x1952061c3af045a 0x18ba116c1c10e56 0x6cc5f242a984fa)) (q (w 0x1e1c16d43af8362 0xfc08742db84e2 0x18542c9861089cf 0x1a042c986848c27) (w 0x30c11884f48b27 0x131c06144f582c2 0xa8c2dd84f5098f 0x2a043268c088b77))) (q (q (w 0x30c1188165035e 0x186e0e085710ada 0x16ee06182310b75 0x2a02317c0630ba5) (w 0x174a31dc02700c6 0x18ee2b8863b0286 0x111444e80231865 0x13ac2c584a119d6)) (q (w 0x9c18c821f13a6 0x1ada10fc0c30462 0x9c05380c7151e 0xdda31fc3a30ad6) (w 0xf1400582b90336 0x128431f852102fa 0x156c2098a070b16 0x324c0b8818109ee)))) (q (q (q (w 0x9c18c821f0e66 0x23a436d80390462 0x50406184c709ea 0x186c14e40398b2e) (w 0x30c11880390502 0x175201cc5970c76 0xe6061803902c2 0x20140b688011501)) (q (w 0x8c431d8039009e 0x165c2b8856d0186 0x16ec65f4039997e 0x8c401c816b1126) (w 0x18c19d40398186 0x5f601c839c82e3 0x87e0618231100a 0x128459e847d05f9))) (q (q (w 0x131c2d881af1312 0x5ec2c581db1936 0x5f40278271042e 0x15dc0138319043e) (w 0x5f606182310a32 0xe60be803900a5 0x14e08288b3190d 0x2d343fb89570985)) (q (w 0xe402882310572 0xdec5bc417d8186 0x285c067853102fa 0x247c0ca821d05a6) (w 0x13c49b816b168a 0x14411885190aee 0x33e01c80b70186 0x5ae03181430bb1))))) (q (q (q (q (w 0x1ba20bec91f0071 0x1a1c0b5817d096e 0x33c01c80b700a2 0x30c11882a3004e) (w 0x6562c8803682fb 0x6f20bec16d02fa 0xdc0ca857102d6 0x73c2638409145a)) (q (w 0x5b40be81c10392 0x126401c80c300a2 0x2dc48f4037804e 0x5ac11640b78072) (w 0x17f40ee8119053a 0x8c44a280270a32 0x1440ca86e90d0e 0x1862013c0c30072))) (q (q (w 0x8c428c81c9039e 0x1c1a08cc0390186 0x9c08c88e904c6 0x65434380b70dd2) (w 0x75c067803900a2 0x146c0618037128a 0x18744884027819e 0x2cc3dc4037820a)) (q (w 0x1f6c26c40398992 0x12fc64e84ba8167 0x2de53d846b08aa 0x2e22061c53f0ce1) (w 0x24c42e740cf8a16 0xd940f584de8233 0x16444d886ca82d7 0x1b820b6ccbf0236)))) (q (q (q (w 0xf5419f417d8636 0x159c427829c832b 0x776127867483b7 0x140a05bc0b70b7d) (w 0x145433e421786f6 0x6cc44e421d8cae 0xfc44c5421f97aa 0x5160a28604845b)) (q (w 0x1fa2118c3d50d59 0x30e229816f0186 0x3152118c2310d3d 0x1524367424f82de) (w 0xd3c38e42d38d7e 0x201425784a08637 0x1c7460882230b16 0xd3e1278a80867f))) (q (q (w 0x12c0f384e50af2 0x84a1bbc71d0036 0x15cc2bc8a81049e 0x29c0f384e503ae) (w 0x1c7402583f90736 0xc6c2b284d10036 0x93e00d804b1822 0xb3416283131169)) (q (w 0x29c1cd839f09a2 0xd6c2b985790426 0x79c27283f903ae 0x10544ee82d30e3a) (w 0x3044025824f0046 0x13942bc834f0036 0x1c7400d804b03ce 0xa840c188b6849f))))))) (q (q (q (q (q (q (w 0x2dba169c5a9053e 0x30445ea85650fda 0x15e4196431b8036 0x79c27281d70ae6) (w 0xd3e38e801b0096 0xf441a7837d053d 0x315463e85690636 0xe8c608871d04e2)) (q (w 0x83218dc377049e 0x15cc2bc8989067e 0xddc0f384e503ae 0xfe418d849d0046) (w 0x6c38e804b1822 0x14d2106c3f90b16 0x4dc082431b80c2 0x195c2a3866c867f))) (q (q (w 0x19cc2a38696869f 0x77e2b981de86ef 0x27c21beca090ce1 0x1be44a8439d937a) (w 0x9c03e440986f2 0x1afc2a6867a88ab 0x5bc11f8bea8977 0x2a040db80ad0816)) (q (w 0x9c13e8a7917c2 0x1c742b985750af2 0x10dc23d44bf8036 0x286c25f443782c2) (w 0x12fe00d84eb0e3a 0x12fc53283791425 0x88451584bb1386 0x6da25dc01b09d6)))) (q (q (q (w 0x6de1fe873f03ee 0x8c676842d08a9 0x102c222844b067a 0x15cc2ba822b14f2) (w 0x1c7405684291456 0x8ae45484ab0036 0x12aa25fc71b0975 0xaf41e0823b0486)) (q (w 0x2ffc11587ae8487 0x13ac11084bb057a 0x193425f871d08e2 0x2a4547422b8036) (w 0x2d6c1948be119da 0x115442484450896 0xe8c17182dd0772 0x2b41218b3f0456))) (q (q (w 0x12fc5ff871d08e2 0x13ac11085730c9a 0x12ec15e82bb0036 0x6c11f84aa8457) (w 0xa0416ec55f136a 0x8ae11584bb057a 0x63c15ec2e90f21 0x1d4400d84bb0456)) (q (w 0x229414382428457 0x1932121c2b90e36 0x19d2194c4710fa6 0x115433e82cb07f6) (w 0x20da222c22b07f2 0xfe411d83790782 0x2f8211dc22b0ea2 0x77e6198b5b03be))))) (q (q (q (q (w 0x13ac10d83f908aa 0x2cfc00d822b0ea2 0x77c59f423b8476 0x8ac10d83f908aa) (w 0x5044ea41df8036 0x12ac2e4845103be 0x162438e83290476 0x1d44275867b0ce6)) (q (w 0x77e222801b0456 0x2a8a11dc01d0455 0xb72222c4eb1152 0x11141bc83e3050e) (w 0x112c326823b1866 0x86c0ef83090e3a 0xfe433d875109d6 0x25820efc01b0456))) (q (q (w 0x2f8411f81b706ae 0x90c59f8c3316b6 0xfe422a89c3050e 0x8ac10d84190e3a) (w 0x6de00d84eb0442 0x2a2c2e484511489 0xc241e2832904fa 0x6dc53283e30e36)) (q (w 0x8841fc858906f2 0x13ac10d871d0832 0x77c2a6801b0456 0x22a4551821a836f) (w 0x6c0db84eb0456 0x11c411c854283bf 0x1e4445481df0c9a 0x6c275871d036e)))) (q (q (q (w 0x6409541b78ea2 0x13fa0efc12f0162 0x11a421b422b88d6 0x20e423d804b05d2) (w 0x8ee5ea889d0e6e 0x108c16583fb19d9 0x102c2b98575015a 0x11bc4de842912da)) (q (w 0xfe422a8221113a 0x8ec25588a90a5a 0x13ac0db8765043e 0x63a121c01b0ea2) (w 0x8ec2558243047e 0x1d440db8765043e 0x25b211dc71d0036 0x26f44db823f1226))) (q (q (w 0x13ac11087651152 0x227438e846f0476 0x8ee0db801b0ea2 0x7fc23d82bd086d) (w 0x1c74234823b0956 0x87c44e8bd50eca 0x6de00d81b70ea2 0x1f4211dc8450209)) (q (w 0x443cf4243836e 0xf4a143c00d000e 0x1274166836f0092 0xaf601385a28093) (w 0xb762e7831d0b8d 0x22a2194c7271711 0x307c28243d389d6 0x9c14185a28847)))))) (q (q (q (q (q (w 0x11161e984aa886f 0x2b62225c2030de5 0x208225dc00507f2 0x24440828aff07ae) (w 0x4f40a18afe897f 0x97c0f08410898f 0x8e403544c984ba 0x2e5c0ff84aa80d7)) (q (w 0x7fe5ea879107a6 0xfe41af83b70735 0x13961ee8bec876f 0x39227acc8f0a65) (w 0x245c1148c650b1a 0x3ec53240e5890a 0xdcc04c873904be 0x87c27583fd0f52))) (q (q (w 0x14043ee82a101ca 0x11c40d981af0352 0x15945e584d481cb 0x7fe10f81fe89ab) (w 0x126c23489af0b7d 0x140e1358a3e89ff 0x140c45b8451111d 0xb8228cc4eb04aa)) (q (w 0x2c409245218a7e 0xce419f452d80d2 0x150e24b8a80867f 0xe2266c3a90999) (w 0x276c35b40398036 0x2a04282848d0be6 0xc244914505823e 0xfdc3a04549861a)))) (q (q (q (w 0x17ac29f85f887ef 0xbec40384588abf 0x16444fc4565893e 0xe8c38c45778b2a) (w 0x31405f85fa8b63 0x3bc03281248b77 0x16fe1058728824b 0x522e4c0b50be9)) (q (w 0x2fc062817f026e 0x2f5c1de89c08bab 0x1ca428b807d0266 0x2cc29946058416) (w 0x217c1b784ed0167 0x326a30cc3f90df2 0xb1424082f70456 0x127405984ed09de))) (q (q (w 0x14cc3ed84da8167 0x2e140e484808457 0x8ac27684ef058a 0x2cc20a83590862) (w 0xe5c1cd8051059a 0x8c30c849d07f2 0x1ca428a86cd0d22 0x1f4288857f048e)) (q (w 0x54a059c20b0a2e 0x7245c281e300de 0x1864198841509b6 0x26dc2a48303048e) (w 0x1024293843107f2 0x15fc011849d0d22 0xee428a86cd0a22 0x1ca4059851700fa))))) (q (q (q (q (w 0x15940cd41e38416 0xc4c0f182f70912 0xfe430c80b3136e 0x145434886cd048e) (w 0x145c03e80230e52 0x2ce288857f0416 0x66e2a489b70e29 0x12440e806f065d)) (q (w 0xd7c1b7819b0b3a 0x8c24e80b306ca 0x15fc28b807d07f2 0x145434886cd0a22) (w 0x1f2024c20b0e52 0x2ce10585170e6a 0x66e218857b0a6d 0x15fc0cd8bbb1709))) (q (q (w 0x145410587290a22 0x6341ea88e48337 0x226c36c809106ae 0x7fc370819b0936) (w 0x14442bf83f90ae6 0x1f405986a3048e 0x82c39480490a2e 0x264c30640918a2a)) (q (w 0xf542d8419b826e 0xed423a86e1031a 0x2441dc85110afe 0x1ca4024851700fa) (w 0x18320f1c5150416 0x8ae09b81330b6a 0xef45eb81e3025e 0x1ca428b807d0122)))) (q (q (q (w 0x2f5a048c5150416 0x82c39485150456 0x7244ea41e3825e 0x247c1f986d88457) (w 0x2cc35183f907aa 0x87c370851700fa 0x15fc39480490122 0x2ce10585150a22)) (q (w 0x2cc2cf827f0e09 0x1454105818d0392 0xd7c3f740918122 0x2ce1fc82bb076a) (w 0x2eec1a1822b1709 0x15fc28a812f03c6 0x101410587290a22 0x15ac0ff86e107aa))) (q (q (w 0x15fc39483350092 0x145410580910a22 0xef40f181048093 0xcd42b580490746) (w 0x145c03e87290122 0x126105818d0416 0x9040d680a30221 0x1c1443c829f170a)) (q (w 0x9fc5c24091827a 0xf3c09e809110f2 0x145c03e80230166 0x14442bf84ef0a2a) (w 0x15520f1c20b0e52 0x15ac27081e30b4e 0x6341ea82470ae6 0x1f401181ff0dc2)))))))) (q (q (q (q (q (q (q (w 0x1ca4288857f0a2e 0x1dd20f1c5150416 0xfc40998bd70482 0x145c03e85150c1a) (w 0xf54394804911b2 0x242115c20b031a 0x2e14260827f06ca 0xfe45dd88a90a5e)) (q (w 0x1b840f1822b0166 0x145c03e802303fe 0x82c39485110afe 0x632048c5150d46) (w 0x236419b83a311aa 0x2442b586a30092 0x66a059c5150416 0xef45eb85150266))) (q (q (w 0x82c28b807d0e52 0x135c23d89748337 0xe2c20a842907fa 0x2f54275845f08de) (w 0x26dc059817d113a 0x1f435180230122 0x91c288857f0a2e 0x82c394804911b2)) (q (w 0x24628a86910d9a 0xff426b83650c79 0xe9c44e40b389d6 0x15ac059841508de) (w 0xe8c288857f048e 0x1b3428b807d136e 0x82c39485150d22 0x1f41dc83b5075a)))) (q (q (q (w 0x145434886cd0a2e 0x1ca4288857f09d6 0x212c27a40b38416 0x1f41fc80b303c7) (w 0x13ac04882470a2e 0x82c39485110afe 0x2cc0cd81e28167 0x91c28b807d07f2)) (q (w 0x14442bf84eb0122 0xa2a059c20b0e52 0x127c19e871505f6 0x14bc16c82e5082a) (w 0xfe443b84f51152 0x14442bf851700fa 0x82c3948049048e 0x2cc04885150d22))) (q (q (w 0xe8c0cd891083c7 0x6342b583d503c6 0x145405986e10416 0x82c46d818c8337) (w 0x2cc370819b09c2 0x66e2b585730a2a 0x66c23087410db1 0x236428b807d07f2)) (q (w 0x2cc37080910092 0x2222024c20b0a2a 0x29d202dc13d00b6 0x24644994091827a) (w 0x4385869c8167 0x78e5b9851a8337 0x50c48c89530591 0x15c40cd812f027a))))) (q (q (q (q (w 0x8ae013811f0a9e 0x2612145c3f915ad 0x314095812d027a 0x4f414542cd87f2) (w 0x153c2c8805285b3 0x19b2172c22b0a7e 0xbde328828f004e 0x263c35443038f86)) (q (w 0xcbe24684990dd6 0xc0a100c2010211 0x194400d83fb065e 0xbdc2bf801b0aae) (w 0xb3217bc58d0ca2 0x139c09442cd80e2 0xcbe0b784b68607 0x1772198c7410419))) (q (q (w 0xcf609d88750516 0x17ca1accb5f1711 0x16542cb85f700a2 0xe2e2c885f906df) (w 0xd660138bd706b1 0x17bc1ac84970bbd 0x4a407b8b3f0716 0xd6643a85dd00ca)) (q (w 0x179c24c86051711 0x49c03680970bbe 0x1e0405f8b3f0256 0x2d7c2f085db06b2) (w 0xd661c5812f004e 0xe5e09784170b71 0xeb631384d11099 0xe21f9c5970cd5)))) (q (q (q (w 0x307c17b879703ae 0x65c39d84e100fa 0x197201cc0270452 0xe5a202c5c112a6) (w 0x2e2410a87a51052 0x1f42028c1f05ee 0xe5e0978c650e42 0x165c204c8290d89)) (q (w 0xc141cb83f306de 0x65c2d682f700fa 0xa7454c824107a2 0x9c43c38411034a) (w 0x8a40d4898902ca 0xe143624397804e 0x2e241b785970756 0xf8c1868123058e))) (q (q (w 0xc6408f8115022e 0xbdc01c80fb072e 0x16b4390807d183e 0x1e1c208819718ca) (w 0x90439d898906fe 0xa740b281a91532 0x9c40138229034a 0x6942758af48073)) (q (w 0x65e13880270e76 0xa7c150845b0b45 0x8a60b28271004e 0x26245ea8cf915e9) (w 0xb1e0af8271004e 0xf8c15a892b0e5d 0x158c38d84f10786 0x9040d787bd04b6)))))) (q (q (q (q (q (w 0xa8446584c90822 0x50413c85a9053e 0xe40b282710f0e 0x1f24488430d803a) (w 0xb1c32683d112f6 0x201452181c7035e 0xe41868229025e 0x99c1fe422984e2)) (q (w 0xeb4114824509d6 0xc340cb889104b6 0x9c0b2815f0072 0x113428c403984e2) (w 0x13ac326813114f2 0xe41388787004e 0x22c050422980a2 0x8e410440a18702))) (q (q (w 0x61c1bc85388413 0xb6c532888f0306 0x9740508209048b 0x286138878704f2) (w 0x9c43c382790489 0xa7c0a18cf88413 0x8240b081f7100a 0x14413888b50142)) (q (w 0xdfc38d8c348143 0xb6c4478183030e 0x1e1c13c80a109f2 0x1b12050c03904e2) (w 0x100c2f942098b2e 0x102433542458b72 0x1e1c4c1841084b7 0xe4549844904ba)))) (q (q (q (w 0x2844fb89fb1312 0x99e1388229004e 0x100c28282c907dd 0x2114122825b0b2e) (w 0x307c17b83fb152e 0xaa122c01b00fa 0x18418c811f0376 0x91437e812d118a)) (q (w 0x4c0058635025e 0x99c52c8257000a 0x61c0c881c1039a 0x27ec208888f0306) (w 0x28442689f705b6 0x1e1c01380510452 0x230a015c03904e2 0x21344c489fd0892))) (q (q (w 0x7a436440a1804e 0xbdc2b786c10d8a 0x7dc3e486fd04aa 0x168c111859b0406) (w 0x9c03e8001053e 0x6ee015897b04e2 0x1fe409884491305 0x9c410189b51552)) (q (w 0x2a6a098c1bb0072 0x6ec09888050286 0x45403784628263 0xc2c187832b00e2) (w 0x1d040e8847f056a 0xfec01c82711312 0x1f24097897b074e 0x1bec0dd802b0262))))) (q (q (q (q (w 0x1f4015897b0e4e 0x2a43354115804e 0x1d5c2f741318be6 0x17020e8c5f70b72) (w 0x2a433786670eae 0x2a0408a813103a2 0x50c013807d0056 0x25ec0a1823b0376)) (q (w 0xac3e481bb025e 0x47c5078214822b 0xac4bd8027022a 0xb2208ac1bb025e) (w 0x4bc0138143086a 0xdbc2c085ea8263 0xac4bd812f0bb6 0x6ec138878704f2))) (q (q (w 0x17fc2c0866083a3 0x9c138878704f2 0x4bc0e880a90f62 0x9c03e802b12f6) (w 0x2be435541d18376 0x5bc5478211044a 0x4540988a810e4e 0x9c03e802b12f6)) (q (w 0x1a8a098c1bb03a2 0x1f042e78af9067e 0x6ec08a81430262 0x179a098c02b12f6) (w 0x7443938a8f15f2 0x25ec08a81310bde 0x4c6013807d0056 0x199c5478af90cb9)))) (q (q (q (w 0x25ec08a81d10262 0x9c015872700fa 0x4561fd82f48057 0x4c635385590b8d) (w 0xb6c549825704e9 0x9c40e7849b095e 0xac2e28c9683a3 0x330201cc2710072)) (q (w 0x146c1fa80510b2e 0x8ee2cb85768453 0x8a6114859119c9 0x1ac122c5910c6d) (w 0x95628f805112b6 0xa84554818305b5 0x95449c8271053e 0xa244fd425b8a3e))) (q (q (w 0x1f2413886310542 0x9c114825b197e 0x105426a425b8322 0x19345ea831301f6) (w 0x279c31889fb09d6 0x9c65f87c904e2 0x8a412d819101f7 0x9d62c886e084cf)) (q (w 0x16442ec42c782de 0xc2e135824485eb 0xc363b081d11009 0x9c3d885910d69) (w 0xc4e41587c0861f 0x99c0e481d10b15 0x24e44f3803907f2 0x33ba0e8c2290322))))))) (q (q (q (q (q (q (w 0x8c4ee884d0b7a 0x1d8c4e2849d1136 0xfe408981d1100a 0x9c401c8a2713ce) (w 0x64401389390282 0x746114826704b6 0x15ac129832d0539 0x4b2196c1d70ae2)) (q (w 0x23d21b7c3f91086 0x13441b780c502ee 0x10c41a185310772 0x224412f8245052a) (w 0x50c0a08051004e 0x5de1fc898f0a06 0xc3c13a816f065a 0x14412d82290322))) (q (q (w 0xa72196c1d104ce 0xdbe01382530ec6 0xe0650588910489 0x64419685fd06de) (w 0x99c0e880510452 0xae4171803a865b 0xd0c298837b078a 0x22441c082950862)) (q (w 0x9d201dc05104be 0x94c14e82231056 0x15ac0eb832d0076 0x8a40c8830f0ae2) (w 0x744028825b0282 0x15b42ae429584ce 0x263c223806302da 0x64414a8261022e)))) (q (q (q (w 0x96c0a182f50452 0x45e13381d100a2 0xbda14ac26d0615 0x10543658a5315ce) (w 0x8a40e781c9048a 0x321c187838b0152 0x74402881410706 0x45c2c8825b04ce)) (q (w 0x70416381bc8453 0x15b4223811700c6 0x50c17a830f0ae2 0x99c0e8805104b6) (w 0x1f413383f9131e 0x19c208bc0270452 0xe2a0e8c0270b22 0x8a60e880a9192e))) (q (q (w 0x70413a840103a1 0x99e253858a84b7 0x7042b8856d0371 0x6e40b787c08373) (w 0x45c12d80510f62 0x70431541b9804e 0xb8e20f8b8084b7 0x1502185c1b9197d)) (q (w 0x27ec52c830f8016 0xa2401383470c62 0xcb431881ee865b 0x6e401387c90512) (w 0x15ac189430b8616 0x14401387b10ae2 0xc2c14e822303ae 0x26426e83fc8627))))) (q (q (q (q (w 0x117c15380fb0e72 0x7dc2b685690c9a 0x1f2411f80270476 0x1cec295870c81f7) (w 0xe432382db0c6a 0x3ec0f781f11162 0x9c18987c9047e 0xa740fb82a1022e)) (q (w 0x2be422340fb8616 0xbd465f81f780c6 0x3ec18582a10286 0x15c42b681be854f) (w 0x45c0e882a7058e 0x10541fe40fb81f6 0xc2e2ca8684854f 0xa9a189c5910d0d))) (q (q (w 0x9c431e81ef0132 0x7e401387c9197e 0x1445f3830a83df 0x98c0eb856904e2) (w 0x15a45f3831283f3 0xea196c26303ae 0x73c52285fd02ee 0x944129829504aa)) (q (w 0x7bc0fc8939065a 0xbd201dc11701f6 0x12740e1844706a6 0x15b40e789c9047e) (w 0x5bc49c81170ae2 0x52436540fb83a2 0x24644c784470b22 0x137c1ab823b07f2)))) (q (q (q (w 0x7dc19741498076 0xbd418981d10476 0x5de07d82950286 0x322a0f7c56917d1) (w 0x9c2c48c910a52 0x7dc41d812683ef 0xa8c111824d01d2 0x15c42b585691102)) (q (w 0xbdc20a816f1272 0xa54189817703de 0x45c0e8826301f6 0x6ac65c824482ef) (w 0x45c0f782f702ee 0x105413181d10076 0x9d407d82950626 0x704200827482ef))) (q (q (w 0x5dc49c8239053a 0x135a0fbc1d1022e 0x21c417b41f98076 0x72414e852903f2) (w 0x10c420a8275048a 0x74449c823b0852 0x12f20fcc1f702ee 0x10fc0b6845f093a)) (q (w 0x8ec2b685690886 0x91413a81c9081a 0x8ec08b84c50bfa 0x5b60fc81f71272) (w 0x9c054814900f9 0x88c1c5821103a2 0x1c14150829d0282 0x3ec20a82450392)))))) (q (q (q (q (q (w 0x7442b8856b02de 0x5b417b81f702ee 0x70420040fb84ea 0x5b626f82f68293) (w 0x57c52181470f69 0x51e028802702ca 0x46a0bbc5950d31 0x8dc464411b95f2)) (q (w 0x1440a0829f0f6a 0x7e613e88c883ef 0x1440a081f70f6a 0x7e614081f883ef) (w 0xe2128c5ad1525 0x131454c4253938a 0xd341a9829684ab 0xa740c584c3052b))) (q (q (w 0x15b42b3856306fe 0x73c0b181770ae2 0x1443d887c102de 0x15b414a42f5804e) (w 0x1ec40b781770ae2 0x50c14b4177804e 0x10cc0a681bf00c6 0x15b44b181770986)) (q (w 0x73c0b1803b0ae2 0x1ec43e0816f082a 0x14408b811b004e 0x7bc3d8417781f6) (w 0x5dc17b41bf804e 0x9c41858263037e 0x14408b811b05ea 0x15a4220417781f6)))) (q (q (q (w 0xbcc2d741bf8ada 0x8ec08d8117037e 0x1440bb845f0237 0x14408d417781f6) (w 0x45c12d411b81f6 0x158c54388c8837f 0x131402881f90b5a 0x290c0fb87dc83df)) (q (w 0x7bc17b88bf1192 0x7e408d845f0372 0x3ec028802702ee 0x3ec013827281f7) (w 0x15b45c685970496 0xe6a08dc0fb0ae2 0x159c29588e70226 0x2a4c0d4873b032e))) (q (q (w 0x46c01c8a270f2e 0xa7415087c90482 0x46e2c480fb0076 0x1a020bbc2d7144d) (w 0x165c30841978b2e 0x46e0df811a8353 0x32fa0dcc28905ed 0x32fa08dc0fb0236)) (q (w 0x67c17b41bf81f6 0x1b420cfcbe703b2 0x67c0cb41ef8b2e 0x9c2b483f3033f) (w 0x98c07d803b022e 0x7de08d81bf04e2 0x184c12680eb0e61 0x9c414181f70b26))))) (q (q (q (q (w 0x15a408d8263037e 0x1f2208dc0fb022e 0x7340f741bf81f6 0x11cc0f741f7838e) (w 0x32fc0a18b7d03ee 0xa8414081ee83ef 0x13a20fcccbf08e6 0xe43cb888d0226)) (q (w 0x1ea417b819d0d02 0x18c35384150db6 0xec14e82230ba6 0x7dc01383f30236) (w 0x32fc05e81f90b2e 0x65a08dc0fb037e 0x46c131827117d2 0x9c1f981170ad2))) (q (q (w 0xec20a87a905ee 0x1d7407d81bf197e 0x15c42b6859704e6 0x46e07d8117004e) (w 0x10040cec5970db5 0x7de07d81c1022e 0x299211dc11b1389 0x13ac39f8bd506e6)) (q (w 0x1f409e858505ee 0xe2c12981970476 0xa8414e82230482 0x3ec01d802703ee) (w 0x3ec01383f30236 0x3ec01383f28237 0x8ee2cb869483ef 0xec08b8569033d)))) (q (q (q (w 0x46c138826301f6 0x3ec65f81bf03ee 0x13ec43782c48077 0x7ba07dc0511776) (w 0xb1c0e841178472 0x260c12e411b80a2 0x15ac10981d90626 0x74401d849b0ae2)) (q (w 0xa7c27782f700a2 0x1b2a0cfc239040e 0x164434d41bf8b22 0x116419087ee83ef) (w 0x1d8420981a7191a 0x14a42768375053a 0x27645e284bd058a 0x3ec12281c908da))) (q (q (w 0xec24d89b70686 0x92e20f805103ee 0x104c14e8c8d123d 0x13b40e4846d0ec2) (w 0x10c407d82c5048a 0x7dc01d842f0a52 0x25ba07dc41f00a2 0x91212dc49b0392)) (q (w 0x14dc12ec23f0472 0x14401d80fb04b6 0xb8c08d819e81f7 0xe2c0e780a9048a) (w 0x149c4de825b0d1e 0x92c03e80fb0a56 0x74401d849b004e 0x3ee20f805103ee))))))))) (q (q (q (q (q (q (q (q (w 0x15c42b587690625 0x46e02881d102de 0xec08d8c29123d 0x1f4114829f04ea) (w 0xbdc028825d004e 0xea08dc20709de 0x914171811b12aa 0x1f4c14e411b80a2)) (q (w 0x96c23c8529060e 0x67e15f849b0392 0x67c08d84311179 0xec24d80fb08d6) (w 0x14c207dc05103ee 0x46e02880fb04ba 0x9c2b6856b0d15 0x3ec13a816f0076))) (q (q (w 0x46c214805103a2 0xbdc63881be833f 0x1f20cfc051033e 0xec013819f12aa) (w 0x247c1fc8836833f 0xec08d842f057e 0x1f4054838a837f 0x67c0df89b7137a)) (q (w 0x1440fb81d1004e 0x974299811b0836 0x235a08dc0fb00a2 0x72401d829d034e) (w 0x15b42b587850236 0x9d40b7825b0852 0x1440e8803b0236 0x15b42b58784833f)))) (q (q (q (w 0xc4c41882f6834f 0x88c0d38c370086 0x10a413a816f033e 0x74407d811b04b6) (w 0x10e01d802700a2 0x14ac060813d0e35 0x286c0fc829d0ace 0x32fc3a081650502)) (q (w 0x45a060c0430076 0x31640d440fb847e 0x65c131828303b2 0x30407d8805053a) (w 0xfcc65f82090ad2 0x2272060c0270086 0x30417b41178046 0x10c65f8741022e))) (q (q (w 0x156c29940c18076 0x11bc07d89b7053a 0xec060841d08e2 0x306021823b197e) (w 0x21ac29b818703dd 0x11bc07d89b70237 0x32fc01d841d08e2 0x32fa0cfc0430476)) (q (w 0x65a08dc0fb0236 0xa0c13881a90fc6 0xfcc65f856904c6 0xe620d3c0270086) (w 0xee40d38567046a 0x15b407d87cd0236 0x5bc01d8cbf0ae2 0x704013804307e6))))) (q (q (q (q (w 0x28c258411b833e 0x1a8426082df073a 0x1344db83e3058a 0x2cf417e83090016) (w 0x286c0d2856709ee 0x46c0b281670502 0x67c08b82f70826 0x8ec3a0819d0182)) (q (w 0x10c104803b197e 0x1ecc10440c187f2 0x286c27084eb05ee 0x9c03e803b07e6) (w 0x32fc0608039032e 0x2a5c57341178086 0x61c054818f05ee 0x50c0a081d50716))) (q (q (w 0x304013807d07e6 0x10c08b80fb197e 0xa7c0758bf48237 0x15a4481811b0352) (w 0x3ec4e382f703b2 0x30401c8197022e 0x9c02183f3197e 0x9c3ef83f28237)) (q (w 0xa0c0d480eb04c6 0x45c07d811b053a 0x32fc0608039032e 0x672060c0430412) (w 0xbdc53c818f10e6 0xfcc2b6856b0182 0x3ec65f80270076 0x1b5a021c043022e)))) (q (q (q (w 0x9c3d887870292 0x126c18881910f82 0xec02189390f92 0x30413888108183) (w 0x10c49c87c90076 0x2a8c21288bc8183 0x11a424d856d0ad6 0x5bc3e4803b1272)) (q (w 0x9c02187b10f82 0x248207dc0c10816 0x104c07d86d7117e 0x126c23480c10832) (w 0xec02187c91272 0xbda01dc5711502 0x135c17b404395de 0x3ee01d83288183))) (q (q (w 0x9c32e8acd002d 0x45e01d8b88802f 0x46e37a853f0d91 0xbda0a4c03b0aa5) (w 0x304408b41978976 0x67e01d82a4833b 0x30f410d8a2f03fd 0x69e1fc8c1109d6)) (q (w 0x6a62f8853d0bf1 0x69c26982a71821 0x124c22b41a78096 0x8bc0d385f10bc2) (w 0x4bc0f380011502 0x6fe01d83f9003a 0x145c2c3895b12cd 0x185c2ff8483060a)))))) (q (q (q (q (q (w 0x40f0822f164a 0xfe454e812f03ce 0x13220e8c03b07f6 0x69c0e880f104de) (w 0xeac00e8a9d025e 0x6fc09983f9045e 0x74609b85dc837f 0x2a4c13587e512cd)) (q (w 0x1e5416a8b25060a 0x2e0a0dfc1bf003a 0x33141d18b3b108a 0xec097895b10f2) (w 0x1dc442c866a83ab 0x704013851701fa 0x12cc2d285ea83b3 0xeac4f18815190e))) (q (q (w 0x211415081d91706 0xf2c13f84671676 0x24b40ea896712e6 0x4bc1fc8a9d045e) (w 0xec0df801d07f6 0xec0d38b8883ab 0x17fc1ec8656834f 0x145c07e8a7d0ee2)) (q (w 0x2e640ea8c57034e 0x4bc013819b07f6 0x6fc28d83f9045e 0x8ac34341a7803a) (w 0xc7422941bf82ea 0x76601d845683ab 0x79e0d681ab1355 0x1d2a0f7c03b12a5)))) (q (q (q (w 0x71c66941f78076 0x18c2e141f99516 0x60c5448675038e 0x170a103c29f02ee) (w 0x19d45448063039a 0x298a104c2710502 0x13440948039105a 0x81c00e8743099e)) (q (w 0x82403080270b46 0x8c01c8862840f 0x211406d81db07a2 0x4bc0a182990282) (w 0x128c1448347040e 0x7c20edc03b0412 0x12fa114c9fb061e 0xf8414481db0e06))) (q (q (w 0x8243c380f713ce 0x12820edc03b1732 0x76c2a0825f061a 0x4bc09e81430282) (w 0x5dc11489c50532 0x76e01c80270412 0x19d403181430b85 0x27ec01189f4846b)) (q (w 0xe40138c9b05b6 0x36c03a85368477 0x16e42e785d313d2 0x4c40e7818700c6) (w 0x504613823b039e 0x4bc00b81c10286 0x8d40ed803b0532 0x8ea03ac2090f0e))))) (q (q (q (q (w 0x12e2098c29f0306 0x19d403185c31606 0x81c1a341db8412 0x1d8c16d851f08b6) (w 0x4c414f84110306 0x8243c3807503b6 0x24943124075804e 0xa3c0e488168263)) (q (w 0x18bc35341db8076 0x8264228858840f 0x91c03a82358bb2 0x5940e482070382) (w 0x2e22122c1c70ba2 0x312c03182450722 0x5c14781c70392 0x2e22122c03b02ca))) (q (q (w 0xec1478c4b1966 0x82610486ac8497 0x1a94125824700ea 0x72410381c1048a) (w 0x1d60b28017038e 0x81c0e082090d49 0x16fc28882f70512 0x71c0b2801700ea)) (q (w 0x1742104c1c90356 0xa241048063046a 0x1d42df851105ee 0x59400b81ab0382) (w 0x1d60e381c9040e 0x76e0b281db002d 0x9c08c854f036a 0x36a104c1c700c6)))) (q (q (q (w 0x8242ec864d0b42 0x72410381ab0382 0x71c03181af0b9e 0x36e0e381c9108a) (w 0x27ec2e1808d03ed 0x9c03180db05ee 0x72462581ab034a 0x5e0e38165002e)) (q (w 0x7e4046c53f0d59 0x59c0af81650476 0x1d600b80750356 0x76a06dc03b03b9) (w 0x72462580db00ea 0x9c00b898b002e 0x19741f7866a802f 0x36e01d855080eb))) (q (q (w 0xbda067c03b019d 0x13bc17b41a583c2 0x77627982f683b7 0xbda0f0c4d905ed) (w 0x13140f841f98e5e 0x81e262836883e3 0x2442082c03b0209 0x13ac17b42098076)) (q (w 0x8ee27882f6846b 0xbda122c03b0a49 0x13141b5424b86be 0x9761b282f684b7) (w 0x2e0a13ac4d105ed 0x7ac17b42898076 0xa5645782f683d7 0x272a14bc89d05ed))))))) (q (q (q (q (q (q (w 0x277417b4299898a 0xa9601d8bae853b 0xbda153c03b07d5 0x294c17b42c786c6) (w 0xb7e26288e685af 0xbda179ca4d05ed 0x193417b42f58f52 0xc1e2628b4e85fb)) (q (w 0xbda0c7c18f05ed 0x1e4417b430997aa 0xc364e382f68617 0x2f42187cbb505ed) (w 0xec1f643118076 0xc762628bfa8627 0xbda190c4c513f5 0x131427e432992ce))) (q (q (w 0xd1e262853a865b 0x161a1a9c4c50b59 0xec019435f8076 0x72e26281ca8067) (w 0xbda1b1c4c50c95 0x13140794365905a 0x8e01182f681e7 0xbda1b4c89505ed)) (q (w 0x118c17b436b879e 0xdee22882f686df 0xbda1c0c03b0add 0xff417b438390ae) (w 0x88611082f6870b 0xbda1c5c7af05ed 0xec2c743919776 0xe663b782f6872f)))) (q (q (q (w 0xbda1cec65f05ed 0xec3be43a79032 0xec2628544875b 0x86e10d82f68773) (w 0x14a00dc4c50035 0x89c17b40538076 0xf3e2628c64844f 0xda1f0c03b07cd)) (q (w 0x131435040378076 0x87e10f82f687cf 0xbda1f5c03b097d 0x111417b43ed8956) (w 0xaa615482f687e7 0xbda1a7c4c5069d 0x131421143d387a6 0x5ac17b43f58076))) (q (q (w 0xdde262837682d7 0xbda1fec4e505ed 0xedc17b41ff83fe 0xcfe01d833e876f) (w 0x28201dc03b0809 0x131412840a1898a 0xbc617882f684a3 0x8a20d3c1a705ed)) (q (w 0x24641044229898a 0xe34175802c85ef 0x45a016ccef078e 0x1bdc08b42eb890a) (w 0xf1e1158670871b 0x45a202c511022d 0x45a204c4910456 0x7bc32e440d993e))))) (q (q (q (q (w 0x160c2498a808823 0x19541158a808827 0x106e39081168833 0x170220ec3d10411) (w 0x1c6c19f87d710ea 0x4cc104441f87f2 0xeec20f85e08847 0x108c2f0441f8746)) (q (w 0x10961d183d1077a 0x28ec21282a70cdd 0x1702212c5ff0cc2 0xe841b1801f067e) (w 0xa9c33783bd0bc2 0xc5433084250fae 0xfe432e869d058a 0x196c37c8a3b0746))) (q (q (w 0xb7c38683790cca 0xb7c32e870d083e 0x1f41c08660803f 0x7e51d869d003e) (w 0xfec08e81e50245 0x79649e86668247 0x19c2153c69d022d 0x29445c643158072)) (q (w 0x4bc4ea4379998a 0x109609985fe883f 0x21d416c813b0ed9 0x7a4333442f87f2) (w 0x19ac496866f0766 0xa844e88223159a 0x17042ff89030506 0x178409781370266)))) (q (q (q (w 0xa7c13e8acc83d3 0x10c65be89bb0386 0x10c4219c1350b81 0x199a21ac1e9025e) (w 0x19ac1a0843f8b42 0x19bc3da86390382 0xa0c12089bb0e0a 0x17fc0f4812f1206)) (q (w 0xf343b64341886a 0x2d41dd8145024a 0x1db20a2c03507f2 0x49609287f50136) (w 0x494220c13b15a9 0x49632d86651386 0x14b405881010fe9 0x199432d89c3024a))) (q (q (w 0xf04170866e8203 0x9dc5f081011476 0x270c0a2807d0d3a 0x170400e86650cb6) (w 0x7a421a85ff0682 0x2aac3eb4101825e 0x5160978430824b 0x5160a284250bc1)) (q (w 0x240c5c68bd91599 0x4060a281010506 0x40608083410b81 0x1a7408088ad0ce1) (w 0x28c43354145825e 0x18e213bcb0f03d3 0x1b40a683419896 0x16458180830366)))))) (q (q (q (q (q (w 0x90411b89bb159a 0x1c9a02cc2b904ee 0x1d6420f80dd1382 0x5940e38b030eb6) (w 0x4cc2f08101025e 0x5362ff81350b82 0x5344dd88030385 0x4ac3c780970116)) (q (w 0x2aac56a876d0bea 0x4cc2f0812f003a 0x5362ff81350b82 0x34c566850f0721) (w 0x20c040807d0e4e 0x19402a87430256 0x198402c8145029a 0x178409a85c1003a))) (q (q (w 0x15609785ff0266 0x16603d87431791 0x170402c841f0e51 0x17fc09985e1026a) (w 0x1541a2834d00ea 0x4d42e086610a7e 0x1a7432d8665057e 0x17fc0808671025e)) (q (w 0x19ac1a58a3880ab 0x14fc34e8117107e 0x404338812f0cc2 0x10e408a807480b3) (w 0x1d6c0d9803501a2 0xa8c5228b8d1376 0x198429f869d083e 0x1640808671025e)))) (q (q (q (w 0x26ec13b8116806b 0x14fc34e8035038e 0x404338812f0cc2 0x1ca403c8bc8806b) (w 0x3e202cc1d3039a 0x1c241b5874900ca 0x1c9c39284b50e86 0x107c5228b8d01e6)) (q (w 0x196c332803500b2 0x178201ac055025e 0x10cc2ff80350266 0x37404340358bfe) (w 0x2b5406f40558546 0x247203ac12f00b3 0x1db203dc035024a 0x26c040c06500d2))) (q (q (w 0x1d2069c07b01a3 0x1ec068807b00ca 0x4340884075806a 0x8dc11e8acd14a2) (w 0xd4097865b0cca 0x26ec02b80d901aa 0xd203ac075006a 0x34c07040d18882)) (q (w 0xd403a812f01a2 0x2043eb878c80eb 0x1d40178035025e 0x61402c407580f6) (w 0xa7c5288a450216 0x26ea02cc035025e 0xd4097805903f6 0x1f5c3bc876c80b3))))) (q (q (q (q (w 0x4e4097807b910e 0xcec3334081806a 0x2914068c1cf0cd6 0x18401f810914a2) (w 0x4bc0778a750e92 0x170401a80810cba 0x8c1e140d380ea 0x3846178241003e)) (q (w 0x4ac00c894b01be 0x34c56a876d024e 0x4bc02c81390102 0x10fa00cc0350202) (w 0x2b04337866b108a 0xa7c38282410382 0x3fc31c809d00ea 0x2b5409781270032))) (q (q (w 0x344528401f806a 0x1d24066829f0546 0x3bc31c8063024e 0x170401a812f003e) (w 0x1ec32e801900ea 0xd409780190136 0x22431c4019803a 0xdf421787270d3a)) (q (w 0x2b341bc85a304de 0x178409781370b82 0x7e08080350032 0xdf42178727054d) (w 0xde42d1810104de 0x4bc09b85c1159a 0x28dc00c85e1006a 0x7c3358b8b0cba)))) (q (q (q (w 0x168c52882a30316 0x4dc2e08acd06f2 0x642f08035025e 0xd413d8704803f) (w 0x1a742904059803e 0x10bc03e81010ce2 0x7c496866f025e 0x19ac31c848d006a)) (q (w 0x178409b85c103a6 0x6633080590032 0x7e18c811f022d 0xa9201ac3350511) (w 0x125c08b40598f3e 0x1ee15a83e280eb 0x1ec38d84cb0871 0x57c2b3856306fe))) (q (q (w 0xa040e4805108ee 0x28a4358407b828e 0x33613e89d08103 0xbe303802f01cd) (w 0x34611b823d0019 0x34e1fc87410045 0x20fc0138b5f07e9 0x3560138b5f0be6)) (q (w 0x22ac2f88413022d 0x3543da8b630406 0x240c1508b5f0306 0x6c09780270506) (w 0x4dc2e840d58a1e 0x1c2c45583f50826 0x240c2d189d10406 0xe4141812f00a2)))))))) (q (q (q (q (q (q (w 0x8bc06a80270202 0x1b142598ae681b3 0x4040548583107e 0x66a070c22f004e) (w 0x38408b8027025e 0x354287801b01b2 0x2242d540d5845e 0x4ec43a89d11502)) (q (w 0xfe428882830036 0x366481803d05b2 0xfe41ef85d510b9 0x3641ee82d9040e) (w 0x4bc06a80270202 0x17b409b85cc81c3 0xfc100830281cf 0x39c07080ef14ea))) (q (q (w 0xfe416c890301b2 0x40414180d5025e 0x22455f403f804e 0x33609780cd166a) (w 0x5d462b819f157d 0x1e0405f8601022a 0x2fe0998511025e 0x73403f81890385)) (q (w 0x18040ba80cd1016 0x19409480f70082 0xfe443a80bf0b6e 0x9c0808511025e) (w 0x1daa03fc13316fa 0x182403f822f1026 0x9c08081330036 0xfe41ac407f807e)))) (q (q (q (w 0x178c25685ea817f 0x176c05f822f0072 0x2c9401f83d100fe 0x4d4305403f807e) (w 0x1f7c5b8407f9146 0x26cc00786f90246 0x3a43de80df0156 0xa22066c3a3025e)) (q (w 0x2ac4d9806f108a 0xe8c06685f50252 0x6140e7801d020e 0x9f403f81630242) (w 0xa8c131828104e2 0xfc1e8812f053e 0x1012066c0270202 0x1ec1968721079e))) (q (q (w 0x90411b840f00fe 0x9c08080cd047a 0x153c2d9403f807e 0x13e413e8ab680f7) (w 0x35614783c6819b 0x45a018c03101bd 0xeac2b040d9890e 0x39e1a8863681c3)) (q (w 0x3382077c5430d99 0x58c07380f38586 0x3bc08b816902ce 0x3cc115863681cf) (w 0x3be0b4816702c6 0x1b32079c3a30511 0x40601386650a2a 0x39e08080ef01cd))))) (q (q (q (q (w 0x19e03383490655 0x125c5ba82fb0b39 0x4064bd838681df 0x672033c0e700cd) (w 0x121424f8bc910f6 0x41e15f8319023e 0x45a084c751022d 0x47c20d410d8dfa)) (q (w 0x12410e41238632 0x4ee1fd877a824b 0xaec1ba88770065 0xfec049897706ce) (w 0x45a019caf9018e 0x1c42063ca8101de 0xd9a077c0e706e2 0x21dc0804145857e))) (q (q (w 0x3bc03e8357014e 0x24c06480710052 0x247c0198bc907f6 0x127c1b382bb06ea) (w 0x51417f809307f6 0x32601980930afa 0xfec106898f0245 0x14542ce40ef8192)) (q (w 0x2ca091c76d0203 0x4f4394818d03fe 0x4f438d83fb0252 0x13417c8129058a) (w 0xa64077812300de 0xfec0498357055a 0xe3c06282ef0066 0x39c064820d072a)))) (q (q (q (w 0x92c64f80c68167 0xc6408f820d0166 0x32406280330126 0xe0a059c3fb0e82) (w 0x96c0ad815902ba 0x2c404982ad05f6 0x2c607380b3016a 0x1bc1fd81410251)) (q (w 0x2d40a282ff009a 0x13605880930166 0xa41b382bb0f6d 0x1882014c093072a) (w 0x11741308603065e 0xfec1998061023a 0xab40a8815514c2 0x24c2ce80330eda))) (q (q (w 0x47c02680291502 0x6543a940b18632 0x8442dd82230616 0x16ac0bf84e10efe) (w 0xc3c06086030096 0x5bc058849f093a 0x1db40aa859d0a2a 0xab4053862914c2)) (q (w 0x2a044bb80330126 0x7a058c319023e 0x47c175401f9822 0xfec03783330632) (w 0xd9a059c04d0052 0x93c13a8aaf020e 0x22d2060c49f0096 0xc2c16b83f301ca)))))) (q (q (q (q (w 0xbd439c80e7046a 0x71442c817d0616 0x2d412580670232 0x1b643948bc911b2) (w 0xcd420a80c10166 0xccc404832b093e 0xfec04982ad00de 0xa454089770066)) (q (w 0x19e18c811f009a 0x2abc1b38375020d 0x1c406283331012 0xfec04980670162) (w 0x19e014804d0066 0xcc64f8485003d 0xf9c24e849f10f6 0x19c1038373057e))) (q (q (w 0x1d42ce401f8126 0x7c199806f0246 0x19c00d825b018a 0x47c02680291502) (w 0xcc1fd80930632 0x2cfc0dd855e803f 0x464661817c8053 0x242019c8d90db2)) (q (w 0x6c206404d80de 0x1be103802280cf 0xb1203ac23d0e99 0x39c384409181ce) (w 0x4607380108127 0x1a006c0e70019 0x39c4db400781ce 0x2ce07386f88163)))) (q (q (q (w 0x23ca060c0e702f1 0x39c56d40c781ce 0x396073885c8193 0xca2077c0e716cd) (w 0x39c1a6410781ce 0x51607383828247 0xd220a3c0e704f1 0x39c303414d81ce)) (q (w 0x58e07383ec82bf 0xb4a0b3c0e7050d 0x39c05b416981ce 0x23e073808e816f) (w 0x342017c0e7005d 0xfec52d40d181ce 0x113414e809081cf 0x9740a8417588de))) (q (q (w 0x24c5c983cd0736 0x2b840b540938572 0x5420bcc3f90036 0x1a540cc8179018a) (w 0x15d42bc8c42818b 0x5cc0bd880482ff 0x9cc0bf802d0fce 0x31fc2bc8a810322)) (w 0xe7c06380930576 0xb3c00d80c50742 0xfe434a819902a2 0xb601382b902f2)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,102816552321087),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,927838841627598863),(12,12214255649),(13,1007731),(14,1826969),(15,14161666199),(17,121510464962674),(18,999917878961627271),(19,183),(20,963858291389063192),(21,139102583742616),(22,594282251181890169451616100464),(23,65288340659811394471993479),(24,55616823422429918951276679),(25,76171182126819396618739760),(26,14026506328),(27,9298086840444423700512),(28,16980295867),(29,7600878292671528353824),(30,14429921343),(31,9335047882586253582369),(33,9298276030114096889970),(36,7986438199),(37,15704932475),(38,122059683504267),(39,1121499123901980838),(40,16980582641),(41,5111697104400717771987492457136160),(42,65591900352349801517555852),(44,56220437682920203588845627),(45,990904629574475924),(46,130307900293291),(51,100063276548158),(53,136901748498592),(55,8154429271061900673170),(58,132502493855897),(59,72843684279018760680095884),(60,1121528263040368793),(61,1139513520800604305),(62,14362787926),(63,6641602578040793202721),(64,1917039),(66,534852967607865303783185719431),(68,549504033309048879),(70,1135020364050161742),(71,103366106898592),(72,116561924391106),(80,9335128990815356412019),(86,12483256422),(88,1121515618656944322),(89,121510599205058),(91,76473450493254742402777268),(93,8670969627573977489550),(94,1139547611030438069),(95,7932802596809591758872),(96,968386083359834265),(97,1135007169910267943),(100,136901614207111),(102,9335174015264342057112),(103,549505682375163959),(104,101716369547403),(105,129207449084018),(106,138550679429167),(108,549504033309417534),(109,927808601366970415),(112,562997784324841497),(114,8191349782456284315798),(115,113810192179339),(119,98967590625448),(121,14563377232),(125,9150548930943941197886),(126,1053959972763656298),(128,657601420891971639),(130,5906235424),(131,1004401684494221426),(132,1135009368598495294),(133,8191345248616529952907),(134,131949583581246),(135,465519862336850895076083253388),(138,13892763793),(139,67078129041470),(140,100065222778896),(141,138555109105784),(143,639039),(144,6789163015433541066887),(145,1085484072456175761),(146,102266796171319),(152,62265066808017147323080719),(156,122056328028307),(157,113812004143243),(162,963869287847886962),(163,16980074653),(164,549504032906534974),(165,103365435662481),(166,954878033860771985),(167,837753101829955608),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,9150548929847785488473),(172,873791246241448070),(173,873793445264703622),(174,873797843311214726),(175,101716369547399),(177,9335173996571838972018),(179,837768498281513083),(180,9335043396581228699808),(181,1017931725836279922),(182,124258908258418),(184,4169428079254035619857),(186,626469297404152684405115412594),(187,9335106446976481640625),(190,138550679928951),(199,1139547610493157490),(203,968387179649851506),(205,12215124031),(208,128655344099466),(209,1053944577587634200),(210,102816485367922),(211,9298280538114655928353),(212,1135035759159369752),(218,138548129783824),(219,16711630971),(220,76473745650166568704155762),(223,16912957503),(229,6862999537922155176051),(232,5608467799828594958353),(234,9297713003737905750030),(236,549499633517707319),(237,136905640812658),(238,139104664068210),(239,999883239110795297),(240,134154512908402),(241,12483739711),(242,55010367953478531087458358),(243,544757696995631995089851752600),(244,131953610055734),(245,102816350888050),(246,837769598330101906),(247,50582836740113),(248,819754100241612915),(249,102264246067216),(250,102816753827903),(251,549502383840256055),(252,7158178972145177116786),(254,1071978770997993614),(255,1139547609688113266),(260,6174736416),(262,15705235579),(266,131953610063935),(267,1135043461982658740),(268,7674638252319962136712),(269,1099002568859426930),(271,1139547609687761010),(272,16376160370),(275,56524034345510701504708722),(276,579412764798981893891615498355),(278,7600878278929042604064),(279,14362001441),(280,138552290287694),(282,139104933027954),(285,139104664330354),(289,12483256440),(290,545000433077911608),(292,12215066687),(293,118211795902578),(294,549472143847800858),(296,76473450475214502752567411),(297,16980492475),(298,9335169523759611019379),(300,55617118610871343442477204),(302,118211661160562),(307,9335151512112162373809),(308,1080943082251624495),(313,1080963973643624487),(314,134704335839346),(322,102262836715622),(324,6174736464),(325,118208238690451),(326,1116991675178483832),(328,1134986278518628433),(330,1017928977057505394),(331,1139547610761887858),(340,139102986346610),(344,563012081935450129),(350,1116996073761800344),(352,62128312754193),(355,1121520566459342962),(356,100065222320144),(358,118211393044615),(360,1080966173405634672),(362,12550815901),(363,1121520564580032626),(365,1139513522142937256),(366,7600707124548801265678),(367,121510196109427),(368,549505682375368766),(369,134702188298408),(370,529884280607505617228128714784),(371,101716369547383),(374,118207768830094),(376,1139542662825025650),(377,846779544618819698),(378,1139547610090455154),(379,138548934803488),(382,1139547610761625714),(384,1116994970424639603),(385,4503160451873007685011365868748939),(386,12550774929),(387,626472622134709627167352168563),(388,1139547609687883890),(390,9335174029557993185394),(391,1017931175476478066),(392,64878568759355),(393,76171477148609492753768480),(394,963873136809312310),(397,644071375254183978),(398,136353804116083),(399,113809789468807),(400,6936818044912748806259),(406,1139547060938580083),(408,122060220784763),(414,67103315809225876547182616),(415,48383813427217),(416,1080977172481302582),(417,136905372663977),(419,138550948356211),(423,837769594504372278),(425,139104395567219),(426,8855378521515850530959),(429,15705071739),(430,396177386931305599133721231439),(431,4868288383326301803093576165031998),(432,999917329071677587),(433,999917324373909619),(434,124255217016946),(436,107214867447922),(437,118761685409906),(438,101166680875153),(439,70729318626414208002080882),(443,107214866964595),(445,9335174029557523357810),(448,517974436394754110),(450,1139547610090717298),(452,4464643547224429158422),(453,1139547610493419634),(454,1080977168454828094),(456,136903694655602),(457,138554170097787),(459,549495785227149374),(460,136904768397426),(462,1085498914386649202),(466,4169243410226689130510),(467,115461405974642),(470,66526628208672),(471,596749970051835241733584781457),(472,113809789468811),(475,968391028141899890),(476,302093037140458920190503534614),(479,139100368928921),(484,136900540366993),(485,132502762291357),(487,15704481907),(489,1139547609419292786),(492,4612167953620597694493),(496,9298212968724599586878),(498,16913244316),(500,98967925956720),(501,927827294809686048),(503,549504033309188158),(504,62128581632032),(507,15772344527),(510,1139527816330846322),(511,819734300173066256),(512,463901001410535466),(513,62128312811537),(514,549502383840280631),(515,563016481593212990),(516,563017031550328911),(520,7600878264081675714577),(521,909419),(522,1917155),(523,62128581246993),(524,2064430),(526,14831779872),(529,50583440695321),(531,136347495669789),(534,35667370430758769427931215),(535,7932919694798756126774),(539,9335169492971406205080),(541,13087727702),(549,139102986379445),(551,684626314170916880),(553,16912441446),(554,1753174),(562,396177386931305599133721231440),(569,136901010202784),(574,129205234262155),(594,37783396492999086425473112),(596,139100771713169),(601,1080981568514555993),(611,113260502851612),(614,66526292607008),(639,9335137998015014084814),(640,16040960227),(654,1080965076914274448),(655,132503701921952),(657,1121528814339899561),(666,463901001343385614),(687,138548666654744),(702,963870386017198219),(716,837769598262837394),(718,80273610948710),(724,139102986281120),(725,1080944184179867760),(731,702641815480746012),(735,16643973175),(738,1139513522478481561),(740,122060220350617),(746,968356942677360673),(765,1116972981198831736),(769,1053922586415644778),(783,549701901440111325013126791222),(784,837749804301860922),(785,623992508675596551167242788890),(786,927821796849270862),(788,80273610948698),(790,68725584363552),(793,47833453879321),(827,102815746990234),(831,8855486616153982566550),(856,15705161839),(872,1080962878159519856),(876,128655075237994),(882,102815948341393),(891,16107815023),(894,1966191),(895,3800470679781707800623),(897,1117024659184681049),(898,12617908381),(910,15704998011),(912,16108044399),(914,136351656632407),(916,16644489335),(918,118208238657678),(923,1139547609688113333),(928,15772401871),(929,14429659278),(931,1053955574717079606),(935,9335043381186522153100),(936,16912957563),(937,1134987379708313724),(938,837755852756664378),(943,132503768899729),(944,132503702012077),(947,4464643538427195088921),(950,819735405792378934),(953,102814740168732),(961,8892389111500119351435),(967,999901932352118931),(973,132506923327674),(975,837749804301860987),(977,122060220686486),(979,1818735),(981,4464503913093844484121),(982,131953878589552),(985,4280162589091381600311),(995,56825306493165181198278796),(997,455612715245090992391564951686),(999,1085498366644265136),(1004,9335174016363987919017),(1007,517946946456313882),(1008,463901001410535438),(1012,100061598310439),(1022,1053945129088532618),(1026,139100771778736),(1029,6641602578040793268257),(1031,68727262109756),(1037,1139543212648267957),(1041,113810192121991),(1042,1116994972370542650),(1058,131955220938833),(1062,139104597278907),(1064,1071978771065200835),(1074,999917328870744214),(1078,7379494858986439647366),(1082,999917325514842247),(1084,136903694557344),(1088,12148146336),(1091,113810192146567),(1094,1080966725309087856),(1104,999912927468404881),(1105,810742502202146832),(1108,136905573990569),(1110,563014831990071358),(1117,139104597278893),(1120,103366442328217),(1126,842274845412696188),(1127,131957100494959),(1132,131953610121328),(1144,549489738181656602),(1147,122056529330315),(1151,12349415569),(1153,16980050077),(1164,16912711773),(1167,16175161566),(1171,1949903),(1174,16711590045),(1175,968380584526274698),(1181,113809990828177),(1182,4243215057748501389391),(1197,136905372278944),(1209,11611119761),(1213,136353804386393),(1214,4169428061659701846030),(1219,8633733831765856927850),(1220,139104060407995),(1221,113261912449102),(1222,10737918001),(1223,16175055055),(1247,909391),(1250,1949911),(1256,132503768924305),(1265,963883580156223566),(1267,139100771664026),(1268,544997684231462937),(1274,1139539913106481325),(1283,1121523865061089449),(1286,819754099772031030),(1287,62128313196576),(1288,8781708649256550088842),(1293,139104597401773),(1299,139100771729578),(1305,119311374639250),(1306,1925327),(1314,11812544665),(1315,92919471218833),(1316,103366241026201),(1317,12147990681),(1330,1139544860371943580),(1338,999887088743727243),(1344,507950),(1346,1135039055009611808),(1348,837768498281513018),(1349,98967590600794),(1355,1044952773643403353),(1357,131953543487632),(1361,139103456174248),(1365,122056059527303),(1367,121510397894802),(1371,76473745668169972097417368),(1374,963872585039945786),(1378,1080977172481056822),(1379,508963937866612783),(1393,119311374590104),(1394,11342651537),(1395,517963990832963606),(1404,1974479),(1409,12617883793),(1415,132503500431505),(1417,1135020364117237831),(1426,85772108693537),(1434,1080949682677350433),(1437,1134990678645514273),(1439,102264782938136),(1457,810742502202212376),(1458,1053941280395296874),(1462,927840490828922958),(1470,16979959953),(1478,12617908369),(1480,299617156619161784526542594073),(1484,128656685785135),(1493,122058811334813),(1508,14362787959),(1520,102266796204086),(1527,950361788171845811),(1538,121503618818080),(1541,537328847096122237376208683148),(1544,16913350779),(1555,13825335343),(1573,131955220668463),(1579,927827295346475041),(1585,1116992773615968284),(1594,14966014030),(1598,131957099815024),(1599,138554572234864),(1600,1134992875588280352),(1601,508956790973792285),(1603,1135024764043100249),(1604,8633783376859517468778),(1615,12214788211),(1621,1053944579600900150),(1638,563012083009314833),(1639,563012081935835168),(1640,83569729544279),(1654,113262180917326),(1655,74961592138866218084008086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x31fc0ba80231311 0xfdc34a802d0036 0x24e1d98208805b 0x283c1d5801d0bd5) (w 0x3161fc86af18ea 0x162406285230d89 0x4dc2e540c58d1a 0x17ac11f82a3039a)) (q (w 0x316062812f003a 0x1ab437781b707dd 0xfec592880f04de 0x8bc00c851704c6) (w 0x138409780270336 0xa7c0c3818f0a62 0x8fc4ad82a3039a 0x741fc812f018a))) (q (q (w 0x82414886ee818f 0xf120b9c1050c5a 0xd0c3e78523056e 0xfaa0bac589039e) (w 0x5e647f83fb027a 0x5e442282e5190d 0x2f2437e83fb11fe 0x8fc06380c50546)) (q (w 0xfe400e8175004e 0x73454b817282f3 0x31c0628179030e 0xfe400e8175047e) (w 0xfec47f83ea818b 0x8d455b82830746 0x8fc06380c507a6 0x18ca062c3f9003a)))) (q (q (q (w 0x185a063c3fb1626 0x1a6c5d589190846 0x32c64380c70ea2 0x185a063c3f90d7a) (w 0x1a6c5d541738266 0x31c0b9c1730ea2 0x35606a841882eb 0x5e601381f503c5)) (q (w 0x9242ef828f0bc1 0x5fe147866e82f7 0xaa0c2c02701a9 0x9c0f18249138a) (w 0x99c1718250830f 0xfe40c3849b073a 0xac138880505b6 0x5e43b08249030a))) (q (q (w 0x3520c2c02703c6 0x5e40c281cf100a 0x78a0bcc02703c6 0x8a40bb4185804e) (w 0x9c05e803d100a 0x2f60c2827102f2 0x162c05e8c050141 0x9c0c28001025e)) (q (w 0x5e410a83f9023e 0xc82050c02701aa 0x2a6c12a830700ba 0xfe401e8143100a) (w 0x284138800102f2 0x176013818501aa 0x6fc02e80390309 0xb241d582c08143))))) (q (q (q (q (w 0x1f40bc821502f6 0x9c05080010286 0x5fc329405d80ba 0x2f61d984028143) (w 0xf4402830d0142 0x854097805d0072 0x50c164817b02f2 0x9c06a80270002)) (q (w 0x206a000c02703c6 0x41cb403d89fe 0x286000811680bb 0x28206ac00103b1) (w 0x44564117836e 0x5de66886b2823f 0x14c01b8339089d 0x60402740538002))) (q (q (w 0x2da027c233140e 0x4033403d807a 0x2de000820e80cf 0x5e60168a2718fd) (w 0x279a0bdc3f718f9 0x31f40168c7f111a 0x8ec0a08cee805b 0xc24426816904ea)) (q (w 0xfe434a892f04e2 0x5e40d2802318fe 0xc00d8c7d02f6 0x125c0504003805a) (w 0x5a6000838c805b 0x2e420bcc01b0141 0x4086417b8002 0x1eb4001802a821b)))) (q (q (q (w 0xc3d6402b98fe 0x5fe1ef874e8007 0x84a0c0c0010379 0x420341858002) (w 0x62600083ee830f 0x1eaa0c5c0011501 0x40a4418d8002 0x63e000835e8293)) (q (w 0xe020cac0010749 0x417041998002 0x67600083b88337 0x33a0cfc00107c1) (w 0x404440cf8002 0x36e00080da8113 0x36207dc00101f5 0x420240d98002))) (q (q (w 0x60008108834b 0x282084c8d90219 0x1214050410d919e 0x4220dec58b0377) (w 0x2da084c003004e 0x3d417940b783ae 0x4961058124837f 0x2aba0e1c3f910e9)) (q (w 0x14243b3406f80de 0x73601385988393 0x79a0ecc5070711 0x141c0bd416582ca) (w 0x2e005830282f7 0x2820f1c7210141 0x10840c041e7993e 0x12540504181958e)))))) (q (q (q (q (q (w 0x7ee5cc80a083eb 0x97a100c0a70309 0x3c416a826f011e 0xe2c1e9867e811f) (w 0x173c09b85ee8407 0x6e42388162840f 0xa0c496805105fa 0x520c1c9030306)) (q (w 0x26fc05041d183a2 0x157c00c85f70a16 0xd2c08180828417 0x74c3af806d1276) (w 0x125c24c86fd0d46 0xebc02f420f8316 0x27443c180bb0106 0xfec036834b03a6))) (q (q (w 0x83c62b8b350c1e 0x104c09980cb025e 0x81c0c5848d0932 0x17e065818b092e) (w 0x167205dc4970bde 0x39c1fd80bb0272 0x2ee0c58497025e 0x125c05d88870bdd)) (q (w 0x2ee02f812f0316 0x16aa065c9bf0bcd 0x2912103c6250916 0xf2c5258b6d039e) (w 0x32c0c584991896 0x2ee02f812f0176 0x73e13f827b1145 0x125c30681350b9d)))) (q (q (q (w 0x62a05dc0bb0316 0x8043d1420f891a 0x614053812c8423 0x162429a816f00c2) (w 0x75c12b818b0a2a 0x644113816d0eda 0x16740a882ad02aa 0x14342428178814f)) (q (w 0x10ea053c59d014e 0xda402c859d0a26 0x7dc3b640598c42 0x188402c8377004e) (w 0x1660a88485014e 0x5e2053ca110341 0x1674286818b092e 0x12a408f87528343))) (q (q (w 0x14d409884010382 0x125c0c883190c52 0x29c113876d0a2a 0x5540a882ab00b2) (w 0x4c60c5859d0342 0x1db40c8831b03f9 0xaac02c80a7044e 0x62c2ce81a102aa)) (q (w 0xfec0a881310d12 0x1660a881310d12 0x62a053cbc90141 0x13c3ec4131984e) (w 0x54602f80a0809f 0x9120c8c0190b7e 0x9c0c841a18766 0x14fc04786088323))))) (q (q (q (q (w 0x6440b9875103ef 0x5ce099812f07f2 0x153415e82710c01 0x33c01186090552) (w 0x4cc02f812f0c2a 0x6460b980270032 0x774225806f03c1 0xa0c21b81cd07fa)) (q (w 0x6441458903028e 0x10da037c12f02e6 0x1ba0a3c9030896 0x642df805f02f2) (w 0x1754411406f804e 0xfe41984173802a 0x1bc2df805f0142 0x282037c0270032))) (q (q (w 0x64612381b70092 0x2c94145804d02e5 0x18020b9c12f07f2 0x64409487730eaa) (w 0xfe40b9806d0386 0x17c0138019025e 0x5ce0378133026e 0x1804182806b1015)) (q (w 0x19da0eec12f0792 0x25cc0778a8901e2 0xf2409981dd125a 0x282077c12f00de) (w 0x7760db80f1824a 0x17c01381910031 0x1752077c06f01de 0x4bc1fc812b14ea)))) (q (q (q (w 0x84e01381188323 0x8561e5895b1145 0x92c1da811d0735 0x1c140d68165021e) (w 0x24b41fc81cf1146 0x6d40c4410f8516 0x8c08784730306 0x24b410a85d30b8e)) (q (w 0x644109805f02f2 0x1bc0778b2502e6 0x2c92037c12f026e 0x2ec05040bf817e) (w 0x9c00c851101df 0x3cc43c410f8036 0xfe419e810e81e7 0x43e03780bf025e))) (q (q (w 0x74413f80450015 0xa2c43c802516c6 0x4bc1fc833d0322 0x2e03780bf125a) (w 0x136026807103a1 0x40c0bf8b3b0511 0x17540648127053e 0x28c085805b03a2)) (q (w 0x2c1d183b50162 0x43c01185e5125a 0x64402685e70672 0x2fc19e85b90516) (w 0x2e037812f07f2 0x16fc0a3855f0141 0x43c02680230016 0xa2c19e80bb0322))))))) (q (q (q (q (q (q (w 0x4bc1fc806f017e 0x282005c0270032 0x6c06d404d8b7e 0x1be288816880b7) (w 0x2e40af8031000d 0x5412e83a08063 0x1cb41fc8887064e 0xf7c2db4015816a)) (q (w 0xe84060825d026a 0x1144438327002a 0x1e8c4e285c90e5a 0x4bc00583f9016a) (w 0x240c05240718046 0x28e002803102be 0xd942ce897d0b55 0x263c3a08015082a))) (q (q (w 0xaa40c580a300e6 0xedc4e280710b52 0x18405a80270032 0x1724097872d008a) (w 0x1f7a00ac00b07f2 0x167431087e1131a 0x9c02c81f1144e 0x8f412c40598316)) (q (w 0x1c60458011148a 0x114030888700b1 0xfe42e480e90e5a 0x1c481812080b3) (w 0x1c402c807302be 0x17243968045016a 0x22e2d4805987f2 0xb7c01f83df01c9)))) (q (q (q (w 0x172401380190116 0x2c1df80b507f2 0x167200ac015025e 0x2e340e0803f8fc2) (w 0x132045c7df04c6 0x7b404582f50f3e 0x309c03881550c42 0x1b403d8b7d0316)) (q (w 0x641df80150386 0x11403080b5004e 0x1724074812f0e5a 0x28200ac00b07f2) (w 0x564545853f0202 0x172402280710ea6 0x1b461387a30386 0xfe405a818b0e5a))) (q (q (w 0x15601a805480db 0x56c1b589190746 0x2c0c0e381b112e6 0x1e8c2e4804500da) (w 0x2d41fc872d0386 0x5540a9804280db 0xf2c28f80f88087 0x714061819480f7)) (q (w 0x1ec05081b50006 0x1b40028061004e 0x208c61385c9008a 0xef42df818b016a) (w 0xe1fc872d004a 0x57c05280ff1181 0x172400280030062 0xe05a83b707f2))))) (q (q (q (q (w 0x1646080ff0f95 0x14fc00282e70141 0x56454580bb00fe 0x1cb402280710ea6) (w 0x2d43d1806d0b92 0x2c00a800307f2 0x1609780270032 0xdac1de821703c1)) (q (w 0x140ad825d012a 0x11401380190006 0x542e4812f0e5a 0xfe400580b50f46) (w 0xeec0ef886c8007 0xa7c10280e301be 0x4bc39683f91102 0x2c11b8161016a))) (q (q (w 0x62a001c003000b 0x1cb40228061007e 0xa8c0d580710382 0xfe42e480b5053e) (w 0xc9419183168063 0x246402a8072807f 0x6cc0d8803f0746 0x4439680450526)) (q (w 0x640028031047a 0x2441d0839b004e 0x2d443287a306c2 0x4e42e4809707ca) (w 0x4bc00a800b07f2 0x6b401f807280ab 0x1541508b03035e 0x21941d0809107ca)))) (q (q (q (w 0x4e4008809706c2 0x8f42e4872d008a 0x6400a80050062 0x2d43d1812f004e) (w 0x2ea008c3f90016 0xe8c0c384a507d2 0xf5447883570736 0x6c07482a10c52)) (q (w 0xc412085fb0ea6 0x6400a8003000a 0x1cb40228011004e 0x2c05a85c9025e) (w 0x203c314403f87f2 0xfc13184e3008a 0x90400887530bf6 0x4bc39680450062))) (q (q (w 0x5400583f90b92 0x1401380190006 0x1cb41fc8362800b 0x4bc0058003000a) (w 0xfe41de80248007 0x2e38e80a0800b 0x7fa008c1fb0315 0xfe41d04015877a)) (q (w 0xc639480a0804b 0x10a01fc0af032d 0x11bc14b404382ba 0x18601c8c1080ab) (w 0x1e3a036c71d0006 0x745554071803a 0x86010898680f7 0x48c35281890dc5)))))) (q (q (q (q (q (w 0x291c5b2408b829a 0x256097827b04fe 0x8dc14d81d303c5 0x1b4097805716ca) (w 0x52c001802701fa 0x846054057812a 0xbc6444021822a 0x624352402f86da)) (q (w 0x44401780b30042 0x74c04e86e30f8e 0x1a4c1b6829b16ca 0x9c07e806d025e) (w 0x15c04a814b0006 0x2cc06e82188043 0x2140228602805f 0xf4401780350106))) (q (q (w 0x4bc34987c70222 0x90437383a900ae 0x2d940e38003045e 0x2540a58021046e) (w 0x35c0458086805f 0x2d940e3802f013e 0x4bc3498021046e 0xc01380fd00da)) (q (w 0x8602b80950296 0x8404d80ed0f8d 0x17c2010c09500ae 0x3f4036802102a2) (w 0x1b40778003004e 0x86001802701fa 0x9c07e806d03c5 0x4ac02080770006)))) (q (q (q (w 0x174409780650252 0x183c09985f1026a 0x454008402f8042 0x2aac01786030156) (w 0xc01380fd00da 0x4d42e881330be2 0x17c400e80210c1e 0x46010860f0266)) (q (w 0x12a010c0610e39 0x834010402f816e 0x249c36c81ba8043 0x1b6201ac021004e) (w 0x2e6401080a1004e 0xba01ac18b006a 0xf3c0d2402f844a 0x17ac10781988083))) (q (q (w 0x25ec11a83f90bd2 0x12e1fc8c8707f2 0x8d402583530965 0x12e1fc8c8712f6) (w 0x17ac1fc81990bd1 0xfe43d985e880af 0xe455e40618bd6 0x25ec02785e100c2)) (q (w 0x12c5b183f90746 0x25ec270823509f2 0x5da025c3f9190e 0xfe41fd85e7092a) (w 0x22ec5b1404f80ae 0x10b202bc8a90e6e 0xfec2f381770a26 0x102c29784290bd2))))) (q (q (q (q (w 0x12c02b804f0436 0xfe44bd83a3190e 0x13e1fd80ca8097 0x144c0bb404b8096) (w 0x17ac1fc85e9023e 0x1152025c04f0096 0x12e1fc804b0756 0x13e1fc831d02f1)) (q (w 0x15e32e81e50cc1 0x13c030c3fb0261 0x1b612180a0809f 0x1de01383f901f5) (w 0xaa430a84c7086d 0x1bd41e8842707f6 0x1b243168209020a 0x2b2027c04f0096))) (q (q (w 0xfec67680a903b2 0x13c03b8be10107 0x1841fc802700fa 0x2a40ec86c0809f) (w 0x1bd2030c69f0cc2 0x1de364862d0072 0xc5431980391625 0x1841fc807d0c5a)) (q (w 0x1f4027807707f6 0x13e1fc804b004e 0x282030c13d011d 0x23c03640779956) (w 0x1f409787250c2a 0x4cc02f83f9004e 0x7dc0ba406d809e 0x4cc0138019025e)))) (q (q (q (w 0x2840418039009e 0x1f400c872500da 0x13c02f83f9004e 0x1b616581c8809f) (w 0x17a4025893d0bdd 0x17ac1fd85e707f2 0x62c37f85ee8107 0xf62f9803d0816)) (q (w 0xf2042c3fb0bcd 0x14242c48b3f0312 0x9c2f085e90bee 0xc6402783f90072) (w 0x18b201ec04f010a 0x9c02585eb0416 0x214027803d0bf2 0x5242f3403d809e))) (q (q (w 0x6a401c81a2810b 0x21c1fd8084810f 0x17dc284803d0be2 0xf61fc804f0bd2) (w 0x172027c41d043d 0x1b8433886ad018e 0x1a7a02ec3f900fa 0x15c0548ae7033a)) (q (w 0xaa408340578036 0x2a2a042c0c5043e 0x24b450786c50796 0x2464118862d027a) (w 0x8241e8808500ba 0xfec5e48057018a 0x12c01383f900fa 0x8e4066405d807a)))))))) (q (q (q (q (q (q (q (w 0x15a042c03d07f2 0x6428b804b07f6 0xfe4013807d00ba 0x8e41d3829e80af) (w 0xa040dc82a0810f 0xba41b880908117 0xe640438ae30442 0xf41fc839103b6)) (q (w 0x21e02b805d025e 0x6428b851f022d 0xfe40a2802700fa 0x31402e812f010e) (w 0x286a047c03d00ae 0x4dc16e4095846a 0x62c00b81c7108a 0x24640db818e802f))) (q (q (w 0x5c150827f04da 0x145c097804b012a 0x9c03e805d0032 0xfe4043814507f6) (w 0x23c02b803d018a 0x5c04581a6802f 0x51402e812f011e 0xf406283f9010e)) (q (w 0x5e02e805f00ae 0x13c0b140578106 0x12c31685f9010a 0x15c06280170bd6) (w 0xa40fa403d807a 0x4bc1fd85e70bde 0x9c2f08517007a 0x5e1fc80170bd2)))) (q (q (q (w 0x432014c48f0cd1 0x7400b403d8e3a 0xfc41d686aa802f 0x12e046869e803b) (w 0x162a027c017123d 0xd1c0504057802e 0xeb400e86ec80bb 0x17e1c9810c803b)) (q (w 0x52014c0290ccd 0x2c40ff40158046 0x152c01a405580aa 0x1a12042c0a10107) (w 0x104c0084087819e 0xc0cd822e8023 0xa601480a08117 0x170a046c1e90141))) (q (q (w 0x23e33e867502e2 0x1b8204ac0171141 0x5bc1ff82730562 0xe1404c81cc812f) (w 0x1d0438e409985ea 0x4940de409b802e 0x23204dc0170136 0x188a046c02717c2)) (q (w 0x1db204ec5ff01d6 0x62c04e80e70516 0xb343a084150132 0x195c5e48c9f0e52) (w 0x23400b80270cc2 0x2f8451a8028811b 0x27145e44029804e 0x23424e80270052))))) (q (q (q (q (w 0x1be03780298136 0x62c047805908a9 0x53c1df81cb15ca 0xb44180832d13d2) (w 0x1bc0db8547050a 0x1bdc288805d0052 0x23da02cc04f0052 0x104c020405d802e)) (q (w 0x51a020c059006a 0x56202cc903047a 0x1741db81670146 0x8c01f80b50b52) (w 0xea4232403f877e 0x27a459f803f08aa 0x1eb405683370856 0x1040788ced024a))) (q (q (w 0x1d4407882430052 0xdec239403f81e2 0x26428082fd1546 0x5c48f803e80bb) (w 0xfc01486f6807f 0x13201fc017123e 0x162a026c71d119e 0x1be00b805d80ba)) (q (w 0xfc03780290099 0x49402f40418082 0x106020803f0052 0x1ac402885bf0015) (w 0x134092819e809b 0xfe014803f0082 0xd3c014834103cd 0x1982020c027007e)))) (q (q (q (w 0x174394404d999e 0x5c0138be10142 0x136026867080bb 0x19ac1a0804100ba) (w 0x9c01f80290cba 0x1d1c03b4041809e 0x9c64f802700bb 0x17e014803f0082)) (q (w 0x320c63180591419 0x8c330803d0b52 0x1bc33784cd08aa 0x2b14335865d05e2) (w 0x1974335804d004e 0x144018403d804e 0xf401387471956 0xa4020805c807b))) (q (q (w 0xea026c027007e 0x17fa01dc027085e 0xf545e4803b07b2 0xf4338804d0cc2) (w 0x1974020803500be 0x9c014803f0cae 0x21441aa81fc8053 0x5c15a82b3093e)) (q (w 0x5b41bb81a48077 0xabc0e6803b040e 0x4c004800f055a 0x20c06c403b8052) (w 0x12434a803b006a 0xa43cd80290ce6 0xf604080a08077 0x24007879f0076)))))) (q (q (q (q (q (w 0xa433980490026 0x170c41284028077 0x27a433e403f8d02 0x7ca020c5e30d0a) (w 0x2843648b3f017a 0x50c0a080410622 0xcfa020c1250076 0x1a9c2f985d30e06)) (q (w 0xec0a081430082 0x28d437b8117146a 0x152c01f4041824a 0xec0a081430142) (w 0x1e9c2df8041006a 0x2fbc1c2403f802e 0x77401f404185ea 0x247c01fc0170f4e))) (q (q (w 0x14c4f14049802e 0x1440434037806e 0x2a4017404d807e 0x1242f18685009a) (w 0x104c042803f00a2 0x12401a89c508aa 0x50401f849d024a 0xe4c078402f8076)) (q (w 0xd42098049005e 0x5c096402f8092 0xfe00b81288077 0x1722026c0170c3d) (w 0x5c1014053802e 0x5e00b821080b3 0x12401786b101e1 0x62a017c0490042)))) (q (q (q (w 0x63412140498326 0xc117405d967e 0x9c178804080bf 0x1be37b80d48083) (w 0x1b445b6842b06b9 0xefc5728157051a 0x17c28b8003025e 0x1de5be86f7005e)) (q (w 0x1760b7805d00dd 0x33b43d6817103e5 0x17c02e807700de 0x624351405d805e) (w 0x62c02e86db015a 0x28d4017805f0a2e 0x1be04586aa80bb 0x17c28b805d0001))) (q (q (w 0x13c51a86f7005e 0x62c51a80da8003 0x17c28b8001036e 0x145c0054001805e) (w 0x62c249802f00be 0x179a000c001006a 0x25ec0c7400b8416 0xc440318180805f)) (q (w 0x19ac562865d038a 0x13c51a8667184e 0x19a433080270316 0xa432b81430b82) (w 0x401380190cb6 0x327c028804080bb 0x105433083110e52 0x432b805d087a))))) (q (q (q (q (w 0x1241264041804e 0x17fc07582650a96 0xa402e8671027a 0x9c32b80190cb6) (w 0x402086610002 0x602e8413004e 0x15f2014c02300a9 0x7c02c4041827e)) (q (w 0x28cc55781fe803f 0x94c0004049870a 0x156135800080a3 0x202cc1f90001) (w 0x3d4000405d81ee 0x20612f800080ef 0x2041c2710001 0x7ac000408584da))) (q (q (w 0x1c60388000810f 0x2026c04d0001 0xa54000408b8b8a 0x23e28f8000811b) (w 0x204cc9f50001 0x279c000409b85ae 0x27e5138000813b 0x2051c3050001)) (q (w 0x18400040a58dca 0x2ae3fe800080c3 0x2056c36f0001 0x233400040af909a) (w 0x2ce1ce80008163 0x205ac47d0001 0x5ac00040b785b6 0xe601c80008173)))) (q (q (q (w 0x2035c06b0001 0x6fc00040bb8276 0x17420486248003 0xfc432e40bd80ee) (w 0x25e04b87e8817f 0xfa02dcc9f00b5 0xee032803b0082 0x1ac04080850019)) (q (w 0x10601f895b008e 0x11e013805b0315 0xfe0a18069007d 0x11a02dc1430385) (w 0x50c04a406587ee 0xd4249806680d3 0x196013818b00ca 0x15f2023ca35008d))) (q (q (w 0x9c1d880bb0282 0x11c1e7803c80cf 0x194013807d0a1e 0x1960a08886808f) (w 0x17430180bd0ea5 0xf24003408180ee 0x802042c06b0146 0x1b4364409583ae)) (q (w 0x5d4229853f0d3e 0x12cc542406d80be 0x157c0bd811a8147 0x320402540c188a6) (w 0x127c03080290212 0x30e023804f00ae 0x12c48c83f10055 0x127c02780c30072))))))) (q (q (q (q (q (q (w 0x30e010805700c2 0xb3c08982750049 0x24404e809f02b2 0x112411d82bd016e) (w 0x2bc154809908de 0x34c0008567016a 0x602380510106 0x157c21582250341)) (q (w 0xac00084530236 0x60618573009e 0xf6c01f81ef0b9d 0x1a8c30686e10b3a) (w 0xe4060807c804b 0x30c013818b0002 0x8b405040018042 0x9c01481091232))) (q (q (w 0x13c51a800100c2 0xa60238057090a 0x29a015c3c90289 0x9c02b84850052) (w 0x22408440298002 0x16fc000818b009e 0x25ec17b403f8052 0x184014803f0072)) (q (w 0x20c11a8a648053 0x4050403f858e 0xa40c580350926 0x4640a180408113) (w 0x262c28a81ef004a 0x246405c80270112 0x12840308415007e 0x96014804700ae)))) (q (q (q (w 0x167402d81ef0231 0x174050898b0a2a 0x124c0008027004a 0x246405c818b006a) (w 0x1840148415007e 0x9a40194025808e 0x9c03480a10a2a 0xce0c580350926)) (q (w 0x1674666805b0231 0x174050817d0a2a 0xd424980270066 0x42420a80b90316) (w 0xfc0128af9008e 0x1054023800100c2 0x124c01b40258052 0x20400680ac8067))) (q (q (w 0x50c04280a50792 0x4030818b0066 0xa420a809b006a 0x2f2403e8039008e) (w 0xc7a006c027004a 0x2b40558097012a 0x11c0c5806700d2 0xce0138bc90072)) (q (w 0x16e201bc1430109 0x2a42fc85eb0562 0x16401b8097030a 0x17403b830f03ae) (w 0x3457c80a30066 0x9401c807d1792 0xa40138047082a 0x16fc01e400d8316))))) (q (q (q (q (w 0x60148001001a 0x13c3358a35017d 0x1842ff866107ae 0x2832006c001004e) (w 0x9c0a180a50792 0x42457c8410804b 0x19c401285c1199a 0xf5c0c5809b007e)) (q (w 0x11c03085ff0cc2 0x24c3374025804e 0x3401a8415004a 0x17fc2f0866107ae) (w 0x36000802700c2 0xe403e80e10ce1 0x42ff85e1001a 0xaa000c02700c2))) (q (q (w 0x2c94006c06b014a 0x40308003025e 0x1b40054025808e 0x6402f8517005e) (w 0xe451a80031232 0x9c00080610006 0x352005c04f004a 0x17c00580110042)) (q (w 0x601380010032 0x1241de801f0029 0x11c17a8385010e 0x554187400b8002) (w 0x46023805d00b2 0x1b7c37681710d55 0xa7c2d4808a802b 0x50401180830002)))) (q (q (q (w 0x6601c8001008e 0x9c57c800b0061 0x28d420a8021090a 0x2922005c0510032) (w 0x12c037401980aa 0x6d420b8c7e803f 0x312c00589190142 0x1e402140218316)) (q (w 0xbb4029804502b2 0x1ec0a08071008e 0x11c00640238002 0x8c03e801d001b) (w 0x24640008141004e 0x8200ec0610016 0x17403980050e52 0x9c00080530e86))) (q (q (w 0x82002c01d00c2 0x9c00e80051792 0xec021400580c2 0x11c03d800d0022) (w 0x40a08071004e 0x3cc28e40038006 0x3600081410482 0x62c0da806303a9)) (q (w 0x66c00a85d68023 0x2114006801f0022 0x1402f89190006 0x184005818b1896) (w 0x304405e80ac8007 0x34405882e7006a 0x11c03d8b0f009e 0x504001808f0016)))))) (q (q (q (q (w 0x1c03940058002 0x1d0c02b805d0166 0x23c03a804700a6 0x512003c0010282) (w 0xc4a006c04700d6 0x9c03e80610016 0x23c0028007001a 0x40a0800300ea)) (q (w 0x1fc00c8000800f 0x1d40478005000e 0x403081410006 0x167428a802c8007) (w 0x5743a98a8b0a7e 0x2ec026815b02b2 0xc640a0806500e2 0x40c5800b0006))) (q (q (w 0xe1578001804e 0x2002c0090001 0x3c0004007855a 0x2e00980008013) (w 0x143428a808d0cb5 0x360008003000e 0x5bc0eb80170071 0x23434d865b02da)) (q (w 0x1a44006801b0a7e 0x1c00180010d1a 0x1a4400682070142 0x400580050012) (w 0x13c1ad40038316 0x1a42002c0010006 0x140508001001a 0x13c34986890922)))) (q (w 0xd6c51a80010006 0x125c00680a10002 0xc580010d22 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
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
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h48 h79 h87 h95 h96 h109 h112 h115 h123 h125 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1328 82),(R (R u48 Z2457 48) u176 176),Z3945⟩,⟨Z401,(R u96 Z1541 96),Z2804,Z4061⟩,⟨Z704,(R Z1904 u109 109),Z3016,Z704⟩,⟨(R u82 Z1000 82),(R u98 Z2161 98),(R u63 Z3244 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1393 u95 95) u123 123),Z2603,Z3986⟩,⟨(R Z507 u66 66),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z2855 u87 87) u115 115),Z4107⟩,⟨(R u79 Z768 79),Z1985,(R Z3093 u188 188),(R u79 Z768 79)⟩,⟨(R Z1075 u87 87),(R Z2222 u123 123),Z3606,(R Z1075 u87 87)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1439 96),(R Z2724 u181 181),(R Z4022 u87 87)⟩,⟨Z554,(R u98 Z1740 98),(R Z2910 u128 128),(R (R Z4127 u109 109) u115 115)⟩,⟨(R u96 (R u79 Z809 79) 96),(R u48 Z2031 48),(R u63 Z3128 63),(R u96 (R u79 Z809 79) 96)⟩,⟨Z1182,Z2269,Z3901,Z1182⟩⟩,⟨⟨Z300,(R (R Z1499 u95 95) u125 125),Z2755,(R Z4040 u109 109)⟩,⟨Z613,(R u98 Z1829 98),Z2965,(R Z4157 u115 115)⟩,⟨(R u82 Z907 82),Z2094,(R (R Z3224 u125 125) u128 128),(R u82 Z907 82)⟩,⟨Z1268,(R (R Z2376 u109 109) u112 112),Z3923,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1337,(R (R u48 Z2461 48) u176 176),(R Z3951 u109 109)⟩,⟨(R u65 Z434 65),Z1551,(R u63 Z2811 63),Z4080⟩,⟨Z718,(R u98 Z1936 98),(R u63 Z3024 63),Z718⟩,⟨(R u82 Z1010 82),(R Z2195 u171 171),(R u127 Z3260 127),(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1421 96),Z2647,(R Z3998 u109 109)⟩,⟨Z522,(R u98 (R u65 Z1689 65) 98),(R Z2883 u184 184),Z4111⟩,⟨(R (R u79 Z774 79) u95 95),Z2005,Z3112,(R (R u79 Z774 79) u95 95)⟩,⟨(R u82 Z1109 82),(R u48 Z2229 48),Z3641,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1469 u157 157),Z2730,(R Z4027 u87 87)⟩,⟨Z562,Z1752,(R Z2935 u185 185),(R Z4131 u109 109)⟩,⟨(R u96 Z817 96),Z2044,(R u63 Z3138 63),(R u96 Z817 96)⟩,⟨(R u96 Z1223 96),Z2282,Z3907,(R u96 Z1223 96)⟩⟩,⟨⟨(R u79 Z331 79),Z1520,Z2781,Z4045⟩,⟨Z618,(R u98 Z1839 98),Z2989,Z4161⟩,⟨(R u82 Z914 82),(R Z2115 u109 109),(R u63 Z3232 63),(R u82 Z914 82)⟩,⟨Z1277,Z2382,Z3929,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1366 u155 155),(R Z2537 u115 115),Z3957⟩,⟨(R u65 Z446 65),(R (R Z1574 u15 15) u32 32),(R u63 Z2820 63),(R Z4092 u115 115)⟩,⟨Z723,(R u98 Z1944 98),(R u63 Z3031 63),Z723⟩,⟨Z1023,Z2205,(R u63 (R u48 Z3267 48) 63),Z1023⟩⟩,⟨⟨Z175,(R u96 Z1427 96),Z2691,Z4010⟩,⟨(R u79 Z543 79),(R u34 (R Z1729 u2 2) 34),Z2891,Z4117⟩,⟨Z788,Z2009,(R (R Z3119 u123 123) u128 128),Z788⟩,⟨(R u82 Z1119 82),(R u48 Z2240 48),Z3813,(R u82 Z1119 82)⟩⟩,⟨⟨Z244,Z1478,Z2739,(R Z4031 u87 87)⟩,⟨Z599,Z1790,Z2948,Z4146⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2058 u112 112),(R Z3198 u190 190),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1227,Z2329,Z3913,Z1227⟩⟩,⟨⟨(R u79 Z344 79),(R u96 Z1530 96),Z2788,Z4049⟩,⟨(R u79 Z647 79),Z1854,Z2997,Z4165⟩,⟨Z951,(R u98 Z2145 98),(R u63 Z3236 63),Z951⟩,⟨Z1285,(R u63 Z2394 63),Z3935,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1388 u95 95),(R u98 (R u82 Z2577 82) 98),(R Z3981 u87 87)⟩,⟨(R u65 Z452 65),(R u96 Z1649 96),(R u63 Z2826 63),Z4100⟩,⟨(R u79 Z755 79),Z1958,Z3071,(R u79 Z755 79)⟩,⟨Z1069,Z2218,Z3317,Z1069⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1433 96),(R Z2697 u115 115),(R Z4017 u87 87)⟩,⟨Z547,(R u98 Z1735 98),Z2901,Z4121⟩,⟨(R u79 Z804 79),(R u48 Z2020 48),(R Z3123 u128 128),(R u79 Z804 79)⟩,⟨(R Z1151 u151 151),Z2257,Z3895,(R Z1151 u151 151)⟩⟩,⟨⟨Z289,(R Z1494 u95 95),(R Z2750 u125 125),Z4036⟩,⟨Z607,(R u34 Z1810 34),(R (R Z2961 u123 123) u125 125),(R Z4153 u115 115)⟩,⟨(R u82 Z901 82),Z2065,Z3220,(R u82 Z901 82)⟩,⟨Z1248,Z2339,Z3917,Z1248⟩⟩,⟨⟨Z385,Z1536,Z2795,(R Z4055 u109 109)⟩,⟨(R Z669 u109 109),Z1882,Z3004,(R Z669 u109 109)⟩,⟨(R u18 Z974 18),(R u98 Z2154 98),(R u63 Z3240 63),(R u18 Z974 18)⟩,⟨(R u82 Z1319 82),(R u127 (R u79 Z2427 79) 127),Z3939,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1329 82),(R (R u48 Z2458 48) u176 176),Z3948⟩,⟨Z403,(R u96 Z1542 96),Z2805,Z4062⟩,⟨Z705,Z1905,Z3017,Z705⟩,⟨(R u82 Z1007 82),Z2170,(R u63 Z3245 63),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1394,(R Z2615 u179 179),Z3992⟩,⟨(R Z509 u66 66),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2859,(R Z4108 u115 115)⟩,⟨(R (R u79 Z771 79) u95 95),Z1991,(R Z3094 u188 188),(R (R u79 Z771 79) u95 95)⟩,⟨(R u18 Z1089 18),Z2223,Z3632,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1440,(R Z2726 u181 181),(R Z4023 u87 87)⟩,⟨(R u79 Z555 79),(R u98 Z1742 98),(R Z2911 u128 128),(R Z4128 u109 109)⟩,⟨(R u96 (R u79 Z811 79) 96),Z2040,(R u63 Z3135 63),(R u96 (R u79 Z811 79) 96)⟩,⟨Z1189,(R Z2270 u112 112),Z3902,Z1189⟩⟩,⟨⟨Z310,Z1500,Z2767,Z4042⟩,⟨Z614,(R u98 Z1836 98),Z2966,Z4158⟩,⟨(R u82 Z909 82),Z2100,(R (R Z3225 u125 125) u128 128),(R u82 Z909 82)⟩,⟨Z1271,(R (R Z2377 u109 109) u112 112),Z3924,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1341,Z2488,Z3954⟩,⟨(R u65 Z437 65),(R u63 Z1566 63),(R u63 Z2814 63),Z4082⟩,⟨Z719,(R u98 Z1937 98),(R u63 Z3025 63),Z719⟩,⟨(R u82 Z1011 82),Z2197,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1424,Z2652,Z4004⟩,⟨(R u79 Z539 79),(R u98 (R u65 Z1692 65) 98),(R Z2884 u184 184),Z4112⟩,⟨(R (R u79 Z775 79) u95 95),Z2006,Z3113,(R (R u79 Z775 79) u95 95)⟩,⟨(R u82 Z1113 82),(R u48 Z2230 48),Z3756,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1470 u157 157),Z2732,(R (R Z4028 u87 87) u115 115)⟩,⟨Z565,Z1763,(R Z2938 u185 185),(R Z4132 u109 109)⟩,⟨(R u96 Z820 96),Z2047,(R u63 Z3139 63),(R u96 Z820 96)⟩,⟨Z1224,(R Z2297 u173 173),(R Z3908 u109 109),Z1224⟩⟩,⟨⟨Z333,(R u96 Z1527 96),Z2782,Z4046⟩,⟨Z628,(R u98 Z1840 98),Z2992,Z4162⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2116 u109 109),(R u63 Z3233 63),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1280,(R u63 (R u48 Z2385 48) 63),(R Z3930 u109 109),Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1367 u155 155),(R Z2538 u115 115),Z3958⟩,⟨(R u65 Z447 65),(R u96 Z1643 96),(R u63 Z2821 63),Z4094⟩,⟨(R u79 Z751 79),(R u98 Z1948 98),(R u63 Z3035 63),(R u79 Z751 79)⟩,⟨Z1038,Z2209,(R u63 Z3269 63),Z1038⟩⟩,⟨⟨Z184,Z1429,Z2692,Z4012⟩,⟨(R u79 Z544 79),(R u98 Z1730 98),Z2892,(R Z4118 u115 115)⟩,⟨(R u48 Z790 48),Z2010,(R (R Z3120 u123 123) u128 128),(R u48 Z790 48)⟩,⟨(R u82 Z1120 82),(R u48 Z2242 48),Z3848,(R u82 Z1120 82)⟩⟩,⟨⟨Z275,Z1479,Z2745,(R Z4032 u87 87)⟩,⟨Z600,(R Z1795 u115 115),Z2958,Z4148⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2059 u112 112),(R Z3199 u190 190),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1228 96),(R u48 Z2330 48),Z3914,(R u96 Z1228 96)⟩⟩,⟨⟨(R Z349 u87 87),Z1532,Z2789,Z4052⟩,⟨Z652,Z1866,Z2998,Z4166⟩,⟨(R (R Z965 u87 87) u115 115),(R u98 Z2148 98),(R u63 Z3237 63),(R (R Z965 u87 87) u115 115)⟩,⟨Z1286,(R u63 Z2396 63),Z3936,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),(R Z3982 u87 87)⟩,⟨Z486,(R u96 (R Z1653 u95 95) 96),(R u127 Z2834 127),Z4102⟩,⟨(R u79 Z757 79),(R Z1982 u167 167),Z3085,(R u79 Z757 79)⟩,⟨(R Z1070 u87 87),(R Z2219 u123 123),Z3328,(R Z1070 u87 87)⟩⟩,⟨⟨(R Z191 u66 66),Z1436,Z2699,(R Z4018 u87 87)⟩,⟨Z548,(R u98 Z1736 98),(R Z2906 u128 128),Z4122⟩,⟨(R u79 Z805 79),Z2021,(R u63 Z3125 63),(R u79 Z805 79)⟩,⟨(R Z1153 u151 151),Z2258,Z3896,(R Z1153 u151 151)⟩⟩,⟨⟨Z293,(R (R Z1495 u95 95) u125 125),(R Z2751 u125 125),Z4037⟩,⟨Z608,(R u98 Z1826 98),(R Z2962 u123 123),(R Z4154 u115 115)⟩,⟨(R u82 Z902 82),Z2076,Z3221,(R u82 Z902 82)⟩,⟨Z1262,(R u48 Z2345 48),Z3918,Z1262⟩⟩,⟨⟨Z389,(R u96 Z1538 96),Z2799,Z4058⟩,⟨Z701,Z1894,Z3007,Z701⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),(R u63 Z3241 63),(R u82 Z997 82)⟩,⟨(R u82 Z1322 82),(R u127 (R u79 Z2428 79) 127),Z3942,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1331 82),(R (R u48 Z2459 48) u176 176),Z3949⟩,⟨Z404,Z1545,Z2806,Z4063⟩,⟨Z707,(R u34 Z1922 34),(R u63 Z3019 63),Z707⟩,⟨(R u82 Z1008 82),(R Z2191 u171 171),(R u63 Z3246 63),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1404,(R Z2616 u179 179),Z3994⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1668 1) 34),Z2862,Z4109⟩,⟨(R u79 Z772 79),Z1997,(R Z3096 u188 188),(R u79 Z772 79)⟩,⟨(R u82 Z1103 82),(R u48 Z2224 48),Z3635,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1444,Z2727,(R (R Z4024 u87 87) u109 109)⟩,⟨(R u79 Z556 79),(R u98 (R Z1745 u66 66) 98),Z2912,(R Z4129 u109 109)⟩,⟨Z814,Z2041,(R u63 Z3136 63),Z814⟩,⟨Z1192,(R Z2271 u112 112),Z3905,Z1192⟩⟩,⟨⟨(R u79 Z328 79),Z1510,Z2768,Z4043⟩,⟨Z616,(R u98 Z1837 98),Z2977,Z4159⟩,⟨(R u82 Z910 82),Z2106,(R (R Z3226 u125 125) u128 128),(R u82 Z910 82)⟩,⟨Z1273,(R (R Z2378 u109 109) u112 112),Z3927,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1363 u155 155),Z2499,(R Z3955 u115 115)⟩,⟨(R u65 Z440 65),(R u63 Z1568 63),(R u63 Z2815 63),(R Z4084 u109 109)⟩,⟨Z720,(R u98 Z1942 98),(R u63 Z3029 63),Z720⟩,⟨(R u82 Z1012 82),Z2198,(R u63 Z3265 63),(R u82 Z1012 82)⟩⟩,⟨⟨Z139,(R u96 Z1425 96),Z2673,(R Z4006 u115 115)⟩,⟨Z541,(R u98 (R u65 Z1694 65) 98),Z2886,Z4113⟩,⟨(R (R u79 Z776 79) u95 95),Z2007,Z3117,(R (R u79 Z776 79) u95 95)⟩,⟨(R u82 Z1114 82),Z2233,Z3773,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1471 u157 157),Z2733,(R Z4029 u87 87)⟩,⟨Z594,Z1777,Z2946,(R Z4142 u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2053,(R u63 Z3140 63),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 Z1225 96),(R Z2299 u173 173),Z3911,(R u96 Z1225 96)⟩⟩,⟨⟨(R u79 Z335 79),(R u96 Z1528 96),Z2783,Z4047⟩,⟨(R u79 Z645 79),(R u98 Z1841 98),Z2994,Z4163⟩,⟨Z917,Z2117,(R u63 Z3234 63),Z917⟩,⟨Z1282,(R u63 (R u48 Z2388 48) 63),Z3933,Z1282⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1369,(R u34 (R u18 Z2551 18) 34),Z3959⟩,⟨(R u65 Z449 65),(R u96 Z1644 96),(R u63 Z2823 63),Z4096⟩,⟨(R u79 Z752 79),(R u98 Z1949 98),(R u63 Z3036 63),(R u79 Z752 79)⟩,⟨Z1057,Z2211,(R u63 (R u48 Z3270 48) 63),Z1057⟩⟩,⟨⟨Z185,Z1430,Z2693,Z4014⟩,⟨(R u79 Z545 79),(R u98 Z1731 98),Z2897,Z4119⟩,⟨(R u48 Z792 48),Z2011,(R Z3121 u123 123),(R u48 Z792 48)⟩,⟨(R u82 Z1121 82),Z2252,Z3854,(R u82 Z1121 82)⟩⟩,⟨⟨Z277,Z1481,(R Z2747 u125 125),(R Z4033 u87 87)⟩,⟨Z601,(R Z1796 u115 115),(R (R Z2959 u123 123) u125 125),Z4150⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2063 u112 112),(R Z3200 u190 190),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1231 u87 87),(R u48 Z2332 48),Z3915,(R Z1231 u87 87)⟩⟩,⟨⟨Z353,Z1533,Z2793,Z4053⟩,⟨(R u79 Z656 79),Z1867,Z3001,Z4167⟩,⟨(R (R Z966 u87 87) u115 115),(R u98 Z2151 98),(R u63 Z3238 63),(R (R Z966 u87 87) u115 115)⟩,⟨(R u18 Z1306 18),(R u63 Z2399 63),Z3937,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3983⟩,⟨Z497,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u127 Z2840 127),Z4103⟩,⟨(R u79 Z761 79),(R Z1983 u167 167),Z3086,(R u79 Z761 79)⟩,⟨(R Z1071 u87 87),(R Z2220 u123 123),Z3488,(R Z1071 u87 87)⟩⟩,⟨⟨(R Z193 u66 66),(R u96 Z1437 96),Z2700,(R Z4020 u87 87)⟩,⟨(R u79 Z550 79),(R u98 Z1737 98),(R Z2907 u128 128),Z4123⟩,⟨(R u96 (R u79 Z806 79) 96),(R u48 Z2025 48),(R u63 Z3126 63),(R u96 (R u79 Z806 79) 96)⟩,⟨(R Z1154 u151 151),Z2259,Z3899,(R Z1154 u151 151)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1496 u95 95) u125 125),(R Z2752 u125 125),Z4038⟩,⟨Z611,(R u98 Z1827 98),(R Z2963 u125 125),(R Z4155 u115 115)⟩,⟨(R u82 Z903 82),Z2077,Z3222,(R u82 Z903 82)⟩,⟨Z1264,Z2374,Z3921,Z1264⟩⟩,⟨⟨Z398,(R u96 Z1539 96),Z2800,(R Z4059 u115 115)⟩,⟨Z702,(R Z1900 u109 109),Z3013,Z702⟩,⟨(R u82 Z998 82),(R u98 Z2158 98),(R u63 Z3242 63),(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R u48 Z2446 48),(R Z3943 u87 87),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1332 82),(R (R u48 Z2460 48) u176 176),Z3950⟩,⟨Z405,Z1546,(R u63 Z2808 63),Z4064⟩,⟨Z716,(R u98 Z1932 98),(R u63 Z3023 63),Z716⟩,⟨(R u82 Z1009 82),(R Z2193 u171 171),(R (R u63 Z3247 63) u191 191),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1414,(R Z2620 u179 179),Z3996⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),(R Z2880 u184 184),Z4110⟩,⟨(R (R u79 Z773 79) u95 95),Z2003,Z3111,(R (R u79 Z773 79) u95 95)⟩,⟨(R u82 Z1107 82),(R u48 Z2228 48),Z3639,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1447,Z2729,(R Z4026 u87 87)⟩,⟨(R u79 Z557 79),Z1746,(R Z2934 u185 185),(R Z4130 u109 109)⟩,⟨(R u96 Z815 96),Z2043,(R u63 Z3137 63),(R u96 Z815 96)⟩,⟨(R u96 Z1222 96),(R Z2275 u112 112),Z3906,(R u96 Z1222 96)⟩⟩,⟨⟨Z330,Z1519,Z2778,(R Z4044 u115 115)⟩,⟨Z617,(R u98 Z1838 98),Z2978,Z4160⟩,⟨(R u82 Z912 82),(R Z2112 u109 109),(R (R Z3227 u125 125) u128 128),(R u82 Z912 82)⟩,⟨Z1274,(R (R Z2379 u109 109) u112 112),Z3928,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1364 u155 155),Z2513,Z3956⟩,⟨(R u65 Z443 65),(R u63 Z1571 63),(R u63 Z2817 63),Z4090⟩,⟨Z721,(R u98 Z1943 98),(R u63 Z3030 63),Z721⟩,⟨Z1021,Z2200,(R u63 Z3266 63),Z1021⟩⟩,⟨⟨Z172,(R u96 Z1426 96),Z2690,Z4008⟩,⟨Z542,(R u98 (R u65 Z1695 65) 98),Z2889,(R Z4114 u109 109)⟩,⟨Z777,Z2008,(R (R Z3118 u123 123) u128 128),Z777⟩,⟨(R u82 Z1115 82),(R u48 Z2235 48),Z3799,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1473 u157 157),Z2736,(R Z4030 u87 87)⟩,⟨Z598,Z1781,Z2947,Z4144⟩,⟨(R u82 (R u65 Z859 65) 82),Z2056,Z3177,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1226 96),(R Z2300 u173 173),(R Z3912 u115 115),(R u96 Z1226 96)⟩⟩,⟨⟨(R u79 Z341 79),(R u96 Z1529 96),Z2787,Z4048⟩,⟨(R u79 Z646 79),Z1852,Z2995,Z4164⟩,⟨Z935,(R u34 Z2131 34),(R u63 Z3235 63),Z935⟩,⟨Z1283,(R u63 (R u48 Z2390 48) 63),(R Z3934 u115 115),Z1283⟩⟩⟩,⟨⟨⟨Z88,Z1370,(R u34 (R u18 Z2561 18) 34),Z3960⟩,⟨(R u65 Z450 65),(R u96 Z1646 96),(R u63 Z2824 63),Z4098⟩,⟨(R u79 Z754 79),Z1955,(R u63 Z3037 63),(R u79 Z754 79)⟩,⟨Z1058,(R Z2217 u123 123),(R u63 (R u48 Z3272 48) 63),Z1058⟩⟩,⟨⟨(R Z189 u66 66),(R u96 Z1432 96),(R Z2696 u115 115),Z4016⟩,⟨Z546,(R u98 Z1732 98),Z2898,Z4120⟩,⟨(R u48 Z795 48),(R u48 Z2019 48),(R (R Z3122 u123 123) u128 128),(R u48 Z795 48)⟩,⟨Z1126,Z2253,Z3866,Z1126⟩⟩,⟨⟨Z287,Z1490,(R Z2748 u125 125),Z4034⟩,⟨Z605,Z1799,(R (R Z2960 u123 123) u125 125),Z4152⟩,⟨(R u18 (R Z900 u2 2) 18),Z2064,(R Z3201 u190 190),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1235,(R u48 Z2333 48),Z3916,Z1235⟩⟩,⟨⟨Z382,Z1535,Z2794,Z4054⟩,⟨(R u79 Z658 79),Z1881,Z3003,(R u79 Z658 79)⟩,⟨(R (R Z969 u87 87) u115 115),(R u98 Z2152 98),(R u63 Z3239 63),(R (R Z969 u87 87) u115 115)⟩,⟨(R u82 Z1316 82),(R u127 Z2425 127),Z3938,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3984⟩,⟨Z498,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u127 Z2846 127),(R Z4104 u109 109)⟩,⟨(R u79 Z763 79),(R Z1984 u167 167),(R Z3092 u188 188),(R u79 Z763 79)⟩,⟨(R Z1072 u87 87),(R Z2221 u123 123),Z3496,(R Z1072 u87 87)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1438 96),(R Z2722 u181 181),(R Z4021 u87 87)⟩,⟨(R u79 Z551 79),(R u98 Z1739 98),(R Z2909 u128 128),(R Z4126 u109 109)⟩,⟨(R u79 Z808 79),(R u48 Z2028 48),(R u63 Z3127 63),(R u79 Z808 79)⟩,⟨(R Z1155 u151 151),Z2265,(R Z3900 u87 87),(R Z1155 u151 151)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1497 u95 95) u125 125),Z2753,Z4039⟩,⟨Z612,(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),(R Z4156 u115 115)⟩,⟨(R u82 Z906 82),Z2093,Z3223,(R u82 Z906 82)⟩,⟨Z1265,Z2375,(R Z3922 u87 87),Z1265⟩⟩,⟨⟨Z400,(R u96 Z1540 96),Z2802,Z4060⟩,⟨Z703,(R Z1903 u109 109),Z3015,Z703⟩,⟨(R u82 Z999 82),(R u98 Z2160 98),(R u63 Z3243 63),(R u82 Z999 82)⟩,⟨(R u82 Z1325 82),(R (R u48 Z2456 48) u176 176),Z3944,(R u82 Z1325 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
