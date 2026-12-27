import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 35738222026781) (lf 531488535422451794) (lf 14362165334)) (node (lf 14228299922) (lf 8560262142083443769480) (lf 139104664527069) (lf 14228299922)) (node (lf 15637815465) (lf 16443449557) (lf 12214255640) (lf 15637815465)) (node (lf 100617462112403) (lf 128108608643271) (lf 138550143057966) (lf 100617462112403))) (node (node (lf 13356032135) (lf 4722659250934311747632) (lf 139104933028083) (lf 16241279077)) (node (lf 12550627475) (lf 15906513101) (lf 8658067521) (lf 12550627475)) (node (lf 1417261) (lf 118761685827734) (lf 12214255644) (lf 1417261)) (node (lf 12416622741) (lf 132506789404841) (lf 13087752250) (lf 12416622741))) (node (node (lf 1155085) (lf 1745097) (lf 7986896951) (lf 136355683172466)) (node (lf 1384611) (lf 113813011087502) (lf 3342667) (lf 1384611)) (node (lf 4058562945784431853582) (lf 423388948615217178) (lf 12482723875) (lf 4058562945784431853582)) (node (lf 828762948696850582) (lf 495454789460115498) (lf 1876032) (lf 828762948696850582))) (node (node (lf 13892968591) (lf 127008023044231) (lf 136905574121656) (lf 13892968591)) (node (lf 100616656707719) (lf 50033618214931) (lf 12482723856) (lf 100616656707719)) (node (lf 62126769446959) (lf 1035953273856082082) (lf 16644333688) (lf 62126769446959)) (node (lf 136351858475176) (lf 7449960495) (lf 16241942642) (lf 136351858475176)))) (node (node (node (lf 1597575) (lf 68723839311901) (lf 16443662563) (lf 138552827412566)) (node (lf 47832447000599) (lf 50033081278475) (lf 1056879) (lf 47832447000599)) (node (lf 1400875) (lf 1761367) (lf 13825064984) (lf 1400875)) (node (lf 102816619585683) (lf 127558852821190) (lf 113261912113206) (lf 102816619585683))) (node (node (lf 13422895238) (lf 576496490458316848) (lf 139104933028053) (lf 15435907174)) (node (lf 1269911) (lf 4058707078566841499718) (lf 3162371) (lf 1269911)) (node (lf 12684992683) (lf 66526426882121) (lf 13825064988) (lf 12684992683)) (node (lf 9002857885867424759956) (lf 136905372803241) (lf 12483076154) (lf 9002857885867424759956))) (node (node (lf 112711552835723) (lf 1876181) (lf 2039929) (lf 112711552835723)) (node (lf 1482921) (lf 62127843434513) (lf 3342697) (lf 1482921)) (node (lf 97318524510351) (lf 16980353237) (lf 13825064995) (lf 97318524510351)) (node (lf 100617260679318) (lf 139104396091597) (lf 16241279040) (lf 100617260679318))) (node (node (lf 1204243) (lf 8486466154191170060422) (lf 2072819) (lf 1204243)) (node (lf 127005338427527) (lf 133604958691475) (lf 14362001424) (lf 127005338427527)) (node (lf 62126769446929) (lf 893029) (lf 11677466670) (lf 62126769446929)) (node (lf 279256166205636634) (lf 1974385) (lf 13825163342) (lf 279256166205636634)))) (node (node (node (lf 1335443) (lf 138551150149804) (lf 16309313747) (lf 16107044954)) (node (lf 12282159239) (lf 112163810721930) (lf 974943) (lf 12282159239)) (node (lf 90068884478223274941366282) (lf 4353854987594686316566) (lf 15435874328) (lf 90068884478223274941366282)) (node (lf 6863008549520194945170) (lf 127558852591782) (lf 126456051843126) (lf 6863008549520194945170))) (node (node (lf 13624254603) (lf 1663171) (lf 9298262528114529304756) (lf 138553901154406)) (node (lf 10335993998) (lf 114912858300615) (lf 3195173) (lf 10335993998)) (node (lf 15906250925) (lf 14564384969) (lf 15435874332) (lf 15906250925)) (node (lf 4353710855362368126998) (lf 9150666052578913616040) (lf 131953878499386) (lf 4353710855362368126998))) (node (node (lf 43431850270727) (lf 56630151012359) (lf 4722911483303528431672) (lf 43431850270727)) (node (lf 1876149) (lf 132505178595529) (lf 3252619) (lf 1876149)) (node (lf 96768768688294) (lf 6376087631) (lf 1335386) (lf 96768768688294)) (node (lf 35737953558553) (lf 1080994217999302828) (lf 14362001475) (lf 35737953558553))) (node (node (lf 10403111059) (lf 7047159881) (lf 2072701) (lf 10403111059)) (node (lf 8486322021408760414342) (lf 1089987672217763986) (lf 868368) (lf 8486322021408760414342)) (node (lf 131953275027628) (lf 1941733) (lf 11677679662) (lf 131953275027628)) (node (lf 12685107371) (lf 132506789224625) (lf 131955220676686) (lf 12685107371)))) (node (node (node (lf 11208351879) (lf 4228341815) (lf 2007157) (lf 15436914790)) (node (lf 963870385950048390) (lf 14027432139) (lf 778303) (lf 963870385950048390)) (node (lf 837765199746654370) (lf 118211661586583) (lf 16643981336) (lf 837765199746654370)) (node (lf 12416622771) (lf 108807456308923179341512744) (lf 136351656640566) (lf 12416622771))) (node (node (lf 11476885643) (lf 1646787) (lf 8121147479) (lf 16912449642)) (node (lf 1400995) (lf 114363102478534) (lf 3326251) (lf 1400995)) (node (lf 1433647) (lf 16711885001) (lf 16643981340) (lf 1433647)) (node (lf 101717107957927) (lf 59930564976683) (lf 1597504) (lf 101717107957927))) (node (node (lf 113811198697611) (lf 127008023060679) (lf 136905641238713) (lf 113811198697611)) (node (lf 30239724199943) (lf 1080978823360118984) (lf 229392) (lf 30239724199943)) (node (lf 1450033) (lf 1777873) (lf 1335402) (lf 1450033)) (node (lf 136901614297269) (lf 7584211023) (lf 15436636262) (lf 136901614297269))) (node (node (lf 14161240211) (lf 14564335817) (lf 576529479028670524) (lf 14161240211)) (node (lf 11879653543) (lf 14564368595) (lf 16912449552) (lf 11879653543)) (node (lf 32439284441139) (lf 4353927054535982596166) (lf 11677810734) (lf 32439284441139)) (node (lf 12550824091) (lf 132506722107568) (lf 14362034262) (lf 12550824091))))) (node (node (node (node (lf 1138823) (lf 68723839311931) (lf 531488535422451762) (lf 131955757547606)) (node (lf 14228553877) (lf 1663051) (lf 139104664395965) (lf 14228553877)) (node (lf 12416524425) (lf 14564368533) (lf 12482723864) (lf 12416524425)) (node (lf 133602945179827) (lf 128108608643239) (lf 102266795671606) (lf 133602945179827))) (node (node (lf 7305658333200028598407) (lf 576496490592567352) (lf 136905641320661) (lf 16242221170)) (node (lf 12550627467) (lf 15906611405) (lf 8658034801) (lf 12550627467)) (node (lf 3020251149) (lf 118211594469526) (lf 12482723868) (lf 3020251149)) (node (lf 16443187381) (lf 136904835915977) (lf 113262180548666) (lf 16443187381))) (node (node (lf 15944059559947) (lf 1876169) (lf 7986798679) (lf 138554706460786)) (node (lf 1417379) (lf 1712209) (lf 3318163) (lf 1417379)) (node (lf 4058562945784431820814) (lf 423388398255423514) (lf 12483584058) (lf 4058562945784431820814)) (node (lf 101167352135846) (lf 1941613) (lf 15435874368) (lf 101167352135846))) (node (node (lf 927837190347636870) (lf 8486466157489772093634) (lf 136905573990584) (lf 927837190347636870)) (node (lf 127005875314855) (lf 63228026183699) (lf 524304) (lf 127005875314855)) (node (lf 62125695688721) (lf 8929260084949279064226) (lf 16912769148) (lf 62125695688721)) (node (lf 136351858458792) (lf 7449927759) (lf 16644595832) (lf 136351858458792)))) (node (node (node (lf 1204363) (lf 103916332548268) (lf 16443662547) (lf 1876058)) (node (lf 12282159251) (lf 99740291179273090748661770) (lf 1056863) (lf 12282159251)) (node (lf 32438747504683) (lf 4353854988144777773126) (lf 14362001432) (lf 32438747504683)) (node (lf 133603213631667) (lf 127558852821158) (lf 117659958689846) (lf 133603213631667))) (node (node (lf 13423149193) (lf 614467) (lf 139104933028021) (lf 131956831289446)) (node (lf 1269903) (lf 4058707078566841499662) (lf 3187075) (lf 1269903)) (node (lf 15906218155) (lf 66526426882073) (lf 14362001436) (lf 15906218155)) (node (lf 1499191) (lf 136904835670185) (lf 15369453626) (lf 1499191))) (node (node (lf 13691617421) (lf 1026937276964864194) (lf 66528440393785) (lf 13691617421)) (node (lf 1876137) (lf 14027448525) (lf 3244397) (lf 1876137)) (node (lf 97318524477583) (lf 16980353229) (lf 13825761358) (lf 97318524477583)) (node (lf 1515577) (lf 139104396091565) (lf 16643981376) (lf 1515577))) (node (node (lf 10134659219) (lf 8486466157489704943750) (lf 2072763) (lf 10134659219)) (node (lf 127005875298439) (lf 133605092909203) (lf 737296) (lf 127005875298439)) (node (lf 132503030849709) (lf 958565) (lf 13087653934) (lf 132503030849709)) (node (lf 279256166205571098) (lf 62129722695761) (lf 15369617486) (lf 279256166205571098)))) (node (node (node (lf 1597587) (lf 4362592315) (lf 16309313715) (lf 16241279066)) (node (lf 14429642887) (lf 113263322349706) (lf 974911) (lf 14429642887)) (node (lf 102816082665643) (lf 119311441748167) (lf 868376) (lf 102816082665643)) (node (lf 8929043885775664726162) (lf 127008761233574) (lf 12214681654) (lf 8929043885775664726162))) (node (node (lf 10403045515) (lf 1728707) (lf 9298276040562678857908) (lf 16107044970)) (node (lf 352291) (lf 114912858300559) (lf 3260709) (lf 352291)) (node (lf 15906349229) (lf 16711885015) (lf 868380) (lf 15906349229)) (node (lf 4353683833214512447510) (lf 61030211084387) (lf 133053390143546) (lf 4353683833214512447510))) (node (node (lf 43433863553039) (lf 118211393167559) (lf 4464643554372395663416) (lf 43433863553039)) (node (lf 1026919682631073954) (lf 16174948559) (lf 3187075) (lf 1026919682631073954)) (node (lf 96768768688270) (lf 6376054863) (lf 1876131) (lf 96768768688270)) (node (lf 66524816023607) (lf 1135037413527748780) (lf 14362894422) (lf 66524816023607))) (node (node (lf 12013723795) (lf 14027399367) (lf 576529479565672540) (lf 12013723795)) (node (lf 8486322024707295297670) (lf 1089988771729391762) (lf 16107044880) (lf 8486322024707295297670)) (node (lf 131953275027624) (lf 2007269) (lf 11677769774) (lf 131953275027624)) (node (lf 12685107355) (lf 132506990739664) (lf 133054732320846) (lf 12685107355)))) (node (node (node (lf 13355835527) (lf 4228341807) (lf 68727597867123) (lf 868453)) (node (lf 1269787) (lf 14832738507) (lf 576525630872207422) (lf 1269787)) (node (lf 783720904639398026) (lf 118761685926086) (lf 16912449560) (lf 783720904639398026)) (node (lf 12685058227) (lf 108807751488355205353373736) (lf 138550679928886) (lf 12685058227))) (node (node (lf 13624369291) (lf 1679555) (lf 8121147447) (lf 133057014022256)) (node (lf 1466531) (lf 936862535504150670) (lf 3350935) (lf 1466531)) (node (lf 26941189349391) (lf 1117012018962530504) (lf 16912449564) (lf 26941189349391)) (node (lf 101717107957911) (lf 495455339820105802) (lf 13825065024) (lf 101717107957911))) (node (node (lf 11745222791) (lf 127008023109831) (lf 136905641107641) (lf 11745222791)) (node (lf 56628540203047) (lf 1728595) (lf 1335312) (lf 56628540203047)) (node (lf 35737416622125) (lf 14765719760) (lf 16107462768) (lf 35737416622125)) (node (lf 136901614297257) (lf 7584210991) (lf 868419) (lf 136901614297257))) (node (node (lf 14161436819) (lf 15638077641) (lf 16980549869) (lf 14161436819)) (node (lf 12416524455) (lf 14832804051) (lf 229400) (lf 12416524455)) (node (lf 32439284424723) (lf 4353927054535982596134) (lf 131953073193006) (lf 32439284424723)) (node (lf 12550758555) (lf 1085497268139327664) (lf 14362124374) (lf 12550758555))))) (node (node (node (node (lf 1204359) (lf 68723570860061) (lf 531488535422320690) (lf 133055269191766)) (node (lf 1237015) (lf 50033081294923) (lf 1139544861982818492) (lf 1237015)) (node (lf 15637881001) (lf 16443482325) (lf 524312) (lf 15637881001)) (node (lf 102816485367955) (lf 128108608413863) (lf 12214337590) (lf 102816485367955))) (node (node (lf 22541666230281) (lf 576496490592567344) (lf 136905641320629) (lf 16644874360)) (node (lf 102264984453258) (lf 8707854109071898132620) (lf 8658034753) (lf 102264984453258)) (node (lf 7315234859) (lf 1777753) (lf 524316) (lf 7315234859)) (node (lf 12685058197) (lf 136904835915945) (lf 117660227125306) (lf 12685058197))) (node (node (lf 24740957921293) (lf 1745101) (lf 7986798647) (lf 138555109113976)) (node (lf 1482915) (lf 44535523155985) (lf 3211625) (lf 1482915)) (node (lf 4058562945234340462606) (lf 1810525) (lf 1335360) (lf 4058562945234340462606)) (node (lf 101167352135830) (lf 68727060930667) (lf 868416) (lf 101167352135830))) (node (node (lf 360314359609671692) (lf 7896134315035445444742) (lf 136904768684216) (lf 360314359609671692)) (node (lf 100617059360903) (lf 133605092925651) (lf 1597456) (lf 100617059360903)) (node (lf 35737416605713) (lf 1089996469384528034) (lf 100067235512366) (lf 35737416605713)) (node (lf 1531963) (lf 7449927727) (lf 16913031292) (lf 1531963)))) (node (node (node (lf 1335435) (lf 138551150198964) (lf 16443662515) (lf 15435874394)) (node (lf 14429642899) (lf 113813212455051) (lf 1056831) (lf 14429642899)) (node (lf 32438747488267) (lf 4353854988144777773078) (lf 737304) (lf 32438747488267)) (node (lf 133602945163411) (lf 1044962122311188646) (lf 12214550582) (lf 133602945163411))) (node (node (lf 2885787659) (lf 680003) (lf 136905641074869) (lf 133056342933606)) (node (lf 1237135) (lf 4058707078566841466894) (lf 3350935) (lf 1237135)) (node (lf 12685025453) (lf 14564384981) (lf 737308) (lf 12685025453)) (node (lf 31339772796967) (lf 8855486620552901755048) (lf 126456320278586) (lf 31339772796967))) (node (node (lf 1171471) (lf 1630279) (lf 4722911483303528562776) (lf 1171471)) (node (lf 1482925) (lf 132505178595533) (lf 3285391) (lf 1482925)) (node (lf 96218744414351) (lf 138553297895628) (lf 14362001443) (lf 96218744414351)) (node (lf 35737953558581) (lf 132507057627309) (lf 16912449600) (lf 35737953558581))) (node (node (lf 10403094675) (lf 7047028807) (lf 1990843) (lf 10403094675)) (node (lf 6715398561535624495238) (lf 1089988771796639938) (lf 1875984) (lf 6715398561535624495238)) (node (lf 132503030849705) (lf 1876195) (lf 113261375242286) (lf 132503030849705)) (node (lf 279255615845777434) (lf 132507057856721) (lf 126457662455886) (lf 279255615845777434)))) (node (node (node (lf 873787397950750854) (lf 4362592311) (lf 16309182643) (lf 16643981402)) (node (lf 14429905047) (lf 1679437) (lf 909407) (lf 14429905047)) (node (lf 96218878664843) (lf 119311441748119) (lf 16107044888) (lf 96218878664843)) (node (lf 8929061900174174208146) (lf 1908841) (lf 131953610063926) (lf 8929061900174174208146))) (node (node (lf 11476787339) (lf 1859779) (lf 8121147507) (lf 16241279082)) (node (lf 417827) (lf 114912858267791) (lf 3309861) (lf 417827)) (node (lf 15906218125) (lf 136903762043081) (lf 16107044892) (lf 15906218125)) (node (lf 4353710855362368028694) (lf 61030211084363) (lf 136351925076026) (lf 4353710855362368028694))) (node (node (lf 11745222795) (lf 127007486189767) (lf 4722911483302723125304) (lf 11745222795)) (node (lf 1368103) (lf 16174948557) (lf 3219847) (lf 1368103)) (node (lf 96768768655502) (lf 1810649) (lf 15436374118) (lf 96768768655502)) (node (lf 66524279136281) (lf 7584211051) (lf 1597530) (lf 66524279136281))) (node (node (lf 14161207443) (lf 14564270279) (lf 576529479565672508) (lf 14161207443)) (node (lf 7046766631) (lf 1744981) (lf 16241278992) (lf 7046766631)) (node (lf 131953275011240) (lf 1892455) (lf 15369355310) (lf 131953275011240)) (node (lf 102816351084699) (lf 132506990739632) (lf 136353267253326) (lf 102816351084699)))) (node (node (node (lf 11208417415) (lf 4228309039) (lf 68727329415221) (lf 1876074)) (node (lf 50029725442059) (lf 15906480331) (lf 8658067577) (lf 50029725442059)) (node (lf 837764100167843978) (lf 972895731106496662) (lf 1335324) (lf 837764100167843978)) (node (lf 16443154611) (lf 136905372803303) (lf 12482773050) (lf 16443154611))) (node (node (lf 13624500363) (lf 1745091) (lf 7986896999) (lf 136355548954736)) (node (lf 1859747) (lf 114363102478478) (lf 3178821) (lf 1859747)) (node (lf 4058562945784431853606) (lf 423388948615282762) (lf 11678277678) (lf 4058562945784431853606)) (node (lf 101717107859607) (lf 495455339820105770) (lf 14362001472) (lf 101717107859607))) (node (node (lf 13892706439) (lf 118211393151111) (lf 136904835801273) (lf 13892706439)) (node (lf 100617059377319) (lf 50033618231379) (lf 11677319184) (lf 100617059377319)) (node (lf 35737416622121) (lf 1859683) (lf 16241279011) (lf 35737416622121)) (node (lf 101717040857256) (lf 7449960551) (lf 1597546) (lf 101717040857256))) (node (node (lf 7748434236364146507923) (lf 15638143177) (lf 16980549853) (lf 7748434236364146507923)) (node (lf 15637749927) (lf 16443416787) (lf 1335320) (lf 15637749927)) (node (lf 63225878470707) (lf 4353927054535982366758) (lf 133052584837166) (lf 63225878470707)) (node (lf 846779546229620890) (lf 1990771) (lf 15369683030) (lf 846779546229620890))))) (node (node (node (node (lf 1335431) (lf 68723839311925) (lf 531487984525656114) (lf 136353804124246)) (node (lf 47830433718279) (lf 58829979639883) (lf 1056887) (lf 47830433718279)) (node (lf 8560118009301034123400) (lf 9003002018649834406036) (lf 1597464) (lf 8560118009301034123400)) (node (lf 133602810945683) (lf 127008828350631) (lf 13087719478) (lf 133602810945683))) (node (node (lf 11275411590) (lf 576496490592534576) (lf 139104664576213) (lf 16913309820)) (node (lf 414364153013288972) (lf 1695823) (lf 8657969217) (lf 414364153013288972)) (node (lf 11879686315) (lf 66526426882133) (lf 1597468) (lf 11879686315)) (node (lf 16443220149) (lf 136905372803273) (lf 12482986042) (lf 16443220149))) (node (node (lf 42333143965709) (lf 1876173) (lf 7986667575) (lf 42333143965709)) (node (lf 1417385) (lf 44535523123217) (lf 3228009) (lf 1417385)) (node (lf 97318524510375) (lf 68725718605853) (lf 1597603) (lf 97318524510375)) (node (lf 101167352037526) (lf 110016824881924623227781164) (lf 16107044928) (lf 101167352037526))) (node (node (lf 360314359609671688) (lf 8486430125394151096454) (lf 1121530463204868280) (lf 360314359609671688)) (node (lf 127005875364007) (lf 118211795902611) (lf 13825064976) (lf 127005875364007)) (node (lf 35737416572945) (lf 860261) (lf 102266258800686) (lf 35737416572945)) (node (lf 279256166205636650) (lf 7449731119) (lf 117661569302606) (lf 279256166205636650)))) (node (node (node (lf 1597579) (lf 138551150198956) (lf 134706483585203) (lf 868442)) (node (lf 118209782145171) (lf 113263389532354) (lf 974959) (lf 118209782145171)) (node (lf 58827831894059) (lf 4353854988144777674774) (lf 1875992) (lf 58827831894059)) (node (lf 133603213598867) (lf 1044962122311188646) (lf 15369420854) (lf 133603213598867))) (node (node (lf 10403029131) (lf 1630403) (lf 9150688575524852891828) (lf 136354877866086)) (node (lf 10403111055) (lf 4058707078016750108686) (lf 3178789) (lf 10403111055)) (node (lf 11879686285) (lf 136903762043093) (lf 1875996) (lf 11879686285)) (node (lf 4353710855362368127014) (lf 9150634525732254580904) (lf 12483117114) (lf 4353710855362368127014))) (node (node (lf 43431850270731) (lf 56630687948871) (lf 4722911483303528562744) (lf 43431850270731)) (node (lf 1876141) (lf 14027448521) (lf 3277173) (lf 1876141)) (node (lf 792729753094504590) (lf 6376087639) (lf 14362632278) (lf 792729753094504590)) (node (lf 35737953558569) (lf 1135039063399366828) (lf 13826023502) (lf 35737953558569))) (node (node (lf 12013707411) (lf 7047094345) (lf 16913416378) (lf 12013707411)) (node (lf 8486285992611741450374) (lf 963886882651390098) (lf 15435874320) (lf 8486285992611741450374)) (node (lf 97318457409704) (lf 1908965) (lf 117659421818926) (lf 97318457409704)) (node (lf 12685107379) (lf 132507057856689) (lf 13825294414) (lf 12685107379)))) (node (node (node (lf 10134610055) (lf 4362592303) (lf 1099011914909499570) (lf 16912449626)) (node (lf 118209782145159) (lf 7315529805) (lf 909375) (lf 118209782145159)) (node (lf 102816082649227) (lf 119311441649815) (lf 16241279000) (lf 102816082649227)) (node (lf 1482805) (lf 66528037642343) (lf 133053121708086) (lf 1482805))) (node (node (lf 13624270987) (lf 11953940565911115726914) (lf 8121147495) (lf 16643981418)) (node (lf 1368227) (lf 113813078204559) (lf 3326245) (lf 1368227)) (node (lf 8707709976289488486540) (lf 16711885013) (lf 16241279004) (lf 8707709976289488486540)) (node (lf 4353710854812276670486) (lf 59930565173323) (lf 138550948364346) (lf 4353710854812276670486))) (node (node (lf 13892706443) (lf 113812943986823) (lf 136905641238745) (lf 13892706443)) (node (lf 30239724216359) (lf 16174948553) (lf 196624) (lf 30239724216359)) (node (lf 96218677297294) (lf 1810641) (lf 868387) (lf 96218677297294)) (node (lf 66524816023577) (lf 7584211047) (lf 1876163) (lf 66524816023577))) (node (node (lf 12013756563) (lf 15638012103) (lf 576529479565541436) (lf 12013756563)) (node (lf 7046832169) (lf 7852433491) (lf 16643981328) (lf 7046832169)) (node (lf 1466419) (lf 65427854647335) (lf 126455514972206) (lf 1466419)) (node (lf 12550824107) (lf 132506990543024) (lf 138552290541646) (lf 12550824107)))) (node (node (node (lf 13355901063) (lf 292768064666533936) (lf 112434676557187076642734132) (lf 16108003440)) (node (lf 50031738724379) (lf 14832771277) (lf 8658067569) (lf 50031738724379)) (node (lf 837765199679471754) (lf 118761685926038) (lf 11677319196) (lf 837765199679471754)) (node (lf 12685090997) (lf 132506789404873) (lf 12482797626) (lf 12685090997))) (node (node (lf 7453250302387237781643) (lf 1679561) (lf 7986896983) (lf 138554572243056)) (node (lf 10773348927599370633250) (lf 114363102445710) (lf 3293509) (lf 10773348927599370633250)) (node (lf 4058499894839557275662) (lf 423388948615282714) (lf 12215148598) (lf 4058499894839557275662)) (node (lf 100617327796375) (lf 495455339819909162) (lf 737344) (lf 100617327796375))) (node (node (lf 113811198697607) (lf 127007486173319) (lf 136905574121688) (lf 113811198697607)) (node (lf 127005338443943) (lf 63228026216531) (lf 12214255632) (lf 127005338443943)) (node (lf 35737416622097) (lf 63229100089443) (lf 16241680498) (lf 35737416622097)) (node (lf 136351858475188) (lf 7449960527) (lf 16107724912) (lf 136351858475188))) (node (node (lf 12080816274) (lf 15638012041) (lf 16980484317) (lf 12080816274)) (node (lf 12416589993) (lf 14832836821) (lf 11677319192) (lf 12416589993)) (node (lf 102816619602099) (lf 4353927053985891008550) (lf 136351119769646) (lf 102816619602099)) (node (lf 1548349) (lf 64329148555347) (lf 126458199326806) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191e0b181690ad1 0x191c26e816109c5 0x19261ec82a88c8f 0x192e1eb83d90bd9) (w 0xaf2326c2790495 0x15da327c2c104e6 0x15ea328c62b07b6 0x194632883d707ca)) (q (w 0xdfa329c15f044d 0x5a4113465581b6 0x113232cc1d10caf 0x159232dc397086e) (w 0x89a32ec217042a 0x3ec0e2465f83ae 0x8540e981ae8cc3 0x199606a837a8cc7))) (q (q (w 0xec2333c1cb0389 0x5c15f466981fa 0x19b614c864c8cd7 0xa3400a466f857e) (w 0x19c6129825d0496 0x89a339c0db0279 0x80429a467582c2 0x19e610d85688cef)) (q (w 0x160a33dc06102a9 0x17fa33ec213042a 0x18aa33fc4370872 0x181a340c3d507ba) (w 0x19fe33f862f0886 0x1a0e2bf84390add 0x1642337c66f0581 0x18ba342c4370876)))) (q (q (q (w 0x1a163428599088a 0x159a343c10f0281 0x2c2344c2170426 0xe141d7468b812a) (w 0x80c110468d84ee 0x1a460d184328d1f 0xfd2349c1610279 0xc8234ac3f90542)) (q (w 0xdf234bc27304f2 0xe5c22a4699872e 0x1a7621b849d0d37 0x9cc13382cd0495) (w 0x1a860cc81908d3f 0x19b2351c2030445 0x39c1c546a585f2 0x16142e1839d0d4f))) (q (q (w 0x1aa62e585c70ad2 0x1aae2e9854f0029 0x1ab62b280610b11 0x14fc357c0550029) (w 0x1602358c5650b0e 0x1abe2b185e50d5e 0x52359c2130449 0x18222a8c5d50aa2)) (q (w 0x5235ac617069e 0x5235bc5630bca 0x5235cc5b90a8a 0xae22a1c5a10a86) (w 0xd2412546bb84b6 0x1842f446bd8696 0xd4c2fc46bf8ae2 0xb2c12546c186a2))))) (q (q (q (q (w 0x1b162e085bb0d87 0x1b1e2c5834f0b19 0x1b262fe834f0c15 0x154e12585530029) (w 0x1912365c17703d1 0x1622366c6090872 0x52367c5f50876 0x181a29fc5870a7e)) (q (w 0x1b462de858b03a6 0x34a369c0e70391 0x1840a946d581fa 0x17f42a780d28daf) (w 0x189c2b180d28a9f 0x169421c85b48ac7 0x2fc25684b68db3 0xdcc21286d4895b))) (q (q (w 0x12de05b846308ca 0x15b236ac0570d71 0x72236dc05700aa 0x154236ec0b70176) (w 0x2c236fc0a30142 0x1b8e05186e180aa 0xc8a36ac6d50b75 0x15a2372c22f0466)) (q (w 0x161403086e7843a 0x85435646e98b76 0x52374c6e9042e 0x2c2375c0a30142) (w 0x10d42e446ed80c2 0x10fc2e446ef8b96 0x12742e546f18b7a 0xb541ad46f38942)))) (q (q (q (w 0x10a41d386bd0496 0x18fa37ac46308ca 0xcfa37bc631073a 0x129430346f985be) (w 0x17dc169863e8df7 0x173c2f586bc8dfb 0x117a37fc2d305ae 0x129c2e547018842)) (q (w 0xe742ff47038946 0xf241fb47058c06 0x1c2611782688e0f 0x1c2e2ec83d70bbd) (w 0x16414682cb0579 0xe42386c0150496 0x39c0ab470f81ce 0xaf4134803d0e23))) (q (q (w 0x1832389c059057e 0x14ea38ac62d05be 0x14c238bc2030402 0x16ca38cc5ad0402) (w 0x55a38dc5370402 0xb7c2e4471d822e 0x1c86236871f8b7e 0x1c8e28f82090b01)) (q (w 0x1c9629982090c71 0x1c9e2b483e70b75 0x1ca611782350725 0x14f629e856b0029) (w 0x1cae2de834f0b7d 0x1b7637286dd0029 0x152e2e7854b0029 0x164396c11702a5)))))) (q (q (q (q (q (w 0x1cc61e683f28e5f 0x3ba399c2e7063d 0x9ec1d74735816e 0x18ca39bc3f707ea) (w 0x181239cc3dd07ae 0x118239dc443087a 0x71239ec36f06e6 0x9f41fc473f8312)) (q (w 0xf842bd474184f2 0xf542bc47438c66 0x11423a1c74307b6 0x2240da47458836) (w 0x1d2612f82be8e8f 0x7aa3a5c2090445 0x77a3a6c205021e 0x194a0efc1e10192))) (q (q (w 0x11420f0c4990916 0x5f40f4474f8656 0x1d4e00280a48ea3 0x13aa3aac0ff02dd) (w 0xf14239475783c2 0x24c04680148eb3 0x1d761b883d28eb7 0x7aa3afc48b0d35)) (q (w 0x43c0a24761840a 0x1d9624c84950ec7 0x12bc269c4d30951 0xfda3b3c0bf0002) (w 0x3541bf476982b2 0x18dc0e985c48ed7 0x1dbe10482248edb 0x126424a815f0281)))) (q (q (q (w 0x1dce10284768ee3 0x12a625584a90001 0xef2255c2730e11 0xf1423c43bd86be) (w 0x1dde20d84768eeb 0x6d23bcc01f057d 0x12ac15e477b83aa 0x7443a344ab8582)) (q (w 0x1df6093811c8e8f 0x6d23bfc1590449 0x564113478181aa 0x14623c2c1550f07) (w 0xf023c3c1d103a6 0x74c2b4478986be 0x36c0da478b8aca 0x1e3e0ea84508f1b))) (q (q (w 0x7b23c8c2d10495 0x2c23c9c49902fa 0xdb41b14795810a 0xf0c23a4363817a) (w 0x1e6606d81428f2f 0x55a3cdc1d3044d 0x88a3cec0d50212 0x1264245879f8402)) (q (w 0x1e8e0be81ae8f43 0x1d923d2c301085d 0x2140da476581b6 0x4a409681528f4f) (w 0x1eae07c81528f53 0xe40ab47ad81e2 0x1ec616882be8f5f 0x17da3d9c39f07e5))))) (q (q (q (q (w 0xb4c1ad47b58836 0x174030853c8f6f 0x1eee1ca84548f73 0x1ef624c848b0cad) (w 0x1efe2bd815f09e5 0x1efa3e0c13902c2 0x12443af47bf8c8e 0x1f0e20c844e8ebf)) (q (w 0x172a3e2c6470285 0x1f142e347c783aa 0x17400e80b08f8b 0x68418180828f93) (w 0x53408d47cb80fa 0x3340cf846f03fa 0x3ec0f1807905d6 0xccc04781c50646))) (q (q (w 0xadc01b835b002a 0xcb412547cd8566 0x1f3e191831f04a6 0xd8420b86eb08dd) (w 0x96c199832d0d22 0x5403c8323063e 0x1f340e280b10076 0x2542a285c10b72)) (q (w 0xd442df47cd8e56 0xc8a3e9c5bb0fa3 0x1dc03d80b1056e 0x1b5401d80b08fab) (w 0x2543e687d50d72 0x1f3639587d3054e 0x1f5e19882530641 0xbec1ad82b10641)))) (q (q (q (w 0x1f5c3e7824b05f2 0x67c0d184848fb3 0x1f540e280fb03c6 0xd6c3e680150666) (w 0xb2c14d829d051a 0x15142e085b90fb2 0x1f3639587d3012a 0xbe43368019057d)) (q (w 0x1cac01083210646 0x17042dc87cd003a 0x1b123e6c7d10b76 0x16e415382bb0d2e) (w 0xc8c17c80190f9a 0x7439580210642 0xd5418f47db8fa6 0x3f434a87c48fbb))) (q (q (w 0x1842b4873501f2 0x126424a80b1009a 0x17043e787db01aa 0x16ec191825b0b72) (w 0x1f1639580950fa2 0x1dc330c6610e69 0x2542dd86d500c2 0x96c16587c5057a)) (q (w 0x17042dc83230f9e 0x1f442dd87db0f9a 0xaf23e2c72b012a 0x7140ca82e50d8a) (w 0x1f3439a80c901f6 0x151437585bb0fae 0x1f1403c86d50b72 0x1cac04a87d10fb6))))))) (q (q (q (q (q (q (w 0x78c0ca81c48fbf 0xeb40ba845f019a 0xcb417282fd05a6 0x3743868153057a) (w 0x1f5c3e685c10fbe 0x16e42a286eb0b76 0x1e436a86b90072 0x2543e887db0f8a)) (q (w 0x96c160470d8e56 0x1e436a870d0fbf 0x16ec3ed87cd0e56 0x3ba386c7c50fa2) (w 0x1b140e280fb0d76 0x1b5403082e700f6 0x1f5c3e2870d0162 0x1cac2a285b9012a))) (q (q (w 0x1f442dd87db0f9a 0x16e416786c481df 0x81429246c58b76 0x7541cb844e8e1b) (w 0x119418385cb0832 0x32407d80fd00fe 0x96c28285c301e2 0x122c3e7831b011a)) (q (w 0x15142e085b90922 0x1cac19680ef0b0a 0x1f3601c87aa8f8b 0xb4c2e383570f89) (w 0x1f1616582a70d8a 0x1f1400e80210639 0xa9c39586c5065a 0x7401083228f8b)))) (q (q (q (w 0x1f8617f824a8fb7 0x3cc3f1c0610579 0x1f1435d80ef0a8a 0x8415d47e58e56) (w 0x1f4c3e287e50032 0x1f9612982b88f8b 0x1aec3f1805d01e5 0xd442dd86c5057a)) (q (w 0x3bc39585450b7e 0x16ec02e86d48fcf 0x3c43e680b08dab 0x96c18c86b901e6) (w 0x16ec36a82c10042 0x1f9c17385bf06a2 0x1f14077872b0a8a 0x7401083208f8b))) (q (q (w 0x1e4e3c985c88f9b 0x1d6c05886eb0239 0x15142dc8153007a 0x31c07c87c50e56) (w 0x151412d80f301e2 0x1f9e01080ef0e56 0x1f4a3d6c7ad01e5 0xadc3e947e78fce)) (q (w 0xe223f3c7c50fce 0xc8c07e82eb06ca 0x16ec030875b01da 0x3bc2e085bf06a2) (w 0x1f1401b80150fce 0x1fa639585b90a8a 0x1fa407980610fa5 0xc723f4c0ef0a8a))))) (q (q (q (q (w 0xafc36282e7065a 0x1d6c2df83510b76 0x543f487e70e56 0xafa18ec5b90a8a) (w 0x1f442dd87eb859e 0x5d23f6c7e90fce 0x54c0ee87ef819a 0x3f41d880ed08c6)) (q (w 0xb9417e83650712 0xb4c19687ad0636 0x16e415382bf0d8a 0x3bc39585450b82) (w 0x1fb401e87e90fce 0x1f442dd87c5063a 0x1f6c352832081df 0x1f1439585c10b72))) (q (q (w 0xafc077801d0fce 0x1f4c07780190fce 0xc760ab856881df 0xfcc1fb8101075d) (w 0x1d8624c87608d4b 0x72423487930b09 0x26c07780a500ee 0x92a3c9c59d0076)) (q (w 0xc7c3d6c32d0662 0x424087831c8f8b 0x17140778793063b 0x71c2c247938b3a) (w 0xa4a3f3c1cb03aa 0x1d82149c03b0b72 0x171404d80ef063a 0x1e4c2e685250b3a)))) (q (q (q (w 0x1e4e12e8322863b 0x16f40508671057d 0xa441a782450532 0x16e418e82930b7e) (w 0xa4e01d85450b82 0xc7624c84910ef5 0x2c23bdc3390495 0x106c20042938526)) (q (w 0x1d942ce846b0b9a 0x16141c985c306be 0xbac0e485c906ca 0x172c19187d505b6) (w 0xa6c1ad85c50666 0x15142e085b90922 0xacc15b804d01de 0xa9c36a834f0b7a))) (q (q (w 0x1f6414980610ad2 0x16e42df834f0b7a 0xf0c3b442938b82 0x1da606381e28567) (w 0x1f562e487450b99 0x1f4a3f4c3c308e5 0x43c2ce42938526 0x1fb63d683208fa7)) (q (w 0xae23f8c2bb0596 0x1fc436a82e70d8a 0x1704149834f0b7a 0x16fc1a885bb0b72) (w 0x16fc1a785bd0646 0x1fce17d824a8fe3 0x117c23281a30861 0x1d8608787608feb)))))) (q (q (q (q (q (w 0x172c248848b08a1 0x171404f874c8fef 0x106c2e4846d0b3a 0x1f8c2b484990fee) (w 0x172c29283510b76 0x7240bb81ec8fef 0x27c08787650b0a 0x1734235859d0b8a)) (q (w 0x15a424c804d0fee 0x16ec35d85c30fc6 0xa4c1a785bd06a2 0x14142e587e70a4a) (w 0xc9419982bd01de 0x16f41a885bb06b6 0x1d9614985bf069e 0x5640b183f70b8d))) (q (q (w 0xbec12582a30286 0x126424a8355063e 0x170414987e30ad2 0x138c02687d70b72) (w 0x16ec1a785bd0eca 0x1f723f3c5bf06a2 0x36c2c281c900f6 0x15a407786d50fce)) (q (w 0x16ec35d85c30fc6 0x16fc1a785bd06a2 0x14923eec7650526 0x1bac2e2859d0ec2) (w 0x17343ee80b10136 0x9742b487650d7a 0x16ec2de87e30fae 0x16e42df8351069e)))) (q (q (q (w 0x1fc414985450b82 0x5cc06381708527 0x72c1ca810682e3 0x5f406d81af06fa) (w 0x3240ca81c90b0a 0x151424c84950922 0x17243f8824d01de 0xd7c2e241078b3a)) (q (w 0x172c1cb837902e7 0xa408383ad08be 0x9342e084950922 0x17242e185c704e6) (w 0x55c0b885690dd6 0x16e42a280150072 0xb4c07787f1056a 0xb9417e80b10526))) (q (q (w 0x97419687cf05ce 0x1b142e085b904b6 0x16ec16587f1056a 0xa63e8872b0526) (w 0x170a083c0db06f5 0x5f4202417382e6 0xa4e07f81dc835f 0x36c01480850639)) (q (w 0x117c1ca837c8dd7 0x15a406d86eb0b96 0xf43388157060a 0x3bc24a8491057a) (w 0x1b5428280950b0a 0xa42a2875b011a 0x16ec12d85c3049a 0xd6c2dc85c106a2))))) (q (q (q (q (w 0xe5423246718b7e 0x12440da837d0396 0xc72375c499092a 0x19c415f431d81b6) (w 0x2341a886d50b76 0xaea338c0290b7e 0x19c418b87ad051a 0x16e43ad85bb0b82)) (q (w 0x2341a886d50a8a 0xeb2338c0290b7e 0x1d8622f8463020a 0xe4c2e1831d0b96) (w 0xf40ab83650ad2 0x3bc2a285c10b72 0xb4c1678029010a 0xc6c17282fd0582))) (q (q (w 0x1b542a285b90eb6 0x141404a8585011a 0x19c4362832d0052 0x1d962df83510b76) (w 0x1bae01480850dd5 0x5d407f810108c9 0x1f460aa8157022a 0x1f442b480db0dd5)) (q (w 0x1f0c18346eb81de 0x5d4064835700fe 0x15a40aa8157022a 0x172c0ea8397063a) (w 0x3bc248848b0dd6 0x141436a8029010a 0x16ec16985c70d8a 0xc6412d85c306a2)))) (q (q (q (w 0x1b141968765049a 0x1d6c04685850ce2 0x16fc1a885bb012a 0xa601485450b72) (w 0x1caa077c35d0775 0xb3c36140298052 0x151603082c0863b 0x3b2338c2d30571)) (q (w 0x1764394838901fa 0x141c2f181d50ebe 0x25419283330b0e 0x8bc2a386e50636) (w 0x19c42ef8009046a 0x17541a785d30a8a 0xd3c35546c3845e 0x19840e446eb8aa2))) (q (q (w 0x141c27e80148e57 0x8c411986c289fb 0x17ac1a8860a8d87 0x426984bc8eb7) (w 0x5ec3b34001846e 0xd4430a417982f2 0x30400a417b8bea 0x15441a8854a8183)) (q (w 0x134e16b824a897b 0x1d9622f83730fe9 0x1f0e2c683510b11 0x1f7628483510a19) (w 0x179a3f3c18b0391 0x1fc636085e9069e 0x15ba3fbc1cb0385 0x169a3fcc56d06a6)))))))) (q (q (q (q (q (q (q (w 0x14aa3fdc5a5069e 0x89a3fec5f9013e 0x18323ffc4990916 0x15c2400c5ff069e) (w 0x1432401c56f069e 0x11e2402c50b069e 0x20261e28807868e 0xd3c308480b8916)) (q (w 0xdb41b0480d8c06 0x203e13a826486c3 0x118a408c2010d65 0xd8a409c45f020a) (w 0x10d424d4363870e 0xa141448000870f 0xa26199831e850b 0x88a3a5c4a10e95))) (q (q (w 0xa8c1e94815894a 0x205e253849a87a7 0x240cc39d07f1 0x1dea000c2e105ba) (w 0xb5426942dd866e 0xfcc09883d285c3 0xa1c1e044d387f2 0x206e12d83228ef7)) (q (w 0xaf23d5c7ab02ad 0x115240ec03b0066 0x10dc24d481f83ae 0x208e32885771043) (w 0xaa2412c085061d 0xe841c548278586 0x3e439a482981c6 0x20b6127830e9057)))) (q (q (q (w 0x2c232dc65b0af5 0xfb422f482f80ae 0x20ce16c835a9063 0xaa232dc65b0aed) (w 0x1d2c28f4835849e 0x81404f81e8906f 0x7c18f48398a3e 0x6c15c483b8636)) (q (w 0xcac3c7483d857a 0x2106169883c907f 0xc6a421c7231029 0x9a2422c83b04ce) (w 0x1d82134c2b9107a 0xccc1ad48478666 0x212e34485689093 0x7439a484d8936))) (q (q (w 0x1d82427c1c3038a 0x93c185485185fa 0xa8c150835a90a7 0x92c16e885090ab) (w 0x207e40f856890af 0x71242cc2830679 0x3ec232485b80ea 0xe2a42ec3a50716)) (q (w 0x21861d2885f81c6 0xe241c5802104c9 0x219612f839290c7 0x19a61c486690725) (w 0x15a2433c39d08bd 0x3f41d648698e46 0x8da436c46510d7 0x75c1114237897e))))) (q (q (q (q (w 0x10dc251844c897f 0x3d41cd486f872e 0x211207ac37906fe 0x128424d48718666) (w 0x21d6112856890e7 0xd0243bc24f06f1 0xcb44224879813e 0x19723fcc56b0ff2)) (q (w 0x96c18d487b812a 0x21fe1ce83f290fb 0x196a440c49f0935 0x18c0584883864a) (w 0x221e0eb8814910b 0xab2444c0210391 0x744113488b849a 0xd8e1178362911b))) (q (q (w 0x6521b0c0bd06c1 0x2dc07641958176 0x3ce05b80f281db 0x10ba177c23305dd) (w 0xdcc218442f86e6 0xd9605e83648863 0x98a135c22f04d5 0x8bc1324263845e)) (q (w 0x64e05d819284cb 0x462178c23305e1 0x2e408e41198172 0x46e05c811a823b) (w 0xbca176c23305d9 0x2dc07842f38466 0x1a361b7868c81e3 0x642133c22f04cd)))) (q (q (q (w 0xdcc34841918176 0x10ce1b984328d23 0xa4208fc0b9023d 0xdc41e842918462) (w 0xa3e118828e87a3 0xeb2336c2310cd9 0xdbc1d843ad86de 0xf3e1b883ce8763)) (q (w 0x1a821d7c36f075d 0x15c3dc46a18176 0x1e961b987a48f73 0x203a3bec0b90ef9) (w 0x2cc088480f845e 0x4461b383988167 0xe6a145c22b0515 0xdac20f439986ce))) (q (q (w 0xda61b483c686d7 0x1a3a1cdc22f0d3d 0x3c38943c78426 0x1a3e37287ce883f) (w 0x2115c22b0509 0x1cf437a4001845a 0xa1637287d8845b 0x1f4234fc4470935)) (q (w 0x12bc05f46f580aa 0x12c625880be895f 0x2fa259c4b3017d 0x135425840bf896a) (w 0x12d626884c68963 0x8da259c4cd0965 0x12ec25c42378986 0x2de05b80148973)))))) (q (q (q (q (q (w 0x52062c0c50029 0x2e400a40bd817a 0x2ee05d80148173 0x52061c0c30029) (w 0x157c00a44bb8aaa 0x131e2ad80148987 0x52266c51d0029 0x156400a44d18ac2)) (q (w 0x5626d801489ab 0x34a003c00701a5 0x44069400d801a 0x34e2a380d28023) (w 0xd9226dc23506c1 0x3f4346436586da 0x2f611a80bc8a3b 0x12ea069c5d701a5))) (q (q (w 0x178426144bb8bb2 0x131e2ef84c68987 0x1342266c5270999 0x177426a44d18bc6) (w 0x56272801489ab 0x198a1e3c4a1078d 0x86c3a644e58876 0x107e001841e8a8f)) (q (w 0x8da2aac34f0df1 0xd6a11bc329064e 0x93415c43278536 0x156614388348653) (w 0x156e1ee88030935 0x126a2acc3dd0ab1 0x110c2bc855f87ba 0x15d412582e50ade)))) (q (q (q (w 0x15b22b0c5770ad6 0x175e16182d30ab2 0x4c406383af07f1 0x1a3635286638eba) (w 0x200c2bc83dd1099 0x1be62bb856f0886 0x1c4e10c80950ac9 0x1a823a6c1771071)) (q (w 0x1c4c3a647cf8376 0x92c37c832d063e 0x160420b85710aea 0xd84236856708d2) (w 0x12842b446f98ad6 0x11a42c086f90e27 0x1d36236884a8df3 0x12742bb84370ab5))) (q (q (w 0x2543c5455b8b02 0x1edc2bd8397089e 0x1d342ad831f108a 0x16042bf8437093a) (w 0xc042138423060a 0x92c2bb86f90832 0x109e2bc856b0aea 0x156e24e84690b01)) (q (w 0x156c2bf85d710ad 0x15dc1ad874d0ac2 0xbe417d85790ae2 0x109c17288030ade) (w 0x109e2b585750496 0x2ea2adc0190391 0x1e822b0c00d000e 0x126c2b4851f03ae))))) (q (q (q (q (w 0xf74236856709fe 0x15dc21b874d0af2 0x20e42b346f98afe 0x11a423681770b02) (w 0x15c42b58361082e 0xa1c19e43618e9a 0x56410288748f17 0x160423683f70ace)) (q (w 0xd6c15186bd0a3e 0x15ac2ba876105aa 0x1cac2b247d1884e 0x1d403d830d0112) (w 0xbbc27f8443000a 0xc94199856f1006 0x1be41b082db0fa2 0x1d3421382450aee))) (q (q (w 0x1be615183f686c3 0x11a43e8c7130b01 0x147a1b0c3610fb3 0x16043b9c3450ee6) (w 0x15b41a88822906b 0x20d41ad82d50596 0x11a4236874d0ace 0x208e2bf8419084e)) (q (w 0xebc441816f0d29 0x11a421980c9019a 0x109c122857f1046 0x208e1b084190ae2) (w 0xd4441ac5590add 0xb0c165856d108a 0x15dc2b5877306b6 0x10642bc8571084e)))) (q (q (q (w 0xd8441184210b02 0x20aa213c46d0ace 0x1dce0e281c30122 0x15bc40184431099) (w 0x208c23684270666 0x109e2bc857707ba 0x208e00280750e55 0x109e1b0840b084d)) (q (w 0x191c41cc2030d65 0x12942b4484d8ad2 0x10843e848578afe 0xa1c1a147d190ae) (w 0xd843e8842690eb 0x109e1e486a486c3 0x126a3e8c3df0935 0xdc14848838e86))) (q (q (w 0x224615f82b9111f 0x126a449c87d0ad9 0x10e424d48958d06 0x226612682a8912f) (w 0x4c43ae489b8636 0xcf244ec3f307f2 0xd442b8489f868e 0xb9440148a18ada)) (q (w 0x229639182249147 0x159c1a288790a3d 0x81440348a7850e 0x15ec1e2851f1153) (w 0x16042b885671157 0x22b62bc846d08d2 0x226a457c42310cd 0x1d34457889505ca))))))) (q (q (q (q (q (q (w 0x126a44dc35b0586 0xb7434188b18e9a 0x229c456889b065a 0x15e42b683df050e) (w 0x15ac2ba824b06c2 0x15ea44dc57108da 0x15e4453c2050eea 0xe043658416915b)) (q (w 0xb4c338889d0e9a 0xc141a28283115a 0x27c2c0820505f6 0x147c04f83410a3e) (w 0x21342bd46cb868a 0x1b2e2c086cb0f6e 0x207a426c7431161 0x2134169889d072a))) (q (q (w 0xb7427f857f0d06 0x226c3658325065a 0x15ac2ba824b06c2 0x15c4236856708d2) (w 0xd4419688928d97 0x15c436588a31006 0x15ac2ba824b06c2 0x207e43484788d97)) (q (w 0x21361e2834508e2 0x21a627f86470cbd 0x201e28f8723100d 0xfda44dc07505dd) (w 0x1c29e48a38f06 0x159a456c00d0022 0x80c25f48b18f3e 0x15fc3a684ff0ad2)))) (q (q (q (w 0x11b42b384690b02 0x63404581c49167 0x15e416a88aa916b 0x11a423685670b02) (w 0xe7426946cb8d96 0xe743bf83f89157 0x147c1018347114e 0x22cc3a686cb0ad2)) (q (w 0x11a423685810ace 0xd862b883610af2 0xc8a365c2eb0645 0xcdc457474d84c2) (w 0xd863ec8360914f 0x11da3ecc35f0801 0x2e2459c5690e46 0x94415648b7811a))) (q (q (w 0x175a45cc3e300a2 0x175e169856d06a2 0x15f420d83451165 0x92c1a4858106c2) (w 0x22ce2bf856b0aea 0x224a45dc7590af1 0x224e2b8880306a2 0x11ca45ec35f10ed)) (q (w 0xede19e8401076e 0x160245fc09f067d 0x15ec2bc83c5103e 0x21da40fc581068a) (w 0x1c2415f48c187ba 0x231601b80031187 0x232613488c78522 0xd7c2eb88c10ada))))) (q (q (q (q (w 0x207c43385770af2 0x15c41a4856f087e 0x117c1ca83610afa 0x92c17f83051166) (w 0x137240fc56b0aea 0x15e414386490592 0x15ec3b0887d0ada 0x137618d824d0aea)) (q (w 0x15e41af83dd06f1 0x13744338577087a 0xbec40f831b049a 0xe541b0857d0ae2) (w 0xbfc18288b308be 0x13762b585750496 0x6640cf81fd08dd 0x2a415e81dd007a))) (q (q (w 0x23404a87b90a7a 0xc7c41d876105a6 0x137440188930ff2 0xc14459881308c6) (w 0xd8417f834905f6 0x13762b585750496 0xd1c3fcc20908ed 0x224e2bf881f8836)) (q (w 0x22ce048808b0a79 0x126a434c8690ad1 0x25419048cb87b2 0x233e20d865a919b) (w 0x1d12468c019016d 0x234e0eb8745886a 0x75c34d48d58ad2 0x236620c840091af)))) (q (q (q (w 0x235627f832b11a9 0x44625884c50221 0x214a258c1d7106d 0x15c46144c585be) (w 0x72c11348378006 0x15ec24c886890a7 0x15c41a8856d0f6e 0x236e0eb87bc90d3)) (q (w 0x200a46ec3c508e9 0x1e7a434c869065a 0x160423585671096 0xcac0eb851f0e8a) (w 0xaa246fc56909fe 0x238e1ef88e1850e 0x212c46a846b0b01 0x15e412688e091ab))) (q (q (w 0x238624b887b0642 0x12c42c0846b1161 0x147c27f81d711c2 0xd6c161856d0ad2) (w 0x13742bf88df0ade 0x22ea258c3610afa 0x11ac2c0841b068e 0x75c113851f1096)) (q (w 0x15ec2b4864709fe 0x15f42bf84b10f6e 0x12c62b884dd06c2 0x15fa458c41b0b01) (w 0x1e7c28f48df870e 0x234c2c0846b0ace 0x13fc46a856903ae 0x12c4192832d0ade)))))) (q (q (q (q (q (w 0x15fc2b585750496 0x92a258c3610afa 0x13742b5857510d2 0x221a258c4b10afe) (w 0x232c2bd479f8412 0x221e3e8857890d3 0x218a465c43d0935 0x175c2bb88d3873a)) (q (w 0x15ba2ebc56b0612 0xd942b485d711c2 0xcdc1b082d90af2 0xb0c2b585750496) (w 0xcdc41945d78ada 0x13742b585750496 0x6f418f48d58962 0xbf4232838b11c3))) (q (q (w 0x15bc2bb8867073a 0x110421f843d0aca 0x15e41b283df0936 0x15b41b0857d11aa) (w 0x92c19b835b0bae 0x12c426e856b0aea 0xf1440385688baf 0x212c23585790b02)) (q (w 0x118c17e887c900f 0x10f40e5856f0aee 0x191c24d8227087e 0x15ec40387430ad2) (w 0x15f42eb87b7066e 0x92c19b84dd06c2 0x15c4258856b0aea 0x201e104880a8baf)))) (q (q (q (w 0x11ac2b382010449 0x147c2b48647114a 0xcdc3db857b0932 0x137425885d71142) (w 0x12c62b585750496 0xbc426ec07b1045 0x202e00d83228baf 0xcf2450c5751159)) (q (w 0xf7c2bc48a585b6 0xc6c03a82f0915b 0x239612c88d58642 0x239e12c839f0711) (w 0xfca474c2590711 0xfd2475c27704e6 0x1d32476c3f704f6 0x12d4265474d812e))) (q (q (w 0xe4c13b838a896b 0x23be13083208997 0x221a478c0770389 0x1c8c25f48f38d06) (w 0xb5c16a84b0897f 0x9cc46a472386b6 0x90447248f58482 0x8fc1cf889c91cb)) (q (w 0x15fc21a888691ef 0x62c0e148f98afa 0x23f612c88cc91f7 0xd84391833111e5) (w 0xcc444a472391f2 0x21a63918868912b 0x1592479c2870555 0x1a0c47ec57711fa))))) (q (q (q (q (w 0x15fc43484370876 0xd8444a88f906c2 0x1c8c2bd83d911f2 0x22b444b857e8d07) (w 0x10dc21d88fc8e47 0x15fc391856f110e 0x1a0c1aa88f906c2 0x1c8e3df82268d07)) (q (w 0x23ba434c1cb0445 0x24c19048958126 0xe2401080ec912f 0x6640ca48ad8716) (w 0x3ac47cc1c9038e 0x13444548fd8122 0x19b247fc0b10642 0x72c230490185f2))) (q (q (w 0x24161d3824a9207 0x241e19a832f0495 0x23a2484c3a30711 0x25c47748e98746) (w 0xe2413a886291df 0x243618287f49217 0x1932487c39d10ce 0x1fd2326c2ff053e)) (q (w 0x3b2488c241074e 0xe3c00e80fb037a 0x76423049138642 0x9ec3fa49158856) (w 0x6240e449178482 0x246e0ec84629233 0x119248ec1a70861 0x24861d2891f83b6)))) (q (q (q (w 0x248e12082450961 0x249614c829b1091 0x249e1d680c90861 0x192244cc2c31131) (w 0x2354424824d0586 0x221c21f856f109a 0x15d43fa839d0af6 0x15c42bc82870afa)) (q (w 0x21362c089230d06 0x93412788d50add 0xde41ca87649253 0x15dc21e835f1252) (w 0x15e41ef857d109a 0x2352426c9230d06 0x10fc2b788491132 0x15ac1d186bd110e))) (q (q (w 0xa1c1ef857d0aea 0x213449185710af2 0x209c42448998d06 0x239448986bd049a) (w 0x1194443843f0ade 0xd942be85751132 0x15e414383df0ad6 0x209e42686830ae2)) (q (w 0x49407a84b506d1 0xf04137829707d6 0x24a415483790776 0x209c2bb843d06be) (w 0xa1c491884d08e2 0x11242b9857907be 0x3d62be85710d06 0x1312092c01f101d))))))))) (q (q (q (q (q (q (q (q (w 0x10fc443426f887a 0x15f407a83330ade 0x109448d40f58d06 0x15bc4668564852f) (w 0xf6424d8443088a 0xce41d1857704ee 0xaa634180f506c2 0x117c20c88bb0b01)) (q (w 0x3d41b083390552 0xe9c44e42a98d06 0xaa42bd82e106d3 0x8fc49185750ad6) (w 0xaa634180f506c2 0x16042b883470a3d 0x3d607a84690552 0xc2c19e82830651))) (q (q (w 0x1d0c1ce85768553 0xe22194c57907ba 0xb7c18543eb84b6 0xae413a8268896b) (w 0x15ce1af8378898b 0xae435d824d0aee 0x97433583208d07 0x90421487608cd7)) (q (w 0x213617e824a904f 0x221e1d4839d0e69 0x126a44cc4290495 0x94c46a48bb8ca2) (w 0xd415e48cd8482 0x246e16d83229227 0x1f82494c01901d9 0x23c18f47e18536)))) (q (q (q (w 0xfca496c2eb1257 0xb343c8492f853a 0x92c16883688f23 0x1f9616887e486d3) (w 0xafa498c2eb063d 0x223e12d86bb111e 0x198a499c2531121 0x24bc44e4663853a)) (q (w 0x198e33186a4925f 0x8fc44882771139 0xa6c3f9493585a2 0x24de126830e8fe7) (w 0x219249cc3a308bd 0x97c1c8493b81d6 0xbe4178493d81d6 0xc8403a887c927f))) (q (q (w 0x9f4334494184b6 0x106420249438712 0x242612a8908928b 0x11824a3c0f901d9) (w 0xc324a4c3a503b6 0xbac18d494b85be 0x934188494d84a6 0x1e3e20d878e929f)) (q (w 0xff421f88cd0add 0x8fc1b2866892a3 0x15fc35288ce92a7 0x248c18e833304b6) (w 0x15ac2ba80f50ada 0x10fc15448cf864a 0x254a154c56f05be 0x3d42b6865b04b6))))) (q (q (q (q (w 0x196e2bf856b0aea 0x216416d80ad1035 0x216615f82b90cc6 0x196c42c87e9119d) (w 0xcc43d6857f0836 0x15b4491831d0666 0xff42b5857501ea 0x147c2c08571068e)) (q (w 0xc7419282a9064a 0x15d407a856d1246 0x16042b883470ad6 0x10f445d42a98a3e) (w 0xd3414d86bb0aee 0x248c18e82a906b6 0x3d42b6856b0aea 0x15e419486828cb7))) (q (q (w 0x196c1f986a5072a 0x8fc35d8577087a 0xd6c1a6829b10aa 0x15d4491831d0552) (w 0x196e07a856d0ad6 0x1a0e2b7843f1105 0x243c44947e98cb6 0x196c13485690fd2)) (q (w 0xd6c1a6823f0536 0x248c18e85710552 0x15ac2ba80f50ada 0xaa62c083fd0a3e) (w 0x15fc27f84bf0ad1 0xc741a6835b0672 0x15d407a856d1246 0x15f41b0823f0ad6)))) (q (q (q (w 0xcac2bf42a98552 0x237c1998682897f 0x1a0e13a88908cb7 0x196e2be87430cb5) (w 0xfcc21f83290935 0xb7419983c90ade 0x15ac2ba8923063a 0xca607a856d0552)) (q (w 0x13fc2b481d71145 0x15ac2ba8923063a 0x15b415484b10792 0x15f4194857f01ea) (w 0x1a0e11f86828653 0x248c18e865b0652 0x15ac2ba80f50ada 0x89c0eb84fe8653))) (q (q (w 0x1af44a888828cb7 0xc74194835b0afa 0x15b42b585751246 0x117a3f4c2a901ea) (w 0xe9c1f988598902 0x224e1ad86bd1107 0x15d4491831d0652 0x15b43f482a90ad6)) (q (w 0x196c2b448bb81ea 0x224413b83f902b2 0xd2c3f488bb0afe 0xc74194835b0d7a) (w 0x15d407a856d1246 0xaa423482a90ad6 0xaa6215846281eb 0xca62c0871301e9)))))) (q (q (q (q (q (w 0x3d432dc4a70ad1 0x1fa613785768e27 0x1fa2389c7130af5 0x15bc2be83f3073a) (w 0xb7419983610792 0x15d42b583250672 0x22ee16f833c8fd3 0x15d42b587e91125)) (q (w 0x3d442b856d0ae2 0x99a3f4c7130652 0xb9c19081951112 0x77441a8845012a) (w 0x11ac1168579033e 0x15b41f683a9090a 0xd2416b83610586 0xb8421488670aee))) (q (q (w 0x10a422f85750ad6 0x215c2ba856b05c2 0xca438987e906b2 0x15ea389c0f50ae2) (w 0x4b40b7465b8cb6 0xfcc0808457090a 0x15ec1e483f70fd3 0x1af41658569094e)) (q (w 0x15d42b5833905ba 0x215c194871301ea 0x220c2bd483581ea 0x15d435e8569094e) (w 0x3d441a835b0ad6 0xca607a88570652 0x3d419482d30cb5 0xe741c440f58e26)))) (q (q (q (w 0x15ee16582dc8653 0x118232dc3010861 0x22c0ca4713834e 0x11d241ac1c3038e) (w 0x123422a4857891a 0x4041d848838926 0x1d405b488984fa 0x9741904893803a)) (q (w 0x164c1ef8588919f 0x25460eb859891bf 0x19ba4a9c2090b35 0x1e4c12e832105f2) (w 0x1dfe3bf815292ab 0x2fa4abc1610449 0x14fa05fc15b02ba 0x56e2c78011001a))) (q (q (w 0x164a0aec9530a41 0x52c4a3495387be 0x22442c449478032 0x8fc13a827912a6) (w 0x256614e889092a7 0x16241f086ad057d 0x56a4adc59307be 0xf8c2c4415b800e)) (q (w 0x256e1ac895a92bb 0x5524afc15f1071 0x54a1c1c38307e2 0x23429f496182d6) (w 0xbe417749638126 0x259e25a859692cb 0x25a62ca83d50b25 0x55a4b3c46912cd))))) (q (q (q (q (w 0x25a24b5c7ab01e2 0x16415e896d85a6 0xe144b3889c92df 0x164412d858b02ae) (w 0x164c1ea83dd0b2a 0xac4146803d0b1a 0x123c192805912de 0x12564ad824d092a)) (q (w 0x12542b283e10b25 0x5543be8156892b 0x25be235858292cf 0x254c4b8c2450675) (w 0x164c1ee859104b6 0x4740a8495392b6 0x254c14887e292b7 0x164c1f08565092a))) (q (q (w 0x161c1e482dc892b 0xf742c8887f0b1e 0xf542ca896d092a 0xa743f149538b26) (w 0xe7443f8953113a 0x16542c8896d092a 0xf841ea83dd0aca 0x37c1c544958b26)) (q (w 0x125624a88de92a7 0x226a4b6c061057d 0xa64148489b85f2 0x28c050853e92e7) (w 0x56e2c7815a92eb 0x5424bbc0fd01e1 0x4b41fb497981be 0x25f615186a492f7)))) (q (q (q (w 0x151a4a5c43f1295 0xa1c1a0497f813e 0x260e06a81429303 0x117a4c2c35d0781) (w 0x249c3b0490d921a 0x6740c949278fea 0x236646c845e930f 0xc824c4c39506f5)) (q (w 0xe42449c31b1126 0x43c1e047818f02 0x31c0b587369317 0x263e0e881e0931b) (w 0x88a3b8c10f0ee1 0x1264245899183a2 0x7440d849938402 0x265e49f8320932b))) (q (q (w 0x2ea4ccc25d0f26 0x31c08e499b80e6 0xe44b3896b01e2 0x25cc15f499d92d6) (w 0xdfa4cfc54512e7 0xe44b349a186be 0x240419049a382ae 0x1e4c2a28901857e)) (q (w 0x9d413349a584ba 0x26a6191831f134f 0x265624884991329 0x71a4d5c1691071) (w 0x3540db49ad81ce 0x2e405b8156935f 0x8bc11885449363 0x18404989a49367))))))) (q (q (q (q (q (q (w 0x3c412d8544934b 0x5540a980fb007a 0xf44b549b580c2 0x26de15f82bd04b6) (w 0x26e624c848b1119 0x26ee049808d0aa1 0xe241c980fd01d9 0x1a9414e82bc937b)) (q (w 0x57c40849bf8736 0x1e4c17c83209383 0x23427e479384ba 0x96c1c949c38a16) (w 0x271e12d89bc938b 0x32407d81950389 0xc8a4e4c8f90e6a 0x1c5c11149cb932e))) (q (q (w 0xdbc1f58618939b 0x240440d49cf86da 0xaf2480c25b0fbe 0xd7c1bd49d1851a) (w 0xdc41f9861e93a7 0x9f419049d586de 0xc824ebc3f311d6 0x22324ecc27d04ee)) (q (w 0x67c0ee49db82b2 0x79a4eec4631026 0x4d401f49df821e 0x6c4d341358256) (w 0xe4a4d3c323063e 0xc7a4f0c0190036 0x22c35549e380f6 0x2c04c49e58122)))) (q (q (q (w 0x279405849e78006 0x27ae24586b293d3 0x71c0e180911335 0x27be104881493db) (w 0xafa12bc2570f61 0x1ec6168889d04ee 0x1c224f8c39d0715 0x263c40249f385a2)) (q (w 0x50a4fac02909d6 0x1743a449f7809a 0x27d61a789f48e93 0x8044fcc15f0449) (w 0x1fec275852d0052 0x122c04581c50312 0x7e405249fb8932 0x154400e87c9038a))) (q (q (w 0x27d42c689ed13f6 0x1f261a785d50fe2 0x7824fac65f0c29 0x194c27549fb83ae) (w 0x24404586ea93fb 0x184c20d861693ff 0x95612a86bc9403 0xa2501c29b0521)) (q (w 0x122c3e481cb13fa 0xaea3e4c34f0932 0xb7419c828d0e12 0x1fc402b80030d92) (w 0x1264245885293fb 0xa41a784eb02be 0xb4c1d388c2940b 0xa41a787569187))))) (q (q (q (q (w 0x281e13b87088eaf 0x120c21581370019 0x92c1a683ab0902 0xaec146803d0062) (w 0x27f41ad8463060a 0x281c3f880570d92 0x82446e40318006 0x209c3b086170832)) (q (w 0xc418e82cf06b2 0x183c461880d02e2 0xc2ea86c90916 0xa429687f100ae) (w 0x10a43b786168063 0x122c18e835908c6 0xd6a09bc5d50932 0x92c16e8463060a))) (q (q (w 0xe8c09b82bd051a 0x1d5c0eb86150062 0x15c09c85d50d92 0x201429687f10f92) (w 0xa41a784eb02be 0x274416e4031940a 0x1b24232813786b2 0x1f2402b834f0baa)) (q (w 0x27d40188a050fe2 0xa4275880502be 0xc61a784990916 0xd6a1d5c2750e11) (w 0x1d5e19c8483869a 0x7443e4c4990e95 0xa440289ff0d8e 0x1fea461c34f0a5a)))) (q (q (q (w 0xd3c296846b1326 0x230c35a88050052 0x1e12461c9ff0d8e 0x264c3fd86df0042) (w 0x14b424c848b03a2 0x1fc415f88050052 0xd3c35f88c30162 0x1e1601888030d82)) (q (w 0x55c46ec1f50391 0xafc36f802113fb 0x199c1114a058162 0x1fec10084990916) (w 0x29403b852d0052 0x1fc43c2858d140a 0xd3c35f88c30162 0x199e01888030d82))) (q (q (w 0x23ac19588d71019 0x11941a6847f0c2a 0x281c120827506b6 0x6f4073841f1002) (w 0xf4058815713ce 0x199c001803b051a 0x124424582bd057e 0xc440186c10d7e)) (q (w 0x2014014834f0fe2 0x1264245865e8ccf 0x185442984648f0b 0x37407383ad0f0a) (w 0x126424589b90b1a 0xb3c40280311006 0xb4c406816906b2 0xd3c27587f10cce)))))) (q (q (q (q (q (w 0xd6423247fb8052 0x5d408080ff1003 0x199c1698157024e 0x1fc440187fb02aa) (w 0x1b041a780310d7e 0xb4c406816913ea 0xa427588050cce 0x1fc424c848b069e)) (q (w 0x10c02287668063 0x1161af84028087 0xab2333c3a707e5 0x1b9c2c246c1849e) (w 0x129c31f465d8cba 0x3400384c28dcf 0x1c2a147678c46 0x15423fdc5ab001a))) (q (q (w 0x542461c00d000e 0x3400380b9016e 0xcc46849b981a6 0x1fea468c15302a2) (w 0x11b40c949f58022 0x444dc4a0583fa 0x282616f84049373 0x23ca505c2fb05e1)) (q (w 0x82440448f38592 0x283624687749013 0x1c507c0110d71 0x28462e08113022e) (w 0x1704003800d141d 0x284e0b588d0941f 0x23ce24c849711e5 0x1d7250ac05b0d71)))) (q (q (q (w 0x285e1fa83f90542 0x55a50cc2870b7d 0x15450a4a1b83f6 0x45402d80b8942b) (w 0x28760b5815102aa 0x100250fc46d0b39 0x18439a4a218926 0x28c35c4a238032)) (q (w 0x86c2ce4a258142 0x39c0758569144a 0x864512859c944f 0x289c32e858501d2) (w 0x19e633c859c944f 0xe4c0e4818d06c9 0x86c2c28569142a 0x16f2514c5b90432))) (q (q (w 0x992515c5bf05be 0x93c2de4a2d8996 0x3ec0a84a2f8b86 0x274c2e44a3181fe) (w 0x170c5168a289467 0x125c14382ae946b 0xbba51bc24f0932 0x15642df4a3985f6)) (q (w 0x16c0584a3b8b7a 0x3fc07d814e947b 0x29060728156947f 0x423a6c74d134d) (w 0x722521c0a10b56 0xccc0f14a45829a 0x1a3c19689be948f 0x16d446b85b1137f))))) (q (q (q (q (w 0x140c2d68a4303b2 0x124c24682130b56 0x39c133832501f6 0xc7c13a80770392) (w 0x235e04a80790646 0xc7c13a89bf04cd 0x1a6c2e349bf8646 0x7642e589bf1487)) (q (w 0x235c2e185c1141e 0x3ec0e58493091a 0x39c03c831f064a 0x235e04a80770392) (w 0x3ec46b80cd148d 0x1e418f80770392 0x1caa46bc0950dba 0x235c4dfc689144e))) (q (q (w 0x25436e80770392 0x2926073806291af 0x2ac46b4a4b934e 0x26fe04a89be91af) (w 0xf0c23488a90b99 0x12341ac8355054a 0xbe417887ad0a4a 0x16fc2e080950dca)) (q (w 0xbc42348482949b 0x99c11f824104e6 0x167452684838642 0x235c017803b0016) (w 0x6e44df80e71352 0x2c241402f812a 0x6e44df80e71352 0x227a241c8d7012a)))) (q (q (q (w 0x11a42d785b7050e 0x168c24182f905e2 0xbc10985230b4e 0x2c24c89a905b6) (w 0x26fc073809511ae 0x214418e402f8372 0x5d406680cf03c6 0x23441ac82d3063e)) (q (w 0x39c017881d0c9e 0xe400586e5137e 0x25446b80330076 0x1922017c1b901f6) (w 0x19e2241c2c9050e 0x276422f46498d12 0x55c3244679908e 0x235c0198039005e))) (q (q (w 0x117c23e87f4805f 0x99c47a89d906b6 0x21460f18a470642 0x3ec17382eb0b56) (w 0x1844d3807b0392 0x1a2c04a80550dba 0x27641d7489f805e 0x26fe17083f891af)) (q (w 0x19c45c80250085 0x16c4164816900ca 0x7642ce88d7137e 0x1b9424c889f032e) (w 0x16ac2cf8069009a 0x168c28185410b52 0xb9c2d6852309c2 0x1ec0e4814b01f6)))))))) (q (q (q (q (q (q (q (w 0x15436e8061134e 0x96017868b012a 0x125c021c2c90559 0x19e27085a30932) (w 0x78c07f8105137d 0x19c2d8459f865a 0xc8c12683330b3e 0x7240cc807b063e)) (q (w 0x25402686e501ce 0x9434580610b56 0xbc34580550dba 0x12142374025812a) (w 0x3fc08e897880cf 0x7240cc81e3018e 0x26fc521459f81ce 0x72407d814b11ae))) (q (q (w 0x167c4d385c300f6 0xc9419683330b96 0x1b940e58493091a 0x1a2c03085c100aa) (w 0xcfa2cfc213012a 0x27c24c835b068a 0x724073826711ea 0x24b416d807b0b7e)) (q (w 0x14942cf831f0642 0x15436e80250426 0x254017868b00c2 0x6640e440258c92) (w 0xbe32481e301ca 0x283a2cfc0a50161 0x259a3fdc7fb0426 0x1924072805b0006)))) (q (q (q (w 0x1ebc0584025804a 0x8642c247af80aa 0x3c244fc67d0b3a 0x54c0a8805b01f6) (w 0x235e17589a89173 0x52521c025113d 0x7f2526c05b00aa 0x28fc0ee8199033e)) (q (w 0x2a400a8117149f 0x29345218093012a 0x1f6c010899694a3 0x2956236815714a7) (w 0x2c4051801503f6 0x29365218a4d14a2 0x21424fec0e513f9 0x7f417382eb033e))) (q (q (w 0x3ec073814d1496 0x2c00281890392 0x1f2e3e5831e90a3 0x214426f821509c5) (w 0x234058806109da 0x29365218a4d0142 0x1f2a51ec0931479 0x28f405c808d03ee)) (q (w 0x772528ca43022e 0x77c1998a579026 0x2966521846b0862 0x296e2e282150b25) (w 0x12642df84830b8d 0x163447985948907 0x219c52d8483042a 0xc844ec824d04ce))))) (q (q (q (q (w 0x134374833308be 0x293452c81df0346 0x5340e48061011a 0xb9c03d808d0162) (w 0x28f405c8a5105d6 0x1b72241ca43022e 0x8542c38a4d812a 0x28f424180130d72)) (q (w 0x25d2241ca43022e 0x28436e86b9042a 0x296616d887494a3 0x120a52dc0e50391) (w 0x1ac2241ca4303f6 0x4e402d8a15042a 0x1543458a4e94bb 0x29545284a4f8146))) (q (q (w 0x6640cf81fd0152 0x293c52e8a3f03ba 0x290251fca430906 0x28fc04a86dd00b6) (w 0x28fe5218483149e 0x29560028a4b1231 0xc7c52a833303bd 0x2c40308483149e)) (q (w 0x28fc0468a430142 0x21440678210949f 0x11ac0cf8a3103ba 0x184527807b03fa) (w 0x28fc050808d0162 0xfaa428ca430906 0x92a51fc94108ba 0x28fc0314a4f85ce)))) (q (q (q (w 0x28439a80b114ab 0x11b41b280050016 0x297e07d81e30dca 0xbe4190838508bd) (w 0x2282530c2f105fa 0xc7a450ca0f042e 0x6439a8a61148e 0x78c23681f30162)) (q (w 0x294c36e41f381f6 0x7f4530c0a314a7 0x6e404a8a5f03e6 0x290c23688510cba) (w 0x28c0508a5283e7 0x11b40f9819f03fa 0x19740dc80951486 0x4141c541f390a2))) (q (q (w 0x294e18f89a7148e 0xe2c433810503c5 0xc841ad826705b2 0x91417e82f905f6) (w 0x15c52982f10482 0x265c3a64a538006 0x294c36e805d0036 0x6643f386e506ca)) (q (w 0x2540f989190392 0x1d36428865d1486 0x290c3a681f90d15 0x214432e80950392) (w 0x6c36e41f383e6 0x1f6c0e4474d806a 0x1a2c05181f50dba 0x1f6e04a83230e9a)))))) (q (q (q (q (q (w 0x1f6c05081890f95 0x29540f147cb812a 0x3ec1b2811b019a 0x246417588230162) (w 0x1400580a10312 0x7cc3e580950dca 0x1f6e52188510cba 0x6417c87e705e1)) (q (w 0xd43a686dd0642 0x7cc3e580950162 0x1f6c52188510cba 0x7ce52181f303f6) (w 0xc843a6c01b0161 0x1d36049874c8f97 0x13d23dac7b50be5 0x11423edc4f90836))) (q (q (w 0x272a411c493091a 0x12343c7485188da 0x15ba3c7c32b0926 0x28124e5c58b043a) (w 0x1662521c1fd00e6 0x8542c84a538eee 0x8542924a558b86 0xa1c1df4a5f8a42)) (q (w 0x163410a85be94c7 0x173410a859a94cb 0x28ee24c8a3a94cf 0x29a611f82410699) (w 0x29ae4f080e902a9 0x29b623683650715 0x29be00b801d02a9 0x1184231827d10d5)))) (q (q (q (w 0xc04120886c94e3 0x70a436ca710862 0xd408e4a73828e 0x3ec0638a3102aa) (w 0xb8447b4a7581fe 0xfd247bc2410472 0xb841ad4a77873a 0x29ee16f88be94f3)) (q (w 0xde253ec2df080d 0x141334379887a 0xec253fc2f111aa 0x11740828a8184fa) (w 0x2a161a284769507 0x83a543c3a50715 0x2242106c20d019a 0x83e13487090536))) (q (q (w 0x2a262da832b0a05 0x1612545c27b0761 0x134210cc2190426 0x8a546c4fd0656) (w 0x2a3e02d809101ca 0x1712548c0b713d9 0x1ec0ca4a3b9476 0x2a560ce840f1527)) (q (w 0xd1c1028a0d0b89 0x28362df85cd0b8e 0x2c408a84211426 0x79450a80b7032a) (w 0x284e0ce82130b72 0x2a5e2dd824f06f9 0x284c03b80b100c2 0x39c0728a0f0b86))))) (q (q (q (q (w 0x7140e3819d01aa 0x284e10984970926 0x17341e2820510ad 0x287421085c70b8a) (w 0x16e40f281bf032a 0x215e109808b0832 0xd6c53c827b10d5 0x1734102886b950a)) (q (w 0x170424684210846 0x84c20c85250b72 0xc1423e8430950b 0xfc40a94a9988c6) (w 0xd6a54dc27b075a 0x39c5428a9b1532 0x283c08a88570386 0x24404586b9015a))) (q (q (w 0x118c23283951426 0x215e10985bd0a4a 0x70c10280e710d5 0x10ac0ce842d0b9a) (w 0x16e42e0848d10ae 0x118c20c82130a4a 0x1bd44f6485788ca 0x119442b80dd0752)) (q (w 0x1bd242bc2130b72 0x22c04886b9143a 0x76450785b910d7 0x1ebc35c4a1383b6) (w 0xeb413b827f151e 0x7240588077143a 0x76450785b91426 0xe542b9427f83b6)))) (q (q (q (w 0x93c0c685c90b8a 0x18405685bb0392 0x124c2e1827f142a 0x215c10985bd092e) (w 0x2b41328a2884ff 0x1bd44b3805b00c2 0x79413f839d0746 0x10241b2427f8426)) (q (w 0x1ebe10985b90716 0x84c2e484191441 0x284c16f85be9427 0x170c2e485c506be) (w 0x1ebe109845f0f5e 0x284e120824505b1 0x24343fa8a1d86b6 0x2a1624c85589443))) (q (q (w 0x1ebe10987af0b79 0x1ebc206886b0391 0x283c2dc827f08be 0x84c42b81db03b2) (w 0x1ebe1098a0c84ff 0x1ebc0b5879707e9 0x84c24685cd040a 0x2a1436247978832)) (q (w 0xd6c2e285bf0586 0x11643cb847d0852 0x1ebe10985c30b7a 0x1712435c5450b75) (w 0x125c24984691466 0xb4c1d64a0d8426 0x2a5c03082bf04f6 0x1ebc22f8395140e))))))) (q (q (q (q (q (q (w 0x172c2de84970926 0x84c2e180d50a4a 0x9fc07380e51467 0x215c0ed81d9141e) (w 0xc942de832b0b96 0x9fe10985050432 0x9040ba87b704cd 0x282c0ca82f1019a)) (q (w 0x1a2c01c88d1082a 0x39c0728a150dba 0x7140e3807b01ba 0x2540128321063e) (w 0x79419285b904fe 0xdf2012c2190426 0xa1c31c427f81aa 0x2a5e0ce81c2951f))) (q (q (w 0x1d6254cc6dd0d55 0x9dc4224759868a 0xd40a84a9d8636 0xd241e88484953f) (w 0x943244aa1848a 0x1644db402583ca 0x2a7e54f8154936f 0x2a8e08080fd02a9)) (q (w 0x45c058808d1361 0x2a62552c1571436 0x25434580a30142 0x281c54d82be954f) (w 0x1ec611f87b09537 0x45c060808d0161 0x2a9c4b580f103f6 0x26cc030846f154a)))) (q (q (q (w 0xb943d48131090a 0xc7434782fd02ea 0xc2416982cb06ae 0x193a0fdc0611366) (w 0x285a552c23f0522 0x22c39f4aa98752 0x1cb602a872c8e7f 0xdfa555c24f1341)) (q (w 0x21d2556c4970926 0xb7c2ee8aaf8932 0x26cc2e7846d0bc2 0x28452880b70d56) (w 0x294604d80a30dbe 0x124c4d04ab18162 0x26cc2a54ab3892e 0x8542de4ab5816e))) (q (q (w 0x12e42604ab78b16 0x13061f086868973 0xc21b2c23506c9 0xc5444d40318612) (w 0x226e03c8a0a8d0f 0x27921e9c37107a5 0x8c43f049e5812a 0x1fce11987f28fc3)) (q (w 0x158241cc4a11071 0xb4433345618022 0x1dde24e877685a3 0x252a3bac49f0ee9) (w 0x297432e494b869e 0x297604b8a5a9417 0x23d22acc3510ab1 0xd4413748f584f2))))) (q (q (q (q (w 0x2446121891084df 0x1a0a55cc43f0969 0x1a2c4f4468384f2 0x1d1624e874493d3) (w 0x23f2413c249104d 0xc4da48fd800a 0x26de00189b6936b 0x29c24d5c4a71355)) (q (w 0x111c41f4a718e7a 0x2aa60638aa8907f 0x207a55dc49d070d 0x128423b481f893a) (w 0x2afe1a78342957b 0x502560c34f0679 0x8544464ac3842e 0x25560048954911b))) (q (q (w 0x2202404c4a71011 0x85c33a4ac587aa 0x292e00c8a4a958f 0x228a564c49d0935) (w 0x110446c48a3894a 0x1586069856091b3 0x233255cc34f1571 0x12844af4acb866a)) (q (w 0x2636067898c92bf 0x1f423bdc3df0ef5 0xd3c25a47d186a2 0x2b36030899e896b) (w 0x22ea2afc43d0abd 0x129c56348bb869e 0x2a6e3d58a9a958f 0xf42567c43f0935)))) (q (q (q (w 0xec14843d18256 0x27d62d589f495a3 0x23e2405c0171015 0x82455e4ad381ca) (w 0x2b5e12d896a95ab 0x25da3a9c0030ea5 0x2b6e0108ad9870a 0xf456ec12b0239)) (q (w 0x1843f1815315bf 0x54454f8adc95c3 0x2b8e11f875c95bb 0x2b9600780130d71) (w 0x39c2e180d51419 0x84c0f286490432 0xfdc56e83f9072a 0x28360f286490586))) (q (q (w 0x20422b820d0351 0x21540de81bf075e 0x283c058823f048a 0x54c09580390eba) (w 0x374073800b00aa 0x7640e2408195ba 0x283c11f8181075e 0x28cc42b420d8eba)) (q (w 0x99c22482dd1126 0x37407385c1075e 0x79432480e515ca 0x1dda573c2190426) (w 0x22d429285c9040a 0x29e42e581e3068a 0x2b9c120827d074e 0x22c10680cd079a)))))) (q (q (q (q (w 0x39457280810d72 0x2b8456e80e701ba 0xb0c10c83f907ee 0x17340f286490b82) (w 0x16fa040c213141a 0x124c4c4420d9572 0xd7c1fa85c3092e 0x170c0aa80d50b8a)) (q (w 0x105c03c80b0941b 0x78c1fa845915c3 0x2b9e04588b5031a 0x4ac5738a0d0b91) (w 0x37408e84db019a 0x84c0aa815301ce 0x86400581e50c92 0x125c36085c2941b))) (q (q (w 0x16ec02680810932 0x7943248a0d00c2 0xd9426540818426 0x28a40e48265031a) (w 0x2834030808101ce 0x79432482130612 0x20610c808b000a 0x39c05880611351)) (q (w 0x7144f6807b00ee 0x22c04085bd03e6 0x84c00280130016 0x2060f286490432) (w 0x124c12788250161 0x39c2e180250932 0x1ae401c868b0b7a 0x8640a9815501ca)))) (w 0x7943248081142a 0xa0d8426 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028466291749516060052333485178886),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948624),(18,5973205051),(20,778304),(23,614074481362280254979976519743),(24,778327),(33,34156213111191290666688526),(34,4353954082181329248306),(51,9003101108837222416570),(64,1085464277085052987),(89,10994736874783114616842),(91,873790146729820294),(92,873792345753075846),(93,873796743799586950),(94,124804368777350),(95,122105197422654854925770786),(96,873791246241448070),(97,873793445264703622),(98,873797843311214726),(105,107214464712872),(118,819750800968704134),(119,1022377595801264202),(120,1035927981128999046),(121,1035927981531652230),(122,95663820357678),(131,35667370430758769427669039),(136,2271889873848535090615370251567138),(140,102266259734699),(141,95669055742090),(142,102266125508746),(143,102266259726474),(146,977398780709626007),(154,8744666513181148037259),(155,75264044963703209294151819),(173,819754099772031030),(174,1135007166018068534),(184,16107577518),(185,126451555524672),(188,16616688732438838669006218255830958086),(189,136353267253343),(200,837769598330101906),(201,1089971177462849682),(202,1089973376486105234),(215,4353954082179651166263),(239,16644513974),(240,427877702486581265),(249,14429921343),(253,38219929800583354831378775405696827526),(262,517962341498273856),(263,569519219118951960798557651078),(268,12214329403),(277,2028466290842674116885172300431366),(278,9335174030109896622264),(283,122408203798455938494070850),(298,76473081513329574081519810),(299,1085481323139809415),(305,1035945575865450695),(306,963883583378350214),(307,1035941177416278150),(308,69521130771167260737863874),(309,1035945575865442438),(311,4243215057748501389391),(319,6161744005855139651654),(322,8412683685344585539734),(324,136903627784342),(325,12175328513094859710474),(327,13826097355),(328,13691871370),(329,101717040857265),(331,1121529912375042229),(340,1139547609419415733),(345,132505110683697),(360,1121528814205788361),(366,1121521666105114818),(368,1085492868750647490),(374,133055269994707),(375,117661972979858),(376,133055135768722),(377,133055269986450),(398,1026937277300465858),(403,118761216123083),(404,1121528813870399686),(432,133604085973038),(433,133056142303399),(434,1982691),(436,623997044324460250020454170818),(437,13724936103172250435636),(444,4243246590093725286470),(449,72846377854976078946623630),(451,4722911481653858385982),(460,13282196226605859799080),(461,72846267160992591470190726),(469,1035947225669755014),(470,1080992019110232232),(471,1117020816129196200),(472,1117024664621220008),(475,21270183525948022788615549289702842450),(478,4243246592293017018410),(483,562985691509096496),(487,138554573168812),(488,131957301805227),(489,138554371711148),(501,1044962122311327951),(527,64685206127272410331078795),(531,626472622171585122908373622984),(535,1117027414004367540),(536,1135041812513849524),(537,1135043461982617780),(577,968375636455678015),(586,119309226336310),(596,14351864145614343323654),(597,8486466158039661658246),(598,15089887040847405711394),(599,14315123789751604543522),(600,918844286824349742),(601,14794739135668052885538),(602,4353949565386287145030),(603,9187573042176412975271),(604,2711851),(605,1035908187906162790),(606,927821796849270879),(607,9150368735829206351897),(608,3947882487389555646478),(609,1089951383434608754),(610,69521241478653850850771138),(611,1080944184179867760),(613,127008761258150),(614,80273610948636),(616,1116972981198831736),(617,9298244508218461757648),(618,80273610948714),(621,1884387),(622,1035943925054292115),(626,544971292731129894),(638,80273610948632),(654,136355079839911),(670,783706608773414958),(671,819735405792378934),(673,837749804301860922),(674,113813011087535),(675,4612167936026263920666),(677,927821796849270862),(679,963869287847886934),(680,80273610948698),(681,64080595611984007657504902),(682,517964540790104090),(684,3948067152569081397327),(685,824256598411174023),(687,4722884455657577889854),(688,1026919683100868776),(689,1135006073687965820),(697,35667554925223303713710150),(701,9187505488733436240066),(719,837752003862053002),(747,8929260076152112210094),(803,11677868081),(804,12483674175),(805,126457662546031),(806,1026942225639678146),(807,113813011112078),(808,131956831797359),(809,4722659250934043238417),(810,35667370426252419142180911),(811,4722875425365827190801),(812,38689795484596856279998481),(813,1135041812513890484),(814,12215238719),(815,4722911454162846089241),(816,69519986937908557633470598),(817,623996742093014362358575358152),(818,6161744005855139651682),(819,1121528814205796553),(820,74962256293719262832951494),(821,972895730972352647),(822,1026940026280878283),(823,68916778559838786648817806),(824,132505044336838),(825,33249260347934903160397866),(826,4722875425365827190831),(827,1080925487582650427),(828,616567892894588977933123772566),(829,113811266068646),(830,102266795728959),(831,136354878636151),(832,131956831281259),(833,14564319433),(834,136354878374007),(835,14564352151),(836,102266258858047),(837,118209782169742),(838,623996742093014362358575366344),(839,8412683686994054316182),(840,1135043461982617785),(841,34156212980577554080808998),(842,132506722082992),(843,118211527385238),(844,36574359983911165934223398),(845,38690090871220856651710520),(846,4612231016111619637304),(847,4722861930511541452855),(848,837771247731761298),(849,4722929468561355661368),(850,74962293209726508034818248),(851,1044962122311065775),(852,68308736531263476317208622),(853,963850593868234838),(854,819733752497750062),(855,9297816617319285096494),(856,6715272446999947296814),(857,576496490458341424),(858,138552827412575),(859,1134987379708313724),(860,80273610948672),(861,1040449725382910154),(862,1139536064882999490),(863,78621121822766),(864,33249260492067685570043918),(865,13893132383),(866,116562258935872),(867,117659958763574),(868,15369683039),(869,1094492920239800467),(870,1135043459901522039),(871,1117005969500332110),(872,1117010367546572857),(873,1040432131183337622),(874,80273946034240),(875,113811266068650),(876,1117010367815278650),(877,78624410157102),(878,7932924192900087103622),(879,102814740168794),(880,96217603424395),(881,102816082477195),(882,14430003350),(883,1135039056150757441),(884,100065155334207),(885,963850593868234847),(886,113811198787734),(887,136355683164224),(888,133055269232704),(889,16644055165),(890,9187559531376926834827),(891,9298280537558256320614),(892,1085489020191482032),(893,1117010363989803073),(894,1135022013384884302),(895,1139543211708653646),(896,1139547611231748312),(897,16644055153),(898,9187528005075795230806),(899,1139543210836205744),(900,1035945575462789254),(901,131956831969391),(902,68723772203067),(903,1044962120432017583),(904,1040432130981970062),(905,1121523863249158325),(906,1089997560506671187),(907,138542827675707),(908,1035930175722233917),(909,1089973372055986237),(910,842269348726947979),(911,133046746112064),(912,102810176348224),(913,8855220852088854003768),(914,138545579171901),(915,113261375512640),(916,15503745190),(917,8486326530506415587462),(918,102816149790859),(919,932347939015483531),(920,1085495067505434797),(921,972895731307430035),(922,1035923583082487942),(923,74962293209726508034556072),(924,16107036775),(925,133055269232743),(926,16711983288),(927,102816686727315),(928,132505715417264),(929,16107552879),(930,563016481593032760),(931,35666521704868450446655513),(932,127007553347719),(933,562985691710423069),(934,118210855911559),(935,38690090871222504845148185),(936,4243030393119402549274),(937,12483518599),(938,101716705263788),(939,9298280526019022127305),(940,8154037410059187527787),(941,15369617503),(942,138554371571884),(943,4464621029226829250616),(944,75264635363109006095352008),(945,33249407921889691792883726),(946,9298280542513307254996),(947,8929034874177625145458),(948,136351858458797),(949,6161744005855072501830),(950,136346555850807),(951,4722929468561355571229),(952,32342270848831749764554766),(953,8486331036855090684078),(954,563012083009683516),(955,563016481593065532),(956,936862532081139847),(957,481939042305957930),(958,102266461053066),(959,52896777140706607834316860),(960,574474000999941304421664088086),(961,797207507151339576),(962,544987786076618777),(963,136343804387383),(964,4243246591742992531498),(965,3948026620722459328591),(966,35667111987164711735386134),(967,37783396492984789552783385),(968,8892357580805304344770),(969,968391031765778567),(970,10335928343),(971,623995835066360529834115293213),(972,33249260347934903160397838),(973,4722911454162846146608),(974,96216797241383),(975,4612230989720588623897),(976,427877702687981597),(977,35667554709024130099240998),(978,1117027414004408500),(979,5571448169104933314598),(980,103915594293390),(981,96218677321870),(982,1026940026482163906),(983,338961949726114686279341702794866596470813),(984,1135039611141693582),(985,1085497268072218825),(986,9298248997517256466510),(987,132505916866767),(988,113809252540462),(989,8596759265629327523896),(990,508958989057720337),(991,131953072807985),(992,131945757810735),(993,113261912252470),(994,8412683686993852907670),(995,1116927895785627673),(996,563002184586166301),(997,972895727348007047),(998,118761685573767),(999,837771247530205330),(1000,4722897966455654572094),(1001,837728358858350635),(1002,623994924534829826915877519416),(1003,118211393167510),(1004,4353954082181329248338),(1005,1135040155125456912),(1006,13825204248),(1007,1040449725315760270),(1008,1026942225639629000),(1009,114363102478511),(1010,1085485721589465289),(1011,1094477526070509718),(1012,5132066196709925222530982016852142),(1013,113812943978638),(1014,8412683683694915371158),(1015,131953543487656),(1016,14362984543),(1017,1026942225236975816),(1018,76171514204269013838266580),(1019,100617260679225),(1020,4722929496600915484701),(1021,6862999537922155364415),(1022,117653516017691),(1023,52231164854320),(1024,136904768626872),(1025,117659421892654),(1026,14362075160),(1027,37783101309055213106634781),(1028,4612194984015260295197),(1029,118211594018951),(1030,131955757547615),(1031,977398780709625990),(1032,576496490391142429),(1033,136905573990569),(1034,544971293200973880),(1035,4353940568632795340862),(1036,1121528813870252208),(1037,1040449725517127830),(1038,114363102093451),(1039,4612231017210325770269),(1040,4722911478904609554494),(1041,544999332492337208),(1042,5571448186699267104838),(1043,9335174029561080512725),(1044,1085494518957400233),(1045,1035925232752582790),(1046,35667112131297494145032214),(1047,113809789468811),(1048,9187577559523492823249),(1049,8855428066059688181960),(1050,8929061902373466046630),(1051,8486466158589753491595),(1052,68723839295536),(1053,118761685926023),(1054,114363102478471),(1055,4722911482202070376473),(1056,132505044336775),(1057,76168746647630582131392558),(1058,69521204589670402503540930),(1059,75264635363109006095343816),(1060,136903963369680),(1061,102266258841646),(1062,9039931532844889342146),(1063,8486331036855090659496),(1064,968382784086392978),(1065,833236304170303536),(1066,15906570445),(1067,616559429454413793371380768827),(1068,9335174027911947329752),(1069,950360688727310483),(1070,1121523315976634537),(1071,1044962122311065769),(1072,1121523315976364201),(1073,70126220951341723301773506),(1074,1040455772629418119),(1075,1121530463808970968),(1076,833236304170303548),(1077,909835988124680256),(1078,5111783787408652626005323712725159),(1079,544999334170386520),(1080,75264118741673954950840514),(1081,4612217503662865915966),(1082,3948026620172099510298),(1083,35667370430758769427931215),(1084,3468402267055859392541),(1085,968369587530244159),(1086,1040450275608510671),(1087,1121528814205984976),(1088,4612217505313207337022),(1089,544992735422570552),(1090,7600842269375960531078),(1091,9187564044322335940742),(1092,1117024664621359281),(1093,7342299588977828159502),(1094,576496490122706969),(1095,1040449725382910156),(1096,114363102494918),(1097,7969961822627082592394),(1098,127008090284167),(1099,118761685827719),(1100,76473745672681269380055234),(1101,133055739748507),(1102,1135039612819472588),(1103,12483739711),(1104,810743601982406719),(1105,72846488431799445993537592),(1106,950311204596441162),(1107,1121529914053157077),(1108,4722929492202801815581),(1109,76171514199764864455123152),(1110,8560329705972183711912),(1111,9187573055923462799573),(1112,9297942706013082640430),(1113,824254399454986286),(1114,133603012305043),(1115,7932973744041195815046),(1116,8486335539904828006570),(1117,517964540790104138),(1118,292188609947429304022713688143),(1119,3468402267056396263453),(1120,35667259750294327170621519),(1121,8412526040113757700186),(1122,69521130771167260804972683),(1123,69521130771167260872106184),(1124,69521130771167260872081602),(1125,4722884457306845331518),(1126,1089989871509561545),(1127,972895730904776839),(1128,7158129430352400441490),(1129,616566985868164851538708725954),(1130,1089989871509602502),(1131,73450730012249808406995078),(1132,75264192533101615365374007),(1133,4464621024826768957457),(1134,6899906536318566621334),(1135,113261912383542),(1136,7969961829223548510375),(1137,3948026620171965292614),(1138,1089998117913944265),(1139,1085494518957662409),(1140,1121523315976626377),(1141,132506990485703),(1142,132506990485680),(1143,1040450275608289415),(1144,828762947153215635),(1145,34156102417216049057505294),(1146,133055337078985),(1147,1135039612752527561),(1148,8929061901822569136274),(1149,1094477526137757862),(1150,1089998115900416135),(1151,534855082416361340200658010191),(1152,8523422700980246069390),(1153,136905574121529),(1154,75264524651118265860980930),(1155,9187505488733838868674),(1156,1121523315976560841),(1157,70126220951343373106135234),(1158,76171514204269013838307544),(1159,623997044361412295409798979800),(1160,9298280542513911234761),(1161,936862535503929483),(1162,1139547610493149365),(1163,76171514204266814009647305),(1164,842273746773524627),(1165,118210788769875),(1166,1135041812513849533),(1167,1121523865061089449),(1168,1121523315305275561),(1169,117109666349102),(1170,136903627743435),(1171,5111783787408652626005325860470984),(1172,819750800968704143),(1173,972895731106373779),(1174,1094493471136735379),(1175,1135039612819472587),(1176,1094493471136465043),(1177,968388282987151561),(1178,138554640031945),(1179,7342335617775384059926),(1180,1121530463137759433),(1181,1040455772629557383),(1182,1044962121035997319),(1183,133055471313042),(1184,1040450275608486035),(1185,74962256293719262833090758),(1186,1103446787610001458),(1187,100067437764751),(1188,1121530463137489065),(1189,517963990832963606),(1190,8966090515553747280019),(1191,7342335617775316910102),(1192,9150404751430072582169),(1193,1044962122311000233),(1194,8412683685340961161351),(1195,4722875425365827223599),(1196,1067467474789294278),(1197,6862981525173181923466),(1198,927841586246377526),(1199,562985691509022737),(1200,1085463729074946190),(1201,968373985577353270),(1202,119311374639250),(1203,837765749099577482),(1204,131953610055734),(1205,8486322025257252274310),(1206,114363102445743),(1207,139100435202102),(1208,1117012018962473160),(1209,932356736584630410),(1210,842273196279382070),(1211,1049465169229701254),(1212,1040428282691272873),(1213,1085497266528559277),(1214,614091105752709613889171071176),(1215,4612167953619255418909),(1216,3948026620722459303962),(1217,6161707950666083065870),(1218,1022377595733884970),(1219,1103514961828012178),(1220,8596714223584733315110),(1221,4058765635257266298927),(1222,9150670557827942441133),(1223,3505174138220317974545),(1224,4722659250934311739417),(1225,3505174140419878133785),(1226,3505174138220519301142),(1227,8929192521607073153170),(1228,8929192519404828639367),(1229,873796744135131270),(1230,69520097636387947350704262),(1231,932353986262057098),(1232,35667554925223303646330918),(1233,837765749099683982),(1234,1026938926433427591),(1235,8486470663288824971407),(1236,8486470663288824971398),(1237,563012080190840849),(1238,1040432681274695830),(1239,6161743979463571816470),(1240,7158124910807975280774),(1241,13893132463),(1242,64987400589598832329089163),(1243,7933036814229268979851),(1244,8412526042313250930856),(1245,118207634554970),(1246,8523413684433464967302),(1247,8892375604000108069040),(1248,4722659249284171669521),(1249,680119419028553752),(1250,1040455773166624934),(1251,69823804979453883109982342),(1252,599232499111764944048062873734),(1253,963870387493060671),(1254,9297735509640206573624),(1255,125908511481958),(1256,936862535705018507),(1257,35667554925223303713710118),(1258,15369633904),(1259,8892393611251523592342),(1260,128107534688406),(1261,6530723898583773798425),(1262,1121530462130905270),(1263,3947882487940049682479),(1264,127008760782983),(1265,972895729025728659),(1266,100615448510550),(1267,117659959222411),(1268,824243403734728790),(1269,427877702755115056),(1270,873799495061913738),(1271,4612230989720588845085),(1272,1121528813870399654),(1273,72846267097940547285344390),(1274,837768498281513018),(1275,5276264235128024588326),(1276,4722659250934311673873),(1277,4464539943539593912337),(1278,56524034363530048621887623),(1279,963870935705796703),(1280,1135040155125456986),(1281,14832722058),(1282,56826413423925238221193362),(1283,1049465171377447046),(1284,4353954082180255375410),(1285,100065357193279),(1286,1085464272521650235),(1287,98967590600768),(1288,6899893027719043416128),(1289,131955691233486),(1290,96217066496064),(1291,1135039612819210412),(1292,58829174300736),(1293,842269348727054478),(1294,1080984871345234126),(1295,16307978298),(1296,623997044361407792359927382222),(1297,1035941725024346255),(1298,102814740168768),(1299,1040423333545902143),(1301,117655462371392),(1302,69823804974949734867583110),(1303,1035945567341568064),(1304,101716571013289),(1305,2564879737356642918463521106660264230921953339),(1306,307650820724003037255772283433685675925563),(1307,32342566113845914739662862),(1308,121510397894802),(1309,7895670378295074488383),(1310,118209245298823),(1311,75264155684704447117074579),(1312,824254950485901447),(1313,56826413423925238221193367),(1314,6752310067930112114831),(1315,977399329055998120),(1316,69823066965553753801965702),(1317,532377693099126095157727977610),(1318,968374534997622918),(1319,68916704768357243050016915),(1320,56523739179596072250032191),(1321,614073270333270578028574375990),(1322,126456051843135),(1323,9187577545776107536564),(1324,7785007935948713484314),(1325,824256600088952967),(1326,968374537145409671),(1327,12214329372),(1328,599227965676834873488121708690),(1329,4058770143805837008938),(1330,12214550591),(1331,138550679928895),(1332,16913244361),(1333,1040455770549117063),(1334,1044962120163614886),(1335,96768768532615),(1336,9187577558973266985127),(1337,6789226075725338370219),(1338,102266997956777),(1339,1121528814205984944),(1340,8892357585203820658882),(1341,34760085716187645504610333),(1342,4353949569234779168818),(1343,599232500218713724553526886600),(1344,1117024664621359272),(1345,131957033476281),(1346,32342566113845914806902847),(1347,1121523315976249510),(1348,1116994968142667834),(1349,1117024664621293736),(1350,9150242661980829327447),(1351,1134975281925840971),(1352,7158165463545855164550),(1353,1089987120784113843),(1354,134704335896755),(1355,1103483076057931942),(1356,6752183951195412414550),(1357,576949579437753854169768378502),(1358,70428415467721786926940354),(1359,96768768655499),(1360,9335151511561802580140),(1361,128104850071694),(1362,113812943519882),(1363,7932942225440269975638),(1364,1135044011469701289),(1365,292188609947429303471884066854),(1366,463924642387058726),(1367,3948013104425213616154),(1368,56523739179593322934091839),(1369,4243233078742872481830),(1370,6457112607209724887118),(1371,117659958689855),(1372,517963990832963654),(1373,4612231017211601076286),(1374,563013731270271036),(1375,409875400350056474),(1376,414381199336292426),(1377,4058576456583313965070),(1378,4612217505313006010430),(1379,62126769504303),(1380,4612231018860868517950),(1381,1121529362552316105),(1382,113812742463626),(1383,4722884457306241294398),(1384,13691871387),(1385,73146875099735434166681735),(1386,563013731270271005),(1387,532376786146502467953674535046),(1388,1049448126799470726),(1389,128106460790951),(1390,1067455378080784550),(1391,130305752514731),(1392,73753441132023584887300238),(1393,138554371547308),(1394,13087326272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ce3f189f30a89 0x1a2c4f98a0d0b75 0x39435c8039007a 0x28540aa815301ce) (w 0x84c0f286490102 0x124c18740818432 0x66c0e24a0d8932 0x1b7403d89a89453)) (q (w 0x1cd2573c1f3038a 0xfd2574c195000a 0x18c2575c36f06e2 0x71a576c5f7049e) (w 0x99c1904aef815a 0x2bce00b81c695e3 0x16f2571cae3075d 0x7cc2e186c18d82))) (q (q (w 0x2bde0738a7095eb 0x2bbe57b8aef02a9 0x1ae42128115141d 0x54c06e80e515ee) (w 0x2be645a8a1502aa 0x79432487970a49 0x76c0ec8a0f0426 0x192457c84590842)) (q (w 0x864109808103ca 0x138c12780428843 0x10e02680610b76 0x1e5e045818d0391) (w 0x2bf60aa8afb942a 0x84c24c84970085 0x1ae2021c1e50c92 0x54c08a84db15c2)))) (q (q (q (w 0x6e40de84210086 0x7640ed85bd141e 0x2042e38af903e6 0x2bf407385c301ca) (w 0x84c10c81e50c92 0x283c08a80c28843 0x2b865728183031a 0x7240e280e715e9)) (q (w 0x22c0268499092e 0x138c1648219142a 0x79432480610b76 0x10c51a4af58426) (w 0x6e451ac5bd06ca 0x16c0308aef03e6 0x108457a82190116 0x192450a80810b8e))) (q (q (w 0x28ea577c21303ca 0x15407385c31496 0x16ec27182c90116 0x2bd403d821900c2) (w 0x7943248a150b8e 0x10c2e14a3b8426 0x11642de83650716 0x8640c0883503e6)) (q (w 0x2042e3842115ea 0x84c0f28649142a 0x10e0408a3b15de 0x16fc16f8aaf0b89) (w 0x209410980b10136 0x9424c8493049e 0x39c2e184210b92 0x192410c804302aa))))) (q (q (q (q (w 0x2b9a210c21303ca 0x16f404a868b0072 0x54c10982a70842 0x10c0aa80e501ce) (w 0x10860f286490432 0x2b34412caa50e11 0x1dc0e284831477 0x39c05880390d72)) (q (w 0x794324821901ca 0xf425544838426 0x120c04580950d72 0x54c10984210b76) (w 0x10c0aa80e501ce 0x10e0f286490432 0x21404a882d0b79 0xe457280ba8843))) (q (q (w 0x28540aa815301ca 0x1a6c2e1448380ee 0x7240e28a270396 0x172c0128493091a) (w 0x10c04085c70906 0x84c10c81e50c92 0x1a6e01c88d08907 0x2440458ae50d72)) (q (w 0x79432482190906 0x93c43544838426 0xf42e18a0d049a 0x1ae40aa815301ce) (w 0x25404585bd142a 0x86401280850122 0x21ae10981e50c92 0x1c3a513c4830162)))) (q (q (q (w 0x6640f181051116 0x126424b81c70392 0x138c164804d0432 0x21ac37685bb144e) (w 0x20410985c70906 0x10e0f286490086 0x125c2e18ae70d81 0x16ec16482190932)) (q (w 0x84c0f286490dda 0x1b0407380428d83 0x13402d805509c6 0x1924241886b144e) (w 0x86410981e50b8e 0x132c1d840438102 0x22c05c40818716 0x1264249882c8907))) (q (q (w 0x21ae01288828d83 0xb04327868b0e11 0x1a62441c03d0072 0x26a234cc4970926) (w 0x39c0728095132e 0x99c12082f09117 0xbec419488b9116 0x21ba419c241048a)) (q (w 0xe74230486f804a 0x95e02e8256944f 0x86e10d82130ad1 0x292e4f680e5016d) (w 0x8640f28091005d 0x22c04889b0805f 0x78c2248a32954b 0x5d438480cd04ea)))))) (q (q (q (q (q (w 0x72407d81f301ce 0x2940028077038a 0x26cc4b68aa50dda 0x138c16485bb00c2) (w 0x10c10c821303ca 0x28ce16183e90436 0x1a2c0428a0d0b79 0x25b440e824d0dda)) (q (w 0x9427182c90b76 0x15416182190426 0x2afa519ca330436 0x17c3bc4aef85be) (w 0x11840ce81c495eb 0xd1453d85be95f3 0x2bf600889b094f7 0x70607280910381))) (q (q (w 0x1c006801109a1 0x1dd42e24aff8c4a 0x14942df8205068e 0x121422d87ae9603) (w 0x173423485c914f6 0x4b424c8b010a4a 0x49c50a87110262 0x8640ec8a0f0436)) (q (w 0x7cc2de804301fe 0x18451a47af8426 0xe4a51ac2130436 0x7cc51a4a2d945a) (w 0x22c0e4818d000a 0x1ebc0f2800b12ce 0x156251ac21b0432 0x84c519c5c51466)))) (q (q (q (w 0x29ec51d85ba94f7 0x52c07385c30b7e 0x1ebc002800b146a 0x84c0f985cb0b7a) (w 0x1ebe10d80430432 0x1bb4478c08b11e1 0x26cc0308a4b154a 0x1a2c0fd881c946b)) (q (w 0xc44187ab012a 0x11920fdca3500c2 0x200444888c504ea 0x7ec2558a9b051a) (w 0x18451a80031106 0x86c02182190b76 0x2bda0fdc2130b82 0x71c07289a9152a))) (q (q (w 0x8640f28095038a 0x16f2400c3e90436 0x7ec15388011466 0x7ee10985bf06ea) (w 0xa9c14389851459 0x86c10c80e7092e 0x200608482130b8a 0x16ec3f1835910ad)) (q (w 0x154388803d1002 0x26b44f68091012a 0x7ec2e180e70e52 0x86c10c82130b7e) (w 0x2006430817483f7 0x172a42bc08b0161 0x7ee3d7821303f6 0x2435589e50dc9))))) (q (q (q (q (w 0x28ce26d84168f5f 0x16f41918a590b89 0xec2a285bb049e 0x26c47885bf1496) (w 0x2b9434c824d0162 0x170c06a814b01ca 0x84c24c89ad038e 0x7ec10d80430432)) (q (w 0x72407385c28d33 0x78c4358199072e 0x84c34c81cb01fe 0x112410d80430432) (w 0x1fbc0f1469983f6 0x11241f4804301fe 0xd94040486b83f6 0x24dc3874a5995c2))) (q (q (w 0x12642498a590202 0x2141f48043004a 0x21ac0e180950b7a 0x28540fd844902ae) (w 0x86434c808b0122 0x16ea435c2130436 0x21ac2e18883105a 0x9424c849302ae)) (q (w 0x1ae410d8a15010a 0x2542de808b0122 0x20b610982190d32 0xffc1ae84170b91) (w 0x1064186837b05b6 0x6fc2e1886f072e 0x16f441680d501ce 0x9424c84970926)))) (q (q (q (w 0x2140fd821b0426 0x7ee10c8699012a 0xffe302841b0c11 0xbc34cc08b0189) (w 0x27b40cc81d90392 0x5b40b58a0f0432 0x10c10d81fb0b8e 0xfc43f1402f8426)) (q (w 0x24da416c38b145a 0x16f401284990926 0x21ae10982190d16 0x123443587bb0e1d) (w 0x172c0e580250926 0x6640e4808503b2 0xe40b6816b141e 0x1ca4017805502ae))) (q (q (w 0x7ec10985c701ce 0x70c10c80430436 0x1a2c41683650306 0x1540ab803d0072) (w 0x5b4507802f0006 0x39c39485c702d6 0x86c02182190426 0x94506470f83f6)) (q (w 0x86434585bd049e 0x1e54109870f0b86 0x86c4f985bb0f77 0x1a2c38781fb0b8e) (w 0x171a435c2130432 0x21be0fd821305a6 0x11a44378935083d 0x171c10c8ab30b92))))))) (q (q (q (q (q (q (w 0x220e109821b03f6 0x220c12682d312d9 0x55c06a87bb0b76 0x2c4552803d0b8a) (w 0x170c10c868b10d6 0x86c0fd85c70e1e 0x7123ddc21315ca 0x60451d886b83e6)) (q (w 0x21bc40e89b1154a 0x283c38782190b76 0x7ec2e3816d02d6 0x84c57280430436) (w 0x68c519486f8f76 0x12d2441c181116a 0x220a25ac0250926 0x93c25a85c900f2))) (q (q (w 0x26c457385bd0b7e 0x283c38785c30432 0x7ec2e3816d02d6 0x84c57280430436) (w 0x220e43782a70f76 0xa1c20b82db157d 0x68c2de85c509b6 0x8640c181c510d6)) (q (w 0x5b40b58a0f0e1e 0x10c10d81fb0b8e 0x222c17949378426 0x12d2445c21b0432) (w 0x26a42de44b5849e 0x24dc2e4888b096a 0x2c01c81570b7e 0x1c3c2e1821b1106)))) (q (q (q (w 0xa9c3dd809b0426 0x124c437842110de 0x170c10c80250932 0x722012c2130e1e) (w 0x28540a5808b0302 0x5ac5078219004a 0x86c0fd85c702da 0xba012c2130086)) (q (w 0x94001800901ca 0xc7a012c21b0432 0x147415f402f85fa 0xd1c3bb404382aa) (w 0x84e20c882283f7 0x1c00680110179 0x5fc2b0421986da 0x108600880b68437))) (q (q (w 0xbf421844b5801a 0x13d416485f28e1f 0x208e1af84068f77 0x21be31f841b0c75) (w 0x220e29c83470c29 0x222e29b83470c25 0xb0249bc0891295 0x253e24c8493129e)) (q (w 0x283624c84930621 0x1316262822f0571 0x1dd2519c3470ee9 0x7c0e34a598412) (w 0x23ec00e81c494f7 0x86c0e24a958316 0x252a070c01d01c2 0x645794ab38656))))) (q (q (q (q (w 0x62c0bf843095c3 0x7f403881c495cb 0x2b8c50b4af38312 0x2c06195874495c7) (w 0x70a581c08f0389 0x38c10d4b0581ce 0x1192583c1c5038e 0x26b2584c4610cb6)) (q (w 0xf44164b0b812a 0x184388815512ce 0xd9447e80e7145a 0x7640ed8218905b) (w 0x126424589f8961b 0x26da4fcc5050412 0xa6c56882910d16 0x27e427f80610fc6))) (q (q (w 0x27e640284d709f6 0xcc415f80ad0641 0x2c3e35e8ad184a6 0x143c40289f90a36) (w 0x2b524fcc3570a0e 0x27e43ee4b118836 0xc2404989c293f3 0x10e03080429387)) (q (w 0x44006800709a9 0x1c05c4b138c3a 0x1c2a54b158022 0x2c5e2f58011001a) (w 0x2c662f680db0b11 0x41a58dc02503d5 0x41e1f0835f088a 0x2c761f283e10c51)))) (q (q (q (w 0x2302425c84b01e9 0x1302460c43d06be 0xe744564b1f804a 0x277e01289de9643) (w 0x29e2591c26f0b59 0x2c9622f84290902 0x87422280db0f45 0x2ca602985f2964f)) (q (w 0xdf2595c4450c59 0x6c21bec0db088a 0x1e8a0d8c17d0882 0x54a3d1c0250882) (w 0xc00c8b2d823a 0x1c25d4b2f81e2 0x2cc630c800d0022 0x22023b3c0110ecd))) (q (q (w 0x940f44b33804a 0x2cde1808690966b 0x6ba59cc08b1495 0x9424d41af85be) (w 0x110422386049677 0xdcc1b7845e967b 0x93c1438628967f 0x171a5a0c2ad0556)) (q (w 0x18a25a1c7c10c8e 0x50c260859301b6 0x18e41e385c48983 0xf1c3738220968b) (w 0xf9c1f085ee968f 0x129c252863c9693 0x1cb439f8a4a9697 0x2d3e54f89ec969b)))))) (q (q (q (q (q (w 0x2d4612783e30559 0x20d23b4c0cd0ed1 0x3a44324b5387fa 0x112e225847496ab) (w 0x2d5e1c58aa30101 0x54a599c3d51665 0x27845164b5980b2 0x291652289e896b7)) (q (w 0x20e25aec0a10d55 0x5641e34b5f82b2 0x2a1e06f8a8696c3 0x12845b1c0250445) (w 0x4ac50b4b658406 0x5ac2a74b6794ee 0x12841114b6982da 0xeee14383ba96d7))) (q (q (w 0x1bb25b6c3450f6d 0x845664b6f8136 0x2dc60ab896b0006 0xd025b9c1d316c9) (w 0x142a1dcc4790772 0x16f42c58b6503a2 0x229c1704b758b4a 0x2de63fe8b3496ef)) (q (w 0x28ca5bdc03d0a89 0x644bb4b7d840a 0x2dfe253822692ef 0xdaa5c0c31d06b5) (w 0xf742ff42f785ee 0x2e0e1d389be86d7 0x2dd65ba84690c11 0x1aca3a8c0250ea1)))) (q (q (q (w 0x5f45bc4b8582d2 0x8042c58b750c0a 0x2dd62de85a50a56 0x180a5b1c20116c5) (w 0x58441c4b79970a 0x12840128868970b 0x9b41cc4b878406 0x13a2136c37b06fe)) (q (w 0xa8c125437f82be 0x1d061fb87410733 0x5e20f3c02503cd 0x42c08680d901ae) (w 0x3661f0860081af 0x42e20182f7080d 0x1d02086c2010a55 0xb4c1fc417985fe))) (q (q (w 0xe3e1b2838e85ef 0x100e0ec81db0a9d 0xfdc1fc83cd1209 0x6fc3438416880f) (w 0x2a7c537899a8e83 0x241607389ad0386 0x21b2465c0251195 0x1812538ca71033a)) (q (w 0x942af4387870e 0x256e54f895a9713 0xf742ff84691059 0x18125c5c60116ea) (w 0x9f42314b8d886a 0x2e3e48a842b075a 0xe1a42fc10510bd 0x70a1c3c02508d2))))) (q (q (q (q (w 0x24125c8c19b033e 0x20e411181590396 0x2e4e10184a1004a 0x9411181d70a15) (w 0x16f42d282030942 0x20e25cac6090c0e 0x1ff42d2437f86fe 0x2c42128740972f)) (q (w 0x45401c854f096e 0x292c06e805502a6 0x72c26d88b5169e 0x20e41118b9302b2) (w 0x128401285d308de 0x16f42d286090406 0x15ba25bcb75172a 0x16f42d284b706fe))) (q (q (w 0x2e2c301437f8c12 0x1694012849b07aa 0x10d42de84a50c02 0xdfc23486050c0e) (w 0xf842528386896f 0x181c1bf86010b4a 0xe1e25b856f0b7a 0x28b408480610e21)) (q (w 0x4345cb88fd03d6 0xd945c485ff01ce 0x16f401284690c0a 0xdfc30085a516ea) (w 0x4343fe81ea896f 0x15bc08780250e83 0x18042d285bd096e 0x153c1e583f4896f)))) (q (q (q (w 0xdec1ca891516d2 0x39c06e85ff06be 0x1544f2437b81aa 0x4240bb81570392) (w 0x4345cb81eb03d2 0x94234860506f6 0x18042d28b750b7a 0x43c3a041e986fe)) (q (w 0x129c30181e90ade 0x180425b84870912 0xe1c2de85a5004a 0xb74201822c83d3) (w 0x174c2fe83c90796 0xdee06e883483d7 0x142c0eb810d0445 0x122c2de85a5004a))) (q (q (w 0x27aa1c3c1e90c0e 0x7ac16983f702b2 0xe1c2d285bd021a 0x7a43f8837f16ea) (w 0x169408684e916f2 0x4360f4848b0b7a 0x14ea0f4c0531585 0x18a20f5c5370836)) (q (w 0x17ca1bfc6810e72 0x19021c3c63507be 0x1e6a201c439087e 0x72c3c144b782be) (w 0x1ce61f08ace8d03 0x14a23a0c41b1411 0x93c32a47fd8412 0x27ae3a585208cab)))))))) (q (q (q (q (q (q (q (w 0x29da504c4191579 0x118a5a7c133025a 0x55a4a2c325128a 0xf543084b7980be) (w 0x21961b288649717 0x2e4e1ef83d50be1 0x2e562c8839d0b29 0x2e5e1f383e50bd9)) (q (w 0x2b925ccc3a50721 0x110c2c84b9b860a 0x74426b4b9d888e 0x25442804b9f89be) (w 0x1f1c28249518f0e 0xf7c28947878f0e 0x85c27f47c78a12 0x3458a4ba18a0a))) (q (q (w 0xf943cc4b1581a6 0x2e8e07c88ac8f33 0x7a23b3c6230ecd 0xf6c2f841e982be) (w 0x14c2714ba587ce 0x2ea60a18ba78b76 0x2eae29a82090c7d 0x20d25d6c43f0a6d)) (q (w 0x72c0e34baf81c6 0x2ec60a1822701aa 0x2ece290843b0a71 0xe225dac39d08c9) (w 0xe2a5dbc235045e 0x19d45d54bb986ca 0xc13346758446 0x2ef621a85f29777)))) (q (q (q (w 0x118a5dfc20109b1 0x2e343034bc195ca 0x111c32a44038806 0x3c00984ba8cab) (w 0x17bc1e285f0971b 0x16240e985f49787 0x56c0e98afe978b 0x17fc222858a82b7)) (q (w 0x10fc3164b9d973a 0x14aa39dc73b0bfe 0x442634bad975a 0x285a5e3c00d000e) (w 0x289a5e4c3f50266 0xd7c32a4bcb884a 0x10fc411465587ce 0x2f364a585be9047))) (q (q (w 0x21fa53ec35f14f9 0x49c58a4bcf8792 0x110421e859097a3 0x2f4c595859697a7) (w 0x16d408786369657 0x185421d858c97ab 0x16c4087863297af 0x166c21d864497b3)) (q (w 0x2f7621e862897b7 0x2f7e2c1843b0b69 0x18f25f0c2cd07ed 0x14425f1c5950876) (w 0x230a5f2c501088a 0x187c5e348c38022 0x230e30588c2978f 0x153a154c1d90551))))) (q (q (q (q (w 0x110c3184be78872 0x10e431e4be98c12 0x844d44beb8c06 0xe4a5f6c1c70646) (w 0x16d25f7c1bd0632 0x2f25f8c5ad086e 0x18b25f9c08f012e 0x19025fac435086e)) (q (w 0x43c31c4bf7887a 0x23943344bf98b6e 0xdd412d89cf1286 0x23e40758a9897f7) (w 0x2ebe0648bae97fb 0x18ba48dc24d1235 0xe225facbf517ee 0x10d431e4bf786de))) (q (q (w 0x2ef65de85f497ff 0x18ec600c43d0c55 0x17b421e85f29807 0x21f417e88d4980b) (w 0x96c1904c0784b6 0x302e0878b1a9813 0x3406980070841 0x3036118866e8843)) (q (w 0x10ba607c25b0fbe 0x285a017c7a5005e 0x25641fb4c118742 0x203a4acc25b0d76) (w 0xb02609c01f062e 0x2ba441a4c0d981a 0x4041c54ae9909e 0x10dc30c4c1581c6)))) (q (q (q (w 0x18a42218600982f 0x18ac22186029833 0x2a4407589ec9837 0x307e02b8900983b) (w 0x167a610c4370c6d 0x167e002800300ba 0x2212611cb3b0a85 0x23f45fe894100f2)) (q (w 0x221604a831f0612 0x22c0de87290185 0x13dc02985f497fb 0x2ca659484f4984b) (w 0x21aa49ac4691269 0x4e45a1486b812a 0x7b601281ec9687 0x1eba47bc24311ed))) (q (q (w 0xc2455347af801e 0xd4e1a98b50954f 0x2be2471c35111c5 0x10e43a74af983b2) (w 0x194e10b86528e9f 0x245a39bcaeb0e6d 0x25457349178486 0x28a60cf8a2895cf)) (q (w 0x2d1a419c2f91065 0x9045c14b47804a 0x2d605a80d696a3 0x1e6206bc217096d) (w 0xf9c0f444b7843a 0x1e660488bfc83d3 0x13025c1c3e70281 0x85c11044c1804a)))))) (q (q (q (q (q (w 0xd3e1a78b408443 0x1e6a5a0c49d089d 0x33c203479b842a 0x87610e81b6880f) (w 0x2202436c73d10d9 0xd44157488187be 0x29c639e8a7097fb 0x1eba3c4c3dd0f11)) (q (w 0x940d847af8026 0x309e1a889808363 0x6ba13cc279122d 0x8e45a841af888e) (w 0x35e25280d6922f 0x1e6a260cb1d0981 0x2bac0bc479b894a 0x120e048848282f3))) (q (q (w 0x4fa5a8c0570175 0x254530413f8212 0x202c00d899694c3 0x30a60958b14932f) (w 0x30ae274843909ed 0x2c7a5f3cbe715fd 0x2a4c5f6416382c6 0x27c2994a93838a)) (q (w 0x169259ac9df166a 0x27c29d45a59512 0x169c1a385229513 0x252c127860c985b) (w 0xcac2894c2f861e 0x2cd43074c318c02 0x27c30649df93be 0x62405d4b358a62)))) (q (q (q (w 0x30d607380809867 0x192c31583e30be1 0x39c39489048c97 0x18d41ee862c986f) (w 0x18e41ee86309873 0xdae1b586009877 0x70a39bcae30e6d 0x256a571c0e70826)) (q (w 0x285c39b8c3d81fa 0x16bc1ee85ac987f 0x18341ee860e9883 0x311641982f09887) (w 0x292c0728055154d 0x21ac0f98189038e 0x311e18487af012a 0x17b21bdc0c906f5))) (q (q (w 0x1241524c4987be 0xa9604f8c268093 0x2e0a625c053163d 0x6245814c4d80a6) (w 0x31460898b14989f 0x2c0a629c0dd153d 0x22c48c4c55831a 0x62c33087e698af)) (q (w 0x624047872a98b3 0x31760ff81fc98b7 0x317e0e4807b11f1 0x2462630c4150391) (w 0x26c2330c1890cc2 0x2842664c639366 0x2842634c658146 0x23c48c4c678146))))) (q (q (q (q (w 0x1a5e34b826698d3 0x17142df88750b75 0x31ae02a868a90eb 0x2cda636c08b0dd9) (w 0x134259bc41708d2 0x17ca637c0a10146 0xbe45784c71849e 0x12a578c2f10482)) (q (w 0xf742e2404b859a 0xf44894c738b86 0x12ec1ee84d49227 0xc3c638862c98eb) (w 0x2bc44d44c719296 0x31de36a868a95e3 0x314a213c4270495 0xa743524c5382da))) (q (q (w 0x224415c823f048e 0x914166842698f3 0x1d3e0eb874e98f7 0x6540ce819b0909) (w 0x5b406e815098fb 0x170c3ec85c498ff 0x320e0568aa49903 0x16ea42dc07b10b5)) (q (w 0x31243144a2f945e 0xf741f185ee9893 0x12aa624cc49190b 0x2c0a643c03b0066) (w 0x122c3b74b37966e 0xb023b7c1610932 0x7240108c8992e6 0x434646c1f91917)))) (q (q (q (w 0xc3f889ff00ba 0x7e40e44c8f8062 0xc8401087531923 0x323e64780970666) (w 0xc3f8805d13d1 0x27a2649c031191e 0x25c19983210036 0xc64780311926)) (q (w 0x270624589c0991f 0x324e2da87850a05 0x325624588110a71 0x1e1426b89c109f5) (w 0x13fa4e0cc93192a 0x1efc4e0857f0f0a 0x39402f89668f0b 0x55c07f8c509383))) (q (q (w 0x2d0c0a14c5182aa 0xa4463d86629927 0x2034420825705a6 0x181c364800911b6) (w 0xa440284e9191e 0x323e01880030fe2 0x1d4c64780eb1921 0x1fc402e803113d2)) (q (w 0x2b0a647c00313fe 0x1d4c3454c9797b2 0x144cc4c99991e 0x265e00289969333) (w 0x17c264dc46d1931 0x13aa64ec61106a2 0x646304c9f86a2 0x323c04b8c9b1016))))))) (q (q (q (q (q (q (w 0x1ed41a88a009017 0x31865308c909403 0x202c4cb868b1932 0x202e6478097000a) (w 0x318a561c04d1585 0x11b40864c6380c2 0xdc15f4c8f8062 0x326621188469923)) (q (w 0xd6a64dc095191d 0xb943474ca18d7a 0x1a42651c2cb063a 0x315420b8333065a) (w 0x32960c682eb125a 0x189a64acc950b69 0x187c297861d1012 0x20740148ca30c16))) (q (q (w 0x329454c80570d16 0xc4405846909b6 0x329e6478c9b0dca 0x88c3de8bbf09c1) (w 0x1da45238678977f 0xe40a98175019a 0x71402a86e114ea 0x11b420a840b0e56)) (q (w 0x1d6c4d482eb1532 0xc46478c9b194e 0x293c34746799016 0x722347c7d70026) (w 0x1a5c190427f84fe 0x9e01382808d2f 0x2332523c333167d 0xc746504a4f8662)))) (q (q (q (w 0x8c415c4c9b904e 0x122c23a4ca7845e 0x8cc117831a9953 0x5640a987be9957) (w 0x3040f18a90995b 0x296401440c1818a 0x32c6235810c995f 0x11ac3044cb38062)) (q (w 0x4342958807196b 0x180440685f90052 0x201c35a4cb78062 0x31b462d87849973) (w 0x1e1665b80291016 0x3743b481751659 0x23c439581c900c2 0x1b743c280a100ee))) (q (q (w 0x1e1665b80951016 0x326c3b082fd124d 0x1e141998b3f063e 0x293c01887af012a) (w 0x19a3c2c679196e 0x4b4178813105fa 0xd5c468831f02ea 0x27243f187ab06b2)) (q (w 0x1a2c553803b0072 0x1ebc3c2800b00ae 0x19e44058cb7012a 0x122c5df40678062) (w 0x23c623587858932 0xccc51089d9124d 0x67c0fe8784924f 0xa4478892703c6))))) (q (q (q (q (w 0x72c34580dd029a 0x137442d80790392 0x26a457882e700f6 0x1d6c3f88c9d012a) (w 0x19e405867900ce 0x19e61968331084d 0x198e331836f125d 0x1a3644e836f0d19)) (q (w 0x19e616983330cf1 0x94c35282a30d19 0x8fc44e468d98f2 0x23c663c8a070e12) (w 0xa4493c1d70e89 0xb4c40588f093b3 0x1982478ccb300ce 0xa344b686eb13fe))) (q (q (w 0x202c16e84c50756 0x174c364806705a6 0x83a375c8f10062 0x11bc37587b71222) (w 0x323c03382d31016 0x23c465980310ba6 0xdbc1b883f28dd7 0x23c433c8ca091e3)) (q (w 0x329423749ff85a6 0x1cac02b80bb18b6 0xa7426d87e3057a 0x202c19987ad0d4a) (w 0x1f5c4ff82d311e2 0x1bac18487af012a 0x13745a84a2180ce 0x1fcc3f182bd0e56)))) (q (q (q (w 0x23c451087b7063e 0xc2404a87af0fae 0x19c40582d30dd6 0x169a510c7f10dd7) (w 0x17da596c5a306a2 0x168a5a8c61706a2 0x2efe2f485291152 0x10543958783187d)) (q (w 0x26a424c848b08de 0x1f740eb880b012a 0x1a941e6802902f6 0x1d6c19684270f5a) (w 0xcc418487af1092 0x1bac510806706b6 0x20540a68c5c8f07 0x2ac62d89190312))) (q (q (w 0x75c3c18aa710a2 0x5ec18987dd0052 0x26a424c884906b6 0x1bac510880b012a) (w 0x1af423f89d68627 0xc8453482668f07 0xcc44be87ac93af 0xc4c3c189d70666)) (q (w 0x202c04a87af0eb6 0x288418486eb00ce 0xc843ad87ac8627 0xb5413380950f5e) (w 0x2884184831305ae 0x19e40580670dd6 0x1802189cbf71285 0xa4086846b1972)))))) (q (q (q (q (q (w 0x1bae01885f90a56 0xfe435383cd02dd 0x181c43f839d05ba 0x181435a882913b2) (w 0x434236846b06ca 0x1b241ad8325100a 0x1bac30180670ba6 0x2b5435a46c98062)) (q (w 0x434236846b07fe 0x250e018852b0052 0x1b241a280310c0e 0xa8c23f889c92fb) (w 0x25f443f839d0547 0xc437586030d92 0x2f44e246c980ce 0x1bae12d89411126))) (q (q (w 0xd9405e8bf30d95 0x5bc3b4885a8d97 0x256405b808b0646 0x19a44e2882901ce) (w 0x1bac19983310d96 0x96c15f8231006e 0xdd440589cf0d76 0x139a365c6c900ce)) (q (w 0x2f0c5df489d993e 0xd444d585a692fb 0x1ef444e497d92fa 0x32743ee802903ae) (w 0x1b2c364884902f6 0x276652481c893af 0x122c4be4a218d16 0x1ec4ec497d993a)))) (q (q (q (w 0xbec178868b0016 0x202c1aa831f1136 0x1b24365809500ce 0x11b44be489b93ae) (w 0xc8412c86bd16a2 0x1d6c1aa889d0052 0x1b2418487af012a 0x19c365889b13ae)) (q (w 0x14a41a8852c9137 0x2d444ebc74b06a3 0x1f740eb88a30792 0x2124365849902f6) (w 0x1ebc014835b0f5a 0x226c47886c90612 0x5ec5008abc93b3 0xd44014890f0412))) (q (q (w 0x1b2c5a8834506aa 0x23c44ec80950f06 0x1b2418487af1136 0xe140e446cb80ce) (w 0x280618f8321082a 0x1e0c36584d306aa 0xc2404a87af13b2 0x226c03388f10d92)) (q (w 0x1b2e54189ac8d93 0x21f45fd8bef08c5 0x1eb4172887c8f07 0x1e7c0bd489b863a) (w 0x1f7401482fd10ce 0xb843d6831f06a2 0x254364849905aa 0x1d6c03383090f5e))))) (q (q (q (q (w 0xd64364479f96a2 0x1e403d8a2093b3 0x1e7c50982f10016 0x276418f86c91016) (w 0x32523cfc067012a 0x248c433815f13f6 0x2c178883305fa 0x11ac62f80e7110a)) (q (w 0x22743ee848b0f3e 0x19c4ec831f0052 0x96c3f6479f812a 0x1ebc3cf82cb139e) (w 0x19c1ba8309012a 0x1fb63f8879f8d92 0x32da405c85f175d 0x1b243cf87ed05a6))) (q (q (w 0xa4170897c8f3f 0x25418f82e5113a 0x1d6c3f889d916a2 0x11b401887af0d92) (w 0x328a3f6c79f08d2 0x1fb40868095139e 0x1e7c364837508da 0x19e03380310f5e)) (q (w 0x223c14e894707ed 0x2fec35d89c5181e 0xa3437546c986ca 0x92a3cfc6bb111e) (w 0xccc19886250bc6 0x14843b785648fdb 0x1dbe03385950b36 0x221635d829b111d)))) (q (q (q (w 0x94c35e468d8d1a 0x1244245844e92fb 0x1dc42c14397872e 0x1ac42c984df0923) (w 0x1ac6026802900ce 0x164c26f84910ac9 0x18c2248c02900ce 0x13623b8c53113de)) (q (w 0x12640f084f913de 0x78427b49d98052 0x160a4ecc02913b2 0x27ee2cd84df1356) (w 0x2eac40a4a218b2a 0x58a524c0290932 0x1d7c524416380a6 0x159462585828ebf))) (q (q (w 0x29262c4859309be 0x27be24c89ef16a1 0x2400780130979 0x12641e488a2897b) (w 0x1ef464e4baf8052 0xa44f78baf177f 0x1e1c44e835102f6 0x12f43d680670f86)) (q (w 0x1d2c5a849ef8eb6 0x19c4a84baf8932 0x12644eb4bc38052 0x19c3e181d313af) (w 0x5ee5a8802902f6 0x1d6c4f784bd1942 0x2fbe0268b1e93df 0x16524f7c9ef0fe1))))))))) (q (q (q (q (q (q (q (q (w 0x1c8a5f9c5211012 0x91c14d868d0fc6 0x25444f784990916 0x2fcc2c94bf780ce) (w 0x2140bb89950b1a 0xc14346831f082e 0xd3426d824905f6 0xd544fc8bf7111e)) (q (w 0x13e24cac9ef00ce 0x19c2cd81d30f7a 0x2654313868d0c7e 0x187a4cac02913de) (w 0x1af44ff84ed0f7a 0x19c1aa89511956 0x25443a54bf38052 0x14e25fbc0670932))) (q (q (w 0x18dc346863d195e 0x27bc4ca86250c8a 0x223c5f94995868a 0x26564f789950696) (w 0x12445fb80d709b1 0x1f8c15e8361009a 0x1264451829d08da 0x1eb4033802912a2)) (q (w 0x27bc361899506b6 0x2b4208881a81af 0x96c60783130923 0x30fe5fb802897e7) (w 0x30fc29a869d0a61 0x2544196832517e6 0x27bc06b80670052 0x160206bc99506b6)))) (q (q (q (w 0x228c14e87e3131e 0x1b0c3d680290932 0xd6c28d80670b36 0x1ef431f469d89f2) (w 0x35c27c869d17e7 0x2654014895113de 0x20244ea40d780ce 0x182c30e86270a5e)) (q (w 0x19145fb85388d3b 0x11a4014869d01ae 0x18d4404861281af 0x7ae0f5841b10de) (w 0x8245d583970a61 0x13e20f5c1eb157a 0x1a345fd81eb17e6 0xa44a88365068a))) (q (q (w 0x2764421439780ce 0x27bc24c86630fc6 0x1d7c033802912a2 0xc9419686c90ee2) (w 0xa44a8839706b6 0x35c4f780670932 0x191461f8538872f 0x1a740144397872e)) (q (w 0x2844ce4397872e 0x97418b89b10dda 0x19c030896d136e 0x27fc4a887230d86) (w 0x328419686c90052 0x1b0c03384990916 0x35e1cb80d713de 0x143c27688db0051))))) (q (q (q (q (w 0x189444789ff0c3e 0x1b0c1cb80d7048e 0x2fdc31f40d793de 0x23449843978a6a) (w 0x18441a381ea89db 0x13620f5c5350c7e 0x1a363ed84f915aa 0x14aa34ec08d0d1d)) (q (w 0x1b2606b8031187e 0x2c2391c0030521 0xa4415b881d13ce 0x2dd215bc0671122) (w 0x1b2435a875f88d6 0x35e06b803100ce 0x11fc46a88eb177d 0x1fc4198824108d2))) (q (q (w 0xa41ad8a69113a 0x1fc406b83311786 0x1b2606b8ad10d6b 0x20320f0c1e11005) (w 0xd144a147718f7a 0x1f6e01886c90c0e 0xd6c13a896d03c1 0x1ad427480290fb6)) (q (w 0x1b1c06b880503aa 0xc4364860700ce 0x7564c985b081af 0x15f20f0c68d09ed) (w 0x824654468d9162 0x1b264a882268d6b 0x2d443e182091321 0x126424583510fba)))) (q (q (q (w 0x117a3edc02900ce 0x7443a548039412 0x118c35084169087 0x52350c42305ca) (w 0xd8402b86b1131e 0xd3449287e3057a 0x29a401480670d42 0x1e7c26d84ed13f2)) (q (w 0x35c3ed866b0d86 0x225a358c46d06aa 0x11b45ba479f84ba 0xc403386b10fb7) (w 0x1ac442487da8d63 0x1ac606b80670062 0x34406581dd0e79 0x1ac623486b08fb7))) (q (q (w 0x1f0c0e88baf06a1 0x21be01489f900ce 0x9dc447c47d08bd 0xd2435e889791aa) (w 0x1d6c25e87f110de 0x21be35880d706aa 0x1fc2458c39d1215 0x21be06b886f1092)) (q (w 0x1f8c4db89250521 0xa2498c0d700ce 0x194c28f49438f92 0x16024c7c48b09b2) (w 0x263c4a184f90ca6 0x1fe24a1c0290916 0x118c2cd85210832 0x24c44a181cb03a2)))))) (q (q (q (q (q (w 0x27e41a280290916 0x1b0c3588acb1942 0x19c06b87db10de 0xa6c15b47f986aa) (w 0x11ac534890f04d2 0x174c3ed83550d62 0x1fe45ba80d710de 0x7443b880670062)) (q (w 0x19c3fc86c709d2 0xade01889f90052 0x16bc2d88a590b6d 0x1f2429546b18a46) (w 0x19c36381d10062 0x35c15b8849100a 0xc45ba8cb50052 0x35c15b884900ce))) (q (q (w 0xade07c8aa881af 0x1dc6590839d0716 0x2cb23e4c35701ad 0x19c3e1846b1326) (w 0xd443ee802902f6 0xd4606a87a282f7 0xccc45782e510e1 0x10b40ee84648ff3)) (q (w 0x10b6433885d073a 0x1f7401481d113ad 0x1212402c0670f86 0x10a44ee886f9062) (w 0x2efc06b806705c2 0xa40e8880516a2 0x5ec19987dd113a 0x1f0c25e875b0fe2)))) (q (q (q (w 0x105a0bdc7c900ce 0x18f225ec2fb060a 0x35c0bd82d303d6 0x7ac32b81e083d7) (w 0x19c24c848b12a2 0xdd44e7889a83c3 0x195e36180d70596 0x1d6e03389510f79)) (q (w 0xb4c2368785072d 0x19c4a880d702f6 0xd1c26c43978052 0x7843ad84eb09f2) (w 0x2fec033895103d6 0x5ec169839706ca 0x14d20f0c02901ae 0xb4c033859503aa))) (q (q (w 0x13820f5c0d702f6 0x89c0b484d91326 0xe5e0f584990916 0xe5c2cc88db09bd) (w 0x13ea0f5c06703d6 0x11ac0f585030f42 0xa403381e112a2 0x1b1c0e987fe83c3)) (q (w 0xc4274816900ce 0x5ec06b82d3101a 0xc40f086070052 0xf40fe81d483c3) (w 0x307c3ef81990152 0x204c4ee884703ba 0xd1c56a841908c6 0xb3c29a85150052))))) (q (q (q (q (w 0x131c02b80670b2a 0xb2c59f869d05a6 0x7ae199879f01ae 0x14d437e846b03a9) (w 0x1654308851503d6 0xb4c01482a700ce 0x7560f0817b01ae 0x271c23186811369)) (q (w 0x195c3758365180e 0x1e7c03384990916 0xccc0bd86c30052 0x82427d41eb83c2) (w 0x122c3de822503a2 0x146a1cbc1690932 0xe5c014848b111a 0xe5e0ea802902d2))) (q (q (w 0x13e426c83c50d69 0x754014839709e2 0xb3c0f587610832 0x5ec1698333167e) (w 0x25aa0eac1e101ae 0x1dbc29f8397822e 0x1e7c033846f03aa 0x326401482cb0d3a)) (q (w 0x1d8417e831f015a 0xc7416982cf03d6 0x78419986c3167e 0x7ac41380d702f6) (w 0xccc3618b3f063a 0x78406b817b05a6 0x78614882c083ab 0x203429588070051)))) (q (q (q (w 0x180406b817b05a6 0x32d401881d50bf2 0x19c01881d516ea 0xc6139831a8053) (w 0x19e30f85df0495 0x148a06bc1d10d45 0x15c3ef417b8e96 0x7ae02e80b083ab)) (q (w 0x1e6c32288390b69 0x89a245c3f702b2 0x8542458b4b195a 0x55c524448b8f0e) (w 0xfdc5008adb02b2 0xc84236846909a6 0x71443588528933 0x12645a58a21195a))) (q (q (w 0x91c20a846d0916 0x11a418f82fb069a 0x17144c085ba8917 0xa41a2848b0b7e) (w 0x2b1c5d5821e8917 0x17142a385cc8933 0x2d0c24c859d0a4a 0x280456d86f501ea)) (q (w 0x118c22f81cb03e6 0x2154133848b10ce 0x2941a680030072 0xc8417582fb0816) (w 0x2ac0548a69063e 0xa404d846d08d2 0x1c5c37985b68917 0x13aa2a3c21f044e))))))) (q (q (q (q (q (q (w 0x57c27384f11302 0xa40ac815301ea 0x1a0621d85928caf 0x1a7631b8c25163d) (w 0x6d42ed861b0169 0x10ec58d89df021e 0x164c62584de816b 0x2d634e80b50b12)) (q (w 0x16ba24dc0290935 0x1a762d385a3184e 0x185a351c7870b09 0x1ad631c85f7184e) (w 0x20e2245c3570915 0x1ae435b809f0cae 0x26ec2a180b9099a 0x1b0e056808d0126))) (q (q (w 0x134421d84a10fa1 0x14fc35c84d50d6e 0xbac00d854b0aa2 0x1b0c18f83210162) (w 0x1b1e2368469113e 0x25449687cb0db9 0x772363c6c70dfb 0x6c2318813018a)) (q (w 0xc8405882eb0816 0x1b1c44f86c3063e 0x1bf42368469068a 0x5642a346c38916) (w 0xd5c42a83f70a8f 0x14742a38a9e8d8f 0x1b1c1a682fb0636 0xd5c47884d308da)))) (q (q (q (w 0x4d408c454788d2 0x56432b83f7007a 0x1c5c2a380f5016a 0xd5c2368469068a) (w 0x227c1a2869d0052 0x2a2430b40b588da 0xa3e14d828e826b 0x1c5c09a86f30445)) (q (w 0x151c0bd85b68a8f 0x227c2348951016a 0xa942dd40b588da 0x16742df85250b8a) (w 0x2e4c1ec863282f7 0x195e5a589cc8a8f 0x16dc29188090b61 0x195c34ec5a70b5e))) (q (q (w 0x227c0bd8951016a 0xd140428095015a 0x87a05ac46d08d2 0x1e6c2da46578e2e) (w 0x1f02363c6570b06 0x2544363815907ee 0x35464946c782f6 0x1b1c50081c909a6)) (q (w 0xd345a4824710aa 0x99c02683610c92 0x2c437082fb082a 0xd1405a831f0642) (w 0x11a4534800308da 0x111443940b586ae 0x195c2c185b70b5a 0x118c1fb81cb02b2))))) (q (q (q (q (w 0x21141a6840b10aa 0x29a445587f91892 0x2d459f835708d2 0x11b444f848b0d86) (w 0x4bc0ba46578052 0x1b1e01f81530f56 0x42458d8b6b0269 0x2d1a363c7170d8e)) (q (w 0x1a7438b86c70f7e 0x26ac281469d913e 0x74428d851509ae 0x11b432b8a210d3a) (w 0x122c3618469051e 0x5ee236834502f6 0x14942e2897f0b99 0x2d0c24c859d0b7e))) (q (q (w 0x99c23188670396 0xc7c19083610816 0x227c0bd80ad00aa 0x11a4534800308da) (w 0x5ee24586c3016a 0x102c1338a0108bd 0x5ec04a831f0642 0x1b0c001848b016a)) (q (w 0x2e0a05ac46914d2 0x2b741fb417b821e 0x160c25b85ac8917 0x6c00b83208933) (w 0x17145be85cc8caf 0x1a762e385250b7e 0x1b0e2fa84370bd9 0x99a363c0290f15)))) (q (q (q (w 0x25434583210cae 0x2d61aa80b484cf 0x21e237ec09b184d 0x1a0431b475b8052) (w 0x1dbe049899a8d03 0x25429f843b1845 0x1b943f683df093a 0x173c2f285dd1956)) (q (w 0x8f400780130476 0x11a423680b50012 0xa459d40b58052 0x1e1608781e88dcb) (w 0x17123c3c95f09e1 0x17a23c5c5bb07be 0x1be23d0c60f07be 0xf8c2e1429f853e))) (q (q (w 0x229418f46f98b76 0x1f0e222858c8f7b 0x170a3e4c3a9123d 0x17ba3e5c5cb086e) (w 0x164a2a3cb930a8e 0x1f3a3eec629088a 0x2cfc3b047cf80e6 0x127c25085c68ec3)) (q (w 0x18ac2228594893f 0x1ffe21b862a8fe3 0x166a3e1c7c30c19 0x10dc29c4805888a) (w 0xcfa403c7190402 0x3084314433f8052 0x16ec25285f4901b 0x185425285be90a7)))))) (q (q (q (q (q (w 0x1c0c5a585c690f3 0x2945dd83208e07 0x26b244dc267012a 0x1ffc31e486990d2) (w 0x201e0f288068fff 0x171a44ecc170c49 0x12942e646778cee 0x1672379c6f30c8a)) (q (w 0x1ff42fb46b18d62 0x229610b89568ffb 0x138c1438053055d 0x236e01485bb0b8a) (w 0x247e30b84a10b7d 0x137a498ca590b61 0x30424a1c4ef01b6 0xa43de4957818e))) (q (q (w 0xcf6014833c8f7b 0xe4a4bfc0df1731 0x17324c0c26101d2 0x2e224fc49f0dce) (w 0xbfc42246e7822e 0x1a1c0e242ff85f6 0x211417f8a7e8d0f 0x1ed42fa42ff816a)) (q (w 0x10ec22086408f6b 0x165c21a8598931f 0xf7c31b4991931e 0xf7c31c49938bea) (w 0x23c05c49958bee 0xc2a4cec1c914ba 0xa41a0430b8052 0xc3e014830e8683)))) (q (q (q (w 0xc32188c0290621 0xa41a1430d8052 0xaae01482aa8687 0xaba156c0290559) (w 0xa443942af8052 0x26d60148aba90e7 0x2b2234fc0290d3d 0xa447f49bb8052)) (q (w 0x232e01488ca91ff 0x22fa07ac02901e9 0xa456248bf8052 0x157e014855e939b) (w 0x212a4ebc029159d 0xa4440484b8052 0x27660148b329103 0x2e221dcc0290771))) (q (q (w 0xa439c49df8052 0x205e01488168e73 0x30ba410c0291041 0xa41db49ef8052) (w 0x21d60148874876f 0x2902014c02918e1 0x14400049f9802e 0x156415782c5009e)) (q (w 0x231a000c24f050e 0xb4c1fb8269053a 0x190c25085c8809f 0x188c2f086bd00a3) (w 0x27fe1e48050858b 0x280651a8adb02ad 0x1df40b78acd00c2 0x190c242846b025a))))) (q (q (q (q (w 0x131446285c90942 0x21fc1d4845708ba 0xb744ff83f307ee 0x188c16287b71092) (w 0x1eda162c2d30bc2 0x199c1d3891110b2 0xb1616982c50672 0x119421580ff0ecd)) (q (w 0x199c1d3813108be 0x199e3118339122e 0x245e31185e11941 0x21404481c50b2d) (w 0x4b43b3819b0052 0xea422b845d090a 0xfcc1fb887f0c26 0xc9416e83c90a2e))) (q (q (w 0x1af44248605122e 0x178431184870cce 0xbfa0cdc051058a 0xccc4248911121e) (w 0x199e2f086230c0a 0x134029815301e9 0x1d9c09482ab122f 0x1214309819f050e)) (q (w 0x204c231883107e2 0x1af4214863508be 0xb142f9848d0912 0xcdc27a82d70586) (w 0x66c2f0862305c2 0xa1c157419b80a2 0x27fe1278489058b 0x16f2504c4870619)))) (q (q (q (w 0x1612510c6090942 0x146a520c59b0942 0x170a524c5050942 0xc2a544c6310942) (w 0x1a1c20b4abb890e 0xca411788b08d0f 0x189c25085c0957b 0x179425085b8958b)) (q (w 0x105c16d830a9593 0x4c407f8a0f0332 0x121c22e89bf07e6 0xb841998a21064a) (w 0x1d6a567cac51592 0x224187475b868e 0xd8256ac48715a3 0x1584203816b11b6))) (q (q (w 0x2b542c286870306 0x28bc56784610752 0x288419c83250912 0x2b24170891f0666) (w 0x136c2508505158a 0x29ee0108a7a91b7 0x63405d8ae1057e 0x9341874acf8d0e)) (q (w 0x5ba599c487165b 0x1402f8191019a 0xd8406d821c9677 0x1ae40c3801102d6) (w 0x161424381771676 0x105c16d830c830f 0x22459982bf030e 0xea422e8acf0b0a)))))))) (q (q (q (q (q (q (q (w 0x131402788c5125e 0x121c26d8a8911b6 0xccc5108339064a 0x14145628ac905c2) (w 0x1f8c0b741878942 0x2af414380ee843b 0xf0c1e6821d0b76 0x21fc4df892f01fe)) (q (w 0x17140c3839d144e 0xccc23684890942 0x2b2416e82e1123e 0x121c3c040ef958a) (w 0x4d455f4187891a 0x61c26d841705b6 0x6640ec8a410112 0x3fc1f983cd0ac6))) (q (q (w 0x16dc51081cb08ba 0x18e42fb828708da 0x14c4ff4187923e 0x158c0b584f906c2) (w 0x2b542cd86870306 0xea437b84db15da 0xfa40c38461144e 0xccc5108339064a)) (q (w 0x2b1456482dd123e 0x61e2fb851b0c72 0x122a3c0c1830d0d 0x29041be80f5165e) (w 0x158c26d8aed0f02 0xe541ce845d0dee 0x12241fc8aa9080e 0x122e56483e9091a)))) (q (q (q (w 0x21fc4b383cd0ea9 0x6c0108003144e 0x122c0c3880f04c6 0xb7417083331442) (w 0x11b45628ac901de 0x8720c3c33908d2 0x26fc49780ff079a 0xb841ce8a2710fe)) (q (w 0x5ba10ecac51592 0x13041b0448b92da 0xafc026848b02d6 0x2b3c52080891666) (w 0x24bc0ac83a908ba 0x136c262804f118a 0x146c2db8187043a 0x2b2417082dd01de))) (q (q (w 0xc942368a21158a 0x3be19c84690666 0x2a2452080db0e8d 0xd841c581c30b9a) (w 0xf342b1816d01f2 0xb8416e89bf07e6 0x121c2f286090a36 0x36e19c8333091a)) (q (w 0x138c2628c4b0b75 0xb840b6892f06c2 0x2b242e2859d141e 0xb720c3ca1702b2) (w 0x87656482e10e62 0x329c12f80f90969 0x2af4194838b05a6 0x128410e8a17030e))))) (q (q (q (q (w 0x11b4206840901b6 0xdcc19c84690666 0x3bc22d8457084a 0x3be58f859c81b7) (w 0x13e20c3c2870eb5 0x2e9c25085f700a6 0xb842348ac8843b 0x36c1ad80db167e)) (q (w 0xd8612782ae81b7 0x10362fb84a10b75 0x68418382db0621 0x105c037807e8343) (w 0x21413f448b860e 0x122c16d84150622 0x1224243829709b6 0x93c211845f072a))) (q (q (w 0x68213fc3371512 0x9fc52081dd0112 0x118c40984871492 0x10344538a89049e) (w 0x1fe421184691442 0xcdc120823d0f6e 0xe6206dc19b01b6 0x68622f83f30846)) (q (w 0x16da13fc29307f5 0x4d625086b5026a 0xa9414182690b75 0xc50142938eb6) (w 0x1672152c20f04d2 0x17342e285250526 0x22ac15281351592 0x36c1a2819b08da)))) (q (q (q (w 0x4d648f8ac51592 0x4d2149c4a10c71 0x2c6a09ac0db14d2 0x16dc5fc8717013e) (w 0x128448f819b08da 0x19c43f9831a8733 0x11b426d86a08917 0xa141a684ed012a)) (q (w 0x6841ce8285924a 0x66c05a833314d2 0x36c5648ac5026a 0x14ec1cc80f50fc6) (w 0x66c05a848d0942 0x1b521ccc0db026a 0xa1415382bd09da 0x29a40d0839d0732))) (q (q (w 0x66c09a8333016a 0xd5c5628ac901b6 0x9ac01340db81b6 0x13e2013c0950122) (w 0x11a406d41358942 0x22450441a18336 0xa161278b3084d7 0x54a1abc24f061d)) (q (w 0x22fa1ccc15112ee 0xa7c1a644b5868e 0x1b1a1a6ccab14f2 0xa1c56044c5868e) (w 0x5c4cb46a185be 0x266400b89728d6b 0x6ac5958b3d04b6 0x25b44de46f78006)))))) (q (q (q (q (q (w 0x188c197866d06ca 0x2cac59e825b131e 0x145a336c6f70356 0x124c243815313b6) (w 0x96c4de8037007a 0x178433686eb06ca 0x2cf40d58b2b0dee 0x2cac0ea866d8b92)) (q (w 0x1baa0eacb3d0356 0xccc4c746f78cae 0x75437b4731967a 0x178433687df0e62) (w 0x7560d58b2b167a 0x1c3a336c46b0c85 0x1bde4338bb50346 0x772398c24d11c5))) (q (q (w 0x121c32c47478346 0x145c2e484f50926 0xe7415b8a6c8cb3 0x77407f89be856f) (w 0x10b23c0c1a30852 0x1e043fa87f986ca 0xe741998867176a 0x2cf459586590c76)) (q (w 0x178431181ab131e 0xe2c47088628cb3 0x244448787b706ca 0x178431184650dee) (w 0x1e061ce86590b2e 0x15f415e80d513ed 0x1a9c458838b02b2 0xb541b289bf125e)))) (q (q (q (w 0x1e0419982dd066e 0x123c24985e10c46 0x1e061ce86590b2e 0x21fa3fac2d5179d) (w 0x10a43b382e10796 0x1fd416e88670f92 0x188c1ce8781122a 0x1e0632c85970bc2)) (q (w 0x18d414380270f79 0xb441d386130be6 0x188c42483450d7a 0x8b40ec87670796) (w 0x1cec19987c90bc2 0x9e32c85970f02 0x21c4173846b1135 0x9c16982d705c2))) (q (q (w 0x1cec19985e10c46 0x9e32c85970f02 0x2541338c611135 0xb4c170887105ce) (w 0x19642cb85e10c46 0x1cec19980271222 0x1f8c2eb480f8f02 0x25418f87f305f6)) (q (w 0x203c33388490baf 0x110c19980271222 0x188c3c0862d0e76 0x3d2013c6590b2e) (w 0x199e0e58159120a 0x14dc104866d0e35 0x229433382228cdb 0xd944004667844a))))) (q (q (q (q (w 0x2a5c2314781824e 0xd9451647f383b2 0x26b400f82649003 0x24840ed897f0672) (w 0x49c4fc8800901f 0x200607389ad120a 0xe4a45fc2fd05e1 0x3ac43248db86ca)) (q (w 0x2a7c3c0871090cb 0x19b4112478181ce 0x18ec2e484f502d2 0x9e2498487004e) (w 0x1da40cc83a11371 0x39c58581c91772 0x5a40af863b01ea 0x17245fa84930c46))) (q (q (w 0x100c32c8597012a 0x196627a8159004e 0x124c32c865f0a2d 0x121c01385c90c82) (w 0x19660c08b02804f 0x233a32fc08f0e65 0xe9c426466d812e 0x122399c46508c6)) (q (w 0x3fc1bd4049879a 0x233e235892e909b 0x219a470c3cb12f5 0x4c440c49058852) (w 0x13744d4492190fe 0xd944584973800a 0x25ee1ed849a92ef 0x126a4bfc0270935)))) (q (q (q (w 0x1544b0498f8946 0x263e4c78640932f 0x1a6a4d4c3d90935 0x85c40b469b8016) (w 0x276e161835a902f 0x205a4fbc2091149 0x93c506481787b6 0x2c404d887493ff)) (q (w 0x1341574a03810a 0xa9c24b8a031553 0x27fe4ff824f050e 0x29822adc55b0e55) (w 0xb7c1884a03952a 0x2b56195830e959f 0x2c0e506824d133d 0xab2597c0850621))) (q (q (w 0x28641554b338592 0x23ce47985c69677 0x12e15e804b007d 0x7140728189016d) (w 0x7ec2924b47838e 0x27fc2e24b4b8b7e 0x167439085bf13ff 0xb7c4ff4b51804a)) (q (w 0x170c51d8b6b8b76 0x2df62df865d0612 0x2c0e2df82df1605 0x171a5c4c3470a49) (w 0xefc1e183c514ee 0x16ec5168287028e 0x7f408485c51606 0x774235819f0b9a))))))) (q (q (q (q (w 0xc2424b8b7d150e 0x77c012859d0cba 0x11b42e483650b7e 0x2840058005010a) (w 0x167404580ad00e6 0x289c0ba41df804a 0x1e3c50785cb034e 0x17343d5815316fa)) (q (w 0x11ac0f887a90b92 0x1614005800508da 0x942ce865d0a0a 0x10645c483b69607) (w 0x172c5438a0f0352 0x17245be85cd0f1e 0x44c1b2846b0e42 0x171458181fd08da))) (q (q (w 0x141405681df0b7e 0x1cc03585850cba 0x1400580a10116 0x942ce8493091a) (w 0x77e35085c48353 0x17243c7c025143d 0x16ec2df8b8903be 0x6a435c801f159a)) (q (w 0x11ac2e641a98cba 0x942ce81a903bf 0x253a0d4c30913ce 0x167439080ad010a) (w 0x2e9c4794721804a 0x39c0de8569176a 0xc2439085bb145a 0x1e3c1b285c50122)))) (q (q (q (w 0x172c2df84e3064a 0x1c860d485050656 0x170c2558b510b75 0x6a404883090e42) (w 0x17240428bcd015a 0x2e2419e41a98f1e 0x1674390c46b0b9a 0xb7c0d48283004a)) (q (w 0x6a62df878f0b92 0x2f32479c2c90555 0x2e9c479494f8656 0x171c2dd88f389c6) (w 0x2c0e5c486c6943f 0x17345c4841b076d 0x124c246846b0b8a 0x16fc16f80250b3a))) (w 0x2df60738392876f 0x2dae2df8b6b0b85 0x2c2558c0e91561 0x2ac65588b939436))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,149742021958992351863936548954799769665553),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948624),(18,516155),(19,16241320050),(20,599232499849341927386772070422),(23,9150688575523980214422),(24,972895731106586825),(33,9150634513636217192623),(34,4353954082181329248306),(36,72845898136035275971076235),(37,596749668299977667944559788171),(39,72846267097939447303913648),(40,138554706501746),(51,1080980472493310064),(64,9150666051479267508390),(89,10994736874783114616842),(90,133605495595214),(91,873790146729820294),(92,873792345753075846),(93,873796743799586950),(94,124804368777350),(95,122105197422654854925770786),(96,9150458859502760444038),(97,873793445264703622),(98,873797843311214726),(105,107214464712872),(107,38690238206454625577918489),(108,117655193960495),(109,1135044011469316210),(112,68915671629080378624761991),(118,819750800968704134),(119,6862670715767675543566),(120,1035927981128999046),(121,1035927981531652230),(122,11677450286),(131,4243233079294842822703),(133,921064870356481043704182112306),(134,14362820694),(136,2271889873848535090615370251567138),(140,102266259734699),(141,95669055742090),(142,102266125508746),(143,102266259726474),(146,977398780709626007),(154,138547122675728),(155,75264044963703209294151819),(159,6309281895559110901774),(173,74960116241692341310070841),(174,1135007166018068534),(177,4169446089253156413457),(184,16107577518),(185,126451555524672),(188,8892326058356624605360),(189,32341680539510592244146190),(195,4612167953620597694493),(200,837769598330101906),(201,1089971177462849682),(202,1089973376486105234),(205,1121529364296507506),(208,136905371951218),(212,83018966892607),(215,4280162589091381600311),(216,517946396499173398),(224,828762948696924295),(234,1089984917264023607),(239,12550373440),(240,932357286340444298),(243,32989308665898),(244,355820107844632593),(245,113809789468807),(246,32438948806682),(249,14429921343),(253,4612231017210325729309),(262,517962341498273856),(263,569519219118951960798557651078),(265,1103448435065348152),(268,124806650757288),(269,8412557571359201657000),(270,1135020364452454415),(272,4722659249834531618863),(277,2028466290842674116885172300431366),(278,9335174030109896622264),(283,122408203798455938494070850),(298,76473081513329574081519810),(299,132505044328583),(305,1035945575865450695),(306,963883583378350214),(307,69521204589668203077492890),(308,69521130771167260737863874),(309,4759656335618532106265),(310,7301964598591474088643648282755110),(311,4243215057748501389391),(316,1135044011537080521),(319,72846488539933673860284596),(322,69519876230419213707763783),(324,136903627784342),(325,12175328513094859710474),(327,14832746699),(328,13691871370),(329,138547123011649),(331,1121529912375042229),(335,132505983885488),(337,1085497817895248080),(338,69521389052606440527167682),(340,1139547609419407541),(341,495439944778072078),(342,495439944778039310),(343,495439394686681102),(345,132505110683697),(347,76171514199764862173143209),(354,4058765631409311236110),(360,1121528814205788361),(366,1121521666105114818),(368,1085492868750647490),(374,133055269994707),(375,117661972979858),(376,133055135768722),(377,133055269986450),(379,132506722099376),(383,69521389061617488005497026),(389,531473140380483654),(390,531473140380483606),(391,531473140380385302),(392,531472590289027094),(393,9150666051479267909830),(398,1026937277300465858),(403,118761216123083),(404,1121528813870399686),(414,50583642456138),(415,50583642456090),(416,50583642390554),(417,50033282596890),(422,76171218993304642736783536),(423,69517293321412793862840334),(424,752164363649351735),(425,463918595744325646),(427,4353895520541424082966),(432,4058747614811778531342),(433,133056142303399),(434,1982691),(436,623997044324460250020454170818),(437,126458199400534),(444,4243246590093725286470),(445,8929061902373466005673),(446,4058752127206894788655),(447,16108011631),(449,72846377854976078946623630),(451,133054732320879),(455,1089998668676251814),(459,69520134529876093897367686),(460,8597218666330316988586),(461,72846267160992591470190726),(469,1035947225669755014),(470,1080992019110232232),(471,1117020816129196200),(472,1117024664621220008),(475,544998782669422655),(476,316950432936937920507253448730),(477,4058770143806306869327),(478,4243246592293017018410),(483,562985691509096496),(487,138554573168812),(488,131957301805227),(489,138554371711148),(501,1044962122311327951),(511,9298249001915302977622),(513,136355683942519),(515,75264524556531677361733805),(518,138552290582606),(527,64685206127272410331078795),(528,1026919682631073959),(531,5132063720829625326867595944067266),(534,75264524642109967363121334),(535,1117027414004367540),(536,1135041812513849524),(537,1135043461982617780),(549,38690238458687544080433209),(577,873798944500670602),(581,596756015861705102674863128774),(584,8966158076145764524175),(586,119309226336310),(588,69520097636323618739052558),(589,70376663924798),(591,16913399937),(596,14351864145614343323654),(597,8486466158039661658246),(598,15089887040847405711394),(599,14315123789751604543522),(600,918844286824349742),(601,14794739135668052885538),(602,562999986703786013),(603,463901001410535438),(604,2711851),(605,1035908187906162790),(606,1094498969097773234),(607,9150368735829206351897),(608,8486321961477389803534),(609,1089951383434608754),(610,4612167953620799184925),(611,1080944184179867760),(613,127008761258150),(614,80273610948636),(616,1116972981198831736),(617,9298244508218461757648),(618,80273610948714),(621,1884387),(622,1035943925054292115),(626,544971292731129894),(630,133605160050835),(638,80273610948632),(654,136355079839911),(670,783706608773414958),(671,819735405792378934),(673,837749804301860922),(674,113813011087535),(675,16107815023),(677,927821796849270862),(679,963869287847886934),(680,80273610948698),(681,64080595611984007657504902),(682,517964540790104090),(684,3948067152569081397327),(685,8486326530506415587471),(687,576523981403512894),(688,1026919683100868776),(689,1135006073687965820),(697,35667554925223303713710150),(701,9187505488733436240066),(719,113811936952455),(722,1117010367815032890),(747,40213812391270004075166613182692786359),(803,11677868081),(804,12483674175),(805,131956832059503),(806,1026942225639678146),(807,113813011112078),(808,131956831797359),(809,576496490189807633),(810,34760565381070958293868591),(811,118761685377159),(812,968375087236817043),(813,1135041812513890484),(814,12215238719),(815,972895731307700371),(816,69520134534379144305860742),(817,76171477306276165937881288),(818,6161744005855139651682),(819,571986937804181850375137509436),(820,74962256293719262832951494),(821,972895730972352647),(822,972895730905047175),(823,68916778559838786648817806),(824,132505044336838),(825,33249260347934903160397866),(826,76171181649373509183799343),(827,131948912025659),(828,626470506145563414439608836290),(829,113811266068646),(830,102266795728959),(831,136354878636151),(832,136351656632426),(833,14564319433),(834,136354878374007),(835,73753441132045027646038194),(836,102266258858047),(837,118209782169742),(838,9298248979925070422062),(839,8412683685344585105555),(840,1135043461982617785),(841,34156212980577554080808998),(842,132506722082992),(843,69521204589669852747317382),(844,7158160958847051710598),(845,873795096478441611),(846,138554571751483),(847,576521231281930295),(848,4243233072696968011855),(849,136351656181817),(850,74962293209726508034818248),(851,1044962122311065775),(852,68308736531263476317208622),(853,963850593868234838),(854,819733752497750062),(855,9297816617319285096494),(856,1135039059975700538),(857,576496490458341424),(858,133055336538247),(859,1134987379708313724),(860,80273610948672),(861,1040449725382910154),(862,1139536064882999490),(863,78621121822766),(864,3800425643785434161174),(865,1117019165250478158),(866,116562258935872),(867,481935743771099215),(868,9150404786065225793584),(869,72544146400066922349977750),(870,1135043459901522039),(871,1117005969500332110),(872,1117010367546572857),(873,1040432131183337622),(874,80273946034240),(875,113811266068650),(876,1117010367815278650),(877,78624410157102),(878,7932924192900087103622),(879,102814740168794),(880,96217603424395),(881,102816082477195),(882,70376663924795),(883,7158178969948368552070),(884,100065155334207),(885,69823436044572409723961478),(886,113811198787734),(887,136355683164224),(888,133055269232704),(889,16913465473),(890,9187559531376926834827),(891,76171514204273961841918163),(892,126457662529600),(893,1117010363989803073),(894,698116772289273935),(895,1139543211708653646),(896,1139547611231748312),(897,16644964481),(898,9187528005075795230806),(899,1139543210836205744),(900,1035945575462789254),(901,131956831969391),(902,68723772203067),(903,1135041812513841332),(904,1040432130981970062),(905,1121523863249158325),(906,1089997560506671187),(907,138542827675707),(908,1035930175722233917),(909,1089973372055986237),(910,842269348726947979),(911,133046746112064),(912,842223163600879680),(913,13691871367),(914,138545579171901),(915,113261375512640),(916,15503745190),(917,8486326530506415587462),(918,102816149790859),(919,932347939015483531),(920,896275155826376783),(921,616566985757439349450776002744),(922,1035923583082487942),(923,76171477306276163790143656),(924,4722884455656503885871),(925,133056343752823),(926,16711983288),(927,102816686727315),(928,37783396506510983476994098),(929,16107552879),(930,563016481593032760),(931,134702591033512),(932,127007553347719),(933,562985691710423069),(934,118210855911559),(935,4722911482202070458393),(936,517946946456313882),(937,12483518599),(938,101716705263788),(939,9298280526019022127305),(940,8154037410059187527787),(941,562999986166915101),(942,138554371571884),(943,139102583701590),(944,9187577558973267247304),(945,33249407921889691792883726),(946,9298280542513307254996),(947,1089970077414260850),(948,16644513965),(949,6161744005855072501830),(950,136346555850807),(951,968380584526274698),(952,76171514199764864320585902),(953,8486331036855090684078),(954,563012083009683516),(955,563016481593065532),(956,936862532081139847),(957,481939042305957930),(958,102266461053066),(959,52896777140706607834316860),(960,616567288431683649476400103563),(961,40546362808845060489775204407403012247),(962,3947959051882494025745),(963,563008231900143663),(964,517972787932512298),(965,13825335360),(966,35667111987164711735386134),(967,16307978303),(968,8892357580805304344770),(969,968391031765778567),(970,10335928343),(971,133602945056915),(972,8523229028601801400458),(973,66524816007216),(974,96216797241383),(975,118761685901447),(976,13825335386),(977,517946396499173414),(978,1117027414004408500),(979,5571448169104933314598),(980,103915594293390),(981,96218677321870),(982,1026940026482163906),(983,13087727702),(984,1135039611141693582),(985,1085497268072218825),(986,9298276038911934242894),(987,132505916866767),(988,113809252540462),(989,1089984367172657233),(990,7969961796231957798986),(991,131953072807985),(992,131945757810735),(993,126456051982426),(994,8412683686993852907670),(995,13825335320),(996,1121528812863414441),(997,136354877857856),(998,118761685573767),(999,102266997989527),(1000,4722897966455654572094),(1001,837728358858350635),(1002,623994924534829826915877519416),(1003,118211393167510),(1004,4353954082181329248338),(1005,16711983286),(1006,126456051982442),(1007,1040449725315760270),(1008,1026942225639629000),(1009,114363102478511),(1010,1085485721589465289),(1011,1094477526070509718),(1012,5132066196709925222530982016852142),(1013,113812943978638),(1014,977399330868134008),(1015,131953543487656),(1016,1080990366620901488),(1017,1121515066753458342),(1018,1139547611097522381),(1019,100617260679225),(1020,75264561580636859834998966),(1021,6862999537922155364415),(1022,1135020361030049853),(1023,1117024664419229808),(1024,4908915117066986370022762450641069),(1025,75264192533107112520720444),(1026,1135007169977966695),(1027,9150620953899537244219),(1028,4612194984015260295197),(1029,8929264587446643253417),(1030,136354877857898),(1031,75264155630656302175609001),(1032,576496490391142429),(1033,136905573990569),(1034,544971293200973880),(1035,64878769872943),(1036,1121528813870252208),(1037,1040449725517127830),(1038,114363102093451),(1039,4612231017210325770269),(1040,576527280139722814),(1041,4243233078744013488178),(1042,69521130766659259036942470),(1043,9335174029561080512725),(1044,1085494518957400233),(1045,1035925232752582790),(1046,73148904457777767224107183),(1047,113809789468811),(1048,9187577559523492823249),(1049,131955691249870),(1050,8929061902373466046630),(1051,8486466158589753491595),(1052,68723839295536),(1053,118761685926023),(1054,114363102478471),(1055,4722911482202070376473),(1056,132505044336775),(1057,4611978786491718672409),(1058,69521204589670402503540930),(1059,75264635363109006095343816),(1060,136903963369680),(1061,12483674158),(1062,8929061901823307538601),(1063,8486331036855090659496),(1064,968382784086392978),(1065,136353267327054),(1066,15906570445),(1067,100615649910926),(1068,9335174027911947329752),(1069,116010826260627),(1070,1121523315976634537),(1071,1040455771153162409),(1072,1121523315976364201),(1073,70126220951341723301773506),(1074,1089998117309702279),(1075,1121530463808970968),(1076,571983612963129092403693600828),(1077,118209782366271),(1078,623997044361407791257462669479),(1079,626472924513770026206316077244),(1080,75264118741673954950840514),(1081,563014831989858366),(1082,113255201112090),(1083,35667370430758769427931215),(1084,16644055130),(1085,968369587530244159),(1086,1040450275608510671),(1087,1121528814205984976),(1088,4612217505313005887550),(1089,136347831435357),(1090,1040453024387563727),(1091,9187564044322335940742),(1092,1117024664621359281),(1093,133049296502877),(1094,576496490122706969),(1095,1139547610493460696),(1096,114363102494918),(1097,7969961822627082592394),(1098,127008090284167),(1099,626472924439892975719840121033),(1100,76473745672681269380055234),(1101,569517707998561919611023319186),(1102,136354878759031),(1103,12483739711),(1104,810743601982406719),(1105,72846488431799445993537592),(1106,576522879072960559),(1107,1121529914053157077),(1108,4722929492202801815581),(1109,76171514199764864455123152),(1110,8560329705972183711912),(1111,9187573055923462799573),(1112,616566985868164853188513087682),(1113,824254399454986286),(1114,133603012305043),(1115,7932973744041195815046),(1116,8486335539904828006570),(1117,517964540790104138),(1118,292188609947429304022713688143),(1119,134706416476306),(1120,4243233079294843084879),(1121,98967590600794),(1122,69521130771167260804972683),(1123,69521130771167260872106184),(1124,69521130771167260872081602),(1125,576523981604839483),(1126,1089989871509561545),(1127,1085495067505418427),(1128,7158129430352400441490),(1129,616566985868164851538708725954),(1130,1089989871509602502),(1131,73450730012249808406995078),(1132,75264192533101615365374007),(1133,133056410730662),(1134,6899906536318566621334),(1135,113261912383542),(1136,1139543210836074669),(1137,481935193277063238),(1138,1089998117913944265),(1139,1085494518957662409),(1140,1121523315976626377),(1141,132506990485703),(1142,132506990485680),(1143,1040450275608289415),(1144,16175112400),(1145,62263849169753455542665263),(1146,133055337078985),(1147,138554640228553),(1148,8929061901822569136274),(1149,1094477526137757862),(1150,1089998115900416135),(1151,65289927052778483911098447),(1152,8523422700980246069390),(1153,136905574121529),(1154,9335174030110903435477),(1155,9187505488733838868674),(1156,1121523315976560841),(1157,70126220951343373106135234),(1158,76171514204269013838307544),(1159,623997044361412295409798979800),(1160,9298280542513911234761),(1161,114363102224523),(1162,1139547610493149365),(1163,6494019569317285339151),(1164,842273746773524627),(1165,118207566995527),(1166,1135041812513849533),(1167,16912490586),(1168,1121528813870252205),(1169,117109666349102),(1170,136903627743435),(1171,4612231017210124443673),(1172,819750800968704143),(1173,972895731106373779),(1174,1094493471136735379),(1175,1135039612819472587),(1176,594267438519762566377617440797),(1177,968388282987151561),(1178,133606837706953),(1179,4243161012903638130713),(1180,1121530463137759433),(1181,1040455772629557383),(1182,1044962121035997319),(1183,133055471313042),(1184,1040450275608486035),(1185,1035927973007777808),(1186,75262421204317775162130482),(1187,100067437764751),(1188,1121530463137489065),(1189,517963990832963606),(1190,8966090515553747280019),(1191,4464630027627910078486),(1192,136351656190009),(1193,1044962122311000233),(1194,8412683685340961161351),(1195,1135039612752101545),(1196,8892371093253386789040),(1197,837766299459616934),(1198,927841586246377526),(1199,562985691509022737),(1200,1085463729074946190),(1201,968373985577353270),(1202,119311374639250),(1203,837765749099577482),(1204,131953610055734),(1205,8486322025257252274310),(1206,114363102445743),(1207,139100435202102),(1208,1117012018962473160),(1209,69521167655635012883234963),(1210,842273196279382070),(1211,616567288468577156318134649026),(1212,1040428282691272873),(1213,576525631073271855),(1214,76472970801336635897733314),(1215,1089941486219149374),(1216,1040455773166362759),(1217,6161707950666083065870),(1218,1022377595733884970),(1219,1103514961828012178),(1220,8596714223584733315110),(1221,4058765635257266298927),(1222,9150670557827942441133),(1223,74962329571726120031469630),(1224,136355683680375),(1225,136353267253359),(1226,138552290541679),(1227,1085463729074946187),(1228,1089989321216409735),(1229,873796744135131270),(1230,532372856547274895651708911754),(1231,932353986262057098),(1232,35667554925223303646330918),(1233,837765749099683982),(1234,1026938926433427591),(1235,8486470663288824971407),(1236,576525631073411134),(1237,563012080190840849),(1238,1040432681274695830),(1239,6161743979463571816470),(1240,7158124910807975280774),(1241,13893132463),(1242,563016481593212990),(1243,7933036814229268979851),(1244,8412526042313250930856),(1245,563016481794539582),(1246,8523413684433464967302),(1247,8892375604000108069040),(1248,7637789816663504404615),(1249,118207634554904),(1250,1040455773166624934),(1251,69823804979453883109982342),(1252,599232499111764944048062873734),(1253,963870387493060671),(1254,563014832191529022),(1255,125908511481958),(1256,936862535705018507),(1257,35667554925223303713710118),(1258,15369633904),(1259,576523981604708414),(1260,563014832191529019),(1261,14765719633),(1262,1121530462130905270),(1263,576523981403512891),(1264,127008760782983),(1265,972895729025728659),(1266,100615448510550),(1267,117659959222411),(1268,824243403734728790),(1269,6715177828521987211318),(1270,873799495061913738),(1271,69517588577404914498134038),(1272,1121528813870399654),(1273,72846267097939447437975686),(1274,837768498281513018),(1275,4722929494949835956253),(1276,824254950485975175),(1277,9297996782743446888502),(1278,56524034363530048621887623),(1279,31133197554356369247174719),(1280,576942627560785165049297748106),(1281,532370740964006571797088714887),(1282,56826413423925238221193362),(1283,1049465171377447046),(1284,581012736281559062),(1285,100065357193279),(1286,391858252256108566),(1287,98967590600768),(1288,6899893027719043416128),(1289,131955691233486),(1290,96217066496064),(1291,1135039612819210412),(1292,58829174300736),(1293,842269348727054478),(1294,1080984871345234126),(1295,8855364957381929205807),(1296,138552827453526),(1297,1035941725024346255),(1298,102814740168768),(1299,1121530463808970936),(1300,103916131229846),(1301,117655462371392),(1302,8523413693231168536710),(1303,1035945575864393792),(1304,101716571013289),(1305,4612194984015260254237),(1306,932346290217803914),(1307,32342566113845914739662862),(1308,121510397894802),(1309,69521130766646064897409158),(1310,118209245298823),(1311,75264155684704447117074579),(1312,138550679969846),(1313,56826413423925238221193367),(1314,453139858034552657618440110166),(1315,16711983319),(1316,16912490520),(1317,7158165463547801387146),(1318,968374534997622918),(1319,133055337062601),(1320,56523739179596072250032191),(1321,614073270333270578028574375990),(1322,126456051843135),(1323,9187577545776107536564),(1324,4612194984015327404061),(1325,824256600088952967),(1326,968374537145409671),(1327,12214329372),(1328,73147945028910507017592978),(1329,4058770143805837008938),(1330,12214550591),(1331,138550679928895),(1332,16913244361),(1333,1040455770549117063),(1334,1044962120163614886),(1335,96768768532615),(1336,623997044361407791257462661287),(1337,6789226075725338370219),(1338,102266997956777),(1339,1121528814205984944),(1340,8892357585203820658882),(1341,109413756493959),(1342,35667554911710304935796786),(1343,599232500218713724553526886600),(1344,1117024664621359272),(1345,131957033476281),(1346,32342566113845914806902847),(1347,1121523315976298665),(1348,138553901195366),(1349,1117024664621293736),(1350,9150242661980829327447),(1351,1134975281925840971),(1352,7158165463545855164550),(1353,4908912641489139218137072927146134),(1354,1094477526137757831),(1355,1103483076057931942),(1356,6752183951195412414550),(1357,576949579437753854169768378502),(1358,70428415467721786926940354),(1359,96768768655499),(1360,9335151511561802580140),(1361,128104850071694),(1362,7158160955548516860042),(1363,968376736503939206),(1364,644075225155715142),(1365,292188609947429303471884066854),(1366,463924642387058726),(1367,3948013104425213616154),(1368,8523238031401466052671),(1369,4464630029828476837910),(1370,6457112607209724887118),(1371,117659958689855),(1372,517963990832963654),(1373,581012736281559110),(1374,75264524642109967430238414),(1375,409875400350056474),(1376,414381199336292426),(1377,5276264236777292029994),(1378,16913309825),(1379,62126769504303),(1380,16913031297),(1381,1121529362552316105),(1382,113812742463626),(1383,4353949565386219896854),(1384,4353827965996116664345),(1385,73146875099735434166681735),(1386,4464643538427194843158),(1387,532376786146502467953674535046),(1388,1049448126799470726),(1389,128106460790951),(1390,1067455378080784550),(1391,130305752514731),(1392,101167351849095),(1393,8966158076143683952815),(1394,9298262511619103187123),(1395,69521167655635010467184703),(1396,599232499111769452597506064552),(1397,16175112368),(1398,9298194954321929101383),(1399,517963990765748250),(1400,73148498557346151113310342),(1401,6936818046012461760659),(1402,936862533691826311),(1403,75264635363083714307678375),(1404,1121523862846480534),(1405,8965941874773059559488),(1406,4624869764775942602002249773301894),(1407,1116991675178483832),(1408,4612231017210057261081),(1409,4612167953620799184960),(1410,1040432681274720431),(1411,69823878640316744065187990),(1412,9298280542513306992820),(1413,1040449723772100783),(1414,1121521114201645228),(1415,76472970801336635964907714),(1416,4612231017210392879133),(1417,98967590600810),(1418,1026919682631098536),(1419,927840490828922958),(1420,8486430115490425069607),(1421,32989308600346),(1422,15435948079),(1423,481917598943272974),(1424,75264524642109965081100456),(1425,569508637365048019613859307578),(1426,626472924403071553963424415938),(1427,4243215040154167599151),(1428,1089984367172116495),(1429,133056343490679),(1430,896281202939060246),(1431,680108420758126662),(1432,1035926881885814886),(1433,4169459600052776476686),(1434,126450682781723),(1435,5030639288877022623496438497558675),(1436,7158165463547801428106),(1437,4058765625361997234190),(1438,133055269232695),(1439,16711983320),(1440,4612231018861271253048),(1441,16106528815),(1442,1134965384173518896),(1443,58639802162356030840946826),(1444,13825335343),(1445,563016481592836156),(1446,7158178974896976429231),(1447,1121528813870096557),(1448,463918595677093951),(1449,6863017558368784269427),(1450,1040455772629491847),(1451,74962256293718159898493070),(1452,932341891634380939),(1453,8523413693231168536719),(1454,7896048721899419648086),(1455,97315168198715),(1456,797205857883873336),(1457,576496490391207965),(1458,68723839295544),(1459,76171514199765414411894955),(1460,8892294512816187367510),(1461,8486430078657389658175),(1462,132505648357469),(1463,113811198754843),(1464,8486434619096563007630),(1465,563016478237351991),(1466,117660227911766),(1467,75264598474125008059375810),(1468,932341341542989959),(1469,932353986262294667),(1470,1040455772025577647),(1471,508942496181977136),(1472,8412706208291061620930),(1473,2914864813214439653390),(1474,563012080190840879),(1475,101713214709819),(1476,68725718605888),(1477,131948845293658),(1478,126456924520550),(1479,626472924366146514227314466984),(1480,103916131229862),(1481,842269348727013518),(1482,9187527987483609186358),(1483,126457662529583),(1485,9298262516566905512115),(1486,126458199982199),(1487,100059920670736),(1488,11677458456),(1489,70126220951324129169359015),(1490,131955220668463),(1491,113253993013263),(1492,62263738282114082832506918),(1494,133055269232668),(1496,3712052378169726105797230275715086),(1497,136351656632348),(1498,1121528813870317752),(1499,15571148995),(1502,1117025762320244814),(1504,623997043402050974995499638963),(1506,9150512902143969075257),(1507,1080962878159519856),(1508,1135039612819316912),(1509,9187573055923462537397),(1512,1026919682966642856),(1513,126456051982451),(1514,1116994970222714923),(1515,136351656632410),(1516,1080966172666880043),(1517,1135043457754038391),(1518,126451824091242),(1519,1116994974384054330),(1520,1085497266461581488),(1521,1117024661198004336),(1522,126456051982360),(1523,9150548929847785488503),(1524,1135033564296872055),(1525,1117024663345487984),(1526,69521167673662056447795350),(1527,644073574545883183),(1528,1117019163908300858),(1530,136355684073591),(1533,74962330121229603585056975),(1534,4058693567217867997198),(1535,1117024656970113136),(1536,1080990362393010288),(1537,1090003066655006832),(1538,1089997567486255182),(1540,1040450275608486038),(1541,481918149437284378),(1542,8412692695292820635790),(1543,69823878775441777262977166),(1545,119310837670039),(1546,1040455771018895529),(1548,126458199466090),(1549,1080990368768385136),(1550,8523269561548874596490),(1551,8523422700980246069387),(1555,481935743771074586),(1556,1067478468093370536),(1557,136353804115984),(1558,102262970753082),(1560,117655865213017),(1561,7158178974346951868550),(1562,74962256293718160435437736),(1563,1040432681274704047),(1564,133056342933615),(1565,138553901154415),(1566,8597020504648110669993),(1568,126456320352314),(1569,15435948122),(1570,1090003065380651154),(1571,968376736504209471),(1572,15436726383),(1573,3947959048583220944913),(1574,2914864813214439653393),(1575,968376736571383955),(1576,68915671633582329186009230),(1577,1085468127255666827),(1578,1094492919300546707),(1579,102816619479187),(1580,73450729886136376067539078),(1581,69521167570066619963170950),(1583,8929174493463661822102),(1585,932341339932147846),(1586,102814740168732),(1587,1080966725309087856),(1588,968376736504135827),(1589,968374536943911051),(1590,932345739924947091),(1591,1116995522328051832),(1593,15435948096),(1594,1035908187906162799),(1595,7932924195099109867584),(1596,9150670554527931424966),(1597,5132063720829625326864846963671234),(1598,76473487377727441545355410),(1599,1085468127255675049),(1600,8486033762441816064064),(1601,873798944769106058),(1602,13825335399),(1603,8486466158036507517062),(1604,113812742193290),(1605,62568663475111244061556871),(1606,512563700298420889114995933319),(1608,936862535571259531),(1611,594267438040160716415503294478),(1617,73450656225275166661820566),(1619,13960339651),(1621,14497276099),(1624,16980295766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ea5ccc25f1599 0x171455880611606 0x942ce846b0b9a 0x267a558c5bf0352) (w 0x2eae50d8b038042 0x2dac3768061144a 0x942ce86e31562 0x2ac62df82df0352)) (q (w 0x2d440fc8c8b0b75 0x6a40588a250146 0x19742e180250b3a 0x27fc36a4b519562) (w 0x170c5a8855b0312 0xb7c0d480250b3a 0x27fe558865d0b7e 0x287c47b82650651))) (q (q (w 0x125c153828708d6 0x15a42e289e10612 0x2d46012859d0b7e 0x1f25b5c2d31241) (w 0x7f25d7c2ed0106 0x2d0c3ba81ff027e 0x2e244508b6b0b8e 0x71406a85cd03b2)) (q (w 0x62448c846b10c2 0x28945a885bb0daa 0x6a424b804d13c2 0xd942e285690b7e) (w 0x172c012859d13fe 0xff4558865d076e 0x28944328874827f 0x27fc09f80b10136)))) (q (q (q (w 0xff416f8ab10cba 0x16fc0d480250b3a 0x4fc23685c8827f 0x171209fc0250b3a) (w 0x1b1a0d4c3450d8e 0x280c0e343b7868a 0x7cc4b6865d13ff 0x97612e80930142)) (q (w 0x16ec12e87930d89 0x942ce8a250126 0x21d212ec13f0b7a 0xa9c04d832305b6) (w 0x16f4512809304ba 0x976012859d027e 0x1e4e04980a113fd 0x97401080931725))) (q (q (w 0x28943c9865d0156 0x167409f85bd03e6 0xd6402440ab804a 0x287c3de83550f5a) (w 0x15a424b85b9050e 0x17345c48b07006e 0x2543c78af108d6 0xa9c6238ae100c6)) (q (w 0x1a2c0f98c4f18ee 0x16f42df80ab0b82 0x1714012859d027e 0x24c04686b88093) (w 0x1c8212ec13f0b7a 0x16fc05886e9050e 0x167402480ab0b8a 0xd6a1aac2db004a))))) (q (q (q (q (w 0x3c417d838907e2 0x1eac1b282f102ea 0x11b40a987a902ae 0xc5418c811703fa) (w 0x24c04680ad04ba 0x4fc2de80ab06aa 0x942ce80490cba 0xd563bb85ca862b)) (q (w 0x3c45c481a7144e 0x17242e6821102ea 0x54c3d481570f56 0x7f4236846b03fe) (w 0x24c056825d022e 0x16f405585bf03e6 0x1674024865d027e 0x9341624211804a))) (q (q (w 0x2c4191804d0dd2 0x125c2e283150422 0x12409f85bd0156 0x11ac3ea42118b7e) (w 0xccc0c785cb0d46 0x2c418f8a0b064a 0x16f40558493091a 0x124012859d027e)) (q (w 0x1a8c0d9418f8422 0x3c40668175144e 0x1eac4c3819301aa 0x124c236815302ae) (w 0x2140bb858503e6 0x45c056808d0126 0x4fc2de82110ede 0x1974012859d0b72)))) (q (q (q (w 0x63e0c7813f8092 0x1ec505813f0161 0x2ac0248211031e 0x2ae1a385548093) (w 0x281a09fc2870685 0x63e33780b1003e 0x2b40e3826b1481 0xc9404d818f1446)) (q (w 0xa7443f8a49066e 0xb5449783a908ba 0x247c16f8ac905ba 0x36c1998a21158a) (w 0xb7c1a186f3093e 0x288406d8283123e 0x63e24f86f30666 0x5bc23080c90cb5))) (q (q (w 0xe745b588190eaa 0xff40c782690fc6 0xb5419c833301b6 0x2b143798ac905ba) (w 0xb7c55d418f893e 0x288419280db123e 0x2bb424f86f30666 0x1bcc0c783331442)) (q (w 0x36c1fe8ac912ee 0x63c3798333093e 0x117444389ec831f 0xafc497828d00ba) (w 0x64e16a896d0ce2 0x16140c988b1145d 0xc2c4a5824d0112 0x2b2416e8325090e)))))) (q (q (q (q (q (w 0x63c2508a49158a 0x288416f83fd06ca 0x1bcc24f80db0666 0x24343db418f923e) (w 0x1bcc06d83fd158a 0x22ea0d9c49f031e 0xe9c134891f0506 0x1edc1a2890f0366)) (q (w 0xff45628ac905a6 0x63c379849f01b6 0x26c0f641b39442 0x97614985c48423) (w 0x288426983951182 0x243c54481b3081a 0x36c1fe8ac506b6 0xa4e379849f031e))) (q (q (w 0x138a162c14301e9 0x1c57e4135826a 0x238c48f430b801a 0xe7445e8a88862b) (w 0x36c2448487072a 0x6cc2068a210de6 0x1032250c25d093e 0xa4c16181b3062a)) (q (w 0x218c544431584ba 0xd942508315049e 0xff4564829305ae 0x2884379849f01b6) (w 0x2da0d9c1b3081a 0x245c3e6846f022e 0x13410e80f502aa 0x4d406d83fd091a)))) (q (q (q (w 0xfc417382d3081a 0x2b2417082fd08be 0x63c37981b3158a 0x122414382ab093e) (w 0x21c448f840d0586 0xb4c06d83fd1222 0x1bcc0d98ac9093e 0x2c9c07a4135831e)) (q (w 0x4d609a825c843b 0x1bdc18f80950ff1 0x6cc06d83fd026a 0x2b2417086f3031e) (w 0x3d209ac49f158a 0x7741be80c5136e 0x12242eb808d1482 0xea41ca8a89091a))) (q (q (w 0x122c126866b121a 0x2b14564890f05fe 0x127c06d83fd1222 0xc1423182fb063e) (w 0x1bcc0d9813506b6 0x1843aa425d831e 0x5ba149c1dd019a 0x118c21880cd00c2)) (q (w 0xc542eb8292862b 0xd341258925057a 0x2b2448782ff04ba 0x4d41ad890d0752) (w 0xff40d98911158a 0x127c379818f01b6 0x1edc4788b0e81b7 0x4d665580db05a6))))) (q (q (q (q (w 0x1edc2348a4f0d79 0x129c35c418f967e 0xafc15c8037098e 0xc6c19080750cd6) (w 0x32ac3818b3f063a 0x2cfc18e835b12fa 0x32ac06d81350e06 0x27740668aa08367)) (q (w 0xd943c1825d83ba 0x118c43e82e51026 0x36c4138c090852 0x4d60d981350e06) (w 0x4d20d9c46b01b5 0x11a446d42938666 0x1e9424242b98296 0x5bc23480cd11c2))) (q (q (w 0xfcc1d082b9062b 0x96c60783c907ee 0x329c21386bd0496 0xb4c196833111e2) (w 0x36c09a82930e06 0x16d4252859c826b 0x23ac3d98c788527 0xb4c4788ca70d7a)) (q (w 0xae606d87030f6e 0xdf62e484a50c81 0x36c3db847f0571 0x129c03342b98e06) (w 0x10a422f440d8d8a 0x244c235811c8863 0x127e09380db0917 0x3fc23384290819)))) (q (q (q (w 0xb3c16581491546 0x127c169817102ea 0xae415380db024e 0x204c0948b1488cf) (w 0xf442428463033e 0x103412484290692 0xa9c06d82cf0596 0xf2c0948484893f)) (q (w 0xae4169849e8943 0xe9c1488268893f 0xfe465389130792 0x1722269c81907ee) (w 0xae2337c63b094e 0xb7c30846c588be 0x1ba651584a70c06 0x121c31987d90c55))) (q (q (w 0x1bcc2538c808de7 0x19bc36284190dd2 0xa4441e8a070e02 0xd2c24389131122) (w 0x119c24f84d306b6 0x119e06d81350572 0x95665382551121 0xd6c1a58467167e)) (q (w 0x119e15c80db093e 0x232224fc2d311e1 0x20641fc83c9074e 0x1212269cca707ee) (w 0xe741f78459054a 0xa962698ca7074e 0x1af416883a710b1 0xb4c653849f0f6e))))))) (q (q (q (q (q (q (w 0xa42168c0db0572 0x11f42314327864e 0x1b1606d82b906b6 0x1bce5e384a7141d) (w 0x25b4390c78d01e9 0x117c1d182770c56 0x76428a85950112 0xae424684870856)) (q (w 0x4d430186c50396 0x129c1a4834b00ce 0x1dbe16880db06b6 0x93433786e90621) (w 0xa0614087010112 0x40c08285950a2a 0x19c3b78bc703b6 0x4d424384a70c06))) (q (q (w 0xd6c1a583490572 0x1dbe36280db05a2 0x40c08282810a09 0x16f436282b9090e) (w 0x36c2dc86bd026a 0x40e168835b0b82 0x121c2e188b90e41 0x1b140e58467091a)) (q (w 0x141404489390b0a 0x40c37981750856 0x4d42de82b90b0a 0x170406d85b90d7a) (w 0x40e168835b0ede 0x40c0ec81db141d 0x40e36282b90ede 0xa0622f82771121)))) (q (q (q (w 0x11f406d835b0696 0x40c06785b90d7a 0x40e15c80db06b6 0x129c03382810571) (w 0xd6c1a4834b0206 0xd6c23e82d101b6 0x1b5c3df410381b6 0x80410f828182b2)) (q (w 0x118c0e5846b0b62 0xae42148467091a 0xb3c165840d01b6 0x129c29a82a70206) (w 0x974231421f85a2 0x97606d84291026 0x2c2233c28315dd 0x39c07a864717de))) (q (q (w 0x260a362c48d18be 0x1c8602680f50c8e 0xbcc03c80750d89 0x1c8405846c5826a) (w 0x1bc03681c90dda 0x1b14183807f00d6 0x11ac2ce825d03b2 0x123424484690b8a)) (q (w 0x209c23185c70692 0xae406d8429043e 0xb2c15382cf081a 0x1c0a035c2d10206) (w 0x12942e2406d8672 0x1294507406f8c6e 0x1a0c035410395fe 0x134425286b8843f))))) (q (q (q (q (w 0xae655c85c884bb 0xae42528ab90c81 0x93443c806b064a 0x11ac09a810d0ce2) (w 0x92a15cc0db08d2 0xcdc65382690fea 0x11a406d42d185a6 0x87c24f82d08673)) (q (w 0xae406d813500d6 0xb46165840c8573 0x16e4125440d854e 0x127e03384a70b82) (w 0x191c2e2846b01dd 0xaf402687e301ea 0x36c206848d094e 0x87c381806b066e))) (q (q (w 0x2c7c2d840ef8572 0x3d43df863308d6 0x171c15e804d0fc6 0x1c0c19b840d01de) (w 0x1ac06d848d0572 0x262c2ce40ef843e 0x11a4337835f08d6 0x3bc14180db0912)) (q (w 0xf243f484d28573 0x1ac09a80db059a 0x8c415c82dd081b 0x3bc2e087e10b86) (w 0xae609c821f00d6 0x1b1663d82d3118d 0x36c15c87218e06 0x3bc118821f026a)))) (q (q (q (w 0x7c5b742b98b82 0x1dbe4b683ab157e 0x11a4337878385be 0x8c414180db0af6) (w 0x3bc2df81350b7a 0x171415c80f500d6 0x6823c6c48d0b82 0x16f414182d30f06)) (q (w 0x1ac07785bf026a 0x12342e282b901ea 0x36c2e087210f1a 0x3bc118821f026a) (w 0x1c0c31286c48573 0x8c410f813501b6 0x1b1615c84a501de 0x3bc65882830f05))) (q (q (w 0x1c8609a80db00d6 0x1c8435f8a0112d9 0x4e4235845d0efa 0x684269840d07e6) (w 0x1f8409a88c5054e 0xb7414e80db043e 0x3bc11886c500d6 0x1afe2358bd8881b)) (q (w 0x1dbc31980f50782 0x18cc33782df06be 0x103430186110c56 0x36c246848908d2) (w 0x129c0778283026a 0x129c4ea806b0572 0xb4c16842b98572 0xa9c19b82b905a3)))))) (q (q (q (q (q (w 0xae6362821f00d6 0x27c29c84a50a49 0xa4c16f8abf081b 0xdf20d9c1b3021a) (w 0x6ce43c81b308d2 0x1ac09a80db066e 0xfda362c0ef0506 0xfcc1d080db062a)) (q (w 0x6cc06d43158e06 0x6ce0778283026a 0x1c862d884a70b39 0x1dbe29a84a70a49) (w 0x1df616f809f157d 0x1e0e2df84a70c21 0x1c843c1877d0edd 0x1ac16e87f50cde))) (q (q (w 0xae407782310506 0x11ac08684690366 0x1bca035c13501b6 0x34406580cf11e2) (w 0xa9c168406b80d6 0x1ae03586c5043e 0x3be28a84a70a09 0x4d62de84a70c05)) (q (w 0xeea0d9c6fb0b79 0x1ba10fc35f0912 0x214a15cc5dd05ba 0xb4603585cf05ba) (w 0xb720cdc19b06f9 0x170c252862f0bb2 0x3c009825c8777 0x9bc0d9425d8012)))) (q (q (q (w 0x1bce1ce8bb68d8b 0x1bee28280890b09 0x11ac149840d0685 0xa1c19c819b05be) (w 0xb440d982b910f2 0x924122832d066e 0x4e418a41b381b6 0x68c54b42b986b2)) (q (w 0xc560738b91090a 0x1d42351c9510d45 0x14e42cc877d8402 0x1064229478d894a) (w 0x121c3a881ff090a 0xc9406d85cb0b0a 0xa4c3c686a30526 0xc541ac83f3072a))) (q (q (w 0xae407a816b0206 0x12341fb83f30202 0x40e1ac80db08d6 0x92c3d6827d1215) (w 0xf2420681028573 0x6cc03582b90696 0xa4c1ac88f104ba 0x40e06d887908d6)) (q (w 0x8fc19886c50775 0xd9443c8103084e 0xd6419280db11e2 0x1ac429819b0366) (w 0x12942c2410384ba 0x9bc5c641b38b32 0x242e986f30baa 0x66c19282d105ba))))) (q (q (q (q (w 0xd0a12ec1030666 0x16b438a8287166a 0x1ac2f6860d0c52 0x9bc2b9860e8573) (w 0xb462448487049e 0x162218ac6651721 0xb7c1af831504d6 0xb442f485ef0a12)) (q (w 0x9ae0358489090e 0x9ac58b826f1185 0x115c24288e10572 0xfdc1f983950202) (w 0x97455e834b0792 0x11ac478810d06ca 0x36c0cd81030666 0x40e1ac832500d6))) (q (q (w 0x40a0cdc15f09ed 0x117435341038672 0x9763158595135a 0x2822135c4a70c55) (w 0xce433782df064a 0x40c3818333026a 0x9ae13585c28573 0x129c37d86cb1215)) (q (w 0x224137825d04d6 0x19bc1b282b9010a 0x4d4192806b0672 0x127c11d80ef0666) (w 0x40c0368703066e 0x122447985c680db 0x1b407a828700d6 0x2e0a077c103091a)))) (q (q (q (w 0x14c0818b43091a 0x3bc25384f30d7e 0x123403680f501b6 0x1b608187830206) (w 0x1ac2dd84a70be1 0x1b4253863281df 0x171212ec10301de 0x97408180ef00da)) (q (w 0x12342448ba880db 0x238c2e2410380d6 0x93416185bf04bb 0xd6c0358a1311aa) (w 0x9be06d846900da 0x138c12682c904b9 0x36c1a480b511aa 0x16fc2e3806d00d6))) (q (q (w 0x11ac47e426f84de 0x98e139826504c6 0x39c07a86470205 0x40e24688db01aa) (w 0xb2413585590b89 0x9bc09a85c709c6 0x98c08142658b7e 0x1b403580db06b6)) (q (w 0xb7c2e283b70b8e 0x40e2df81350cde 0x6a62df82df0351 0x106423581af0e41) (w 0x16fc06d866f0b0a 0x6bc4ee8484835f 0x36c13281030352 0x9bc09a870300da)))))))) (q (q (q (q (q (q (q (w 0x11ec22f41038cde 0xd6c16c83a3026b 0x2154381806b01b6 0x120449c41a980da) (w 0x1b406d81a90d7a 0x6a62dc85c10e06 0x40c0d48a2f04b9 0xb2413785bf00d6)) (q (w 0x36c23485c709c6 0x129c14386328207 0x19ba0d4c7830206 0x6be06d846915de) (w 0x6ba12ec0530555 0x1c820d4c7830352 0x1dbc0d4809f08d6 0x18ca0d4c78301b6))) (q (q (w 0x1b41ad82c311c6 0x6be08184a70f06 0x6bc126846911a9 0x36c0d486031426) (w 0xd6c08184a700d6 0x1b1c31941a980da 0x40c2538783068a 0x6a419c866f0dd2)) (q (w 0x6bc05a8896835f 0x187c0d486bd0692 0x1c0c08184a70bbe 0x40e036806b01b6) (w 0x174a0d4c48104fd 0x2a7422f41af9956 0x11f453c426390ce 0x36c59f82630852)))) (q (q (q (w 0x6c2132c06d00d6 0x9940d982930d46 0x43418f8085012a 0x1b406d846b035e) (w 0x6ce16f82db0206 0xb8453c84590351 0x10ac0368b3f045a 0x8b452b80db0852)) (q (w 0xdf20d4c06d01b6 0x40c0d981a10672 0x17e445e860e8367 0x117c131860d072a) (w 0x2cfc53c8429120a 0x1af41d3888e84c7 0x121c59f826304cb 0x36c036806b0912))) (q (q (w 0xb6c0d988790342 0x6ce0d985d50206 0x219a131ca7f05d9 0x1b1c2ea426b88f6) (w 0xd6c1a286bd0bba 0x9be1b883a707da 0xd0c59a846b0b59 0x9ac1e1821f050e)) (q (w 0x1b408181b30342 0x216453c421f81b6 0xdc42ea81b304de 0x87c06d806d0206) (w 0x40c0d9826f0862 0x2c9210fc0db00da 0x9bc1b8821f0bba 0x36c03681030366))))) (q (q (q (q (w 0x17542ac85dc843f 0xdcc53c85d9035e 0x10c41ad82c308be 0x36c036810308fa) (w 0xb82135c06d08be 0x2edc137c87f06e6 0x36c218826b10ce 0x9ae10f810300da)) (q (w 0x93c1bc835f0bb9 0x116411685d9035e 0x177213fc39d072a 0x17640d7824f0ae6) (w 0x1fc17983068573 0x121c45e407f9136 0x245c1a742d18912 0x122416884ef0c1a))) (q (q (w 0x245c1a942d1891a 0x434168862909e2 0x82c250807f0cbe 0xfc4235819f0352) (w 0xd6c53c84850586 0x121c23182b90d7a 0xe541fe806b091a 0x9fc1ce83a706de)) (q (w 0x40c0d0821f04d6 0x40e24480db00da 0x1bc43c840d027d 0x6cc081846b0526) (w 0x2edc431406f81b6 0x217209fc39d0207 0x6a61d4870106ca 0x9ba0d9c19f0459)))) (q (q (q (w 0x21ba105c867120a 0x6ce215835b0366 0x17b42c483990439 0x1cac03b80b0843b) (w 0x22c005800500c6 0x87c3328150843f 0x12840e5821d00fe 0x11ac58b822d0b46)) (q (w 0x10c41ca83a907e2 0xff42468489090e 0xd7c1ad82d70366 0x24142f684290bde) (w 0x36c2f585cf14f2 0x1ac42981a100da 0x173c132806f01de 0x214c06d85eb00da))) (q (q (w 0x1ae03780ef00d6 0x139c0b586530ad9 0x16ec58b83cb14ee 0x219c21581a900d6) (w 0x154a036cbb50396 0x3400383c91212 0x248443f82190022 0xdcc215806d0f22)) (q (w 0x24141ce8bb70352 0x228424d406d90ce 0x1fe09a83f280df 0x1d9c21e89b900dd) (w 0x1c5988c7508d2 0xf2c1f78011001a 0x1fc1d488f100d6 0x126c23587fa80df)))))) (q (q (q (q (q (w 0x31d42348767087a 0x4400680071662 0x1fc1d488f100d6 0x10a40ee846281b7) (w 0x2314146868b0496 0x30c02b881d057a 0x1fc1d383a901b6 0x24ac15240ef91e2)) (q (w 0x11a4235883509ba 0x126209ac3f71056 0x1ac24d41a18982 0x3d458e8b2b0367) (w 0x1fc07781350cba 0x36c470846902d6 0x126a077c06f07ee 0x197409ac0f5163a))) (q (q (w 0x1cec1fb816b00d6 0x36c23480ef0cd6 0xa943b9421d80de 0xfdc335816b11c2) (w 0x87c2358194843f 0x11a40778005043a 0x1be03f806f01b6 0xa9206dc81d105d)) (q (w 0x10ac231819f031e 0x169a037c07f00de 0x1ba03fc5b31176 0x3d2037cca700da) (w 0x2c740d940ef8cba 0x1404888f8831f 0x1be169806e843b 0x168c62488cb0be5)))) (q (q (q (w 0x1ac2f6846b08d2 0x126a036c06d00de 0x9cc1c4421f8886 0x2f142dd422d90c6) (w 0xa2c25c80b284cb 0x9ae03589d68167 0x4960e3812508c9 0x1c4a137c05f1755)) (q (w 0xe0422f4273833e 0x162c2368b3c84ff 0x1d1c232428b96ea 0xa2c24d429388be) (w 0xa2c55b849a854b 0xa964e582a48573 0x2de2168c3d50935 0xa2c16842ed81d2))) (q (q (w 0xc1e3008ab700d6 0x5541fc82b50719 0x153c5b483a101be 0xce61f7838a862b) (w 0x1af41a4839f137d 0x3de07b81108687 0x2d72088c36b0935 0x285c0a381fd0146)) (q (w 0xd3e06682730332 0x206408982b502a5 0xe741c48b69062a 0x242c1a783158c0e) (w 0x842e9846110ce 0x181c1ce838b0712 0x244418a88d2869f 0x181c2e9845b0346))))) (q (q (q (q (w 0x24bc4a382bc862b 0xc040668791142e 0xc545da890b0cb6 0x17f42e98b75069e) (w 0x181c1ce838b0ebe 0x16f218ac3070c06 0x162c1a7c1590f36 0xa2c368844e86d7)) (q (w 0xde6304849d0892 0xfe41c482b50459 0x174c0a98379072a 0x162c1a783070c06) (w 0x55428e8acc869f 0x45c224837980c2 0x44c1838603142e 0xf7c15c430796ea))) (q (q (w 0xd3c1b583070bce 0xc5424e83ff0c02 0x9b215cc75f0c12 0x2adc08841ad835a) (w 0xd9415c828b00d6 0x289c32d8bb48223 0xa2e0e9881484db 0x15bc06c81110549)) (q (w 0x251c15f40d98222 0xa9604d83408223 0x36215cc3e10935 0x3665ba846d00d6) (w 0xc1e23c83b50681 0x21d218ac3e50935 0x5a4408434f8e3e 0xdf6408858286d7)))) (q (q (q (w 0x1e221c0c347184d 0x309c2c9438d850e 0xe860728c66873f 0x300c31f837f10e5) (w 0x17c451b8610876b 0x2c43768603009a 0x11b431983b5188e 0x39c31585c70742)) (q (w 0xed60e383a188d6 0x544518812d178d 0x16c62843b7833e 0x187c1da817f0742) (w 0xed63718189098e 0x7221ddc9e10e21 0x131a1d0c3a1076a 0xe8404580910e5a))) (q (q (w 0x2a7a1dacbc701fe 0x22c1d043ed82ea 0x45c01981fc87ff 0x177c00b83ff018a) (w 0xce0cf83a10376 0x55a062c0c907d9 0xed401980c50906 0xce1d081bd0bbe)) (q (w 0x31441db80af03f9 0xe840dd81bd0c3e 0xce0198113019a 0x55c0df8c6703f9) (w 0x131c02a83a113f2 0xe844fc803315e6 0x7fc0fd8534815f 0x18fc31d8611015e))))))) (q (q (q (q (q (q (w 0x2be31e846b08da 0x177c05781170905 0x177c59c40af8742 0x2bda062c0330742) (w 0x7f4235886d034e 0x2bc01983a1037e 0x1c440018c6708da 0x55c062811700aa)) (q (w 0xce062811700aa 0x14ca057c2db0679 0x54a062c639068e 0xfac3ef83f1007a) (w 0x7ee02a8095136e 0x1bb21d0c32b15a1 0x9a1dac03913ce 0xf8437243b7887a))) (q (q (w 0xffe01381b287db 0xaaa206c3870935 0x19340bc442787b2 0x114e1db849a82f3) (w 0xeb4120827d1781 0x9f60bf818b1612 0x54423ec16b0ac1 0x2b92240c17f18fe)) (q (w 0xccc2318b9b143a 0x62c2b0827d1002 0x1cf4240800f02fe 0x9f60df81170376) (w 0x154416f89451295 0x6ec0428177087e 0x27940c581890986 0x12660fb81568913)))) (q (q (q (w 0x17bc2f68a7d0bcd 0x127e39d85e90be6 0x126c250c43f004d 0x13061278ace8973) (w 0x137618e857b104d 0x3d2244c0910911 0x120218ac06b062a 0x1143074481822e)) (q (w 0x252c2b845538c26 0x1222b9c57d0ade 0x1c54186457b842e 0x21cc2de458b86ae) (w 0x15ec24f858b0c12 0x92c0c98c490ae6 0xcdc192873b001e 0x12041d3808502ee))) (q (q (w 0x2540018a07037e 0x9b439e8b090912 0x64e0c581bb02fe 0x2ca21d3c7150809) (w 0x154c1a9831105be 0xe9c316458b849e 0x11430043a78b16 0x127c1d387050c0a)) (q (w 0xd6c3db89230586 0x118c20c8b9b15ca 0x9b439d806b0326 0x5fc0c581771612) (w 0x1cf424083e9010a 0x122404a81bf0376 0x9b62bd849a8327 0x9b20c9c46b0325))))) (q (q (q (q (w 0x15c38e426d80d6 0x9b61bf826c874f 0x15cc240c73b0326 0x6fc24483a7012a) (w 0xafa2b9c18b010a 0x254240458b80ae 0x281c2c544818316 0x12344918465063a)) (q (w 0xc9424080f50aea 0x3c00181bb0ae6 0x6fc24483a7012a 0x15ec03584b88903) (w 0x14ac40485f88973 0x1c1430085bd0c12 0x118c57289230972 0x64c3a1818b0376))) (q (q (w 0x254007813700d6 0x11ac1ba83a700ae 0x62c1b2838b06de 0x4de24481bf0902) (w 0x120608b805502ad 0x12e6316894b0c19 0x15ce4f7894b0bd1 0xa62b980290c25)) (q (w 0x181430080450bfd 0x154a014c73b0052 0xa2022c40505be 0x4941928419071e) (w 0x12e2014c46508c2 0x12843168715128a 0x404235827c824b 0x12240df8117029e)))) (q (q (q (w 0x5dc20c804484fb 0x127a022c18b0942 0x114231832506ae 0x4dc04a81250942) (w 0x5dc0c580850376 0x18ec3dd8558808b 0x11431a85f30c26 0x6ec0c98137024a)) (q (w 0x28b40bb818b010a 0x25409b83650006 0x1160c581bf0912 0x134029827d0add) (w 0x13a414382c90556 0x180430185e70bf2 0x4dc2a38029008a 0x6ec042818b02ee))) (q (q (w 0xa604a8193037e 0x11649f88bf08c5 0x1d6a092c20909b1 0x2fd424d41378506) (w 0x9f616f88228327 0xd5e0678b771241 0xa5a1c7c1d91795 0x7640c184250d0e)) (q (w 0xc4f08966852f 0x177a202c0e7145a 0xc0417044898de6 0x2bac5138bb51032) (w 0x45c56b89e68603 0x7c4cf449f803e 0x1cbc5378ab48973 0x26c22a9c06102aa)))))) (q (q (q (q (q (w 0x1222b9c0a104de 0x11ac2b3458b842a 0x93456745fd804a 0x14f43dc8c8c8c9b) (w 0x159c05180a11166 0x1ee232dc565004a 0x1996058805d0cc2 0x12c42bf831d0ead)) (q (w 0x15d42468ab31246 0x15c4236857d0ad6 0xa3427f856f010a 0x22c3dc80950956) (w 0x159c33280911166 0x12fc4a54665804a 0x214014856f09fe 0x2ec3dc882f0d16))) (q (q (w 0x15ac01285670312 0x124246874e897f 0x248c5d7466f8d1a 0x1234337857f03b2) (w 0x14f427f886b0ade 0x219425f882f038a 0x11b42be85710cca 0x2742343c0250ace)) (q (w 0x15d449184b1063a 0x19bc2bf89090ad6 0x1a1c04588b30f72 0x12fc435856f09fe) (w 0xd942b8866510ca 0x159c246846d0afa 0x15b42fe865b004a 0x165a258c58b0aca)))) (q (q (q (w 0x944b744bf88da 0x12c62bd84b08acb 0x1bb4371826f12e9 0x7f43d4817484df) (w 0xb4c52c85948acf 0x14fc04680d88ad7 0x2bd4141849f1176 0xd1c2b587e312da)) (q (w 0x163413785850a42 0x11b423585970b36 0x160c2c486ad0b26 0x12c409c858b004a) (w 0x29a413a835a84df 0x9d604a8aa5083e 0x127e4b680611366 0x11c424f82a50dd9))) (q (q (w 0x2de2152c7e30506 0x1bb436f80e511ba 0x9d424fc0250b4e 0x11c403089b3054a) (w 0x1dc05c427592da 0x26cc38888650da6 0x28ea152c6ed00c2 0x1bb44d8807710d6)) (q (w 0x15ae03089b3154a 0x7d40ba80ff0381 0x2de40aa89670226 0x26cc55286ed01ca) (w 0x1dc36941c180c2 0x1bb40e089b10ad6 0x70603089b3154a 0x7f22b5c9310b5d))))) (q (q (q (q (w 0x6fc2b3456d8f52 0x28c08b83a70f56 0x15ac2a9c6e30aa6 0x9d416981c10016) (w 0x12c4030826f004a 0x1842a941c18092 0xb4c61682758016 0x154e13784b1004a)) (q (w 0x169c1d587b704e9 0x127c48980950e22 0x94001855312da 0xd14258806104de) (w 0x154c552849e8aa7 0x12c403089b304de 0x23120e0c1c1068e 0x1c4416989f30f62))) (q (q (w 0x2a94291811704ea 0x26cc0128091012a 0x9bc0e0847100c2 0x39450d449f8962) (w 0x148c37180a1099a 0x940e0849f0dda 0x706258826f00c2 0x18437689b30ae5)) (q (w 0x154e3a986ec893f 0x21ac08684670955 0x154c4d880770b4e 0x16dc23485b3054a) (w 0x1844d98025093e 0x652152c6ed0136 0x5d4234886b019a 0x1eac38882d30e12)))) (q (q (q (w 0x20742db85450c9e 0x1b8c01d869b0072 0x1bb415280030016 0xee03089b3004a) (w 0x39c40587810101 0x119616e8464854b 0x169c0de8ab30b6a 0xf414681571536)) (q (w 0x24404282a50956 0x16ac03089b3154a 0x16cc04a810d0a06 0x1fa152c365004a) (w 0x107c141868316da 0x11a415282d30fc6 0x25401285b7021a 0x1844d9803b154a))) (q (q (w 0xb4c467804a854b 0x9d40b587111536 0xa94051872d022e 0xec0488095154a) (w 0x1844d9826f0382 0xc643403b8962 0x2844fe89b08097 0x9bc01285a30b9e)) (q (w 0x706058803b0962 0x20242f8898907e9 0x2c5c2fb85e90266 0x11ac1af85290092) (w 0x11b40fe85f3033e 0x35406e814b029a 0x17bc13784970926 0xec01285a30962))))))))) (q (q (q (q (q (q (q (q (w 0x1cfc36985ed0392 0x168c05081890962 0x152c13780250076 0x12c401d81c100b6) (w 0xec2d184b10dc6 0x1c742d14133804a 0x22c2a586db004a 0x4e413781330122)) (q (w 0x17d20e0c03b0962 0x252c192832b08c6 0x1ea42f48b17034e 0x3740df81bd03fa) (w 0x45c23685f30382 0x152c28486db0146 0x4cc04280910116 0xec2d18c470bce))) (q (q (w 0x94258813904de 0x4ce18b83aa8077 0x6fe4dc80dd12b5 0x70611782310581) (w 0x9be1608299057d 0x71a13ac0ad0389 0xec24d40298052 0xbac04783228533)) (q (w 0x7c3f342a584b6 0xa40e144678042 0xea61d483f88053 0x1be153890700dd) (w 0xc3224fc3711851 0x5845ec430d864a 0x75622081d48963 0x316a2a9c32d0fd9)))) (q (q (q (w 0x129c4524567800a 0x15ce007869a8ad7 0xd5a2bac115132d 0xf6459943578de6) (w 0x196e65588928bfb 0x10c2330c0050cc1 0x129c4fb4431866e 0xade23582b68ccb)) (q (w 0x1a4a105c6f30415 0x2bac0bc466f842e 0x1a1e47886a482f3 0x9a2346ccab1089) (w 0x2cfc4864269994e 0x1a6e542803a8d27 0x5ea352c6c10075 0x2edc116417b804a))) (q (q (w 0x34e069830a845b 0xc3a185c2330e65 0xd9c07b46bf887e 0xd9e557803a81ef) (w 0xbfa360c0611475 0x129c33342ff9956 0x199e10b8674894f 0x21a2000c3e30001)) (q (w 0x85c5d84675804a 0x1296252849a842f 0x4ca362c06b0449 0x1bcc15b4133803e) (w 0x19be1ed866e856f 0xe82365c07313c5 0x7645c746d1886a 0x1ba60508a608db7))))) (q (q (q (q (w 0x175a380c08f12e5 0x11a431145d7919a 0x1c1602984f28e07 0x1c4e19982ff1091) (w 0x1c7604b808f0185 0x1c7e28181d70b69 0x3b607680f912ad 0x25e2390c43b0935)) (q (w 0x185a397c9530202 0x20143184733951e 0x160c22285ac8e8f 0x1d5e3bd85ae8ea3) (w 0x16da3afc74b1765 0x1c5e38b85230412 0x18ba23ec16d08f9 0x244a3b7c5f507c6))) (q (q (w 0x1bec0db477385a6 0xd8c07883eb0b7a 0x1eac06a802115b6 0x12403082c102ae) (w 0x17242c2844102fa 0x1e06445864286c7 0xea23c1c16101e9 0x32443f243a982da)) (q (w 0x31623c4c2530f22 0x4243bd478d952a 0xa8e15183f28f1f 0x63462a845b082d) (w 0xa9426d8b37125a 0x116e496818d05d6 0x1af403383d70c31 0xf5e385834b0692)))) (q (q (q (w 0x23c435e847f11d5 0xdfc117828f05a6 0xf5c030864e851f 0x193e147864b0ca2) (w 0xb4c58e87e301e9 0x3124327828f092e 0x193e35188a2851f 0xd2c62482d31121)) (q (w 0xb3c4b6470b851e 0x1c2c325865107ae 0xfc41d6428f851e 0x4040ba43d784f6) (w 0xdf4290470b873a 0x6cc01384410b0a 0x10121bec06b113e 0x31c1eb84591616))) (q (q (w 0x169c34d85ac880b 0x1cec24d80250b5e 0x98c438869b821a 0x5c41be84050d4e) (w 0xd94235815900d6 0x914217823f0586 0x151c0668469090a 0x4b4098835b0596)) (q (w 0x9ec44c8a8a86fb 0x1672202c0cf018e 0xa9c01d86c906c6 0x22b4158836380d6) (w 0x33c06381590cd2 0x9041b2846b024e 0x12141be84050862 0x4c41ad8a1308d2)))))) (q (q (q (q (q (w 0x1c8c4b542b1825a 0x564234806106c6 0x1014218846b024e 0xd6c509848506fa) (w 0x5c4158812d0262 0x16c41ea85ae8563 0x10bc0ee846486c7 0x33c06380cd0562)) (q (w 0xd6c1be840508d2 0x7760968131090a 0x33c12588f50d35 0xa62158c06b0586) (w 0x284c21882a717ea 0x5c4353837f0562 0xdf420281dd00d6 0x11a41b2848508d6))) (q (q (w 0x5c6096813106b6 0x2ba40d086c9174d 0x192406380cd03c6 0xba0d0c84b00d6) (w 0x68408188ad012a 0x5ac16b82d30862 0x5640b88a7907e2 0x121406780c7019a)) (q (w 0xd6c234836508d6 0x1762017c12d0262 0x5c62ee8bb70fb2 0xb640e08275128d) (w 0xf5c1f884590e52 0x31f416f84a102e2 0x17542f081af085e 0x8e411e80130476)))) (q (q (q (w 0x1064234835b005e 0x31c066848508d6 0x1b92017c12d0262 0x11ac2d0817180d6) (w 0xf5423481af0942 0x19c067824b0bba 0xd241a581310416 0x1b2033c3a3005e)) (q (w 0x6bc2ec83ad1182 0xe5411c85e10bba 0x1ac01d89d68263 0x19c363802f051e) (w 0x68616f802f068a 0xcfc04f846b0b5d 0xd1416f81a10a66 0xa3c13541a1805e))) (q (q (w 0xea0eec02f00ce 0x18341af81dd10ee 0xa3c1ca81a10c1e 0x11a4250802f00ce) (w 0x27c23585b28343 0x184c1a282870682 0x17ca0eec02f0a6e 0xbc1a581dd1122)) (q (w 0xf5c0d084690c6a 0x19c09886bd04ee 0x33c01780c708d2 0x68446a8cb08343) (w 0x19c09886bd04ee 0x11a41a480cf018e 0x19e017888f005e 0x1af4472828f0325))))) (q (q (q (q (w 0x19c03580cf1956 0xc744994131805e 0x32ac35e8131016a 0xbc1a58349019e) (w 0x14bc29386bc805f 0x14a410085ba8263 0x14340e885be8327 0x18543a7850c8343)) (q (w 0x77603585f90b7e 0x1baa13ac287084d 0x19ac35d82bf006e 0xac60eb8524806f) (w 0xb5e5fa88d70cfd 0x13ea16cc00511ad 0xff448842b18562 0x29dc1508818867f))) (q (q (w 0x16bc1af85ac868b 0xeb60308b7086fb 0x161422080490629 0x1c9c24d43158b86) (w 0x271a1ebc04900d6 0x110418a83d706ca 0x2c41fe86b50b0a 0xcf448d82ae862b)) (q (w 0x1e2c2e682871712 0x2c4026846b0b8a 0xc54376833d8b76 0xf5e51f8768862b) (w 0x3d42e283e10289 0x2e463480d5029a 0x16e40248109006a 0xff418a86b5009a)))) (q (q (q (w 0xf5c03144058162 0xf5e00580950e56 0x16fc1eb8c6d0679 0x3ec0fe819f141e) (w 0x11b41b28c4f0312 0xcf63458019012a 0x24fc191824d17f9 0x16fc1438b890f7a)) (q (w 0x77e0ef83e70b8a 0xcf450a86d501ea 0x13404a846d0092 0x2540ef433d8d16) (w 0x12450a80f5009a 0x1a2c19e89190daa 0x16fa0efc09508da 0x11b42e481df080a))) (q (q (w 0x87c2e141df812a 0x87e2de804900d6 0x126a19ec6a30369 0xf5e024806b0f96) (w 0x2d0a202c6f9043d 0xc542df442785a6 0x11ac2628630862b 0x311c2ff803b05be)) (q (w 0x18a4236862d0a62 0x16b452a857b0aee 0x126a217c60d004a 0xac011443198e6) (w 0x3ac15386d50122 0x24f41d183a504be 0x10e422185cb0b86 0xae2011c6b90b7a))))))) (q (q (q (q (q (q (w 0x171403582a70076 0xac4e080f48057 0xae35c82a70076 0x10c212fc09103d5) (w 0xa9c01d83651276 0x8c015846d00d6 0x219439d40238d72 0x11b4432402b88da)) (q (w 0x4d60b581348747 0xec07a803b031d 0xae1d1802b054e 0x267c00f84990391) (w 0xc015805f01ca 0x16b45c286308057 0x63e0868c1b0886 0x19b21d1c00515a5))) (q (q (w 0x29412f43a58666 0x97e01580050006 0x5c3bc43a5874a 0x10c63c88c78802f) (w 0xe5a24cc0031381 0x1fba250c00300b2 0x41404045278192 0x24426641058716)) (q (w 0x2c0427d44cd8116 0x7ec54542b18562 0xfac4e389b71546 0x1a8c3af462d8126) (w 0x124c2348bdb0b96 0x10ec0d58441004e 0x110423480268cdb 0x1b1e16188488d37)))) (q (q (q (w 0x1b2627881690b89 0x19b424786c70555 0x111c06c82a7016a 0xaae22080270356) (w 0x111c06c83330cd9 0xccc06c46c78356 0x102447346f9888e 0x1c8e37983450496)) (q (w 0x2ed407f839d0525 0x22bc4338b3f0e46 0x111c06c866d0d8e 0x1c8e22080270356) (w 0x1c9e210821913e1 0xfac4e283f10221 0x744aa411184b6 0x764e289c71252))) (q (q (w 0x2d23a7c26f0495 0x1f3c20b475f910a 0x121c06b477988c6 0x9c23486310926) (w 0x1c8c5f284450882 0x1c8c22285c30356 0xc6018868c81af 0xc416d84b50a61)) (q (w 0x11a431887c31092 0x9c22380d9016a 0x11140d586850882 0x1a1422380d90666) (w 0x1be434244b58356 0x9ec44846f98356 0x1d8422f823f04a6 0x35c22380d90df2))))) (q (q (q (q (w 0x9ee25a81ab0d0a 0x121c3ee87591701 0x176430c80d70fe2 0x111434d8631096a) (w 0x1a1413d84230832 0xccc22080270356 0x6ac22380d90d0a 0xdb42488c0e84f7)) (q (w 0x18fc0b484f88833 0x124c2438b65044e 0x96c4e7874e88bf 0x13414382aa890f) (w 0x121a155c9b10aa2 0x55a248c87d05ca 0x34c1498115070a 0xc7c18d8779084a))) (q (q (w 0x12d602a8b3f150e 0x13ae275818709b1 0x5a436484f909ce 0x154248869d16fe) (w 0x23a406b84450926 0x102c23181cb035e 0x111c06c8441004e 0x1b1c336827b0356)) (q (w 0x1354155854a8923 0x13b424886eb0557 0x9ec36381af112a 0x111c06c8441004e) (w 0x117c2e344918356 0x102c23181cb0922 0x9c363866d01ae 0x12d4155445f8882)))) (q (q (q (w 0x2254276845f10fa 0x9ec33686c7035e 0x364220802703ca 0xc6a155c1ab088e) (w 0xaac208840904fe 0x1b1c13d866d08d2 0x111c06c8441004e 0x7dc0e4427f8356)) (q (w 0x28b4002801f11f2 0x1d12155c36511b6 0x249c2bf445f92a2 0x131428f449189fe) (w 0x2e4c47e44b58af2 0x2df4516801b003e 0x131452f46c981ce 0xd9425a86c90b26))) (q (q (w 0xec15383fd05be 0x12410a857b0612 0x85425f889e8df3 0x45c3ab44bf8092) (w 0x2f402a87110212 0xd7401d80250122 0x1c8e07383650f2e 0xd9439184130da5)) (q (w 0x11b43244723897e 0x15ec39187458afa 0x1d3e2bd87448e47 0x2f423abc1f31615) (w 0x217c0aa86d30332 0x29ec1dd801b003e 0x1a9c1b78757145a 0x1c8c3a780e716fa)))))) (q (q (q (q (q (w 0x12fe01d82a7097e 0xec15387570d91 0xb7c25a803a8e47 0xff4391857b0ade) (w 0xccc24844b5897e 0xec14387bd064a 0x15ec28f83470092 0x1c8c25a80950af2)) (q (w 0xd9425f83fd0af6 0x362248c4bf07fa 0x12d624884bf0df2 0xc94199845f0b31) (w 0xd1c25f84b50f7a 0x8542c9828714be 0x117e01d84910092 0x7c08b88b71459))) (q (q (w 0xa4a25ac39302ae 0xc6a37cc3891826 0x11437c83850666 0x12340f9808d14a6) (w 0x37c52f8209068e 0xd9422f80ad096a 0x8542c384bf07fa 0xec153889f0092)) (q (w 0x36222fc4910cba 0x164c143845f1176 0x12fc2488a5f068e 0x117e02482150076) (w 0x259a248c3650e45 0x2c225ac0bd00b6 0x1c5426244bf8122 0xec2ff85310c52)))) (q (q (q (w 0x1be62368c4708be 0x1c5624b8aa90161 0x13d42ac82c70001 0x2b0416f86210aba) (w 0x1be41a3846d050e 0x124c59740018076 0xd4a2acc03b049e 0x2834043822b058e)) (q (w 0x7f40cf8baf05ea 0x1a40c48919029a 0x13402d84f109aa 0x156437180b1168e) (w 0x186c31a82df1582 0x93c00085dd0aae 0x1be42368c470076 0x131401d4001868e))) (q (q (w 0x12a41288aac80d3 0x10740a884af01aa 0x11dc0ac8167013a 0x8242468229184e) (w 0xd7c2a685d10bf6 0xd1c37c846d0c0a 0xec62386010092 0x7dc2418a44810f)) (q (w 0x594114409d822e 0x274104848d010e 0x21e62380490ba6 0x3540fe898904e5) (w 0x181c5b4802902fe 0x21c0e581d7169a 0x125c2498a590066 0xb8c1af8049068e))))) (q (q (q (q (w 0x181437c860100d2 0x311c2e9809d08da 0x1a662384e90a16 0xec28b86a10a25) (w 0x21c1a384fa810f 0xa1c1278714810f 0xb7c597809d8076 0x21c00085330a6e)) (q (w 0x11b401d8493049e 0x1a429540018df2 0x296a000cc470002 0x1a60518c65099a) (w 0x21e0e480e514a1 0x130c14388bb13c9 0xd1c043809109aa 0x28405181f900d2))) (q (q (w 0x601d846d0002 0x297c1a3839f0075 0x402482150136 0x36405789a680d3) (w 0x164c14380b1013a 0x164401d82a700d2 0xd1c024821508be 0xe5a034c00114be)) (q (w 0x362057c0ad0006 0x11b42cb88bb12c6 0x1a40578593050e 0xec0008a5f068e) (w 0x622f8049042a 0x16d438f8213082d 0xa5c0c182db0b4a 0x15d40698ac100fe)))) (q (q (q (w 0x2b4641810d18a6 0x16842d5867d012a 0x1bf43704069804a 0x309c01d407f8076) (w 0x2bc04d80b0815f 0x2b9c1b0810c815f 0x1fc057804d00b6 0x16b4153849700d2)) (q (w 0x40128c2d0cfa 0x136c01d82870092 0x1dd42d8406988be 0x1c5c0128c2d00d2) (w 0x16bc02484710002 0x15ba000c0250002 0xa9c16d82df17da 0x208c2bc40698076))) (q (q (w 0x2b840bb8af10ade 0x2c403481c50cc2 0x15dc077803b054e 0x1a61fe86490af6) (w 0x21443d84c10add 0x1242bb803b0926 0x1fe22f80010af6 0x7cc2b7809d0af1)) (q (w 0x117c2bb807f00d2 0x43a780010af6 0x15ec000874480d3 0x15bc0f9879280ff) (w 0x28c29e807f0aaa 0xd1c034809b0142 0x19242bd80ef0a3e 0x1ad434540018002)))))))) (q (q (q (q (q (q (w 0x15bc04a856715e2 0x15ec077803b054e 0x1a63a783fd0c92 0x1fe0948b4f0731) (w 0x271412d814d133d 0xed4316882e813b 0x1b5c1bc83830ae6 0x19fa021c04300c2)) (q (w 0x1342057c7110d16 0x1f442f9412980b2 0x126a0b3c613004e 0x16c0ab417f8002) (w 0x28426140e981d2 0x184c000864283f3 0x154261421388d6 0x84c2d9422b80b6))) (q (q (w 0x9464bf8213804a 0x84c2be82b90c69 0x652139c02700d6 0x1cd4365819d0052) (w 0x6565da884f08c6 0x285a0cec2250b91 0x4444f34225828e 0x2d6402c87110c76)) (q (w 0xd941c38c3907aa 0x44613981170c6a 0xb1e128846b00a1 0xe1449741118222) (w 0x18456687e302ae 0x30e41ea863b05a6 0x9cc23582c7070e 0x1eda163c1110c6a)))) (q (q (q (w 0xfdc1e9875d12e2 0xb4c0a6814913e2 0xcec5c042e391ee 0x24bc122829b073a) (w 0x23dc17182bd0522 0xf5404e863b05a6 0x178431183871872 0x44c088863506ca)) (q (w 0x126c2358273058e 0x9c109846b00a2 0x18d41098166813b 0x26c6368ad88223) (w 0x8458d84c307f6 0x554084891315be 0xaf415f85b302a6 0x6720b3c27300c2))) (q (q (w 0x18ec169816702b2 0x14dc10280510426 0x184a0b3c6430b66 0x11c059419d813e) (w 0x2c6c1a08123005a 0xa9c09c8613014e 0x13d43c08273033a 0x814028825107aa)) (q (w 0x16cc0b386430a6e 0x11e0288110805b 0x1c6c2e4402d805a 0x30f2053c1e51636) (w 0xf5437240b3818e 0x24841ce822c8247 0x6760cc86d282cf 0xa6e160803d133d))))) (q (q (q (q (w 0x2462160c39d16cd 0xad41c442c781ce 0x145a171c819073a 0xccc5da42f583ae) (w 0x89c0e582f50c82 0x1814109806b0b92 0xf6412842f582b2 0xbd4028863b0be6)) (q (w 0xccc44483908683 0x96c4808c090296 0x188c016809d0682 0xd0617a860504e6) (w 0x2fec19980670e15 0xec21a9c36507d6 0xd8601788e50e16 0xd861b083331111))) (q (q (w 0xccc320879b0b91 0xbc293876686f3 0xd84353859706f2 0x27c05381090e5e) (w 0xd942d986130a6e 0x56417a834108d6 0xbe30282730426 0x263a17ac9db11c5)) (q (w 0x96435e82f50666 0xfac1c485f3049a 0x84c01385e10c46 0xf54302861306ca) (w 0x2a0212cc6350c76 0x20cc46a43418666 0x17cc17a824d0636 0x239435e86130c6a)))) (q (q (q (w 0x2cc1a086230bc2 0x964139802f08d6 0x2dec5ac42f58c0a 0xd0417a825b0dd6) (w 0x11ac2f082590166 0x9cc1b28a6b0c0a 0x27c29b40b3805e 0x54a053c109014e)) (q (w 0xc6c03a80a70456 0x184c23585b30642 0x1cc401782730c0a 0x1edc1ad85f30586) (w 0xbc1a186130c6a 0x29e05986230bc2 0x29c3d683590e0d 0x18142f086230166))) (q (q (w 0x1aec20640a7805e 0x1eb41ac83f7053a 0x84c01385e10c46 0x18140538051005e) (w 0x1edc05380468167 0x27401640478166 0x239412582fb063e 0x188c023829f02f2)) (q (w 0x29c01786050bc2 0x18ec1ea8634805b 0x144128402d805a 0x8b2016c02d014e) (w 0xbe1ce881905ee 0x27437181f90161 0x74428b404784e6 0x6d4044851680a3)))))) (q (q (w 0xb4109802701aa 0x184088405180a2 0x1ac139805102aa 0x39c33d86c880a3) (w 0xc2413980510b2e 0xb62e48365005a 0x1d2402388110b65 0xe1c31d806105a6)) (w 0x56431a827307aa 0x14dc2e4806b005a 0x1ac10980270936 0x4f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389353535),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948624),(11,114363102060679),(14,571997215260460429914624344232),(17,7896138809285666750528),(18,516155),(19,16242237554),(20,1121499123901980838),(21,963884132261617799),(23,9187564043226314358960),(24,8486475169637500330190),(25,1080966727188471920),(27,69823436044572960352682178),(29,639039),(33,614091105863403581431984029871),(34,1121529362283692178),(36,524351),(37,1035945575932190859),(39,72846267097939447303913648),(51,1139547609419358381),(52,1035923582142300223),(53,129),(54,1139547611097399374),(55,626472924403031012219519860930),(63,616566985941785177053134708909),(64,9150666051479267508390),(67,56524034377051842955886655),(85,4612203982418153283610),(87,74960153112661390141800567),(90,133605495595214),(91,873790146729820294),(92,873792345753075846),(93,873796743799586950),(94,124804368777350),(95,122105197422654854925770786),(96,9150458859502760444038),(97,873793445264703622),(98,138545579401307),(105,8412526041763293757582),(107,132499137585207),(108,14362787926),(109,114363102052491),(112,68915671629080378624761991),(116,127005338452103),(118,76171219006796747169390726),(119,12215238702),(120,1035927981128999046),(121,1035927981531652230),(122,11677450286),(123,277330306866150144393750085666),(129,8560329705974331457736),(130,9150666051479267647654),(131,4243233079294842822703),(133,921064870356481043704182112306),(134,14362820694),(140,102266259734699),(141,95669055742090),(142,102266125508746),(143,102266259726474),(145,576525631073640507),(146,68723839311888),(148,74961038556363733322481784),(152,139103053611036),(153,126458401448087),(154,72846266931287564561072190),(155,914299449940336669),(159,75264524642109967228846280),(173,74960116241692341310070841),(174,1135007166018068534),(177,4169446089253156413457),(179,75264524642109967228846253),(184,7919747131),(185,126451555524672),(189,3947959048583220944910),(191,576529479699906651),(195,4612167953620597694493),(199,623994323835474682788859879471),(200,837769598330101906),(201,113254932652091),(202,41377130308681979111114787106384576646),(205,1116958682648027183),(206,8523229028602338467990),(208,6040264759),(212,9335174030110903435433),(214,490026549179689826174310537080593212399656),(215,14497112150),(216,517946396499173398),(217,7919747134),(223,68915634731086982579347628),(224,13893132430),(234,133054799470647),(238,136353804091482),(239,968376736504037440),(240,932357286340444298),(243,32989308665898),(244,355820107844632593),(245,113809789468807),(246,32438948806682),(249,14429921343),(253,596756922740532746384017907851),(261,9335174030111239102680),(262,517962341498273856),(263,569519219118951960798557651078),(264,85216110985258),(265,16241279039),(267,453131393819546643773136429070),(268,124806650757288),(269,8412557571359201657000),(270,1089973376687325319),(271,126458199392320),(272,4722659249834531618863),(274,76171219011296498371879079),(278,8560329705974331482318),(283,122408203798455938494070850),(298,76473081513329574148694220),(299,132505044328583),(302,4058644027621966733329),(303,117661637206151),(305,73148498561853053369696456),(306,1117005969499996217),(307,69521204589668203077492890),(308,8486466158589753508040),(309,63229301284926),(310,131956831338543),(311,113813212414094),(314,4169446095851635728398),(316,1135044011537080521),(317,126451823632439),(318,4243233078744281964594),(319,96215253868599),(320,1080977721431433265),(322,69519876230419213707763783),(324,136903627784342),(325,544971293200973879),(327,139103657762927),(328,13691871370),(329,1121523865061081256),(331,1121529913046130869),(332,70376663924814),(333,932353986262294670),(337,132506722214096),(338,8966158069548157690003),(340,1139547609419407541),(341,73148535446330701119840422),(342,495439944778039310),(343,495439394686681102),(344,563016481593024540),(345,132505110683697),(347,1121528813870080169),(348,576525630670618671),(352,9298280541963484004523),(354,6419962367698016714766),(355,8523238035801190350995),(360,576525631073640510),(363,74961887246204911702032503),(364,8966153565948462940307),(366,1121521666105114818),(368,1085492868750647490),(369,75264524642109966758838415),(374,1040445325121503367),(375,117661972979858),(376,133055135768722),(377,133055269986450),(383,8486497688185728516296),(384,9187564043224166629552),(387,316950433084579427643176747034),(389,75264524628593670587252920),(390,977345996164579350),(391,531473140380385302),(392,531472590289027094),(393,9150666051479267909830),(394,64986662706309690156802112),(398,1026937277300465858),(403,118761216106634),(404,1121528813870399686),(412,8892398123648451748006),(414,74960115962408683690049558),(415,9298280541962477576307),(416,1080992018237939880),(418,1121528813870227632),(422,76171218993304642736783536),(423,1089984365360316442),(424,752164363649351735),(425,76473487395747889315176625),(426,9150148073741452050492),(427,1121529914053157037),(433,131953878491194),(434,1982691),(435,481935193411149850),(436,623997044324460250020454170818),(437,4722875425365625643025),(445,8929061902373466005673),(446,1035930176594927674),(447,16108011631),(448,4612167953620597448730),(454,4243233078744281899050),(455,9187573055923462529205),(461,72846267160992591470190726),(464,4464643538427195088921),(465,8929061901823173116039),(466,136903090692231),(467,932347938948300939),(468,1121528812326477993),(469,1035947225669755014),(470,1035941725963935914),(471,1117020816129196200),(475,16241320039),(476,316950432936937920507253448730),(477,8523413676186657964167),(478,4243246592293017018410),(483,562985691509096496),(487,138554573168812),(488,131957301805227),(489,138554371711148),(491,136354877784128),(501,1044962122311327951),(502,576525630670594095),(511,133048558272574),(513,136355683942519),(514,126458200178752),(515,75264524556531677361733805),(524,73450766959787203031105743),(527,64685206127272410331078795),(528,1026919682631073959),(531,114912857038895),(534,75264524642109967363121334),(535,15435874367),(536,614091105752709608941301579970),(537,1135043461982617780),(549,38690238458687544080433209),(553,1089941485950656574),(557,1094492920844050579),(562,9187523509178924023992),(563,1094484123408851079),(574,8892357563211104788655),(576,102816082608267),(577,873798944500670602),(579,571993285735001815661434486886),(580,136904701403248),(581,1139525068826968235),(584,1089998115699023935),(586,119309226336310),(588,932347389729431687),(589,70376663924798),(591,130304208887976),(592,8486434621845811880075),(594,545000433480376382),(595,69822624243666292723662908),(597,8486466158039661658246),(598,15089887040847405711394),(600,8855274860648692310059),(601,14794739135668052885538),(602,8375659575213236043914),(603,463901001410535438),(604,7637740259473202692231),(605,1035908187906162790),(606,1094498969097773234),(607,100615649869959),(608,35667554893689309088047126),(611,1080944184179867760),(613,127008761258150),(616,1116972981198831736),(617,76473745654659174557671600),(618,80273610948714),(621,1884387),(622,626472924366146538418315321538),(626,544971292731129894),(629,563008782595481616),(630,133605160050835),(638,80273610948632),(654,136355079839911),(659,16107610289),(671,819735405792378934),(673,837749804301860922),(674,113813011087535),(675,16107815023),(677,927821796849270862),(679,963869287847886934),(680,80273610948698),(681,119311441690744),(685,8486326530506415587471),(687,576523981403512894),(688,1026919683100868776),(689,1135006073687965820),(690,139100435243062),(691,8486470650642897944723),(693,62126769537071),(694,56523849896099208473297038),(697,96768768565387),(698,132502896615563),(701,516143),(709,516151),(719,113811936952455),(722,1117010367815032890),(747,4908912645418701669331861960777911),(766,508950193299922958),(803,11677868081),(805,131956832059503),(806,7342335629320457478166),(807,614091105973980449334821920830),(808,131956831797359),(809,576496490189807633),(810,34760565381070958293868591),(811,118761685377159),(812,968375087236817043),(813,972895730300936330),(814,12215238719),(815,972895731307700371),(816,8486344547653704138899),(817,76171477306276165937881288),(818,563012080190742557),(819,9298239947433289646127),(820,74962256293719262832951494),(821,972895730972352647),(822,16643973175),(823,508942495175229478),(824,132505044336838),(825,33249260347934903160397866),(826,571983612963129092403693584443),(827,131948912025659),(828,626470506145563414439608836290),(830,102266795728959),(831,136354878636151),(832,136351656632426),(833,14564319433),(834,136354878374007),(835,9150670557827942711496),(836,102266258858047),(837,118209782169742),(838,8486475169637500305608),(839,8412683685344585105555),(840,1135043461982617785),(841,9298280542513307295960),(842,132506722082992),(843,69521204589669852747317382),(844,7158160958847051710598),(845,16979517495),(846,138554571751483),(847,576521231281930295),(849,16644489273),(850,463919145969770518),(851,1044962122311065775),(852,68308736531263476317208622),(853,963850593868234838),(854,819733752497750062),(855,9297816617319285096494),(856,1135039059975700538),(857,576496490458341424),(858,133055336538247),(859,1134987379708313724),(860,80273610948672),(861,1040449725382910154),(862,1139536064882999490),(863,517962341498273814),(864,8486466158037849686150),(865,1117019165250478158),(866,35738289143856),(867,14563598391),(868,73148535500378296238399663),(870,1135043459901522039),(871,1117005969500332110),(872,4464630027628312977433),(873,1040432131183337622),(874,80273946034240),(875,113811266068650),(876,1117010367815278650),(877,76473745650164369345388712),(878,7932924192900087103622),(879,102814740168794),(880,96217603424395),(881,102816082477195),(882,70376663924795),(883,7158178969948368552070),(884,8929192508411927126171),(886,113811198787734),(887,136355683164224),(888,133055269232704),(889,136905372786883),(890,9187559531376926834827),(891,76171514204273961841918163),(893,100061397123095),(895,1139543211708653646),(896,8486470661088258408595),(897,16980418674),(898,1080925488522059791),(900,1035945575462789254),(902,68723772203067),(903,1135041812513841332),(904,1040432130981970062),(905,9187514494833112236232),(907,138550947881021),(908,1035930175722233917),(910,7932973750639742083210),(911,1116994966531817529),(912,576527280139386935),(914,138545579171901),(915,75264524642111064458494120),(916,15503745190),(917,8486326530506415587462),(918,102816149790859),(919,1040455770481967273),(921,138546787246155),(922,1035923583082487942),(923,76171477306276163790143656),(924,4722884455656503885871),(925,133056343752823),(926,16711983288),(927,102816686727315),(928,37783396506510983476994098),(929,16107552879),(931,1135033562149388407),(932,127007553347719),(933,562985691710423069),(934,118210855911559),(935,11677876287),(936,1035930181091385402),(937,12483518599),(938,101716705263788),(941,562999986166915101),(942,138554371571884),(943,1094501717876859088),(944,9187577558973267247304),(945,33249407921889691792883726),(946,9298280542513307254996),(948,16644513965),(949,6161744005855072501830),(950,136346555850807),(951,1117019165250486383),(952,76171514199764864320585902),(953,132505044082827),(954,563012083009683516),(955,563016481593065532),(957,481939042305957930),(958,4243043903368260198426),(959,52896777140706607834316860),(961,783688461932019761),(962,3947959051882494025745),(963,563008231900143663),(964,596756015640326154993389813899),(965,13825335360),(966,73450729886136926427529366),(967,770174366729855055),(968,8892357580805304344770),(969,7932942225992777425031),(970,10335928343),(971,133602945056915),(972,8523229028601801400458),(973,66524816007216),(974,96216797241383),(975,118761685901447),(976,13825335386),(977,517946396499173414),(979,5571448169104933314598),(980,103915594293390),(981,96218677321870),(982,1026940026482163906),(983,13087727702),(984,1135039611141693582),(986,9298276038911934242894),(987,132505916866767),(990,7969961796231957798986),(991,131953072807985),(992,131945757810735),(993,126456051982426),(994,8412683686993852907670),(995,13825335320),(996,1121528812863414441),(997,136354877857856),(999,102266997989527),(1000,4722897966455654572094),(1001,837728358858350635),(1003,118211393167510),(1005,16711983286),(1007,1040449725315760270),(1009,114363102478511),(1011,1094477526070509718),(1013,113812943978638),(1016,1080990366620901488),(1017,1121515066753458342),(1018,1139547611097522381),(1019,100617260679225),(1022,1135020361030049853),(1023,1117024664419229808),(1025,75264192533107112520720444),(1027,9150620953899537244219),(1028,4612194984015260295197),(1029,8929264587446643253417),(1030,136354877857898),(1031,75264155630656302175609001),(1032,576496490391142429),(1034,544971293200973880),(1035,64878769872943),(1036,1121528813870252208),(1037,1040449725517127830),(1039,4612231017210325770269),(1040,576527280139722814),(1041,4243233078744013488178),(1042,69521130766659259036942470),(1044,1085494518957400233),(1045,1035925232752582790),(1046,73148904457777767224107183),(1047,113809789468811),(1048,9187577559523492823249),(1049,131955691249870),(1051,8486466158589753491595),(1052,68723839295536),(1053,118761685926023),(1055,4722911482202070376473),(1056,132505044336775),(1057,4611978786491718672409),(1059,75264635363109006095343816),(1060,136903963369680),(1061,12483674158),(1062,8929061901823307538601),(1064,968382784086392978),(1067,100615649910926),(1069,116010826260627),(1071,1040455771153162409),(1072,1121523315976364201),(1075,1121530463808970968),(1077,118209782366271),(1079,626472924513770026206316077244),(1086,1040450275608510671),(1088,4612217505313005887550),(1089,136347831435357),(1091,9187564044322335940742),(1094,576496490122706969),(1096,114363102494918),(1098,127008090284167),(1102,136354878759031),(1103,12483739711),(1105,72846488431799445993537592),(1107,1121529914053157077),(1108,4722929492202801815581),(1109,76171514199764864455123152),(1110,8560329705972183711912),(1114,133603012305043),(1121,98967590600794),(1125,576523981604839483),(1128,7158129430352400441490),(1130,1089989871509602502),(1132,75264192533101615365374007),(1135,113261912383542),(1137,481935193277063238),(1138,1089998117913944265),(1142,132506990485680),(1143,1040450275608289415),(1146,133055337078985),(1148,8929061901822569136274),(1149,1094477526137757862),(1151,65289927052778483911098447),(1152,8523422700980246069390),(1153,136905574121529),(1154,9335174030110903435477),(1155,9187505488733838868674),(1159,623997044361412295409798979800),(1160,9298280542513911234761),(1161,114363102224523),(1162,1139547610493149365),(1164,842273746773524627),(1166,1135041812513849533),(1168,1121528813870252205),(1170,136903627743435),(1174,1094493471136735379),(1175,1135039612819472587),(1178,133606837706953),(1179,4243161012903638130713),(1183,133055471313042),(1184,1040450275608486035),(1185,1035927973007777808),(1187,100067437764751),(1188,1121530463137489065),(1189,517963990832963606),(1190,8966090515553747280019),(1191,4464630027627910078486),(1192,136351656190009),(1194,8412683685340961161351),(1196,8892371093253386789040),(1197,837766299459616934),(1198,927841586246377526),(1199,562985691509022737),(1200,1085463729074946190),(1202,119311374639250),(1203,837765749099577482),(1204,131953610055734),(1205,8486322025257252274310),(1206,114363102445743),(1210,842273196279382070),(1213,576525631073271855),(1216,1040455773166362759),(1218,1022377595733884970),(1219,1103514961828012178),(1222,9150670557827942441133),(1224,136355683680375),(1225,136353267253359),(1226,138552290541679),(1228,1089989321216409735),(1229,873796744135131270),(1230,532372856547274895651708911754),(1231,932353986262057098),(1232,35667554925223303646330918),(1233,837765749099683982),(1234,1026938926433427591),(1236,576525631073411134),(1237,563012080190840849),(1238,1040432681274695830),(1239,6161743979463571816470),(1240,7158124910807975280774),(1241,13893132463),(1242,563016481593212990),(1245,563016481794539582),(1246,8523413684433464967302),(1247,8892375604000108069040),(1249,118207634554904),(1250,1040455773166624934),(1251,69823804979453883109982342),(1252,599232499111764944048062873734),(1254,563014832191529022),(1255,125908511481958),(1257,35667554925223303713710118),(1259,576523981604708414),(1260,563014832191529019),(1263,576523981403512891),(1265,972895729025728659),(1266,100615448510550),(1267,117659959222411),(1268,824243403734728790),(1269,6715177828521987211318),(1270,873799495061913738),(1272,1121528813870399654),(1273,72846267097939447437975686),(1274,837768498281513018),(1277,9297996782743446888502),(1282,56826413423925238221193362),(1283,1049465171377447046),(1287,98967590600768),(1288,6899893027719043416128),(1289,131955691233486),(1290,96217066496064),(1291,1135039612819210412),(1292,58829174300736),(1293,842269348727054478),(1298,102814740168768),(1299,1121530463808970936),(1300,103916131229846),(1302,8523413693231168536710),(1305,4612194984015260254237),(1306,932346290217803914),(1308,121510397894802),(1310,118209245298823),(1311,75264155684704447117074579),(1313,56826413423925238221193367),(1315,16711983319),(1317,7158165463547801387146),(1318,968374534997622918),(1324,4612194984015327404061),(1326,968374537145409671),(1329,4058770143805837008938),(1330,12214550591),(1331,138550679928895),(1333,1040455770549117063),(1334,1044962120163614886),(1336,623997044361407791257462661287),(1337,6789226075725338370219),(1338,102266997956777),(1339,1121528814205984944),(1340,8892357585203820658882),(1345,131957033476281),(1350,9150242661980829327447),(1352,7158165463545855164550),(1353,4908912641489139218137072927146134),(1356,6752183951195412414550),(1357,576949579437753854169768378502),(1359,96768768655499),(1361,128104850071694),(1363,968376736503939206),(1365,292188609947429303471884066854),(1372,517963990832963654),(1374,75264524642109967430238414),(1377,5276264236777292029994),(1379,62126769504303),(1381,1121529362552316105),(1382,113812742463626),(1386,4464643538427194843158),(1389,128106460790951),(1390,1067455378080784550),(1393,8966158076143683952815),(1397,16175112368),(1398,9298194954321929101383),(1399,517963990765748250),(1400,73148498557346151113310342),(1404,1121523862846480534),(1405,8965941874773059559488),(1408,4612231017210057261081),(1409,7637740268269295714439),(1410,1040432681274720431),(1412,9298280542513306992820),(1413,1040449723772100783),(1414,1121521114201645228),(1416,4612231017210392879133),(1417,98967590600810),(1418,1026919682631098536),(1420,8486430115490425069607),(1421,32989308600346),(1422,15435948079),(1424,75264524642109965081100456),(1425,569508637365048019613859307578),(1430,896281202939060246),(1432,1035926881885814886),(1437,4058765625361997234190),(1440,4612231018861271253048),(1441,16106528815),(1442,1134965384173518896),(1443,58639802162356030840946826),(1444,13825335343),(1445,563016481592836156),(1447,1121528813870096557),(1449,6863017558368784269427),(1450,1040455772629491847),(1451,74962256293718159898493070),(1452,932341891634380939),(1453,8523413693231168536719),(1455,97315168198715),(1456,797205857883873336),(1457,576496490391207965),(1461,1121528813870244013),(1465,563016478237351991),(1468,932341341542989959),(1470,1040455772025577647),(1471,508942496181977136),(1474,563012080190840879),(1475,101713214709819),(1476,68725718605888),(1477,131948845293658),(1481,842269348727013518),(1482,9187527987483609186358),(1483,126457662529583),(1484,1040445325121241223),(1486,126458199982199),(1487,100059920670736),(1488,11677458456),(1489,70126220951324129169359015),(1490,131955220668463),(1491,113253993013263),(1494,133055269232668),(1497,136351656632348),(1498,1121528813870317752),(1499,15571148995),(1502,1117025762320244814),(1506,9150512902143969075257),(1508,1135039612819316912),(1512,1026919682966642856),(1513,126456051982451),(1514,1116994970222714923),(1515,136351656632410),(1516,1080966172666880043),(1518,126451824091242),(1519,1116994974384054330),(1520,1085497266461581488),(1521,1117024661198004336),(1522,126456051982360),(1523,9150548929847785488503),(1524,1135033564296872055),(1525,1117024663345487984),(1528,1117019163908300858),(1530,136355684073591),(1533,74962330121229603585056975),(1535,1117024656970113136),(1536,1080990362393010288),(1538,1089997567486255182),(1540,1040450275608486038),(1541,481918149437284378),(1542,8412692695292820635790),(1543,69823878775441777262977166),(1545,119310837670039),(1546,1040455771018895529),(1548,126458199466090),(1549,1080990368768385136),(1550,8523269561548874596490),(1551,8523422700980246069387),(1557,136353804115984),(1558,102262970753082),(1560,117655865213017),(1561,7158178974346951868550),(1562,74962256293718160435437736),(1563,1040432681274704047),(1564,133056342933615),(1565,138553901154415),(1568,126456320352314),(1569,15435948122),(1570,1090003065380651154),(1571,968376736504209471),(1572,15436726383),(1573,3947959048583220944913),(1574,2914864813214439653393),(1575,968376736571383955),(1577,1085468127255666827),(1578,1094492919300546707),(1579,102816619479187),(1583,8929174493463661822102),(1585,932341339932147846),(1586,102814740168732),(1587,1080966725309087856),(1588,968376736504135827),(1589,968374536943911051),(1591,1116995522328051832),(1593,15435948096),(1596,9150670554527931424966),(1599,1085468127255675049),(1602,13825335399),(1604,113812742193290),(1611,594267438040160716415503294478),(1617,73450656225275166661820566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c61c821307fd 0x8fc1e48686804f 0x11e51281de805b 0xfda028c0610b75) (w 0x39c0828b7d056a 0x1e2c24d409d986e 0x124035809d014f 0xaba04ec56906ca)) (q (w 0x9342e285bb1432 0x1aa2059c56916fa 0x6ac04e844905a2 0x17141ba804900d6) (w 0x2714059409d86ca 0x2b7404e848f0de2 0xd94073804d0292 0x304c3f9409d8ad2))) (q (q (w 0x16f2059cb7d01ce 0xf5405989c513ae 0x1ac0d584490d52 0x9c2e283750092) (w 0x2ce2b480e706ca 0x4463f1868b1459 0x23e4059808107e2 0xc0058039007a)) (q (w 0x2740aa896717a2 0x1a9c07385c11016 0x2760fb856906ca 0x172c282832b0419) (w 0x28444ce81d90b7a 0x472059c5b9022e 0xd408841538ed2 0x54c54f803d07e2)))) (q (q (q (w 0x217c05986a7020a 0x2743698b05003e 0x9c1b28b7d049a 0x1e62082c56901ce) (w 0x7645e88a0f153e 0x217c36980e70b82 0x15a41b2809d160a 0x54c01c81048223)) (q (w 0x2c1442f80b30222 0x93401380e7013a 0x2762b4836516fa 0x15a404e80550e21) (w 0x2040b58a0f0d32 0x1cbc07381510b72 0x15a404e83650776 0x16ec2fe84e28167))) (q (q (w 0x1aa404586b900b2 0xdd40d580b30892 0xd941dd8b7d049a 0x15a404e8711009a) (w 0x138c2fe80508167 0x1b4c0cc847d0b8e 0x54402680b3135a 0x2df4126809d0e22)) (q (w 0x15a407385c106ca 0x15a40738afb00a3 0x30dc0c1847c813b 0x3fc57140b3960a) (w 0x49c0288175182a 0x39c04e81550e22 0x28641e041058ad2 0x16ec3458a2d06ba))))) (q (q (q (q (w 0xc01c87730f16 0x1c4408281090b8a 0x120c2b480e7013a 0x5b450781830da6) (w 0x1c440aa8127020a 0x15a407385b9013a 0xa0c4c2405180a2 0x41604f8524813b)) (q (w 0x27141f0814b01e9 0x141c24383650a26 0xf7414c411186ea 0x145425184370a26) (w 0x141c28785090cf2 0x49e28883330a32 0xec09389bb0a35 0x144421b851307ba))) (q (q (w 0x146a093c3330a32 0x85c2824153936a 0x56408880f500d6 0x25644a3814b011e) (w 0x1ad45fd89c509fa 0xccc19883fd06ca 0x303c026828d0076 0xcb418e81270d76)) (q (w 0x143c28387ad0a12 0xa943a484fc8223 0x11a428d41798a12 0x14120efc519093a) (w 0xa641ea85150c9e 0x5e4280843b03be 0xa3414e8111004e 0x1eb428981270d76)))) (q (q (q (w 0xc7401d83330a32 0xcb428785070a12 0x146c000850c8223 0x49e012850308d6) (w 0x11b42358153004d 0x144c1ef83330a32 0x1b920a9c1270222 0x14642348027086a)) (q (w 0x54c28183df0666 0x5e603585130222 0x54c281875b09f5 0x144c088850d050e) (w 0x1412088c1790a36 0xf7424d4153842a 0x127428884370a26 0x5e6093851b0a32))) (q (q (w 0xd6c53c82e50061 0x1e2427e41df8f6e 0x5fc28641f9929a 0x143c0ef806b076e) (w 0xf8c28d81110a0e 0x14120efc5110a12 0x2d4488420d8e96 0x5e408881df05fe)) (q (w 0x9040fc891083bf 0x13f20fcc5070a1e 0x249415e805709da 0x44433581f90496) (w 0x143c0ef850705a6 0x136c25e421382f2 0x8ac23687ce8457 0xbec182828908c6)))))) (q (q (q (q (q (w 0x4440ef87b70426 0x72c106421382f2 0xa9c01d830508c6 0x1402115c1110f6e) (w 0x1f8c27f84b70bae 0x24940ac82bd009a 0x84c115824b069a 0xb4c33581f909f6)) (q (w 0x14440bc81df0f6e 0x146c08885070a1e 0xb4c12d803682f3 0x77e40f8504806f) (w 0x1d7c013890f0a32 0x143c1ad84fb0a1a 0x7e608881790a36 0x146c28c81df004d))) (q (q (w 0x410641df89f6 0x2ed40e5851b09f6 0x1434088817903be 0x144c471850c83bf) (w 0xb9418d824d0a12 0x7e416182e103be 0x141c2878179006e 0x77e23481798222)) (q (w 0x1af446a82770545 0x44453c81df05c2 0x7e60bc85070a1e 0x143428981270fa1) (w 0xd243db850900d6 0x5e428883b703f2 0x14020fcc1df0222 0x21404a80d5067a)))) (q (q (q (w 0xd9412683210726 0x29e4482851311c6 0x143c0bc88e50d7a 0x7e401b850903be) (w 0xb0c28685070222 0x241428c843506b6 0x143c47286bd14f2 0x7e408881790a0e)) (q (w 0xde09381df004e 0x140c2808c471741 0x13f2093c02502a6 0x31120a9c2c711de) (w 0x143c27e89a508ce 0x44418f8321006e 0x5e628080950dc6 0xf540bc892d08a5))) (q (q (w 0x145403581270a26 0x1b8c0a98511006e 0x54e0888501012a 0x9c1ea84410935) (w 0xdc28a846d0a26 0x54e0a9806b024e 0x49c01b897b0a29 0x5e60a984ff00d6)) (q (w 0xedc5f284670641 0x13f444a851102f2 0x5e64e181110142 0x2a6403189410acd) (w 0x14420efc3090cae 0x18c4a081f9896e 0x141427f8161000a 0x140402680370a2a))))) (q (q (q (q (w 0x270c0bc80b103be 0x13f2106c11102a6 0x5e4058820d0cae 0x14020bcc9c30222) (w 0xf6c47f41f983f2 0x2b402b85090592 0xb24032420d8146 0x5840fc87df0a12)) (q (w 0x2f9424d40658a0a 0x19402985090fbe 0x1ac093803f0082 0x10601b851507b6) (w 0x49c0d9846d03a9 0xb2412e40658a02 0x10414180650a12 0x10601b851507b6))) (q (q (w 0x1442032c1271899 0x19428487df0ce6 0x14040208109007a 0x28c26b820d154e) (w 0xf6c0b081790006 0x1454088815309fe 0x1062828127006e 0x145426b836b09f5)) (q (w 0x140c282806b006e 0xcac30a40378082 0xc3c18882df0a1a 0x11b40134065849a) (w 0x54e1fe846e824f 0x173a0bcc2d30579 0x75611782310ce2 0x10c20fcc469004d)))) (q (q (q (w 0x8361d7824104ee 0x1a32109cba30715 0xc9435f422b8666 0x94634281b28463) (w 0x1dfa12cc2ed18dd 0x172c0ff82a70076 0x18da12ec06100d6 0x1c44139c62f07ba)) (q (w 0x1ac153803b0936 0x2840c481fc8533 0xa6402c805f09a2 0x26bc0ab429984ba) (w 0x1664153803b00c2 0x9740fe81770532 0x17c5818b7884bb 0x23440a5899e853f))) (q (q (w 0x8400185e30142 0x52c12c896b04ba 0x97405088d10532 0x4a40ab42598bc6) (w 0x974050825916f2 0x18405880850253 0xa7c26842598142 0x4a404286e284bb)) (q (w 0x2fd2094c25904ba 0x166212cc46d0e22 0x16412c825d8cda 0x11b44c840598252) (w 0x134214fc1290533 0x2fd402f80e718d2 0xa7c23682590806 0xb5a02cc12900b2))))))) (q (q (q (q (q (q (w 0x62c52e84d1011e 0x4a63428bf50cfe 0x31a426883651301 0xa6423680e70806) (w 0x962094c0590252 0x4a612e812900aa 0x96632280010c29 0x126a12ec05b097d)) (q (w 0x11ac12c41298252 0x1ac02c876f0252 0x5fe035817e84b3 0x1ac30a80010251) (w 0x246202cc0591326 0x22c3698259029a 0x8542cc81298312 0x16c02a84d10b96))) (q (q (w 0x16c09484d0842b 0x1f4430a412980aa 0x18dc09485990cda 0x1ac03085f5042a) (w 0x85603587d08253 0x95212cc2d9004d 0x1ac18342558696 0xa7e00085b68533)) (q (w 0x16c2053c06b014d 0xa962db85af139a 0x26a2157c69d0b39 0x14c58c42b580d6) (w 0x1c142f842d19286 0xb66035872085af 0x9a0c1c183004d 0x105c01342ed884a)))) (q (q (q (w 0xbde1fe836485eb 0x9a17dc411004d 0x102401342ff8826 0x89e0358226860b) (w 0xbc2114c06b0451 0x1ac22842f187fa 0xc3e0358454860f 0x113a188c06b0899)) (q (w 0xb94013433180d6 0xba6174802685cb 0x9a179c3fd05e5 0x103c01342eb85d6) (w 0xd2e20a80268687 0x11ca1a6c40b004d 0x1ac23c435980d6 0xd86035847486bb))) (q (q (w 0x9a0c5c18b004d 0x63401343658846 0x88e0358222831b 0x1bc21b5c06b0d65) (w 0xff4377437987fa 0xe1e1fe87648707 0x1a7a1c8c7e7004d 0xff446a439780d6)) (q (w 0xe7e45380268733 0x20fa1d7c8b5004d 0x1ac45443b180d6 0x9e61fe8278876b) (w 0x9a1dbc3fd11e9 0x1ac46543bb925a 0xf661fe8aca8783 0x27221edc935004d))))) (q (q (q (q (w 0xff447c43fb87fa 0x1026035888c87ff 0x2042205c3fd1239 0xff4349440d80d6) (w 0x1046035855e881f 0x9a110c06b0441 0xff4416441391f6 0xee603583b8882b)) (q (w 0x29c220bc06b13bd 0x1ac39c441d87fa 0x109603586528847 0x1cea201c3fd0805) (w 0xff45d6443187fa 0x113e0358820889b 0x2fea228c3fd17e9 0xff4549445387fa))) (q (q (w 0x117e1fe8c0488ab 0xdea233c3fd1779 0xff4374437b87fa 0x11b662a802688d3) (w 0x2662237c3fd18bd 0x328c013447387fa 0x11de1fe8af088eb 0x19d223cc3fd1015)) (q (w 0xff44c8447d80d6 0x2d605a8026890f 0x1ed2246c4ed004d 0xff437b449b87fa) (w 0x8761fe821c893b 0x85a251c3fd1099 0xff4131421780d6 0x12a61fe898684c7)))) (q (q (q (w 0x2d8a257c3fd0e1d 0xe3c01344bd80d6 0x12fe1fe8b08871f 0x9a022c3fd0089) (w 0xff449f435786ae 0x131603586668987 0xd3a14bc297004d 0x1ac1f6434f87fa)) (q (w 0x116e22d802687db 0x4d2266c78d004d 0x1064013413580d6 0x12461fe84908833) (w 0xe8a268c06b12f5 0xff436443a387fa 0x6561fe819489af 0xaaa15cc06b0571))) (q (q (w 0x1e5c01342ab87fa 0xd4e1fe835289db 0x112a013c0b3004d 0x1ac09140b380d6) (w 0x48e32382c480d7 0x19ba162c6770b61 0x169c308860f021e 0x112e21a81b287fb)) (q (w 0x6ca27ac45b04b1 0x18448044ff887a 0x2e4c01088508a03 0x299a283c093000a) (w 0xbc2285ca650002 0x16c28342f19066 0x143e62481b28a0f 0x166a28bc58b0365)))))) (q (q (q (q (q (w 0x18e228fc58d0002 0x1ada295c60f0002 0x318c2a5846b0702 0x28c63286df09aa) (w 0x88a29bc09b0142 0x11040d9453d83a2 0x14de28385368a9b 0x162c2aac3df0365)) (q (w 0x141c631854b0ab3 0x1b122aec50709aa 0x1ddc02c455f82b2 0xc0c0d280828afb) (w 0x16203ec31f00fa 0x144c0e88333102a 0x15f202cc5c50b16 0x16432d8adb1006))) (q (q (w 0x6ac589812d02a2 0x7fc31c85c5024e 0x11ac30780c503e2 0x11841a0846280b3) (w 0x67c5888637144e 0x183c062853300b2 0xb9c20586390b8a 0x14dc04681ef00fa)) (q (w 0x49c17b872f08d6 0x1bb42c5850f03e2 0x16629b855d011a 0x234376858b0a1d) (w 0x1ec3e2407d8a6e 0x251c0a6869503fa 0x234058801314da 0x106c198407b8a6e)))) (q (q (q (w 0x18e42e2812903a6 0x151c03d8395073a 0x187402c807d0a2e 0x2c40d5812708d6) (w 0x14dc2ae808d0dda 0x151c1ce8c4880b3 0xcc203ec58b0366 0x20e2dd8bc50936)) (q (w 0x20a096c315024d 0xe5403e81290aaa 0x49c05886ed0b16 0x14dc0d5808d08d6) (w 0x1ec4a38bc880fb 0x2c42a38c490716 0x11ac29b808d0dda 0x3da03dc12705ee))) (q (q (w 0x5940b4820706be 0xb6c3cd82230802 0xc1c1928271063e 0x139c2fb849b0106) (w 0x49c376858b0a92 0x6ac046812d08d6 0x162c2aa84490a6e 0xc7c17383868107)) (q (w 0x1f6c03d81b281ef 0x2c42c580830252 0x1f429b81ab011a 0x4a419980f680f7) (w 0x4b403e807b03a6 0x2c40d5812708d6 0x157402c8537011a 0x164220812680b3))))) (q (q (q (q (w 0x1ee526853e80b3 0x166a03ec3330f79 0x1634290834708d6 0x4e4356828700fa) (w 0x1f62c685370162 0x161403e895113d5 0x11ac2cd85930a16 0x7fc111407d811a)) (q (w 0x24640e5814d03fa 0x313c0238c470312 0x1ec04680b100fa 0x16629b850700b2) (w 0x1f628586c50b09 0x72c56d80450635 0x35419981b50526 0x17345c483550882))) (q (q (w 0x10403e84090b7e 0x1eac37180850016 0x564235850b024e 0x55c29b8c6b0e5a) (w 0x11602c8055022e 0x161203ec409014d 0x7ec243807d02ba 0x1b8c0208527144e)) (q (w 0x142c17b850712d6 0x154396815908d6 0x28140cc81270952 0x7fc0fe800b18d6) (w 0x14dc02c8117008a 0x8141dc8b1a8083 0x1b5a022c09f068e 0x1843ef8c63007a)))) (q (q (q (w 0x168c1ef85ae80fb 0x29e3d386e08107 0x162c11381590ae6 0xd4a07bc0d50882) (w 0x273c60f807d03f6 0x1f6005800306ea 0x3dc54f8159044d 0x1c5c2af40f78b16)) (q (w 0x121c0d9412d8ae6 0x1b14100852082bb 0x31ac44f84410b06 0x74401b41658082) (w 0x26040e884fd01ee 0x6c42a141a5811a 0x2144c081a501ee 0x162207bc041011a))) (q (q (w 0x125413541a5842a 0x7be07382aa836b 0x117c624803b0365 0x104435865c83e3) (w 0x298c1de860c83f7 0x7c462481090786 0x816131868c83e3 0x2f74235852b0365)) (q (w 0x14ac16c42079892 0x7c4103426388d6 0x81c0b885ae840f 0x7c662481f117ba) (w 0x1b8463580f70b25 0x1fcc61a420785ee 0xffc18b849f07de 0x1a9c5be847902aa)))))))) (q (q (q (q (q (q (q (w 0xd400582f701ce 0x7c2138c12b0232 0x4ac08c8039040e 0x279c370420788d6) (w 0xe40f8820703de 0x1714095846b0232 0x1dc41318636840f 0x28b2131c2f70b26)) (q (w 0xc42173c2f7154e 0x4f420d80bf046e 0x40c21f8637072a 0x3545538601027e) (w 0x171424f819705ce 0x3d45a482631052 0x18e408b823f052a 0x54c3ae83cf0a56))) (q (q (w 0x4240018035040e 0x186c0f882f70256 0x7ba05fc5570bb6 0x28b20cbc0e7133a) (w 0xe2c1f78a6b00b2 0x47423583cf05ee 0x7c405f812b0236 0x106c062835880b3)) (q (w 0x1640a382c10c6e 0x46c23583cf0c72 0xf0c30780bf023a 0xb0202cc1f10256) (w 0xe2a05fc9f1028e 0x5f427241ef844a 0x16fc10a85ba840f 0x89602c859d004a)))) (q (q (q (w 0x163211bc33915b9 0x121c10a8615040e 0x16245e287a2840f 0x8542d34263840e) (w 0x19f413182958b46 0x35402c8487044a 0x46417b823701ce 0x8b2112c1f10256)) (q (w 0xe7440c8867120e 0xf2411b8147044a 0x3c0f882f706e2 0x54c23d812b0232) (w 0xa8423f8848828f 0x8960a9814707a2 0x894086889f04d5 0x4ac08c81f101ce))) (q (q (w 0x1612112c1470a8e 0x227c0d9844102ca 0x2b74516815904e2 0xc0f882f7044a) (w 0x151c09581190072 0x81c2df4165828e 0x9943d142078bd2 0x121c10382150b12)) (q (w 0x39c44f8487052a 0x51c0b28b5701aa 0xd402c81f105ee 0x6ca0a3c12b0232) (w 0x28b40fd80f51692 0xbdc3b880ed090e 0x45c0fb800303e2 0x4ac0a3846b079e))))) (q (q (q (q (w 0x6546098af882cb 0xe74194813f03b2 0xf8407a41959052 0x42b841fb892e) (w 0x6ca103c58101ea 0x11ac103857b03f6 0x119c5318614844b 0x6540fd8225086a)) (q (w 0x8fc0b28829093e 0x11ac08b875d079e 0x4241e18003028e 0x1640f882f70256) (w 0x65c05f815c828f 0xbdc08d823b03ee 0x11ac3ae83cf03e2 0x5960958147023a))) (q (q (w 0x264c20d82651681 0x1640b2899507be 0x7dc0cb80bf090e 0x46c0f7823b072a) (w 0x1d741e781f105ee 0x4ac0a3811d08d6 0x1d7411d81970a16 0x47408d846b03ee)) (q (w 0x16609581f1028e 0x51e012829f0b4d 0x16bc2d1808314c5 0x1445b08adc82cb) (w 0xbba0cac13901ce 0x65426d82f50d16 0x1d7412286910016 0x29d424f81650332)))) (q (q (q (w 0xe401a811903f2 0x164093812b023a 0x149201ac3c30212 0x65e2e285bb030e) (w 0x3142948bb30429 0x65c38b835d068e 0x7e40a38165006a 0xf0c0848059024e)) (q (w 0x17dc39983be806b 0xf0c01a89950c72 0xd602c81f90212 0x51c0ca844f0c19) (w 0xd42d386170f42 0x49c095811903f2 0x2f5c0d940c580b2 0xd43d080c502cb))) (q (q (w 0x16409381f9028e 0x1cdc0c18a72818b 0xdc46298027093e 0xf3c0938119023a) (w 0x5920cac12b03f2 0x49c0fc81470f42 0x59602c80c5032a 0x16ea0ccc1a50b25)) (q (w 0x2d1410a85f7078e 0x69414a85ae834b 0x298c36741a5828e 0x1e2a0f7c48f0d02) (w 0x29a0f8c159078e 0x7c404140a781aa 0x1640fc8995024e 0x7c40538a9e83e3)))))) (q (q (q (q (q (w 0xf0c0f781b30332 0x47401c81190212 0x49c0fc81470256 0x59402c80c5032a) (w 0x99410a85c48073 0x7e40a3819903a6 0xe40e58195024e 0x4241e181ef00b2)) (q (w 0x16401c81cb032a 0x16340e985be814f 0xe40e58195014e 0x72c01a403980b2) (w 0x85406b8599032a 0x17d431b85b50c2a 0x51c09583cf0072 0xd602c812703f2))) (q (q (w 0xe61c784db052d 0x164c2c481870a41 0x127c01c80d70b36 0xa8409381190752) (w 0x7e41e780350eba 0x432053c0590256 0x29c2c184471092 0xea424f803907a6)) (q (w 0x1d7415081270232 0x4ac0fc83cf006a 0x72c0d240a780b2 0xbb41608a2702b2) (w 0x4641d4849f014e 0xf3c01a875d0542 0x16409381f90256 0xfbc48181a4818b)))) (q (q (q (w 0x3140788add02b2 0xbb408e8003014e 0x4641d4849f0072 0xd43ae82a1024e) (w 0x16409581f9079e 0x163406b81b2814f 0xe405387a10b4e 0x51c01a83a9093e)) (q (w 0x4643ae83cf0542 0x4ac02c812703f2 0xaf4030811a806b 0x1d74166829d1226) (w 0x1df202cc0350256 0x1dcc08e40a7813e 0xd4095805908d6 0xf3c150848a80b3))) (q (q (w 0x4ac01a805907a2 0x1665c5860e806b 0x39c2df83fd1095 0x112c30a40c581aa) (w 0x169c012805903f2 0x15340fc411988d6 0x11ac2d3802500b2 0x59606486da8257)) (q (w 0x169c02c83c103f1 0x5c42d3419588d6 0x1c744f1419988d6 0x54454f899d0aa2) (w 0x5645bf41a58baa 0x2a0c2d38025034a 0x66421f810d04c2 0x4640ec88c30716))))) (q (q (q (q (w 0x16342df81cb08f2 0x11ac30880590256 0x18340fc82f70726 0x2b1c4254199832a) (w 0x72c2df86110332 0x163423580c508d6 0x6660ca860d0256 0x4ac2c6846b0189)) (q (w 0x4320d2c1950c1a 0x1fcc19283170d7e 0x71c5a9824d010a 0x18340cc81a50726) (w 0x464095858d032a 0x4660fc82f708d6 0x4ae0128b230075 0x170c2e281070b09))) (q (q (w 0x6562a68594820f 0x16120ccc5650a3d 0x16640cc8495094a 0x6d20d2c333090e) (w 0x6660d280d90332 0x2e720d2c26b01b1 0x2f7a0dac6850666 0x4c424240d781ae)) (q (w 0x7be1db82048263 0x31c53b816b1641 0x3be1f680ee83e3 0x14a20fbc69b0a2d) (w 0x10c041878b097a 0x7ec0b5898d07ea 0x11ac1e581f707be 0x16ba021c1ab0d46)))) (q (q (q (w 0x10c29985c5097a 0x10e23581ab0d46 0x3ba0fbc395061d 0x4545ac420582d6) (w 0x171405385ae844b 0x7e4235860f0a66 0xf2c16a83f6846f 0x115c37f848484c7)) (q (w 0x1a6c03f855900da 0xfdc11b81ab0086 0x1a6c07783cb07ea 0x1a6c10282370356) (w 0x42a03fc2370356 0x12b426784c9035a 0x3be0e681cf0966 0x10a41a482dd10dd))) (q (q (w 0xfdc0ff82630496 0x3bc09a822311da 0x15042d68c4106fa 0x1fc2d0859d0b52) (w 0xbdc021844903e2 0x11c41f4846b03f2 0xf2c09080cf0356 0x16fa021c58b0d36)) (q (w 0xf245f0407f820a 0x31242ec861905ba 0x3be31483df00da 0xa3c24281ff06d5) (w 0x24541f7846b0b5a 0x10ac0ac81d10b22 0x3bc0b5816d1662 0x18a40fd837f0b86))))))) (q (q (q (q (q (q (w 0x3bc0ac8497044e 0x3be288837f0b86 0xf9c0268b3b0b89 0x138c1648a150ad2) (w 0x2a8c06941058daa 0x90c1b781028217 0x4862a3826a8207 0x1c42044c0890d7d)) (q (w 0x40a09ac6d303ea 0x14c10b410386da 0x7360e88424835b 0x2ed443381a30e4d) (w 0x89a0b6c16d02d6 0x48406c41a38396 0x6a60d482928243 0x2bbc26a82870a95))) (q (q (w 0x73e04d80a10dbe 0x18520f8cb9918dd 0x21421f8acd0c9a 0x2b320f8c1f10162) (w 0xe740f8406580ca 0x5541c5810102ea 0x40617b8061074e 0x31bc05880850679)) (q (w 0xa9c01d80610b32 0x8c414941f1887e 0x284058808501be 0x7d61c2824d00c2) (w 0x81663189e70dc5 0xbdc5aa81f103ea 0x149a080c10101aa 0x267c4b6872d07e2)))) (q (q (q (w 0x4041c4836f0216 0x1b9a080c06105ee 0x1c441d38483058e 0x1844d980e70056) (w 0x112421f80648057 0x284058800b010a 0xac06c810100c2 0x81417b8b5480cb)) (q (w 0x1542015c02b00ca 0x28b2032c6af0e82 0x40602d802b05ee 0x7f40bb818500c9) (w 0x1222032c43f039e 0x152c05b84d51102 0x7f409481850d5e 0x16c28581cf00ca))) (q (q (w 0x36421f814d00aa 0x142c090406581ce 0x42e0cf81a7144e 0xac2090cb4b0b99) (w 0x166a0c2c777068e 0x6140ee419f8516 0x142c06c819f0836 0x7fc08581290242)) (q (w 0x39c081842100ca 0x11ac015810101be 0x37e285826a80cb 0x10fc20082df0f41) (w 0x264c4ca841b0766 0x264c4ca841b06c2 0x264c58085128203 0x265408085930eda))))) (q (q (q (q (w 0x37e06c802b01be 0x1ff2080c50b0349 0x4043c5872507be 0x37e235802b01be) (w 0x42e09f8abd067d 0x37c17b81010a8e 0x135a080c46b0056 0x81c015810105ee)) (q (w 0x1c342e6402b88d6 0x11ac31341018e2e 0x942d5860b0002 0x11ac0bf85628243) (w 0x1874598843107ba 0x32c06880410d4e 0x49c305836f019e 0x108c07a417f86da))) (q (q (w 0x33c2a7812102fe 0x187409380cb01a2 0x18942a9838682ff 0x1ddc1b78249048e) (w 0x5fc29783470412 0x3440658a0f0ac6 0x11ac093860b019e 0x32c1118a0e82ff)) (q (w 0x72c09080cf01a2 0x4c431341858e7a 0x90c0ff82030402 0x614098c37106e6) (w 0x33c507817f0b56 0x238a0c2c0cb01a2 0xb0c2f58103050a 0xdc41b783f305a6)))) (q (q (q (w 0x32c06880cf0a9e 0x40c4e6861e8207 0x48438185630c3a 0x33c06880cb0c16) (w 0x187c1ea826a834f 0x153c30581210206 0x32c0678be7034e 0x6ca081c18501a2)) (q (w 0x40c30e41858242 0xf944e785ea8207 0x77609081b307ce 0x2cc430e83dd0365) (w 0xdb40ee80f50d4e 0x344065812106de 0x5bc57541dd819e 0xdb4523889d0d4e))) (q (q (w 0x7741b780cf0196 0x2cc11041f18206 0x1c0c2b1861d078a 0x4c45238625086a) (w 0x3440658a0f0b56 0x187c0bf81dd019e 0x1a9c07a810303e2 0x1e0c090836d06de)) (q (w 0x187c523889d186a 0xdb408181dd03e2 0x33c06880cb141e 0xf7430e40b38242) (w 0x72c39e815a8207 0x56e06780cb01a2 0x1f6c312843b0309 0xe2c30c417f8b1e)))))) (q (q (q (q (q (w 0x6161b7836d0206 0x1f6c312843b034d 0x5fa0d3c0b30b1e 0x1e8c2d5417f8166) (w 0x56c2c781a701be 0x1f6c06780d1141e 0x1864456818501aa 0x2cc1b6836f0206)) (q (w 0xa2a06fc17f0196 0x37c02085ab0262 0x5fc0818619115a 0x2cc2c787db0c4a) (w 0x32c507836f06da 0x2ce09080cf01a2 0x11ca065c0970745 0xbcc09340cf812e))) (q (q (w 0x37e3df86c481a3 0x40608087170b39 0x55a081c39511b1 0x9ec3a841218536) (w 0x56e3b082508263 0x54a0bfc3270575 0xf417b896b00fa 0x10418c89b10a8a)) (q (w 0x18411980750126 0x12e203ec07505e6 0x1f4172809913ce 0x8cc18e807500c2) (w 0x279c0f0407d8166 0xc7417282cb015a 0x26400f80b30466 0x8cc18e82e500ea)))) (q (q (q (w 0x271c0ad41858166 0x1d4153803b0132 0x6920adc2f70e86 0xb3c3a1815b0126) (w 0xc7417c82fd05a6 0xa9c01d807d0466 0x26203ec0b3030a 0x2b415f415b80ea)) (q (w 0x5fa0c2c07d0632 0x17400f8b9d061a 0x3640ad80030e92 0x1f416d8085030a) (w 0x1d451c835a80fb 0x1d44b2807d012a 0x1b320adc07d012a 0x6cc36c817f9072))) (q (q (w 0x49c17981f90e86 0x616153803b05e6 0xbf40c281a308c5 0x616153803b05f2) (w 0x4042e68b890ee9 0x171417985bf03f2 0x109c0c280d10b8e 0xb4c153803b01ea)) (q (w 0x6160598233063a 0xf43b080af0365 0xa9c01d84ab06fe 0x8cc4d882f905fa) (w 0x2d5c25182fa815f 0x4540aa86f502ea 0x344057871101ce 0x2b405481851362))))) (q (q (q (q (w 0xb3c18e82d305f2 0x1f4048809502b6 0x1d605980750466 0x1f6221818f0b85) (w 0x502054c4db05e9 0x2be5cb813d05a2 0x1af2068c0b30735 0x2cc33441418166)) (q (w 0x61605982e082b7 0x211a0c7c0b31819 0x2cc16e41a38166 0x69e05988aa834b) (w 0x32008c0b30021 0x2cc003400d8166 0x7760598368800f 0x26920f0c0b3120d))) (q (q (w 0x2cc4aa41f18166 0x7fe059890083eb 0x1e42102c0b30ac1 0x2cc4df42318166) (w 0x86e059821a846f 0x2c52070c0b301c1 0x2cc60f42438166 0x9260598474848f)) (q (w 0x34a125c0b30d1d 0x2cc18540d38166 0x98e0598bd084a3 0x10820dfc0b3037d) (w 0x2cc26e42658166 0x1be059806e84e3 0x7213dc0b308c9 0x2cc393401d8166)))) (q (q (q (w 0x836059820c850b 0x952013c0b3004d 0x2cc28042558166 0x2ce059816c850f) (w 0x3340ec80e10051 0x21f403a8c0881c3 0xd6a145c33302db 0xcb40c7425584aa)) (q (w 0x1732149c25b02da 0x65e153819703f2 0x6ca14ac34f0b79 0x7ec31c42978c96) (w 0x169435241fb8272 0x160c24881f8853f 0x124344858b004a 0xac616f83668543))) (q (q (w 0xaee24b84930ed5 0x4ae012812b0b4d 0xe8c22a818108ed 0xa9c04a886b03e6) (w 0x162c01285830076 0x16920c0c0490d12 0x4540a742c1804a 0x160c04580ad0a86)) (q (w 0x124344858b004a 0x7240bb827c829f 0x942c1821d029e 0x93c03382bb0b16) (w 0x16bc1be803b064a 0x169c0a382a913ea 0x43409583250582 0x16b42c585830302))))))))) (q (q (q (q (q (q (q (q (w 0x7e40a3412b804a 0x51a095c12b029f 0x4ae09581478542 0x4ac0ed837b029d) (w 0x124344858b0b06 0xa7c086414f804a 0x3740e38085012a 0x1a242c585830256)) (q (w 0x4aa0c0c0250092 0x4ae024868914ea 0x51c2d6814f0301 0x81a012c0250256) (w 0x51e012812b88d6 0x49c248814f8af6 0x1040954181804a 0x133423480688257))) (q (q (w 0xc2404a8041038e 0x15e2034c181004a 0x93c24b84931342 0x15ec2bb80690ade) (w 0x81e06a803b0302 0x15fc0428ad51741 0x124c1038029038e 0x1a42b7824f004a)) (q (w 0xec0c0857b0aee 0xb7c2ea42078e9e 0x5dc0c584d51046 0x71400485d30bb2) (w 0x1a40c086e3168e 0x87601282070e7e 0x182457689a10c61 0xa9c24b84930002)))) (q (q (q (w 0x2aac2fc424f8076 0x49c295824f0c1a 0xec24b849308d6 0x3540348181004a) (w 0x2a344a585d480d3 0x21439f899b13ca 0x104c014821d0122 0x120403481c3004a)) (q (w 0x1a6103802500d2 0x1b7c000846b0d6d 0x9405080a30122 0x28c15381ce8303) (w 0x14aa0e1c03b004a 0x26c158802508d6 0x16c0ac8154839f 0x11ac30b420781ca))) (q (q (w 0x12410382290412 0x14b401280690396 0x21a024c1c3039e 0x940c080490316) (w 0x1e3c0ab4049829e 0x18042ff835f0076 0x16c07281350722 0x15bc35589e50bf2)) (q (w 0x15ec05180a10092 0x12603481f3004a 0x4304408784ba 0x7cc01285f908d6) (w 0x49c01240e580d2 0xd7c3bd8550826b 0x42401d84d50976 0x62e3bd803a8303))))) (q (q (q (q (w 0x15ec0328c570301 0x44c043806903e6 0x19609a8025022e 0x1adc000c0010aa1) (w 0x94058846b0116 0x21c08b80650092 0x62c2b84049804a 0x49c084857906be)) (q (w 0x15dc01280490af6 0xaaa024c0490af6 0x1a40f9803b054e 0x1260248025024e) (w 0x315c2bd80010d5d 0x21c235815700aa 0x60128049029e 0x11ac2958aab085d))) (q (q (w 0xec24b849301ce 0x409380d501ca 0x62bd8147004a 0x162c000846b0a3d) (w 0x960d98001804a 0xc940fb403b9892 0x19612d83128093 0x88a034c6d301e9)) (q (w 0x21e00085c7058a 0x180a072c1390e55 0x4d622386c7091a 0x10420a3c3970c05) (w 0xdfc012414f8002 0x62e000853c8303 0x1a63258ba500d1 0x1a20e1c001072d)))) (q (q (q (w 0x1bb406f40698002 0x73e084828081bf 0x171a0f9c0e709d9 0x7e429a863f1086) (w 0x40f985950a2a 0x1d0a0fbc74306fe 0x37c2e340338066 0x11f403140df8002)) (q (w 0x16c416280df0c96 0x22c2e380b10066 0x12f2019c00b000a 0x81e2e380df83a2) (w 0x73407a421d8b2a 0x44c2b642298002 0x18403986c10056 0x8a409c85470dda))) (q (q (w 0x165410e85b10b8e 0x145400580050066 0xce0fb84f30a6a 0x436281cf1635) (w 0x165403485c7058a 0x1dc63385b1040e 0x14d4019809b00e2 0xdfa019c515000a)) (q (w 0x72c212406983fe 0x194440d885b00e7 0x171c03084f301ea 0x1a40008033011a) (w 0x1a62a38033011a 0x7440e7c4bd0a69 0x171c28a80690b2a 0xcc020874280d3)))))) (q (q (q (q (q (w 0xcc03485b08067 0x1a600081950067 0x2c51a81cb010d 0x85a043c06903ca) (w 0x1dc345804d0f7e 0x171c01980050e56 0x13ca0cac00101ea 0x65440d885b00e6)) (q (w 0x1a42e3808701ea 0x1fc40d940698002 0x1a4175881b08b6 0x85a034c0010066) (w 0xcc0124073809a 0xebc0e581ce810f 0x180c2e38087087e 0xe5c2ca419580d2))) (q (q (w 0xcc0348603032a 0x51c2ca40698002 0xcc034808b011a 0x110409a40698002) (w 0x11f4031868a826b 0xeec18f8c0100f2 0xb14034800b000a 0xcc01285c703ca)) (q (w 0x1efc11041478116 0x2ffc0eb81f301ea 0x51c199863d0ffe 0x942e381e5058a) (w 0x51e00085150066 0x7cc07a8bd903d1 0x51c3018c1b087e 0x79403485f109e6)))) (q (q (q (w 0x401980250b8e 0x2f8c175828880d3 0x920a3c5950882 0xcc0348595026a) (w 0x180c21f81268067 0x77a034c0330b62 0x51c0588bff0666 0x1a40468041024e)) (q (w 0xcc2d880a10016 0x40a14033810e 0x1a6000813c8083 0x89a043c0010289) (w 0x436241358002 0x50e0008222827b 0x1d2a0a2c001036d 0x410a41478002))) (q (q (w 0x6ce00088a2832b 0x273207ac00101e9 0x413541b78002 0x77e0008880839f) (w 0x129a0f2c0010845 0x416c41f78002 0x85600084d0840f 0xa9210ec0010571)) (q (w 0x415a42218002 0x48e00081228447 0x4b20aec00102b9 0x4057412d8002) (w 0x89e00084fe815f 0x67a114c0010ec5 0x42a6419f8002 0x60008296849f))))) (q (q (q (q (w 0x9212ec5470049 0x6ac098426b87ce 0x35e0d580d68263 0x274a13ec4390741) (w 0x10f42604281887a 0x9c61698270852f 0x1032076c0ed01e5 0x3ce29984f102be)) (q (w 0x5d214fcb1d0049 0x114401242a18946 0x31e06380f0854b 0x3c62ca89fb0b09) (w 0x285a154c3d50a65 0x18da155ca9f15b6 0x164c2e285af16e6 0xd2c14442b18c72))) (q (q (w 0xad601080970392 0x25c15a83330641 0xc8417280d0856b 0xbd401284430c12) (w 0xe5422e84590502 0x18c431c83f707ea 0x6f406a84db1876 0x5440dc89610032)) (q (w 0x7640ed856302d6 0xb94418840681a3 0xf340f0831f069a 0x17940a880d1037a) (w 0x191422186090e8e 0x3460b58631086e 0xfd435b845d0775 0x5ac0688035022a)))) (q (q (q (w 0x182415a81db0ac6 0x18c421b86450886 0x15d400640d18e8e 0x3442368a9118a6) (w 0x18242f282b50072 0x10dc32287470886 0xddc15640d18c62 0x72c0a141518082)) (q (w 0x28c09685cc8373 0x30ec0688024825b 0x16dc206853a81a3 0x3d427c85cd02be) (w 0x13d2068c12701a2 0x56409a42ad8116 0xad65cb8024826b 0x9215ccb490049))) (q (q (w 0x25c0fa42bb8862 0xb063e985c4812f 0x115c0d784470329 0x6442a582f50866) (w 0x15440a680cd0382 0x2edc1c9811d09aa 0x14fc05e81f9137a 0x2e411e822f0466)) (q (w 0x51410887948323 0x5f4220810901aa 0x5141178392828b 0x14fc0c880b9017a) (w 0x53439441458a86 0x47c0d580b9028a 0x161c5be811e828b 0x2e411780bd028a))))))) (q (q (q (q (q (q (w 0x6460ea85de828b 0x2df407a81e50f5d 0x49c26a80bd045e 0x6520f2c0b9028a) (w 0x7042a581270882 0x26f41c984d5029a 0x51405c822f017a 0x2f62a881e50a7e)) (q (w 0x12ec07a83e5044d 0x49c08f4145817a 0x5c42a1411f828a 0x2e44d985ce828b) (w 0x8ac2f1411f823e 0x8e422184370d56 0x259a0b8c4bb0466 0x161a063c11d018e))) (q (q (w 0x79622184450f5e 0x47c1f180250976 0x4c05c80bd0976 0x9205cc99d14ba) (w 0x78443340bd886a 0x6744d6411f868a 0x13943ce81ec833b 0x846336802483db)) (q (w 0x8ec1848553035d 0xc842618322835f 0x4c609880248457 0x92119c0050455) (w 0x259c07a423997a6 0x55c07f82628477 0xd9405440ff82aa 0xc6a11ec2e50153)))) (q (q (q (w 0x1d63eb825300ea 0x3212129c24d04f9 0xa3e1ba828f0f6e 0x3d2161c3d50049) (w 0x44c07a416b82d6 0xb165c38bb48227 0x362163c4030049 0x80c0c542cf839e)) (q (w 0xb464b080f48317 0x30d216cc3a901e9 0x25742c842dd88f2 0xb861ee859285bf) (w 0x14d2003c0071459 0x3fc4d642a98552 0x18fc1ea863881ff 0x164c0db859485cf))) (q (q (w 0x21c258804085d7 0x21e23e80f48083 0x3fe073819d01fd 0xbb60e581010285) (w 0x4e4028802703f2 0x224414e81b285df 0x140a0d9c2d30ce2 0x134114427d84fa)) (q (w 0x8a61c982bf01aa 0x1260b6804907d5 0x114a14ec16d0219 0x1482179c40305ee) (w 0x137c0b482f5881a 0x196032816c82d3 0xbe641c879b0b35 0x165216ec2dd01e9))))) (q (q (q (q (w 0x2df407a42238446 0x1c4401e896685f7 0x17344ec85c68607 0x1642183c59d0b8a) (w 0x1a1401242e185c2 0xc3624c80f48617 0xb4c3d8866302f1 0x60c06e8204861f)) (q (w 0x1d520c1c1c5038e 0x2af440c8bb50166 0x59e1ce822d02ce 0x19620e3c2f70d4d) (w 0x23c12c420583b2 0x784257831e811f 0xcfa08fc345023e 0x76c1bd422d866a))) (q (q (w 0xe740cc81a884b3 0x664162859a8623 0x81e10385b4858b 0x1162f780450a51) (w 0x9f6086827d0b69 0x1162f480450bed 0xa760cc843f0539 0x3d2022c0450b45)) (q (w 0x58c29443138fc6 0x1b1c13f816d01ea 0x111c086852309b2 0x37606e80f4862b) (w 0x3d202fc05f01e9 0x4e4031405b80b6 0x5560aa80f480c7 0x5ba08dc1390235)))) (q (q (q (w 0x55c07a416f8272 0x45e08b80f482af 0x1942073c0e701e9 0x15407a43178272) (w 0x5360a680f480ab 0x3d20a5c14b01e9 0x52407a406180c2 0x45608a80f48293)) (q (w 0x1cd218cc1390e85 0x107c07a431b8272 0xc8e09c8754863b 0x3d2193c7a901e9) (w 0x4e41fd432992d6 0x7c60f880f48663 0x3d219acacd01e9 0x4e44de4339931a))) (q (q (w 0xd0609c89c6867b 0x3d21a2c9b301e9 0x234407a43499436 0xd3653a80f48697) (w 0x3d21a7ca9f01e9 0x292c07a43538dda 0xd6609c888686ab 0x3d21afc96d01e9)) (q (w 0x1c4407a436193e6 0xda636080f486cf 0x3d21b6ca9b01e9 0x1a9c07a436f882a) (w 0xdce58580f486e3 0x159a1bbc1391641 0x31fc07a437b8272 0xe1609c866086fb)))))) (q (q (q (q (q (w 0x3d21c4cc6b01e9 0x4e4415438f98a6 0xe4e09c87708723 0x3d205cc0b901e9) (w 0x4e42ad4397901e 0xe8609c87008737 0x3d2069c0d301e9 0x15d407a43a3933e)) (q (w 0xea636980f4874f 0x3d20dfc1bf01e9 0x4e407643b3960a 0x7609c801c81db) (w 0x3d213fc27f01e9 0x12d407a43ad875a 0xeee25080f48773 0x84a1deca3d01e9))) (q (q (w 0xa6c07a42138272 0x4a609480f48537 0x48a013c02701e9 0x2cc07a41238272) (w 0x4e614380f48167 0x3d207bc0f701e9 0x2fc07a4225844a 0x3a607480f4817f)) (q (w 0x3d2143cc6301e9 0x256c07a43bf9346 0x7ce0f980f48787 0x3d2150c2a101e9) (w 0xaac07a412d825a 0x31e06380f48557 0x3d20cec19d01e9 0xbbc07a41c7838e)))) (q (q (q (w 0x96612c80f485df 0x3d2090c12101e9 0x3fc07a43038606 0x60e0c180f481ff) (w 0x3d2065c0cb01e9 0x86400340f583da 0x70e0e180d8800f 0x3d4042809b06a5)) (q (w 0x5c2cf40f58362 0x6c64a78504802f 0xd6a0f6c2150b61 0x37c29941418282) (w 0x74428840df8a26 0x171c16185c48433 0x29c15442c38882 0xb0c12783630232))) (q (q (w 0x171c0db85c4814f 0x29e05381528233 0x7e20dbc3190049 0x88611082c3814e) (w 0x1d4418a8c2d14b1 0x6ac16185b70442 0x8862d8859d0b5e 0xc1a18ac41902d9)) (q (w 0xc1e110827f0586 0x37a0c5c18b0a25 0xaa404f83470532 0x94173820300b2) (w 0x9fc16183070442 0x4f434e40598442 0x1640fc8b430202 0xd4a02cc221014e))))) (q (q (q (q (w 0x1b42053c061077e 0xb4c1af80d9049a 0x844639878b0092 0x6ac17b86a30a0a) (w 0x7e42e5805901ae 0x16406b85c5043a 0x35e07b81388093 0xd7c281825301b1)) (q (w 0x310404182d301ae 0x1240d585b5040e 0x3d207bc2f700b2 0x312403081d302fa) (w 0xd441e140f584e6 0x74c07b80590086 0x1240e981350092 0x93419280888087))) (q (q (w 0xd7c12a851901b2 0x10c4c982d301ae 0x1640d5824f01ea 0x7e407b82f70092) (w 0xf8406f85ae8087 0x10e02180490422 0xc02024c21d0c6d 0xe2c1bb821301f6)) (q (w 0x24dc2894089873a 0xc941998c4301b2 0x4c407783dd051e 0x7e402180590356) (w 0x1fd40d281a881af 0x6ac06b8489073a 0x10e021805907d2 0xeb400b803d018d)))) (q (q (q (w 0x2c740d580610626 0x1640988c4905a6 0x35e0b58406802f 0x10b203fc07f1815) (w 0x122401782370666 0x70a06fc39d07d2 0xe7c0c281a71092 0x122402181ab049e)) (q (w 0x16400b821107d2 0x29c4f3823a81df 0x3d65b98992814f 0x9f207bc3e10561) (w 0xb4c15f8293049a 0x3bc00b808300c2 0x4dc29240fb80b2 0x17342df806102f2))) (q (q (w 0x3bc02180590f16 0x1914080819e8263 0x29a09cc0430356 0x5e415f892f0a3a) (w 0x6ac03082d30526 0x3d402c80170086 0x3bc07d81310272 0x10c07781ab01ee)) (q (w 0xe744978312814f 0x5c02c804305a6 0x62c2d740f5814e 0x3d41f081fb0b8a) (w 0x37a07ac0ef0086 0xbdc08583330166 0xd5c5af8a168167 0x26543c580830166)))))))) (q (q (q (q (q (q (q (w 0x29c1ce80f51692 0x164021801701de 0x11440c040178356 0x16606383288087) (w 0x1aa041c225037d 0xed43e1406b97a6 0x7e42cd82eb078a 0x16542c9806b0a42)) (q (w 0x20a035c0170b06 0x19e0d2829100ce 0x19c11f89250e11 0x9c406982bf057a) (w 0x54c0e0830d02ca 0x9c40a0406784b2 0x11240d7833307b2 0x18403382a4814f))) (q (q (w 0xe8a033c06b06fe 0x92406d40b3904a 0xd1422d8095050e 0x9413d867e818f) (w 0xd4c0ab836d037a 0xda4025803d051a 0x1841a280c70956 0xdfc035830d00ce)) (q (w 0x12c14e80248097 0x1632033c01712d2 0x7e4063c59b1466 0x1484100859300ce) (w 0x5c2c285830b2a 0x37e17b82dc80cf 0xd34077c2ff0765 0x4541508175182a)))) (q (q (q (w 0x1840ab823b02aa 0x12e025806701ce 0x16442c984170b05 0x5641554067802e) (w 0x166419c82f9023a 0x3d600b85830b0a 0x5dc489823d0461 0x2e740f881e700b2)) (q (w 0x80c1708587004a 0x4242c285830b36 0x18414d803501ea 0x5c03381f9075a) (w 0x9540a940358096 0x5c025819905a6 0x4dc2904035806a 0x16342cd805982f2))) (q (q (w 0x160c01a806103f2 0x99201ac04b002e 0x484168836d122a 0x12ac05983ab007a) (w 0x1b7201ec04b061a 0x4cc069828d040a 0xb3413780d7057a 0x12c01e806f065e)) (q (w 0x11fc3db403d861a 0x36c106813307e6 0xd7c0168291071e 0xd402582d302f2) (w 0xb60a9834500c2 0x9640a9803d00d9 0xa9c0308345005a 0x20a016c0350096))))) (q (q (q (q (w 0x12c1c7800d02d6 0x1be17480a8807b 0x8c406b82d90021 0xe4009818d00de) (w 0x12c0fc830e80df 0xe401e408380c2 0x20c1d2806f050e 0xb601a804b005a)) (q (w 0xf61a783f10639 0x132c01e80610475 0x12c17b8371138a 0xf601a802d01ce) (w 0x144030813502a9 0xf401381cb01ce 0x9e01a804b005a 0x1a2c07280770661))) (q (q (w 0xc5c1eb402d812a 0x20341364035804e 0xf41f681ec807b 0x201c1b5403d804e) (w 0x12e3ff8bf102c2 0xd60138035007a 0x5c2c883e50615 0xa7c013403d804e)) (q (w 0x1ec02b830e80df 0x114433f81f908b6 0xf401a801700de 0x25c33f806e806b) (w 0xd601e803500ba 0x96c35d809d0451 0x9a01ec10f07c2 0x934114406f842a)))) (q (q (q (w 0x1de1f082f71572 0x36c15f80851659 0x17436e408380ae 0x25422d824703fe) (w 0x160c1f68592810b 0x1a204ec027002e 0x9c18c82c11686 0xbdc23c808101aa)) (q (w 0x205c28a4069806a 0x1fac0ad40a98656 0x9340548ab881a7 0x1a4020804d01a6) (w 0x20408680d5018a 0x11e4013831900ca 0x10604e803505ee 0x9c032c21d0b5d))) (q (q (w 0x954192807680d3 0xf408681530b7e 0xd416980270b8a 0x4440eb81b2807b) (w 0x2ae4307407784b6 0x2244126802507c2 0x1dc086833b048a 0x54c12a83250d06)) (q (w 0x1041698069007a 0x171201ec035004e 0x1e1c31c404180fe 0x194020802507c2) (w 0x9c01e81f90202 0xd0201ec0270092 0xcb402e8315010a 0x10e4086816d0526)))))) (q (q (q (q (q (w 0xf401a8027086a 0x7e4042817e8083 0x12631e82f302c2 0x256429c81590819) (w 0x20e2032c2d30806 0x80c441835d0566 0x1940fc80850d9a 0x16642e5804905a6)) (q (w 0x5c01e80410b6a 0xe4a01ac035004e 0xf60cc82f700da 0x15aa020c3c10b85) (w 0x6ec18f40498202 0xd94231823d05ca 0xaf2032c1dd03c2 0x53c3194069925e))) (q (q (w 0xb2037c06f0c56 0x170c0b0809500e6 0x1bc21e8c010862 0x19c1d28027062e) (w 0x24c0fa402d806a 0x7e42cd406f80ba 0x160c2ca8b8500e7 0xb401380170b0a)) (q (w 0x1fe04a881a80ef 0x216a040c1b7004d 0x21403f82f7147e 0x16441f2823880ff) (w 0x36a042c027002e 0x1ebc03d8065059a 0xe94184809508b6 0x106020859c80cb)))) (q (q (q (w 0xa2407283430345 0xe94199809500ea 0x43403e802480eb 0xb403b81f900ea) (w 0xb601a8027062e 0x9c2e183e50081 0x2b40ac82168083 0xeac0c784d3009a)) (q (w 0x54c03680a7066e 0xe941698027163a 0xd404282a70082 0x15c02c4041805a) (w 0x1b42c6853f0b36 0x2e740da806f091a 0x160c2c883e5004a 0xd41538027002e))) (q (q (w 0x27b202bc041005a 0x24bc3db839108ba 0x9a441b820f009e 0xe940fc83db00ca) (w 0x754169804100ae 0x9c1538017005a 0x10fc040402d806a 0xd4016828b021a)) (q (w 0x14840b0840c8083 0x16142c1859500af 0x1ac202cc027002e 0x7e4032c5b7185a) (w 0x7dc157406d8082 0x10402c81f90202 0x1f0441c4059805a 0xabc01380590c7e))))) (q (q (q (q (w 0x166036804103f2 0x7040b0810f1585 0x1b402c85df0bba 0x20424781f9055e) (w 0x5ba020c0270082 0x5c17b803d10c2 0x20641538b6b004e 0x10401a802d05a6)) (q (w 0x3e418289f0807b 0xf4191816f144e 0x1041698b6b1032 0x9e01a8027005a) (w 0x2541ff80e708ed 0xdaa016c0270196 0xd601385a30326 0x201ec3c10c55))) (q (q (w 0x15405d4001804e 0x10607f83a900b6 0xd9c08a8b0d01dd 0x16651683b900aa) (w 0x9c2dd81970b39 0x1d604a804080db 0xd3c0aa805b098d 0x192c11340778066)) (q (w 0xb2447f407d804e 0x25414484ef00f2 0x942188333005a 0x5c03e85910bda) (w 0x10e02180270c96 0x192c021803d0b61 0x1a14111403d804e 0x10e01380170b12)))) (q (q (q (w 0x1ebc06080a50779 0x26ac275407d8612 0x2040fc812c8103 0xab4406807d0712) (w 0x19fc3e587ff17e2 0x9c02180010d86 0x7e40784043807a 0xd52042c03d002e)) (q (w 0x7e415781010372 0x212204ec03d010a 0xccc05a80950d2e 0x17b40408c1a814b) (w 0x43460c8be90886 0x1941578003014a 0x214000802703f2 0x17b2021c03d0086))) (q (q (w 0x30645f484430102 0x2740478033021a 0x7e415780650086 0x401e8085004e) (w 0x3c0098170807b 0x9c000803d0012 0x11dc01083fe807b 0x9c04a83a10456)) (q (w 0xf402587ca8087 0x1c642b5404b8002 0x2e9c164815080cb 0x171c2dd85c309c6) (w 0x2165a180270c96 0xc8405287530e99 0x110c0868333012a 0x10c2047c027087a))))))) (q (q (q (q (w 0x19404240438086 0x1ac000804b011e 0x12c047862b007a 0x37c000c06b0002) (w 0x12e013825c807b 0x9c2d181ad09c1 0x31c2c9406582c2 0x121c29081f90402)) (q (w 0x1ae00b85850b06 0x1b6461589ab0d99 0x7cc0fc8041012a 0x12c0358051007a) (w 0x1d45f5403d8002 0x5c01e85950066 0x160a01ec04b0002 0x15e00b858500ae))) (q (q (w 0xe0c035c06d0b7d 0x254032406d8096 0x15e02b848f0db2 0x1362032c40d0a65) (w 0x1942b582011896 0x1b402b8161006a 0x325a01ac03d0096 0xd42e38b4305ae)) (q (w 0x12c2478027007a 0x16140b48582806b 0x11bc144403d802e 0x401e809501ce) (w 0xd4025843f021a 0x161417a8582807b 0x18c4f44057802e 0xa24178800b00f2)))) (w 0xf45a18057012a 0x10fc0868333112a 0xd40258001004e 0x7b)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16108011706),(3,69823362217048873356296358),(6,98967590600843),(8,98967590600851),(10,80273610948624),(11,1523767),(14,69823804979453883109933103),(17,7896138809285666750528),(18,966766),(19,1695930),(20,1121499123901980838),(21,8523359635189950996526),(22,7932937721840910884910),(23,9187564043226314358960),(24,8486475169637500330190),(25,16107331696),(26,136355549561018),(27,1761304),(28,1121528810648805490),(29,15436726390),(30,1080970575680004209),(32,8523269560996904189998),(33,8486340044050385494063),(34,138552291049550),(35,968376736503873600),(36,1135009368262582319),(39,72846267097939447303913648),(40,127005874454574),(42,9597706286),(44,338959623252578741754797121917922753527854),(45,9597673518),(47,113809051148334),(48,13892706350),(49,927820147581829167),(51,126456320934003),(52,9298244508217119465614),(53,12483182656),(55,14430101639),(57,100063880560694),(59,1080960678733152302),(61,968354193495605302),(62,74961333753828849742856238),(63,9187518998432672309395),(64,4612194984014454988859),(65,7674777856210016862295),(67,69822218266651494795665454),(68,75264524642109965886472239),(71,9187514478888515199079),(75,968387731620216967),(85,4612203982418153283610),(87,8486430115488411803690),(89,69521130766627922687082542),(91,873790146729820294),(92,64986515114352048893673518),(93,873796743799586950),(94,8121114734),(95,76171514199764864320495662),(97,873793445264703622),(103,968387731620159603),(104,1135039612684566642),(107,75264524556531677361709102),(108,14362787926),(110,100616656707630),(112,1121499123834855559),(115,127005875298350),(116,127005002620974),(118,9298244480726576709679),(121,58278478831663),(129,75263601782422196737163319),(130,80273946320960),(131,8486321992267473616943),(133,623997044324473768516387455091),(134,14362820694),(137,102815948431406),(139,102815813951534),(140,131949784907840),(141,94569476735023),(143,41875732783973081597015271591294189683),(145,508967234186821646),(146,68723839311888),(147,1532018),(148,1116995521522630702),(149,14429937710),(153,126458401448087),(158,4362567728),(159,75264524642109967228846280),(161,4362567736),(162,6862846396840845164654),(163,68723839270941),(164,97318255845422),(165,97317987409966),(166,94019452526638),(174,136351656599662),(177,4169446089253156413457),(179,9187564043226314358990),(181,132503030833198),(183,97318323159087),(185,126451555524672),(189,3947959048583220944910),(192,16108011638),(193,6789226072424991047726),(194,132505379938498),(195,4612167953620597694493),(200,13087146062),(202,64878367432783),(204,119309226369078),(205,1116958682648027183),(206,1040432131384459310),(208,6040264759),(209,9187577558973267239112),(210,136903761952962),(215,14430003320),(216,544998782669422614),(220,12415672380),(227,1044962119424827438),(230,292764215503167505),(231,7718420567),(239,563014832191529039),(242,13087203431),(244,355820107844632593),(245,113809789468807),(247,69521204589671502216544371),(249,1040432129102463022),(252,2072690),(258,1121514516997644435),(261,9335174030111239102680),(262,74962293196215707743305896),(266,7919771695),(267,55313890766023093968560142),(268,1035883993750773815),(269,842273747646120104),(271,126458199392320),(277,968382781603332211),(278,9298280541962410467443),(281,968382781603242099),(284,126456051949678),(289,98967590625448),(293,968387733029568659),(296,9187564034978970435768),(299,132505044328583),(300,9187316318854703898670),(302,16107815030),(303,117661637206151),(305,98967926169768),(307,69521204589668203077492890),(309,7919493167),(314,4169446095851635728398),(316,1135044009322422387),(320,4243246591743059877926),(322,9187564043223227007144),(324,136903627784342),(330,963883577672990746),(331,4243215057748434214934),(337,132506722214096),(338,136354877825134),(342,1035946124077326450),(346,126457662586927),(347,1121528813870080169),(348,13825392687),(349,126458199433326),(354,5111783787106088913473427139420214),(355,136353804083310),(359,117659958927470),(360,1085462629361762350),(363,1080977167783157775),(367,1035941176207597622),(369,75264524642109966758838415),(374,138550948864065),(375,8892371077308789702702),(376,1080979922871271539),(379,1859699),(381,1040455772025577518),(385,69822956298608908063326254),(386,16443531378),(391,9298276038363789779086),(392,76473745654668518660923446),(396,16107036719),(397,1035920284480225327),(401,101716705247279),(403,103915459821614),(410,113812742160430),(414,8523413684433464639535),(415,9298280541962477576307),(416,69823804979453883109654575),(418,13893132334),(420,842264400186425390),(421,7158129427602614665262),(425,113809789468718),(426,7158165463545855164462),(427,1121528813869965426),(428,9187564044321865908271),(432,72846267097939447437639726),(435,1040432130646196270),(436,8486466158035366625326),(438,576949579437753851419110195246),(439,72846303991416048709427246),(441,1040449723772100654),(444,117655731068992),(445,8486470650642897723439),(446,1085468126920122414),(448,4612167953620597448730),(450,8486344547652093501487),(451,9298280537014675341427),(454,4243233078744281899050),(455,1085468126852767790),(459,75264155630656302175559726),(460,972895731240714355),(461,8486326530504804917295),(466,136903090692231),(467,132502762119214),(471,101167351881842),(472,544999332425162777),(475,118211527385203),(477,8486434621845811585070),(479,837760800559054894),(501,1044962122311327951),(513,136353804116083),(514,126458200178752),(519,9298280537015010918515),(526,623997044287575753677247668339),(530,35737886384145),(536,126458199466099),(550,117655731068956),(552,136354877857907),(553,74962256293718162583183475),(577,873798944500670602),(590,76171514199764863649734771),(603,463901001410535438),(607,9298280537012527595635),(610,1135039051855233071),(611,1080944184179867760),(618,80273610948714),(629,563008782595481616),(638,80273610948632),(659,16107610289),(671,819735405792378934),(677,927821796849270862),(693,62126769537071),(810,34760565381070958293868591),(811,118761685377159),(815,972895731307700371),(818,563012080190742557),(831,136354878636151),(834,136354878374007),(837,118209782169742),(838,8486475169637500305608),(849,16644489273),(859,1134987379708313724),(865,1117019165250478158),(874,80273946034240),(878,7932924192900087103622),(879,102814740168794),(889,136905372786883),(893,100061397123095),(905,9187514494833112236232),(911,1116994966531817529),(932,127007553347719),(934,118210855911559),(948,16644513965),(962,3947959051882494025745),(969,7932942225992777425031),(970,10335928343),(975,118761685901447),(983,13087727702),(984,1135039611141693582),(987,132505916866767),(995,13825335320),(996,1121528812863414441),(997,136354877857856),(1018,1139547611097522381),(1019,100617260679225),(1028,4612194984015260295197),(1030,136354877857898),(1035,64878769872943),(1039,4612231017210325770269),(1044,1085494518957400233),(1047,113809789468811),(1051,8486466158589753491595),(1053,118761685926023),(1056,132505044336775),(1060,136903963369680),(1067,100615649910926),(1135,113261912383542),(1162,1139547610493149365),(1164,842273746773524627),(1168,1121528813870252205),(1175,1135039612819472587),(1188,1121530463137489065),(1196,8892371093253386789040),(1199,562985691509022737),(1210,842273196279382070),(1226,138552290541679),(1250,1040455773166624934),(1272,1121528813870399654),(1283,1049465171377447046),(1289,131955691233486),(1298,102814740168768),(1300,103916131229846),(1302,8523413693231168536710),(1313,56826413423925238221193367),(1318,968374534997622918),(1399,517963990765748250),(1422,15435948079),(1441,16106528815),(1444,13825335343),(1447,1121528813870096557),(1453,8523413693231168536719),(1461,1121528813870244013),(1475,101713214709819),(1482,9187527987483609186358),(1483,126457662529583),(1486,126458199982199),(1487,100059920670736),(1498,1121528813870317752),(1513,126456051982451),(1514,1116994970222714923),(1528,1117019163908300858),(1550,8523269561548874596490),(1560,117655865213017),(1561,7158178974346951868550),(1572,15436726383),(1575,968376736571383955),(1586,102814740168732),(1587,1080966725309087856),(1591,1116995522328051832),(1596,9150670554527931424966),(1604,113812742193290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x16ec27181630b89 0x166a025c0270b3a 0x160c2c485930102 0x15e01380170b0a) (w 0x104048809500b1 0x7e402b80e703e6 0x1240254057804e 0xf401a805703f2)) (q (w 0xefc01f403d8002 0x154131812f0606 0x149c2638397000e 0x10403b8091012a) (w 0xd4000802701ce 0x5c01e85950066 0xb5c0bd8632800f 0x16c42f880071686))) (q (q (w 0x205a003c027007a 0x16e42f187af0872 0x8d411782fb0bbe 0x400b80070b0e) (w 0x7e410185e4806b 0x43440b843f0ad6 0xbec01a8449035e 0x161c2dc85a10bbe)) (q (w 0x40038235045e 0x5c16f4001802e 0x1442c24007804e 0x71c1884035802e) (w 0xf6000839d002e 0x400b82c50b05 0xe740e3803d006a 0xf2c14240358002)))) (q (q (q (w 0x1fd40d287c90416 0xea01ec39d122a 0x6740f1403f804e 0x21c04a84028083) (w 0xa9429c8201004a 0x57405e85b50b96 0x138438f84248093 0x13dc5ea81e88097)) (q (w 0x12405e85cb0bea 0x5c46f4049804e 0x9c6244051804e 0x254020837280ab) (w 0x15417b836f1052 0x2d24024800100a2 0x1442020c0270092 0x126284850d052e))) (q (q (w 0x19a028c0270569 0x61406b4055806a 0xccc102865f0022 0x15412c8001005a) (w 0x9c62482bb0082 0x8e2008c041006a 0xb60138011172e 0x4402180510021)) (q (w 0x6e45da402d805a 0x160c0cc85210402 0xd600080170b0a 0xf414483330939) (w 0x4401382b8807b 0x43404a803c8023 0x10401a8011087e 0x92008c02d0002))))) (q (q (q (q (w 0x7e2003c685000e 0x2e1c0c1402d8022 0x254156807d074e 0x7e406887cb17e2) (w 0x401f867f0022 0x3442758785000e 0x1b0c3e58bf103f2 0x4013803f101a)) (q (w 0x257c02540078022 0xf6008806a806b 0x148404f838100e5 0x160c2c4858d0b26) (w 0xfe0088027002e 0x4003801105dd 0xd42704007807e 0x1c0fc803d0b6e))) (q (q (w 0x9c02240358022 0x7a427584f88083 0xd402080f3021e 0x1c00881f9007a) (w 0xe9c1c7800c800f 0xbb41d78354801b 0xf40fc8039001a 0x40038011007e)) (q (w 0xd60478024801b 0xfc0138b490b5a 0x14c201ec007001a 0x17b43068629030e) (w 0x2d24068803d006a 0x44006803f004e 0x360008007005a 0xa144a483051051)))) (q (q (q (w 0xfc01c800d06ae 0x1e0008011000e 0x176422183e30289 0x293408680270b9e) (w 0x161c004800f0026 0xbea006c017000e 0x8d42e7822f04d6 0x1bcc2f18439004e)) (q (w 0x29340868001001a 0x161c00780130012 0x11ac000c017000e 0x360518000800f) (w 0x2008c0a10001 0x49c000401783fa 0xb60898000804f 0x201ac1170001))) (q (q (w 0x1b7c00040398312 0xfe4ba8000807b 0x2020c3490001 0x290c0004043944a) (w 0x12e48c8000808b 0x2028c21b0001 0x313c000405586f6 0x1661c2800080af)) (q (w 0x2032cc6f0001 0x319c000406798ca 0x1b615b800080d7 0x2039c7930001) (w 0xeec00040298052 0x11e023800080eb 0x203bc1290001 0xac00040798256)))))) (q (q (q (q (q (w 0x1f607080008057 0x25a000cc330001 0xa202fc25f00be 0x1622040c1db01ba) (w 0x2162c8858d071a 0x53412181d90051 0xd4a040c081005a 0x2cc010801f0082)) (q (w 0x1e40308075066a 0xf41c0854a8043 0x44006809b00ce 0x24402d80b08083) (w 0x2e74010803a80b7 0x120c058402180f2 0xaea03ac0350102 0x4f2040cc4900f2))) (q (q (w 0x1614290859b0412 0x2160428592810f 0xc40f782fd0345 0xe62018c333076e) (w 0x2124120840f04ee 0xc619980310e26 0x51a047c1b10b95 0x25e30b852d0342)) (q (w 0x16fc29283810b99 0xc3a04ec5c50b76 0x405c8007029a 0x6010805f006a) (w 0x2cc503814907f1 0x8402f80350002 0x722000c2d318f2 0xc3c3db814b0266)))) (q (q (q (w 0x5ac02880070546 0x41be820d07f2 0x6169802118f2 0x60201ac41d0051) (w 0xda2028c0790cfe 0x17e006807900be 0x19fc02880010075 0x10c40c0400180f2)) (q (w 0x24ba028c079004e 0x1841b082d306da 0x1c028808100f2 0x4013805b00ea) (w 0x17c01d40018042 0x1e401384310002 0x2ac2df40018042 0x1c41a540218b9a))) (q (q (w 0xb8c09f811f008a 0x2d3c0b582d104f2 0x2fc03682851242 0x4003802705ee) (w 0xd4c19380448077 0x3a4061404580c2 0x440068001005a 0x36421f825c80a3)) (q (w 0x3340168051008a 0x9c00080790056 0x106c1d887c680b7 0x36416788df132a) (w 0x1dc0668045000e 0x1e4015802d05a2 0xac06680510076 0x9c02d80790002))))) (q (q (q (q (w 0x18417b8b5a8077 0x1e4015802d06ce 0x9c000803b01ce 0xfac07e801c8003) (w 0x32425f401d938a 0xae01483590636 0x171a016c2610455 0x199427d403b820a)) (q (w 0x13140e8851b0a2a 0x293403f8054808b 0xe940008095105e 0x156067825e80a3) (w 0x16140b98103020d 0x17e044800080b7 0x139c277865509e1 0x18604280af02be))) (q (q (w 0x1b600380ed1459 0x14049874d0455 0x5e5148016800b 0x417b83410471) (w 0x7ac00f8c8880e3 0x44016401f80ba 0xb403d40758126 0x6ac008800d012a)) (q (w 0x18e03180b0805b 0x212203bc6fb011d 0xccc20783871426 0x166c4048b9480f7) (w 0x1614290858d0b26 0xdd403d82b90882 0x13e2018c0010062 0x1ee2128143024a)))) (q (q (q (w 0x94402d807f8396 0x1c4c34682d505b6 0xc407689f1067e 0x1c00082f70666) (w 0xc60008b4902ba 0x1165a18045010d 0x57c04384b70431 0x16e202807b173e)) (q (w 0x16c03680450075 0x264058804d000e 0xc600082f70062 0xee005808d00c5) (w 0x1ec09d81d1010d 0x101402d804900c2 0xec167404981b2 0xc60008b490062))) (q (q (w 0xbc424e822d04cd 0x18604a83330512 0x1ec10b81d70335 0xec026800700c2) (w 0xdc04a868b008e 0x2d2416340379692 0x17140ef85c68077 0x11e2dd85cd06f2)) (q (w 0x14c16482750bf1 0x179c301860109d2 0x14e5a48025087e 0xac0e5807b043d) (w 0x2d2417b80530216 0xdc16340618002 0xdc00380611692 0x1c2018c0010062))))))) (q (q (q (q (q (w 0x417b801d163a 0x164a01bc2cf0062 0x171428984f1039a 0xde000803707c2) (w 0x114c3b4832312b1 0x92c02c80570596 0x254028882f0dba 0x462028c2f70002)) (q (w 0x182202bc5cd06f2 0x18042fc86031012 0x15c012843f089a 0x1a41ce883680af) (w 0xa9c01186d50f62 0x2dac414816e8047 0x1fc015402f805e 0x15c1698023005e))) (q (q (w 0x48c019402385ee 0x1341cd80d5005e 0xe442b808b0096 0xbdc00080070046) (w 0xc640178b1c8047 0x8e17b80010046 0xc401b8051058e 0x78c08d80168057)) (q (w 0x7141cd80e30ed2 0xe442b808b0096 0x30c4041400b8016 0x180431b84d505a6) (w 0x2c01583e10632 0xdc02880230806 0x195a005c0010062 0x1400540178666)))) (q (q (q (w 0x8e0228046800b 0x16c024804d0f29 0x7c17b802302ce 0x2c0018001000e) (w 0x1ec03b4003800a 0x36400186a3000e 0x1012001c001000a 0xbdc029810b00f6)) (q (w 0xa400b80070396 0x244058801903d6 0x2c400d8232800b 0x7ac002803b0122) (w 0x400580030122 0x1601a81c48007 0xfa005c0210a49 0x2f4c22080d900ea))) (q (q (w 0x10435b4017887e 0xccc41d401989aa 0x5c012401b852a 0x5e0008b490006) (w 0x2dc00a87f70849 0x1adc404806a803f 0xf4033804309aa 0x8e008800d0043)) (q (w 0x440068c1d0009 0x24400d807f0006 0x4404d82f10046 0x62002c0010006) (w 0xc0038011001a 0x6e07589f08033 0x73c30082810bfd 0x1cc25f80d5072a))))) (q (q (q (q (w 0x2d2403d81cb0052 0x6c04d809d00fa 0x5c00380050032 0x1600082f70006) (w 0x5e02180bb003d 0xc008800d0002 0x1a8c03d809c8033 0x100c01684508037)) (q (w 0x14003801b0572 0x16001809b0002 0x52005c00b0b79 0x10c27e853f039a) (w 0x6200ac011001a 0xccc3cf401980aa 0x26c00a80450016 0x2c1d280208017))) (q (q (w 0x1c008800d0002 0x25a005c003000a 0x564083808715de 0x13c14180d9072a) (w 0x95c420806f00d2 0x400a805f00ba 0xb4c00180070136 0x2e17b80050016)) (q (w 0x400583a5002d 0xc0028011001a 0xc6400c815c8017 0x600580050002) (w 0xb4c02e8749061d 0x1adc40f8064802b 0x5401e80670086 0xc008800d0002)))) (q (q (q (w 0x9c0058007000a 0x2001c2350003 0x8bc00040058012 0x260078000800f) (w 0x2005c0130001 0x10fc013400d83ca 0x17740ca85d4801f 0x1762008c0010b9e)) (q (w 0x3400787af067a 0x40038003000a 0x3c00840078022 0x400380790ba6) (w 0x642008c2a7000f 0x742ec800d042a 0x400385d3149a 0x2c0018011000a))) (w 0xf842ee40038012 0xc00780250002 0x41a280068007 0x6)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h79 h80 h95 h109 h111 h112 h117 h119 h123 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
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
  have u61 := (R u125 Z3124 125)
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
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1503,(R (R Z2933 u61 61) u185 185),(R Z4119 u117 117)⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z1850,Z3220,(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),(R Z3923 u76 76),(R u82 Z1009 82)⟩,⟨Z1264,Z2623,Z4033,Z1264⟩⟩,⟨⟨(R u65 Z130 65),(R Z1628 u160 160),Z2992,Z4147⟩,⟨(R u79 Z656 79),(R u98 Z1943 98),(R u63 Z3268 63),(R u79 Z656 79)⟩,⟨Z1076,(R (R Z2221 u111 111) u123 123),(R Z3944 u78 78),Z1076⟩,⟨(R u82 Z1328 82),Z2680,Z4052,(R u82 Z1328 82)⟩⟩,⟨⟨Z247,(R u98 Z1736 98),(R u63 Z3031 63),Z4165⟩,⟨(R u82 Z901 82),(R (R Z2010 u111 111) u119 119),Z3670,(R u82 Z901 82)⟩,⟨(R Z1153 u151 151),(R (R Z2300 u61 61) u173 173),Z3985,(R Z1153 u151 151)⟩,⟨(R Z1388 u95 95),(R (R Z2726 u61 61) u181 181),(R Z4072 u96 96),(R Z1388 u95 95)⟩⟩,⟨⟨(R u79 Z346 79),Z1792,(R (R Z3119 u123 123) u128 128),(R u79 Z346 79)⟩,⟨Z951,Z2077,(R Z3902 u72 72),Z951⟩,⟨Z1191,(R Z2537 u117 117),Z4014,Z1191⟩,⟨(R (R Z1445 u76 76) u96 96),(R u63 Z2821 63),Z4098,(R (R Z1445 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1516,(R u125 Z2943 125),Z4123⟩,⟨Z522,Z1867,(R u63 Z3234 63),Z522⟩,⟨Z1023,Z2170,(R Z3928 u76 76),Z1023⟩,⟨Z1273,(R (R Z2641 u119 119) u123 123),Z4038,Z1273⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R (R Z1632 u16 16) u160 160),Z3003,(R Z4153 u117 117)⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z1979 u167 167),Z3317,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1107 82),Z2231,(R Z3949 u78 78),(R u82 Z1107 82)⟩,⟨Z1337,Z2691,Z4057,Z1337⟩⟩,⟨⟨Z283,(R u98 Z1742 98),Z3071,Z283⟩,⟨(R u82 Z907 82),Z2021,Z3800,(R u82 Z907 82)⟩,⟨Z1158,(R u112 Z2367 112),Z3993,Z1158⟩,⟨(R (R Z1393 u95 95) u123 123),Z2793,(R Z4076 u96 96),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z406,Z1796,(R u127 (R u125 Z3151 125) 127),Z406⟩,⟨Z962,Z2100,(R Z3907 u72 72),Z962⟩,⟨Z1202,(R u34 (R u18 Z2560 18) 34),(R Z4019 u96 96),Z1202⟩,⟨(R (R Z1470 u61 61) u157 157),Z2859,(R Z4104 u109 109),(R (R Z1470 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1552 u78 78) u96 96),(R u125 Z2955 125),(R Z4129 u109 109)⟩,⟨(R u79 Z555 79),(R (R Z1903 u109 109) u117 117),(R u63 Z3242 63),(R u79 Z555 79)⟩,⟨Z1046,(R Z2196 u171 171),(R Z3934 u76 76),Z1046⟩,⟨Z1282,(R (R Z2645 u119 119) u123 123),Z4044,Z1282⟩⟩,⟨⟨(R u65 Z227 65),(R u98 (R u65 Z1692 65) 98),Z3016,Z4157⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1985,Z3489,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R u112 Z2254 112),(R Z3955 u78 78),(R u82 Z1115 82)⟩,⟨(R Z1364 u155 155),Z2699,Z4061,(R Z1364 u155 155)⟩⟩,⟨⟨Z307,Z1765,(R Z3094 u188 188),Z307⟩,⟨(R u82 Z914 82),Z2043,Z3854,(R u82 Z914 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2396 63),(R Z3998 u109 109),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1400,(R Z2802 u117 117),Z4081,Z1400⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1813 34),Z3177,(R u65 Z443 65)⟩,⟨Z967,(R Z2115 u109 109),(R (R Z3913 u72 72) u117 117),Z967⟩,⟨(R (R Z1232 u72 72) u96 96),(R u98 (R u82 Z2586 82) 98),(R Z4024 u109 109),(R (R Z1232 u72 72) u96 96)⟩,⟨(R u125 Z1482 125),Z2904,Z4110,(R u125 Z1482 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 Z1566 63),Z2965,Z4142⟩,⟨(R Z562 u76 76),(R u98 Z1932 98),(R u63 Z3246 63),(R Z562 u76 76)⟩,⟨(R Z1071 u117 117),Z2211,(R Z3938 u76 76),(R Z1071 u117 117)⟩,⟨(R u82 Z1316 82),Z2670,Z4048,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1730 98),(R u63 Z3024 63),(R Z4161 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2005 u111 111) u119 119),Z3525,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,(R u112 Z2266 112),(R Z3959 u78 78),Z1129⟩,⟨Z1369,Z2710,(R Z4066 u96 96),Z1369⟩⟩,⟨⟨Z342,Z1780,Z3112,Z342⟩,⟨Z934,(R Z2060 u72 72),(R (R Z3896 u72 72) u78 78),Z934⟩,⟨Z1182,(R u112 (R u80 Z2479 80) 112),(R Z4008 u117 117),Z1182⟩,⟨Z1424,(R u63 Z2814 63),Z4092,Z1424⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1836 98),(R (R Z3201 u61 61) u190 190),(R u65 Z450 65)⟩,⟨(R u82 Z997 82),(R u98 Z2145 98),(R Z3917 u72 72),(R u82 Z997 82)⟩,⟨Z1236,(R Z2615 u179 179),(R Z4029 u117 117),Z1236⟩,⟨(R u125 Z1492 125),(R (R Z2910 u119 119) u128 128),(R Z4114 u109 109),(R u125 Z1492 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1504,(R (R Z2934 u61 61) u185 185),Z4120⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z1852,Z3222,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1010 82),(R u98 Z2158 98),(R Z3924 u76 76),(R u82 Z1010 82)⟩,⟨Z1265,Z2624,Z4034,Z1265⟩⟩,⟨⟨Z139,(R (R Z1629 u16 16) u160 160),Z2994,Z4148⟩,⟨(R u79 Z658 79),(R u98 Z1948 98),(R u63 Z3269 63),(R u79 Z658 79)⟩,⟨(R u18 Z1082 18),(R (R Z2222 u111 111) u123 123),(R Z3945 u78 78),(R u18 Z1082 18)⟩,⟨(R u82 Z1329 82),Z2681,Z4053,(R u82 Z1329 82)⟩⟩,⟨⟨Z249,(R u98 Z1737 98),(R u63 Z3035 63),Z4166⟩,⟨(R u82 Z902 82),Z2011,Z3756,(R u82 Z902 82)⟩,⟨(R Z1154 u151 151),(R (R Z2302 u61 61) u173 173),Z3986,(R Z1154 u151 151)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2753,(R Z4073 u96 96),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z349 u72 72),Z1793,(R (R Z3120 u123 123) u128 128),(R Z349 u72 72)⟩,⟨Z952,Z2083,(R (R Z3903 u72 72) u96 96),Z952⟩,⟨Z1192,Z2538,Z4016,Z1192⟩,⟨(R (R Z1446 u76 76) u96 96),(R u63 Z2823 63),Z4100,(R (R Z1446 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1547 u78 78) u96 96),(R u125 Z2944 125),(R Z4126 u109 109)⟩,⟨(R u79 Z550 79),Z1875,(R u63 Z3235 63),(R u79 Z550 79)⟩,⟨Z1025,(R Z2191 u171 171),(R Z3929 u76 76),Z1025⟩,⟨Z1274,(R (R Z2642 u119 119) u123 123),Z4039,Z1274⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R u34 (R u1 Z1666 1) 34),Z3004,Z4154⟩,⟨(R u80 (R u79 Z752 79) 80),(R Z1982 u167 167),Z3318,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1109 82),Z2233,(R Z3950 u78 78),(R u82 Z1109 82)⟩,⟨Z1341,Z2693,Z4058,Z1341⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R u98 (R Z1745 u66 66) 98),Z3075,(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨(R u82 Z909 82),(R u112 Z2039 112),Z3813,(R u82 Z909 82)⟩,⟨Z1161,(R u112 Z2369 112),Z3994,Z1161⟩,⟨Z1394,Z2794,(R Z4077 u96 96),Z1394⟩⟩,⟨⟨(R u65 Z434 65),Z1798,(R u127 (R u125 Z3154 125) 127),(R u65 Z434 65)⟩,⟨Z963,Z2106,(R (R Z3908 u72 72) u109 109),Z963⟩,⟨Z1212,(R u34 (R u18 Z2561 18) 34),Z4021,Z1212⟩,⟨(R (R Z1471 u61 61) u157 157),Z2871,Z4107,(R (R Z1471 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z1557 63),(R u125 Z2956 125),(R Z4130 u109 109)⟩,⟨(R u79 Z556 79),(R (R Z1904 u109 109) u117 117),(R u63 Z3243 63),(R u79 Z556 79)⟩,⟨Z1051,Z2198,(R (R Z3935 u76 76) u117 117),Z1051⟩,⟨Z1285,(R (R Z2646 u119 119) u123 123),(R Z4045 u117 117),Z1285⟩⟩,⟨⟨(R u65 Z231 65),(R u98 (R u65 Z1694 65) 98),Z3017,(R Z4158 u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1988,Z3493,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1120 82),(R u112 Z2255 112),(R (R Z3956 u78 78) u117 117),(R u82 Z1120 82)⟩,⟨(R Z1365 u155 155),Z2701,Z4062,(R Z1365 u155 155)⟩⟩,⟨⟨Z310,Z1777,(R Z3095 u188 188),Z310⟩,⟨(R u82 (R Z916 u66 66) 82),(R u112 Z2045 112),Z3866,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2399 63),Z4004,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1401,(R Z2804 u117 117),Z4082,Z1401⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1826 98),(R (R Z3198 u61 61) u190 190),(R u65 Z446 65)⟩,⟨Z969,(R Z2116 u109 109),(R Z3914 u72 72),Z969⟩,⟨(R (R Z1233 u72 72) u96 96),(R u98 (R u82 Z2587 82) 98),Z4026,(R (R Z1233 u72 72) u96 96)⟩,⟨(R u125 Z1483 125),(R (R Z2906 u119 119) u128 128),Z4111,(R u125 Z1483 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 Z1568 63),Z2966,(R Z4143 u117 117)⟩,⟨Z618,(R u98 Z1936 98),(R (R u63 (R Z3247 u61 61) 63) u191 191),Z618⟩,⟨(R Z1072 u117 117),(R (R Z2217 u111 111) u123 123),(R Z3939 u76 76),(R Z1072 u117 117)⟩,⟨(R u82 Z1319 82),Z2673,Z4049,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1731 98),(R u63 Z3025 63),Z4162⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2006 u111 111),Z3613,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1132,(R Z2273 u76 76),(R Z3960 u78 78),Z1132⟩,⟨Z1370,(R (R Z2721 u61 61) u181 181),(R Z4067 u96 96),Z1370⟩⟩,⟨⟨(R u79 Z343 79),Z1789,Z3113,(R u79 Z343 79)⟩,⟨Z935,Z2064,(R Z3899 u72 72),Z935⟩,⟨Z1184,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4010,Z1184⟩,⟨Z1429,(R u63 Z2815 63),(R Z4093 u117 117),Z1429⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1837 98),(R u125 Z3208 125),(R u65 Z452 65)⟩,⟨(R u82 Z998 82),(R u98 Z2148 98),(R (R Z3918 u76 76) u78 78),(R u82 Z998 82)⟩,⟨Z1247,(R Z2616 u179 179),Z4030,Z1247⟩,⟨(R u125 Z1493 125),(R Z2911 u128 128),Z4116,(R u125 Z1493 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1510,(R (R Z2935 u61 61) u185 185),Z4121⟩,⟨Z512,Z1854,(R Z3229 u128 128),Z512⟩,⟨(R u82 Z1011 82),(R u98 Z2160 98),(R (R Z3925 u76 76) u96 96),(R u82 Z1011 82)⟩,⟨Z1267,Z2630,(R Z4035 u96 96),Z1267⟩⟩,⟨⟨Z158,(R (R Z1630 u16 16) u160 160),Z2995,Z4150⟩,⟨(R (R Z669 u78 78) u109 109),Z1955,(R u63 Z3271 63),(R (R Z669 u78 78) u109 109)⟩,⟨(R u18 Z1083 18),Z2223,(R (R Z3946 u78 78) u96 96),(R u18 Z1083 18)⟩,⟨(R u82 Z1331 82),Z2682,Z4054,(R u82 Z1331 82)⟩⟩,⟨⟨Z261,(R u98 Z1739 98),(R u63 Z3036 63),Z4167⟩,⟨(R u82 Z903 82),Z2015,Z3794,(R u82 Z903 82)⟩,⟨(R Z1155 u151 151),Z2329,(R Z3988 u96 96),(R Z1155 u151 151)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2755,(R (R Z4074 u96 96) u117 117),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z1794,(R (R Z3122 u123 123) u128 128),(R (R Z377 u16 16) u136 136)⟩,⟨Z960,Z2093,(R Z3905 u72 72),Z960⟩,⟨Z1196,(R Z2539 u117 117),Z4017,Z1196⟩,⟨Z1447,(R u63 Z2824 63),Z4102,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1549 u78 78) u96 96),(R u125 Z2945 125),(R Z4127 u109 109)⟩,⟨(R u79 Z551 79),Z1882,(R u63 Z3236 63),(R u79 Z551 79)⟩,⟨Z1037,(R Z2193 u171 171),(R (R Z3930 u76 76) u109 109),Z1037⟩,⟨Z1277,(R Z2643 u119 119),(R Z4040 u109 109),Z1277⟩⟩,⟨⟨(R u1 Z200 1),(R u34 (R u1 Z1668 1) 34),Z3007,Z4155⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z1983 u167 167),Z3328,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1113 82),(R u112 Z2250 112),(R (R Z3951 u78 78) u109 109),(R u82 Z1113 82)⟩,⟨Z1343,Z2696,Z4059,Z1343⟩⟩,⟨⟨Z300,Z1746,(R Z3092 u188 188),Z300⟩,⟨(R u82 Z910 82),Z2040,Z3823,(R u82 Z910 82)⟩,⟨Z1167,(R (R Z2380 u78 78) u109 109),Z3995,Z1167⟩,⟨Z1395,Z2795,(R Z4078 u96 96),Z1395⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1802 34),(R u127 (R u125 Z3163 125) 127),(R u65 Z437 65)⟩,⟨Z964,(R Z2111 u109 109),(R Z3911 u72 72),Z964⟩,⟨Z1215,(R u98 (R u82 Z2577 82) 98),Z4022,Z1215⟩,⟨(R (R Z1473 u61 61) u157 157),Z2897,Z4108,(R (R Z1473 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u63 Z1560 63),(R u125 Z2957 125),(R Z4131 u109 109)⟩,⟨(R u79 Z557 79),Z1905,(R u63 Z3244 63),(R u79 Z557 79)⟩,⟨Z1052,Z2200,(R Z3936 u76 76),Z1052⟩,⟨Z1286,Z2647,Z4046,Z1286⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R u65 Z1695 65) 98),(R u63 Z3019 63),(R Z4159 u117 117)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1991,Z3495,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1121 82),Z2257,(R Z3957 u78 78),(R u82 Z1121 82)⟩,⟨(R Z1366 u155 155),Z2703,Z4063,(R Z1366 u155 155)⟩⟩,⟨⟨(R u79 Z340 79),Z1778,(R Z3096 u188 188),(R u79 Z340 79)⟩,⟨Z917,(R u112 Z2051 112),Z3868,Z917⟩,⟨(R (R Z1180 u95 95) u119 119),(R u112 (R u80 Z2474 80) 112),Z4006,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1404,(R u63 Z2808 63),(R Z4084 u109 109),Z1404⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1827 98),(R (R Z3199 u61 61) u190 190),(R u65 Z447 65)⟩,⟨(R u18 Z974 18),Z2117,(R Z3915 u72 72),(R u18 Z974 18)⟩,⟨(R (R Z1234 u72 72) u96 96),Z2594,Z4027,(R (R Z1234 u72 72) u96 96)⟩,⟨Z1490,(R (R Z2907 u119 119) u128 128),Z4112,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 Z1571 63),Z2972,(R Z4144 u117 117)⟩,⟨Z627,(R u98 Z1937 98),(R u63 Z3265 63),Z627⟩,⟨(R Z1074 u117 117),(R Z2218 u111 111),(R Z3942 u78 78),(R Z1074 u117 117)⟩,⟨(R u82 Z1323 82),Z2678,(R Z4050 u96 96),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1732 98),(R u63 Z3029 63),Z4163⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2008 u111 111) u119 119),Z3632,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1151 u151 151),(R (R Z2297 u61 61) u173 173),Z3982,(R Z1151 u151 151)⟩,⟨Z1375,(R (R Z2722 u61 61) u181 181),(R Z4068 u96 96),Z1375⟩⟩,⟨⟨(R u79 Z344 79),Z1790,Z3117,(R u79 Z344 79)⟩,⟨Z948,Z2065,(R Z3900 u72 72),Z948⟩,⟨Z1187,Z2488,Z4011,Z1187⟩,⟨(R (R Z1441 u76 76) u96 96),(R u63 Z2817 63),(R Z4094 u117 117),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨Z455,(R u98 Z1839 98),(R u125 Z3209 125),Z455⟩,⟨(R u82 Z1000 82),(R u98 Z2151 98),(R Z3921 u76 76),(R u82 Z1000 82)⟩,⟨Z1248,(R Z2619 u179 179),Z4031,Z1248⟩,⟨(R Z1494 u95 95),Z2912,Z4117,(R Z1494 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1513,(R (R Z2938 u61 61) u185 185),Z4122⟩,⟨Z521,Z1866,(R u63 Z3233 63),Z521⟩,⟨Z1021,Z2166,(R Z3927 u76 76),Z1021⟩,⟨Z1271,Z2636,Z4037,Z1271⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R (R Z1631 u16 16) u160 160),Z2997,Z4152⟩,⟨(R (R Z695 u16 16) u142 142),Z1958,(R u63 Z3273 63),(R (R Z695 u16 16) u142 142)⟩,⟨(R u82 Z1103 82),Z2226,(R Z3948 u78 78),(R u82 Z1103 82)⟩,⟨(R u82 Z1332 82),Z2690,(R Z4055 u109 109),(R u82 Z1332 82)⟩⟩,⟨⟨Z262,(R u98 Z1740 98),(R u63 Z3037 63),Z262⟩,⟨(R u82 Z906 82),Z2018,Z3795,(R u82 Z906 82)⟩,⟨Z1156,Z2339,Z3992,Z1156⟩,⟨(R (R Z1392 u95 95) u123 123),Z2779,(R Z4075 u96 96),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z1795,(R Z3123 u128 128),(R (R Z378 u16 16) u136 136)⟩,⟨Z961,Z2094,(R Z3906 u72 72),Z961⟩,⟨Z1199,(R u34 (R u18 Z2557 18) 34),Z4018,Z1199⟩,⟨(R (R Z1469 u61 61) u157 157),(R u63 Z2826 63),Z4103,(R (R Z1469 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1550 u78 78) u96 96),Z2948,(R (R Z4128 u109 109) u117 117)⟩,⟨Z554,(R (R Z1899 u109 109) u117 117),(R u63 Z3241 63),Z554⟩,⟨Z1038,(R Z2195 u171 171),(R Z3933 u76 76),Z1038⟩,⟨Z1280,(R Z2644 u123 123),Z4043,Z1280⟩⟩,⟨⟨(R u65 Z225 65),(R u98 (R u65 Z1689 65) 98),Z3015,Z4156⟩,⟨(R u79 Z761 79),(R Z1984 u167 167),Z3488,(R u79 Z761 79)⟩,⟨(R u82 Z1114 82),Z2252,(R Z3954 u78 78),(R u82 Z1114 82)⟩,⟨(R Z1363 u155 155),Z2697,(R Z4060 u117 117),(R Z1363 u155 155)⟩⟩,⟨⟨Z304,Z1763,(R Z3093 u188 188),Z304⟩,⟨(R u82 Z912 82),(R u112 Z2042 112),Z3847,(R u82 Z912 82)⟩,⟨(R Z1176 u95 95),(R u63 Z2394 63),Z3996,(R Z1176 u95 95)⟩,⟨Z1399,(R Z2801 u117 117),Z4080,Z1399⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1811 34),(R u125 (R (R Z3175 u109 109) u117 117) 125),(R u65 Z440 65)⟩,⟨Z966,(R Z2112 u109 109),(R Z3912 u72 72),Z966⟩,⟨(R (R Z1229 u72 72) u96 96),(R u98 (R u82 Z2583 82) 98),Z4023,(R (R Z1229 u72 72) u96 96)⟩,⟨(R u125 Z1480 125),Z2898,(R Z4109 u117 117),(R u125 Z1480 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z1562 63),(R Z2962 u123 123),(R Z4132 u109 109)⟩,⟨Z558,(R u34 Z1917 34),(R u63 Z3245 63),Z558⟩,⟨Z1063,Z2205,(R Z3937 u76 76),Z1063⟩,⟨Z1288,Z2652,Z4047,Z1288⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R Z1729 u2 2) 34),(R u63 Z3023 63),(R Z4160 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1997,Z3496,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1126,(R u112 Z2261 112),(R Z3958 u78 78),Z1126⟩,⟨(R Z1367 u155 155),Z2706,Z4064,(R Z1367 u155 155)⟩⟩,⟨⟨(R u79 Z341 79),Z1779,Z3111,(R u79 Z341 79)⟩,⟨Z922,(R u112 Z2054 112),(R (R Z3895 u72 72) u76 76),Z922⟩,⟨(R (R Z1181 u95 95) u119 119),(R u112 (R u80 Z2476 80) 112),(R Z4007 u117 117),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1413,(R u63 Z2811 63),Z4090,Z1413⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1828 98),(R (R Z3200 u61 61) u190 190),(R u65 Z449 65)⟩,⟨(R u18 Z983 18),(R u34 Z2125 34),(R Z3916 u72 72),(R u18 Z983 18)⟩,⟨Z1235,Z2614,Z4028,Z1235⟩,⟨(R u125 Z1491 125),(R (R Z2909 u119 119) u128 128),Z4113,(R u125 Z1491 125)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1627 u16 16) u160 160),Z2991,Z4146⟩,⟨Z628,(R u98 Z1942 98),(R u63 Z3266 63),Z628⟩,⟨(R Z1075 u117 117),(R (R Z2219 u111 111) u123 123),(R Z3943 u78 78),(R Z1075 u117 117)⟩,⟨(R u82 Z1325 82),Z2679,Z4051,(R u82 Z1325 82)⟩⟩,⟨⟨Z244,(R u98 Z1735 98),(R u63 Z3030 63),Z4164⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2009 u111 111) u119 119),Z3639,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1152 u151 151),(R (R Z2299 u61 61) u173 173),Z3984,(R Z1152 u151 151)⟩,⟨Z1381,(R (R Z2724 u61 61) u181 181),(R (R Z4069 u96 96) u109 109),Z1381⟩⟩,⟨⟨Z345,Z1791,(R (R Z3118 u123 123) u128 128),Z345⟩,⟨Z950,Z2076,(R Z3901 u72 72),Z950⟩,⟨Z1190,Z2499,Z4012,Z1190⟩,⟨(R (R Z1443 u76 76) u96 96),(R u63 Z2820 63),Z4096,(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R u98 Z1841 98),(R u125 Z3211 125),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1007 82),(R u98 Z2154 98),(R Z3922 u76 76),(R u82 Z1007 82)⟩,⟨Z1262,(R Z2620 u179 179),Z4032,Z1262⟩,⟨Z1500,Z2920,Z4118,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
