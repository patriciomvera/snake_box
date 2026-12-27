import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2383728 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131955220676686) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218878664843) (lf 53331750412365) (lf 7986896983)) (node (lf 113809185431687) (lf 63225878470707) (lf 66526963769431) (lf 8658034801)) (node (lf 963870386017198214) (lf 4501284810151336230954) (lf 61029942616135) (lf 113259898847256)) (node (lf 53330676293657) (lf 127007486189767) (lf 16175194343) (lf 100067235512366))) (node (node (node (lf 10134610055) (lf 16107044960) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 1080978823360118928) (lf 66528440164409)) (node (lf 97317584773261) (lf 16443187381) (lf 120960373571738) (lf 3309861)) (node (lf 6789122479188201341064) (lf 106115557073053) (lf 9076870068535266394310) (lf 113260167282716)) (node (lf 1384611) (lf 14564270279) (lf 132507057856689) (lf 105565330604086))) (node (node (node (lf 2885902347) (lf 133056342933606) (lf 2885902347) (lf 2885902347)) (lf 35737416622125) (lf 7852433491) (lf 4722929499900524331068)) (node (lf 12013723795) (lf 828762948696850582) (lf 16980353181) (lf 3342691)) (node (lf 103914386186389) (lf 4228309023) (lf 128108608430249) (lf 548894)) (node (lf 100617059377319) (lf 1679437) (lf 134706483716307) (lf 786490))) (node (node (lf 112710479093899) (lf 106114751783057) (lf 4353854988144777674774) (lf 1007727)) (node (lf 30238650343447) (lf 35737953443865) (lf 4722803383716452892704) (lf 117657408552976)) (node (lf 18144022470673) (lf 581699) (lf 139104396091565) (lf 12886237248)) (node (lf 7046897705) (lf 4058707078566841499662) (lf 68727329415221) (lf 133053792796736)))) (node (node (node (node (lf 1204363) (lf 14362083414) (lf 1204363) (lf 1204363)) (lf 4094009387) (lf 62127843434513) (lf 7986667575)) (node (lf 783705509597364358) (lf 819754100241744018) (lf 66526963769417) (lf 8657969217)) (node (lf 84122774184073) (lf 1548349) (lf 4353927054535982596134) (lf 126454038577176)) (node (lf 106113677893777) (lf 127008023109831) (lf 16040911023) (lf 113261375242286))) (node (node (node (lf 13355901063) (lf 15435874405) (lf 13355901063) (lf 13355901063)) (lf 4058562945784431853582) (lf 12470386349580669698066) (lf 4722911483303528431672)) (node (lf 7674566190327676371080) (lf 1499191) (lf 14094516378) (lf 3277117)) (node (lf 7969822190145161576584) (lf 139100905906333) (lf 9076870068535266164902) (lf 126454307012636)) (node (lf 1482921) (lf 15638077641) (lf 1085498367919587504) (lf 12214599734))) (node (node (node (lf 13624254603) (lf 16241279082) (lf 13624254603) (lf 13624254603)) (lf 62126769446959) (lf 16443416787) (lf 139104127525053)) (node (lf 14161436819) (lf 1107986675685179542) (lf 6510338135) (lf 3252619)) (node (lf 121506572181645) (lf 4722659250934311747616) (lf 1080992018976014504) (lf 827422)) (node (lf 127005875314855) (lf 14832738507) (lf 133605898215603) (lf 16107044922))) (node (node (lf 918828891648401546) (lf 132504104607917) (lf 119311441748119) (lf 974943)) (node (lf 30238650327047) (lf 101717107974297) (lf 126459139874978) (lf 9664544784)) (node (lf 35736342749209) (lf 11953940565911115726914) (lf 1135037413527748780) (lf 786467)) (node (lf 15637749927) (lf 131405666967755) (lf 139104664576181) (lf 786499)))) (node (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 15906218155) (lf 114912858316945) (lf 16577781975)) (node (lf 927837190347636870) (lf 1482805) (lf 119311441666201) (lf 3195139)) (node (lf 119307817394327) (lf 68723570860085) (lf 128108608643239) (lf 10201530392)) (node (lf 105563922071696) (lf 963883583378350214) (lf 62129856716849) (lf 15369355310))) (node (node (node (lf 92919001325703) (lf 16108003440) (lf 92919001325703) (lf 92919001325703)) (lf 131403519221927) (lf 14295916691) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 4353710855362368028694) (lf 68725987057741) (lf 3227973)) (node (lf 32437673615379) (lf 4362592315) (lf 62129454243913) (lf 10469965852)) (node (lf 1876149) (lf 15638012041) (lf 1990771) (lf 131953610063926))) (node (node (node (lf 11476885643) (lf 16107110512) (lf 11476885643) (lf 11476885643)) (lf 62126769446929) (lf 14564368533) (lf 139104060407996)) (node (lf 99516339658901) (lf 66524279136309) (lf 6376054815) (lf 85771570872336)) (node (lf 8117414157133615939724) (lf 106115557171361) (lf 4501501009324950700106) (lf 16107044894)) (node (lf 127005875298439) (lf 15906513101) (lf 9076897096180008894642) (lf 113262583201856))) (node (node (lf 25840603766799) (lf 132503030800529) (lf 118211661586583) (lf 778303)) (node (lf 100615582834823) (lf 106115288703129) (lf 860261) (lf 138548129792016)) (node (lf 53330676293663) (lf 1745101) (lf 7584211023) (lf 868387)) (node (lf 15637881001) (lf 113813078204559) (lf 1103514964915290292) (lf 16241279043)))) (node (node (node (node (lf 9597689991) (lf 827488) (lf 9597689991) (lf 9597689991)) (lf 12684992653) (lf 132505178579089) (lf 66528440393833)) (node (lf 97317584773263) (lf 12148170901) (lf 14832787611) (lf 3178773)) (node (lf 119309428007061) (lf 68723839311901) (lf 131407143526567) (lf 95667980976156)) (node (lf 1400995) (lf 7047028807) (lf 4722875450107657584688) (lf 133052584837166))) (node (node (node (lf 110512261243017) (lf 1876088) (lf 110512261243017) (lf 110512261243017)) (lf 1071953480082866318) (lf 133605092909203) (lf 2072701)) (node (lf 10403094675) (lf 101717107859607) (lf 16980353237) (lf 3342663)) (node (lf 85772310036618) (lf 4228341815) (lf 108807456308923179341512744) (lf 11677319198)) (node (lf 56628540153895) (lf 113813212455051) (lf 4501537041969656250418) (lf 12885426234))) (node (node (node (lf 86321394720907) (lf 16912449656) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849709) (lf 1761367) (lf 1056879)) (node (lf 954862087519248530) (lf 66524279136297) (lf 53332555735073) (lf 100065222246416)) (node (lf 3468267126628559306766) (lf 106115490054320) (lf 68727060930667) (lf 11678277678)) (node (lf 8486322021408760414342) (lf 15906480269) (lf 68727597867123) (lf 15369502784))) (node (node (lf 43433863667727) (lf 8855234388183685070992) (lf 1108004270019068054) (lf 8658067577)) (node (lf 118209782145159) (lf 864792845361676440) (lf 1941733) (lf 95667712540696)) (node (lf 53328528777233) (lf 56630687948871) (lf 7449960495) (lf 16241680498)) (node (lf 58827026571307) (lf 1071971074416656526) (lf 8121147495) (lf 13825253454))))) (node (node (node (node (node (lf 1138823) (lf 133054732320846) (lf 1138823) (lf 1138823)) (lf 95669055742114) (lf 53331750412361) (lf 7986896951)) (node (lf 113811198713999) (lf 100617462112403) (lf 53332287348761) (lf 8658034785)) (node (lf 963870385950048390) (lf 4501284810151336230938) (lf 65427989127207) (lf 117657945423896)) (node (lf 53330676293649) (lf 113812943986823) (lf 16175194319) (lf 11677417518))) (node (node (node (lf 11208351879) (lf 16241279072) (lf 11208351879) (lf 11208351879)) (lf 61026184060943) (lf 1080978823360086160) (lf 70926621122649)) (node (lf 114910844559501) (lf 12685058197) (lf 14765670554) (lf 3326245)) (node (lf 7969714099905612644488) (lf 139101174472877) (lf 9076870068535266394278) (lf 117658213859356)) (node (lf 1417379) (lf 15638012103) (lf 132507057660081) (lf 12214362166))) (node (node (node (lf 9597722763) (lf 15436021862) (lf 9597722763) (lf 9597722763)) (lf 35737416622121) (lf 6241853525) (lf 139104664527069)) (node (lf 14161207443) (lf 1107986675685277862) (lf 139103053717661) (lf 3211625)) (node (lf 103914386186381) (lf 4228243487) (lf 132506789159081) (lf 13825064990)) (node (lf 96218610196615) (lf 7315497035) (lf 134706483716275) (lf 1876026))) (node (node (lf 95118293082253) (lf 132504104607919) (lf 4353854987594686316566) (lf 1007711)) (node (lf 47830836387863) (lf 66524816023593) (lf 1859683) (lf 9664462864)) (node (lf 35736342749213) (lf 614467) (lf 132507057627309) (lf 13825064995)) (node (lf 11879653543) (lf 4058707078566841466894) (lf 68727597867093) (lf 12885884992)))) (node (node (node (node (lf 1335435) (lf 15369683030) (lf 1335435) (lf 1335435)) (lf 11879686315) (lf 62128917192777) (lf 16577880295)) (node (lf 927820697673220230) (lf 1089971177462849698) (lf 53332287234073) (lf 8657838145)) (node (lf 101715094462613) (lf 35738222026797) (lf 4353927054535982366758) (lf 10201415704)) (node (lf 106113677861009) (lf 118211393151111) (lf 16040714415) (lf 117659421818926))) (node (node (node (lf 13356032135) (lf 15436914790) (lf 13356032135) (lf 13356032135)) (lf 4058562945784431820814) (lf 14430150867) (lf 4722911483302723125304)) (node (lf 7674638247921714299016) (lf 31339772796951) (lf 1810525) (lf 3350935)) (node (lf 7969822190145161560200) (lf 864795044384964764) (lf 9076870067985174806694) (lf 10469851164)) (node (lf 1876137) (lf 14027399305) (lf 1085498367919390896) (lf 15369420854))) (node (node (node (lf 10403045515) (lf 983146) (lf 10403045515) (lf 10403045515)) (lf 62125695688721) (lf 14295916693) (lf 139104597410012)) (node (lf 7748434236364146507923) (lf 1107986125593821334) (lf 6510338127) (lf 3187075)) (node (lf 6936696433977169445004) (lf 4722659250934311682080) (lf 61030211084331) (lf 1875998)) (node (lf 100617059360903) (lf 15906480331) (lf 1108019665061036242) (lf 16241279034))) (node (node (lf 918828892453707914) (lf 132503030833297) (lf 135804250415303) (lf 974911)) (node (lf 47832447049751) (lf 106115288719529) (lf 1089997568963535010) (lf 131951059927056)) (node (lf 53328528793625) (lf 1679561) (lf 1957999) (lf 1335392)) (node (lf 12416589993) (lf 114912858300559) (lf 139104664330421) (lf 15435874371)))) (node (node (node (node (lf 2617368583) (lf 133055269191766) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 132505178595529) (lf 16577781943)) (node (lf 44532435656719) (lf 4094107701) (lf 119311374647496) (lf 3293443)) (node (lf 101715094462601) (lf 68723570860077) (lf 135805324288167) (lf 138548666662936)) (node (lf 319523) (lf 1035941177416278150) (lf 4722875450107926216784) (lf 126455514972206))) (node (node (node (lf 110511187370119) (lf 16241279077) (lf 110511187370119) (lf 110511187370119)) (lf 792729753094504590) (lf 133604958691475) (lf 8255332459)) (node (lf 1204243) (lf 4353710854812276670486) (lf 53332555702301) (lf 3293509)) (node (lf 32437673615371) (lf 4362592311) (lf 62129454243881) (lf 138548935098396)) (node (lf 1026919682631073954) (lf 8560262142083443769480) (lf 4501537042520553046098) (lf 133053121708086))) (node (node (node (lf 13624369291) (lf 138554572243056) (lf 13624369291) (lf 13624369291)) (lf 91882494582086001678942224) (lf 16443482325) (lf 1139544861982818492)) (node (lf 117108525703317) (lf 35737953558569) (lf 6375989279) (lf 9663922192)) (node (lf 8117414155484147122316) (lf 106115557105825) (lf 4501501009324950700074) (lf 16241279006)) (node (lf 6715398561535624495238) (lf 14027432077) (lf 1099011914909499570) (lf 117660629778496))) (node (node (lf 43432789811215) (lf 132504104607889) (lf 135804116164759) (lf 4722915986902753198142)) (node (lf 118207768879239) (lf 106115288604825) (lf 893029) (lf 85772107743256)) (node (lf 35736342732825) (lf 1876181) (lf 7584210991) (lf 1335402)) (node (lf 15637749897) (lf 131405532684431) (lf 1135041811574325428) (lf 983107)))) (node (node (node (node (lf 10134560903) (lf 1876064) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 132505178546321) (lf 66528440393817)) (node (lf 114909770817679) (lf 16443154611) (lf 14832722075) (lf 3178789)) (node (lf 101715631349897) (lf 95509714816837451367415836) (lf 127008828350631) (lf 100066027552796)) (node (lf 1466531) (lf 7047094345) (lf 132507192107217) (lf 11677925422))) (node (node (node (lf 900812294115631238) (lf 16913309820) (lf 900812294115631238) (lf 900812294115631238)) (lf 1071953480082833550) (lf 16309182611) (lf 4722929499901061333084)) (node (lf 12013707411) (lf 135802102669479) (lf 14832803997) (lf 3162451)) (node (lf 1286173) (lf 4228341807) (lf 108807751456828358694338600) (lf 12214255646)) (node (lf 56628540203047) (lf 13758980235) (lf 135806129692899) (lf 548922))) (node (node (lf 95117487743115) (lf 106114751783081) (lf 65426915254295) (lf 1056863)) (node (lf 1237015) (lf 66524279136281) (lf 4722803383716721393744) (lf 9664151568)) (node (lf 3468267126628559273998) (lf 106115490054304) (lf 62129722712141) (lf 12215148598)) (node (lf 1384489) (lf 8707854109071898132620) (lf 66528306159701) (lf 126456722931776))) (node (node (lf 96216999387275) (lf 8855301943827363070096) (lf 1108004270018969750) (lf 8658067569)) (node (lf 819738705199775878) (lf 67624059232299) (lf 2007269) (lf 100065759117336)) (node (lf 53330676293661) (lf 98530627489893313900199942) (lf 7449927759) (lf 983075)) (node (lf 58827831877675) (lf 1071971074416623758) (lf 8121147479) (lf 15369617486))))) (node (node (node (node (node (lf 1204359) (lf 13825409102) (lf 1204359) (lf 1204359)) (lf 94569476931722) (lf 62128917192783) (lf 7986798679)) (node (lf 113811198697611) (lf 133602945179827) (lf 66526426882073) (lf 8658034753)) (node (lf 1253401) (lf 4501284810151336165402) (lf 61029808365639) (lf 10201333784)) (node (lf 88521223381137) (lf 127008023060679) (lf 16175194287) (lf 105564793733166))) (node (node (node (lf 13355835527) (lf 983136) (lf 13355835527) (lf 13355835527)) (lf 61026049777679) (lf 1080978823225868432) (lf 4722911483303528562776)) (node (lf 114910844690577) (lf 16443220149) (lf 14765605018) (lf 3211559)) (node (lf 7969822190145161576596) (lf 139101174472861) (lf 8781695141208057757862) (lf 10469769244)) (node (lf 1482915) (lf 13490512009) (lf 132506789224625) (lf 113261912113206))) (node (node (node (lf 10403029131) (lf 138553901154406) (lf 10403029131) (lf 10403029131)) (lf 62125695688745) (lf 14564368595) (lf 139104664527037)) (node (lf 12013756563) (lf 1107986675685277846) (lf 139103053652125) (lf 3309929)) (node (lf 121508719763613) (lf 1581121) (lf 1080992019110461608) (lf 14362001438)) (node (lf 127005338443943) (lf 6241787981) (lf 134706483585203) (lf 15435874362))) (node (node (lf 112710479126669) (lf 132503030849681) (lf 119311441748167) (lf 1007679)) (node (lf 47832447000599) (lf 66524816023577) (lf 63229100089443) (lf 15369109520)) (node (lf 53328528793629) (lf 680003) (lf 139104127393965) (lf 13825761358)) (node (lf 12416524455) (lf 4058707078016750108686) (lf 68727597867061) (lf 138551351017536)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 62128917192721) (lf 16577880279)) (node (lf 927837190414786698) (lf 1089970077883973778) (lf 66526963769369) (lf 3162371)) (node (lf 119307280507029) (lf 35738222026781) (lf 4353927053985891008550) (lf 131951596797976)) (node (lf 88521156264080) (lf 127007486173319) (lf 1080995317645164718) (lf 11677728814))) (node (node (node (lf 7305658333200028598407) (lf 868453) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4058562945234340462606) (lf 133605092925651) (lf 8389615731)) (node (lf 7674638256168252850316) (lf 4353710855362368127014) (lf 68725987057749) (lf 3178821)) (node (lf 1269787) (lf 1135012671898681516) (lf 1908841) (lf 131951865233436)) (node (lf 1482925) (lf 15638143177) (lf 1085498367650955440) (lf 126456051843126))) (node (node (node (lf 11476787339) (lf 16912449642) (lf 11476787339) (lf 11476787339)) (lf 35737416605713) (lf 14832836821) (lf 139104597409980)) (node (lf 10182981059645553156114) (lf 1515577) (lf 6510338079) (lf 3219847)) (node (lf 8117288054694580748428) (lf 4722659250934043246624) (lf 67627280850987) (lf 15435874334)) (node (lf 127005875364007) (lf 13758980237) (lf 1108019665061036210) (lf 983098))) (node (node (lf 1171471) (lf 106114751733905) (lf 119311441649815) (lf 909407)) (node (lf 100615582834835) (lf 106115288719513) (lf 133056209641634) (lf 133050571571216)) (node (lf 35736342749201) (lf 1745097) (lf 7584211051) (lf 15435874339)) (node (lf 11879653513) (lf 114912858267791) (lf 1135041812513980628) (lf 868419)))) (node (node (node (node (lf 2617434119) (lf 14362280022) (lf 2617434119) (lf 2617434119)) (lf 11879686285) (lf 114912858284177) (lf 16577650871)) (node (lf 44533509529617) (lf 12416622771) (lf 119311240331416) (lf 3326211)) (node (lf 119309428007063) (lf 68723570860061) (lf 128108608413863) (lf 10469228572)) (node (lf 811043) (lf 1035945575462789254) (lf 4722875450107926216752) (lf 11677810734))) (node (node (node (lf 92919001391241) (lf 16242221170) (lf 92919001391241) (lf 92919001391241)) (lf 1071953480082866342) (lf 16309215443) (lf 8255332411)) (node (lf 1812127763) (lf 101717107957927) (lf 68725987057693) (lf 3342661)) (node (lf 10537361555) (lf 4362592303) (lf 66528037642313) (lf 286750)) (node (lf 1368103) (lf 1663051) (lf 4501537042520553046066) (lf 12214796342))) (node (node (node (lf 13624500363) (lf 16241328242) (lf 13624500363) (lf 13624500363)) (lf 106114751783085) (lf 14832803989) (lf 1056891)) (node (lf 117110136316053) (lf 35737953558553) (lf 53332690018385) (lf 10939924496)) (node (lf 8117414157133615890572) (lf 106115288670369) (lf 4501501008774590709802) (lf 983070)) (node (lf 8486322024707362447522) (lf 15906611405) (lf 1108019114164240562) (lf 12885688384))) (node (node (lf 43433863553039) (lf 7084346957107568115856) (lf 1108004270019068102) (lf 2023663)) (node (lf 118209782161559) (lf 864792845495992488) (lf 1876195) (lf 10200793112)) (node (lf 53328528777241) (lf 125358554317000) (lf 7449960551) (lf 16107462768)) (node (lf 8560118009301034123400) (lf 1071971074416656582) (lf 2023543) (lf 117661569302606)))) (node (node (node (node (lf 11208302727) (lf 15435874400) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 1080978823360118984) (lf 66528440393785)) (node (lf 114910844559503) (lf 12685090997) (lf 14161633435) (lf 3195173)) (node (lf 119309428072601) (lf 106115557138589) (lf 131407143297191) (lf 10469457948)) (node (lf 1859747) (lf 7047159881) (lf 132507191877809) (lf 138550143057966))) (node (node (node (lf 900812294652502150) (lf 15435907174) (lf 900812294652502150) (lf 900812294652502150)) (lf 1071952929991475342) (lf 1089988771796639890) (lf 4722929499901061333052)) (node (lf 14161191059) (lf 100617327796375) (lf 16980353229) (lf 3244381)) (node (lf 103914654638235) (lf 4228341791) (lf 132506789404873) (lf 475166)) (node (lf 56628003266567) (lf 13893197963) (lf 135806129692883) (lf 13825065018))) (node (node (lf 112709673787531) (lf 97318524493969) (lf 4353854988144777773126) (lf 1056831)) (node (lf 17044108140563) (lf 35737953542169) (lf 4722803383716721393696) (lf 105562780467216)) (node (lf 1318945) (lf 106115489988768) (lf 62129722712109) (lf 1335354)) (node (lf 3825541159) (lf 1695823) (lf 66528306159669) (lf 12885770304))) (node (node (lf 113809185431691) (lf 1466419) (lf 1108003719927611542) (lf 8658067553)) (node (lf 963853893275631750) (lf 67624059232283) (lf 1892455) (lf 10201022488)) (node (lf 35736342700049) (lf 98531217785703672605851654) (lf 7449927727) (lf 1335416)) (node (lf 58827831894059) (lf 1071970524325265550) (lf 8121147447) (lf 126457662455886))))) (node (node (node (node (node (lf 1335431) (lf 138552290541646) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 53331750412305) (lf 7986798647)) (node (lf 113811198697607) (lf 133602945163411) (lf 53332287332377) (lf 8657969249)) (node (lf 3246879176145877778452) (lf 4501284809600976371738) (lf 4353927054535982596166) (lf 15369175064)) (node (lf 106113677893785) (lf 118210990497927) (lf 16040911055) (lf 11677491246))) (node (node (node (lf 11208417415) (lf 16912449632) (lf 11208417415) (lf 11208417415)) (lf 4058562945784431853606) (lf 1728595) (lf 4722911483303528562744)) (node (lf 6493974569610265067656) (lf 9002857885867424759956) (lf 120960373571738) (lf 3211569)) (node (lf 7969822186296669536392) (lf 139100905971869) (lf 9076843046387410583718) (lf 15369207836)) (node (lf 1417385) (lf 14564335817) (lf 1085498367919587536) (lf 117659958689846))) (node (node (node (lf 11476770955) (lf 16107044970) (lf 11476770955) (lf 11476770955)) (lf 35737416622097) (lf 14832804051) (lf 139104664395965)) (node (lf 14161240211) (lf 9076626847213796245654) (lf 1135028616360984732) (lf 3285391)) (node (lf 103914386137229) (lf 35738356260921) (lf 1049465172316979368) (lf 786462)) (node (lf 100616656707719) (lf 14027432139) (lf 135805995212979) (lf 868410))) (node (node (lf 112711552966797) (lf 106114751766673) (lf 135804250415315) (lf 974959)) (node (lf 47830836371475) (lf 106115288719541) (lf 106994141352965631956762658) (lf 126453501706256)) (node (lf 18144022437905) (lf 811075) (lf 1080994217999302828) (lf 14362632278)) (node (lf 11342766217) (lf 114912858300615) (lf 139104664576213) (lf 14362001475)))) (node (node (node (node (lf 89070240874630) (lf 14362165334) (lf 89070240874630) (lf 89070240874630)) (lf 11611234445) (lf 132505178595533) (lf 16577880247)) (node (lf 927837190414786694) (lf 1089971177395601554) (lf 119311441764505) (lf 3187075)) (node (lf 88520954929289) (lf 68723839311931) (lf 128108608643271) (lf 133051108442136)) (node (lf 105563922071704) (lf 127008023044231) (lf 1974385) (lf 11677769774))) (node (node (node (lf 84122371432583) (lf 1876074) (lf 84122371432583) (lf 84122371432583)) (lf 97318524477583) (lf 16309199059) (lf 8389615723)) (node (lf 7674638256168252850312) (lf 4353710855362368126998) (lf 53332555767837) (lf 3195205)) (node (lf 32437673631771) (lf 1135011022027194524) (lf 66528037642343) (lf 133051376877596)) (node (lf 1876141) (lf 14564270217) (lf 1085497268139327664) (lf 12214681654))) (node (node (node (lf 13624270987) (lf 133057014022256) (lf 13624270987) (lf 13624270987)) (lf 62126769446957) (lf 16443449557) (lf 139104597278908)) (node (lf 86321931657363) (lf 35737953558581) (lf 6376054863) (lf 83572547584016)) (node (lf 8117414157133615939732) (lf 106115557171377) (lf 61030076801067) (lf 868382)) (node (lf 127005338427527) (lf 14832771277) (lf 1108019665060905138) (lf 16912449594))) (node (node (lf 17043571204103) (lf 132504104607913) (lf 135804116164807) (lf 909375)) (node (lf 118207768879251) (lf 101717107875993) (lf 827491) (lf 9664659472)) (node (lf 53328528793617) (lf 1876169) (lf 7584211047) (lf 15436374118)) (node (lf 15637815465) (lf 131405532717255) (lf 1135041812513980596) (lf 16107044931)))) (node (node (node (node (lf 4764917767) (lf 138552827412566) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 132505178595473) (lf 1112522164304265398)) (node (lf 97316511015053) (lf 12685058227) (lf 14832787659) (lf 3350935)) (node (lf 101715094446217) (lf 68723839311925) (lf 131407143526599) (lf 10940022812)) (node (lf 1368227) (lf 1646665) (lf 4722875450107926020144) (lf 131953073193006))) (node (node (node (lf 110511187435657) (lf 983141) (lf 110511187435657) (lf 110511187435657)) (lf 8781442908838841073806) (lf 14430134419) (lf 8255266875)) (node (lf 10134659219) (lf 101717107957911) (lf 12839492372788570325020) (lf 3211591)) (node (lf 10537361547) (lf 4362592287) (lf 66528037642281) (lf 1335326)) (node (lf 56628003282983) (lf 13893214411) (lf 4501537042520552914994) (lf 138550679928886))) (node (node (node (lf 7453250302387237781643) (lf 138554706460786) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524526737) (lf 9003002018649834406036) (lf 1056887)) (node (lf 954862087250813074) (lf 66524816023607) (lf 53332555800609) (lf 95667175669776)) (node (lf 3468267126628559306774) (lf 869298094524989600) (lf 1941613) (lf 16912449566)) (node (lf 8486285992611741450374) (lf 14832738445) (lf 2007157) (lf 12885729344))) (node (node (lf 25840603750407) (lf 8855301943827497320616) (lf 972895731106496662) (lf 2015470)) (node (lf 118209782145171) (lf 833265998702641304) (lf 1908965) (lf 10939990040)) (node (lf 35736342732817) (lf 1630279) (lf 7449960527) (lf 16241279011)) (node (lf 1400875) (lf 936862535504150670) (lf 8121147507) (lf 13825212494)))) (node (node (node (node (lf 13355786375) (lf 868448) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488486540) (lf 941365585509941392) (lf 66528440295513)) (node (lf 97316510998665) (lf 12416622741) (lf 14765670602) (lf 3260709)) (node (lf 119309428007049) (lf 139101174472885) (lf 135805189808295) (lf 105563585773596)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 132507057856721) (lf 12214288438))) (node (node (node (lf 1138699) (lf 131956831289446) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 1744981) (lf 4722929499901061201980)) (node (lf 10403111059) (lf 135801968320663) (lf 14832738461) (lf 3318163)) (node (lf 86322065875085) (lf 4228309039) (lf 132506789404841) (lf 12885426206)) (node (lf 88859811084653856798556166) (lf 113263389532298) (lf 135806129692851) (lf 14362001466))) (node (node (lf 95118293049483) (lf 132503030849705) (lf 4353854988144777773078) (lf 1007735)) (node (lf 17044108140551) (lf 66524816023605) (lf 4722803383716721328160) (lf 113259361976336)) (node (lf 18144022470681) (lf 106115221553312) (lf 139104396091597) (lf 12885426211)) (node (lf 7046766631) (lf 61028331806735) (lf 68727329415253) (lf 131954281152576))) (node (node (lf 96216999387271) (lf 63225475784723) (lf 1777753) (lf 8658067521)) (node (lf 963870386017198226) (lf 67623924883483) (lf 65427989127267) (lf 105563317338136)) (node (lf 53328528744465) (lf 118211393167559) (lf 7449731119) (lf 16912769148)) (node (lf 58827026554891) (lf 1712209) (lf 7986896999) (lf 13825294414))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x216e371824b0f19 0x217612582510f09 0x217436b82490db9 0x217e1d3837490bb) (w 0x21861fe839f07f1 0x1e4a431c5f90a0d 0x1e5a432c83f0ae6 0x2196432856f0afa)) (q (w 0x2092433c0710451 0x1c22434c81d0a5e 0x1234386486b891a 0xfe2436c8511042) (w 0x2072437c0830822 0xd32435c84310d6 0xe9c24a487184a2 0x21d6248837490e7))) (q (q (w 0x21de19a83330f01 0x56a43cc2d70c51 0x1034373487b866e 0x15bc339487d907e) (w 0x1422440c5f910ff 0xb341624883836a 0x221e0f48548910b 0xfea444c5fd0c4d)) (q (w 0xf1c42f488b8042 0xdd2447c3fb111b 0xb12448c411082a 0xee41ba4893850e) (w 0xfac1d5802c8773 0x225e1ff84e0912b 0x1cb244cc2490699 0x1204314489b861a)))) (q (q (q (w 0x227e1668628913b 0x1382450c0db0589 0x11ea451c40d02fe 0x17ec40648a581e6) (w 0x15d441f48a78bf2 0x181440a48a98ada 0x1e2a455c8a71086 0x1ed2456c79b0bf6)) (q (w 0x1e9a457c5fb0c12 0x22be45788150bfa 0x1eb2447c88f07f9 0x210a458c5f90bfa) (w 0x22c645887b50c0e 0x8a2459c04b0949 0x5b437148b583fa 0x120427048b782e2))) (q (q (w 0x1efc3e087cd1173 0x22f615085f29177 0x19e42f283110c79 0x91429b85948623) (w 0xe7c1d3847a848b 0xac1c281d6917f 0x230e297850a9183 0xdd2462c52f0c55)) (q (w 0x147423d48c7881e 0x3840ad48c98cee 0xa22465c34102d6 0x84432648cd852a) (w 0xc3c1a448cf841a 0x234e33e817111a3 0x223246ac32502a1 0x73429148d7888a))))) (q (q (q (q (w 0x236e30a867691b3 0x19da46ec3370695 0x1d9c00748df8c22 0x238e177812091c3) (w 0xd7a472c3310695 0xce439e48e784de 0x4d409b800e91d3 0x3a476c75d11d7)) (q (w 0x1d8400748ef8efe 0x23c63b5800e8ec3 0x1ad23aec75d001d 0x23ce35183690d2e) (w 0xd7247ac38907e9 0x23de1918651042e 0x23e625e83b70949 0x8d243ac48f10e9))) (q (q (w 0x183423a48fb839a 0x162c3c248fd886a 0x185416248ff8fa2 0x13e427d864a9203) (w 0x20142fe87a49207 0xcc419e873e920b 0x242605f8102920f 0x242e39d86090e89)) (q (w 0x8e23adc75b001d 0x9541ae42018402 0x2052487c323121b 0x24463e987a705ae) (w 0xdd2489c1cd0595 0x12043da4915897a 0x209248bc7a90f4e 0x24663d487d505ae)))) (q (q (q (w 0x246e40485fb1049 0x1e7448ec2550365 0x18fa48fc83b0efe 0x96c3ce49218c5a) (w 0x1d9c0d9491f923e 0x1ab41b447679016 0x13e427d864c8d5b 0x20ec3bf81b29247)) (q (w 0x2496191835c8eff 0x249e3df85fb0f99 0x24a63a285fb0ea9 0x1d0a495c5fd0ea9) (w 0x14e2496c7510ae2 0x1a8a497c5730afa 0x19da34bc19f0d2e 0xef425246a38c1e))) (q (q (w 0x134426487469263 0x247612d891c9267 0x24d627a84fb0b99 0x24de3e084c90f7d) (w 0xb2a49cc43708f1 0x1e1249dc1970336 0x17dc3f0493d867e 0x17f43f1493f8fc6)) (q (w 0x17f441249418f42 0x18043f049438f52 0x162c33b49458fa6 0x25261318358928f) (w 0xfea4a5c56b0ced 0x1a1440a494d8712 0x19f433c8824929f 0x1d1c341875492a3)))))) (q (q (q (q (q (w 0x1a04343882492a7 0x1f5434187e292ab 0x1a2c342882492af 0x1a0c3da495792ae) (w 0x247449249598f52 0x206c413878d0366 0x9a41ae49258ed6 0xb0a4aec32312b7)) (q (w 0x2224afc1970336 0x25861fd83f5009e 0x8c44b1c2970585 0x1e0a118c95f123a) (w 0x1cf24b2c739067a 0x25944b3c3430676 0x7344b1891c92cb 0x17ec405495f92be))) (q (q (w 0xef424f49639072 0x1d442b6874e92d3 0x7342c4852892d7 0x25be0e6823c92db) (w 0xfec1fc839500aa 0x1d0a4b8c0850b16 0x1d3a4b9c74d0af6 0x1cca4bac7430aee)) (q (w 0x1ca24bbc30f061a 0x1f2a4bcc7c5061a 0x1ce24bdc72f061a 0x1e124bec73f066a) (w 0x25f64be83370686 0x15bc3a688c30ea1 0x3a461c74d0ea2 0x24ec00747598eb2)))) (q (q (q (w 0x1d94007493b8c2a 0x202426687448ecb 0x13343a6497f9266 0x13943a74981903a) (w 0x139440f49838ea6 0x26164c184cd1046 0x206a4c3c29901b1 0x1cda4c4c74b099a)) (q (w 0x5323b5c76b099a 0x17e4461498b897e 0x1a0c42148c38eaa 0x13ec2e5498d903a) (w 0xd0c115498f89ea 0x75e0cb81d69323 0x16ac2d483a90a8d 0x15d42b788469327))) (q (q (w 0x70412d823a932b 0x18142ff8812932f 0x1d3409787289333 0x1a0c428499b8f8a) (w 0x16b24aac9551042 0x1e5a4cec3a7075a 0x1e524cfc8470af2 0x267e4cf85730ada)) (q (w 0x26863c584810f35 0x1e344d1c579103d 0x104c29e83b2934b 0xdb41b88424934f) (w 0x26ae2ec86289353 0xc124d6c38d07f5 0xbda4d7c31503fa 0x18a24d8c1a7035a))))) (q (q (q (q (w 0xa043e049b3890a 0x198c2fa85b5136b 0x207427286150f52 0x183441185d90c22) (w 0x209c499881f1012 0xa0418149b7904a 0x11c02680a69373 0x26ee2ac8552808f)) (q (w 0x15a24dec5a91041 0x7c42d685a907a2 0x10ac23b49bf8356 0x69c0d682f49383) (w 0x27160f281d49387 0xedc1f8887508ed 0x271e21b80ef0952 0x18a24e4c4270b65))) (q (q (w 0x273637a89cb891a 0x27324e7c5590c75 0x17d41de800f138e 0x133426587430cb6) (w 0x155c2d58750938f 0x8ac2a8823f0496 0x19c433686630cea 0x27462158374939b)) (q (w 0x1b41da83eb1399 0x198c14085b4939b 0x274e3a985d90e7a 0x1ce436981bb1399) (w 0x26044c189d2939b 0x1854308860d0e76 0x17d43aa897f0eae 0xeca4c1c9b7099a)))) (q (q (q (w 0x8fc11449b783e2 0x27561ff83fa93a7 0x21024ebc4f90ad1 0x204a4ecc6110c1a) (w 0x27664ec880d0c16 0x19b44edc1fd0459 0x13343a749dd8ce2 0x17643aa49df903e)) (q (w 0x278e11f822a93c3 0x1d5a4f2c3af0075 0x183440a49e193c2 0x183c40949e790aa) (w 0x18343d949e98f4e 0x24f4c9e90c2a 0xe52346c68f0d1a 0x9f4159468f873e))) (q (q (w 0xb6c14089e693d7 0x27b62fa82b10566 0x18fa4e5c2db1395 0x156432049ef8bb2) (w 0x27ce01483fa93e3 0xfe24fac2db0561 0xc12347c3fd0d1e 0x8124fbc23903ee)) (q (w 0x24441a449f98416 0x8f44fc823a93f7 0x27fe22384c693fb 0xac2500c3090691) (w 0x8fc1a642b1836a 0x65c0cc823c9407 0x19d44fe4a058cea 0xb5c38849fd940a))))))) (q (q (q (q (q (q (w 0x65c0ea4a0585aa 0x9bc197835883ab 0x1e6a503c1a70352 0x1e12504c7cd03fa) (w 0x18a2505c78105ae 0x12d431f4a0d85b6 0x28462098374941f 0x19c43318281060d)) (q (w 0x28560dd822c9427 0x16a42d583a9083d 0xb5c1a64a178cea 0x103412585989433) (w 0xab250dc66d0cb6 0x13343a14a1d8376 0x134c3a34a1f8996 0x192a50fca1f0fee))) (q (q (w 0xc341a44a218bae 0x2896338865b1447 0x1c12513c2810559 0x1cfa514c6f5099a) (w 0x133439d4a2b85ae 0xa042dc4a2d8f52 0x183c30984ea945f 0x28c642d822889d7)) (q (w 0x127c48ac4b91229 0x19b4518878c9467 0x1dac0074a318ce2 0xfd41d38476946b) (w 0x233a51bc37506fe 0x81451cc1ad0be2 0x1d3a51dc49f0972 0x19b433184cd0aaa)))) (q (q (q (w 0x18343088981130a 0x155440f4a3d92fe 0x26143368663147a 0x25fc30686111302) (w 0x7dc51d83b5147b 0x18343b589891306 0x8aa51dc97f086e 0x23ac2514a3f8376)) (q (w 0x38415748eb8982 0x11da521c2db1483 0x1d42522c87501de 0x1b2c34d4a4784c6) (w 0x7ec214819f0d76 0xab40dc85550b72 0x17d44e385dd0bb6 0xed4338866d0cc6))) (q (q (w 0x1d543a087350e92 0x1d4c30a873b0502 0x19420dcc60d099a 0x2474131831f0ace) (w 0x1cfc0da88f7046a 0x6e424d8a25055a 0x1cf416d81790502 0x1d543a987150da6)) (q (w 0x17d4266874f0e76 0x262449986710cea 0x18444c089850c2a 0x1dac475897f0c1a) (w 0x287c04183b71306 0x1f041408a428373 0x209441187470853 0x6340dc45db8f52))))) (q (q (q (q (w 0x28a42ed8a1f0106 0x18344c1876b11d6 0x17d4338897f0c2a 0x17760dd89dc8373) (w 0x1cf42ee81b90e71 0x176c266874f0e76 0xedc1f88a451452 0x287c4c486710bea)) (q (w 0x18444c0860d0c2a 0x10dc51d80b300da 0x28da059ca3512fe 0x127c05f84b9097a) (w 0x28d421b80b30952 0x26244bf89830cea 0x12f442f40b3943e 0x19d424f83f50972))) (q (q (w 0x1cf42ee87388373 0x176e266874f0e76 0x1ea441284291045 0x1cea214c671099a) (w 0x17d4214874f139a 0x18444c089850c2a 0x21d451480810c1a 0x26241c581b9076e)) (q (w 0x2cc50f80871306 0x1e320dcc97f08ce 0x207c3d487c10bba 0x28bc39e44298bb6) (w 0x119e331873b0ea6 0x1ea44118a2f0f81 0x26143318467099a 0x16cc2ab8a2088cf)))) (q (q (q (w 0x119e21384668bb7 0xe2c01081b908ee 0x185450f85f50166 0x25fc30889810c1a) (w 0x13c23384a88167 0x18542fa80b30096 0x25fc30889810c1a 0x192c20985668167)) (q (w 0x1ce20dcc5f106ea 0x1b8a233c78d099a 0x175c32745dd80e2 0x28d2365c4ab0d77) (w 0x21d4522847701e6 0x26244bf83b707ce 0x24544b44735943e 0xef41fe846f06fe))) (q (q (w 0xdfc48a47418cea 0x1d2633a83fd093e 0x23ae33889ed0e79 0x36c47584cd0bb9) (w 0x105451484770852 0xdfc1fd8735111a 0x24cc33a84b906ea 0x185451681bb0e82)) (q (w 0xedc308898108ce 0x25fc4c480b30e92 0x284a214ca1f1306 0x208c3e085dd83fa) (w 0x1d4c2ee873c8e6b 0x128c0968735099a 0x1854516860d0852 0x10a623389df12fe)))))) (q (q (q (q (q (w 0x7540d381a90371 0xedc24b8375112a 0x10ac1fe83fb146a 0x10a4239846f086e) (w 0x183430886150cea 0x262450f80b30e82 0x192a0eac98312fe 0x159c214c651054a)) (q (w 0x6e61ba84130372 0x17c411c82170c95 0xfec0dc81ad1472 0x11bc21584970373) (w 0x17761db860d0cea 0x19d41ba837f0371 0x85c11c41b98c1a 0x8e239ac6750422))) (q (q (w 0x194444ac20d0426 0x27f239ac6750e6a 0x11dc05f8a35004e 0x2cc3a0864b089e) (w 0x260c4bf8989143e 0x8e2475c4a303aa 0x23ac2b385a3040a 0x1d043b5867507ce)) (q (w 0x287c1db81b90bba 0x75439a897f1312 0x8e20dcc9830166 0x8140ec88eb83c6) (w 0x6e41fd838b13fa 0x18543b586750e6a 0x2cc0ea87410c22 0x260c4bf8989143e)))) (q (q (q (w 0x78c01381d88373 0x1cd633a8239047a 0x11dc39a81f71479 0xdd41bf83fb111a) (w 0xedc2ee81b90972 0x18543b58675076a 0x262450f80b30c22 0x6e60ea898312fe)) (q (w 0x6e41fe846f0e91 0x25fc4c48a1f0166 0x8f2059c9830cea 0x155c2a841b980a2) (w 0x11be21385b883ab 0x29a2eec2eb06b1 0x104c1fd473584da 0x1d262d185668e83))) (q (q (w 0x169a3b5c9c90945 0x9f4156491d8a7a 0x271e22986509307 0x18aa4e4c1d50b4d) (w 0x91c37549cd8a5a 0x88412489dd8f2e 0x277642e89dc9427 0x2886334865b1189)) (q (w 0x12a2512c2db0fc5 0x15642cb4a37886a 0x161c1c483fc9473 0x23d62c388f49477) (w 0x189a51ec3150e3d 0xac23e4a458a5e 0x11341ba4a49804e 0xf3c45f84791497))))) (q (q (q (q (w 0x8c01583f6949b 0x29461bf83f4949f 0x151a46bc8d708f5 0x294e2d385ab03de) (w 0x295622783af06e9 0xbe252bc38b08f9 0xf2425142f9834e 0x296e13e830694b3)) (q (w 0x154252ec1bb0a11 0x14bc2ca45db8bb6 0x29862ac859294bf 0x298e338866d1169) (w 0xb14532c1e503ad 0x1bdc0074a678596 0x29a62eb86288def 0xa741ae4a6b8b9e))) (q (q (w 0xa5c1ad4a6d86be 0x17ca537c8cd0512 0x52a538c647054a 0x3a02fc05f0642) (w 0x7ac17b41a18342 0x67a539c35d06b6 0x84c1ad48f391e6 0x113c3254a7586be)) (q (w 0x13a627a84e894ef 0x11e253cc40d09c1 0x229253dc4350c1a 0x114c2e548a590ea) (w 0x29fe21784a314fb 0x1e52540c30d11c9 0xe8423c4a838c66 0xf5c0554a8588fa)))) (q (q (q (w 0x198c0ab43d7879e 0x2a260968156950f 0x272a52cca590951 0x38c0ab49cb8bfa) (w 0x17dc3394a8b89a2 0x2a3e33e8672951b 0x2a461d4839f0a51 0xefa549c12f1515)) (q (w 0x2a56251849f00a6 0x2a5e14d85c50be1 0x15a254cc6850691 0x1a24339456987aa) (w 0x2a762eb86249537 0x154254fc26f0b51 0x2a86317856d0ab2 0x2a8e00f83a50079))) (q (q (w 0x15a2552c18706b5 0x2a9e2d685a7042e 0x26742d4856306e9 0x2aae03981589553) (w 0x2ab619e812f02ad 0x2abe297848d0c55 0x2c405680190079 0x2ac61c4847c8033)) (q (w 0x23ae2c588eb0479 0x2ace029804b07f1 0x1e4c55ac5f90ce5 0x3942304ab790ca) (w 0x2aee0b58a8a9573 0x2af61a080eb02ad 0x2afe0e4853f0a45 0x1382560c26d06bd)))))))) (q (q (q (q (q (q (q (w 0x12ac26e4ac3880e 0x2b1e4b28672958b 0xd6a564c1e303ad 0x12d426e4acb864a) (w 0x71c17782c8959b 0x1ad635a8368959f 0x482568c6310ce5 0xd043c04ad3805e)) (q (w 0x218e297886295ab 0x137a520c3411481 0x5bc2704ad787fe 0x2b6e297850695b3) (w 0x11e256ec5f50ce5 0xfd256fc4750052 0x2832570c3f9004a 0x7c41af4a0d890a))) (q (q (w 0x19d413785ad15c7 0x2b9e1ff859295cb 0x2ba656f839308e9 0x75a575c6050ce5) (w 0x2bb616182c5004e 0x2bbe1ea83cb093d 0x1ce2578c37908b9 0x2bd636b8af382de)) (q (w 0xb0a57bc3410e71 0x268426e4af985d6 0x2bf620284da95f7 0xda257fc1c90a45) (w 0xac1c846b18d62 0x14aa580c5210a46 0x221c2954b03871a 0x8c1fd48878a42)))) (q (q (q (w 0x2c1e0ab8738960b 0xda2584c0e102ad 0xa6c2f946b38d66 0x1892585c5cb0baa) (w 0x2c3629785f90d02 0x1ce2587caeb0f15 0x9cc36b4b1182e2 0x2c4e0b8816f0f0a)) (q (w 0x16aa58ac44d093d 0x12e43254ad795ae 0x2b5656a8738962f 0x137a58cc0eb0f01) (w 0x182c33b4b1b8956 0x2c7e1c48474963b 0xd32590c67b0ce5 0x2ec4c34b2385aa))) (q (q (w 0x13a60ce84e8930f 0x74a146c19b0519 0x13ec2f641d3832e 0x17c627d85f08bdb) (w 0x80a276c19d09d9 0x66410242038332 0x7660cb81d8840b 0x17ba147c19b051d)) (q (w 0x66c14545ef89f6 0xa260cd82888517 0x17ca45ec4fb1179 0x13e42b345f389f6) (w 0x151627b85448acf 0x151a2a4c4f70a91 0x66c466454789ee 0x25b6309896c919b))))) (q (q (q (q (w 0x27124eec34513b9 0x13ec52a49c5832e 0x27e60cc89f894ab 0x2a5a275c19d09d5) (w 0x114c5384a9789f6 0x2ac63088ab094e3 0x230257bc33f15ed 0x13c429c48c1832e)) (q (w 0xc4631883108a73 0x6fa29dc4f10a75 0xd841be41938326 0xdee1b0837a837f) (w 0x232a0cac19509cd 0x13c4497437d899a 0x232e1c089a689cf 0x1d22497c6831395))) (q (q (w 0x162c437474989f2 0x269e0788ace90df 0x912451c6871145 0x66c53742458d02) (w 0x29be3438a789397 0x8c24afc34f12bd 0x18c44d742318cea 0x232630888c8935f)) (q (w 0xaca469c33711a5 0xd0452143398672 0x2b3e1a082ae9487 0x2a4a592c4c908c1) (w 0x1a2c26e4a93867a 0x2aae2698aaa964f 0x164a594c4cd02ad 0x230c3a64b2b8ade)))) (q (q (q (w 0x2abe3418aae9187 0x19ca55cc4831571 0x1a4c0004b2d8c12 0x1a5634a80008d27) (w 0x67a000c6910001 0x1a740cf46918d36 0x1a7634f819e8d37 0xda20cfc6a1033d)) (q (w 0x1b3400043698d5e 0x1a6e366869a8003 0x1ac21b4c6cd06d1 0x1b1c34e469f8d92) (w 0x1a4e35f86928d3b 0x1a52350c6bf0d65 0x65c00746958d56 0x6960d2800e832f))) (q (q (w 0x3a0cec19d001d 0x66c00741998332 0x68e0d1800e8337 0x3a355c737001d) (w 0x1de400746af8ede 0x1ace3ba800e8d63 0x3a35fc717001d 0x1dcc00746c78efa)) (q (w 0x3e36a800e8d93 0x6ca003c0070365 0x340d9400b8016 0x13bc1b38194801b) (w 0x6ce27a84ec832b 0x29c2276c449152d 0xf443a446cd89f6 0x9162b982448dab)))))) (q (q (q (q (q (w 0x257a38bc4d11579 0xd3c11847378c26 0xcee19d89ae8463 0x2a4a1a7c00312e1) (w 0x5bc555474982be 0x1dce2fc8aae8edf 0x22ea3bac6091571 0x15d43394779926e)) (q (w 0x69c2a385ac8efb 0x233245dc9d7042e 0x1c0cd4937856e 0x160c1fc495f8016) (w 0x26be1ea85aa92e3 0x299a532ca650595 0x2392538c0050186 0xeec2524a93861e))) (q (q (w 0x1ce4075845e952f 0x2ae62af8a52955f 0x175253ec44714f9 0x2b3a55ec5cd0892) (w 0x267c3394acf81d6 0x2cc62c08676965f 0x1ce2599c5770ce5 0x22b43394b3582b2)) (q (w 0x2ce62fd8672966f 0x169c2d6821713ad 0x2cf617283489677 0x1e2459fc5870ced) (w 0x2d0e0718aac9683 0x2d16327821b0acd 0xd72599cb330f29 0x280c2d54b478642)))) (q (q (q (w 0x2d262fe86729407 0x1d625a5c5811639 0x2d36005800d000e 0xd7417982f104d2) (w 0x56a5a7c79106b6 0x18dc3394b5181d6 0x2d563ca878316a7 0x1e0a5abc04b0111)) (q (w 0xc2454c47838c6e 0x78c1614b598ca2 0x2d763178b2e96b7 0x19da5afc38f08f9) (w 0x11243274b618b06 0x2d962b8867296c7 0x65a5b3c0db08f5 0x175c2d94b698046))) (q (q (w 0x2db6309867696d7 0x13c3ac4b6f8b02 0x2dce2ec8b0c96e3 0x11e456f80bf0eb1) (w 0x2dde319867296eb 0x1d625bcc42708bd 0x127c25180bf00a6 0x19ca5bdc47915be)) (q (w 0x2fc09c4b7d8c6a 0x2e062ac863c96ff 0xd7c1ad821304f1 0x2e16071815a9707) (w 0x192a5c3c5ff0ce5 0x4b42514b45968a 0x2e2e09684a49713 0x17c2538c0c914e1))))) (q (q (q (q (w 0xbb45524b8d854a 0x2e46012847c971f 0x2e363258b8d0ca1 0x2d325c9c5e70b95) (w 0x2bf43cb4b4d8f22 0x7860f0853895fb 0x131626184c506e9 0x2e3429cc44d14ed)) (q (w 0x2e5629e852094ef 0x2e5e1c285810c22 0xd725ccc0f503a5 0x1c641928b9b84e6) (w 0x5fc0ba87850dae 0x2d325cec15d0302 0x16a25cfc2f305e2 0x172a5d0c5ab0752))) (q (q (w 0x2e8e30685e7085a 0x18a25d2c5e90b99 0xda4361862503c2 0x2cdc2bb879483c3) (w 0xc7c1368b4c966f 0x2ea609a8758974f 0x12de34f86bd096d 0xaac3c086130589)) (q (w 0xb3406d85b704fa 0x16de18e800a8557 0x2d7a34fc3cd0151 0x47c05446bd81f2) (w 0x125416383cd023a 0x146c36b888d152a 0x11f43b7844f0742 0x1ce404885cf0baa)))) (q (q (q (w 0x1af43ac80c501ee 0x128c096805316ea 0x1e043cc8435093e 0x17e42fe85f70f26) (w 0xf743c88b330bea 0x47e59b84ab0f36 0xf3621a860d16f5 0xd22155c2ab08bd)) (q (w 0x2dbc3c94b3782e2 0x2bf42fe87810bf2 0x47e3cd8b33023e 0x11e24e7c5d9139d) (w 0x1e6457ec0f5086a 0x17d42fe85f70f02 0x268424686f91666 0x47e3cd811f08fe))) (q (q (w 0x17c2599c03503e9 0x261c0934b5f8536 0x2dee2eb8b0c96eb 0x2eae29583a30a45) (w 0x1e525d6c40509c1 0x1e0208fc11f0f06 0x27342944aaf955e 0x2ec61668348975f)) (q (w 0x2ece308838f08f5 0x1d625dacb290e71 0x32a5dbc0f301de 0x31c21e4bb9819e) (w 0x14f459d4bbb894a 0x56a5dec36b0b02 0xefc2524bbf81b6 0x10f400480c71783))))))) (q (q (q (q (q (q (w 0xb343154bc3952a 0x4ac05b80d8978b 0x47c3c640b78252 0x2f1e25a84de823f) (w 0x2f2625f84bb06e9 0x137a5e5c27306bd 0xac0e94bcd880a 0x2f462af864a979f)) (q (w 0x129421383b50bb5 0x2f3c29045db8946 0xa541464bcf8a46 0x5625e9c2cb0592) (w 0x3e45d94bd5825a 0x2e265c4871697af 0xf3c42f4bd9884e 0x4bc182485f889a))) (q (q (w 0x2eee5dd849e97b7 0x2c925eec1350945 0xd40944bdf81c6 0x2c1e06d8b0697c3) (w 0x193a5f1c43b0ba9 0x36c5944be58436 0x2fa61e7837497cf 0x19325f5c063014d)) (q (w 0x5ac39c4bed8ac2 0x161c1c4852097df 0x2cd60368b3497e3 0x1a9a5f9c3b71775) (w 0x11ea129c2530d36 0x1d62353c38b1116 0x1e12445c08100fa 0x47c5a04b119622)))) (q (q (q (w 0x2fce1b88bf29683 0x1e545fac6330ef9 0x2d045fcc79317ef 0x1a9c5b883fa97f7) (w 0x2cd25b8c38911ea 0x7b401d4bfd825a 0x2f242524bff86be 0x117400b81be9803)) (q (w 0x30c23d41bf88be 0x2dc658f838916e2 0x1be2601c04d07f1 0x11fc246847b176e) (w 0x1be40018b98976f 0x11fc2468bb708f6 0x10ac07b8ab09733 0x8c1ba875903a6))) (q (q (w 0xfec1d683b7077a 0x161c3c88b7111ea 0x2cba5b8c1e90712 0x17644904bb78bee) (w 0x301e1f3849e980b 0x1ada604c77d0f25 0x17dc5fd4c0b86d2 0x2d325fdc7990f36)) (q (w 0x99c5d34c0d863e 0x30325d3c35f06b6 0x62c5d34c0d8646 0x17dc3088bf8974f) (w 0x2fe65fd87990f36 0x282e1668ba71415 0x2c425cfcb9f174d 0x5744908309169e))))) (q (q (q (q (w 0x1e742ec8bef0df2 0x1e645db84dd0f32 0x2d3c5728c0c9243 0xffc37c8ae59622) (w 0x137426d815d173a 0x1e6c3cc8bb71242 0x1e345fc89a117f6 0x74a490c7991506)) (q (w 0x6241ad4a838046 0xf261e48a4a9623 0x128a5aecb5d0f29 0x2ada5d3c5cf018a) (w 0x1e6c5a087950f06 0x10e407b84788f07 0x2ede1e585a6956f 0x2942508c40f1421))) (q (q (w 0x18bc3be4a518826 0xdc4249477d8f2a 0x2d843c44bf986d6 0x22ea3c1c783023e) (w 0xa5c14448bb8796 0x303613485aa97f7 0x294a5dbcbb71675 0x14fc54f48bb9176)) (q (w 0x2bee3068afa981f 0x1e4c2fa877d0f39 0x304649087830c16 0x1e0416d8a0b0df1) (w 0x17d420686d70c56 0x14bc30689a10c1e 0x1e6c30587930f2e 0x136e30689a109b6)))) (q (q (q (w 0x1e1438c8325169d 0x1be40ae818302f2 0x105c5724a0b973a 0x2e7437c8a0b0dae) (w 0x304426d8afb02ba 0x47c3c489210f06 0x2b9c5b844db8f1a 0xe245f8852b0a5a)) (q (w 0x267c3168b868f07 0x282e2fb879a9243 0x2fc4295853f1731 0xddc4ea4ae58712) (w 0xe6459249d580da 0x1e1c3c781e10c4a 0x18443c141e18b1e 0x24842ac87930b0e))) (q (q (w 0x1e243ca81b3133e 0x1e743cb8799023e 0x1e2c3008b2e8f07 0x1e743cc862d0f06) (w 0x1e6c2ec86248f07 0x282c3088bf10a5a 0x1e543ce862d1812 0x47c3c4878b1416)) (q (w 0x1844572879a8f0f 0x282c3c38c090b06 0x47c3c4878d0f16 0x1e1e3ca879d0c5a) (w 0x109c4b48ba90945 0x14b429082ab071a 0x12ac30086250c52 0x160c31684b50e32)))))) (q (q (q (q (q (w 0x136c2ec811f0f12 0x2c640f042ab8f1a 0x1e6c2ec82ab0c26 0x136c25884ad09fa) (w 0x6cc3c386010f1a 0x30243cc87830f3a 0x1e1c30087950c5a 0x1e643c1879d0366)) (q (w 0x6cc3c384591342 0x1ce43cc878d0f06 0x1d645f38a5683c3 0x128c09681350e72) (w 0x12ac306843512d2 0x47c3c484b50e32 0x1e3426d879d03c2 0x1e0e0e88b028557))) (q (q (w 0x14a23c3c43b17b9 0x22b23c7c1d1071a 0x2c1429448ad8556 0xdd41c684130a7a) (w 0xef41db842f0eb2 0x161c3c884a50946 0x2cd41fd49218c16 0x1d641c6812d0b0e)) (q (w 0x22b45ae8921026e 0x12d438c81e10f0e 0x136c255878d0f3a 0x1e3444b811f0f12) (w 0x1e4c302877c915b 0x1e74155878b115a 0xaae3c682ab1342 0x184423d80c3163d)))) (q (q (q (w 0x2fc558477d8712 0xeb444348ad818e 0x157c5c648878a42 0x4b4583492186e2) (w 0xff2505c4a31562 0xdd41db88f917fa 0x161c3c88a0b0856 0x14ac5b883a90712)) (q (w 0x18441c481b317e2 0x161c15584db0956 0x1ce2505c11f0f12 0x2d0430987810e2e) (w 0x128c0968a0b0f16 0x2b9626d84ab084e 0x2aba573c1e303a5 0x1e2c3008b410c26))) (q (q (w 0x268457287991416 0xdd24d0c78d1416 0x17fc5fb4a0b87a2 0x26863cc89a10f26) (w 0x4b455880db1769 0xdfc583847c955f 0x2abc2748ba3092a 0x128c1db812d10ea)) (q (w 0x18341e68435093e 0x136c255878d0f22 0x47c3c482ab1342 0xf363058b3e8557) (w 0x26864d0860b1681 0x18143ca857516a9 0x26843c982ab0f16 0x268658e81e08557))))) (q (q (q (q (w 0x2c3a445c88b15e9 0xef431787590716 0x222c1fc83fb0f2a 0x12d438c81e10f0e) (w 0xaac26d84ab0f3a 0x1e4c08f87890f1a 0x1e2a557c9a110ca 0x1e442fa8605114a)) (q (w 0x25a41f387590ce6 0xdd4317842f093e 0x1b5c20884150f2a 0xaac5f786f90f22) (w 0x12d438c81e10f0e 0x1e343ce811f0f12 0x15d455784db0956 0x1e341558af30f2a))) (q (q (w 0x1ce23c8c9a10f26 0x1d6400f80af1626 0x105c1fc83fb077a 0x2bcc36b815d0f22) (w 0x12ac0f087871116 0x12d438c811f0f12 0x1e3415584db0f3a 0x1e4c2fc879a83c3)) (q (w 0x7842b585870ce6 0x1e243ce87950c5e 0x23dc5cf411f823e 0x57439c81710f0a) (w 0xaac08f8bef0df2 0x2bd43c684db0956 0x19ca08fc2ab0f1a 0x10e423a41e19156)))) (q (q (q (w 0xc740a542ab86fe 0x1b5e2f4864e89b7 0xce237cc5e90c99 0x1a0c3cd43398502) (w 0x128a08fc78d023e 0x85c32647198272 0x1d6611f83588e73 0x137a3c4c965023d)) (q (w 0x30c0cb4791881a 0xe2c23d479d804e 0x23de56284a49117 0x26863d785770f49) (w 0x2452557c2e50f69 0x12342704ae58742 0x11ec222888e95e7 0x28e257aca570716))) (q (q (w 0x18bc4f84a398ada 0x2bee03c815893e3 0x1a52582c2490695 0xd22583c1310266) (w 0x67a18bc2df062e 0x2df2587c2410486 0x2c3ad4b138bfe 0x1eba58cc7ab001a)) (q (w 0x2d2c0d94b358aee 0x8bc2924b418a42 0x2d04305888f0366 0x15e42ba87810f5a) (w 0x15ac3d587af133a 0x1e941d083ad06da 0x8bc5734b35966a 0x2cd43d84ae78046))))))))) (q (q (q (q (q (q (q (q (w 0x2e9a59ac7af0ada 0x2d06226844f088a 0x124c07784391561 0x128a5a7cb41092a) (w 0x124c226844517aa 0x1ea40b7894b0c22 0x1cec036866d0cde 0x2cd42ba87ad0db2)) (q (w 0x1e042b583fb0106 0x1ebc2bb87a50af2 0x2d760038b1896ab 0x172a5b8c5130469) (w 0x283a5ccc44f088a 0x1fc11d4a0f92ee 0x2e7e1328238973b 0x1cea5d3c5a50475))) (q (q (w 0x19b420b86d915b2 0xffc32c87a908fe 0x15b43d885770f4a 0x2e9a56ccb550f5e) (w 0x2141fe4b558a26 0xdd42228968974f 0xfe442f8b35081e 0x2ea63d5856b010a)) (q (w 0x2ed63d8856d0f5d 0x76411e4ba99752 0xa5c3274bd591d6 0x2ea61de8ba897bb) (w 0x2ea43c085790f5d 0x152e2a5863c9753 0x2fbe11d89f90479 0x8da5fbcacd0f6d)))) (q (q (q (w 0x48211bc5150b42 0x2c640c8803b053a 0x16b412f826304ca 0x193c2b08205046e) (w 0x59437d8bf70a72 0x242439d871b1576 0x11fc251812d026a 0x19b42b5866f0cb2)) (q (w 0x15b43d885790f02 0xe343ad83890f4e 0x2ea43d785750f5a 0x2b641f383f10f52) (w 0xdd4222844f08a2 0x8de3d58b35076e 0xfc625280c7093d 0x1eb41c6875b046e))) (q (q (w 0x2ea456c87af0aea 0x8dc2268492846f 0x15d43d68389166a 0x8ea11bcad90f5e) (w 0x8dc4d0453984ca 0x29641df84a8846f 0x13a42e986169577 0x2c663d58b5c95b3)) (q (w 0xd7a59ac1710e75 0x2ea61368b5d85e6 0x2fde18e82f106b5 0xd6a5fec267168d) (w 0x1a2c3394c09863a 0x19d4041823a9823 0xc8418e8b189827 0x305e28f81d8982b))))) (q (q (q (q (w 0x30660a880b902a9 0x2c40f983b10031 0x306e0f481d88033 0x16aa60ec1c50469) (w 0x19f426e4c1f8426 0xbc41798b189843 0x30961c083749847 0x11242f84c2791f2)) (q (w 0x12c51a4c298b7a 0x1d544f0892e9857 0x30b40ea8a76985b 0x198c33685b109ca) (w 0x28a44ef849b076a 0x25fc50f83b710ea 0x24ba0eac4cd1312 0x7543a985cb0bae))) (q (q (w 0x127405984fd09d2 0xedc43a8a290eaa 0x13344c4897f143e 0x28d45248bae83ab) (w 0x1d342c388ad0712 0x1d5451482db03aa 0xedc1de849d10ea 0x262405986690cb6)) (q (w 0x11fc2668a1f12fe 0x22b6059867683ab 0x301a0bcc1790e29 0x277a5d7c47d149a) (w 0x1c5439e831513e2 0x12ac48a8bc90eae 0x10ac3a8865b093e 0x301e4c4897f06ea)))) (q (q (q (w 0x75451a80f91459 0x11d442f84a3017e 0x2ebc60383bd07ce 0x10ac3a38a1f0166) (w 0x105c4bf898906ea 0x2ebe50f8411082a 0x2caa603c0bf1469 0x196c4f08b0d09aa)) (q (w 0x127a26ac7550a5e 0x13a426a875314fa 0x2cc4ef86390ab2 0x287c47a89810e8e) (w 0x1d5c3a8897f175e 0x30b64c483751466 0xe2c52b802107ed 0x4b419d873c985f))) (q (q (w 0x2f2438a84a913be 0x30b44378467093e 0x287c4c48a330eae 0x1f460384a8985b) (w 0x30b41bf847d07ee 0x287c4bf80b3185e 0x7f42a94c07975e 0xf6c39e8557185b)) (q (w 0x30c6331866d0932 0x23e40fb89bb0ead 0x261402e8c3100ae 0x162c1ba846713be) (w 0x1f41fb83f906fe 0x26044c486630cda 0x1d445d78a1f11ea 0x25fc60384350856)))))) (q (q (q (q (q (w 0xe2c04083f680bb 0x1c5419d89de9377 0x12a409681350e7a 0x20c51984670eae) (w 0x160c1fa83f906fe 0x287c4c48437180e 0x172603c97f175e 0x301c51a807d12e2)) (q (w 0x2ebc50f897f1376 0xe2c04083fa80bb 0x2cc5b08a1e92e3 0x30c648a84a2980f) (w 0x74c2e781a90be5 0x30ce29085290366 0x287c2c38a211301 0x1d4416d88ad1443))) (q (q (w 0x11d43aa847f180e 0x28d261ac97f0166 0x30de4bf80f701f2 0x28a461b8c351459) (w 0x2cc23a847d0922 0x287c1bf805d077a 0x19b42ed4c3592fe 0x28b22edc6630cd2)) (q (w 0x26142ed4c39986e 0x1d4c4b885871302 0x127421a8497146a 0x2ebc4bf8c35086e) (w 0x1744ef8a1f077a 0x11f40ea8c388bb7 0xef44bf80b308ea 0x261456d41d5943e)))) (q (q (q (w 0x19b427e84e91746 0x1d3256dc97f0cd2 0xddc3aa8adb0712 0x245421584a303aa) (w 0x25fc4c485db06ea 0x287c02e83b70e8e 0x1d4a2edcc070ea2 0x156406285d509aa)) (q (w 0x2a8226ac4370eae 0xdd426a8a7f130a 0xdfc4c084e9146a 0x262405983890716) (w 0xedc1da874712fe 0x176c3ab8a1f077a 0x1744ef8c070ea2 0x2dcc2ea875289ab))) (q (q (w 0x11f423f80c10eaa 0x2c2a550c43708ea 0x2dcc3a9843514fe 0x28a43ab8755091a) (w 0x13a45508a35114a 0x25fc4c480b309fa 0x287c1de83b70e8e 0x1d5c603875100ba)) (q (w 0x30ca550c4d50bb6 0x6cc5a08b4f075a 0x11f461b80c1110e 0x28d404184370efa) (w 0x2cc2c3897107f6 0x25c650f897f1312 0x2604550849d03a9 0x301c2ed84d512e2))))) (q (q (q (q (w 0x287c5d7805d077a 0x12c250405d8e8e 0xef41fa83fd10be 0xfdc6178b5683ab) (w 0x162c24f84a910be 0x177c47944d588ea 0x154c2d981fb0bc2 0x7ee33186690cda)) (q (w 0x176e04280871469 0x7ee299853103f5 0x286c298c52f0ea9 0x160c2c5875108ce) (w 0x1b4c3a38a1f115a 0x161c456405d80ba 0x17650f805d0e9a 0x14ce23a879d08f5))) (q (q (w 0x128a158c2b10a55 0x7f42aa45df889a 0x69c12c89928bc3 0x1c9419d87c091e7) (w 0x127c413812d1792 0xdfc1f78a330952 0x25fc4c480b308fa 0x162c233805d099a)) (q (w 0x25c650f88ad13be 0x209451482db1441 0x28b423f88751437 0xef41f78c3708ea) (w 0x26240598a590952 0x22b42c1882112fe 0x25c402e84cd143e 0x28a603e8a349443)))) (q (q (q (w 0x217c26a83f7185e 0x25fc4c480b308da 0x25c405f88ad143e 0x209a26aca210936) (w 0x2f2448a87250676 0x1f0426a847506fe 0x13344bf89890166 0x277c2c5846700ba)) (q (w 0x28840968a1f115a 0x3cc23f8a1a89ab 0x30dc51a8a2d15be 0x288405f84d512d2) (w 0x22b42c1882112e2 0x133450f897f0166 0x29dc41344d580ba 0x16524b8c5570ab2))) (q (q (w 0x159c1e889bb10b6 0x209c5c6864f0436 0x25c458685d70bb2 0x19b432d882510d2) (w 0x17426688230856 0x162c24e858f08fe 0x25fc26a843513be 0x286e50f85871302)) (q (w 0x1044371885b10cd 0x1f041d381fd06ea 0x286c51a804b07ee 0x19c42c5846713be) (w 0x133450f89890cda 0x1194215843700ba 0x22b426a849d12fe 0x2cc2c38886915b))))))) (q (q (q (q (q (q (w 0x25fc2328a1f1312 0x209a50dc58f09aa 0x25c42a84a219472 0x26044c284a5076a) (w 0x22b44ef81b31436 0x17426686630cda 0x22b626a897f086a 0x2614331866d1391)) (q (w 0xdd45cb83ad1302 0xedc44689df0366 0x20842c18435076a 0x287c4c4842b115a) (w 0x13544bf805d099a 0xfd452888c692e3 0x22b4410858312e2 0x133450f898908ca))) (q (q (w 0x25fc26a842b00ba 0x216c51089de88cb 0x28d4025808511f2 0x196c23d83fd0042) (w 0x25fc26a84370166 0x208420883ff08ca 0x1742668a1f081e 0x15640fd8b2a915b)) (q (w 0x1da440c87e90cb6 0x135421a8823084e 0xf0402e84cd12fe 0x2dac32541fb9302) (w 0x208c21386630cd2 0x13344bf84d5086a 0x1f040fd882700ba 0xe244c089df130a)))) (q (q (q (w 0x103c1e88821115a 0xdd421a8a1f07fe 0x26244bf84d50856 0x1f020fdc05d099a) (w 0x28d2456c557185a 0x1a9c1fc88b39166 0x10dc50f80b303f6 0x7ee232897f09aa)) (q (w 0x11ec1fe80211165 0x287c05981fb06fe 0x11944bf84d5086e 0x1c453187c083f7) (w 0x1054459c6e310b6 0x287c233805d099a 0xfdc0108c2a918f 0xdfc23d88c712e3))) (q (q (w 0x135421b8a1f0166 0x11c44b848c792fe 0x25fc26a8437143e 0x11445683da92e3) (w 0x25c423d838b146a 0x10dc05986630cda 0x2614463837508ce 0x161c4c089df086a)) (q (w 0x162c25285831042 0x10ac23281fb143e 0x13344c4897f09aa 0x104445943db80ba) (w 0x277c463837507b6 0x162c252882108ce 0x287c4c481fb0b06 0x1354215805d099a))))) (q (q (q (q (w 0x16e20fdc46512fe 0x208c21386630cd2 0xfa45488981130a 0xedc1ba837f0a66) (w 0x287c1de89890856 0x2cc02e84cd08ca 0x7ec4bf84d5086a 0x28b421a8823136a)) (q (w 0xdd41bf847b186e 0x262426a842b076e 0x11944bf805d099a 0x287c0fd83bd0166) (w 0x119c4c28a5c87b7 0x161c2c5852d1302 0x28b41ed86a70766 0xdfc23d8c370036))) (q (q (w 0xedc1de8375146a 0x19a4336846503f6 0x10dc50f89890166 0x25fc26a84350856) (w 0x1334434882083f7 0x19b428443db80ba 0x135421a89850cd2 0x16e2232c98112fe)) (q (w 0x7fc34b800104fe 0x1fa4331866903f2 0x208c21387691032 0x135421a898513be) (w 0x6dc02e84cd12fe 0x28a20dbc981037a 0x135421b8a1f0102 0x6dc51881ff92fe)))) (q (q (q (w 0x141c1bd86b70d72 0x119c1ed8465037a 0x160c2c5806d1042 0xe5c1bf83f507ee) (w 0x2624334866d122a 0x13344c283dd1266 0x23d44c0843500ba 0x13540fd8497143e)) (q (w 0x7f43e041b792fe 0x17426689df1462 0x6f60ff806d08ce 0x19dc0de85831041) (w 0x1742668a1f0166 0x20844e78824837b 0x196c0de83f90b06 0x277c25588230cc6))) (q (q (w 0x7ec24b8a1f086a 0x6dc413897f09aa 0x2cc4a3805d099a 0x21a42cc40b3943e) (w 0x216c1ff866d0cb6 0x161c20a84131042 0xdfc24b81bd07fa 0x7ec05983cf06ea)) (q (w 0x13344c484d50856 0x17650f897f00ba 0x1742c585db07f9 0x2cc1e7837506fe) (w 0x10dc21581fb092e 0x26244bf8a1f09aa 0x2ce1e3841e80bb 0xd220dbc5df06e9)))))) (q (q (q (q (q (w 0xc34338865b05aa 0x7ee060819a837b 0x12a4252844717d1 0xa2213fc39f03ff) (w 0xf6e2ea85cb0536 0xe4a232c8d707f5 0x119e23e84790742 0x175226ac4350ba9)) (q (w 0x142621a85cb0536 0x10d428482890ba9 0x6de52c81b68bb7 0x12822efc2511525) (w 0x734164465b877e 0x19a623884a88cc7 0x1a9e0cc81970479 0x148429581e903a5))) (q (q (w 0x1ade532890083a7 0x2a020b9c1730379 0x111423d41bd82ee 0x1b8a3b4c38b14ae) (w 0x9241238821082e 0x20661da85548fd3 0x14a2456c5871359 0x103437048b3875a)) (q (w 0x235e1c4852a918f 0x1c8a499c9110699 0x9fc1fc49718982 0xe141ba427f87fa) (w 0x26061c481d292ff 0x6a40f2828d0589 0x23924c2cbd303ae 0x92c36d49898492)))) (q (q (q (w 0xd84605837a935b 0x26d61248b2286f7 0x13d427b8bf11055 0x28ec2328ab09393) (w 0x6ec28544658712 0x14a61c48528939f 0x11ea13ac41704e9 0x13a24efc3ad0746)) (q (w 0x7f41804a1b8a2e 0x84410e8056943f 0x26140118bd29443 0x8c012852a9453) (w 0x11e41c281b6945b 0x92411441b788fa 0x28d659f84e89463 0x159a531c1b5044d))) (q (q (w 0x29961ac864d042e 0x207253bc4470879 0xe0c3a04a818376 0x10bc61847418b06) (w 0x2d8c6184aa186ea 0xc0256dc36d0972 0x3944fa4b2b84fa 0x2d061d1839493eb)) (q (w 0x2b425a7c3a10729 0x1e43694b578cf6 0x1c436f4b6380ea 0x1e825b1cb630e86) (w 0x1cea43bc877127a 0x56a49ec343067e 0x2a043d44b6b80f2 0x2ebe3438bac9503))))) (q (q (q (q (w 0x1f5439f816f0db9 0x1d0c097872097d3 0x4bc3964c078f7a 0x1c82605c7c90ea2) (w 0x164a615c807159a 0x10d42e54c2f8cf6 0x1f4403c873e9867 0x2c00386b0986b)) (q (w 0x9540034c37906a 0x9544af4c3984b6 0x8341024c3b84b6 0xd6461fc235187b) (w 0x32620c2c30cea 0x1c3ae4c438e96 0x1aaa622c7c30016 0x310c3a5800b000e))) (q (q (w 0x311e58c83411887 0x8d2474c8e90e75 0x2c0038199032e 0x8d40258b689893) (w 0xcf43cf4c4b8472 0x313e4748c4d8682 0x346224c5185da 0x24f649e8ad4988b)) (q (w 0x189a56ac00d1891 0x1d4a313c66b0cba 0x31262eb89e10b9a 0x314e62889070e79) (w 0x291262ac00d0ec1 0x315262bc66b0cba 0x31563ec80070016 0x22f2479c58511e5)))) (q (q (q (w 0x1ee262cc5cd157a 0x31444838c53066e 0x314e2c2823498a3 0x16a42d683d113ad) (w 0x317624087d298b7 0xe421c6c38d0059 0x79411a43919756 0x271c2f84c5f83d6)) (q (w 0x31860198122938f 0x315a5f2cbe50c95 0x15844794c578bb2 0x7ac0f2823298c7) (w 0x17be4e385ee98cb 0x271e203840d1001 0xde4338866f07c5 0x1cc424686f298cf))) (q (q (w 0x277e4ef854698d3 0x31ae338865d1585 0x19da636c6151271 0x10dc5584c6f8b12) (w 0x31ce3b987c898e3 0x1bf43e687c50f82 0x31de24688a298eb 0x31e633a858908cd)) (q (w 0x65634b86c10329 0xb2a360c60d0ced 0x1ea263dc6150396 0x18a263ec78d067e) (w 0x13a263fc66b0cba 0x1d41f14c818b02 0x2bc1e9806a9907 0xf542b34c85814e)))))))) (q (q (q (q (q (q (q (w 0x2b621eac64f0c9a 0x138c2a94c878c16 0x199432e863c9913 0x15643a74c8b8ab2) (w 0x323e0e7823a991b 0x8ea5cec1c31739 0x310a648c021004e 0x1942649c25f04b2)) (q (w 0x7343a64c95922a 0x19bc2bc8575023e 0x4dc252466d8cda 0x32662b98598992f) (w 0x1086210836b0845 0x108e3a289291139 0x1d5220fc371083d 0x134102489d8bf2))) (q (q (w 0x69c62f8c9b8476 0x310a62fc1eb03ca 0x48a64ec26b04e2 0x1a0c45c4c9f806e) (w 0x24762c0891c9943 0x1d5244ec89d0e99 0x16042a34ca38bee 0x632652c5ab0b5e)) (q (w 0x112454a4ca78982 0x32ae02981389953 0x2522656c5850ced 0xb9c4b28907063e) (w 0xdd2657c73d11d2 0x17fc2834cb18836 0x298633d8a608a0f 0x1522659c3270c9d)))) (q (q (q (w 0x32de0f88cb5875a 0x1d5a65cca7f06e9 0x1d5265dc73d0c62 0x160c2d64cbd8902) (w 0x209c3418858997f 0x3144092495192a2 0x1f3424286fc9983 0x33161d485489987)) (q (w 0x331e24084850e09 0x331c38884831049 0x20242468702998f 0x1d1c24686f49993) (w 0xd7a665c33d0eaa 0x333e12d8ccd85d6 0x18f2668c0c90519 0x332440a4cd38aae))) (q (q (w 0x120c3fa4cc9998e 0x24ec4704cd58e02 0x3366246875499af 0x1d0a4b7c58912dd) (w 0x142e2858379128e 0x336e23a83a315d1 0x337638784831045 0xd6266fc4e90ba9)) (q (w 0x8d2670c2550646 0x3041464ce3809a 0x194a672c2c90586 0x31743f14ce78ace) (w 0x32f43a24c5d8c2a 0x3304674c0f5197b 0x96c12a8c430546 0x1d1c628835b06be))))) (q (q (q (q (w 0x185423d4cc188fe 0xe943aa84810e8a 0x3304087847f0e8e 0x23a4198873f12ca) (w 0x32f2675cccb067a 0x72c01d4cbd8c2a 0x43c67582c90382 0x32f4660818b18a2)) (q (w 0xcc439f89650e8e 0x33ae19e88e91996 0x1d5424084790e89 0xb1409389870896) (w 0x33ac6748cbd08fe 0x31443a38cc1030e 0xcf439f88e91996 0x310a198c9650662))) (q (q (w 0x8ea474c321063a 0xf640344c5199c6 0x9bc1348c4280d3 0x7bc0f4823a997b) (w 0x135630684d49983 0x2c92584c15f1611 0x71456a4ccb86f2 0x2c72671c4f509d2)) (q (w 0xe9401d4ce98b12 0x33ae23d81290056 0x22dc36981830e8d 0x33b63438c98916f) (w 0x33be133826d1631 0xc0a678c12f0675 0x33d618a8cf3825e 0x1e9267bc0d10255)))) (q (q (q (w 0x15e43394cf980f2 0x33f62f5837499f7 0xd2a67fc5791169 0x4aa680c30d02f6) (w 0x340e2a383ad0762 0x1b52275c4f509d5 0x13e42b446d5842e 0x2fc63088bf08ad3)) (q (w 0x2fa2611c2ed1845 0x61c5fb4be9916e 0x34160c58ba897ef 0x303a60bc02b182d) (w 0x184c35e4c0f8b02 0x2c5e2f38b168d7b 0x2ada549c67f1525 0x19ec51c4ab78c2a))) (q (q (w 0x2dc633a8b709a0f 0x257a284c60d0a11 0x19e4602495f801a 0x27c633d89f0980b) (w 0x318a60ec5891839 0x161c46b4c63835e 0x31ee07c8c7a91af 0xaaa684c05d0f11)) (q (w 0x19e418b42ab8c1a 0x2d562c28b54862f 0x176a5a8c4d116a1 0x1a1c5e645db8c1a) (w 0x30b631b8c2c979b 0x2c2a543c665150d 0x13243ba4b0b931e 0x2f7e2418bde8eeb)))))) (q (q (q (q (q (w 0x1ada5eac58b17a9 0x1a242ef46b78c2a 0x26d619989b48bbf 0x28c24c0c5871301) (w 0xdcc56d4a31866a 0x28363048a0c95b7 0x2aa2685c6791519 0x1a1c5b24aa9835e)) (q (w 0x343633f863e96cb 0x8a259ec6831679 0xccc5914d0f866a 0x13462688b849647) (w 0x1172530c56d14c1 0x1a0c2704d11899e 0x226619a88989a27 0x280a3bcc9550ef1))) (q (q (w 0x17f41584a038d0a 0x234001808e8563 0x3fc0028100811b 0x3fe3088b1e811f) (w 0x235a080c58314a1 0xd045a848d78c22 0x2c7e2c58c7894a3 0x30b25a8c4cb1799)) (q (w 0x132c5d74bcd8af2 0x11962c38464975f 0x26d2479c1af11e5 0x18444c049b58d12) (w 0x30b63168d0a9303 0x2f1a265c4cb16c9 0x60459e4b658cfa 0x2f1e2ff8bf4967b)))) (q (q (q (w 0x2dda44cc6891131 0x101c6414b778c02 0xd625fac4c906f2 0x16fc5af4c798542) (w 0x209c0b2873296bf 0x31163e18c449907 0x342e55e85f30b99 0x2f4a5c8c0211721)) (q (w 0x1409c4d158396 0x15d43e34d178006 0x15bc4314d198f8a 0x346e4d8835890c7) (w 0x347601585151835 0x13dc10d8ad51699 0x2b3268fc5ad0b56 0xd62690c6710cba))) (q (q (w 0x2b54691c2e7063e 0x201c20386f09a4b 0x1b4420387209a4f 0x314410882049a53) (w 0xb9c1ac4d2b846a 0xbac1738ad49a5b 0x34c61b589d69a5f 0xaec1ac85470436)) (q (w 0x34ac0e681c10cee 0x16b462789650b0a 0x25942c285ab1a67 0x70456a4d3587fe) (w 0x34d42b08caf1a56 0x25943a585850b56 0x34d61ff8c4f067a 0x241a15fc2bf0ced))))) (q (q (q (q (w 0xc546024d359a6a 0x34e6656897c9a6f 0x2b541ac82970589 0x8444c94d3b9a5e) (w 0x265c11c8d3d835e 0x265e2c2823b039a 0x1c8c4048b65102d 0xbac1738b4c9a7f)) (q (w 0x13dc27c85a8969b 0x350e1bc8d109a83 0x265c0368d3518cd 0xcf43a585851a5e) (w 0x319e627890712ca 0x22c1ae809b0b55 0x8d4628820d0422 0x319c3a68d35839a))) (q (q (w 0x161469789970e86 0x241c4b2833d0e96 0xfb42954c67989e 0x84414385ab0366) (w 0x16140e682350596 0x1d4c21985d09a8b 0x1d1c21185d713c2 0x1d543a5865d1422)) (q (w 0x13a469582b51a66 0x1aac6a2899318c6 0xb343a28c67010a 0x1614697899705d6) (w 0x241c4b2833d0e96 0x11142994423989e 0x34ac1f68a1108fa 0x35144c989df0b5a)))) (q (q (q (w 0x16143a580850d56 0xad462486288867 0x264c63184e91a56 0x1d54198866b0cba) (w 0x1d2c2c28d2f059a 0x313c483896505d6 0x108c2198d35067a 0x1614697899705d6)) (q (w 0x241c4b2833d0e96 0x34ac4c942b5989e 0x108e2c286130576 0x844219c9cd0b51) (w 0xad40e585d1846a 0x1d54198866b0cba 0x16146978423059a 0x259419e874b05d6))) (q (q (w 0x174215acc4f120e 0xb3469782b50572 0x313c198866b0cba 0x25942c2874b120e) (w 0x23ca15ac33d0eaa 0x161410d820d11f6 0x7340e089928847 0x326c11a45d18b0a)) (q (w 0x16143a585d111e7 0x278431e48fb8846 0x1d5c33b860f0ea6 0x23ec2c28d2a932f) (w 0x241c4b282b506b2 0x151a624c33d189e 0x32bc4cb45479a62 0x155c62481c115aa))))))) (q (q (q (q (q (q (w 0xd64184842311f6 0x313c332865d056a 0x161419e874b120e 0x13843a342b592ca) (w 0x265e2138d1091f7 0x65a624c0550d1d 0x1446254c678016 0x148c5d585489937)) (q (w 0x25b44e68754995f 0x6cc1438199004a 0xb2c16682eb195e 0xcf4335865d0592) (w 0x184c48382b50662 0x8ec6288235189e 0x1974535496d8b12 0xcf43aa83310cd6))) (q (q (w 0xb341758caf0366 0x7ec0cc82c30186 0x8d4628896d0042 0x313c30985890476) (w 0x1d324b6c907056a 0x19743a88755118a 0xad4198833d0cd6 0x30f41ac48c5859a)) (q (w 0x23146288235120e 0x19ac66548c592da 0x19ac32e8bc49a23 0x34ce20287469a63) (w 0xcc4338865d11f5 0x1d0c19e8d3302ba 0x23142c5833d0ea2 0x2f141af4671856a)))) (q (q (q (w 0x1d543a6852f0ce2 0x19ac32e896d0ea2 0x241c15a8331067a 0x2a8448a8a968ce3) (w 0x23ee18f8c42918b 0x33844b6cc8d0ead 0x24041ac82971886 0x14bc1988d310382)) (q (w 0x19c40e6874d0eaa 0x241c19e82b50ea2 0x19bc32e8593189e 0x7343a687550a5e) (w 0xad43a88d330ce2 0x2a5e19e8743189e 0x25b447dcce111f5 0x2a5c15c83590b26))) (q (q (w 0x14bc0e0866f0cba 0x19c40e6874d0eaa 0xad43a88d33189e 0x164e483833d0e86) (w 0x164c3a283791185 0x7343a681b50e86 0xcf415a8c4f0ce2 0x1d4c307850a8b27)) (q (w 0x313c337866b13c2 0x2c3419e87550a5e 0xcc4166835911f6 0xad43a881c1036a) (w 0x19c40e6874d0eaa 0x18ac19e8907189e 0x14bc198866b0cba 0x19c40e6874d0eaa))))) (q (q (q (q (w 0xcf415a8751189e 0x1d1430a8946856b 0xcf46278593056a 0x8fc68342b592ca) (w 0x241c13086d28663 0x259415a833d081a 0x1b8c20487f68a17 0x21c04286aa8b27)) (q (w 0xcf428587468ce3 0x14c6298874c8a17 0x6ca331c6130cc5 0x73429182c3050a) (w 0x95462182e70b12 0xcf415a896504b6 0xcf42988907189e 0x184c29845238a5a))) (q (q (w 0x1664627833d0a46 0x142c11f866f0cba 0xcac327450b856a 0x2c00686a68a47) (w 0x14c612a825b1872 0x30e4005800d0d5d 0x1b1a461c25b04aa 0x20e4003800b001a)) (q (w 0xe461c8852a91f7 0x25942858a47120d 0x193a15ac33d056a 0x84045433d8982) (w 0x1cf2285c23b18a2 0x7046224907856a 0xd4418e83211882 0x34ac219496d856a)))) (q (q (q (w 0x25243e682cd0572 0x98c335865d12da 0x120c06080090b0a 0x3b437e80f70f7e) (w 0x34443e24433856a 0x105c11d87bd039a 0x25b62c282b50136 0x347c690831f0f9d)) (q (w 0xad40e082b91292 0x34ac2c282630442 0x1c740c6896d0b56 0x98c3e084830866) (w 0x1bf43df815d0b0a 0xad407680db01ee 0x108c6974433989e 0x35041af835d189a))) (q (q (w 0x31424b6c58504c6 0x1614648875d057e 0x241c4b6843304c6 0x120469042bf856a) (w 0xafe15f8c4e8867 0x1aa4b6c4170319 0x176466949e187b2 0x1f3c3e587cd0ba2)) (q (w 0x311469d831f0c1e 0x98c6a086650cba 0x313c0e082bf0b0a 0x25242118309056a) (w 0x32b215fcc4f04c6 0xafe62782bf0576 0x31446298c3d1291 0x108e15f82630b0a)))))) (q (q (q (q (q (w 0xbac1088b6f1325 0x313c6a084231a5e 0x98c2c282bf18a6 0x108e13785dc857f) (w 0x19422eec0f51201 0x17bc5f64a478ac2 0xafc4b24a978ac2 0x10262048d06857f)) (q (w 0x20e441a85d91075 0x23bc2ec8c369077 0x1c005800d0d8e 0x340ce483b9076) (w 0x2f1627a80070016 0x1aa261cc00d032d 0x1834619469d8d3a 0x183421a8ade8d53))) (q (q (w 0x237e2c488de9867 0x310a61ec5d70d51 0x16145cf4c4184da 0x31364f8874e973f) (w 0x1372646c18906b9 0x62413c4cd39992 0x11f41d08a4a9a3f 0x16843264d2188f2)) (q (w 0x34c657785669a5f 0x322a650cca10e89 0x151c62d4c8b8bb2 0x34ce07b89008a8f) (w 0x34d630981cd0585 0x34ee3a685750e9d 0x31326a2c48109b9 0x15451b4c4d896a)))) (q (q (q (w 0xad437e4d4780a2 0x2c00686f69a93 0x352e38380070e0e 0x3400580070d91) (w 0x1c0cc4d4d905e 0x1c3b24d4f801a 0x35463fd800d0016 0xdea6a9c2b50609)) (q (w 0x157c64a437b8882 0x181c52e444186ea 0xb0a52ec57909ca 0x15e441e4d558506) (w 0xad467f4d578afa 0x356e2728bcc9ab3 0xc126aec0711321 0x18d44dc43058c6e))) (q (q (w 0x357e20c83749373 0x2b526b0c581179d 0x180c5204d639a82 0x290640987030f4e) (w 0x359631a86330f8d 0x1c0a6b3c6071081 0xaba6b4c0eb01c2 0x19ca6b5c2810c06)) (q (w 0x1c4784d6d8d06 0x289a6b7c00b001a 0x81411c4a27856a 0x35ce00180231ae3) (w 0x7944e28d7583b2 0x1cf407187be938b 0x38c3d34d778dfa 0x1b8a6b4cd690df6))))) (q (q (q (q (w 0x8a26bcc16702d6 0x2c0074d7b856a 0x35be40d8d6e9afb 0x2c00680070d5d) (w 0xc7c1ad4d7f9056 0x30de0068c369b03 0x33fa6c1c1bb1321 0x1c46bd4d8580e2)) (q (w 0x1ed40dd88429b0f 0x362e02e86729b13 0x36362bc81fd1b0d 0x128a6c7c417197d) (w 0x364621a8a591a42 0xe8e1d183ad11f9 0x364e1cf83a711f9 0x3040cd83bd19b5))) (q (q (w 0x30cc47e85cf0a1e 0xdd41e4845314fa 0x18346c88a370746 0x143e21a84a314b2) (w 0x2aca1f2c4d307c9 0xad45ab4cdb8b16 0x2be63078af896af 0x2262181c2b50605)) (q (w 0xd226cac2e502d2 0x14ea6cbc2d502d2 0x1fda0efc50303be 0x15f4339450380f2) (w 0x3666038887a8a77 0x204a6cdc337120d 0xc0a6cec6030c12 0x21743ef4d9f825e)))) (q (q (q (w 0x15e43ff485d9426 0x7ac13b4a138afe 0x368e2ac8bcc9b43 0x2b405481ed04ed) (w 0x3696130835c84ef 0xf8a6d3c26706b9 0xbe26d4c3790af6 0x33408342f9835a)) (q (w 0x35a40ab40cd8d32 0x15b44084107856a 0x36ae2b08699901e 0x2a4a6d6c4ad0d41) (w 0x83c1024daf8306 0x36ce26c89f09b63 0x1ad227fc4ff0b29 0x36b2256c4b1095a))) (q (q (w 0x16c467244b18962 0x2c0e0e78b029b5b 0x22b26dac2cd1131 0x186431e4db78102) (w 0x1745ab4db98b2a 0x36f62b68b569b77 0x2fba6dfc0850471 0x72c11d4dc1810e)) (q (w 0xef43ce4dc3810e 0x187630e83489b8b 0x56231fc65f0c7d 0x187431f4dc7960e) (w 0x1f41de83f88c3b 0x3726099868c8c7f 0x27ea6e5c23f1525 0x244454c49fb856a)))))))))) (q (q (q (q (w 0xd226e6c2b5102a 0xc3c33f8dcf856a 0xad46cb87029ba3 0x4bc3914dd38f4e) (w 0x375e15a86729bab 0x2cdc4044dd98c62 0xc3c15a867f166f 0x1efc3e989110e8a)) (q (w 0x37760b888089bb7 0x203a6efc2d71ba1 0x19dc4ec8de18aea 0x1d9a6f1c56b0b62) (w 0xbcc3b34de58642 0x379e1ae835f0642 0x33a440686071bb1 0x32b44084de98f4e))) (q (q (w 0x37a433c867b13ce 0x2fdc6f34de98b62 0x378c6f44de7830e 0xad44fb4de38f7e) (w 0x378e02e8de293ef 0x1a626f4c56d101d 0x6d44f64deb84c6 0x35a41be806d0476)) (q (w 0xdf63d382b50e06 0xad46f38cf30e45 0xdf433b49ed8c62 0x15ac3d3828113da) (w 0x204c3df8deb1012 0x379c1668a4086fb 0x1e9c409828106b2 0xc543918deb0f7e)))) (q (q (w 0xdf63df837d0612 0x2fdc12d82550ecd 0x2a3c40449ed9bce 0x367431882b500ba) (w 0x1efc3a2837d0f4e 0x290618e8de486fb 0xdf66ed8de306f9 0x5ac39189ed0e05)) (w 0x2fdc3914a8f82ca 0x1d9c0b381610e06 0x96c13082550dc2 0x19e7))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,70427603630808318149271692),(35,6494024117452704669832),(46,95),(47,58337054090517623562469515),(52,1067447679351627914),(70,113261375783055),(71,117659959230615),(89,941365585442832528),(91,534854176828936409132123234440),(102,64469342855604394662855955021918552082),(127,1040450275608510671),(128,1085485721589465289),(131,529893348547168792494691573786),(143,95663820357678),(185,3505174140419878133785),(188,702614870398582801),(201,10847144907794660253702),(202,282281160255261575416230772770),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(217,1982691),(219,74357461329000674691858582),(220,8781438400290404548747),(222,4722659249284238778385),(223,6612357715470792692375182931247176),(233,609138438938087850119729102982),(234,71939498959764629204025483),(235,1035923583082487942),(236,1035927981128999046),(239,13282196230454150496295),(240,69521130410832555129159742),(253,98416425255046),(255,1026935627563204762),(256,8781442908839042203787),(257,11678351531),(258,11544125578),(280,72241730306570348957933743),(283,119309226336310),(290,544997684566941737),(297,2271877479334687806636249575604240),(314,596750272947444991838423187624),(315,4868293345967603203088656224075916),(319,8781677113613797769358),(324,100067639189650),(325,133053122248883),(326,133052988022930),(327,133053122240658),(341,8966090515553747280019),(344,40878588655868441953462502933706235926),(346,516155),(351,16174817343),(380,105565532823704),(385,549472143847866394),(386,3947882487940049616922),(392,563016481123033141),(395,4612230989720588820512),(408,797205861105492048),(412,4353949547791886106646),(413,4612167936026263920666),(414,139104597016733),(423,64685206127272410331078795),(436,14499591248083033849922),(445,2373289537630070148210128476233734),(446,963870387560489046),(454,69823103782471361639809159),(456,609138438938087858917432672390),(465,133606300901577),(476,8412670174545636294795),(484,1026942225639629000),(486,16309346511),(490,1139544862250991788),(491,8154384215269987958920),(493,9076892583233458716818),(498,4058639521273291726862),(504,14765605011),(516,4612194984014454849553),(527,959381633421082768),(528,131955422773392),(529,1085473625686335657),(532,139104060407989),(537,37783396411919996259926045),(544,9335137994165783691452),(562,74357461329000674490499214),(563,74357424376962983069401222),(567,7785075503138874343474),(598,123315045737123898500644930),(600,122408351372412926619615298),(603,307039356319737415769300418588),(610,1139536064882999453),(613,4501537040870077489214),(616,3210012709596625575950),(618,133605831139506),(621,58337349238422802915295372),(627,13282155690358707970088),(628,1884387),(629,16577749175),(630,16443400371),(639,316948619769650501590033653808),(641,927794302950825999),(643,4243246590093725286470),(644,133605831139509),(645,71938687118358557056229520),(647,1094502817858248858),(657,76473561092630748780134556),(660,74357719601440901564063910),(664,71939498851661743459262606),(665,9076770979995400331402),(668,8892402596457726746766),(669,38690127764703505908482095),(674,131957033582760),(675,623994626362181098610017796264),(676,131957033337000),(677,316950433490448340107867422763),(691,131957301805228),(692,138554371711148),(713,927820695659610193),(731,68915893012521213693763723),(744,72846488521905530851418279),(749,1094498968694866066),(750,968375087236792473),(751,4612194960923368357905),(752,36876296263881447094837295),(758,138554908754132),(759,1103514965451964596),(760,134706416484532),(761,138554908508340),(782,2596457950851631942132952361041952),(787,544999333566079032),(799,1071971074416189579),(813,8117513261617339646090),(817,1040432681274695830),(820,968384983914987671),(822,824250548479680542),(824,932341339932188702),(838,14351864145614343323654),(839,71939572733228475556675718),(840,14315123789751604543522),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,131955757539414),(845,14499591230488700059682),(846,11695686131284848214050),(847,62871706699349633019265160),(848,14942313105852063088706),(849,16309403831),(851,8781438389294415822982),(852,134156727894231),(853,80273610948638),(854,14315123807345938333762),(855,1035908187906162790),(856,1089951383434608754),(857,1080944184179867760),(858,15052993570294320398402),(859,69521167552049472674644102),(861,139102986403957),(862,1040449725516931207),(863,702641815480746012),(864,16309403863),(867,80273610948728),(868,80273610948714),(869,139100838338653),(870,16443482301),(874,15906513073),(875,1139544311153000629),(891,684627416971264024),(892,1139544312226742453),(907,391843406298734618),(908,990907377212604554),(922,58336906516558436010918024),(923,69823878667341090608521391),(924,1139544858761240749),(928,1085481323139809415),(932,391845605254864921),(940,106115490054193),(941,819735405792378934),(942,80273610948666),(944,864771402066083904),(946,927821796849270862),(947,963869287847886934),(948,9076766475296865173639),(949,66496602225483340661547106),(951,3579024168757156331537),(953,4464621029226963206169),(954,436896997308817433),(956,1080981563682275360),(958,1040450275608486035),(959,1135006073687965820),(961,74357719596934552620556423),(963,133605428011155),(964,11677712430),(967,74357719601440901026996359),(968,38689795628729639024984081),(974,116009685147786),(1012,7711671320714378879023),(1036,7489927593560938135594),(1053,9298248983227028275317),(1069,783705507583754289),(1070,8855301942176215605295),(1071,125359158403281),(1072,1071970524325290126),(1073,544997684231815238),(1074,131956831797359),(1075,33247747651866065744683025),(1076,126451421356128),(1077,126454038577241),(1078,131951596798041),(1079,932357836364963985),(1080,38689795484596856347164689),(1081,119311240405144),(1082,1026940026482163865),(1083,105565331505215),(1084,38690090871222504912330807),(1085,3468280637427441385486),(1086,8855473062466563088465),(1087,38690127764709004070862910),(1088,38690127778219802952974398),(1089,6161744005855139651682),(1090,1107986125593690169),(1091,609139043659274608960014590150),(1092,4722911482203211235383),(1093,9076770979996004171911),(1094,1026940026280878283),(1095,71939498959765728715653262),(1096,1026937277300465809),(1097,9076892560141902332051),(1098,1071960626908471438),(1099,7711315536895518900256),(1100,508942495779250208),(1101,8855139778499468304443),(1102,15436013598),(1103,6825871834553210798168),(1104,1107986675685277719),(1105,4169401061505165893649),(1106,74357350589983389159465095),(1107,126458199482487),(1108,131956831281259),(1109,15436791927),(1110,1040445877024571527),(1111,14362787959),(1112,15436529783),(1113,74357719596929604415701158),(1114,33249407921889691860066318),(1115,9664208929),(1116,38690090776634818042658848),(1117,623994626362149572315262312648),(1118,138554908508345),(1119,1108003719860527254),(1120,7933005284633293947047),(1121,69521647212432485109850214),(1122,9335147001364232749195),(1123,7895855044022946676817),(1124,1040450275608158358),(1125,8892371093803075444872),(1126,101717040849042),(1127,139104596893867),(1128,38690238206454625577926688),(1129,4612122903329330626591),(1130,76472675527300427052957836),(1131,1040455773166624934),(1132,74357719601440902302064815),(1133,15973671095),(1134,4722659249833994616863),(1135,15503909039),(1136,963850593868234838),(1137,55314591967526261657600136),(1138,4722659249834732945440),(1139,1085473625417785504),(1140,869298643206905886),(1141,932341341543014542),(1142,86322065752122),(1143,1134987379708313724),(1144,80273610948704),(1145,1071953480082882726),(1146,1040449725382910154),(1147,61056436064227560790884384),(1148,139102114128026),(1149,98967590600824),(1150,133605160050886),(1151,1076465869292830766),(1152,968375087236792470),(1153,16980418780),(1154,113261912449102),(1155,516126),(1156,963870386218524806),(1157,117659958960158),(1158,869298093920985248),(1159,1139516820342284448),(1160,963875885588070457),(1161,9076838516396282732694),(1162,139103523545288),(1163,117659958714422),(1164,105565330866233),(1165,14362271840),(1166,1085497268072218825),(1167,9298028306845622304814),(1168,1139543762806735053),(1169,16980418748),(1170,58337312380965099768905774),(1171,14362271802),(1172,14362271774),(1173,7986405406),(1174,131955220668446),(1175,544999333096251417),(1176,120960171851915),(1177,4340911079167390603044076376162336),(1178,135256239546546),(1179,101716839293074),(1180,1108004270018576531),(1181,7932924192900087103622),(1182,12215238719),(1183,133053792837696),(1184,105565331054656),(1185,12214788192),(1186,1089988770453708864),(1187,16510476463),(1188,1085473625686343855),(1189,2015343),(1190,8781690628811129479310),(1191,117656401920065),(1192,2064513),(1193,1056798),(1194,1966209),(1195,1572993),(1196,12214870070),(1197,1085473625686253728),(1198,1139543209829310624),(1199,1026919683100868776),(1200,71938761044959085263454342),(1201,15369683063),(1202,1425471),(1203,516143),(1204,120960373612683),(1205,16107036702),(1206,8892272009660383592600),(1207,1040432130981970062),(1208,1139532216121606172),(1209,126457662529566),(1210,13825335326),(1211,1134992872366907451),(1212,1035913683047817277),(1213,1089956879381569597),(1214,12886327359),(1215,8523422700980582056135),(1216,69823804979453883109982342),(1217,6604465837232668205094),(1218,609139647826820308621220528262),(1219,116560246309013),(1220,38689795484595757036986400),(1221,7563885732483294199948),(1222,15436095590),(1223,135256239546578),(1224,4058499894839288782862),(1225,72846562344936464721510568),(1226,16107036775),(1227,7785057472245811241030),(1228,133055269232743),(1229,126454307012635),(1230,1085498366644265136),(1231,16107552879),(1232,113261912383542),(1233,7449870383),(1234,11677851744),(1235,1107986124989735047),(1236,131955691233424),(1237,38690238458686994794610744),(1238,648580472641036335),(1239,8892402621749313249456),(1240,101717040799896),(1241,38690090871222504845148185),(1242,4169256924873861890073),(1243,65289669010057027776749704),(1244,4243030393119402549274),(1245,7933036814230610911367),(1246,8781713156152966905952),(1247,76171219038323593962684585),(1248,972895731307823254),(1249,105565532897453),(1250,71939572602610340722999463),(1251,1080977166776803345),(1252,1108011416844623974),(1253,869294795654430866),(1254,8596759265629327523896),(1255,35667370430758767548620847),(1256,1026938926702100680),(1257,6530642832140206948366),(1258,1071970516204052495),(1259,138554371571884),(1260,135797337276502),(1261,33249407921889691792883726),(1262,1080959577744744497),(1263,9076847549436543697046),(1264,1067447680156934282),(1265,6530642832140206915598),(1266,977373487780929670),(1267,135797740027990),(1268,135797337145398),(1269,6604465837232600956950),(1270,7896075754493575372886),(1271,38690238463192243689455676),(1272,563012083009683516),(1273,8781587041617827709063),(1274,36574359866791184122036249),(1275,589312657892904058555336187930),(1276,11879669898),(1277,4340911079167390603044076242034720),(1278,1112485326369177738),(1279,1135028616293875868),(1280,6973445756352803045408),(1281,4888650045273050160951217225138208),(1282,83567246254135),(1283,9298244486775031799964),(1284,95665565556779),(1285,1067478470241165512),(1286,4722911482202070376473),(1287,41873846240073453147504390578498920477),(1288,1085492868750647503),(1289,13825335343),(1290,33249260347934903093248014),(1291,74660061754809654990733456),(1292,38690090632502035633012768),(1293,16040878279),(1294,35667111987164711735410735),(1295,36876185380734129878220847),(1296,8744666513181148037259),(1297,38688024583653332080656413),(1298,864726316652879897),(1299,4353949547791953354790),(1300,609139647826820308621220528271),(1301,864757652734271518),(1302,9076870067985174356103),(1303,36876591447815424003498039),(1304,4169459592354651783182),(1305,1139536064144818376),(1306,16510640335),(1307,133605092835482),(1308,4722929494952654798896),(1309,1040449725315760270),(1310,7084252354570109820987),(1311,33249260347934903160397838),(1312,7896075762190894997590),(1313,4464643520833666670617),(1314,38690090871222506590363704),(1315,1139543211641372845),(1316,1108003719927357575),(1317,1026942225639637192),(1318,74357350617011035043405974),(1319,936862535503896711),(1320,391843406298734606),(1321,72846562344936464721772744),(1322,134704738697353),(1323,9076766473647597731975),(1324,14094540954),(1325,6604483851631378907162),(1326,4243233079294842822703),(1327,38690090848701209583083568),(1328,563012083009781840),(1329,6161707950666083065898),(1330,76473561182709339269857464),(1331,74357424232830200660017286),(1332,9039481123398356762680),(1333,4990074464832576766290177739653176),(1334,106115020226720),(1335,4169401061505165950993),(1336,9076834028190153687187),(1337,7121289989249471611032),(1338,106115221528736),(1339,1089992620221554834),(1340,38689795628729638756548625),(1341,133605160050838),(1342,1108019114164330709),(1343,1108019114164265114),(1344,1035927976296177703),(1345,819750800968704143),(1346,1108003719927636118),(1347,553960348433203222),(1348,5718914035301942026262),(1349,3210012709596625584153),(1350,38690127778220902934364222),(1351,64684652580778379609120799),(1352,9076870067984033980582),(1353,562985691509030944),(1354,120960373604556),(1355,9335142504910625865901),(1356,4464404833902378024992),(1357,36876591438814822623879230),(1358,9039481123398356893784),(1359,8892402629997260972201),(1360,9335147001364501561498),(1361,109412682498185),(1362,869298094524833945),(1363,76171219038349435975999696),(1364,72846562326914918312706221),(1365,2914864804417272758289),(1366,3468253615829677219862),(1367,819690870134980633),(1368,1040449725517127830),(1369,1071971074416271499),(1370,38690127778218153685532734),(1371,1094493471136735379),(1372,626470506440720332865060577480),(1373,115462546604170),(1374,1108019114164265138),(1375,74357830308926942323597481),(1376,869295894494970001),(1377,38689205319405182029922321),(1378,8154037394664548139040),(1379,6420043465481356427358),(1380,1035925232752582790),(1381,1139516820946157725),(1382,38690238350587407785787421),(1383,4353823445353052389407),(1384,38690238445171796456489019),(1385,55616491349509745386070151),(1386,71939498793112749145948328),(1387,4888650045271869600873291539251232),(1388,74660172408256897933033650),(1389,139102516641946),(1390,9113268100242413961278),(1391,1108004270019068039),(1392,1071971074416656519),(1393,1049444827861950624),(1394,1139536064883138759),(1395,100067437764751),(1396,74357424381469331744735432),(1397,38690127728674708889722942),(1398,74357424237336549335089320),(1399,15906521293),(1400,35667112131297494145056847),(1401,38690090776634817572503577),(1402,609138438827357851027225297031),(1403,11677458487),(1404,8965986915168185295014),(1405,28412671625756449282711578),(1406,9076892577736236130457),(1407,74357719601440902302064809),(1408,609138438975003871660595593416),(1409,74357719596934552620490887),(1410,38689795484596856615723040),(1411,123615100291544634567647238),(1412,28412044404923949471973401),(1413,9298267032263778271442),(1414,544999334170386520),(1415,122105197422654854925770786),(1416,869298094524833937),(1417,38689869474257676955795515),(1418,119311307522250),(1419,139104530301141),(1420,819754099772031030),(1421,8154037394664548073504),(1422,16309403879),(1423,8818512056613516525702),(1424,37783433399998032659595326),(1425,4722659247085215547417),(1426,4353868498943659786262),(1427,3579091739248066830368),(1428,3578947591070816616470),(1429,6604483851631446155306),(1430,38690127728669760617431095),(1431,72541969220343231838666814),(1432,16510755047),(1433,70124486732194071539032209),(1434,819708462857895969),(1435,529877025613503174533125177375),(1436,38690127778218153081495614),(1437,9298244511517264969932),(1438,4464548950739855573017),(1439,16510673103),(1440,1049465171377447046),(1441,28412966760142583349092377),(1442,1139544862251253964),(1443,869291496716894365),(1444,38690127778218153081290807),(1445,16309428455),(1446,7121276478999942758446),(1447,1035947225669755014),(1448,508960090381475872),(1449,38689980154724318236360763),(1450,74660061741312600339505294),(1451,4612217505313207337019),(1452,626468994618872045945668173856),(1453,9076626847213796335785),(1454,869291496448458905),(1455,135806129438899),(1456,16510755023),(1457,113259361722383),(1458,4612122919273658318877),(1459,1108004270018969623),(1460,91819019985034),(1461,28412671625756449282711574),(1462,15973802167),(1463,16175128759),(1464,9113741038131101425834),(1465,4612231017211802476632),(1466,534854176828931903333271257224),(1467,38689869474259875979255870),(1468,7785057475544413298710),(1469,1103448436743397464),(1470,38689980177243965640654907),(1471,85772310077578),(1472,38690238463189494776291388),(1473,72542670448848202592682128),(1474,28412966773653382231171086),(1475,38690127751196555921309758),(1476,8117513196186397573151),(1477,14765604891),(1478,1139543762471190740),(1479,869298094457725081),(1480,1108003719927160967),(1481,9335160520411197382866),(1482,74357830308926942323744966),(1483,1085494518957662409),(1484,1108019114164297941),(1485,1085473625686147217),(1486,8781442908838773792903),(1487,1085463728873414798),(1488,1085498367919333552),(1489,1139544311555875029),(1490,9335160520411197120690),(1491,8781582535272575656075),(1492,869287647553724561),(1493,9076870067985174831270),(1494,38689795628729638756933664),(1495,508960090113040416),(1496,6825871803763126665248),(1497,1040450275608019079),(1498,131953610055734),(1499,9298244511517264969931),(1500,63475173277808086433841299),(1501,1089992070465749194),(1502,1135039612752363721),(1503,5571340082712265613326),(1504,990905181410640010),(1505,8929215041255417430220),(1506,124806650757288),(1507,4722884455657577889854),(1508,125359158263965),(1509,1085473625417711761),(1510,486447590205251631),(1511,609138438975003871658447847592),(1512,1139544862318362829),(1513,9076888055991378296978),(1514,69520872399639044158505094),(1515,1040450275608289415),(1516,8116959251233207746591),(1517,36874525164759745867014173),(1518,1139544860908757171),(1519,4353868498392762802201),(1520,65288783422205408773849233),(1521,1108019114163978387),(1522,139104597278893),(1523,5571353593511147724826),(1524,12886081569),(1525,53199119357155448965939336),(1526,1139544862318100653),(1527,1071952929722843274),(1528,1044962122311327951),(1529,1089992070465708237),(1530,33249260505578484384784401),(1531,106115020071065),(1532,14564376781),(1533,103916064104594),(1534,869289846577012881),(1535,60453412252694212653424774),(1536,1026931779137937562),(1537,8781587041621250498699),(1538,563016481593065532),(1539,113260167282715),(1540,869295895300276381),(1541,131951865233435),(1542,8892402629995650359469),(1543,1085497268072095913),(1544,36876591425296876916187198),(1545,9113623914304152846481),(1546,7121294492848293650486),(1547,1112498521582665895),(1548,8117414157133615882380),(1549,1049465169229701254),(1550,1040428282691272873),(1551,8892402629995650326701),(1552,4612122919274464084000),(1553,869296444452053046),(1554,8523422699330979070151),(1555,76473081513324626279194778),(1556,135806129430708),(1557,5111677298569236291862220029673504),(1558,4612231017211601076286),(1559,4612194985665668907088),(1560,1139536064144801946),(1561,133605160050823),(1562,927847080649941007),(1563,8929251051358054056050),(1564,68915413320611904489603206),(1565,68915892971992665942253714),(1566,133605831139445),(1567,8781501456184088248458),(1568,7121253957703136583710),(1569,98967590600734),(1570,98967590600762),(1571,819754099772031039),(1572,589328979830607654717857292422),(1573,8781442908838840983698),(1574,4612194978515621494813),(1575,1491007),(1576,1071953480082833547),(1577,1085464278964977830),(1578,864790096045736000),(1579,37783396492999085888364600),(1580,9298267032263778050226),(1581,9298244511517264707756),(1582,9113556364152797864000),(1583,130854300278953),(1584,65289410570967669760229511),(1585,1139543212312354989),(1586,833262149740863630),(1587,68915413320611904489668742),(1588,702645111263797276),(1589,3579064710501799034897),(1590,972895729294164115),(1591,16510673071),(1592,1040449725315334291),(1593,72540013752867680019742745),(1594,1080990364607135800),(1595,4464621025928226742289),(1596,1103488024195801264),(1597,968374537145409671),(1598,100067235856447),(1599,544999332492337208),(1600,16175194339),(1601,1134992876326101023),(1602,435806883542358030672054009992),(1603,74660172466803693088850098),(1604,8375371309099063795754),(1605,37783396492999086156800060),(1606,869298093987963025),(1607,8781690607368437612679),(1608,1071953480082710663),(1609,1085466478122491934),(1610,1139540463399272636),(1611,120959836332171),(1612,4722875446807511826479),(1613,8781442908837834277003),(1614,1085466478122246174),(1615,65289410570967669760229521),(1616,64681995898349344828686366),(1617,7986896926),(1618,8892393607402695819432),(1619,1139532212565377168),(1620,1103502869280702668),(1621,111610900471954),(1622,16510754991),(1623,74357793415438794904371366),(1624,8892357580805304320145),(1625,1139544860908757149),(1626,131957033476264),(1627,131957033476281),(1628,74357904050864490632773786),(1629,16912441374),(1630,1085473625149415454),(1631,1085495067505451184),(1632,1071984816164249742),(1633,83568857112634),(1634,131957033410728),(1635,10201276503),(1636,14362542169),(1637,35667112144808293027143702),(1638,869295345208991904),(1639,869295345141883040),(1640,133055068405939),(1641,64683139736095153476829216),(1642,7896134288640320413774),(1643,6752183951195412414550),(1644,53332286881817),(1645,936862533691859083),(1646,1089954680358510679),(1647,1108019114432676018),(1648,1139516820946280621),(1649,71939461899624601726845095),(1650,9076888056542275207334),(1651,76473561182718136101077164),(1652,16309346479),(1653,40878142403230385531877628733937598608),(1654,4169432588351288246319),(1655,7121262966551994310710),(1656,4612167936026263937053),(1657,64684652589828459817345055),(1658,37783433147766762685849629),(1659,65288783476248604570755208),(1660,7600878243190485016591),(1661,38690127764705704931737647),(1662,9335156008563756302517),(1663,3947882487389555646478),(1664,38689205188786497842970653),(1665,70428415323580756971954324),(1666,106114214731921),(1667,563012083009585200),(1668,1425454),(1669,9298267032263778009266),(1670,4612235521359776063548),(1671,4058576456583313965070),(1672,31133418919791602168225814),(1673,4464548966684519170080),(1674,74357866954686318811168903),(1675,10470252679),(1676,15435948090),(1677,7121289989249203282072),(1678,128106460790951),(1679,594269556058710060806878535837),(1680,74357350617011035043365014),(1681,1139516820879220912),(1682,5132038958098465443771321981173928),(1683,9298086833846011830353),(1684,7600761199081552486428),(1685,1071987015254663334),(1686,869298094457921712),(1687,9335151512112900571313),(1688,131957301854380),(1689,968375087236792467),(1690,1040432681274720431),(1691,4612231017210392829981),(1692,135256105025599),(1693,15435948062),(1694,72846562317885176452309160),(1695,76170222544798410382901280),(1696,132507124932784),(1697,4353895520541424107599),(1698,38690090776634818378260512),(1699,133605092581515),(1700,10201063448),(1701,810742502202212376),(1702,98967590600810),(1703,8412526040113959207050),(1704,927840490828922958),(1705,549472143847800858),(1706,9076626847213997572243),(1707,15435948079),(1708,481917598943272974),(1709,4243237584543737667631),(1710,4058499894839288782865),(1711,8892357580805304287377),(1712,609139345669368582630328877224),(1713,72846562092705195218010280),(1714,1007731),(1715,1089997561647743031),(1716,963870386016215063),(1717,4243030392569445408790),(1718,36876702141797263219605566),(1719,98967590600800),(1720,8781442908838975094922),(1721,8781442908838975299719),(1722,589328978649876424613034262695),(1723,117657945194519),(1724,79167052046361),(1725,4058549434985549742094),(1726,564555065922452710034360025104),(1727,1035926881885814886),(1728,1139516820946329760),(1729,33249260316405857410867214),(1730,32341053336695239856087057),(1731,33247636971401623487373329),(1732,1035927977906790439),(1733,576527830432464958),(1734,3947868970543292342289),(1735,1085495067438088337),(1736,9076892584333305659542),(1737,133605092892873),(1738,4464621008332886630425),(1739,38688024583653881769353241),(1740,28412155049360144600317969),(1741,532543),(1742,133055269232695),(1743,4501275802401721540637),(1744,8855301948225745174700),(1745,4612194984015730008111),(1746,869298093920878737),(1747,869298093786661009),(1748,3800452665383265624078),(1749,9335119972068074840150),(1750,9076626847213930463347),(1751,4612122903329330561041),(1752,11476770954),(1753,37783101309056311947132961),(1754,833228057832972320),(1755,1040445877024596103),(1756,21270183535853054407774092759971364912),(1757,563014832191553595),(1758,4612217505313006010427),(1759,8781582520977380950155),(1760,8781582520427020894343),(1761,8781582524825738797191),(1762,950373334453117079),(1763,67958687994433392971970150716670066694),(1764,963137300016918435382201303046),(1765,797205857883873312),(1766,529896371968486447993596633120),(1767,4722659249834733010976),(1768,562985691509096480),(1769,4340886311299661248328859449253919),(1770,7895909072372517560347),(1771,4722915986902753198139),(1772,4722929497701635309627),(1774,963817603619627039),(1775,4612230989720387510304),(1776,117655194099798),(1780,117655328383062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2383728,get4 s2383728 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2383728 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x376e2b78ce91019 0x33d26f1ccc90c51 0x1d9a67ac631056a 0x1f4a6f2c3270652) (w 0x8fc4994de79b9a 0x1f4c404868b1267 0x15dc46587f49bd7 0x15ac4078d2b138a)) (q (w 0x27144388810938b 0x1314166811d0236 0x344327864d054e 0xad440581ad0bd2) (w 0x1b841be88170f7e 0x46e404868b030a 0x4763288ba10989 0x202c34c88718ac2))) (q (q (w 0x71440649c58ad6 0x15ac4078d2b0aea 0x15ac405811d1bdb 0x4746ed8810823b) (w 0x37ac08d89c50ece 0x1efc15a8de70612 0x46e1be88170fa6 0x1efc08ec2b51265)) (q (w 0x203a499c7d30d16 0xad445789c596a6 0x46c3e9868b0f7e 0x52a08dc05d1012) (w 0xeac2d64ddb842a 0x24cc4044deb8762 0x4a4648808a9267 0x28441ba84930832)))) (q (q (q (w 0x33040f985e718a2 0x2e8432581f103d2 0x161440585ab0b52 0x24443428b369923) (w 0x34ac67185cd13ce 0x1efc15a8c910c8a 0x205c2d887450fa6 0x279e2c2830906fa)) (q (w 0x279c26286491741 0xca4193880b0b0a 0x279e1be88171bca 0x1f4c34489fb0f7d) (w 0x2cde31b880e93f7 0x279c408830913f5 0x40a4f3c11b1266 0x35cc094812b019e))) (q (q (w 0x34ac62f899d0072 0x17a42af83750ece 0x21c432786510bce 0x202c1be88170b0a) (w 0x267650885ac90e3 0xdf440b84c110e1 0x1624522880c90e3 0x54460c8c4b13f7)) (q (w 0x4a2522c211043a 0x35cc0f381511212 0x317c69583d917f2 0x22bc52287670ace) (w 0x204432885d7102a 0xdf440b864f0bd2 0x2054457891113f6 0xdf440b864f0bae))))) (q (q (q (q (w 0x13043e988110d12 0x46c49989e710e2 0xfea08dc37d102e 0x744f243d9982e) (w 0xa7415181250242 0x24ce5d0891490e3 0x306a4f2cb371bad 0x37343df49e78046)) (q (w 0x1c8c18689fb8fa6 0x46e3e987bf0236 0x1a2c3df82b51401 0x2052500c7d31012) (w 0x1c0c3d385d7125e 0x280419e8a459012 0x1c0c16a837d102e 0x280608d87a70fa6))) (q (q (w 0x1c8c09781731611 0xad408d87031402 0x1d143e987a70f7e 0x5ce6f0880c8237) (w 0x1a241a64a01838a 0x2fe63458d009613 0x4722a7c54f0b69 0x4763e988090d16)) (q (w 0x204c31a8d9d1bad 0x2444513494f929e 0xc040fb8235036a 0xa0431a8d9d056a) (w 0x1efc2b587a71026 0x14f420985ac9223 0x15d41ba87f5101a 0x1d9c40785eb0aee)))) (q (q (q (w 0x15ac4058ded0abe 0xdf440b8dab0d32 0xdf440b864f0ca2 0x253a34cc9110612) (w 0x1efc3d387d300ba 0x46c3df811d0d32 0x1a662b08766823b 0x54c329818500d1)) (q (w 0x2ec0d6829b029e 0xa3c1458009018a 0x61410e80689223 0x31405d814f02a6) (w 0x16fc27683db0012 0x244432786510b86 0x27ec184830d0e46 0xdf440b87bf023a))) (q (q (w 0x46c40940698fa6 0x1e9c3df827d0502 0x374c32b82ae8237 0x1d146b482d5056a) (w 0x193a08ec7030f4e 0x4741848817148a 0xdf408d80690fa6 0xc344b840698f7e)) (q (w 0x1efc03487d31bce 0x1d146ee837d102e 0xad44dc40698fa6 0x4762ba8b128237) (w 0x17ac5dd83cb0acd 0xc7c32786510bd2 0x98c12a825b0ece 0x174404840d1636)))))) (q (q (q (q (q (w 0x204434082610dc2 0x1d14679881504c6 0x159e034837d102e 0x317a2dfc2a10c9d) (w 0x1aec6f147038b0a 0xc944f68359059a 0x1a0c457837d102e 0x1aee0348809102a)) (q (w 0xc7c1ac82f1020d 0x192c6f689e4820f 0x26c50b49118f7e 0x127c66083c707d6) (w 0x19146148a9f0b56 0x1c0c33b835f1222 0x2054341805d0b0a 0x26e19187671012))) (q (q (w 0x1fd460988c709bd 0x19dc6eb85711402 0x1a0c6f489e4918f 0x2054457880900ba) (w 0x22bc04d89119022 0x1aec391812f020e 0x159c02e8809151e 0x1efc1be881700d2)) (q (w 0x244438186988137 0x1c8c09781070ca2 0x1744048a8f0d76 0xd643df837d102e) (w 0x26e2b3809b00d2 0x1d12083c5bf06b1 0x1614499409b8136 0x2cdc46345bf9016)))) (q (q (q (w 0x2024547868300ba 0x271234cc815115e 0x16fc40886990ad6 0xc7c19186490ece) (w 0xdf440b87bf056a 0x26c2558567115e 0x202440a868300ba 0x12ac66945bf80d2)) (q (w 0x2054404868300ba 0x16142b08ad68d33 0x1e4440846bb8956 0x62c3b386e10d76) (w 0xd6434c82f105e6 0x205c54785bf06ba 0x12ac2b3806906fa 0x2024341805d0136))) (q (q (w 0x1d9a034c745102a 0x924549409b8646 0x19fc15a8bb086fb 0x16ba2b3c171061e) (w 0xad45ed40198032 0xc0615a83008b7f 0x9cc6c7467f8502 0x1aee0c486e08d33)) (q (w 0x46a3c8c1311b91 0x18c46a948c7825e 0x24ce15a8cfa9223 0x203a4a7c57316ad) (w 0x1a43c589719266 0x26e18f809a80d3 0x26e62c08a911239 0x22bc02e80690f7d))))) (q (q (q (q (w 0x1a640488150d06 0xa224e2cb370f7d 0x179c32749e58192 0x1efc59b806893db) (w 0x27ee6b4874480d3 0x46a500c1b30a4d 0x183c4a54a178612 0x29162588b0e944f)) (q (w 0x5ca547c30f1809 0xc3c4c4417396da 0x10646584ad78d16 0x2cde03180ac9637) (w 0x2c4a5edcb131019 0xad45894c138afa 0x5ce0b980689627 0x27a22e8c5d118a5))) (q (q (w 0x5cc33b861317b6 0x17415487bf056a 0x1f4c03488090d16 0x2f6e2fb881282e7) (w 0x78260bc0ed11c1 0x18dc3458c19856a 0x2bfa60dc56d0f7e 0x2e9257fc61303e2)) (q (w 0x12ac3274c29850a 0x30a63078c289923 0x2024345805d1831 0x14f420d85ac8d17) (w 0x2afe3098abe9833 0x2042658c52f1931 0x1e2c2c285891836 0x33fc03c87448f17)))) (q (q (q (w 0x1a2a60dc7bf056a 0x1a2e3df86370ad6 0x20443fa82491835 0x1e2c34585810b0e) (w 0x1a2e02e8809101e 0x1f4a3c5c4ab16a1 0x21fa0b9c1730d16 0xa74161468b856a)) (q (w 0xc3c4884c1b852e 0x47615a811c99a7 0x33925f1c28717c5 0x1d46874ce38382) (w 0x29046d3876699e7 0x1a40b982e705d6 0xd7c1368a4099f7 0x33ee0b98cfb06b6))) (q (q (w 0xbac3b3809b1b4d 0x3406034817305ce 0xd6c1af826d0135 0x20f204dc1731a02) (w 0xd22680c8a9132a 0x15dc4014d7385ae 0x180442a4d9d9092 0x1cc5284dab8bf6)) (q (w 0x37360388a509b93 0x2dda6e9c53f1b1d 0x91c46e4ddd8af2 0x378652887ae91bb) (w 0x56a647c087191d 0xc6a22dc4e108b6 0xf041ba431b8d3a 0x1a763048ace8783))))))) (q (q (q (q (q (q (w 0x8f2567c07102b5 0x1b45284de3810e 0x15dc2b688009bcb 0x37a668086729bcf) (w 0x271c36f84050dd5 0x271e2be87fc8dbf 0x1374206848110a1 0x18bc40f4ded89be)) (q (w 0x37c631787b69bdf 0x37ce30486050f59 0x1bea67cccf90e75 0x1bfa557ca05155e) (w 0x1bd2502ca05144a 0x289622c8d6901ca 0x2daa170c2e1033d 0x2c6a74df581c6))) (q (q (w 0x37de6ab86729a9f 0x20d251fc57d147d 0x20d461b4df9931e 0x37ee5d68750986f) (w 0x33ca6fec6df09c1 0x15cc4004cf3848e 0x1c5c3d84dff8afe 0x380e0cb82c29c03)) (q (w 0x2daa702cb6b0ec9 0xcd43c64e0781b6 0x12bc35a478d8faa 0x35cc3aa46b58966) (w 0x18841a64d738e76 0x273e1bc89ce8c43 0x1c5a704c12f02b1 0x9f41814e0b825e)))) (q (q (q (w 0x291e1948a469c1b 0x3392707c6010e5d 0x2b3438e4e118392 0x1c6c2fe87309c27) (w 0x2cde1358b369c2b 0x3c404081d10719 0x18c0a8438d805e 0x386601a80a69c2f)) (q (w 0x1bc43768c2d0ddd 0x1c0068d7c9c37 0x87e184821e9afb 0x387642986310f91) (w 0x1f2270bc3291c2d 0x34c0a64ad195a2 0x482710c4bb1c3f 0xc9c0a74e2381a2))) (q (q (w 0x66c7014e2581a2 0x2826504884a9c07 0x2f82713c5f71005 0xa142ee4be185de) (w 0x9c46e94e2985d2 0x38ae1488b0e9ba7 0x2622716c0590151 0x2d2441249898d12)) (q (w 0x36ac5ed88149c5f 0x38c607686aa97b7 0x38ce22684550245 0x201271ac9290ce5) (w 0x23ea71bc7a505ae 0x1e9a58ccb1905ae 0x1e9e6f9880d0c0e 0x2c003800d0d7d))))) (q (q (q (q (w 0x203430088409c73 0x383c39149999332 0x38ee19a834a9c1f 0x1aca71ec4c10ca1) (w 0x38fe0058007001a 0x316a720c0371c59 0x532721c5a90436 0xb22196c32d0432)) (q (w 0x109c2534a6394c6 0x39162be8ab4894f 0x3822723c1650e3d 0x18d43dc4e4982ca) (w 0x353e1058d4e9c97 0x393630185ff0f59 0x359e7268d670f65 0x3532727c1650e39))) (q (q (w 0x394e6228e518c6e 0x35943e586371091 0x2a5a72bc6731cab 0x274c1ac4e598646) (w 0x1cac03c8e489cb7 0x39263e387ff0e9e 0x397641e8bf50dd1 0x18dc3e28bf50db5)) (q (w 0x18dc3ff4e5d9cba 0x12045924e5f8f7a 0xc7c7294e6186f2 0x18dc4254e638646) (w 0x18dc39e4e658f9a 0x5bc3684e678e9e 0xc7c47d4e6982ca 0x62c1ae4e6b8646)))) (q (q (q (w 0x39be31887c69cdb 0x13846938acd1a51 0x18dc31787ce9a53 0x320e64187569ce3) (w 0x39ce3cf86370f5d 0x39d63e481fd108d 0x39de3db85fd10b1 0x1dba73cc5931a0d)) (q (w 0x2f6c3394e7b825e 0x3d45ba85dc9cfb 0x39fe0c58bca96eb 0x1b4a595c1fd1655) (w 0x1cf20bcce6902f2 0x1f22740c7bd00f2 0x8fc67f49ad935a 0x3a1631a87529d07))) (q (q (w 0x215a743c1651559 0x1f2a744c6350c62 0x3a243e78e8b8c5a 0xf1c01b841c9d1b) (w 0x19ca747c0ad014e 0x5843924e919bfe 0x3a562fd88049d27 0x3a5e4038cf50e41)) (q (w 0x1d526eacdd50f7d 0x15e46164e99956a 0x6b42f483d49d37 0x3a7e13483589d3b) (w 0x3a860b8816b0dfd 0x6060b881810de9 0x3a8e3d885fd10a1 0x180442788a30dd9)))))) (q (q (q (q (q (w 0x2b3c37048a38906 0x3a9e56786ee9d4b 0x5ac36782671a95 0x5943794ea982de) (w 0x5d438a4eab82d6 0x6320baceab0dea 0x3ab61ad835904e6 0x249a71fc8311c7d)) (q (w 0x2d4c3de4eaf8e92 0x1c82757c7211d5e 0x259c6fa87bd1d0e 0x375457d4eb181c6) (w 0x3ad65b588009d67 0x204275bc07909a1 0x201275cc7f5175a 0x19ca75dc701091a))) (q (q (w 0x37d440a4ebd9ca6 0x12343e64ebf8e22 0x3b0e24688fa9d83 0x101c377848d0d9d) (w 0x3b1626e84df1d76 0x35f2579caf30ea9 0x123442c4ec78dca 0x3b0437e4ec98e26)) (q (w 0x3b2e5b1815a9d83 0x201a766c4b50e61 0x38fa767c721096a 0x2162768c26704e6) (w 0x33546154ecd9d9a 0x25b64b685aa9857 0xd7a66ac5fb0ecd 0x10144364ed38312)))) (q (q (q (w 0x3b5626e84df1d76 0x5fe0b7817f0de9 0x5fc369816b0d9d 0x3b6617588e69daf) (w 0x1c8a74ace950fe9 0x30da76dc7310bf6 0x306c6724edd985a 0x3b8618e8d509dbf)) (q (w 0x1b7c0c4835b14ea 0x3b8e61587fd16de 0x17ec4b38ebf0ea9 0x11643028ee31d7f) (w 0x74407e4ee389c2 0x3b9657682c3058a 0x3b9e13382690dbd 0x3ba64b38df51885))) (q (q (w 0x259c1ac82731d95 0x18c47484eeb8e86 0x3bac1908ee09d23 0x1ef461580e31d22) (w 0x41422c89670e86 0x259c6fa86d29d23 0x259c6fa87149dc3 0x259c6fa87509dd7)) (q (w 0x3b8477581891796 0x3b8c7488407080a 0x3a4627084b5020a 0xc841ae81891d95) (w 0x30ac6a880e31dce 0x41422c89670e86 0x3afe22c8ebe9857 0x3b9c646c3211919))))) (q (q (q (q (w 0x101c7758ee91dc2 0x138474882e71856 0x17d45b04c2b896a 0x3b8641c895e9d23) (w 0xd642c3826710f9 0x99c1ab487d8d46 0xc8443e4ee38312 0x1e1c77282851dc2)) (q (w 0x3b9618e8c3690fb 0x228c0c4835b0642 0x41422c822110fa 0x18142fd86010bea) (w 0x228e2c386a290fb 0x3a4443e8e0f0e52 0x21f625584590c0a 0x19cc707ce711cdd))) (q (q (w 0x259c351856b1cdf 0x3b9e61584b510fa 0x259c374807109a1 0x2f2e0c48bca9dd3) (w 0x39bc774c5791dd1 0x1ca2775c9671796 0x18c4339857d16de 0x3bae4b38eeb0e3a)) (q (w 0x18c4776c9670ce5 0x2dbc3a64eef8e7a 0x3bac7778ef18afa 0x3bbe25a8c2b10fa) (w 0x2cbc745ce891d15 0x88443e8ee71dde 0x138461584b512ce 0x22ac4518bda90fb)))) (q (q (q (w 0x32346a64b2f88b2 0x15e477482730e56 0x160c3518e8b0ce6 0x267c7374c8d92ce) (w 0xb9c25a8c8d0442 0x259c615887d165e 0x1d4c7788c2c90fb 0x32364b385830d46)) (q (w 0x1d54646894f0ea1 0x30ac597887d0e7a 0x18c422c8e3490fb 0x1d345b78750929f) (w 0x1cf44a7857d0ae6 0x13744b3887d02d6 0x1d444b58b5690fb 0x1b4c39e89291736))) (q (q (w 0x5d40bf816b11d2 0x41422c887d02ba 0x161c6fa880690fb 0x181442b88450d46) (w 0x201a4a7c16b0c02 0x2cbe071816b16d6 0x19cc2be8b6f1089 0x30ae2c186a31d12)) (q (w 0x32363398e711099 0x2cbc61588530ae6 0x21f43e78757129e 0x5ac567487d92ce) (w 0x30ae0c48b9a929f 0x38d622c8ebf1d29 0x38d2588c3251621 0x22aa71ac16b020a)))))))) (q (q (q (q (q (q (q (w 0x116433b8e350b0e 0x120c43e4e358bea 0x37d66fa87bc9d13 0x1f22745c99f1cad) (w 0x3ac275fc8470c6e 0x2dbc773cdfd1622 0x394a777c48302d6 0x3b9c778ce631d3e)) (q (w 0x8847778aed050a 0x3a24307848302d6 0xd740c48eb09ddf 0x398c7298dfd04ce) (w 0x3a24241816b16de 0x26ca758ceef05ce 0x394c5f689b38bae 0x3ac42c68e651cc6))) (q (q (w 0x19cc77782cd05ce 0x15ac71a89670442 0x632758ce890d46 0xd6413382171c7a) (w 0x26cc3274eef86b6 0x394c77782cd158a 0x4143398e651cc6 0x13a4614848302d6)) (q (w 0x1a8c2b58eb10b0e 0x26ce71a89671d12 0x37da72cc1ad1cb1 0x3a2c5b78e899caa) (w 0x259c4d98eb18442 0x271c33949b39c6a 0x271e071816b16d6 0x2cfa779ce8d0ce5)))) (q (q (q (w 0x383c4e34ef58c26 0x37d24e3cb2f16de 0x271c6ff86730c62 0x21324e3c16b165e) (w 0x19cc597ce711c1e 0x8844e38b61133e 0x271e3078e3512ce 0x6247748eeb1919)) (q (w 0xd7c1ac832f0276 0x69c0d4816b04de 0x259c71a89b305d6 0x38d44b382211d16) (w 0x10ec07e413b938e 0x2be416285d5038e 0x1ffa4e3c60f05d6 0x20f257cc4591d5e))) (q (q (w 0x2be2646c7c50c6e 0x9bc1ac83251d6e 0x5ac773856b12ce 0x1a8c4d982eb0906) (w 0x34c43284af98276 0x9b4276818d0982 0x69c1ad835907aa 0x191c4b487189a63)) (q (w 0x34c41928b790b96 0x160c27489c7050e 0x11640828af90b0e 0xbac71a80e30906) (w 0x4ec351860f1366 0x4ee71a89671d62 0x33d41ac83210e45 0x1d9c40b87bf04d2))))) (q (q (q (q (w 0x1b341b88a948907 0x257c13483590be6 0x120c354843509f6 0x13a4576827d050a) (w 0x11e238cc60f16de 0x1aa421a88bd089e 0x1c6462c82b71156 0x26ce3078b6f09d2)) (q (w 0xb2423e802b08cd 0x8fc520835895f3 0x20442028d071a7e 0x2de640b87f5101e) (w 0x37d6164851d08f9 0x183c16185190ba9 0x3a2e54484a89c6b 0x37f40c4844d098d))) (q (q (w 0x145c65c4eaf88fe 0x2a5475788fd070a 0x29d474583bb00a6 0x38d4142895f03f6) (w 0x1af44c78df501b6 0x1a8c2c68b79086a 0x32e630789670442 0x56c0ab8079180d)) (q (w 0x3ac62558ed49d5f 0x2ba61b6844f15d1 0x5ac09d89b31971 0x1aec1ae4eb78442) (w 0x34fc11f824b1482 0x2044202880f1a0e 0x23f2520c8170fea 0x173c28b88bd089e)))) (q (q (q (w 0x1252773c43518b2 0x11e41c285171732 0x163477382b708fa 0x183c3518a41086a) (w 0x22f24d9c2211366 0x114c54a4a4195d2 0x3ada45ec8bd06e2 0x4ec0b581051366)) (q (w 0x4ec38c8cb89367 0x205a38cc22102d6 0x29043544ae99cde 0x13a45098ae9086a) (w 0x2eb2520c60f16de 0x39be3fa88111992 0xe140298b150929 0x364423e84791276))) (q (q (w 0x13a414382b70d7a 0x263c45e85cb0b9e 0x1c645208e6f086a 0x5ac08289671366) (w 0x2caa38cc60f0276 0x1efc40789c71c1e 0x5142518435102e 0x13a4184832f027a)) (q (w 0x9bc5b7835f06b2 0xbac0d381a912ce 0x92c35d835e828b 0x203c6838d3f047e) (w 0x205c3fa8811080a 0x1c640a282eb02d6 0x128a35dc1050276 0x3a2c0fd80531d62)))))) (q (q (q (q (q (w 0x1af46fa8e3501b6 0x183c11086a30b1a 0x1aec4b3843505d6 0x5ac0828719028a) (w 0x103468341458276 0x1c664558ae88d77 0x24ee206824b1a0d 0x1c624d9c18919f5)) (q (w 0x259c1108ef5133e 0x127a38cc60f16c2 0x2e6453e88fd07de 0x3bd42748b0b086a) (w 0xfbe21a860f0d46 0x3dc0ea819d110d 0x1af4558838901fe 0xd64136818c938f))) (q (q (w 0x69c0d4832f06b6 0x2c564b481fa95d3 0x4ec0a283ef0e31 0xd6410a8152828b) (w 0x8641ac43ef8642 0x63238cc2670156 0x347c1ad43ef87de 0x17340d682a51a5a)) (q (w 0x183c16185191a16 0xd546ed4b2b8b02 0xc8477143558642 0x146e28d847c9733) (w 0x6344c883210eb1 0x1d661108b8316c6 0x2ba61368ed315d1 0x21b4425893b0ddd)))) (q (q (q (w 0x319a67dcec9091a 0x6241ad8c67863a 0x221c23d4d1f9732 0xe244e485c91a7f) (w 0x2ff26edc4fd1562 0x17e43e64e358312 0xdc424a4eb18f8a 0x3dc07c819c9d6f)) (q (w 0x63418e8d2c9da7 0x3b8e0d68b8304f2 0x23bc3648cf10d7d 0x2a2452c4ee98eba) (w 0x5ac4b38eca9dd7 0x1dfc76e88fa9d97 0x3b7471a8eae9dbb 0x3be60b58ef792ce))) (q (q (w 0x3bee2fb85f91081 0x16da77ecb6b0fe9 0xd7c0c685b78642 0x264411f8d4106b2) (w 0x259c7574eff96c6 0x381477f8bcb1d5f 0x259c5098efd01ee 0x36c09d816b020a)) (q (w 0x253e4a786e09c0b 0xd7c4b6832118cd 0x25842d2859f06b2 0x3dc1c48bf11392) (w 0x4144b38221129e 0x5140d980db0276 0x25b62c084fd004e 0x86c4eb83b707e9))))) (q (q (q (q (w 0x1a642d583590a2a 0x38144b6841704e6 0x25b601381b50b02 0x3b8c6fe87591d85) (w 0x1d660b581050442 0x3aba633cb6b0ff5 0x3dc3ac8c671a3e 0x4ec0b5896716f2)) (q (w 0x267c01381b501b6 0x2bb44b68ef50442 0x3b2a3acc2210586 0x235c4a7496d81b6) (w 0x1c470d494f8366 0x2de60b5896702b6 0x2de2633c48d1d4d 0x259c4b6894f1aae))) (q (q (w 0xae40a280db0276 0x36c77c4d1f8eb2 0x15e473e4e059426 0x381270dce55101e) (w 0xb9c0a28d1f16c2 0x41467d4d1f8eb2 0x267c06d8b7899f7 0x267c77b4b798442)) (q (w 0x2152702c16b0442 0x2a8c0554e7d8bfe 0x16c27083ff07ee 0x38d477483bd00fa) (w 0x267c4b38edd04ce 0x17fc6de4ea78442 0x21ac42a884b1d87 0x3b04764848d10da)))) (q (q (q (w 0x3e470288d71d4e 0x347c5bc8e1b01ee 0x6cc3ac82e70572 0x4ec0b5810512ce) (w 0x3aba3acc0db028a 0x4dc2504b7982d6 0x11c40cd88bb1a3f 0x12ac1ff896106fe)) (q (w 0x160c06084dd09c2 0x3a9e2fb86ee9c0b 0x3a9407c8c671c09 0x3ab4139896d129e) (w 0x5ac08289670442 0x6c415b80db0276 0xa3415e8c1b1a5a 0x15a4a7c1450182))) (q (q (w 0x3ba45bc83bd1512 0x28404c818901f2 0x80c4a78ee31c36 0x306c0d68d2d06b6) (w 0x30415b82bd051a 0x259c11080db0eb2 0x51409d816b020a 0x200c20386ec8133)) (q (w 0xa5c4f18d2c8143 0xb240da82c512ce 0x2aea3accb631426 0x120c0048437018a) (w 0x9f409d8759051a 0x1d660a28099058a 0xef447a85a517e1 0x2bd24a7c1d119ae))))))) (q (q (q (q (q (q (w 0x386c4a781d71452 0x6c414b82831a5a 0xa0e2c181b30442 0x1421b8ab103ad) (w 0x884141828d0906 0xa0e162827d0592 0x11f46fa85150b51 0x14064821b03ae)) (q (w 0xa5c1468483065e 0x1d641398bcb06b2 0xb14164827d0506 0x51404c89670442) (w 0x3a6c40942838276 0x120e40b880f102a 0x196e0d988d70cb5 0x277c65f83e70941))) (q (q (w 0x257c134865b08ce 0x1254226837306e2 0x32423e84790742 0xb2c0028009018a) (w 0x14542d6446797a6 0x1bbc3b788048a2b 0x2842528c2d025a 0x3b1427084ab1a4e)) (q (w 0x16bc1df821d0156 0x1254439858306d6 0x11ec23f84451552 0xac0118a4904d2) (w 0x277c76e8003003a 0x119c5b78d5703ae 0x88414182e70906 0x4ec0a2809912ce)))) (q (q (q (w 0x1cc2141c10502d6 0x119e3e6885919ea 0xdc44af841d0e31 0x2a8c460849506e6) (w 0x324048847d08f2 0x246162828d0012 0x10764298c2d109d 0x137427084051d9d)) (q (w 0x1e474b8e808907 0x62411f89670456 0x9f414b835b06b2 0x8841738ee3058a) (w 0x120c20e8ecc8cb7 0x3240db471989ba 0x37f23accbd30596 0x21ce0b5828319f6))) (q (q (w 0x6d40e8865b0121 0x8844cf8e6f0592 0x4ec0a280990506 0x1d6232dc10502d6) (w 0x1d665e982cb018a 0x3b5438c848d1d99 0x196c1738edd1c6a 0x514082816b12ce)) (q (w 0x21cc1108283133e 0x12d44d987228cb7 0x204449d84dd0dc2 0x1c6640b880f1992) (w 0x21ce1c489c91a7d 0x6cc27e865b0b0e 0x51404c82830e32 0x196e082816b0276))))) (q (q (q (q (w 0x1bbc425893b10a1 0x3bec339471990b2 0x39544b387191183 0x884141899f028a) (w 0x7f4426494f8cb6 0x2304233496d8f9e 0xa3414b835b0312 0xb2413e81d7000a)) (q (w 0x8844cf8e55058a 0x13744608ecc9367 0x4bc19d884a93c7 0x3b04764848d18d2) (w 0xb9c76e8e3513c6 0x267c32d894f1366 0x88404c82831caa 0x5140b5810512ce))) (q (q (w 0x2034316853a8133 0x185430989e9102e 0x259c15480990bea 0x371447a40998276) (w 0x2fc44438cc501fe 0x32bc27e83891392 0x212c76188508507 0x1f3442c88551086)) (q (w 0x2eba32dc8c10a77 0x74466b488782d6 0x221c40248c197a6 0x13f4439488790a2) (w 0x253e5d6880490e7 0x29c45e9802b1309 0x6a43098e108057 0x5ac4b3815a9367)))) (q (q (q (w 0x1b8456187f493c7 0x36c4c28a7115f2 0x5ac1108b6313c6 0x41457489b30276) (w 0x6a41758ce5038e 0x32fa4f1c1450132 0x33940f489e3112e 0x9bc0a281a902d6)) (q (w 0x203244bc09905d6 0x18544f487bf1826 0x4ec4b382a9112e 0x51404c82eb1366) (w 0x3a344b3865a912f 0x8844d9889710ca 0x196e04c82eb028a 0x2e1a44bc6151029))) (q (q (w 0x123443588550afa 0x26417589b30cb6 0x51408289671d1a 0x3bec73e88428133) (w 0x196e65b8526828b 0x21424f1cb6b1aa1 0x514339441d883a 0x2142524ce8d1453)) (q (w 0x2a8e4278a898bee 0x20fa554ce271009 0xe2423d4ac38bfe 0x2e1e1918e9e96f3) (w 0xadc26a49e393c6 0x30a406d8efd13c6 0x278e35185831902 0x9a42d788bf1929)))))) (q (q (q (q (q (w 0x23ec4ef88bf8ac2 0x304e7358839102a 0x398c1668a6917d9 0x319e32f8ef11ca6) (w 0x362a65bc07913b5 0x1c35b4cd79156 0xc8c45f4cfb92be 0x277c6408c2919f6)) (q (w 0x1aa245fc6a30b02 0x319c66b88bf09f6 0x15ac11089e31826 0x1a8c6408c290b02) (w 0x277e06d8eae917f 0x1f344258cb71009 0x1efc455897093c7 0x20f465b87fc92e3))) (q (q (w 0x6d44f18ab50f8a 0x2be24f1c9670592 0x277c4f189c5086a 0xbac1378359064a) (w 0x16042b58967117e 0x1bba45fc6a30b06 0x1c61c49df9b0e 0x5146fb49e38016)) (q (w 0x22fc4b38e5516de 0x22fe0b5813b0132 0x155c529836d1719 0x139425583ff0aa6) (w 0x203c26e84e103fa 0x20342be8e550f7e 0x183c30989e91016 0xaa445f86750c2a)))) (q (q (q (w 0x22fe04c813b02d6 0xc2419285bf18d1 0x2e1c47d826f06b2 0x39941108a091d82) (w 0x16fe3518c811852 0x16fc1758e071825 0x160c6408ebb1852 0x225c4b386a30b02)) (q (w 0x16fc5b78a288b7f 0x212c2bc89671cca 0x5ac08288bf091a 0x3aba2dfc0990276) (w 0x22fe06d8dfd1622 0x10d46fa49e99dea 0x20445d787f494a7 0x2994191895e9827))) (q (q (w 0x13b424a836b06de 0x304c23d8df51746 0xa140e4851d0a32 0x183c4f482c50592) (w 0x2aa4f4cef50d46 0x13c5508a551b26 0x173c133805b00a6 0x2f147458eeb08ea)) (q (w 0x10d427a85171da6 0x36c351860f09aa 0x259c15b8eb91bfa 0x27a417582e71dea) (w 0x27a60b58eb880b7 0xe8428b8ba30929 0x10d452ac47908fa 0x41477a805b13d2))))) (q (q (q (q (w 0x183c2df813b02d6 0x25c202dc0990d46 0xc8c7774971938a 0x34c43668b1494cb) (w 0x1aa44c78a6512be 0xf52366c43509aa 0x3e436647398e72 0x13a461489710d9b)) (q (w 0x335a532c60f117e 0xadc27484d5138a 0x5ac082896714ca 0x1a8c2b585bf0276) (w 0x1252532c05b0132 0x2c5623c847d0742 0x183c4b884351746 0x4ec082897189d2))) (q (q (w 0x16e532805b0132 0x2996110858d0d45 0x304e3e68c730f89 0xb2261ccac50c9d) (w 0x1e40ad80db1192 0x11fc3078cc91d76 0xf043564c679dea 0x11ec346842d070a)) (q (w 0x36c06e80df14aa 0x1e40d1815b007e 0x3aec47d8bd7156e 0x20e43f9877b106e) (w 0x319c17382eb1992 0x183c0b581051dea 0x122c243847f0d46 0x1b3466440dd891a)))) (q (q (q (w 0x37e30784e91852 0x37c15b84d51991 0x3744b88a6509d2 0x4ec082896700b6) (w 0x324202dc5bf0132 0x2aa461b8b510646 0x17c43398aa30bee 0x196a06ecdff0856)) (q (w 0x14c61840df88da 0x3ad45d787fb0eca 0x3a2c06f8475070a 0x221c0d98e5501ba) (w 0xae40b580db1d72 0x3dc45f82e705d6 0x5ac4b38eb901f2 0x16c2df80990276))) (q (q (w 0x161c44740dd8c26 0x3bd406e40df8712 0x6b418f8ce681bb 0x3141f78b828573) (w 0xae4146895f0122 0xdc42278451089a 0x26cc23c8b1506e6 0x184c16481d1058a)) (q (w 0xc7c39c8d2c8123 0x24406484ed051a 0x16c0828221058a 0x26430989e901ba) (w 0x30e2048c13b0b7e 0x12541b7800b0646 0x2f4c46085f11192 0xae630984370856))))))))) (q (q (q (q (q (q (q (q (w 0x2c5428e83730eb1 0x2db430982b908fa 0x27a404882e705d6 0x16fc09d816b020a) (w 0x3bd406e809900b6 0x1e474183588123 0x3b0475d8e6b1096 0x123408289671366)) (q (w 0x17c42b28ca881bb 0x39ac3c5864f0ca2 0xbac47d886d1d76 0x5ac08280dd05ce) (w 0x2640488ef5091a 0x395a048c05b0b7e 0x21944b38099828a 0x24402d85bf0442))) (q (q (w 0x2464b4819680b7 0x1c5206ec189029d 0x2ba209dc6d31796 0x101c43e86d305d6) (w 0xae602d810509c2 0x101c25a8a410275 0x1d342fc84e109ba 0x1d543ab896716de)) (q (w 0x4ee02d87430572 0x1d5409d8c2d0ea5 0x1d0c2bf875712ce 0x16c3a18dfb00b6) (w 0xae631884ca8277 0x4141ad8ae911d1 0x38d462143c180b6 0x16c1e082e705d6)))) (q (q (q (w 0x5740ba817f0da6 0x336402d81050276 0x14fc62d413b80b6 0x1d321e0c1a704de) (w 0x18c44b38b6f1c8a 0x16c3aa873d0eae 0x184c21a89c687df 0x24a46de44518b0e)) (q (w 0x1d5c3a5874f08a2 0x30b43ab44878ea2 0x2ad43a6448b8eaa 0x122c3a984870a3b) (w 0x1d543ab863112ce 0x4ec1f787510ae6 0x2bca09dc05b0e7a 0x1d442c38743080a))) (q (q (w 0xfbe02d86a30b02 0xfbc0ae8acb02e9 0x1b4a09dc13b020a 0xfbc0ba817f1c6a) (w 0x4ec17382eb1886 0x1d4a09dc05b020a 0x15e409d817f951a 0x1d544b3874f1cce)) (q (w 0x399c55a413b80b6 0x1d342be896707df 0x16e02d87550276 0x1f244238d850dd5) (w 0x29bc374413b92ce 0x1b6c67886d0890f 0x29bc378448b94de 0x38fa245c48b0b7f))))) (q (q (q (q (w 0x1cb232dcbf70642 0x211c32d8c0b0676 0x3532366c8530f92 0x1caa3accbf70642) (w 0x1d964268759159a 0x21b66a5831d02e9 0x1e4202845b0571 0x3bd438687011972)) (q (w 0x259c37e871316de 0x120c09d42b980b6 0x62c11f8b6f1dea 0x21f6552835b06b2) (w 0x24cc27d86a912c5 0xc845e2895f188a 0x39c41108bf71656 0x2dbc77a86cd0906))) (q (q (w 0xae443e87650d46 0x120e56786ce8573 0xb2406d896715d2 0x37f2443c6130392) (w 0xd7c137826d1146 0x221c43e832f030e 0x16c15c81a9034e 0x1b3c574886c8573)) (q (w 0x5741ad835f0426 0x1b945fb8d7c90db 0x341a43ec16f1cd2 0x1d6432d877f1b66) (w 0x84c11f830917ee 0x196e0ae835b06be 0x18c47148b390e45 0x320c19787310e3a)))) (q (q (q (w 0x9cc32d488792ce 0xd6c1af821310fa 0x17ec499465b82ba 0x1b6c07a8e710dc2) (w 0x9b416487190dd2 0x221c32d81c904de 0xd6c1af821310da 0xae40ae816502de)) (q (w 0xae6513861300b6 0x9e232dc27d19e9 0x33c43984279842e 0xcbc1ab486d9096) (w 0x228e5468710910f 0x23ec45fc5791519 0x2a941908d4d186e 0x196c39748c197ee))) (q (q (w 0x2f6c2fb85dd0f96 0x2a3442b465b8ce6 0x6246048d4a9193 0x33c436786f31732) (w 0x1c4c386870b1276 0x196c2df49638dfa 0x267c746823f0276 0x4ee4b387190442)) (q (w 0xd643b2848b0d99 0x16c4b188c10276 0x3bb209dc9671d1a 0xcbc14b85dd17b6) (w 0x62c1ad835f04ce 0x2304110899f0276 0x26cc02d8b6f12c6 0x4ee4b382b91d1a)))))) (q (q (q (q (q (w 0x8fc60284d91471 0x1cc4395872f0612 0x320c1ad835f0e5a 0x230409d815d02ca) (w 0x16c4b38b6f12c6 0x4ee15c89b31d1a 0x36f215cc1350d8d 0x3d4675448b8bee)) (q (w 0x16fe45f870a89b3 0xa3401d8299024d 0x49422589868533 0x196e07a85dd08f2) (w 0x1b3a366c93b102d 0x1c4c386870b1276 0x1b8436688108ecb 0xec5ba46cd901e))) (q (q (w 0x72426c8385030e 0x11e4164847b085a 0x1d9436680f517ae 0x11fc30987190902) (w 0x1364574896289b3 0x22fe02d813b16de 0x1564339861b0c79 0x35343bf8e3f11f6)) (q (w 0x2a941af830904da 0x8844cf8b2f17ee 0x1f3230dcb990316 0x1efa436c85910da) (w 0x203c391881719e2 0x196e32d886d0902 0x136445f818b0c36 0x11fc309805b12ce)))) (q (q (q (w 0xa6226ccb6f0276 0x11ec23c83850192 0x1b3407a85dd17ae 0x184c38c87650902) (w 0x1c3a14cc9b308fe 0x1c3438587110916 0x2302245c6fd0e26 0x122c0c5865b1366)) (q (w 0x2dbc59784d90532 0x259c309813b08fe 0xe2c0eb413b80b6 0x10b40f38b748533) (w 0x122e07a84790592 0x1bbc39880711c11 0x9b444344d98f9a 0x1c4230dc1a9034e))) (q (q (w 0x355c5978967156a 0x196e09d805b0e12 0x311441585f91265 0x1d6419088fb12be) (w 0x24ec3734719954a 0x1d6641f8845107a 0x88457682850e31 0x2bac366486d965e)) (q (w 0x78c3ac82c901ea 0x2cbc1af86cd84de 0x1d6643681871aae 0xd7c136871915d9) (w 0x1c660c3822117ee 0x3b844af8ab51055 0x2cbc1108aed050a 0x1c643ac486d9aae))))) (q (q (q (q (w 0x196c597813b12ce 0x211467a87288e33 0x2ad423347598f8a 0x1d646ab8b2f12ce) (w 0x1c641108aed04fa 0x1b341ac47598276 0x69c1978d57165e 0x4ec4b387590352)) (q (w 0x21b2197c7190cb6 0x62c1ad835f0426 0x196c197818b0c36 0xcbe09d89670e32) (w 0x28a230dc5d91701 0x4ec6ab8b2f12ce 0x2cbc6ab8add065e 0x1b4a09dc9670276))) (q (q (w 0x32f413687510d76 0x2a941af88e9047e 0x257a197c18717ee 0x177471482c90392) (w 0x1bd232dc61301ea 0x1d3c3ab805b065e 0x27c43a8432f8276 0x1c5425a831516de)) (q (w 0x1cf43ab874f065e 0x259c74c432f8276 0x15f439e87570c62 0x4ee09d832f0e9a) (w 0x15e45b78ab50e11 0x18c438889670e16 0x4ec17686fd0e26 0x38d43b2432f80b6)))) (q (q (q (w 0xcbc17582e71a96 0xcbe02d813b05da 0x1bcc097833b0e15 0x1bd437e8713065e) (w 0x4ee02d813b05da 0x1c24197c6371569 0x1a8c2b585810e16 0x1aee38886fd12ce)) (q (w 0x1aec38786350b7d 0x16c4b386fd0e22 0x259c67f870a8b7f 0x1c41ac823f0dfa) (w 0x16c58886cf0dea 0x1aee09d8325171e 0x1c2a366c6370e15 0x1bf238cc071116a))) (q (q (w 0x92c38c46cd8d9a 0xbac6a58e350d9e 0x1c342b986bb05ce 0x2e3c37a86fd0b7e) (w 0x4ec02d8967064a 0x161c57d87008d77 0x3aac4b385f90e12 0x1bd435d86f3025e)) (q (w 0x16c38886a30dfa 0x1c645a9870a8e33 0x1c342b986fd12ce 0x228a38cc05b0b7e) (w 0x259c38c870f0c6a 0x16fc38685730dfa 0x39ec37745bf80b6 0x160c3e68731100a))))))) (q (q (q (q (q (q (w 0x1c6635182ed1cfe 0x20543acc0f514a5 0x201403c840508b6 0x214430782ed1dea) (w 0x22ac52d85dc88b7 0x197c1108a0908b6 0x1c643e68731025e 0x1cc40b286a305da)) (q (w 0x116c732867288b7 0x15ac2df86bb12ce 0x1dbc373445b8d46 0x39fc2fc899b0ffa) (w 0x1a8c2c1858105da 0x4bc5a9872a8e33 0x3bb23b2c17902b2 0x1aec2b5845b0e32))) (q (q (w 0x21b62df86a312ce 0x4b46ea80f51b21 0x21b472e876f0c1e 0x1d943e186db0f7a) (w 0x16042c18b630e32 0xbb435d89671cfe 0x116c351856b0b7e 0x1d967598e948e33)) (q (w 0x1a8c30782ed0eb1 0x1d9677a87650eb3 0x20f42ee81fd14b5 0x1d9445387c51336) (w 0x16fc17686bb12ce 0x116c2fd85f90cbe 0x1c9c32d87228ecb 0x5740b28a750e52)))) (q (q (q (w 0x1aec2fc85fb0eca 0x1d9622d85bf05da 0x259c77686371c91 0x1efc20288b88edf) (w 0x1d643b787c90f7a 0x15ac2df86bb1dea 0x1d9438c845b0d46 0xd7c1368e628eb3)) (q (w 0x121c3b7c18b06b6 0x12047768637108e 0x1a8c2b585bf05da 0x1d9438c845b0276) (w 0x121c4e28672890f 0x1d94351856b12ce 0x29bc3b786da890f 0x1f143df8481156a))) (q (q (w 0xbb44b384870f92 0x4ec351856b0b7e 0x116e3ac871908b6 0x11f423c8ae50121) (w 0x18dc417843514ae 0x122c14c847a890f 0xa6630780f50592 0x242243c4871dd9)) (q (w 0x1f0c21a891514ae 0xa1c14c8491090e 0x116c07a85dd0592 0x1aec11087590b1a) (w 0x15ac30785bf05da 0x1d9438c813b0d46 0xc7c1368e388123 0xd6c1af8a750e4e))))) (q (q (q (q (w 0xa660ae81651cd2 0xbb435d813b0122 0x39fc26c40918b7e 0x1ce41ac445b85da) (w 0x37d473584ed090f 0x2db45ed80f50bba 0x116c30982ed1366 0x259c0488e568917)) (q (w 0x116c110899f0916 0x4ec35d85bf0122 0x62c377448b92ce 0x219404c44d980e2) (w 0x259c110845b0916 0x116e04885bf0d76 0x17740fe812f14b5 0x2f6c3e588490e5e))) (q (q (w 0x267c72b8e550bee 0x1aec4b3822116de 0x116c04885bf05da 0x122c77d8e888917) (w 0xa64048896708b6 0x16fc17686bb0276 0x13b419184868123 0x3d42ee865b1bea)) (q (w 0x1a8c2c0861305da 0x1d0c2028ca10533 0x1a8c2c085870ea2 0x1d540bf87550e96) (w 0x259c3a78e670af2 0x5fe04885bf0276 0x15f44b383ef0ea9 0x5fe048817f0e9a)))) (q (q (q (w 0xd7c191831f1881 0x5fa1f7c18b06b6 0xbb404883ef02f2 0x24609d86bb0b7e) (w 0x2b0202dc05b0e21 0x1c9c71c413b8316 0x12944ff84a882ff 0x116e1de8e0287df)) (q (w 0x1cb2243cdd71889 0x2042245c6d1081a 0x1c8a2dfc83f0c0a 0x122a32dc7290c0a) (w 0x214a245c4e1159a 0x1f2235dc6f114f2 0x1aea38cc6db14de 0x12d4602448b8916))) (q (q (w 0x1c8e60986fc8d77 0x29c05683ab0079 0x1ce615a8c2c807b 0x20123acc32112b5) (w 0x27823b2c6ef00ea 0x18e4707476f843a 0x2176110885c90db 0x2afa287c4f70a1d)) (q (w 0xaa451248878b02 0x22d61368ed09147 0x1192183c2b5060d 0x20ac46144658c22) (w 0x22fe2c488d89173 0x36a2182c2b50609 0x160460c44cf899e 0x230e2c58de29183)))))) (q (q (q (q (q (w 0x2fd2266c4cd1d0d 0xccc6cb48d98afe 0x256e3068d909277 0x21c24b1c68114bd) (w 0x3aa475048718352 0x271e31b8a1e92e3 0x2a5a4c9cd411325 0x17f44fa49e1835a)) (q (w 0x24ce31b893293d3 0x33ca4fac33f147d 0x5b446e49ff8afe 0x287e0b68d9891bb) (w 0x6da4e7c57b139d 0x1a0c31441b78c22 0x28e62bf8228944b 0x2daa50cc3331431))) (q (q (w 0x13246f644d389a6 0xcfe19f82b28993 0x18aa4edc57913b5 0x185457c4a3f8bf2) (w 0x187632b861c9483 0x35ca529c60d1bb5 0x18b45904a5b920e 0x22fe30988be8c5b)) (q (w 0x31ba52fc2b51ad5 0x15bc4b14a658c26 0x271e15a89c692c7 0x2fe24e7c605139d) (w 0x1a1450c4a79856a 0x2a5e1a184d29433 0x1872439c61110e5 0x1844141461d8cd6)))) (q (q (q (w 0x2a8e20384ce8507 0x215220fc36d083d 0x1bba55fcbcd09ca 0x23ea560c6e10bf6) (w 0x9b46664acb99aa 0x2b761738d80959f 0x24064808cd11481 0x209a520cdd70f81)) (q (w 0x18bc3854ae59bde 0x18bc3744ae98e26 0x259c72b4aeb8de2 0x1f024d1c0911346) (w 0x15ac4b3881f16a6 0x268e04889a30d46 0x134640484d10e09 0x128c24f82871955))) (q (q (w 0x268a579c60f0baa 0x26424d1c0911236 0x1ba257cc0710496 0x2c860fe8e750496) (w 0x1f22595c55912c5 0x1ce44d64b399bae 0x2d466eb87ce8e73 0x23ea5a9ccc30f7d)) (q (w 0x23ea5b6c31d0642 0xc741ab4b75863a 0x2e0e1738edc9703 0x2e3e71f8b571889) (w 0x652204c4090f79 0x368c122831109de 0x27c43e341958ab2 0x121438542458f9e))))) (q (q (q (q (w 0x338c6844485901e 0x13be17589a30352 0x1e6c3ca8b2b0f25 0x8fc12d891f0f2e) (w 0x70447947938352 0x19d40d38d090f2b 0x268c27786130f26 0x205426486ee89df)) (q (w 0x2cac40e4793904a 0x1e5e4138821103e 0x1e5c33982b50e31 0x3a340ae8bdb1992) (w 0x1e5e130823f1a02 0x2a941ac82610915 0x14bc2068c2e8917 0x203c40686e10ab2))) (q (q (w 0x122c24088171022 0x1f041ac82611a02 0x2f6c3cb8dd71a12 0xd646808e8d02ba) (w 0x331a245c9a31a12 0x1e4c7668a6f030e 0x209440a88510dde 0x5741ac82610916)) (q (w 0x1c8a245c9a31a12 0x3a345ed8673056a 0x1c8e17682cd1a02 0x176461688690c4d) (w 0x1c8c41388231042 0x1f32313c2cd1a02 0x1c8e42a88431626 0x122e680848b0c4e)))) (q (q (q (w 0x184c0e68589195d 0x13bc0d9848b0c4f 0x1f02245c9a31a12 0xad43e486db14de) (w 0x1efc24087c08f27 0x27c615a87930f2f 0x1f34428868b1085 0x119e2338754979b)) (q (w 0x1f3c3e48b2b0f89 0x2dca5facdd70f8e 0x1f2c3e487c51986 0x19cc15a87bf0f9e) (w 0x2fe66808e8d17b6 0x2fe4604cdd70f99 0x2fe65ed8e8d1a02 0x1f3c3e084330e39))) (q (q (w 0x19cc219c2b50f7e 0x3404746815d17b6 0xc7419084869827 0x34047468bdb1826) (w 0x20947668640890f 0x212c2ac8b6d10b2 0x3a34243885910a2 0x268c6848a650612)) (q (w 0x3422243c48b09de 0x1d3a245c2ed1292 0x15d442044ef8cda 0x15d442246419092) (w 0x19044d5866d909a 0x1d524d5ce8d0ce6 0x26ac40a8711170a 0x84411c806d057e)))))))) (q (q (q (q (q (q (q (w 0xb9c4c98d4115aa 0x25241318585059a 0x108c0ae8bdb0f12 0x268c243848b1992) (w 0x264a245c48716de 0x15ec3fb45478a8e 0x86c2a349ab903a 0x1e242c283531326)) (q (w 0x122c1a88a071346 0x1e5456a4a07890e 0x281c18e83210f2b 0x2dbc1a985851a82) (w 0x121c24589a30f12 0xee6f5803a86a7 0x1cdc243c2e706b5 0x96c31384f5178a))) (q (q (w 0x3a4c3a3448b84aa 0x2c3239bc1790dc6 0x2cac6a64a078902 0x96c71f823f1172) (w 0x2cae6808bf4961b 0x8fc2458e8d17b6 0x2f341a989a30f12 0x3a341a98bdb0916)) (q (w 0x2fe25b6c9a30f12 0xd4c5b6835f05da 0x2db64d1878914ca 0x98c2c28a6d1ac5) (w 0x17425c2ced90f12 0xd743c4821b041a 0x2db45c281af04d2 0x1d321a9c9a306a6)))) (q (q (q (w 0x1f1438487291686 0x162c35145d1901a 0x35dc23083790f7a 0xad43df87c516a6) (w 0xd4c4d187891156 0x1f3c70987c09687 0x2cbc5a1867296db 0xd4c5138b439156)) (q (w 0xad421987cc970b 0x289c5c281870ce6 0x5741a98b2f1156 0xd4c4d1878919d2) (w 0x8c611886a28867 0xd6c12d825516e9 0xc844864b7586be 0xd746288c3e921b))) (q (q (w 0x122e24581cd0b12 0xd7c1ad81b10461 0x2e3c48f423185da 0xd7c12d82550462) (w 0x22ac5138b4305da 0x268c3c484330916 0x15d4395423186a6 0x161435144338e52)) (q (w 0x8c44d187890917 0x186c40f423186a6 0x3a344118821104e 0x57e0af872486a7) (w 0x186e41f824b0dcd 0x2d9a586c2551619 0x2c3448f4b4386ee 0x2cbc595491f8442))))) (q (q (q (q (w 0x3404391823f028a 0x1f2464587c6961b 0x340433982b50f96 0x2cae1848145165e) (w 0x5145978d0116a1 0x2d9c595872296cf 0x1c8e5868d0106b2 0x1f2c3e48c570f89)) (q (w 0x340433982b50f9e 0x1c8c1668145165e 0x30f431e453b8a76 0x2c361ac83090e47) (w 0x2c342ac823f12c5 0x156429d8b2f09d2 0x8c415a87cf0f8e 0x258e5978d010ce6))) (q (q (w 0x258c4228b570f89 0x12c440e49639a02 0x18f431d8313033e 0x1db430c85370a6a) (w 0xc442fc88290fd6 0x14d618a87228623 0x1c243738c771039 0x165229bc1870312)) (q (w 0x15642fc87c50622 0xc462fc883d047e 0xd6418485590e45 0x211441e83110b2b) (w 0x340411889630bf2 0xc4629d8b2f09d2 0x186641f85f91671 0xc465978d010622)))) (q (q (q (w 0x2cbc680891f158d 0x65231dc31105ce 0x36e43b685b10626 0x22e43c485590bf2) (w 0x17e442287c5107a 0x2cbc680823f0c76 0x65618882e70a76 0xc4417682cd18e9)) (q (w 0x34045a88d0116ae 0x14dc394463b965e 0x1ca229bc5f90a6a 0x14dc3e247238a6a) (w 0x22f229bc5590bf2 0x1aa436084350b16 0x35fc19087229173 0x20f42ac853706ba))) (q (q (w 0x18ec2fc88450f8a 0x2cbc2748231032a 0xc4417582e70a76 0xc462fc8dd6832b) (w 0x2cbc68081950c31 0x14d629a8730832b 0x209402d88b90f35 0x1f3202dc2ed0462)) (q (w 0x14de42c885116ae 0x1f3459785350461 0x2164428884b0ab2 0x103419888588a6b) (w 0x20942ca88510dde 0x214442c82310312 0x1e2427f8da28663 0xcc41af8b75047e)))))) (q (q (q (q (q (w 0x216442885590f9a 0x212c29b853500b6 0x2cbc29d81951086 0x338a02dcd0109d2) (w 0x9541ac41958352 0x17e45ab43318642 0x14de54688228a6b 0x235c43981e90505)) (q (w 0x30da141c58717e2 0xc541a9453b951a 0x24441387250f82 0xbac4d943538f12) (w 0x8c446f83528ab3 0x10d424f435380b6 0x1d1c678881e8b2b 0x1b6a30cc7250f82))) (q (q (w 0x24430c44098812 0x92c43346198f12 0x24430c88268c77 0x145c23e46198f12) (w 0x3b9c45e82b70b96 0x33a430c4723886a 0x35621a9c05b06a6 0x35346a88c4500f2)) (q (w 0x18544e484508c33 0x10243e3445189fa 0x185439186c08813 0x2a32439c4510e47) (w 0x207a45cc5730c62 0x2084371885b1b1a 0xd4c0c487c10e8e 0x212245ec7890122)))) (q (q (q (w 0x259c2048d591172 0x92c376440996c6 0x1e244cf84090e72 0x267c141841d1192) (w 0x8c44b38e8d0366 0x310a204c05b0f12 0x14ea20ec8e9090e 0x267c5c1835b063a)) (q (w 0x22f44b385591d1a 0x102471a878900b6 0x39e440f440986a6 0x1f3c4b68d7a890f) (w 0x1f2473a8d7a8a77 0x3bd45b1853b090e 0x1e244cf835f047e 0x16c118809110e6))) (q (q (w 0x8fc30c44878f12 0x38d41ad835f063a 0x38d420e84510e46 0x22f42048487159e) (w 0xd4c02d82310f12 0xd4e02d823111be 0xd4c3cd80911049 0x16e118805b11be)) (q (w 0xd4e40f85f91265 0x10d45798a7d1615 0x207415f8ab48813 0x1e246ab8091165e) (w 0x1e24048882500b6 0x102630a8408857f 0x107647d83111afd 0xafe02d8b6f057d))))) (q (q (q (q (w 0xafa228c5770ff9 0x16c1188615195a 0x8c6175819480b7 0x2074412832f103d) (w 0x2d6c57642bf8f82 0x121e0fe8866865f 0x2444cf8965057d 0xd4c41242bf8f12)) (q (w 0x1f321a9c7c1103a 0x14ee0ae82b513e2 0x1a3c67083bd0409 0x8e433b81cb0576) (w 0x14ec13080830476 0x35dc68887bd0b16 0x1e5c3e087c50f7e 0x23ca15dc2b50f9a))) (q (q (w 0x14ee0e081950cea 0x57415d818b13e1 0x14ea15dc2b50f9a 0xaec02d453b84b6) (w 0x12046b742bb857e 0x19ca2acc76711f6 0x22ac6808e550576 0x1866742873c8577)) (q (w 0x1c8e6228635186d 0x208239cc6350f91 0x21ce42888110902 0x35dc0c58c6b0db5) (w 0x1f143e087bd1a22 0x19cc0ae82b50f7e 0x332c3de47bf9156 0x332c40f48b98f82)))) (q (q (q (w 0x22e645c86370ffe 0x338416481c11ca5 0x36c07186cd05da 0x27147338c8d1172) (w 0x30a430788ab0f7e 0x1e5c3e647bf89d2 0x18dc240881e8f2f 0x1e5c6eb8e65138a)) (q (w 0x1a8c2c588ab0f7e 0x16c15f82bb144e 0x399431b84848577 0xbac29d448596a6) (w 0x1efe12d835e8a77 0x311415a88ab1d79 0x333c71f8d7f0ade 0xaec56e82bf121e))) (q (q (w 0x9843c942bb80b6 0x338416687728f27 0x1f343e287c1188a 0xbb467048bd8dfa) (w 0x1e4c6918c45117a 0xafc118805b056a 0x57433982bb0c2a 0x2c4c3e44231828a)) (q (w 0x3954118883f109e 0x2eb43de42319a02 0x162c6f482b50f82 0xafc0ae82310d46) (w 0x22f631b881e8f27 0x14bc54e48c98f82 0x1e4c7328c8d0d52 0x1e4e11882bb09d2))))))) (q (q (q (w 0x162c48fcbad0ff9 0xafc0ae82310d46 0x24cc2fc894e9267 0x57411886a30b16) (w 0x2092499c793057e 0x1e4c499881d0bf2 0x62421a8af28f27 0x137427084ab0dbe)) (q (w 0x1a8c2c587931042 0xaec274815d0462 0x394c20e4231857e 0x2b744878ccf188a) (w 0x16c15f8d010462 0x11e413e846e8463 0x139407a82ed0bba 0x1f2c3e287c70dfa))) (q (w 0x12346eb8e550c2a 0x514118847f1a02 0x340452082bb1caa 0x39546048e55028a) (w 0x20ecd01028a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,596758433233548811791408177292),(21,609139647826946423156897071254),(29,72846562074686396581355654),(30,435805674616520401644369838214),(35,6494024117452704669832),(45,1135013221251416158),(46,95),(47,58337054090517623562469515),(52,14362787926),(70,113261375783055),(71,117659959230615),(72,7121267441558950232111),(76,8929260029965845119038),(77,1139528364207513686),(80,8929151952371149709393),(89,941365585442832528),(91,534854176828936409132123234440),(102,64469342855604394662855955021918552082),(110,66498041368780108440174737),(111,69823878775441777262977166),(127,1040450275608510671),(128,1085485721589465289),(131,9335043399330544656560),(141,517946946456313882),(142,4722884455657577889851),(143,95663820357678),(157,869295894494912657),(162,16242229367),(175,702614320642777113),(185,14362869846),(186,85772108308513),(188,85771571437601),(191,810742502202245148),(192,83569393803297),(201,10847144907794660253702),(202,9076888056542275166377),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(217,1982691),(219,8523422700980447428758),(220,8781438400290404548747),(222,4722659249284238778385),(223,6612357715470792692375182931247176),(233,609138438938087850119729102982),(234,71939498959764629204025483),(235,1035923583082487942),(236,1035927981128999046),(239,13282196230454150496295),(240,69521130410832555129159742),(253,98416425255046),(255,1026935627563204762),(256,8781442908839042203787),(257,11678351531),(258,11544125578),(271,8707655931444491026493),(280,72544035548446998863265880),(283,119309226336310),(290,1134969234678841402),(297,2271877479334687806636249575604240),(314,596750272947444991838423187624),(315,4868293345967603203088656224075916),(316,8855504605810728960144),(319,8781677113613797769358),(321,1080990919330291919),(324,100067639189650),(325,133053122248883),(326,133052988022930),(327,133053122240658),(332,626471110645366708800627073177),(341,8966090515553747280019),(344,40878588655868441953462502933706235926),(346,516155),(348,707150362910441592),(349,72544035643028092287451230),(351,72544035548447001950552158),(368,1000285777286411091199117246489),(380,105565532823704),(384,549472143847866410),(385,549472143847866394),(386,481918149437243418),(387,549471593488007194),(392,38690127778218153685532731),(395,4612230989720588820512),(397,2515266397298923014271456770277404),(406,5111711971772919535653629929406612),(407,74357424237336549335113902),(408,869295894897729693),(412,4353949547791886106646),(413,4612167936026263920666),(414,139104597016733),(415,4353679326865904680982),(423,64685206127272410331078795),(425,1035898289482612783),(426,58337496888945382551404692),(436,14499591248083033849922),(445,2373289537630070148210128476233734),(446,4612194960923368480800),(454,8523328107792261324935),(456,609138438938087858917432672390),(465,133606300901577),(476,8412670174545636294795),(480,9298244511517197738153),(484,1026942225639629000),(486,16309346511),(490,1139544862250991788),(491,8154384215269987958920),(492,611614318168022806088935334030),(493,9076892583233458716818),(498,4058639521273291726862),(503,1135019269840666778),(504,14765605011),(516,9298253512118308888732),(526,73148867559774475103764574),(527,117112015798416),(528,131955422773392),(529,1085473625686335657),(532,139104060407989),(537,126454307086364),(544,9335137994165783691452),(552,1035941171442835558),(557,74356575772678101706883206),(562,8523422700980246069390),(563,138548935065650),(577,3083282814898412462854855486275606),(578,117657945727065),(579,272379149696120355717663416337),(581,133606837510319),(595,120959836307539),(598,123315045737123898500644930),(600,122408351372412926619615298),(603,307039356319737415769300418588),(610,1139536064882999453),(612,72540271980260367356133393),(613,4501537040870077489214),(614,436881601528569878),(615,463918595744325646),(616,64683139591960719786237966),(617,2914864812663677116438),(618,133605831139506),(620,58336611337114308994916367),(621,58337349238422802915295372),(627,13282155690358707970088),(628,1884387),(629,16577749175),(630,16443400371),(631,100616522031134),(639,316948619769650501590033653808),(641,927794302950825999),(643,4243246590093725286470),(644,133605831139509),(645,71938687118358557056229520),(647,133606300901530),(650,72846562322406370010595495),(653,74357461324497075064594582),(654,569491108199053144606678433822),(657,76473561092630748780134556),(660,74357719601440901564063910),(664,71939498851661743459262606),(665,9076770979995400331402),(666,37783396483990237366435899),(667,599201669141902271204391895102),(668,8892402596457726746766),(669,8929093427020564889769),(674,131957033582760),(675,76171219038348332974309544),(676,131957033337000),(677,316950433490448340107867422763),(679,302093037177474018723880124459),(684,963869287847886937),(691,6825858310556631916575),(692,138554371711148),(713,927820695659610193),(714,133605428486346),(731,8412584596254762442891),(735,1080990368768385136),(744,69521130536949836833079328),(749,1094498968694866066),(751,4612194960923368357905),(752,36876296263881447094837295),(758,138554908754132),(759,1103514965451964596),(760,134706416484532),(761,138554908508340),(780,16241352734),(781,8855473062466562695215),(782,37783396511001936975593504),(784,316949224453826638554708967456),(787,8855477611151603654824),(790,37783285812534644101070910),(797,34156212967058508525854737),(799,1071971074416189579),(800,133056342933615),(813,1035945572509343772),(817,1040432681274695830),(820,968384983914987671),(822,138553901154415),(824,932341339932188702),(831,4501523500931586908202),(837,38690127764709004070862907),(838,14351864145614343323654),(839,71939572733228475556675718),(840,14315123789751604543522),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,1085495067438227601),(845,14499591230488700059682),(846,391843957598208031),(847,62871706699349633019265160),(848,14942313105852063088706),(849,16309403831),(851,8781438389294415822982),(852,134156727894231),(853,80273610948638),(854,14315123807345938333762),(855,1035908187906162790),(856,1089951383434608754),(857,1080944184179867760),(858,123314123386407213708361757),(859,69521167552049472674644102),(861,4612231017210728382493),(862,1040449725516931207),(863,702641815480746012),(864,16309403863),(867,80273610948728),(868,80273610948714),(869,139100838338653),(870,10201554968),(874,15906513073),(875,1139544311153000629),(879,1080977169931051089),(891,684627416971264024),(892,1139544312226742453),(897,132503567720617),(907,391843406298734618),(908,72540862276071825640734752),(913,1089970077414260859),(922,58336906516558436010918024),(923,10470162465),(924,131949650665584),(928,1085481323139809415),(932,391845605254864921),(940,1085473624679514269),(941,819735405792378934),(942,80273610948666),(944,864771402066083904),(946,927820696128970767),(947,963869287847886934),(948,9076766475296865173639),(949,66496602225483340661547106),(951,130302598029450),(953,4464621029226963206169),(954,436896997308817433),(956,1080981563682275360),(958,1040450275608486035),(959,1135006073687965820),(961,74357719596934552620556423),(963,133605428011155),(964,11677712430),(965,995357646566055968),(966,105564793995327),(967,74357719601440901026996359),(968,117570471193471488694116358),(970,71939498806625747118448812),(971,14362026042),(974,116009685147786),(979,126458199982199),(991,869295894897696928),(1012,7711671320714378879023),(1036,7489927593560938135594),(1053,9298248983227028275317),(1069,783705507583754289),(1070,1080969473349263407),(1071,125359158403281),(1072,1071970524325290126),(1073,544997684231815238),(1074,131956831797359),(1075,33247747651866065744683025),(1076,126451421356128),(1077,126454038577241),(1078,1024123),(1079,932357836364963985),(1080,57128423450335020332531856),(1081,131955757547609),(1082,1026940026482163865),(1083,105565331505215),(1084,38690090871222504912330807),(1085,3468280637427441385486),(1086,477896845173195353846318374943),(1087,38690127764709004070862910),(1088,38690127778219802952974398),(1089,6161744005855139651682),(1090,1107986125593690169),(1091,1085494518957400233),(1092,4722911482203211235383),(1093,9076770979996004171911),(1094,1026940026280878283),(1095,71939498959765728715653262),(1096,1026937277300465809),(1097,9076892560141902332051),(1098,1071960626908471438),(1099,135801967935574),(1100,508942495779250208),(1101,8855139778499468304443),(1102,15436013598),(1103,6825871834553210798168),(1104,1107986675685277719),(1105,83568722632727),(1106,74357350589983389159465095),(1107,126458199482487),(1108,131956831281259),(1109,15436791927),(1110,1040445877024571527),(1111,14362787959),(1112,15436529783),(1113,74357719596929604415701158),(1114,869293696008462448),(1115,9664208929),(1116,62264218140676921831907350),(1117,623994626362149572315262312648),(1118,8255176763),(1119,1044962122311065775),(1120,1085494517279621265),(1121,932341341542989959),(1122,9335147001364232749195),(1123,4243021385370123362333),(1124,1007712),(1125,8892371093803075444872),(1126,101717040849042),(1127,139104596893867),(1128,38690238206454625577926688),(1129,4612122903329330626591),(1130,76472675527300427052957836),(1131,1040455773166624934),(1132,3800466176182080364561),(1133,15973671095),(1134,4722659249833927499793),(1135,15503909039),(1136,963850593868234838),(1137,55314591967526261657600136),(1138,4722659249834732945440),(1139,1085473625417785504),(1140,869298643206905886),(1141,932341341543014542),(1142,86322065752122),(1143,1134987379708313724),(1144,80273610948704),(1145,1071953480082882726),(1146,1040449725382910154),(1147,61056436064227560790884384),(1148,139102114128026),(1149,98967590600824),(1150,133605160050886),(1151,1076465869292830766),(1152,599232500181779688614419398806),(1153,16980418780),(1154,113261912449102),(1155,516126),(1156,963870386218524806),(1157,117659958960158),(1158,869290946961080477),(1159,1139516820342284448),(1160,562982942729912346),(1161,9076838516396282732694),(1162,139103523545288),(1163,117659958714422),(1164,105565330866233),(1165,14362271840),(1166,1085497268072218825),(1167,4665464278825865425430412798918688),(1168,1139543762806735053),(1169,16980418748),(1170,58337312380965099768905774),(1171,14362271802),(1172,14362271774),(1173,7986405406),(1174,131955220668446),(1175,544999333096251417),(1176,120960171851915),(1178,135256239546546),(1179,101716839293074),(1180,1108004270018576531),(1181,4722659249834464370713),(1182,12215238719),(1183,133053792837696),(1184,105565331054656),(1185,12214788192),(1186,1089988770453708864),(1187,16510476463),(1188,1085473625686343855),(1189,2015343),(1190,8781690628811129479310),(1192,2064513),(1193,1056798),(1194,1966209),(1195,1572993),(1196,12214870070),(1197,1094500068206264470),(1198,1139543209829310624),(1199,1026919683100868776),(1200,71938761044959085263454342),(1202,1425471),(1203,516143),(1204,120960373612683),(1205,16107036702),(1207,1040432130981970062),(1208,54408192786748712834834463),(1209,126457662529566),(1210,13825335326),(1211,1134992872366907451),(1212,1035913683047817277),(1213,1089956879381569597),(1214,12886327359),(1215,8523422700980582056135),(1216,69823804979453883109982342),(1217,6604465837232668205094),(1218,609139647826820308621220528262),(1219,116560246309013),(1220,4169256927623446388768),(1221,7563885732483294199948),(1222,15436095590),(1223,135256239546578),(1224,4058499894839288782862),(1225,8892402629997126615208),(1226,16107036775),(1227,7785057472245811241030),(1228,133056343752823),(1229,126454307012635),(1230,72846562326920965626912944),(1231,16107552879),(1232,113261912383542),(1233,7896075758889675243567),(1234,11677851744),(1235,1107986124989735047),(1236,131955691233424),(1237,126457662529632),(1238,1080943079298834479),(1239,8892402621749313249456),(1240,101717040799896),(1241,1089998115766198441),(1242,4169256924873861890073),(1243,65289669010057027776749704),(1244,9076883581533171556518),(1245,7933036814230610911367),(1246,8781713156152966905952),(1247,76171219038323593962684585),(1248,972895731307823254),(1249,105565532897453),(1250,14362304598),(1251,481918149437308975),(1252,1108011416844623974),(1253,869294795654430866),(1254,8596759265629327523896),(1255,3837386685927263756335),(1256,1026938926702100680),(1257,6530642832140206948366),(1258,1071970516204052495),(1259,138554371571884),(1260,135797337276502),(1261,3947882487389488463886),(1262,1080959577744744497),(1263,356563003147327393031738703903),(1264,1139543762806472877),(1265,1026919682631073959),(1266,116010692018355),(1267,1049465169229701263),(1268,4464503913093844484121),(1269,6604465837232600956950),(1270,1139544311153205436),(1271,38690238463192243689455676),(1273,8781587041617827709063),(1274,463901001410535438),(1275,589312657892904058555336187930),(1276,11879669898),(1277,963870386016665623),(1278,1112485326369177738),(1279,355820107844632593),(1280,9076888082933775646886),(1281,4888650045273050160951217225138208),(1282,105563317280823),(1283,4464634545523806445655),(1284,11677925419),(1285,1067478470241165512),(1286,4722911482202070376473),(1287,41873846240073453147504390578498920477),(1288,1085492868750647503),(1289,13825335343),(1290,33249260347934903093248014),(1291,851243555451494426),(1292,544971292731113504),(1293,16040878279),(1294,35667111987164711735410735),(1295,3468280645673778593809),(1296,8744666513181148037259),(1297,38688024583653332080656413),(1298,4464643554371925901368),(1299,16308953199),(1300,73148498165486801358929982),(1301,864757652734271518),(1302,9076870067985174356103),(1303,36876591447815424003498039),(1304,4169459592354651783182),(1305,1139536064144818376),(1306,16510640335),(1307,133605092835482),(1308,2914864813214439653390),(1309,1040449725315760270),(1310,7084252354570109820987),(1311,4722911475606074622008),(1313,4464643520833666670617),(1314,170157800778040553344717729201773397532706),(1315,1139543211641249949),(1316,76171255895751603851608126),(1317,1026942225639637192),(1318,74357350617011035043405974),(1319,936862535503896711),(1320,391843406298734606),(1321,601711403423562320162518884502),(1322,5132058769674263150059585990230166),(1323,9076766473647597731975),(1324,14094540954),(1325,6715191339320734908446),(1326,4243233079294842822703),(1327,517946396499173398),(1328,563012083009781840),(1329,4989928379746658710253631395192874),(1330,15503646895),(1331,74357424232830200660017286),(1332,9039481123398356762680),(1333,4990074464832576766290177739653176),(1334,106115020226720),(1335,4169401061505165950993),(1336,9076834028190153687187),(1337,7121289989249471611032),(1338,106115221528736),(1339,1089992620221554834),(1340,436884901942657053),(1341,133605160050838),(1342,1108019114164330709),(1343,1108019114164265114),(1344,1035927976296177703),(1345,819750800968704143),(1346,1108003719927636118),(1347,553960348433203222),(1348,131949382230128),(1349,3210012709596625584153),(1351,4612231017210392879163),(1352,9076870067984033980582),(1353,562985691509030944),(1354,120960373604556),(1355,355810211233259542),(1356,4464404833902378024992),(1357,36876591438814822623879230),(1359,8892402629997260972201),(1360,9335147001364501561498),(1361,3800466176182080118798),(1362,869298094524833945),(1363,76171219038349435975999696),(1364,133054732361806),(1365,2914864804417272758289),(1366,3468253615829677219862),(1367,100065759207481),(1368,1040449725517127830),(1369,1071971074416271499),(1370,38690127778218153685532734),(1371,1094493471136735379),(1372,626470506440720332865060577480),(1373,115462546604170),(1374,1108019114164265138),(1375,73144439791710345902907439),(1376,117657408823312),(1377,1080990362393010288),(1378,8154037394664548139040),(1380,1035925232752582790),(1381,963869287847886967),(1382,38690238350587407785787421),(1383,869295344739156113),(1384,594249909095427704848621748286),(1385,55616491349509745386070151),(1386,71939498793112749145948328),(1387,37783101264002722010882080),(1388,74660172408256897933033650),(1389,139102516641946),(1390,1139516820879220896),(1391,1108004270019068039),(1392,1071971074416656519),(1393,1049444827861950624),(1394,16912441440),(1395,100067437764751),(1396,138548666654744),(1397,138548129783824),(1399,15906521293),(1400,35667112131297494145056847),(1402,609138438827357851027225297031),(1403,11677458487),(1404,4169459582458443063313),(1405,28412671625756449282711578),(1406,9076892577736236130457),(1407,8781690634856899731625),(1408,609138438975003871660595593416),(1409,74357719596934552620490887),(1410,38689795484596856615723040),(1411,123615100291544634567647238),(1412,4169256928722756698144),(1413,9298267032263778271442),(1415,122105197422654854925770786),(1416,1139516820946133137),(1417,4722884457306845331515),(1418,9076766474747310702742),(1419,139104530301141),(1420,6715425585332478287929),(1421,1085492868750647441),(1422,16309403879),(1423,8818512056613516525702),(1424,8855085706165807865899),(1425,4722659247085215547417),(1426,4353868498943659786262),(1427,3579091739248066830368),(1428,3578947591070816616470),(1430,38690127728669760617431095),(1431,2064507),(1432,16510755047),(1433,70124486732194071539032209),(1434,819708462857895969),(1435,72845455256526777952116878),(1437,9298244511517264969932),(1438,4464548950739855573017),(1439,16510673103),(1440,1049465171377447046),(1441,1108004270017929239),(1442,1139544862251253964),(1443,869291496716894365),(1444,38690127778218153081290807),(1445,16309428455),(1446,7121276478999942758446),(1447,1035947225669755014),(1450,74660061741312600339505294),(1452,626468994618872045945668173856),(1454,869291496448458905),(1455,135806129438899),(1456,16510755023),(1458,4612122919273658318877),(1460,91819019985034),(1461,28412671625756449282711574),(1462,76168082596385070642577440),(1463,16175128759),(1464,9113741038131101425834),(1465,4612231017211802476632),(1467,38689869474259875979255870),(1468,9076838534540707881110),(1469,1103448436743397464),(1470,38689980177243965640654907),(1471,85772310077578),(1472,7121271974300937879709),(1475,1139543209829400749),(1476,8117513196186397573151),(1477,14765604891),(1478,1139543762471190740),(1480,1108003719927160967),(1481,9335160520411197382866),(1482,74357830308926942323744966),(1483,1085494518957662409),(1484,869295894763380881),(1485,1085473625686147217),(1486,8781442908838773792903),(1487,1085463728873414798),(1488,1085498367919333552),(1489,1139544311555875029),(1490,9335160520411197120690),(1491,8781582535272575656075),(1492,869287647553724561),(1493,9076870067985174831270),(1494,38689795628729638756933664),(1495,508960090113040416),(1496,6825871803763126665248),(1497,1040450275608019079),(1498,131953610055734),(1499,9298244511517264969931),(1500,63475173277808086433841299),(1501,1089992070465749194),(1502,1135039612752363721),(1503,5571340082712265613326),(1504,990905181410640010),(1505,8929215041255417430220),(1506,124806650757288),(1507,4722884455657577889854),(1508,125359158263965),(1509,1085473625417687185),(1510,72544035255679487442862174),(1511,609138438975003871658447847592),(1512,1139544862318362829),(1513,9076888055991378296978),(1514,69520872399639044158505094),(1515,1040450275608289415),(1516,8116959251233207746591),(1517,16242098295),(1518,1139544860908757171),(1519,4353868498392762802201),(1520,65288746528717261354746001),(1521,1108019114164019347),(1522,139104597278893),(1523,5571353593511147724826),(1524,12886081569),(1525,53199119357155448965939336),(1526,1139544862318100653),(1527,1071952929722843274),(1528,1044962122311327951),(1529,1089992070465708237),(1531,106115020071065),(1533,103916064104594),(1534,869289846577012881),(1535,60453412252694212653424774),(1536,1026931779137937562),(1537,8781587041621250498699),(1538,563016481593065532),(1539,113260167282715),(1541,131951865233435),(1542,8892402629995650359469),(1543,1085497268072095913),(1544,36876591425296876916187198),(1546,7121294492848293650486),(1547,64684283546847403920375894),(1549,1107989424464371878),(1550,1040428282691272873),(1551,8892402629995650326701),(1552,4612122919274464084000),(1553,869296444452053046),(1554,8523422699330979070151),(1555,76473081513324626279194778),(1556,1139544311555612853),(1557,1085473625686122641),(1558,4612231017211601076286),(1560,1139536064144801946),(1561,133605160050823),(1562,927847080649941007),(1563,1089970077414260850),(1565,68915892971992665942253714),(1569,98967590600734),(1570,98967590600762),(1571,819754099772031039),(1572,589328979830607654717857292422),(1573,8781442908838840983698),(1574,4612194978515621494813),(1575,1491007),(1576,1071953480082833547),(1577,1085464278964977830),(1578,864790096045736000),(1580,9298267032263778050226),(1581,9298244511517264707756),(1582,9113556364152797864000),(1583,130854300278953),(1584,65289410570967669760229511),(1585,1139543212312354989),(1586,833262149740863630),(1590,972895729294164115),(1591,16510673071),(1592,1040449725315334291),(1596,1103488024195801264),(1597,968374537145409671),(1598,100067235856447),(1599,544999332492337208),(1600,16175194339),(1601,138548935098401),(1602,435806883542358030672054009992),(1603,74660172466803693088850098),(1604,8375371309099063795754),(1606,15436046438),(1607,8781690624410935222407),(1609,1085466478122491934),(1610,1139540463399272636),(1611,120959836332171),(1612,4722875446807511826479),(1613,8781442908837834277003),(1614,1085466478122246174),(1615,65289410570967669760229521),(1617,7986896926),(1618,8892393607402695819432),(1619,1139532212565377168),(1621,111610900471954),(1622,16510754991),(1624,38690090848697359412887599),(1625,1139544860908757149),(1626,131957033476264),(1629,16912441374),(1631,1085495067505451184),(1632,1071984816164249742),(1634,131957033410728),(1635,10201276503),(1636,14362542169),(1641,562985691508981786),(1643,8486466114603583389758),(1645,936862533691859083),(1646,1089954680358510679),(1647,1108019114432676018),(1648,1139516820946280621),(1650,9076888056542275207334),(1652,16309346479),(1654,4169432588351288246319),(1655,7121262966551994310710),(1658,562982392370028573),(1659,65288783476248604570755208),(1660,927841582420713487),(1662,9335156008563756302517),(1664,16108011631),(1665,70428415323580756971954324),(1666,106114214731921),(1667,563012083009585200),(1668,1425454),(1669,9298267032263778009266),(1670,4612235521359776063548),(1671,4058576456583313965070),(1673,4464548966684519170080),(1674,74357866954686318811168903),(1675,10470252679),(1676,15435948090),(1677,7121289989249203282072),(1678,128106460790951),(1679,990907380299702411),(1680,74357350617011035043365014),(1681,1139516820879220912),(1682,5132038958098465443771321981173928),(1684,5111677298569826727285816853987360),(1685,1071987015254663334),(1686,869298094457921712),(1687,9335151512112900571313),(1689,968375087236792467),(1690,1040432681274720431),(1691,4612231017210392829981),(1692,135256105025599),(1693,15435948062),(1694,72846562317885176452309160),(1696,132507124932784),(1697,4353895520541424107599),(1698,38690090776634818378260512),(1699,133605092581515),(1700,10201063448),(1701,810742502202212376),(1702,98967590600810),(1703,1026919682966642856),(1705,549472143847800858),(1706,9076626847213997572243),(1707,15435948079),(1708,481917598943272974),(1709,4243237584543737667631),(1710,4058499894839288782865),(1711,8892357580805304287377),(1712,609139345669368582630328877224),(1714,1007731),(1715,133056343490679),(1716,963870386016215063),(1718,36876702141797263219605566),(1719,98967590600800),(1720,8781442908838975094922),(1722,589328978649876424613034262695),(1724,79167052046361),(1727,1035926881885814886),(1728,1139516820946329760),(1729,33249260316405857410867214),(1732,1035927977906790439),(1733,576527830432464958),(1734,3947868970543292342289),(1735,1085495067438088337),(1737,133605092892873),(1738,4464621008332886630425),(1741,532543),(1742,133054732320879),(1743,4501275802401721540637),(1744,8855301948225745174700),(1746,869298093920878737),(1747,869298093786661009),(1749,16241320023),(1750,9076626847213930463347),(1751,4612122903329330561041),(1752,11476770954),(1754,833228057832972320),(1755,1040445877024596103),(1757,563014832191553595),(1759,8781582520977380950155),(1760,8781582520427020894343),(1761,8781582524825738797191),(1763,67958687994433392971970150716670066694),(1764,3210089283434741751825),(1765,797205857883873312),(1766,3209981192645638348817),(1767,4722659249834733010976),(1768,562985691509096480),(1769,1085494517682217105),(1771,4722915986902753198139),(1772,4722929497701635309627),(1774,38689869460741929801596975),(1775,4612230989720387510304),(1776,6715092272221681606670),(1778,644062579161038879),(1779,131955220668523),(1784,1135007169910759478),(1785,126456051982423),(1787,69517957543828079224799279),(1788,135255299866738),(1790,594273483849931492667354185760),(1791,131955220668463),(1792,72542264296171569928200218),(1793,9076626847211648532614),(1797,3209999211442194341917),(1798,806211407535628314),(1802,100066028085276),(1803,76472675437228434505547921),(1804,53198971783200660266270860),(1806,138554572234864),(1807,66498779112442267255906444),(1808,7859033637662647066764),(1809,55617266144289887205113992),(1810,76472675473257231524511897),(1813,122108185952827929656680482),(1814,62870046285209169762017416),(1815,38690127728670860598820919),(1816,6752197464743073595422),(1817,8154420235271450837128),(1818,106114483200145),(1819,927841584031473721),(1821,4722659249833994739744),(1822,139104060145821),(1823,1080962878159519856),(1824,515043810768819082324989821067),(1825,9298244511517264814256),(1827,7084252339176946802719),(1829,105561371598912),(1830,126456051982451),(1831,702614872076328991),(1832,810742502201974843),(1833,98967590600827),(1834,1982587),(1836,1139543762806513837),(1837,477901681466575922854413811726),(1839,13825433678),(1840,36574359938868021761269782),(1841,1139516821281767547),(1842,1007736),(1843,1007646),(1845,1139516821281767544),(1846,869298093987930257),(1849,12214820918),(1850,131948911910955),(1851,138550679928951),(1855,1085473625417654417),(1856,113253590360079),(1861,63476058437746262311952406),(1862,16913416315),(1863,4868288397532065798437037877084300),(1864,16174932087),(1870,1139544312495177909),(1872,864774697848676383),(1873,131953610121328),(1875,79172824096784),(1879,62265435517668605521289238),(1880,15436013626),(1883,119310770569368),(1885,927825092632322126),(1887,16107135088),(1888,83569393999930),(1891,810742502202146832),(1897,1022435325195247754),(1898,594273484145079397846707044384),(1899,83572548182049),(1900,1085473625350676640),(1901,117658214129692),(1903,9076888059291121410214),(1906,73147133381172415805235314),(1913,76171255436378944301678654),(1914,15503843511),(1917,133056342990967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2383728 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9461d81f512bd 0xaf41c98ce10746 0x23f44c78479056e 0x185421a84d51866) (w 0x1a8c2c58ab71852 0xafc15d84e9083a 0x8c6118847f00b6 0xaee3c4809106a5)) (q (w 0x348c351853b15a9 0x98c2c28c631a82 0x8c602d82310576 0x18dc15a85371049) (w 0xaee3c480910f82 0x1e421a8bbf14a9 0xa642c387f70e8e 0x1f0415a82bb0d46))) (q (q (w 0x2444d1881f1036 0x8c4309815d0f12 0x14da14cc05b133e 0xaee04887c1056a) (w 0xd7456783231add 0x356456e823f10b6 0x1a8c2c387f700f2 0x209431b87470576)) (q (w 0x244410881f0f82 0x267c11882990f12 0xc8c6d3429980b6 0x184c63782988577) (w 0x8c43098b310462 0xa661bb8bde8463 0xd5a15fc4e31105 0x704628435384da)))) (q (q (q (w 0x10761438d328747 0x3dc2e7844f1629 0x11be21c8ab7050e 0xf2271c0f71271) (w 0x78201ec239041e 0x1cfa29bc8430ade 0x75a29dcea10302 0x2dcc3f041d783ce)) (q (w 0xcdc3ed87df0fca 0x3bca2eec231120e 0xb943b947939a02 0x1ee43e487c50dfa) (w 0x19ca3b9c231056a 0x5143c94883944e 0xad46cd87b88f27 0x1aba49cc2311267))) (q (q (w 0x2cf24a7c6b30ade 0x24e43c94963861e 0x1f6c4b187088f27 0x220c75885f9108a) (w 0x1e4c3b98231165e 0x1e4e6cd87de8ee7 0x14bc27283770a0d 0x1f843ee80f508f6)) (q (w 0x241c19b87d30fb6 0x366c62e43378cde 0x11fc2408793066e 0xcde3b982310bba) (w 0x28a2283c1710ea1 0xcde6808e8d066e 0x1ee22eec30f0f95 0x14d63ed87e50a6a))))) (q (q (q (q (w 0x3ac42fc8ad71089 0x1e4e11885350ce6 0x14d43c981710a39 0x2c9a29ac7890462) (w 0x2cbc29a47938956 0x14d6118893310ca 0x2c7a441cab50fb5 0x229c07a86a3086a)) (q (w 0x14d45978a270ce6 0x8c43b983371266 0x258e09b8c008a6b 0x20fc2fc886515a1) (w 0x1ec02c80ac92db 0x1acc2c586df030a 0x1cb411f87870d46 0x2b3454984ab07fe))) (q (q (w 0x25b428384dd1a26 0x14d43ef88530f92 0xcdc3b982311266 0x120457e81728a6b) (w 0xcdc307853508fe 0x1f4219bc2310ee6 0x10541fb4535975a 0x12a42528471122a)) (q (w 0x1b3a3b9c07d077a 0x25b644c8a6f05ca 0x1bd45b587730e01 0x36c44c82e50e0e) (w 0x1234241496d92da 0x3aec38387728907 0x120e37a848316d6 0x1c1e1bf88f906e9)))) (q (q (q (w 0x24c247cc0f5182d 0x2eb426e87d10956 0x268e31b87dc9263 0x1f6c4f8c7b9156a) (w 0x14d2520c865144f 0x123453786dd0ee6 0x120a29ac7d90dfe 0x14d44b680db091a)) (q (w 0x47c19b823101fa 0x2a6a241c0091272 0xef448f84811172 0x5cc2408a2711ee) (w 0x36c24180f51156 0x120e49c88650462 0x9dc01b84c51c2d 0x187c64c42778152))) (q (q (w 0x1f8229ac2490ce6 0x5cc4ad88b996fa 0x1ee42fc89310902 0x23da48fc7d90fb6) (w 0x24c62028e5f077a 0x17e41248a9b1932 0x10d4015496d8a5e 0x1854015c47908f6)) (q (w 0x25b423f848102e6 0x2ebc3fe496d823e 0x289e3c984a5077a 0x1ff431a84050a69) (w 0x10ac21a87071082 0x5cc30a847908f6 0x1f14513847f0902 0x120c48f896d1056)))))) (q (q (q (q (q (w 0x47c43283370462 0x387c1ba44839272 0x9dc20a8411098a 0x1d3213bc05900fa) (w 0x9dc3a184051962 0x14ec5f487150e96 0x247e124817b02e2 0x3a3c202823f1961)) (q (w 0x9dc25287d1009e 0x59438f84c100b2 0x1f6c29d8be90e7e 0x247c0ae811f0fb2) (w 0xcdc118848302ba 0x27c213bc939023e 0x24e411887db0462 0x614090448390ca))) (q (q (w 0x694728491f819e 0x25b63ae81a10346 0x183c16349f181da 0x68c0d281970e46) (w 0x224a391c19b0342 0x27c43918e550c1e 0x226416682e50d9a 0x28a2449c11f156a)) (q (w 0x27c63c984a30876 0x21ac0b980ed18d9 0x8c44f8847f0902 0x120455b817293e3) (w 0x10ec251879308fe 0x1abc4f886351082 0x219411888930f8a 0x224e49c848304ee)))) (q (q (q (w 0x147430c84c10f0d 0x5ec0b886ab0e2a 0xcdc13b84831126 0x173a13bc93910ca) (w 0x1cfa241c60f16f6 0x10d477d451d9c8e 0x127c54d88a71127 0x9dc52080530f26)) (q (w 0x1e4e49c88650462 0x1adc0fe827d060d 0x21ac0b980f5107a 0x2ad43e287930902) (w 0x9dc096811f10ca 0x399a3c9c2311272 0x1ba24f8c0db150e 0x1c6638c8a278c6e))) (q (q (w 0x75e56481d70155 0x397a514c6750591 0x1c640eb8a2907f2 0xb341ff840513e2) (w 0x14bc44c8a6f1932 0x1140298249025a 0x47c520804b0f26 0x11613b82311272)) (q (w 0x1143e2897911c9 0x47c52081370492 0x11613b82311272 0x185401580f50d99) (w 0x11fc240848d02e6 0xae1188793008a 0x219433986b7114d 0x5cc30a8478808b))))) (q (q (q (q (w 0x1120ebc47f0902 0x2ad435780c5017e 0xac49c827710ca 0x2fc54386aa808b) (w 0x395235bc12d01b6 0x4e406280c70906 0x4e409a87228273 0x323444c82cd0d6e)) (q (w 0x23e437b4139823e 0x18d43584483817e 0x75c06384350eba 0x120424681730906) (w 0x290401580450272 0xae118893904ee 0x1c52022c1370e29 0x5c402286ab026a))) (q (q (w 0x9dc520802b02f6 0x211a015c9390462 0x24e44328ab50c6e 0xae015883f0f92) (w 0x2a022c8851531 0x25e459e4139806a 0x128c07a84c10e12 0x9de415843512b6)) (q (w 0x19cc4538efb0bf2 0x1ee235bc2311106 0x24c427047199346 0x1e4e21a8e548e47) (w 0x5cc36680f503ae 0x1adc3918481091a 0x24e419b82311a02 0x101466d87fc8d6f)))) (q (q (q (w 0x162c1fe472387fe 0x11e444986729107 0x21ac0b980f50c2a 0x1c8c689847f0902) (w 0xac49c8231156a 0x10b42e747238d6e 0x13842028e5e910b 0x95c6fe48938b16)) (q (w 0x13a472a8c291ca6 0x312c11e868f0382 0x36c74548939126 0x399c72a8435163e) (w 0x1c8c02986150cee 0x1adc49c802b1a02 0x5cc24088929263 0x14c00482311262))) (q (q (w 0x340439180510096 0xcde19b802b0d6e 0x107423781190195 0x3bec1438439156e) (w 0x78430a80f70ce6 0x11be0c2814a883b 0x24e455a841d0d5d 0x16441a6441d866e)) (q (w 0x340420e459189c2 0x1ade3078be2883b 0x25b4391c4e91caa 0x2ad220ec337083a) (w 0x3042449c6af129e 0x22043ed88ab1a02 0x19ca498c2311272 0x1a8c77d45918b22))))))) (q (q (q (q (q (q (w 0x34cc58f82cd0b22 0x75c44087db1262 0x224c06280bf018e 0xcdc01589390462) (w 0xafc2ea402b883a 0x14bc72a860f0596 0x11215fc65f0cc2 0x4d442089790c1e)) (q (w 0xafc3ed87c50c6a 0x25b406280bf018e 0x8c419b841d0056 0x5c438a402b9272) (w 0x1aaa022c51d02f6 0x5c43a142bf82e2 0x130425143378fa2 0x14766808ab4883b))) (q (q (w 0x16463ed81710e99 0xafc3b048819102 0x24e41188880857f 0x5c473348818056) (w 0x4d415f48938e32 0x224c4404931826e 0x20fa015c2310056 0x3afc49c802b0a3a)) (q (w 0x28246a9402b8056 0x22060158bcc8a3b 0x17cc09784c10e61 0x14243548a7f1652) (w 0x256c25180db09d2 0x22ac0a28755086a 0xad441c88810bea 0x3992284c02b0f9a)))) (q (q (q (w 0x14da284c5090056 0x135229bc7cd056a 0x13a46eb81451c1a 0xc3442888430ade) (w 0x8c43f187cd0e62 0xac4288537026e 0x5122f9c509025a 0x14dc30a868b19be)) (q (w 0x31c062884310a2 0x1f3428485f30d8e 0x14260158e650056 0x142429bc1710ea9) (w 0xae118802b0fc6 0x14263ed85750fb9 0x2e7a2f9c0551805 0x15d4364468b80f6))) (q (q (w 0x2f1c3ee48818d5e 0xff2449c7db0fc2 0x2ae41ba494f8b06 0x2906187861c93e3) (w 0x1c2a52ac66d0ce5 0xe8a53fc86b0aea 0xd1c63f43a384be 0xdc420789f0868f)) (q (w 0x97c0e0823493e3 0x185427141c18b0a 0x2a1e6fb878889c7 0x2a36118897d028a) (w 0x2a1a18bc3171489 0x14243394a4592fa 0x27ba54ec7b9056a 0x1daa1a3c5d9068e))))) (q (q (q (q (w 0x176427283470956 0x1f143e587cf0f8e 0xeb40934347856a 0xdd45088b3b0762) (w 0xeb60618431017a 0x1ffc1db83bd0d92 0x15d42bd882f0e16 0xef41d688808763)) (q (w 0x1c242bb87fd076e 0x12941d8882b107a 0x12ac16682e50946 0x346418784dd1532) (w 0x29542c283470ce6 0x15ec3de4347868e 0xd1c54e43ad8f8a 0x8c40158145151a))) (q (q (w 0x120446d8172868f 0x8c45468585068e 0x29c44c243478056 0x1dae14d8bdc8763) (w 0x10f4346843f0d59 0x1ae201fc009007e 0xfec0df806d1b8e 0x39c01f83bf07ba)) (q (w 0xd843b687c50e9a 0x117c22e801706ee 0x24e43394017884e 0x644438403f828a) (w 0x35341fd83270106 0xb0421881c11422 0x1c2c44082050c9e 0xef42eb827d059a)))) (q (q (q (w 0x16cc2dc862b01c6 0x1414280874f0ffe 0x18540b985750af6 0x109c48185850cee) (w 0x117c22e837701b6 0x161433b861502e6 0xe9409340e7884e 0x39c25241bf8742)) (q (w 0x20a400b40e78946 0x22042188375072e 0x20f42bb87fd077a 0x13841ff83c501ce) (w 0x5cc240864109ba 0x19bc2c286770c2a 0x248448184a50946 0xd1c63181450462))) (q (q (w 0x2b1401f802b151a 0x19dc30a81730902 0xac1188a8d0b0a 0x8c449981e0802f) (w 0x14246e5866c807f 0x1541de8239075a 0xfc4408585009e 0x10ec21a88ab148a)) (q (w 0xac11884a3094a 0x2904422403f802e 0x19cc75885f90fb6 0x39e118803f0956) (w 0x75c0b980f514fd 0x8c45628481091a 0x786228883c83af 0x125c0b9848111ed)))))) (q (q (q (q (q (w 0x24e407381d7086a 0xfe00b8231007e 0x229c2fc82770fb5 0x5c01f897d0ce6) (w 0x32b43c48d570462 0x5e01580170c1e 0x3abc733403f9caa 0x35140b9895b01b6)) (q (w 0x12ac260819b077a 0x128c4c784a90baa 0x199408f84e90c1e 0x2bc472f40e78e46) (w 0x5cc47b865f077a 0x8c46468427086a 0x68c0d08e5283af 0x10d40b9848103ae))) (q (q (w 0x30a4118872301ce 0x13a401f8017165e 0x5e01f802b0916 0x2db201fca1107e9) (w 0x2aca073cd571bae 0x1a2c2708d2907fe 0x4dc07387890b0a 0x220418840e780a2)) (q (w 0x75e746875d0d5e 0x142421985d9141d 0x19cc320866d1a32 0x39c49981d7026a) (w 0x24cc52440e79d1a 0x12d468641d78462 0x142421985d9061e 0x75c320866d1a32)))) (q (q (q (w 0x75e1188e8d026e 0x1d843558567058d 0x66c0cb875d11de 0x185427181d70906) (w 0x11fc240848d02e6 0x5c015823101ce 0x15ec3ff40e7828a 0x19ca0ebc1e10aea)) (q (w 0x8c472a81451266 0x14c025868e83c3 0x6fe0df839484ef 0x8bc0c88d030b59) (w 0xb040df83fb0106 0x2a2c38542c785d2 0xb1c2e8866f0aea 0x2e405f80c502e6))) (q (q (w 0x13742558903001a 0x7040968231026a 0x1e240738c63040a 0x220469d802b1aae) (w 0x5c2b581d704ee 0x1b5432540b983c2 0xfac50882390bd6 0xfc4481800d0172)) (q (w 0x8140e084dd0956 0x1e2463182771102 0x7842b58d5703ae 0x2e6073802b002e) (w 0x18541188d390131 0x1e246ab802b0172 0xac05c8615195a 0x34e46568a868133))))) (q (q (q (q (w 0x26424081730c2a 0xac0a282311caa 0x4b457d8e668133 0x160c6fb80b99cbe) (w 0x2912073c0170056 0x2e20f0c2311156 0x39c0f0896d04ee 0x5c118897d0f12)) (q (w 0x31c2ea40b99156 0x17e460840c7818a 0x123443586cd0dfe 0x12f469080f509ba) (w 0x355c24f84090956 0x25943c48053026e 0x10d426a898f0336 0x13a406382310172))) (q (q (w 0x122c00b80990c1e 0x201a00bc02b0132 0xef41fa40998c62 0x1ee205cc583082e) (w 0x16442be85f91172 0x8c400b897d023e 0xde405c874281cf 0x2c4c39e40b986ee)) (q (w 0x39c0f0c1710ea6 0x25f408f85910afa 0x2c2a073c231002e 0xb1e25184c109d2) (w 0xc463dc89a30ce5 0xc440b880b908b9 0x109c21a81730902 0x57402c8e21058e)))) (q (q (q (w 0x17e40228be90a76 0x3b45dc40b98b22 0x2e415f843b050e 0x14ec01580e70c1e) (w 0x47c2c8857d008a 0x24c4118801712fa 0x2e600b8231008a 0x39e3a581710fb1)) (q (w 0x388405680371abd 0x1a2c02c807b008e 0x18d455a404784ca 0x1f8428482310f72) (w 0x24cc0f082c78462 0x34ec11880170b22 0x24cc2c882c702e2 0x32a0f0c231002e))) (q (q (w 0x33c0f0843b050e 0xac02382bf01da 0x2fa429d80b902ba 0x8c400b80e7008a) (w 0x8c400b80451262 0x160c20b863e802f 0x2e607b895a808f 0x3702076cbe50a45)) (q (w 0x162c5f741e18396 0xc462f38884858f 0x2a1a3c04f07f5 0x1752100c5310402) (w 0xeb630782870872 0x127a1dfc32b07a9 0x7f468743eb8776 0x22ec27b8bb687e3)))))))) (q (q (q (q (q (q (q (w 0x13dc27c85a68813 0x14cc0ce88d68873 0x2a52228c3890efa 0x2bfc4d943eb87d6) (w 0x122e1668a5e8907 0x27ea271c0e114bd 0xc2418045019146 0xdc42178a948a0b)) (q (w 0x14c62ec8d0c8a47 0xfda2b3c21500d5 0x25fc47e449b8936 0x18fe64385ce8ba3) (w 0x36205ec0bd01ad 0x35e0918129053e 0x2d22339c5fd0f5d 0x28143d0468b80ba))) (q (q (w 0x379c2b888468d1b 0x94010847a8d5b 0x5b40b186d08d73 0x20142fc87fc8da3) (w 0x1d7671787a88e47 0x3b5c3828d790e8d 0x1df643e8d6e8edb 0x1f7219bc3370fed)) (q (w 0x23423ecc81f02e2 0x1f643a74829856a 0x137602e84dc90d7 0xac2339c6731095) (w 0x7f44ff487185b6 0x228e6e585aa910b 0x22e63e885770fb9 0x26ba45dc05d1bad)))) (q (q (q (w 0x15ec3ed48d1879e 0x17e43ed48ef8fa2 0x1ab43ff49318fc6 0x92c4fa49399bce) (w 0x24de060893692cb 0x25f641f86070f61 0x38d46828bf70efd 0x263e2fc883e92ff)) (q (w 0x268e02e82311285 0x19324d7c2f30f7d 0xe1c45249b38432 0x6ac27b8bce93df) (w 0x17476a49fb89ea 0x1c940b1874693ff 0x207a502c0450faa 0x198a507c7f70aee))) (q (q (w 0x1740ab4a419762 0x291613288c082af 0x48a4c7c98f10a1 0x373a524c0cf01de) (w 0x10143a84a55861a 0x1ec15f4a718e86 0x29fe30387a880f7 0x2a1e3fb86831009)) (q (w 0x2a2e6b7868311f5 0x7f45048683103d 0x280a3c4c05d0f12 0x226c3ef4a0385ae) (w 0x2a3619a8b049137 0x2a766528ae30b5d 0x5623aec05d0eb9 0x29fc40e415980ba))))) (q (q (q (q (w 0xe3c0e7852a94ff 0x17426f4ab98b12 0x2b162fe883889bf 0xbda24ac0f30929) (w 0x4b40ac4ac7830e 0x2b3e085814a9593 0x1b4a568c05d1ad9 0x20920bbc71502ee)) (q (w 0x2cd43d445378a6e 0x5de368817695af 0x1b462fe860310a9 0x1b443d985f70f69) (w 0x20142bb884a95c7 0x201c2bb884c95db 0x56e02e815a95e3 0x138222ec05d08b9))) (q (q (w 0x17423044e180ba 0x118e02e846288c3 0xf8222fc05d08bd 0x1741f143e180ba) (w 0x21ee02e887a87c7 0x29ba579c05d164d 0x1746164a6f80ba 0x2ab602e8aac95f7)) (q (w 0x2d9257ec05d1659 0x17408f4b0580ba 0x2c3602e8bc6823f 0x2dda589c05d1a25) (w 0x17408e4b1f80ba 0x18b602e862c823b 0x3772593c05d1bb1 0x1746104b2b80ba)))) (q (q (q (w 0x287e02e8a1e965b 0x2ad254dc05d1535 0x1740484ab580ba 0x21fe02e887e8123) (w 0x8c2566c05d1599 0x17402d423180ba 0x5e02e801680b7 0xaa449c05d1125)) (q (w 0x17429a402b80ba 0x17602e88f68a6b 0x56247bcaab0dd9 0x140439d4aab825e) (w 0x98c08f45019ad2 0x6ec19f4b359a82 0x2cee213845e9673 0x1fd43d2869d0e85))) (q (q (w 0x2cf61da83e08feb 0x8e25a4c02303b1 0x56a4f3cc5313ce 0x19641144b5180e2) (w 0xddc1f14b538cba 0x2d0e5a183e296af 0x56a5adc65709c1 0x1b443d4b6380da)) (q (w 0x2bfe0d98afe96cb 0x56a5b3c07d07f5 0x199c33585f51686 0x1e44a688029687) (w 0x9243f0494d80da 0x1b443d986570122 0x3e44454b6b9046 0x1dce3b988569117)))))) (q (q (q (q (q (w 0x5c4335862110a9 0x1ecc32b80910fc2 0x188641187530da2 0x1f825b6c0db10f5) (w 0x1b443d986570462 0x3e407b86b096e7 0x6560f5819496eb 0x3d43a9853b10f5)) (q (w 0x208c3318b7781b6 0x1b45ed8b73068a 0x1b443d9814512de 0x1b445bb87b296f7) (w 0x2dde5b983451046 0x95c37681830699 0xb2c0f58295186e 0x8fc5bd82cd16ee))) (q (q (w 0x17d44b7823500da 0x2dcc411866b0cae 0x5140e6858917b6 0x215a0c1c6d10f66) (w 0x2bfa5bbc153098a 0x7342fa82c90b12 0x2bfe36887b3028a 0x2ec0628bab16ed)) (q (w 0x2f4c4bd81b31052 0x2bfc61b820f0f96 0x195c41a83490612 0x60c2c48b730cd6) (w 0xb241658295059a 0x1ecc0a281cd0bea 0x5c43a942cb8da2 0x2dcc41182cb1053)))) (q (q (q (w 0x1cc13286ec8597 0x28ec43d86271006 0x1d4c29d81950366 0x3d40268c5100aa) (w 0x60c16580db16ea 0x5145ed8589039a 0x208c36887b30bea 0x1382026cb73068a)) (q (w 0x60e4278b6b0c42 0x3f20cac3ff09c1 0x208a165c0030012 0x204a57fcb731052) (w 0x105c0c14b779b56 0x2bfc411865707fe 0x1343cc80791006 0x18843cc41838ea6))) (q (q (w 0x13fc2a94621809a 0x199c32b81f90aba 0x12c43b941f98cbe 0x4b43f88833106a) (w 0x226416e82e089ff 0x2dcc3bb883309fe 0x137403c880316ea 0x1e645b586210cae)) (q (w 0x2ddc07a870f009a 0x208c3a986d10f66 0x102c0fc815715fe 0x19ac5b5862116b6) (w 0x212457f80db1046 0x7e63a9804d0f32 0x21040fc8047109d 0x200c36887b316ea))))) (q (q (q (q (w 0x1d4c026879900f2 0x161c4a641f996ee 0x1e4401818303f2 0x2ddc3a9804d0f32) (w 0x2bfc06d866b02b6 0x2d4437641838ea6 0x36c57f87530306 0x60e02687990cd6)) (q (w 0x18720fccb5b1045 0x1a8471542dd895a 0xdd429f843f186e 0x23042d685610abe) (w 0x160418b88570b56 0x20d426e814510aa 0x195c3bb87f11066 0x1343cc8b730cd6))) (q (q (w 0x100420180a107fe 0x8fc41181f91006 0x1ad46ac831a8143 0xa4c31c88230d2e) (w 0x2dcc32b834d0696 0x1ddc335804d0f32 0x2152149c8330fe2 0x8a2170cb7305c6)) (q (w 0xd2c17082930412 0x199c3358657069a 0x1343cc807916e6 0x10434a42099092) (w 0x8ac11480b5002a 0x12b403c84d302b2 0x1fc4419820910ae 0x1e64333866b0eee)))) (q (q (q (w 0x7e44018403009a 0x195c26e80a11046 0x563a98e911046 0x512020c561183d) (w 0x60c2fa847b0712 0x546d5881308fe 0x20d42b189d08143 0x2d62fa818308f2)) (q (w 0xa4434b85dd05b9 0x1ddc3f88833186e 0x16aa0fccb731046 0x11ec1c28581016a) (w 0x11fc0c18621047e 0x36ac40981450bea 0xbbc59940b5802a 0x27420e4c1c90a7e))) (q (q (w 0x7e442b85ab0abe 0x9041218581106a 0x11ec1c284790912 0x204c2fa847f0306) (w 0x123438781c91b56 0x91c376882310aa 0x8fc5b9804d0f32 0x1ecc0a280150c42)) (q (w 0x2d0a05ac0b50da2 0x1e46d5881308fe 0xffc3a9804d0f32 0x2d400a80a11006) (w 0x195c29a84e0802b 0x28632f86670cd6 0x17d442481fd14c5 0x1b443d986670cd6))))))) (q (q (q (q (q (q (w 0x1343cc8b6b0306 0x1343cc8db50f96 0x20a45b98015109e 0x362a00ac82316e6) (w 0x546c5404d8ae6 0x60e2bf8d8a816b 0x30da0fcc52d139d 0xc8418e81430e6a)) (q (w 0x2e641368c368287 0x42408580d1014e 0x9061788c368413 0x217c133826d0256) (w 0x82405480a702aa 0x132c4014243906a 0x113c58885ec8523 0xbc4095828f054e))) (q (q (w 0x18c0a1826d186e 0x90209fc72f027e 0x4fc1ab824185e6 0x6c0a1824300c6) (w 0x4dc358802101e2 0x1bb438787e1017e 0x9041af413f8e5e 0xa3a121c0630287)) (q (w 0x13042f682a70182 0x33dc04880dd089a 0x30dc34380d1063a 0x9b404f8799109e) (w 0x904121826104e6 0x3862121c72f00c6 0xc8418e8c3704da 0x1cbc12182090296)))) (q (q (q (w 0x30dc06884da8413 0x50e0a1809704da 0x18c1908acf1731 0x1cbc09f82090286) (w 0x5bc0b2870f0dda 0x1f840ae875302d6 0x1044148413f9052 0x2c6c7468375109e)) (q (w 0x2c419282b5074e 0xd41ab87cb0252 0x34c0688c3704da 0x2ff41208015106a) (w 0x52c01a8ee48287 0x2ff412081430242 0x8261a98c368287 0x90e12080d1028e))) (q (q (w 0xd404f8b81186d 0x9040a182430242 0x594376872f17fa 0x1f840ae875302de) (w 0x30da0a1c13f1052 0x904090803517ee 0x50406882088487 0x2c20a0c2410486)) (q (w 0x502104c12310be 0x594376872f1c6a 0x20a43f0815d02de 0x4fe3a98143027e) (w 0x4fc387816b0ea5 0x5060518154827f 0x362a09fc13f1045 0x15c46c541438ad6))))) (q (q (q (q (w 0xa3e03e8e2c8487 0x30da148c0091935 0xcd454d429385d2 0xb7615a80b4854f) (w 0xa9a170c6411b15 0x15cc31d42a78ae6 0x1a0c42a431792ce 0xd4e06d84628637)) (q (w 0x2062200c6130a55 0xad43dc440389ca 0x12260e684008817 0x2c2265c3ff1625) (w 0x16ca269c2130432 0x1dba26dc6570caa 0x13fe1fc80ab0092 0x1b8c40f8d8d0e8d))) (q (q (w 0xc0428c488a6b 0x1a722aec203040a 0x21402b45b38502 0x17761de8ab30be6) (w 0x18fa26dc4e509b5 0x13ae2e985cf09d6 0x2bba2f6caaf0d19 0x17b452f45f39676)) (q (w 0x18ee2af8a948c43 0x18fe29d81690fa9 0x362a343c07102b1 0x10c422b468d92ae) (w 0x362a151c2a3034a 0x207a22bc5f50c66 0x21dc08f46958aea 0x1ad619a8d8a8d2f)))) (q (q (q (w 0x1b4615a86351b15 0x1bb6580839f0a41 0x362a39ace370fa1 0x24cc6c5467b8cf6) (w 0x160c2d5476f92ae 0x17d46c54773882e 0x1fc64578d8a8eef 0x20662d285110469)) (q (w 0x20a603f802f015d 0x205c40a867900b5 0x5740b980690136 0x20240b7874480b7) (w 0x238a02dc05b0dc2 0x16b204dc03101e2 0x2c2370c53f0b02 0x8d220cc0650832))) (q (q (w 0x264240bc2391692 0xedc61248338ae6 0x21de44883f907f6 0x1492460c1cf1185) (w 0x230e11d8cbf07da 0x2a62471c2db1449 0x2b9c1fd494d85ae 0x362a4c8c52512cf)) (q (w 0x298e31789cf8af2 0x1e7a54dc2f11291 0x10ec5b44aaf856a 0x182c0ff84a91522) (w 0x173c2298890959f 0x74c0ce80c50112 0x182c4fd8acf0932 0x2262c383f507fa)))))) (q (q (q (q (q (w 0x8c5488b4b0849 0xf3c1fe80890102 0x8e305858707ea 0x8ac1168b211359) (w 0x104c548899f036a 0x12c49e81ff023e 0xfd44fd802300fa 0x182c2c383fd00da)) (q (w 0x22633e8acc8047 0x5620e9c30f1aa5 0x26b615a835f02ba 0x19d430581b30a49) (w 0x2b362fa88ba93f7 0x362a346c3450d19 0xe841e44acf8af6 0x354a1e4c3f907f6))) (q (q (w 0x32ac2514ae78612 0x16240154aff893e 0x244e30989129603 0x58e6cd81631445) (w 0x1aca511c16902b5 0x1ee2590c0f701f2 0x2942599c7cd05ae 0x2d0e3d98753027e)) (q (w 0x15a25a4c4351acd 0x362a2b4c21b0c92 0x844324c99312aa 0x19d42fa81a70416) (w 0xad4305881d0aea 0x264a5adc81f0c6e 0x25444aa856104d2 0x182c33a81a712ae)))) (q (q (q (w 0x15b45b889bc96d3 0x26f633a881f134a 0x17d440e85750c91 0x18ce15a86330cea) (w 0x255222bc2b508ad 0x19264ab89511cb2 0x1c941ac8ac706b9 0x6b418783150faa)) (q (w 0x2082563c613034e 0x207c4d2856d04b2 0x31f4118878c96d7 0x2dac3bb478d8cba) (w 0x2da43244b718f1a 0x18dc3e04b7196e2 0x1ea45f48a1896e7 0x1f5411f860f104a))) (q (q (w 0x2dcc5b8825704aa 0x19ec4134a19903e 0xad42fa85ef0c9a 0x9644108a190f82) (w 0x85c5b58b7316e2 0x85e40f81ad0426 0x17be2d886491599 0x2b1c2a5c54b0601)) (q (w 0x1ea441382810bb2 0x2074410861313c2 0x19242f785750ada 0x16c410b881f104a) (w 0x207c4de84568bdf 0x207c0d386490c66 0x83410d85b1042e 0x1e346c544578bde))))) (q (q (q (q (w 0x115e22b87c08bdf 0x115c4118b5b0f81 0x18cc40b85ee8c67 0x85c33a85f5034e) (w 0x20742ba860f16d2 0x115c411860b103e 0x69c2b08992842f 0x207c5b9821688af)) (q (w 0x17be30188ba842f 0x1372319c07112c9 0x1194409467b8902 0x259616b88548f1b) (w 0x20d406d80eb0f19 0x25964b2834c8f1b 0x1cba33cc67910a9 0x198411449bd825e))) (q (q (w 0x198417d88e48cc3 0x241a17dc65500f2 0x10c0354a198682 0xad412482fa958f) (w 0x1a7e1e3869e85f7 0x197450c82310f65 0x2d6e2408bae959b 0x327a093c033024d)) (q (w 0x18445bc4b6b830a 0x23e607888f896e3 0x292a2a0c5410765 0x292e0908125075e) (w 0x2eba052c0a50281 0x62c058414188fe 0x2dde1a1815a96eb 0x362a268c4d10e8d)))) (q (q (q (w 0x18fc3a34b7990ca 0x362a31fc53b0e0a 0xcd42054b7b9b56 0x206a19ac9571b16) (w 0x164c41040e781ce 0x237437345938dbe 0x1b7e4ab87db0e9a 0x23ec5a686830121)) (q (w 0x2d3617582e71ade 0x21fa5bec5f71b15 0x254c048487f8bf2 0x1d44ed4b818e8e) (w 0x2e0e3e086e3103e 0x19643e68a0913bd 0x277e68480910d06 0x2e044ef85350f81))) (q (q (w 0x3424691823f04e6 0x1e2434187c08a6b 0x9841af4b859412 0x2e7e1de86a6971f) (w 0x9da5d6c00304ed 0x9de2c5805112de 0x21841fc86d51929 0x24cc1188c4e9763)) (q (w 0x2ee66c58bb78cba 0x2efe1fe83c707f5 0x208442d88330e8d 0x1b6c6ae873c9067) (w 0x38fc34088fa978f 0x2f764aa8230979b 0x215a4e3c27d138d 0x254411846798cf2))))))))) (q (q (q (q (q (q (q (q (w 0x14d44ef8d6e97bf 0x1b8c34186ee8a6b 0xd6411f853493bf 0x6245c08e59169a) (w 0x108c2c186a3023e 0x2d341ad4535864a 0x14d6192853512ba 0x3b644ae8add1515)) (q (w 0x19647358e5a95bb 0x100c4c64be38462 0x19542c18ef51762 0x8c442588390cb2) (w 0x39ac1ac8be300da 0x160c351831b0d06 0x136438844038462 0x2e040978749135a))) (q (q (w 0x100c1378677112e 0x1a0c3e687311412 0x2b7429a8583023e 0x1b8a201cb4d0462) (w 0x26b438280710316 0x20244a9812f0e92 0x2b7413786770c2a 0x2f742c187c10462)) (q (w 0x1b8c433895289b3 0x35bc691823f04e6 0x2d34201872509b2 0x2edc29a8659023e) (w 0x2f745ef8231170a 0x2f7c2c186a31cb2 0x2a1c048440397ba 0x2edc08f84030fee)))) (q (q (q (w 0x25443518e588123 0xb9c175823115aa 0x100e2c282631a82 0x35045ef8ce11a49) (w 0x100e13184030b0a 0x100c0d481a70f29 0x24413185851a82 0x1204270409197ba)) (q (w 0x13661e586508807 0x2a5229ac4bd17e5 0x1d2648a892113a2 0x1e561b6842b1861) (w 0x3c40e382ef0581 0x219e240884a8583 0x1d024e8c6550461 0x160c01f4b818102))) (q (q (w 0x146628c8676807f 0x1e5a5d8c4811449 0x22f60b98481117a 0x135421a851b09d1) (w 0x2f8e23f845e8a37 0x38c5f9c65f08bd 0x175c3148e6497eb 0x19545fa84270b9e)) (q (w 0x399c72a860f0cbe 0xe1448a83ea97eb 0x13d4274819d0712 0x10d455b8c3311fa) (w 0x2ade5978e5509aa 0x3a725fac2e517e9 0x12145fa4bf9863e 0x1c6473286cd138a))))) (q (q (q (q (w 0x11fc5344bf593a2 0x2fd421a8ab70b9e 0x39944e8871905ca 0x3954307865f0caa) (w 0x10bc2e749d18d9a 0x2d9c4b04a698bce 0x2d9e20e8a0492c3 0x183c27485190585)) (q (w 0x5c45b942c39caa 0x1b6a28cc7190fb2 0x15945ac47d9944e 0x159627a891506ea) (w 0xbb423f8ab71179 0x289e4e88e650586 0x2d1424c849700b9 0x289c32a85d70b9e))) (q (q (w 0x15941b584e91696 0x394c73385191192 0xbb438c82ef05d2 0x29a416182cd13a2) (w 0x39545978e650c1e 0x197c32a86290cca 0xb0c5138e65059a 0x197c32a86288587)) (q (w 0x183c4504565859a 0x22f42eb85651caa 0x1354732860f0b9a 0x19541188e550586) (w 0x197c45e845e8acb 0x183c2ea84271cca 0x395416184d5138a 0xb0e2b286550462)))) (q (q (q (w 0x10bc534860d09d5 0x15965978e550bce 0x19963ec816f1ccd 0x2cbc4818b451636) (w 0x227c1ab48a187a2 0x175c3228e670a32 0x364c03484811142 0x19541e886d506ea)) (q (w 0x23240ae8e550cbe 0x227e59789031cca 0x1b3405bc2f3016d 0x14640b58e63064a) (w 0x22864648b2f02ba 0x2dc32a8a0d0d99 0x2cbc0ae8e63064a 0x2de1ba83ab074e))) (q (q (w 0x120405b88790e31 0x19541ba8d9300d2 0x23247398e550cbe 0x175c32884291206) (w 0x398a05bcb2f0c96 0x399c28c88a1006a 0x195450686cd165e 0x124c3328e651ce6)) (q (w 0xdac1e3859500d2 0x194432585d7016e 0x2cbc72a889f0852 0xb0c2b28e651192) (w 0x1c7431b872a816f 0x15960b28e66878f 0x15941e384c1016d 0xd5a05bc8c9165e)))))) (q (q (q (q (q (w 0x55243cc26d05e6 0x8745cc8b75022e 0x17a443c8e5304ce 0x395419286510c9e) (w 0x399a10ecb2f0982 0xf1c0ae821d0a32 0x399a10ec6650aca 0x232410e86cd02d6)) (q (w 0x58436e40b7816e 0x5de0bb871f0e7e 0x38c210ec3dd0d59 0x16141d1451981e2) (w 0x15963088ab88747 0x21e2332c6151115 0x16041e046ad8316 0x21e62c58ba68783))) (q (q (w 0x268a445c4bd1241 0x1a24546489f8cae 0x72613881c88d13 0x2aaa138c587191d) (w 0x2b744ab48a1856a 0x268e15a89da9243 0xfaa00bc683002d 0x25a454a43eb92d2)) (q (w 0x27161b589ee92d3 0x2c022eec58b0bb9 0xdcc3ca49d18b0a 0x1e5621c8aa686e7) (w 0x8a24edc9231929 0x161c52949ef8686 0x224e2058892941b 0x279a1a0c34102ad)))) (q (q (q (w 0xd0c5a849e78b0a 0x289e3038b388687 0x2062529c605159d 0x12c13b48198b02) (w 0x2586001896084ef 0x32c2546c6810c55 0x160c4f84aa78d02 0xa8e15282a293e3)) (q (w 0x2642152c6590a95 0x69c01e454b8b0e 0x264615a8a40807b 0xd2a342c6851b15) (w 0xc42520c34512ae 0xdbc4e243118c1a 0x1a06340887e86df 0x114243fc9571125))) (q (q (w 0xc13b44518c22 0xa9631782a484ef 0x1a01ec2570079 0x1eba449c2f305e2) (w 0x2d4437449c59be2 0x1fb431b87ba9557 0x232433d8e64956f 0x2ae605b86550956)) (q (w 0x12045ec80eb17e5 0x399c1618e73016e 0x2de4648ab91cca 0x1cea55cc5871529) (w 0x2ebc3d44a2b9456 0x9445844acf8f62 0x2b7626a806884a3 0x197c32a843514d5))))) (q (q (q (q (w 0xb0c05b80690c1a 0x2fc0ce4a6b9caa 0x17446188a330776 0x23f423c84e9070a) (w 0xc4421a84d51866 0x1a43068935165e 0xc4672a82c3016e 0x39ca2e8ca6b08fe)) (q (w 0x17462e882c305ae 0x55412e80d11a9d 0x128a535c185014e 0xc9432383eb16fe) (w 0x165426c8ab89603 0x238c36644d9886a 0x136425e88751192 0x19dc28b847d1602))) (q (q (w 0x11fc2eb8e730e32 0x135418885cf09d2 0x2cbc32f85d1086a 0x2dc034860d126a) (w 0xb0e7328e550586 0xe2400180df0a65 0x37e4c088d7145a 0xc464308a0b07f1)) (q (w 0x8b226cc0790e8d 0x188c22e453380ea 0xde432b881f09b6 0x1a0c4118809103a) (w 0x19142118d6e89b7 0xd4c16245d18ac2 0x17142e8865106a2 0xde421389210cae)))) (q (q (q (w 0x183c0488b6f103a 0x193c13e850486a7 0x32b45c283530b9a 0x195426d860f1852) (w 0x1a0c40484270f82 0x8c44a884e90122 0x1854197435396de 0x17a46968bc31292)) (q (w 0x1744276844905ce 0x1944327863b0abe 0xb9e5b7809107ba 0x11c42cd81e70765) (w 0x3b7c2a18b8d08d2 0x1d2421589010cee 0x222c54a83530c2a 0x2dbc481809107ba))) (q (q (w 0xc8c6b7892106a2 0x255434182e7063e 0x2bfc21a8352865f 0x2dbc274832f0d6e) (w 0x255434182e7064a 0x702173cbdf0462 0x348c56a83a3040a 0x2dbc131858518c6)) (q (w 0x236444b41c197be 0x1e6c5b788430cee 0x24441288390382 0x2afc3e6432f8dde) (w 0x10d446c881486a7 0xd642b48a9506a6 0x155c2af8561169a 0x20944258b6f1086))))))) (q (q (q (q (q (q (w 0xf7441c81c10f36 0xd4e5ef86ef0122 0x20542ca86470d51 0xd641f088d9076a) (w 0x13a44218659169a 0x1e6c3b2823116de 0x101c1ee88390382 0x2f7c41280910dde)) (q (w 0x19441768ca68747 0x8c44908323170e 0x268a1a9c35317be 0x2d341d18ce5036a) (w 0x348c197867506a6 0x1d945ef884b0f9a 0xf7441c81c10f36 0xf743b289d30122))) (q (q (w 0x1e6c32e86590122 0x70411887cd0f12 0x1e4450432f9072 0xcbc0c487550e62) (w 0x24840ae80910f9a 0x7043cd8bdf0462 0x8a2197cbdd1072 0x1d411f8659170a)) (q (w 0x2f7c69182730dc6 0x206c0e0811f0122 0x8c432e832f0d06 0x33246a1407597ba) (w 0x175426a84271012 0x2c5426c84d08453 0x24411484ed056e 0x24840ae881d0cae)))) (q (q (q (w 0xc8c5f6865d023e 0x2dbc274864914fa 0x206c0e0821705ce 0x1a0c6b78b8705da) (w 0x2f7c03a832f0462 0x6d45c1407597ba 0x16bc1d58b1b03ea 0x15a425c89150a86)) (q (w 0x1d4175842304de 0x1a0c40d81c1023e 0x2f741188bdf0cba 0x1d6048832f05ce) (w 0x1b5a048c5631949 0x22541ae41c1863e 0x86c00c41f584aa 0x18143a240198432))) (q (q (w 0x3dc0d142198e9a 0x162c6df422981f2 0x5d40af87048463 0xb9e196814e82bf) (w 0xd02175c1871219 0x2404542ed81c2 0x38454b408b800a 0xcbe29b87e2865b)) (q (w 0x1e7a1a9ca2b0ea9 0xb5c42843a39666 0x181c3e243e18fbe 0x2a4c41344238f3e) (w 0x1366077891e89a3 0x1d1a26dc8751491 0x10141f145038a06 0x141607780ca87c7))))) (q (q (q (q (w 0x25dc38e83190f9d 0x150e2f48cb28633 0x158e2528a770951 0x1db42cdcbf70e6d) (w 0x8bc28885ac8ba3 0xef44b1422f8b12 0x18ee2bc88ba8c47 0x191e3ef856f0fb5)) (q (w 0x19263d680eb0e99 0x1b5e3cf86350f65 0x5ce0b9807500d1 0x1f42195c4c10655) (w 0x1ef23a4c7df080a 0x18c439940998132 0xb943aa47898e3a 0xd1c08048098dea))) (q (q (w 0xd1e2c1837f1422 0x11fc2408c3302e5 0x225e5298744902b 0x2df246cce551b15) (w 0x241c44b49019caa 0x15ee2bd8700912f 0x241e3e4856d0f8d 0xa7e094829f0245)) (q (w 0x1f4248fcac7015d 0x1b82490c721061a 0xc94539496384de 0x7941ac497780ea) (w 0x1cd639a87f483cb 0xb9438d80750e3d 0x2282379c6f305b6 0xc5462647f580e2)))) (q (q (q (w 0x187c0ef49a38ea2 0xe761ce859883bf 0x1666335816d0d0d 0x187e216848f08f1) (w 0x35ba261c4c313d9 0x1d82335c29d0436 0x16b24f6c0ef01e6 0x120422f4a0b83f2)) (q (w 0x29265e88bc09457 0x29ce21a860d1721 0x236253bc6051a85 0x18342fa840b12ae) (w 0x2ae630887db0afa 0x1f8a55fc1771609 0x132a563c9570806 0x161c3c74b018902))) (q (q (w 0x2cce2fd87e28f1f 0x1f4e03a87d300ea 0x273a59cc4811625 0x1c643ee8957176e) (w 0x23fc0f04b4d80ea 0xf745db8b4d023e 0x1e0a0f0c0750ec2 0x7823c1c5870c26)) (q (w 0x293c51441e18fa6 0xfdc01487d395c2 0x1176240845c91ff 0x1f4a514c07517d1) (w 0x1d423e9c8ff0042 0x21a247fc6eb00e2 0x92464c8aa70b22 0x208229bc53712ae)))))) (q (q (q (q (q (w 0x14dc434c75102e2 0x293e309878e8a6f 0x21c00181cb058d 0x134626887c0858f) (w 0x2a9e3e2837d1089 0x2b860b985bf0c0a 0x1f04410837d104d 0x2d661668b08969b)) (q (w 0x27ca5b7c0051a29 0x8fc10f49f38042 0x26ea10fc34d0692 0xe2c45288910d3e) (w 0x1d4073802f0102 0x3c430a876902ba 0xba61748e228ed3 0x34c091844d0149))) (q (q (w 0x18c10980a91122 0x183c14649bb97d6 0xa3600289a70582 0xb406983830925) (w 0x1c0e3809b17c2 0x281407382e91376 0x28a4040802f0ed2 0xb6078807502ba)) (q (w 0x370a04dc2ff0d0d 0x226475f41c78b16 0x1f3404d87548583 0x1204579409b8dde) (w 0x394a04dc6610136 0x395217fc1ab035e 0x2e4a330c5830d46 0x12765508375093a)))) (q (q (q (w 0xb0c142828d1ca5 0x199424247699caa 0x3654366448588fe 0x1d438c8e670ed2) (w 0x1da63308ebf1cca 0x1b3417284851519 0x14bc03a87190cbe 0x269e3308ebf1cca)) (q (w 0x2edc0e38769023d 0x323414689a6838f 0x394c0e381ef149e 0x71e72a82c3050a) (w 0x269c64689cd0f1d 0x255c366848505ca 0x1d438c860f0cbe 0x362146ce551cca))) (q (q (w 0x140938be50982 0x5b45ac836d01e2 0x32d42e187d91cce 0x1e3c3c1838d0a92) (w 0x69c59782850c1e 0xb1c08f8249038e 0x3afc03a8719176e 0xa343308e550586)) (q (w 0xe0c01983b281b3 0x1c6401682c0824f 0x2edc163811f00ea 0xb61668661051a) (w 0xb061ff8ced1191 0xe0e75f87190492 0x49c3e983b70939 0x47c30780750706))))) (q (q (q (q (w 0x15142748bb7058e 0x364646852f034e 0xb43308ebf1cca 0x2cbc0e381af051a) (w 0x125c5f243839caa 0x175c503438d8b96 0x21d44648173071a 0x399464687d3076e)) (q (w 0xa3401686611d7e 0xe0c59781c7035e 0x3642748e550c1e 0x364646852f0582) (w 0x3afc163811f0492 0x1d45db87191cca 0x3e452b402d8cc2 0x25b414382c281b3))) (q (q (w 0x3b20e3ce55005a 0xb0c597828509da 0x1d424f84a5026e 0x26c0b9428d877a) (w 0x1f4506811f13ba 0x218401f887900da 0x5ec00b85870702 0x245426083c71192)) (q (w 0x1c645978e650972 0xb403a8bb70586 0x395414684ab077a 0x6c417f409b838e) (w 0xfd204dc09b02f7 0x5c2c383811522 0x2cbc14689151192 0xadc22d82bd1cca)))) (q (q (q (w 0xb0c143802d0136 0xbfc4b68e550c1e 0x39541618287050a 0x1a0c425402d805a) (w 0x71e03a8a048137 0x18b2143c57f0669 0x28435a428d8bee 0x79c00b81d88143)) (q (w 0x15b4395401d803a 0x1d420f3c731051a 0x52146c75714c2 0x1a415bc6030d82) (w 0xaf62c082a90c12 0x2fc446b85a512cd 0x2bd2160c5810712 0x235c4c08a83004e))) (q (q (w 0xe0e15488b085ff 0x161c06f42bd857a 0xc8400640df9392 0x1624244438d863a) (w 0x1c144f48824878f 0x34f44f3445b8f52 0x1bc3c844858b0a 0x1be15a815b02ae)) (q (w 0x1b1c027804b146d 0x29cc42a84e9075a 0x5b458443ad90aa 0x8fc4af82570dde) (w 0x1f8c41c823318ca 0xb3414a89330eaa 0x1f8c0b682508467 0x119a128c9330eaa)))))))) (q (q (q (q (q (q (q (w 0xbc1eb865114d6 0x187c1ba82510dde 0x84410782f906de 0x8cc4fc8205041a) (w 0xb345f7858510a2 0x3e463d82c904fa 0x183441c80030396 0x274441241cb80ea)) (q (w 0x8ce03a89570d46 0x16c411983ad0395 0x8ce121884e8397 0x2d4121cacd1265) (w 0x1e642bc8848816b 0x94472a80b484a3 0x5418d88d884a3 0x7b41af42c98486))) (q (q (w 0x4941d78bfe83db 0x120404441258242 0x94418d882285f3 0x2b2459e84a884a3) (w 0xebe121834a875b 0x1f821ebc5850a71 0x97c461434b8696 0x1d4a24ec53f038a)) (q (w 0x14be12180db02b6 0x213c24e8259186d 0x6cc4248d9d0ada 0x94229cc2510b12) (w 0x1d4c097831513ee 0x1f2c42b8e8d0e5e 0x19e412180150286 0x98c1a541439d1a)))) (q (q (q (w 0x90c420856f109e 0x57411f831504a2 0x215c33c872f016a 0x8fc18a83ae8697) (w 0x200c3c68aac875f 0x98c3d9884f0ae2 0xd2c1d787e100ea 0x5741288143016a)) (q (w 0x1d4c746867910ae 0x228205ac7cb0e5e 0x1d4c05a814380da 0x2d63e5872f02ba) (w 0x1d4a1a5c51507f5 0xebe121806d02b2 0x1d4a0e9c1d30fc1 0x90c05a818911ee))) (q (q (w 0x2d6401863906ba 0xc2405a82630465 0x200c66987e11222 0x18c41288243002a) (w 0x55a05ac6390cf2 0x8ce1d782430f1a 0x1ecc05a85158ea6 0x5417040b580ea)) (q (w 0xbb438742e18486 0x18c417042ed8ea6 0x74c05a86390cf2 0x14543d940b58c62) (w 0x19041d7823b039a 0x74e12885851b3a 0x284426285eb0ca5 0x25943d942e18826))))) (q (q (q (q (w 0x168c1708d9c875f 0x97c12c8c37106a 0x280c3d942e184a2 0xa8414d8d3510aa) (w 0x161412186530c82 0x2474320451584a2 0x1f8441a8515098a 0x97c12c8c3704c6)) (q (w 0x22fc1d7451584a2 0x14542d081b30c82 0x98c3f0897b05c2 0x354c18481d3047e) (w 0x2d442b82510486 0x90417641d385ba 0x1d43d982511292 0x215c57389571cb2))) (q (q (w 0x23ca05ac1d3016a 0x2d20e9c1a703d2 0xbbc14940b59caa 0xc9c4de87ca8483) (w 0x1ecc12086628527 0x36c07180eb0e1e 0x120442a424184a2 0xbb614a891285bb)) (q (w 0xfea177c187135d 0x1ac21d7c23b1a3a 0x1456128827118e2 0x9fa1d7c3af0b59) (w 0x28ec081454580aa 0x31440428055039a 0x232a2a4c2710012 0x52c5e48111021e)))) (q (q (q (w 0x33c106820f02a6 0x1cbc2a486b1040a 0x20d43e580b5025e 0x9c43a9856b027e) (w 0x213c1288d9d0c82 0x7dc16488490ada 0x14f420985ae821f 0x84410781531792)) (q (w 0x33c41a8205041a 0x1ac4424856d109e 0xb246ce864104e2 0x4bc05a415384a2) (w 0x4fc0a9872f0f96 0x21242b6884f0ea6 0x2c9205ac1f70592 0x204c1bb878d05ba))) (q (q (w 0x734232894f0f66 0x2d4628808500aa 0x94400a8835021e 0x19046ce87530ad6) (w 0xb24424856d109e 0x253c14c8812816b 0x21402a854908ca 0x15ac1288015106a)) (q (w 0x213c3208d9d0ea6 0x5616488490ada 0x15618d813f0329 0x7341bb87750f65) (w 0x15ac128823b07f6 0xb24320870f1b3a 0x3374071805516c6 0x1c3c3a9813f0486)))))) (q (q (q (q (q (w 0x1ecc06d887080ab 0xe2424488550a2a 0x5402a881313b2 0x15ac12180b50e1e) (w 0x367432085750366 0x56164884904a2 0x2d0c29785151025 0x8c411c806d027e)) (q (w 0x9442b58235039a 0x541648d9d0c82 0x15632082c8802b 0x31448982330f65) (w 0x4fc13886b1017e 0x54148812d0ea6 0x15412882c90ad6 0xfea00ac2c91b3a))) (q (q (w 0xa4c1708adb184e 0x4b43978a9310ae 0x90c41a8157155a 0x367411f856b027e) (w 0x1f2c12882630fc2 0x904424856d109e 0x1d4c00a8539035a 0x9045b182c90c82)) (q (w 0x6b43a9813f0486 0x5416486410a72 0xe2424482c080ab 0x15b442780551026) (w 0x6cc4248d9d0c82 0x944164856b002a 0xd144ab893a802b 0x5600a882280ab)))) (q (q (q (w 0x1e1205ac585075d 0xcd2071c07514ca 0x59c5a8410f8bf6 0x14a209fc40b0dba) (w 0x38c32341538b0e 0x520b3c58f0ae6 0x346c62d41959202 0x1d42c282631c86)) (q (w 0x8c61b68346841f 0x1c2a119ca370029 0x2ba46c542418ada 0x9463098cac8487) (w 0x23520c0c1810e09 0x15e459342718982 0x1c4c33e82428527 0xa6626a80148487))) (q (q (w 0x25c2160c6830e21 0xd7432782a104da 0x57426083251622 0x1c442fe82428593) (w 0xb2403a8d490df6 0x1c3412087050dea 0x60437f815d1736 0x363c2bd87088487)) (q (w 0x90433b870d0c22 0x35240f88d8b0ad6 0x352c38885fd04da 0x1d437d831d0642) (w 0x1c341208d8a84db 0x1c442fe826d1796 0x352437d824315d2 0xb24389867d00ea))))) (q (q (q (q (w 0x1c140c086ff0dea 0x60638281750eda 0x1ce37780731009 0x2092120c2c10e09) (w 0x90e3aa86ef02de 0x255437784c91049 0xb06540845a84db 0x2a0437180711065)) (q (w 0xb7658e8e548593 0x1b643d784870f3d 0x1f62170c93d1a12 0xd0c4ef431b9b9a) (w 0xc6c6c543439a12 0x3ac304893d0686 0x342411f807505c2 0x26e04d881e85c3))) (q (q (w 0x360a1a2c2211709 0x1c442988450496 0xebe5a58014868f 0x2972243ca1d1319) (w 0x196411344898a5a 0x2f3a113c23f0cba 0x184436081b31a5e 0x89c0dd898d0b02)) (q (w 0x25444ac826f0442 0xa6c4ab8075068a 0x25640758952844f 0x89c034895700ea) (w 0x9bc1348a8b00ea 0xd0c4a9422792ae 0xa54110835b02ba 0x9a4545827312ae)))) (q (q (q (w 0x89e113895704de 0x255214dc23f16a5 0x322453e4227844e 0xd0e32c865506ea) (w 0xa2a244c4891319 0x135614a895700ea 0x197432b8581090d 0x121e4ab807512b2)) (q (w 0x1b04034869d12a5 0x1d44ac84d5090e 0x255c1ac82cd04fa 0x8b2113c955044e) (w 0x1f32243c65d0cb2 0xc0226ac7c10d06 0x9f41138309068a 0x2852113c4d50caa))) (q (q (w 0x2282180c65d0cb2 0x1bf20b0c07102c2 0x175400a451581c2 0xc7c2f5864e8a53) (w 0x15842af8a8b06ea 0x2a2a297c90312ae 0x19442d584290426 0x32fc0d9854a8a73)) (q (w 0x2a2c29e83810382 0x258c29c85610a5e 0x14e62c1895700ea 0x14e42a4ca151319) (w 0x25641a2865d0cb2 0x2a1c4ab807512a2 0x10a62148a8a8a73 0xd1432e86590a91))))))) (q (q (q (q (w 0x1c42a4c07512b2 0x15be4ab895313be 0x10a64ab8c0f0851 0x14944d683e71715) (w 0xcfc34e81b5059a 0x1a407584d50502 0x10a436a859f17e2 0x195c00a81b31cb2)) (q (w 0x160c2b7807512b2 0x254c4ef80710a72 0xcfe543895112ae 0x15bc19f860b14d1) (w 0x240c11385391422 0x25444a989df00e2 0x14bc214433f950e 0xc7c139810687cf))) (q (q (w 0x41e19f895712a2 0x3845bb806d09fd 0xd7c588824102ba 0x7c40f989570276) (w 0x105c2b081071516 0xcfc13986990ee6 0x1d44a8895912a6 0x41e543858312ae)) (q (w 0x255c191831f1515 0x17a459d8ad883e7 0x25641408a26867f 0x16b2214c95700ea) (w 0x284429e83810a96 0x160c03a84b9122a 0x255c0f9892309ff 0xe641e1837a8a4b)))) (q (w 0x15542da85b909e2 0x3a452e850d0aa6 0x6ec272842901d6 0x19541408525131a) (w 0x1d44ac86590cae 0x6cc26a8a8712ae 0x41c04d83450b62 0x74c95112a6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,1982578),(11,1035928528602734689),(12,596749970051835241733584781457),(14,1035919732711039073),(17,601708682713170795202264613038),(21,8855473083909187567713),(22,13893034107),(29,72846562074686396581355654),(30,589312355587743259894876323974),(31,8892357580805170086086),(32,9335137999663073304749),(34,105563586043937),(35,132505043869835),(38,4722915986902954262575),(42,292766964819157017),(45,14362001441),(46,7453178230496528367648),(47,58337054090517623562469515),(52,14362787926),(55,963137300016918435932225585169),(57,927820696128839695),(58,1581239),(61,475421870977296535680889659425),(68,563003285641101341),(69,113259563843727),(70,113261375783055),(71,117659959230615),(72,72845455400663957535826088),(76,138552290533454),(77,1056874),(80,21270122686145945190439363693699784736),(82,66498631664601462463430801),(89,941365585442832528),(90,72845455409661261185933454),(91,11946385495),(92,8966144558747664728211),(94,954879131560116373),(99,1108019114163789971),(102,64469342855604394662855955021918552082),(107,534854175943384603354314457224),(108,9076766473647598002311),(110,66498041368780108440174737),(111,4990044759108702633033203361103974),(113,127005874454574),(115,15369502753),(116,8892087319191620272175),(118,9335151500565276950684),(127,1040450275608510671),(128,1085485721589465289),(131,1085488465133027375),(135,7084099229986843189295),(141,517946946456313882),(142,576523981403512891),(143,11677450286),(146,477900471655506295856448012422),(147,70125667467950870095929479),(156,68915413320603656676008073),(157,869295894494912657),(159,58033752292051645492305942),(160,977343248056573984),(161,644047184454737949),(162,16242229367),(169,9076843046386672459942),(171,279240771163602966),(172,279240771163602958),(173,279240771163570190),(175,85772107784223),(176,265738218618724369),(177,4722659249284775665693),(179,864791741353287744),(185,1753174),(186,85772108308513),(187,105563586428961),(188,85771571437601),(189,1876091),(191,810742502202245148),(192,118207700803608),(193,4722915986900672561199),(201,10847144907794660253702),(202,1089941486688911422),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(217,1982691),(219,8523422700980447428758),(220,8781438400290404548747),(222,4722659249284238778385),(223,569517102945257196904988704902),(224,1139544311153041589),(227,12282200097),(228,8892371075658583056529),(229,8966153565946919641208),(233,1071984816231407785),(234,71939498959764629204025483),(235,15436726383),(236,1035927981128999046),(239,13282191719156867989543),(240,7896138809285666750528),(242,869298093988061351),(243,5755947164180303822876),(246,869295894494969993),(249,139100905865345),(250,8781519470032707649678),(252,8596646656944328073263),(253,98416425255046),(255,1026935627563204762),(256,589328374592813001318297878667),(257,11678351531),(258,11544125578),(260,37887480728195765903539943364824760456),(263,9298244508216112570520),(267,16577306720),(268,126458199466014),(270,16107036751),(271,4787077045099899960085535592480800),(275,12013543471),(276,968374536809668746),(279,72846304049974937956704399),(280,8892357582454437519499),(281,118211057238130),(283,119309226336310),(288,10201604120),(289,9664659489),(290,1134969234678841402),(296,132506654793903),(297,2271877479334687806636249575604240),(310,8855085739703798521888),(312,9334921783996583198860),(314,596750272947444991838423187624),(315,7896138809287613046923),(316,8855504605810728960144),(319,8781677113613797769358),(321,1080990919330291919),(323,864758206583922735),(324,100067639189650),(325,133053122248883),(326,9298239935891034996766),(327,62871780292669494613074056),(328,1071953480082743435),(329,4722929497701433696303),(332,124259243802738),(333,797208055699030030),(335,7969808679346279465096),(337,66498890031615083761713286),(338,37783212007540648862769202),(339,549504033309073455),(341,8966090515553747280019),(344,40878588655868441953462502933706235926),(346,516155),(347,130856313086007),(348,707150362910441592),(349,1139516820207960209),(350,16174211127),(351,7084207325725359611937),(352,69519949927283933579821103),(353,1458299),(355,113811735830663),(356,594280738807008921465844523039),(357,117657945956491),(366,15973802107),(368,477898356551790249928286273567),(371,623988277804270923362629533844),(372,55315034689386229911437448),(373,869290946961055897),(374,8523229028602338467990),(375,869290946692620441),(380,4612231007314452414493),(381,304567404733485990960005644319),(383,40878588655869047449813396464051011752),(384,4759723872018407702542),(385,549472143847866394),(386,481918149437243418),(387,549471593488007194),(392,71939831050698651388690574),(395,508932599234945041),(396,138548934615101),(397,43525867797012190144495647),(405,9335047902380483313836),(406,2914833287466285522969),(407,12885884961),(408,869295894897729693),(410,864758206584176687),(411,113262583201825),(412,4353949547791886106646),(413,4612167936026263920666),(414,139104597016733),(415,2821380506972607570675179316711091219206955030),(416,247715573772009494),(417,40878690060487309040544572826306043946),(418,8657428523),(419,5111761500856887845164315152998417),(421,596759038545152987524844806286),(423,64685206127272410331078795),(425,105565330546718),(426,58337496888945382551404692),(436,14499591248083033849922),(439,1108003719323263111),(441,139102651064474),(446,4612194960923368480800),(449,15436013623),(454,8412584596254762442899),(456,609138438938087858917432672390),(462,38689795687273684596760624),(465,105565330554937),(470,519968064911733988011035320334),(471,16175128690),(472,609139647826946414360199872646),(476,8412670174545636294795),(479,76473561182702741327544476),(480,1135039612752240809),(483,1040455772025577647),(484,71939498977782876071387278),(486,16309346511),(490,1139544862250991788),(491,1085463728604979342),(492,611614318168022806088935334030),(493,9076892583233458716818),(496,1080969471201845303),(497,4169459609948985540622),(498,4058639521273291726862),(499,626470506182420864441274138753),(501,14765670539),(503,1135019269840666778),(504,33249407935400490742177806),(512,8781690634857772146854),(513,4722911471756710117408),(516,76171219038348335122047176),(517,12885426239),(524,72845344589573134576918664),(526,139102315061402),(527,117112015798416),(528,131955422773392),(529,126456051982394),(537,126454307086364),(540,132507124932816),(544,9335137994165783691452),(552,8523368657784717525126),(555,9335137999664549593261),(557,6715299442756034215974),(558,4464643543925894299718),(559,531473140380483606),(560,531473140380385302),(561,531472590289027094),(562,8523422700980246069390),(563,138548935065650),(567,56825306493165181198278796),(577,8929296115395498270889),(578,596757527350867870458148397224),(579,580990193272930318),(580,70428415075853636850868271),(581,833229156942012438),(586,8006855318471485612167),(589,8154397743114857177230),(590,72846562322416266152108201),(595,120959836307539),(598,123315045737123898500644930),(600,122408351372412926619615298),(603,307039356319737415769300418588),(609,1139544310683238557),(610,1139536064882999453),(612,72540271980260367356133393),(613,941318849084194848),(614,436881601528569878),(615,463918595744325646),(616,1134959887017967648),(617,7674696810111240904840),(618,1056826),(620,64986551913254707258335368),(621,564565645203929936007949082760),(622,576514084792107040),(623,576514084792041504),(624,576514084523606048),(625,4243016880121228550169),(627,13282155690358707970088),(628,1884387),(629,1099011914104193202),(630,16443400371),(631,100616522031134),(639,626470506182456907535232917697),(640,117659959230487),(641,113256140496911),(642,64987511238522682488291475),(643,1080925489730166817),(644,126456723005504),(645,71938687118358557056229520),(647,133606300901530),(650,684579032888762391),(652,824242854582894622),(653,9076892577183997157526),(654,6420016442780187844634),(657,133605428469966),(660,1108009767241400434),(663,76473450488742894693056641),(664,37783433413509929845137468),(665,33248374904214966652682257),(666,1139543760994689229),(667,72544035543886770158821409),(669,105563317608481),(672,69823436013043914066174088),(673,1139544311152943261),(674,71939498914707188896350347),(675,76171219038348332974309544),(676,1035934025824722958),(677,574474002033364376239985836209),(679,302093037177474018723880124459),(684,963869287847886937),(686,8781686124661678899371),(689,1089988771125084306),(690,1040455773166362759),(691,918831641232777354),(692,15906611389),(712,1035933474257379361),(713,131955220938833),(714,133605428486346),(716,4390617849359256207377),(717,869294244153655329),(729,4243142982560129671199),(731,8412584596254762442891),(735,1080990368768385136),(744,106115019964449),(749,1094498968694866066),(750,936862533691736203),(751,4612194960923368357905),(752,36876296263881447094837295),(758,105565331324985),(759,4722915985253485469751),(760,134706416484532),(761,8744679993739030749206),(780,16241352734),(781,8855473062466562695215),(782,37783396511001936975593504),(783,9076892577186345853078),(784,58035154640955399901470742),(785,1026934527917006987),(787,8855477611151603654824),(793,4169428061659701960721),(797,4722915986902551584815),(799,12886147105),(803,1080990367291924544),(804,1035927976699158551),(813,1035945572509343772),(817,1040432681274695830),(818,972895730905047175),(820,968384983914987671),(821,1067457027952148576),(822,138553901154415),(824,932341339932188702),(825,12214788202),(829,4722911471757045719072),(831,4501523500931586908202),(832,549505682576826430),(834,4501550554418610970686),(835,2287607951916737445905),(836,508942496047685664),(837,4722915988552020377655),(838,549504033107746878),(839,71939572733228475556675718),(840,14315123789751604543522),(841,14942159955973048975366),(842,7449927776),(843,105565331505198),(845,14499591230488700059682),(846,391843957598208031),(847,7564079388915934544008),(848,14942313105852063088706),(849,16309403831),(851,8781438389294415822982),(852,134156727894231),(853,80273610948638),(854,869298093518168209),(855,1035908187906162790),(857,1080944184179867760),(859,133605830877331),(860,1108004270018519175),(861,4612231017210728382493),(862,1040449725516931207),(863,702641815480746012),(864,16309403863),(867,80273610948728),(868,80273610948714),(869,139100838338653),(872,576525631207882811),(874,15906513073),(875,133053121781814),(879,8486367044206531674159),(880,1085494517749383337),(886,609138438975003871660595617998),(889,702645112874147868),(891,684627416971264024),(892,1139544312226742453),(897,132503567720617),(899,76472970774313388866068634),(907,391843406298734618),(908,12885909568),(913,126457662595150),(922,7896134310636257132594),(923,10470162465),(924,131949650665584),(928,1085481323139809415),(932,8855365002463449587776),(940,1085473624679514269),(941,819735405792378934),(942,6715191370660172267582),(944,864771402066083904),(946,927820696128970767),(947,963869287847886934),(949,139102986346675),(950,10201727009),(951,105561304514670),(953,1085497266461343889),(955,1112459484892872766),(956,1080981563682275360),(958,477899263172476094639711199263),(959,1135006073687965820),(961,1040455772629557383),(963,133605428011155),(964,138548935090204),(965,995357646566055968),(968,117570471193471488694116358),(969,14430134395),(970,9298244511517265076432),(971,14362026042),(974,116009685147786),(979,126458199982199),(991,869295894897696928),(1012,7711671320714378879023),(1016,7896026189056801882174),(1018,2176927487474480160785),(1028,83567246254110),(1034,1094448934606872665),(1035,71939572589096243238879400),(1036,72846377854976078946623658),(1044,62870636662092568835793031),(1053,9298248983227028275317),(1069,783705507583754289),(1070,1080969473349263407),(1071,125359158403281),(1072,1071970524325290126),(1073,544997684231815238),(1074,131956831797359),(1075,58280626561111),(1076,131948912058401),(1077,12885770273),(1078,1024123),(1079,932357836364963985),(1081,131955757547609),(1082,1026940026482163865),(1083,71939609689769766873604238),(1084,932356186829086859),(1085,292751570045681678),(1086,477896845173195353846318374943),(1087,133056343572544),(1088,1035908187906162799),(1089,932356186829086862),(1090,3947959051882494025745),(1091,1085494518957400233),(1092,4722911482203211235383),(1093,139104463233229),(1094,1026940026280878283),(1095,71939498959765728715653262),(1096,1026937277300465809),(1097,8412584594056007590023),(1098,1071960626908471438),(1099,7895782991377113669662),(1100,508942495779250208),(1101,8855301932278463569979),(1102,15436013598),(1103,12952985696),(1104,265729972281516046),(1105,596759038729620383174513614880),(1106,74357350589983389159465095),(1107,126458199482487),(1108,131956831281259),(1109,15436791927),(1110,1040445877024571527),(1111,14362787959),(1112,15436529783),(1113,74357719596929604415701158),(1114,869293696008462448),(1115,9664208929),(1116,113262583472192),(1117,576527830432464955),(1118,963875881628934233),(1119,1044962122311065775),(1120,1040445325121503367),(1122,9335147001364232749195),(1123,4243021385370123362333),(1124,1007712),(1126,101717040849042),(1127,139104596893867),(1128,1085498366912733360),(1129,4612122903329330626591),(1131,1040455773166624934),(1133,15973671095),(1134,4722659249833927499793),(1135,15503909039),(1136,963850593868234838),(1137,36574359997414816983998489),(1138,4722659249834732945440),(1139,1085473625417785504),(1140,869298643206905886),(1141,932341341543014542),(1142,86322065752122),(1143,1035941176878686272),(1144,80273610948704),(1145,1071953480082882726),(1146,1040449725382910154),(1148,824242854582894678),(1149,98967590600824),(1150,133605160050886),(1151,1080943082922696719),(1153,16980418780),(1154,113261912449102),(1155,16107036730),(1156,963870386218524806),(1157,117659958960158),(1158,869290946961080477),(1159,1139516820342284448),(1161,1040432131183337622),(1162,139103523545288),(1163,117659958714422),(1164,105565330866233),(1165,14362271840),(1167,4219246330294658346999938901188744),(1168,7600923335263932358715),(1169,16980418748),(1170,58337312380965099768905774),(1171,14362271802),(1172,14362271774),(1173,7986405406),(1174,131955220668446),(1175,544999333096251417),(1176,126456723071040),(1177,1572927),(1178,135256239546546),(1179,12416606359),(1180,16107815023),(1182,12215238719),(1183,133053792837696),(1184,105565331054656),(1185,12214788192),(1186,1089988770453708864),(1187,16510476463),(1188,1085473625686343855),(1189,2015343),(1190,4464404833902378016800),(1191,1085481323207377038),(1192,2064513),(1193,1056798),(1194,1966209),(1195,1572993),(1196,12214870070),(1197,1094500068206264470),(1198,1139543209829310624),(1200,8781587041620982087819),(1204,120960373588107),(1205,16107036702),(1207,1040432130981970062),(1209,126457662529566),(1210,13825335326),(1211,9334921794991900827800),(1212,1035913683047817277),(1214,1080990366620901488),(1215,9298028294199628144764),(1216,69823804979453883109982342),(1217,6604465837232668205094),(1218,609139647826820308621220528262),(1219,116560246309013),(1220,4169256927623446388768),(1221,7563885732483294199948),(1222,15436095590),(1223,131956831346800),(1224,4685689757393953524971057843757088),(1225,8892402629997126615208),(1226,16107036775),(1227,7785057472245811241030),(1228,133056343752823),(1229,126454307012635),(1230,72846562326920965626912944),(1231,16107552879),(1232,113261912383542),(1233,8855000158664279703581),(1234,11677851744),(1236,131955691233424),(1237,126457662529632),(1239,869290946692645017),(1240,101717040799896),(1241,1139544861982433421),(1242,4169256924873861890073),(1243,65289669010057027776749704),(1244,9076883581533171556518),(1247,76171219038323593962684585),(1248,972895731307823254),(1249,105565532897453),(1250,138550679920694),(1251,806203161198420015),(1253,869294795654430866),(1255,4722915986902551609391),(1257,6530642832140206948366),(1258,1071970516204052495),(1259,138554371571884),(1261,139104060244156),(1262,1080959577744744497),(1263,9664733200),(1264,1139543762806472877),(1265,1026919682631073959),(1266,116010692018355),(1267,72846377850447738093035690),(1268,4464503913093844484121),(1269,6604465837232600956950),(1270,7932964726946336424000),(1271,4058499894839557218318),(1272,76473450457222095818039496),(1273,1071971074416238727),(1274,463901001410535438),(1277,1112516666813104294),(1278,1112485326369177738),(1279,72543149920053637432442912),(1280,9076888082933775646886),(1282,12886179873),(1284,11677925419),(1285,4888650036809388750975398066970671),(1287,13825335392),(1288,1085492868750647503),(1289,13825335343),(1291,851243555451494426),(1292,516151),(1293,16040878279),(1295,292759816382890001),(1296,8744666513181148037259),(1297,2398355969803246813198),(1298,4464643554371925901368),(1301,4464643543925894299670),(1302,9076870067985174356103),(1303,36876591447815424003498039),(1304,4169459592354651783182),(1305,1139536064144818376),(1306,16510640335),(1308,2914864813214439653390),(1309,1040449725315760270),(1310,7084252354570109820987),(1311,4722911475606074622008),(1312,292768064666468384),(1313,4464643520833666670617),(1314,1085494517279613073),(1315,1139543211641249949),(1316,76473561187221735862386826),(1317,564567458592767445992035500180),(1318,74357350617011035043405974),(1320,391843406298734606),(1321,4722915978654872363070),(1322,4722659249284775673885),(1324,14094540954),(1325,6715191339320734908446),(1327,517946396499173398),(1328,563012083009781840),(1329,4722929497701433720879),(1330,15503646895),(1331,74357424232830200660017286),(1334,106115020226720),(1335,508960090112655377),(1336,1080977166776803358),(1337,133605092352135),(1338,106115221528736),(1339,463919145969926223),(1340,436884901942657053),(1341,133605160050838),(1342,1108019114164330709),(1343,126456051982432),(1344,1035927976296177703),(1346,1108003719927636118),(1347,13825482830),(1348,131949382230128),(1349,98967590600833),(1351,4612231017210392879163),(1352,9076870067984033980582),(1353,562985691509030944),(1354,120960373604556),(1355,355810211233259542),(1356,4464404833902378024992),(1357,8892199941622327533721),(1358,72846488431842885293703328),(1359,8892402629997260972201),(1360,9335147001364501561498),(1361,3800466176182080118798),(1362,869298094524833945),(1363,76170812646958381748576288),(1364,133054732361806),(1365,43525240495119294282326038),(1366,265729972281516054),(1367,12214329398),(1368,1040449725517127830),(1369,1071971074416271499),(1370,4722915988552020713534),(1371,1007683),(1372,1112507318345924655),(1373,115462546604170),(1374,1108019114164265138),(1375,58034195374240270094303261),(1376,117657408823312),(1377,1080990362393010288),(1378,15368904759),(1379,7083986621302447800352),(1381,963869287847886967),(1383,8855256858896579870752),(1384,4501550554418611232830),(1385,55616491349509745386070151),(1386,71939498793112749145948328),(1387,100059920646177),(1388,74660172408256897933033650),(1389,139102516641946),(1390,1094498966480240726),(1391,1108004270019068039),(1392,623994323835474645951596322848),(1393,16241836151),(1394,16912441440),(1396,138548666654744),(1397,138548129783824),(1398,13825409135),(1399,15906521293),(1400,138552290541679),(1401,436899747295928352),(1403,11677458487),(1404,4169459582458443063313),(1405,563016481593212990),(1406,4722915982503162921015),(1407,120960373194898),(1408,941318849084186656),(1409,74357719596934552620490887),(1410,563003285104230429),(1411,123615100291544634567647238),(1413,9298267032263778271442),(1414,576523981403512894),(1415,122105197422654854925770786),(1417,544988887132012576),(1418,9076766474747310702742),(1419,139104530301141),(1420,6715425585332478287929),(1421,1085492868750647441),(1422,16309403879),(1423,4722884457307113709630),(1424,8855405529915917942896),(1425,4722659247085215547417),(1428,3578947591070816616470),(1429,4722884455656503885871),(1430,563003285909995552),(1431,2064507),(1432,16510755047),(1433,105561102934080),(1434,8892402626146351956014),(1435,72845455256526777952116878),(1436,544988887064903712),(1439,16510673103),(1440,1049465171377447046),(1442,1139544862251253964),(1443,869291496716894365),(1444,1035946125956661367),(1445,16309428455),(1446,9298239929841103527968),(1447,1035947225669755014),(1450,74660061741312600339505294),(1451,896276804355612686),(1453,4464621025927757422624),(1454,869291496448458905),(1455,135806129438899),(1456,16510755023),(1457,644048833722179606),(1458,644050482989621270),(1459,1139526167331815457),(1460,135805994901633),(1461,65289410557456870878118033),(1462,680079280008585230),(1463,9076888055991982276743),(1464,1040450275608486038),(1466,62871263855890825760309384),(1467,211686776753012750),(1468,72544035462848368971006014),(1469,8928800659505318387774),(1472,1085481323139833991),(1475,1139543209829400749),(1476,8117513196186397573151),(1478,1139543762471190740),(1479,869295894897623185),(1482,74357830308926942323744966),(1483,1085494518957662409),(1486,8781442908838773792903),(1487,71938724133443893072085126),(1488,1085498367919333552),(1489,1139544311555875029),(1490,9335160520411197120690),(1492,869287647553724561),(1493,9076870067985174831270),(1494,8781686124661678760075),(1495,508960090113040416),(1496,4464643554371925893176),(1497,1040450275608019079),(1498,131953610055734),(1499,63),(1500,70376932425838),(1501,1089992070465749194),(1502,1135039612752363721),(1503,1071970524526592142),(1505,8929215041255417430220),(1506,124806650757288),(1507,5313157721076420436006),(1508,125359158263965),(1510,1080962878159519873),(1513,9076888055991378296978),(1514,69520872399639044158505094),(1515,1040450275608289415),(1517,16242098295),(1521,977345996164579350),(1522,139104597278893),(1523,5571353593511147724826),(1524,12886081569),(1525,53199119357155448965939336),(1527,1071952929722843274),(1528,1044962122311327951),(1531,106115020071065),(1532,1139544312495218869),(1533,103916064104594),(1536,1026931779137937562),(1538,563016481593065532),(1539,113260167282715),(1541,131951865233435),(1542,8892402629995650359469),(1543,1085497268072095913),(1546,7121294492848293650486),(1549,1107989424464371878),(1550,1040428282691272873),(1553,869296444452053046),(1555,76473081513324626279194778),(1557,1085473625686122641),(1560,1139536064144801946),(1561,133605160050823),(1562,927847080649941007),(1569,98967590600734),(1570,98967590600762),(1571,819754099772031039),(1576,1071953480082833547),(1578,864790096045736000),(1580,9298267032263778050226),(1581,9298244511517264707756),(1583,130854300278953),(1584,65289410570967669760229511),(1585,1139543212312354989),(1591,16510673071),(1592,1040449725315334291),(1596,1103488024195801264),(1600,16175194339),(1601,138548935098401),(1602,435806883542358030672054009992),(1604,8375371309099063795754),(1609,1085466478122491934),(1611,120959836332171),(1612,4722875446807511826479),(1614,1085466478122246174),(1617,7986896926),(1618,8892393607402695819432),(1619,1139532212565377168),(1622,16510754991),(1629,16912441374),(1631,1085495067505451184),(1632,1071984816164249742),(1634,131957033410728),(1635,10201276503),(1636,14362542169),(1643,8486466114603583389758),(1652,16309346479),(1655,7121262966551994310710),(1658,562982392370028573),(1660,927841582420713487),(1662,9335156008563756302517),(1664,16108011631),(1666,106114214731921),(1667,563012083009585200),(1668,1425454),(1669,9298267032263778009266),(1675,10470252679),(1676,15435948090),(1678,128106460790951),(1679,990907380299702411),(1680,74357350617011035043365014),(1685,1071987015254663334),(1691,4612231017210392829981),(1693,15435948062),(1696,132507124932784),(1699,133605092581515),(1702,98967590600810),(1703,1026919682966642856),(1705,549472143847800858),(1706,9076626847213997572243),(1707,15435948079),(1709,4243237584543737667631),(1710,4058499894839288782865),(1712,609139345669368582630328877224),(1714,1007731),(1719,98967590600800),(1720,8781442908838975094922),(1722,589328978649876424613034262695),(1727,1035926881885814886),(1728,1139516820946329760),(1732,1035927977906790439),(1733,576527830432464958),(1735,1085495067438088337),(1737,133605092892873),(1743,4501275802401721540637),(1744,8855301948225745174700),(1746,869298093920878737),(1747,869298093786661009),(1750,9076626847213930463347),(1751,4612122903329330561041),(1752,11476770954),(1755,1040445877024596103),(1757,563014832191553595),(1764,3210089283434741751825),(1768,562985691509096480),(1769,1085494517682217105),(1775,4612230989720387510304),(1776,6715092272221681606670),(1778,644062579161038879),(1785,126456051982423),(1788,135255299866738),(1791,131955220668463),(1792,72542264296171569928200218),(1793,9076626847211648532614),(1797,3209999211442194341917),(1802,100066028085276),(1803,76472675437228434505547921),(1806,138554572234864),(1808,7859033637662647066764),(1810,76472675473257231524511897),(1817,8154420235271450837128),(1818,106114483200145),(1821,4722659249833994739744),(1822,139104060145821),(1823,1080962878159519856),(1824,515043810768819082324989821067),(1829,105561371598912),(1830,126456051982451),(1831,702614872076328991),(1836,1139543762806513837),(1839,13825433678),(1840,36574359938868021761269782),(1842,1007736),(1843,1007646),(1846,869298093987930257),(1849,12214820918),(1850,131948911910955),(1851,138550679928951),(1855,1085473625417654417),(1856,113253590360079),(1862,16913416315),(1873,131953610121328),(1875,79172824096784),(1880,15436013626),(1883,119310770569368),(1887,16107135088),(1888,83569393999930),(1891,810742502202146832),(1897,1022435325195247754),(1901,117658214129692),(1914,15503843511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2383728 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6c73f815d05c1 0x1a454582f106b2 0x19645b086c116d2 0x160c4ab81f300ea) (w 0x190c6068a8a85c3 0x2af42e68ba51422 0x255c0f989230b06 0x1404664833e86f7)) (q (w 0x18341708a8b00d2 0x88432b8b690c16 0x254c5438075044e 0x3a400a895712a2) (w 0xb8451a837a85c3 0x2a1c11380e9002a 0x16aa074c10712a2 0x2af42e68a110c86))) (q (q (w 0x104c1a142e18b06 0x13a460786e10aae 0x23440d5809b05c2 0xb864ab858304de) (w 0x2b640f884471339 0x1d42b4864306b2 0x255c13781ab0b06 0x114c2238ad883e3)) (q (w 0x182c0f885ab1422 0x160c03a86c105c2 0x7c64ab826f0356 0x256454f8c0f0911) (w 0x2632170c95700ea 0x155c26a8d5b09fe 0x6ac2c1809b05c2 0x7c40d9801512ae)))) (q (q (q (w 0x2544543810701d2 0x276a074c345044e 0x14cc4ef41079742 0x6ec32e86591636) (w 0x7c64ab807512b2 0x8b4170c07912a5 0x26340dd865d0cb2 0x3a403a8959181e)) (q (w 0x254a116c957068a 0x5741798241065a 0x1734322835d06b2 0x9bc07482270cea) (w 0x1d44a88959045a 0x8b627e84e912ae 0x9bc03a8a0b12b1 0x33244cb424192ae))) (q (q (w 0x107c2f38d050ba6 0x1a41bc824103e2 0x1d432b822d0d82 0xf744ab8227068a) (w 0x13a44a881ab01d2 0x2d2c4c641f189fa 0x19fc26a41f183e2 0x1d44ac86550612)) (q (w 0x7944fd422d92ae 0x2d5a0f2c9570a42 0x1b840f283ff0cb2 0xc044c685810a7e) (w 0x540d9822d05c2 0x3a41a2826f03e2 0x7964ab807512b2 0x248c4ed89150a5d))))) (q (q (q (q (w 0x6d424341f183e6 0x6cc4c68d6113f6 0x256411085b10602 0xd140f8839f00ea) (w 0x8b64a881e512ae 0x1a458e84cf1319 0x1d411680151b26 0x255c07483ff03e2)) (q (w 0x1a2120c95103ca 0x546c989531b92 0x16741ae822d02ba 0x106c4ef83a90482) (w 0x1d44ac80e903e2 0x25444ab81e503e6 0x8b62a4895683e3 0x196429e89d30b59))) (q (q (w 0x16040f883450cba 0x39641f34241845a 0x255c4a885b1122a 0x160421c824103ca) (w 0x1102180c1f1045a 0x182c64481f3157a 0x90421c8301002a 0x19540f8822d0b02)) (q (w 0x26c11383450cb2 0xa6a0f8c95103ca 0x8b607482e1068a 0x39643268c791515) (w 0x9062d8895703e6 0x254c4ef8dc915b9 0x25744d8815d0316 0x41c5458c81170e)))) (q (q (q (w 0x8b412080150df2 0x7cc17081f10aae 0x89c03a895903ca 0x2554074895712a2) (w 0xc8c18f8bcc81d3 0x1a0c39841e592ae 0x161408341f18e4a 0x3a408f895504c6)) (q (w 0x2452083c9570cba 0x255c13185851a82 0x255432e80e9023e 0x89c5228ca6844f) (w 0x2a2c54d826306ba 0x47c4ab81070ac2 0x193c4aa865d01d2 0x158454589490542))) (q (q (w 0x3a408f8957020e 0x34aa113c9550cba 0x3a408f80751aea 0x98c11389570cba) (w 0x3a408f858512ae 0x255408385610cba 0x47c4aa89490e06 0x41e4ab865d01d2)) (q (w 0x52113c1430471 0x96c0f2422d8b76 0x1974074811f04c6 0x41a0f2c957020e) (w 0xed42534241942e 0x90409685510b72 0x195c32a828109ca 0x15a42ab809b0cb2)))))) (q (q (q (q (q (w 0x16a469581c5131a 0x7944aa858503a6 0x7cc32e80e9023e 0x4bc4a9409b820e) (w 0x255c083832503e2 0x7c438b895283e3 0x26c00a86c100d2 0x1614381835f02ba)) (q (w 0x47c03a895503e6 0x255c083865d01d2 0x1d44ac409b83ca 0x254426a809b12ae) (w 0x3a667480148137 0x362a083c09b0fe1 0x7c645881e58136 0x7ce42185751095))) (q (q (w 0x310a0c1c09b0305 0x26c57e424190fa 0x1b4c0b486ce8537 0x5f40b686f485c3) (w 0xf740eb416d85c2 0xb860b28b0482fb 0x5f43fe80471a01 0xef45e48d1e82fb)) (q (w 0x1ca4170874c8603 0x10ac51988450602 0xfe443083ff1122 0x20ac2c5881d0d1e) (w 0xb861de807d0006 0x21143e2833b1079 0xdb4415842b1466 0x100c421432d877a)))) (q (q (q (w 0xffc40e874d02ca 0xcb4406839507ee 0xef403e800306da 0xb8604d82e1023e) (w 0x18dc196c09b19ad 0x5f641e817d0f8a 0x1b4219dc09b0bdd 0x341c378433f8136)) (q (w 0xd1604d8bb88687 0x521bcc09b0d15 0x183c00a437b886a 0xf0e30680148733) (w 0x52142c2850029 0x16c42f843dd8b9e 0x6ce2d881b287cf 0x52201c5c90029))) (q (q (w 0x26c1a6441f8b82 0x10a604d84e0869b 0x18a221ac09b09b9 0x26c31544398136) (w 0x121e04d86248883 0x52216c42d0029 0x16c421e442f885e 0x10ee21d8014887b)) (q (w 0x52244c5c70029 0x26c2cb44a78b8a 0x135604d863c899f 0x5226ec09b09bd) (w 0x16c430b44df8c16 0x13962de801489c3 0xd22145c5b10515 0x26c47243498136))))) (q (q (q (q (w 0x13f62d8894489e3 0x5227fc5b1127d 0x1a8c00a450d9616 0x14962d88b8c8a43) (w 0x22ea297cba30029 0x29f400a45338136 0x14fe58b80148a73 0x2f0a2a4c8fd0029)) (q (w 0x16c45dd45518b62 0xaae15580148aa7 0x522aac7870029 0x16c44c245698bb6) (w 0x15ee2d88bd28adf 0x522cbc09b1645 0x26c0de459d9542 0x167e04d8c98837b))) (q (q (w 0x522d0c09b1619 0x342c00a45b598b2 0x16ee04d8b1e8b73 0x522decc330029) (w 0x231400a45c18d52 0x17162d889e08b87 0x522e3c5b11075 0xf3400a45c98d82)) (q (w 0xf6e1ed8014879b 0x522e5cd470029 0x256c00a450f8a1e 0x47604d811c8b9b) (w 0x296a2e7c09b1655 0x26c26445d38136 0x175604d88dc8993 0x2f6a2edc09b13fd)))) (q (q (q (w 0x26c71d45e78b62 0x17ae2d889988bd3 0x2ad22f7c09b147d 0x16c40a245f18136) (w 0x182e2d88aa8828b 0x3962306c5b11d19 0x16c443f460f8b62 0xae04d802a8c2f)) (q (w 0xec2312c6b70029 0x26c02e43b18b62 0x18a62d8888a80bb 0x5230cc5b10c31) (w 0x16c424140b98172 0x31e06380148907 0x2b8a315c09b1321 0x148c00a462d8b62))) (q (q (w 0x16562ca80148a47 0x5231ec5b11401 0x26c0b144eb89d6 0x190604d8a5482c7) (w 0x2222321c09b14a5 0x8c00a46458136 0x194e04d8a628047 0x2dea32ac09b0cf5)) (q (w 0x14d232bc5b10136 0x146c00a45358b62 0x196649a80148a37 0x522b1c5b10ac5) (w 0x150c00a41c18382 0x19762d886d68a87 0x1dda32fc09b112d 0x26c31d46618136))))))) (q (q (q (q (q (q (w 0x19e604d875c8c77 0xe7233dc8150029 0x130c00a439d8136 0x13604d804c8987) (w 0x273a33ec09b16f1 0x26c050467f8136 0x72e0e580148143 0x52341c5b116dd)) (q (w 0x187c00a468b94f6 0x87e04d821e8c3f 0x65234cca730029 0xa4a0cac5b10136) (w 0x2fe400a409b8136 0xa4e44d87c8802b 0x20722d8cb4d0fa9 0xccc20546958d2a))) (q (q (w 0x26fa205c1e50667 0x35940f246a3834e 0x97412b800a8d53 0x1ac61ff84dc84bb) (w 0x1ad63de85770f8d 0x33f235bc62d03c9 0x6c4328864f0abe 0x19bc2bc811e8d83)) (q (w 0x1b3615e81e48cdf 0x1b4639585a10e51 0x1b5e3e385a10f89 0x10d237ccd0103c9) (w 0x5943a747038956 0x267c0f2470f8e56 0x1c0e23f87028e5f 0x13523a9c4350f51)))) (q (q (q (w 0x8dc35444d58aae 0x14ca2abc62d155e 0x1d763cf865d0c5a 0x34da3b4c36b1d6d) (w 0x18b419f4775896a 0x1e1625584dc8eef 0xd6c3c3ce351845 0x1c6c37d86d9064a)) (q (w 0x5940b5816f0f42 0x57439d87a915ae 0x1cec0b287a88f1b 0x5ac3d4478f8e36) (w 0x5bc3d447998e76 0x292a36cc6d90e76 0x33ba1b8c37108aa 0x1e3c56b87a117ee))) (q (q (w 0x1f2e56b87a08f67 0x2ba3e9c0d119de 0x1f2a3d9c15d0f66 0x1e3c0ae814706ae) (w 0x2b5c1af87a08fb3 0x33ba051c0a302ba 0x2943e587e1863a 0x5743d5812b10be)) (q (w 0x28c05387d30f1e 0x28e3c7815d0f66 0x1e841ab8d051829 0x1e3c051809d15ae) (w 0x1f84237409d82ba 0x2963c7815d0162 0x25c1ab8d050719 0x2fc56b87a1014a))))) (q (q (q (q (w 0x2743c787ab0eb6 0x28c0ae81210042 0x40c2ab8232812f 0x25c004804f0096) (w 0x57409581210042 0x1f6405840978146 0x27604b809d02ba 0x25c04e87d30f1d)) (q (w 0x1e3c56b87a10f0e 0x1e3c60a87ca812f 0x1e3a01ac097006a 0x25c01b87ab1792) (w 0x45c6778356813b 0x28e3c7815d01a2 0x18c04f8c2306ad 0x1e84051809d02aa))) (q (q (w 0x57404b803515ae 0x1bea01ac6d90f1e 0x29b201ac0350f32 0x2edc342409782ba) (w 0x27e2ba87ae813b 0x34744eb83cb07ed 0x8ec20b8d8f0ee6 0x87a051c58b0106)) (q (w 0x19da052c7d51232 0x2e84109864d045a 0x6bc48a85611902 0xccc15480a4843f) (w 0x2d7c4dc40a58caa 0x357405b81b51b12 0x212c337875503ca 0x1a5c32680a50dde)))) (q (q (q (w 0x84c10a833302ee 0x9ac13482591a9e 0x69c0d682a9047e 0x12ac15e8561035e) (w 0x1d9455140a58982 0x16ba116c8050dde 0x2014116841b03f2 0x1a4412879b1086)) (q (w 0x16042c285830552 0x19fa0fcc5611742 0x175c5d8881f1192 0x342457b864d059a) (w 0xaf42b08323170e 0x2da116c2a900d2 0x246454081e51306 0x195212cc3330552))) (q (q (w 0x96426084ab008a 0x16040fc822d0d2e 0x2945d0856b0b0a 0x14fc15e82a900d2) (w 0x2960d789150ac2 0x348414c80c107b5 0x87c05283c306f6 0x29625e81af0552)) (q (w 0x7e633a84df08ad 0x87e1ed80c70945 0xaf403480b70815 0x87c276837b0552) (w 0xc8c22b856b1902 0x84c0fc82a917ca 0x7e62b080a50ca2 0x194419183330d99)))))) (q (q (q (q (q (w 0x2c4a10fc561014a 0x8b673288c9117a 0x87c5078b3915d9 0x5dc2ca8069045a) (w 0xffc5088b1b0166 0x7e42c08ba10082 0x194452383230426 0x14fc0d782a9014a)) (q (w 0x4b408d40418ac2 0x115c2b586a8814b 0x84c3078333057a 0x30c2059c0410b8a) (w 0x2f942928449014a 0x2e8418481af122a 0x2cc2c082130ac2 0x2a62052c0410b8a))) (q (q (w 0x1f343dc83a3140a 0x183c19982a9014a 0x1042e283290612 0x2966ab81e48083) (w 0x6426980371949 0x79200cc213034e 0x14b422040b38afa 0x87e33781e483f3)) (q (w 0x2fa2116c5911039 0x18c05842598ba2 0x594393426b84d6 0x2dd2194c81b0e96) (w 0x9cc58d8375006e 0x1ac1e5c4b90667 0xf3c54e440b8012 0x106e139836b0abe)))) (q (q (q (w 0x106c194840b02bd 0x1e34020815d0e6e 0x102e2608a0500ea 0x102c3a383cb02e9) (w 0x104194841b00d6 0x281439b80750f1a 0xf2e0ae80090982 0x102e449802f0255)) (q (w 0x115e17882f30015 0xd5c095831f0271 0x115420586ab08ae 0xdc48f4139889a) (w 0x4e458d83750666 0xca41e5874702ea 0x57439b841b04e6 0x281403a878d0082))) (q (q (w 0x113622b835e8273 0x115647881650d7d 0xccc71980211909 0x11340358455005e) (w 0x1e34020813902be 0xca403a82730836 0xf2c0ae8a050e6e 0x23c40b7800e80d7)) (q (w 0x1ae260806a8273 0x1d32194c4c10651 0xcce0da81bb1756 0x22ca1e5c9af1885) (w 0x5d43a3441b8742 0x11564fd8526889b 0x11be31a86030099 0xa6406380c10b99))))) (q (q (q (q (w 0x1eac063c3c30ad2 0x12f601a81568973 0x36c25e80e91279 0xf0c274838f08fa) (w 0x1cec251812d0972 0x2fbc3c044bd86f6 0xf9428b806d19f2 0xedc3d283930a36)) (q (w 0xe8411b844f06ea 0x11f434583dd06ee 0x1d6c05f80c50e76 0x128c1da8053097a) (w 0xdec1e187ab0b2a 0xd43a942378972 0x8de11b84ab08fe 0x8dc2a48a1b0b91))) (q (q (w 0x37c72642378972 0x15c43e440df8bfe 0xd456787a48727 0xed62ec84388743) (w 0x124a1d0c9170741 0x356090812901aa 0x1f0437181bd0e49 0xc409043e58faa)) (q (w 0x283c2408aec8063 0x113e2b681e48243 0x1f92249c5891605 0x20ba25cc319147a) (w 0x18bc41744bd8ada 0x240a269c77f0cc2 0x15f459a43298652 0x6bc6bf86751a02)))) (q (q (q (w 0x10d228bc1b10356 0x6ac0d883c30ab2 0xcfa28dc81b035e 0x19543b345258bea) (w 0x149428b86111072 0x6ac0d883290a36 0x240c255881b035e 0x6bc0d8832b0f86)) (q (w 0x240c27c84fb0c9a 0x35fc2ba882e8653 0x145e0d881ab035e 0x6bc0d5832909a5) (w 0x12f441843298362 0x6c42ac8b12897b 0x169c1ff81ab035e 0x13e427b8675097a))) (q (q (w 0xca2269c81b1072 0x184426945178a2e 0x20ba269c3290a2e 0x19d46a082630cde) (w 0xca426984bd01ce 0x6c403a8c468653 0x24cc19481af0356 0x173c08f43298652)) (q (w 0x145e45f882a89a7 0x79228dc3291295 0x2b143d545258bee 0x5ec3b74527917e) (w 0x14fe6bf85ff02f7 0x37e22acc2c7002d 0xca40d8865913ca 0x9946d786e48abf)))))))) (q (q (q (q (q (q (q (w 0x31542c28d41047e 0x6bc0d5877f1036 0x1fea2b4c7c30362 0x15fc2d38d4104ea) (w 0x13dc0d781ab0ad6 0x24cc2b4811f09f2 0x31540738a9284eb 0x6c40d781ab0efe)) (q (w 0x16464e3865889f3 0x1f0c6a0823f09f1 0x6ac0d7853e89f3 0xc3c19485910362) (w 0x6bc0d881ab18aa 0x20bc499811f0f86 0x15a413a84f90b02 0x6bc0d881ab0efe))) (q (q (w 0x248c195890284eb 0x9d4194c1af0362 0xcae07c868284eb 0x180c2ff85170f55) (w 0x9d425e817a89f3 0x13dc27a84f882f7 0x18142e0880a897b 0x6ac27d84f51afe)) (q (w 0x5ec25e81af0362 0x5ec27b84f50a4e 0x47c073837c82f7 0x1f0c194877f02f6) (w 0x6bc0d881ab18aa 0x39e13a88311266 0x1d43e1833f0abd 0x157a0bdc51b01ce)))) (q (q (q (w 0x1d43d5817b0c06 0xafc47840e781ce 0x6ae5f4807d02f7 0x91c3a783f10e79) (w 0x6be03a873f0da6 0x6bc0d8c66f0e9d 0x19c45db811f00da 0x34ec0f241af8186)) (q (w 0x8645db802d04eb 0x1d544948a2a8653 0x9dc2a243f18e8a 0x30c338896f0a32) (w 0xca607383290b0e 0x30c19482c701f9 0x12f601683448653 0x2edc0f283290361))) (q (q (w 0x10ac194c929005a 0x8c41dc803e89eb 0xef4355423181ce 0xca406184690cca) (w 0x6bc51d802a8773 0xee427a82310e8e 0x30c23486650d56 0xfda0d7c32908e2)) (q (w 0x6bc27bc07d1122 0x11c435584f50772 0x30c19484690cca 0x1fa468341af81ce) (w 0x209c40f88210faa 0x11242238b450056 0xffc4488411023e 0x253c1fb8a3b1106))))) (q (q (q (q (w 0x39c3328075176e 0x1d8451186f68653 0x2edc194806d00fa 0x199403a80c301b6) (w 0x2d8a194c0f508d2 0x9ec11a43b9976e 0x1e740cc81a10452 0x1d4061858b010a)) (q (w 0x2dda0ccc4690cca 0xfc0cc811f17d2 0xca403a80db176e 0x666073806d035e) (w 0x56c0ae814d02ed 0x36c5db804b0086 0x1b40d7832900ea 0x6660cc84470896))) (q (q (w 0x6643b0816d10f5 0x1d406180db00da 0xca407a84690cca 0x287c0074199835e) (w 0x1bba007c0750ec2 0xd3450f86cf05ca 0x6bc06d8bb702da 0x5b603a885d01ea)) (q (w 0x47c0b6813f0dfd 0xca40cc894f1106 0x6bc03a80db176e 0xef4007413f81ea) (w 0x2edc2c5811f001f 0x1994007813e82db 0x36c06181af08d2 0x3c5cf811e801f)))) (q (q (q (w 0x199409f816d176e 0x36c06181af08d2 0x13c43d8760801f 0x36c5f4800f00da) (w 0x19940d780750186 0x132007c13f08d2 0x47c2168b210bfe 0xfec3538891082e)) (q (w 0x1144357802d176e 0x39c06184690cca 0x47c44c8b2082db 0x2d940b6858b0b06) (w 0x2edc3b086f702d2 0x6bc03a80c301b6 0x3c07a84690cca 0x3e09f83bd059a))) (q (q (w 0x3c70183bd027d 0x30c234866508e6 0xb1c052811e801f 0x30c5db80fd1156) (w 0x2ca052c00f005a 0x181401680b3976e 0x2d8c35340fd8d5e 0x3f408f413f976e)) (q (w 0x29407888f9027e 0x6bc06180db176e 0x2942b5832c814b 0x296007802d176e) (w 0x6cc548842f06e9 0x161c29589f3177e 0x67407ec0e70042 0x2942c386130a56)))))) (q (q (q (q (q (w 0x23c2052c79d0186 0x2940b8863f01e2 0x6bc03a80c303c2 0x10540ff40a5801e) (w 0x4dc0d58be907ee 0xc03a83bd038e 0x14c0a6413f81ce 0x2d8c1fe414d8092)) (q (w 0x1f6c4bc86de82d3 0x18142c3889102db 0x12c0f283fd07ee 0x39c5db8879023e) (w 0xffc26e83e48333 0x21740b6858712c2 0xfc5db8879023e 0x39c27b416d81ce))) (q (q (w 0x794302816c83c3 0x2edc0cc84a50956 0x5a20b6c3bd03c2 0x16c20ccc0db176e) (w 0x1d40cc85870056 0x2edc43c811f0006 0x5b409b84a50982 0x1d4217803f133e)) (q (w 0x5cc0d7813f005a 0xef443c800f0186 0x5a20b6c0e7014a 0x5b430083450ad6) (w 0x4fc01680db176e 0x2940b983bd035e 0xcb2007c00f0186 0x2edc1dc827f0b0e)))) (q (q (q (w 0x39c24c83bd005a 0x2943338462814b 0x2960b98377084e 0xe7c1d2828f17d1) (w 0x2940ae81c70c46 0x55a052c0e700ea 0x12940968137140a 0xef403a8bb7014a)) (q (w 0x3c23881af01b6 0x4fe47f815a814b 0x118a0b4c9dd1481 0x68c47081a11596) (w 0x2941bb8427034a 0x30c00784710052 0x1aa4217400f81b6 0x5b6660872e814b))) (q (q (w 0x6666b287a70689 0x23fa0d0caab0e9d 0x68e0ad80710686 0x1bc20d7ccbb03c9) (w 0x18cc4234229868e 0x68c3d786e9107a 0x340408f885d035e 0xb0c0f241a397d2)) (q (w 0x2edc33b848904f7 0x1f52163cd010f4e 0x284416342e5958e 0x30c08189f3085e) (w 0x1ee2163c0e7001e 0x134a194c4b90632 0x10f427089a9195a 0x27cc0348bb7058e))))) (q (q (q (q (w 0xb1e00780c30206 0xcb64258a2b103d 0x1a421380db058e 0x292163c00f0f4e) (w 0xb1c20b88911a02 0x40c4f98bb70f4e 0xb1e073800f0186 0x2edc20b816d1989)) (q (w 0x87a0b6cd650bea 0xcb40b6842516aa 0xea42fa8069176e 0x3f44fd84df1aca) (w 0x36c4f98bbf058e 0x840148027084e 0x9e00780c30206 0x2fa407ec9cb04f5))) (q (q (w 0x1e9c061856b176e 0x57400780270b0e 0x2edc052889082db 0x368210fc0e7014b) (w 0x112c163c12b0816 0xb1a196c0e7088a 0x109c06d8be301ce 0x23c00d815d00d2)) (q (w 0x49a163c0c30206 0x344086800703de 0x8541968375058e 0x2a405783b70ace) (w 0x5740b6821f07ee 0xa400d8003011e 0x15ac06181030042 0x161c3d3858b0b06)))) (q (q (q (w 0x6e073800f004e 0xb0c2538b45165d 0x125c1db81e51aca 0x2edc2c1856b07ee) (w 0xa405285870f4e 0x15ac06181030042 0x3c01385870f4e 0xb0c1a240a581ce)) (q (w 0x5b210ac4a702db 0x4f40d1864f09da 0x2edc24c8d17030e 0x13040d1413d8f4e) (w 0xa2413d416d830e 0x644263821f802a 0x7fc252836b02da 0xfa44d4843d027a))) (q (q (w 0x162c2c1856b07fe 0x39c2c387a7176e 0xa342068746827b 0x5b63a786d30ea2) (w 0x1ba420686530de1 0x6ec57c427b881a 0xa363d786e9107a 0xa3453082290f6d)) (q (w 0x5b4164813f04f6 0xdd4093852d043e 0x1e9c5db811f085e 0x2edc0c886a901ce) (w 0xfc43a341278f4e 0x18bc378416d884e 0x68c09f840d051a 0x79416184a7168a))))))) (q (q (q (q (q (q (w 0x4fe5db811f0592 0x49c0c3816d0d52 0x4f41fb8497076e 0xa404780db0222) (w 0x15ac06181030042 0x1e9c5db858b0b06 0x6c00780270b0e 0x125c09f408f814a)) (q (w 0x160c2c585870ad6 0x129c3c28b448223 0xffc0d181e50586 0x1e9c2b5811107ee) (w 0x162c08f85870592 0x192a088c583176e 0xf441e781a3042a 0x4441db83f707fe))) (q (q (w 0x162c2b58bb70332 0x3f42c387a70b06 0x161c3d38bb70ad6 0x7944f582c281fb) (w 0x3f439d874d0376 0x1e9c00d80a5011e 0x15ac2c58587023e 0xa406d8bb7004e)) (q (w 0x3c06181030042 0x8635883f48037 0x1bf2013c1390d55 0x1be2014c73d02d6) (w 0x2edc3ce88d71c9a 0xdec0d98d65001e 0x6c238842b007e 0x37c0f2408f81ce)))) (q (q (q (w 0xfc0478879133e 0x11c4239800f176e 0xdec0d98d650856 0x1be2047c0e70036) (w 0x37e6b280a5976e 0xef43ce88d71c9a 0xdec00781b3011e 0x4e45b140fd8036)) (q (w 0x160c50889f307f6 0x30c06d8bb701fa 0x23c1de842b08e2 0x79207ec0e70036) (w 0x2edc5c081119102 0x3f437c8e4d1aca 0xdd46b280c3176e 0x235c726842b076e))) (q (q (w 0x6cc04783bd0f3a 0x39c00d837b001e 0x1e7446b8e4d04ea 0x35940d9808f077a) (w 0x6c0078bb706f6 0x5740a68a048037 0x52c0858aa4811f 0x1f942cb871281fb)) (q (w 0x26d43ee41278f6e 0x38744e2862f15d2 0x4f65a487a68273 0xa2209fc29b00d1) (w 0x5361618b2f0ed6 0x3f20b6c5d30e7d 0x123c44740fd830e 0x12a20ccc0e708da))))) (q (q (q (q (w 0x68e00d83bd026e 0x21d403081871315 0x40c086813701ce 0x43603a800301f6) (w 0x3ec089818703d9 0x16da0ddc0750006 0x85655281ed81ce 0xc07d81130376)) (q (w 0x17c22b411380ea 0x3ec0c381130256 0x39c08680750006 0x44e0c38a7480bf) (w 0x1292024c04901f9 0x19a41d940fd8292 0x3f40a88bc90842 0x7bc35681090092))) (q (q (w 0x42c1ab80d10016 0x40c08980e7030e 0x17c085810d0346 0x12603a800301f6) (w 0x47c6ff807503e1 0xe142a040fd976e 0x3f621081ed01fa 0xdd41dd820300ad)) (q (w 0xc8404682c301fa 0x34c0a389af01ce 0x40c0d1810d0212 0xc07d818703da) (w 0x12403a8bfb00be 0x42c02481ed0276 0x1d400180fb00be 0xbcc4734049826e)))) (q (q (q (w 0x115a046c18700bf 0x12404682150eb2 0x1d400180fb030e 0xbac56a404981ce) (w 0x242046c0e70b0a 0xdd2048c36b04d2 0x39c44640fb81ce 0x426073887481fb)) (q (w 0x2452085c0e71499 0x39c452410d81ce 0x36073800c8277 0x1a005c0e70015) (w 0x39c42f400781ce 0x5260738bc8828f 0x7520d1c0e70989 0x39c23241bb81ce))) (q (q (w 0x7be07381fe83ab 0x16720f8c0e704fd 0x39c51941ff81ce 0x87e0738c30842b) (w 0x309a0dbc0e7036d 0x39c508422981ce 0x9ee0738ad484eb 0x173213fc0e70b85)) (q (w 0x39c600428d81ce 0xfe073803e858f 0x2e2196c0e713e1 0x39c38340b981ce) (w 0x80607382008687 0x8221a3c0e71635 0x39c1e4420981ce 0xee60738d4e86eb)))))) (q (q (q (q (q (w 0x22421e4c0e71495 0x39c4f143e581ce 0xc46073831087d3 0x188a1f8c0e71125) (w 0x39c43b43fd81ce 0xbfe07382fe8817 0xc021c6c0e70719 0x39c12e430181ce)) (q (w 0xdc6073837084bb 0x115a206c0e709b5 0x39c063441181ce 0x39e068814a818f) (w 0x15b420ac8c903c9 0xad63e082b5103e 0x108646485330f81 0x1f02212c44f1041))) (q (q (w 0x2b940f2442d918e 0x1ea450c8678887b 0x286420a444b80ea 0x207c410856d0f52) (w 0x16d2227c0751286 0x4bc181827d0502 0x264c04688190e4a 0x1d1c03a87a905ee)) (q (w 0x249431c87c10612 0x19ac2d485ab0442 0x35bc10688c9042e 0x29b42c2835f18be) (w 0x113e227826306ba 0x250c3d48a190879 0x15d420a443d80ea 0x1ea450c881f103a)))) (q (q (q (w 0x1c92228c0751286 0xcc444a87c10286 0x1614227815d0e8e 0x161411341439292) (w 0x89c0fb8304844f 0x1f0418e8725025e 0x1d1c40f83c11ade 0xc24131844f02ba)) (q (w 0x89e0a184511292 0x35bc60781c51a55 0x11440a18227063e 0x50e13185851292) (w 0xd04097833d0e49 0x2a6c150870501c2 0x1d1c3e08c5f1ade 0x50c1a8858502ba))) (q (q (w 0x1d43d48041089e 0x19142ec80c6844f 0x6d4288845b00d2 0x35bc479852d1536) (w 0x1d43d48a1918b6 0x113c1a882cd104a 0x98c11386a3104e 0x1722150c5850286)) (q (w 0x382c034433d8236 0xc5409787a9067a 0xa844d882eb0e4a 0x1d1c11388270f82) (w 0x1d42c2844f02ba 0x8442a342a18286 0x317c1138993102e 0x50c131858500ea))))) (q (q (q (q (w 0x286409f41438542 0x20842b680750f52 0x4fe0a188c9103e 0xadc4648425103d) (w 0x50c03a87a91432 0x29fc20a413f827e 0x15b409f858900ea 0x1ea450c81431042)) (q (w 0xa6209fc81f00ea 0x2fdc1e5414389d2 0x792108c18705d6 0x8ac18b81df0a9a) (w 0x13cc2ad83690d86 0xe7422184cf0b3e 0x77e53784dd0496 0xd8c684866f0bc1))) (q (q (w 0x89e3dd8ab706ce 0xd941b38a2f01d1 0x6c5b8422b857a 0x2adc11540ff81fe) (w 0x232115c2270f76 0x23613182ef17ee 0x92e0a48135029d 0x42a115c22b0fd9)) (q (w 0x2adc0f2410b97ce 0x1fb42ba8607176e 0x8ae11582a18fd6 0x1fbc1b3836110c5) (w 0xbbe11387ec856f 0xbbc150858905b9 0x7942b687ec8543 0xa8450c822b0fde)))) (q (q (q (w 0x1fac46f87e68457 0xbbc11586070c12 0xa8618684f08457 0xada18ac0e905dd) (w 0x1e8c1cc87f3195a 0x89c18a87eb0456 0x15d43f642278fda 0xc561868d9e856f)) (q (w 0x23d215bc2b70fd5 0x89a18bc0ff028e 0x1d415b89330a4a 0xade3f9822b0f46) (w 0x8ac3d18a6505dd 0x89e1138d65056e 0x31c2115c42b01f5 0x85459740f781ee))) (q (q (w 0x3141c7819b00a6 0xdec1468a8508fa 0x1cba029c3c30586 0x2edc32142b78442) (w 0xcf645c834485df 0x1d521a0c1d70689 0x35546d643519672 0xabe5db82ae86c3)) (q (w 0x34020fcc47f03f1 0x20421b1c93918e2 0x39d418243658e2e 0xa4c3e4812d108e) (w 0x47e5db811f026a 0x1f7c16282cd02c5 0x31405f839900ea 0x4d439687c90ea2))))))))) (q (q (q (q (q (q (q (q (w 0x2edc39c81e4858b 0x20fc16285ff1a02 0x25f439c86f8858b 0x50a182cbb7058a) (w 0x1d440968365018a 0xb1618282c50f62 0x1cb43a881651041 0xb1609a82c5060b)) (q (w 0xd8c4898e011021 0x31405f812d133e 0x7941b3c2c50ea2 0x3141618135060a) (w 0xda603a8ea3176e 0x244c1618ea30689 0x31405f8369023e 0x4d41828367058a))) (q (q (w 0x10dc59081b6817f 0x2b0c05c411f9022 0x6de05f85bf12fa 0x180c300811f0f61) (w 0x47e0db80bf0012 0x2421d8b3f1575 0x47c0db85f5017e 0x21444718820823f)) (q (w 0x5ac41041b788fe 0xaac55d42c58ea2 0x175c22980fb036e 0x3bc060870d07ba) (w 0x47c00483c3051a 0x10ec05f84a314b2 0xbcc71a8e3e8183 0x33c0c4812b05e2)))) (q (q (q (w 0x18c104412b806e 0xbcc08a88b51c7e 0xd7a08ac18905e2 0x4ac08a8bf7116a) (w 0x4560c480cf006e 0x4ae25582c50ca9 0x454375816f0991 0x12ac0a4812b0e1a)) (q (w 0x214421d80bf0946 0x30441088110ea2 0x1cb41828aac822b 0x3ac3e48115036f) (w 0x30606088110ea2 0xa4c187841d10a5 0x3043ef8171129a 0x10ec05f87511042))) (q (q (w 0x3065db88510f92 0x195208ac65510a1 0x3043d842098956 0x208443984348183) (w 0x2fc05c84a30956 0x1f7c434843b0182 0x195a05cc0c100ea 0x8741a240c1976e)) (q (w 0x2e408f88010e72 0x47c1b181e4843b 0x1ce4002800903f6 0x1be2149cbb70172) (w 0x2edc05c8739023e 0x1c340c383c88557 0x204441088510256 0x6de0db87508257))))) (q (q (q (q (w 0x20843ef81710229 0x29643e481b70256 0x1d4407584a30956 0xa544088ef50f62) (w 0x2ec1558ef50516 0x874002800903f6 0xa4c05c80c9017e 0x2ee5db872e800b)) (q (w 0x2044528816f1041 0x4563758751086e 0x162c041840b1a01 0x7c208ac431022a) (w 0x6d422a412b892e 0xe041fd82b30752 0x4ac25283b701f6 0x45403681b31a02))) (q (q (w 0x162c21880b9023e 0x204405f875101d6 0x20fa08acbb7086e 0x2e44238ef50b42) (w 0x22a40f2412b976e 0x228439641b7976e 0x244c0db884683cb 0x30c064811f005a)) (q (w 0xa0408a83448187 0x2e408f87c90e72 0x1cba061c0c30f62 0x30c064811f0586) (w 0x47c39740c3976e 0x3265db80b91aca 0x36c3e483e114bd 0xb5427141158172)))) (q (q (q (w 0x45406580cf0e1a 0x1d443e480b90fbe 0x45605f80c3000a 0x3843e48a5f0171) (w 0x1406580cf0e1a 0x6de3a880bf0186 0x6dc145c2db10a1 0x2fc06580cf0e1a)) (q (w 0x1c32002c0050186 0x26bc1c640bf8516 0xb3405f8187154a 0x36c52f81150192) (w 0x163e480b9000a 0x3594052828306c9 0x141828c0b0366 0x1605c811f0ea2))) (q (q (w 0x16002812b0f61 0x87205cc3df0851 0x2edc4a640bf800a 0x3264ca81928187) (w 0x19f2065cbb70535 0x2edc0ab4115976e 0x4ae5db834c823f 0x56a0abcbb71481)) (q (w 0x2edc0ac415b976e 0x64e5db834882b3 0xaca0dbcbb70559 0x2edc54c421d976e) (w 0xa4e5db8afa8517 0x1a4a14acbb71651 0x89c25b429b844e 0xab611386a08557)))))) (q (q (q (q (q (w 0x2c1a000c2270001 0x2edc15842b3844e 0xb165db85ba8563 0x12c216acbb713d1) (w 0x2edc51c4349844e 0xd8e11384ac869b 0x1e421b2cbb715a1 0x2edc2f84367844e)) (q (w 0xe365db868086d3 0x1a1a1cecbb70d19 0x2edc32943cb976e 0xde65db837887bf) (w 0x19fa026cbb70099 0x2edc0f343e1976e 0x1be113806e83cf 0x60a1d6cbb70759))) (q (q (w 0x2edc0be4183976e 0xb065db82c082fb 0x652170cbb705c1 0x2edc3684195976e) (w 0x10965db86b6882b 0x1aa2088cbb70221 0x2edc2694443976e 0x6be5db81ae889f)) (q (w 0x1b5a083cbb7020d 0x2edc0d04451976e 0x5a65db81688343 0x77a22acbb708dd) (w 0x42a0efc227176e 0x2edc15b410b976e 0xade54b8d08844f 0xd1222bc9390689)))) (q (q (q (w 0x9f4157445b8ad6 0x11a6096811e88cb 0x59a236c5070fbd 0xf0c30f416780ea) (w 0x54e308815288df 0x1132024c0090091 0x185406c415f82be 0x2460d3809081b3)) (q (w 0x3982226c5830939 0x160c1a544718bf2 0x4461c181108697 0xd12244c5770689) (w 0x2acc4cf85870b7e 0x1d441e586eb07ca 0x9dc684812d005a 0x186c0de86e6892f))) (q (q (w 0x1f143ed872902fa 0x9dc684813700ea 0x12763448d0882fb 0x127418486510631) (w 0x1f5403881de8633 0xc6436e87dd0e7e 0xfe4188840b07fe 0xef4302817d0b0e)) (q (w 0x15cc24c804b02e6 0x4dc03a8a05092e 0xdec13b8d09085e 0x281424b8573068a) (w 0x3424217813700ea 0x1c6016837b04ee 0x1c42c1827507f1 0x1c621783bd0096))))) (q (q (q (q (w 0x24a456087f5124d 0x91c0de417d9db6 0x19bc3e3872b0dd2 0x5f6684817d068a) (w 0x1ee40b0c1610e3d 0x28140be86dd0e7e 0xb403a838107fa 0x10bc01f80470466)) (q (w 0x7c40428d090952 0x1c7a0bec3bd0b06 0x1ca20efc7b91142 0xd12059c65b0166) (w 0x22843e2857d0c0a 0xd12059c1730166 0x281405981b10432 0x13043ca40b39a12))) (q (q (w 0x2140be8b410166 0x9d401f81f100da 0xb403a80030b06 0x1294254842f0466) (w 0x2ccc1a2417d877a 0xef41198173005a 0x5f403a87df02ce 0x6ac1f28e408433)) (q (w 0x28141fe88b70c7e 0x91e004800302ba 0x1774055820b0405 0x78402c83a500ae) (w 0x80e1de807d07ca 0x162c6848ae10689 0xb40f8856b0b0e 0x864123817d0466)))) (q (q (q (w 0x10bc25284c100ea 0x82105c3bd0952 0xd1457085870702 0x34244cf84d1005a) (w 0x80c105808513ba 0x5f425582330982 0x12a42178219048e 0x8603a83bd094a)) (q (w 0xc3444c86f30e61 0x6d45e385e91136 0x51c1d58a9101ae 0x161c1c083f5133e) (w 0x21468480b313ba 0xb403a800900da 0x26cc02b40b38732 0xa141df88cf1442))) (q (q (w 0x161c2c58a6709da 0xe6403a800303e2 0x5f41de84a9001e 0x1f40c880b280af) (w 0xdac01084c700ae 0x91c0be800f0466 0x1294254842f0432 0x5a2007c075077a)) (q (w 0x161c1ca402180fa 0xca401081f107ee 0x9fc0f783fd069e 0x5f41198003001e) (w 0x12a42178219048e 0x18ea007c075077a 0x207c3e0881d0bf2 0x162c684802b104a))))))) (q (q (q (q (q (q (w 0xc43085830b0e 0x3c025802d077a 0xc0c12287c88043 0x160c294827d00af) (w 0xb41e78ab309d2 0x2bfc255812d0732 0x8410a83290012 0x4dc03a8071077a)) (q (w 0x13a429c40b3801e 0x841cc80b301f6 0x1c4004813715fe 0xb402b40b3801e) (w 0x85419484ab025a 0x114c1ee827d00ea 0x161c1fc83cf01f6 0x841de804b0166))) (q (q (w 0xe64004813715fe 0x1ba202bc00f00e2 0x1f020b4c74f0796 0x17ec0b4863b1672) (w 0x9f402b804708ce 0xf3c07d845307ba 0xfe4684817307fe 0x2cc2c3896f1476)) (q (w 0x2bfc5028021042a 0x14409b804b00e2 0x241cc800f025a 0x3e0168075077a) (w 0xd12010c5f70f99 0xfe202bc02d0cde 0x21445f8c510b4a 0x15a038c583039a)))) (q (q (q (w 0x6cc03887c70042 0x15a010c3bd001e 0x1d3a02bc3bd00e2 0x21343ee830f0baa) (w 0x1c4684807500ae 0x841de800f0366 0x1bc41ef86e88043 0x1c468480470042)) (q (w 0x861de800f0366 0x3fc11884450375 0x8202bc5830712 0x8600780570bce) (w 0x2146848d570979 0xc22c86010d1e 0x1c62c1800f077a 0x3424059cd570689))) (q (q (w 0x4bc0854169810a 0xa4462884a109de 0x342434a8a79047e 0x34642848d570866) (w 0x10ac1808177068a 0xb403a83f904ea 0x40430a8583008e 0xef4010807102e6)) (q (w 0x42e010802d02d2 0x9d41d880610bb9 0xc0400d842b01f6 0x40430a800f0006) (w 0x16646844061877a 0xfe43a6899b010a 0x2afc40e4101877a 0x184394810107fe))))) (q (q (q (q (w 0x17fc3ed86e7108a 0x1d403881730216 0x842c18047001e 0x1b8c1e587468043) (w 0x1cfc278873c80c3 0x13c436d407180ea 0x2174038812d0796 0x58436e410180ea)) (q (w 0x217403881010f72 0x1c603a83290042 0x17fc37385df1089 0x185c22883451586) (w 0x1c4684896f1a02 0x1d4010800f005a 0xb82038c04b00a2 0x340420a83450bfe))) (q (q (w 0x21bc4b7886101f6 0x3c01683bd0b16 0x12c028812d0042 0x28ec5538ac28203) (w 0xef430085ff02e6 0x3c01680bb0096 0x1c40808d090042 0x4060b38dba80e3)) (q (w 0x17fc27e8a3b0fb5 0x1f7c3dc87e50202 0x8400783bd00e2 0x1d4502804b00ea) (w 0x1d4465182a680e3 0x6f439841018e7e 0xa9c2fb8ea70f9a 0x3c016807503be)))) (q (q (q (w 0x1cb40de86ea8217 0x40408587df0f92 0x1f40428d0910ba 0x84007802d00da) (w 0x7c2080c075038e 0x3040b9410b8b16 0xb41de8a3b0183 0x404010899f001e)) (q (w 0xef4004856282c3 0x5a600d856e82cf 0xef400480030952 0x5f630a8177801e) (w 0x1c4007816102ce 0xef403881010216 0xef4042810a80e3 0x5f2080c071026e))) (q (q (w 0x17ac1a2410b826e 0x3c01688650216 0x4dc0b3800e8217 0x6cc141416180e2) (w 0x1c4080810b02c2 0x5da010c021001e 0x158c2528615062e 0x1c600783bd0012)) (q (w 0xdfc24d83a708e9 0x127a080c499021a 0x185451d810102d2 0x3c1de80090006) (w 0x406038804b0042 0x42e00480030add 0x18406a8cc70851 0x11c502803b0322)))))) (q (q (q (q (q (w 0x6a414e8b450daa 0xc325864f01da 0x4dc0968d0900ea 0x11241b681730a6a) (w 0x6c08585870aa6 0x3c0808021093e 0x2acc1ff8071077a 0x1c4007810b0b0e)) (q (w 0xee1de849f0036 0x18633a86131759 0xec086845b10c1 0x4040b9860100c2) (w 0xb41de80710096 0xd12007c021001e 0x236c13b4021828a 0x3c042858b03e2))) (q (q (w 0x69c0ec400f877a 0xc0288bd48077 0x3c04283bd1476 0x2141de858b03e2) (w 0x147c0dc81f080c3 0x214030868f10f2 0x251c2c583bd0006 0x1c6075833880c3)) (q (w 0x1761608cc700b9 0x111c5a783a501ae 0x1a425284c10952 0x3567268344810b) (w 0x161c09e856b0885 0xef4254800f03e2 0x2d3c0a383f681db 0x342416487468203)))) (q (q (q (w 0x42c32a826c8217 0x184076837b00d2 0x161c25284ab0b06 0xef4254800f03e2) (w 0x586319881c8217 0x13040b3cb2f0689 0x15ac252810b0e6e 0x3c0f88587027a)) (q (w 0xfba085c3bd0952 0xe941b583e5051e 0x161c1198003072a 0x12a421781e103e2) (w 0x4f61de810b01da 0x8fc1a28139024d 0x1640c481850156 0x131c0ae80691be6))) (q (q (w 0x11c4cf8d09027a 0xf94252800f00c2 0xc1ca83a506d6 0x7840f885870466) (w 0x42c07684a9085e 0x245c57940ab877a 0x118c07587a10f52 0x270c1ea830902da)) (q (w 0x109c2538987037e 0x49e1bb80691be6 0x63c09380b70689 0x17205bc0691be6) (w 0x10bc04280b70316 0xe5403484ab0952 0x17625284c10466 0x1740ae80d702bd))))) (q (q (q (q (w 0xe541d280ab0982 0x6c217810103c2 0x7c425484a50b0e 0x11c4cf80ed0466) (w 0xef400480030216 0x6e0308d09001e 0x208437181610e8d 0x90c3048d0908ba)) (q (w 0x17413485ac80bb 0x6ac3b681290822 0x1a401a815d00c2 0x2d041bb800f0206) (w 0xe941f983ed169e 0xc1ca8009084e 0xef4254801b00fa 0x32ec0b78ae480bb))) (q (q (w 0x182408a808595d6 0x9c4007803500d2 0xfc00480030356 0x1f43b687371c42) (w 0xef40ae801b0086 0x2a9202ec06100ba 0xe40f6814b022e 0x5442b180228073)) (q (w 0xe9c09484110642 0xff41c083f50072 0x161c0d5876d0e6e 0x24001810300ba) (w 0x1f4030800f077a 0x8e0ae801b0086 0x3c00181b31301 0x34246b280b300c2)))) (q (q (q (w 0x8c119860300c2 0x8e0078035077a 0xc5c7268d570885 0x34241de8233094a) (w 0x6c201cc00f00c2 0x184083866f1bc2 0x1a4011801b00da 0x399a021c039001e)) (q (w 0x34240218e730636 0x8c00d807d00c2 0x6e007803900d2 0xf6c24c814d0689) (w 0x110c0638bad0cea 0x13a400d800f0012 0x8e0308d091aae 0xe672680c70f4d))) (q (q (w 0x8e00784e90046 0x1cf4021ce670a65 0x1c740b287c080bb 0x11c39b407d8676) (w 0x1f2023c01b026e 0x11c18285731aca 0xd40308d09026e 0xf7203ec00f0036)) (q (w 0xfac2298371119a 0x1cdc0af840b085e 0x24242c381370012 0xc007804b1476) (w 0x137c00d83bd02ba 0x18641a240098046 0xc142b9800900fa 0x342401a8609008e)))))))) (q (q (q (q (q (q (w 0x28ec034813700c2 0x6c02583bd0046 0x6c40214009801e 0x184007890b0e7a) (w 0x6c02580231476 0x9d405d4043877a 0x8c2c383f900c2 0x11e00d804b077a)) (q (w 0x18ec3d78e0b0e55 0x1f0459687ce80fb 0xfac255807d0f2e 0x3424023842f042a) (w 0x161c430813700c2 0x3c0258a3b00d2 0x6c1de80430012 0x28ec45740478046))) (q (q (w 0x6c1de800f0096 0x1c5c739407d8046 0x1a4096807d008e 0xef4011800f1476) (w 0x10c004801b0096 0x1e7c3378532808f 0x4b403087170f5e 0x1a430080430012)) (q (w 0x12c1de80231476 0x6c0238d65001e 0x3e6ab8d088013 0x1a7a00dc37b0945) (w 0x25fc3f24023805e 0x5ac3898c8302e2 0x1d5c413816f0de2 0x13a420186bc8087)))) (q (q (q (w 0x12e1b48858808f 0xa52030c0791a11 0x1b40ac407d825a 0x2ce45583448157) (w 0xd1205bc23f0255 0x21a43ef40d79426 0x406536827a81db 0x15ac11d808312e9)) (q (w 0x714474410384c2 0x42e49689731856 0x73c0e2803d0201 0x15ac0858083020a) (w 0x57c0818d3b04c2 0x4140ae863f0eda 0xf60b581b102d6 0x1d645fb805f0481))) (q (q (w 0x1d42080c76d02ba 0x3b1a081c6eb02de 0x5bc5fb890d135e 0x15cc684876d02ba) (w 0x342410881010206 0x1db408081030ae6 0x1fc03d410382f2 0x1ee40b8873c80f7)) (q (w 0x1d5c0b887e4820b 0x20a402c82be8217 0x11429d815d015a 0x2fa41a38be900f6) (w 0x81401d8bee808b 0x1ee2fb83448077 0x198a056c5f706c9 0xa04521411585da))))) (q (q (q (q (w 0x49e187828a822f 0x8d416681b5036d 0xc1c18481f706b2 0x1b0209cc2810236) (w 0x342209ec3270346 0x57e587815194ca 0x5860e8838f0801 0x5a612b825517d1)) (q (w 0x5a40bc887d0421 0x5744d7835d04c2 0x3cc017829e82ef 0x116132804482f3) (w 0xd120bece4f0e79 0x25da0c4cd65007a 0x5d40ae84c10a86 0xd40b5892b0312))) (q (q (w 0x24ac01e81af00ea 0xf603a803502d6 0x34220bacc810b71 0x180c2214189971e) (w 0x646301833e831f 0x1f3a01ec03d0301 0xd120c0c7cd0526 0xf409f41a39256)) (q (w 0x207c46483e0834f 0x69c684803d113e 0x1ccc0f3872c807b 0x5745d4803c834f) (w 0xc74190877e8353 0x6be736803c8357 0xb3447d85c70871 0x31c26b860306be)))) (q (q (q (w 0xc741908bc51ade 0xd40ae81af064a 0x23ea0d7c1a900ea 0x6ac5e280c7180a) (w 0xc24192831d0642 0x39b40d781a900ea 0x3cc56941ab807a 0x136401b824a835f)) (q (w 0x4dc0a541b181a2 0x6bc0d881a500b2 0x31a0a5c2f101a2 0x311403a803508aa) (w 0x52c0d2c8b5178a 0x99c0d4815d007a 0x52e0d582611a12 0x34240a5831d0349))) (q (q (w 0x6a40d5826104ce 0x310c0b28d6e8297 0x43457f417f82fe 0x1524345838501de) (w 0x5746d341a586f6 0x52c01e86ad02fe 0x31c64089a28357 0x1c540be83c30cee)) (q (w 0xaec641817d0eea 0x574179817f0eaa 0x1c543a3803d00ea 0x99c1af41af8296) (w 0x310a0d7c1af02ba 0x6be01e81af1a0a 0x6a60a581a902fd 0x1c820d8c70f103d)))))) (q (q (q (q (q (w 0xd430181650912 0x10b439241b780ea 0xd40d881b70373 0x6bc184877300ea) (w 0x35940a5821b04ce 0x69a0dbc1ab0352 0xc8c0d7814b02ca 0x6e40db81ab0352)) (q (w 0xc240a58075006a 0x10f20d3c1af0356 0x4fc68485730646 0x34140bf41a98356) (w 0x52c01e81a902ff 0x1d470a41a99042 0x6c42b681b7868a 0x59439683230f12))) (q (q (w 0x52c01e81a902fe 0x17220d4c1af0356 0xd1c237893702ea 0xf0c0ae8e7f0032) (w 0x86c01e81a9034e 0xf40bf81ab0646 0xbc473f40198296 0x620bac03d0032)) (q (w 0x15cc0db4097812e 0x9846848175060a 0x5fe0a58165012e 0x5fc68485730895) (w 0x9840a58175060a 0x15cc0d1417f812e 0x34240bf8075006a 0x5d4182809704c2)))) (q (q (q (w 0x59465d40978296 0x25c6c0878915ca 0x64178814b02ba 0xf42cd8019807a) (w 0x7540cc80fe812f 0xfc401880068297 0x124013403181e6 0x6439b803d01de)) (q (w 0xbcc3be88e882cb 0x9a0bac7370642 0x5fe39b8137026a 0xc40b281750249) (w 0x1cdc01e815d0642 0x3ea092c0970032 0x48c019801f1382 0x3cc01880670212))) (q (q (w 0x4940a7815502fe 0x6439b803d02ba 0x3cc630401f812e 0xd5420840318922) (w 0x11dc21b835d004e 0xf240918175074a 0x1244018816502fe 0xf40ae8149097e)) (q (w 0x7c04b80190e6e 0x9a40808d6e803f 0x9a018c26f0e6e 0xd12019c0070016) (w 0xde401a40678206 0xc45ae8032824b 0xf400f80cf02ba 0x2d1c04b80190e6e))))) (q (q (q (q (w 0x1cdc04b803102ba 0xe1407d40318032 0x1bc40b7875682ab 0x3cc0b24175904e) (w 0xeec1634165807a 0x44e089803282ff 0x19c2fe804d1041 0x13603a80350bfa)) (q (w 0x7c06780970225 0x19e00c803d0e6e 0x90c31c80850099 0x19c4d78d090032) (w 0x136018815d007a 0x18bc65d816f0dd1 0x1ae401340678c72 0xd12013cc510476))) (q (q (w 0xd412185fd00ce 0x19e00c810300ea 0xbac42d8d07103d 0xbcc01980671042) (w 0x1cdc0188097019e 0xf400f804d0032 0x5a42c58026810b 0x20740ec89f51a12)) (q (w 0x24c04a80ff0716 0x1b8c03a80350b26 0xcc033821708f6 0xc404b80cf05e6) (w 0x13408c80190e6e 0x2140b2803d003e 0x90c2fe82b4803f 0x208400c8075006a)))) (q (q (w 0x9e471e40278062 0x5741ad835d05e6 0xc9401381770062 0x6400f81750e6e) (w 0x2bbc0844019807a 0xa6200fc68b06f6 0xc60ce80278336 0xd1201eceb10689)) (w 0xf4c053404d8706 0x67815e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1769933346462318598),(2,131955288072304),(3,98967590600839),(4,1695883),(5,98967590600843),(6,98967590600851),(7,15436464239),(10,1139542660073562226),(11,1035928528602734689),(12,14429986849),(13,120960708722802),(14,1035919732711039073),(15,1067471319455678578),(16,126452025417838),(17,61964938354003734032400519),(19,8338896675510212935794),(20,83569393745953),(21,1080990366688133217),(22,13893034107),(24,968354193495605362),(25,6641602578040122114081),(26,12214255649),(28,126459005288567),(29,589328978649871918812370124934),(30,126452025376826),(31,1085484072322023622),(32,139104395567159),(33,16912449569),(34,596751179088330802360975368225),(35,8375790184001348624498),(36,106113409409163),(37,1134975284006469735),(38,126452025376823),(41,1040449721489907826),(42,292766964819157017),(43,1085494518219399307),(45,14362001441),(46,7919747102),(47,1085473624411078809),(48,95662813470735),(51,7563957791725995540616),(52,14362787926),(53,139104395960353),(55,117570212826463366564462609),(56,35667554821614120716255263),(57,927820696128839695),(58,1581239),(61,67078330409070),(62,698111270704111638),(68,563003285641101341),(69,113259563843727),(70,1085473624813707417),(71,8117481728719608438817),(72,1085481873164476589),(76,138552290533454),(77,563014831788482607),(78,549505682912428097),(79,100063008055350),(80,2474753587291223978450729214271520),(81,623994625218235238373639159953),(82,131956831371382),(85,78617229123610),(86,549505682711101537),(89,126458199490670),(90,72845455409661261185933454),(91,97311141593120),(92,4095614081911188881423),(93,131953073274998),(94,954879131560116373),(95,16107331696),(96,117655932395630),(97,544971293066715168),(99,124259243835506),(100,88864902678755475015917574),(101,67077591982135),(102,64469342855604394662855955021918552082),(106,1035927978041565294),(107,113257885909039),(108,968389382498607239),(110,66498041368780108440174737),(111,131956831338611),(113,127005874454574),(115,56826191963904516446953612),(116,15503581298),(118,131954281152545),(123,1040449725315604627),(125,14228750536),(126,119311240405195),(127,127008090284239),(128,8892199924577413636129),(129,869273900369584161),(130,105559626301473),(131,117659958984814),(132,119311441690777),(133,1135012667535925281),(134,16980353224),(135,7084099229986843189295),(136,8486159875327285739575),(138,1040432131384664214),(139,36574359992890324420911129),(141,517946946456313882),(142,63229100089403),(143,17594266632214),(144,113257147474007),(146,819722210511798305),(147,4612230989720387518496),(149,35737886392352),(156,39548447815462540825879120620762357786),(157,9076766470348458893447),(158,1139543210299138205),(159,12953444448),(160,977343248056573984),(161,126458267058290),(162,15436013683),(163,14832836817),(164,14832697501),(165,8781690628811061928078),(166,120958494064763),(168,15503646766),(169,1044962121573064870),(170,1040449725651321031),(171,35738154827808),(172,17594266632206),(173,17594266599438),(175,1000325373960628733631382560802),(176,8781690634858912997511),(177,292766415130451997),(179,16912400494),(182,864791188040056862),(185,1753174),(188,65289927174381174294454407),(189,864771402066083873),(190,85768417001505),(191,923347885311082635),(192,138546183520314),(193,67078128787503),(196,869295893890867246),(199,7718420535),(200,63229301055543),(201,35738154893344),(202,8121114734),(203,91819019944070),(205,98416089710726),(206,124804368777350),(207,14905419600110310195234),(208,648576623612002326),(209,67077591719966),(210,76473081459283076595261554),(216,10469851169),(217,1859699),(224,1139531664957284466),(228,8892371075658583056529),(229,8486470648443337375858),(233,1071984816231407785),(235,15436726383),(242,72541305065464343868727310),(249,15436021871),(250,8781519470032707649678),(252,1049458018310078520),(253,98416425255046),(255,1139522869333803122),(256,71938207521027039251513483),(258,11544125578),(260,995362044612632608),(263,9298244508216112570520),(270,531454995955236886),(271,139102315413658),(275,131949583581231),(276,9335092949373081411738),(277,118211661627592),(278,126456722931745),(279,72846304049974937956704399),(281,118211057238130),(283,118209714733110),(296,132506654793903),(297,2271877479334687806636249575604240),(300,12147884065),(302,810745251450986635),(309,72845455256526777952116872),(314,132505379938511),(317,8781460923787441963176),(321,1080990919330291919),(323,864758206583922735),(324,100067639189650),(326,118207835979890),(330,436866758121570326),(332,124259243802738),(333,1823976541990764550),(336,292766414593589277),(337,66498890031615083761713286),(338,37783212007540648862769202),(341,37480390175749196260900892),(342,1824012830304206920),(343,531455546046693398),(344,4990062091780815668147277787488278),(345,15089702383366206349318),(347,783669768019501078),(348,707150362910441592),(350,16174211127),(351,7084207325725359611937),(353,1458299),(354,63229301448791),(357,117657945956491),(362,544983387358937113),(366,15973802107),(370,864738962580176928),(371,623988277804270923362629533844),(372,55315034689386229911437448),(373,869290946961055897),(375,67077122220111),(380,4612231007314452414493),(381,304567404733485990960005644319),(383,4990062091780815744755758909472936),(385,549472143847866394),(387,549471593488007194),(394,4501298320399858393117),(404,138551351279677),(405,9076766458802043150451),(406,9335137995264959815880),(407,12885884961),(408,869295894897729693),(409,609138438753507740767807135774),(410,864758206584176687),(411,113262583201825),(414,927847084542836800),(415,64878904459323),(416,126457662619766),(417,9335020891779043483802),(418,8188248174),(419,132505379938449),(420,14942425704640249831496),(421,72846303964405995347959950),(422,355810761995796494),(424,436896997979717662),(425,105565330546718),(432,9076626847212990783603),(433,15053106169082507141192),(435,14351832620417824284678),(439,1108003719323263111),(441,139102651064474),(442,8781645593914367402126),(445,14430134386),(446,4612194960923368480800),(449,15436013623),(454,67078330392679),(456,609138438938087858917432672390),(457,131948845064250),(460,16577388658),(462,67078129041473),(464,1080981572139008054),(465,105565330554937),(470,63472664173795650820104206),(471,16175128690),(474,4612231018861204013112),(476,98967926169768),(480,1135039612752240809),(481,16577650802),(483,1040455772025577647),(486,15503843442),(491,1085463728604979342),(492,611614318168022806088935334030),(496,67078129016879),(497,4169459609948985540622),(498,116562259992721),(499,134704402956403),(500,98967590600871),(501,14765670539),(516,76171219038348335122047176),(517,8781690627161794420878),(518,64987289796530653948436616),(524,72845344589573134576918664),(525,9076870067984570851494),(526,139102315061402),(527,134705409843314),(528,7919747168),(529,126456051982394),(530,100063746351214),(532,53332220182560),(535,14295916658),(537,126454307086364),(538,53332488683552),(540,545000433883217976),(541,14161174642),(544,545000433077911608),(545,7919788142),(550,8892371099300633370793),(551,95665230012503),(552,15435980858),(555,131955220758646),(557,16040018038),(559,531473140380483606),(560,531473140380385302),(562,806209208243904534),(564,85214298890262),(566,1080969471202172961),(568,4464575989931483717654),(577,8781690634856765399155),(578,596757527350867870458148397224),(579,545000433883349080),(580,67078129016911),(581,833229156942012438),(585,9076838540037728886919),(586,8006855318471485612167),(595,134704335839346),(609,1139527816330846322),(613,941318849084194848),(614,436881601528569878),(618,1067421839351775292),(623,16577781874),(626,135806129430642),(627,13282155690358707970088),(628,1884387),(629,1098995970916892786),(632,292766965087731744),(639,105561103163456),(640,117659959230487),(641,113256140496911),(642,64987511238522682488291475),(644,126456723005504),(645,71938687118358557056229520),(646,9298267022916989894770),(647,128107534303346),(650,684579032888762391),(654,6420016442780187844634),(656,15973408882),(657,120960574931058),(663,1139534964968824946),(664,37783433413509929845137468),(665,67078129041467),(667,72544035543886770158821409),(673,1139531664151781490),(677,574474002033364376239985836209),(679,302093037177474018723880124459),(680,8117531279314518638707),(682,120956816351346),(683,119309226369078),(684,8486434619646318420065),(686,8781686124661678899371),(690,1040455773166362759),(701,9076622334266440826995),(714,120960709116018),(729,4243142982560129671199),(734,118761685311602),(738,1139543209493766259),(740,15973671026),(741,118208976740466),(749,8855364980473217122336),(755,14362271859),(758,105565331324985),(759,544992736429408312),(761,8744679993739030749206),(773,113257684557902),(774,16912441459),(780,8255332382),(782,37783396511001936975593504),(784,58035154640955399901470742),(786,124257096065138),(787,8855477611151603654824),(788,139104395829363),(789,571983612963129057768741756960),(790,12214788211),(798,9076843046385531273331),(799,12886147105),(800,292766415130460189),(803,1080990367291924544),(804,1035927976699158551),(810,544988887400505376),(814,100063813460022),(815,963837397379440670),(817,1040432681274695830),(822,138553901154415),(823,11677851755),(825,12214788202),(829,608052477799702617),(840,14315123789751604543522),(842,15435948128),(844,118207097659506),(845,14499591230488700059682),(846,391843957598208031),(851,8781438389294415822982),(857,1080944184179867760),(858,13825335354),(860,1108004270018519175),(861,4612231017210728382493),(862,1040449725516931207),(864,9335137989766931775669),(867,80273610948728),(868,80273610948714),(869,139100838338653),(880,1085494517749383337),(886,609138438975003871660595617998),(897,121510598287392),(907,391843406298734618),(908,12885909568),(913,126457662595150),(922,7896134310636257132594),(923,10470162465),(928,1085481323139809415),(932,8855365002463449587776),(941,819735405792378934),(942,100063276548150),(944,864771402066083904),(948,14564303000),(954,4612231017210728374301),(955,100063276548155),(956,1080981563682275360),(961,1040455772629557383),(965,995357646566055968),(969,14430134395),(971,14362026042),(979,126458199982199),(991,869295894897696928),(1028,83567246254110),(1035,71939572589096243238879400),(1075,58280626561111),(1077,12885770273),(1078,1024123),(1090,3947959051882494025745),(1091,1085494518957400233),(1102,15436013598),(1103,12952985696),(1104,265729972281516046),(1105,596759038729620383174513614880),(1107,126458199482487),(1108,131956831281259),(1109,15436791927),(1110,1040445877024571527),(1111,14362787959),(1112,15436529783),(1119,1044962122311065775),(1120,1040445325121503367),(1124,1007712),(1129,4612122903329330626591),(1131,1040455773166624934),(1135,15503909039),(1140,869298643206905886),(1141,932341341543014542),(1142,86322065752122),(1143,1035941176878686272),(1145,1071953480082882726),(1154,113261912449102),(1155,16107036730),(1158,869290946961080477),(1159,1139516820342284448),(1161,1040432131183337622),(1164,105565330866233),(1165,14362271840),(1168,7600923335263932358715),(1172,14362271774),(1173,7986405406),(1174,131955220668446),(1175,544999333096251417),(1176,126456723071040),(1180,16107815023),(1184,105565331054656),(1185,12214788192),(1204,120960373588107),(1205,16107036702),(1207,1040432130981970062),(1209,126457662529566),(1210,13825335326),(1212,1035913683047817277),(1220,4169256927623446388768),(1223,131956831346800),(1226,16107036775),(1229,126454307012635),(1231,16107552879),(1232,113261912383542),(1234,11677851744),(1237,126457662529632),(1239,869290946692645017),(1240,101717040799896),(1243,65289669010057027776749704),(1258,1071970516204052495),(1267,72846377850447738093035690),(1270,7932964726946336424000),(1271,4058499894839557218318),(1278,1112485326369177738),(1282,12886179873),(1284,11677925419),(1287,13825335392),(1289,13825335343),(1298,4464643554371925901368),(1301,4464643543925894299670),(1302,9076870067985174356103),(1304,4169459592354651783182),(1315,1139543211641249949),(1316,76473561187221735862386826),(1320,391843406298734606),(1327,517946396499173398),(1334,106115020226720),(1335,508960090112655377),(1336,1080977166776803358),(1339,463919145969926223),(1346,1108003719927636118),(1348,131949382230128),(1351,4612231017210392879163),(1354,120960373604556),(1355,355810211233259542),(1357,8892199941622327533721),(1368,1040449725517127830),(1372,1112507318345924655),(1373,115462546604170),(1389,139102516641946),(1391,1108004270019068039),(1398,13825409135),(1400,138552290541679),(1408,941318849084186656),(1410,563003285104230429),(1418,9076766474747310702742),(1420,6715425585332478287929),(1431,2064507),(1432,16510755047),(1435,72845455256526777952116878),(1436,544988887064903712),(1453,4464621025927757422624),(1456,16510755023),(1459,1139526167331815457),(1461,65289410557456870878118033),(1462,680079280008585230),(1476,8117513196186397573151),(1482,74357830308926942323744966),(1483,1085494518957662409),(1486,8781442908838773792903),(1495,508960090113040416),(1497,1040450275608019079),(1498,131953610055734),(1502,1135039612752363721),(1515,1040450275608289415),(1522,139104597278893),(1524,12886081569),(1525,53199119357155448965939336),(1527,1071952929722843274),(1528,1044962122311327951),(1531,106115020071065),(1538,563016481593065532),(1539,113260167282715),(1549,1107989424464371878),(1550,1040428282691272873),(1562,927847080649941007),(1569,98967590600734),(1570,98967590600762),(1576,1071953480082833547),(1578,864790096045736000),(1583,130854300278953),(1585,1139543212312354989),(1591,16510673071),(1592,1040449725315334291),(1609,1085466478122491934),(1611,120959836332171),(1614,1085466478122246174),(1622,16510754991),(1631,1085495067505451184),(1658,562982392370028573),(1664,16108011631),(1666,106114214731921),(1667,563012083009585200),(1668,1425454),(1676,15435948090),(1685,1071987015254663334),(1693,15435948062),(1702,98967590600810),(1705,549472143847800858),(1707,15435948079),(1714,1007731),(1720,8781442908838975094922),(1746,869298093920878737),(1752,11476770954),(1755,1040445877024596103),(1768,562985691509096480),(1769,1085494517682217105),(1775,4612230989720387510304),(1778,644062579161038879),(1791,131955220668463),(1793,9076626847211648532614),(1797,3209999211442194341917),(1803,76472675437228434505547921),(1808,7859033637662647066764),(1810,76472675473257231524511897),(1818,106114483200145),(1829,105561371598912),(1830,126456051982451),(1839,13825433678),(1842,1007736),(1843,1007646),(1849,12214820918),(1851,138550679928951),(1856,113253590360079),(1873,131953610121328),(1887,16107135088),(1888,83569393999930),(1897,1022435325195247754),(1914,15503843511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2383728 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1432042cd6500a5 0x8c084409389d2 0x5742ca863f17d2 0x8e34c85bd0032) (w 0x8c0a484910c7d 0x8e00c8a050b7a 0x15fc0118195065d 0x20419b807f1a12)) (q (w 0x281408480650152 0x2fa431f802f02ba 0xe1c4db40238032 0x19403180fb000e) (w 0x7ac30a82f480c7 0x18c05480b10d72 0x5e4091812901a6 0x2fa4079802f0046))) (q (q (w 0x640ae863f140a 0x18e08287c08047 0x18fa032c01917d1 0x19600c8065005e) (w 0x8ec11e81eb0771 0x342429b8ab880ff 0x185417a81eb173a 0x4a40bc83ff0cea)) (q (w 0x48c06983471766 0x18fc032815d01e6 0x8c00c8be9140a 0x10c683886a8103) (w 0x8fc1e883ff0ca2 0x4a40f580070426 0xdbc07d806702f2 0xd1c07680810d72)))) (q (q (q (w 0x194079812301a6 0x2fa40118a050c7e 0x3ec25f815d0032 0x48c069808106de) (w 0x18fc032815d01e6 0x127a032c019140a 0x19424780fd028e 0x19e00c80230c7e)) (q (w 0x3b419787930719 0x18fc032848f068e 0x20600c802317d2 0x8b4042807b0b29) (w 0x51c07980670102 0x3b42b880fd065e 0x123c1f28337068e 0x8c5f4863f00ca))) (q (q (w 0x4d425040238032 0x325c0bd4065886e 0x64502802300ca 0xe141a383b280cb) (w 0x15c44d588210a7a 0x18fc01b8063067e 0x19e00c833717d2 0x15fc23680451a11)) (q (w 0x18c033833f0ae2 0x12ec00c833717d2 0x18fc0a484bf0212 0x4dc03280090466) (w 0x64502802302f6 0x1142fb832e808b 0x8c0bd81370466 0x2daa022c019140a))))) (q (q (q (q (w 0x3bc06781490212 0x18fc03284bf008a 0x11600c8be9140a 0x10dc09a8b670085) (w 0x209a021c019140a 0x163419940658216 0x1e43018281043a 0x11cc1a680350c7a)) (q (w 0x4a40fe80db01ea 0x9740f581e31a12 0xd1c1d4839f047e 0x2c01b80a9014e) (w 0x21ac0d9810901f6 0x34406983371c2e 0x13c1dd801b12d2 0x1640478009026e))) (q (q (w 0x10c032817b0982 0x281431f802302ba 0x11400c806317d2 0x8fc68380ec8017) (w 0x2a405383ff068e 0x388443580fb006e 0x57402c804f0776 0x645f48a050c7e)) (q (w 0x52401b840c8087 0xa5c1734037897e 0x10dc2828037029e 0x574021817b019e) (w 0x2fa4502863f0046 0x5ea01bc6390032 0x2c01b8137026a 0x8c00c8a05008a)))) (q (q (q (w 0x6606b8d088017 0xd12011c89d0689 0x99468440378aea 0x2fdc6828d4c8087) (w 0x5ac374870b1c6a 0x1163a781b102de 0x21aa027c5550299 0x1d43394045808a)) (q (w 0x3594033c34500cb 0x1f1c097813880f7 0x98c6b280650e9e 0x355c684808d0e56) (w 0x1ec3088d010ad6 0x3422040c0750f5e 0x355c6808085995a 0x24e2047c08100f6))) (q (q (w 0x23c07f8a13010a 0x1ffa040c07b0102 0x1144238283175e 0x20423f8b310366) (w 0x17c5368d4c810b 0x244374818b04e6 0x1ffc21483ff080e 0x11fc5b0805f808a)) (q (w 0x211a047c0810212 0x21441e808f071a 0x1ea042cd651096 0xfa03dc83d132a) (w 0x17c196840f0812 0x19d4308846b00f6 0x424248848f010a 0x31a01fc08108fe)))))) (q (q (q (q (q (w 0xfc03a805f89d2 0x1a64077819c80f7 0x284c0a58ab100ae 0x15ac1e18cad1a12) (w 0x237c4cf405786f6 0x19c03a80c700ae 0x69202bc07b007e 0x534024810d0922)) (q (w 0x2cbc07980ef03f6 0x1d402b82c300a6 0x1c5a01fc07b007e 0x1d3c01f880f008a) (w 0xf9a024c0750f5e 0x38940a7864f01a6 0x4bc3958187064a 0x1f1c3a78049025a))) (q (q (w 0x19e266872a80af 0x203c07580570982 0x1ebc3e3874f007e 0x16cc3e3405780ea) (w 0x203c3a780750f5e 0x1a94064407b807e 0x4c6848001011a 0xd1410e81dd044a)) (q (w 0x11438b81310266 0xfc40780eb00ca 0x1d3c67a872b1aca 0x1ebc3e382810ee2) (w 0x1ec02b884d00ea 0xfc407804514a2 0x63a780750f5e 0xd5a009c0450869)))) (q (q (q (w 0x353202bc2f304b6 0x15e0c3805705d6 0xe5c1b182b30e2d 0xedc36480fb0022) (w 0x12943ff807b877a 0x33c02b8d09152e 0x1dc40a780d101a6 0x203c0758045105a)) (q (w 0x1d3c03a87af007e 0x12d439587c7030e 0x10bc03d40578956 0x155425184a50ffe) (w 0x20b43b88d09152e 0x12ac40780eb008a 0xbcc3df84b50e56 0x15c190831d1a9a))) (q (q (w 0xfc3a780750f5e 0x12d439587c7030e 0x3ac022807d0002 0x1d43d7803f101e) (w 0x28b43a040578e9e 0x107c2b5899f1aae 0x4b420e834509ca 0x1ffc00486c90092)) (q (w 0x17cc0a680fb152e 0x1940228d090aaa 0x1d3c03a87af01d6 0x1204261864f0ca2) (w 0x213400083251096 0xfc40784ab00ae 0x243c4d78d4c8093 0x40e081870092))))) (q (q (q (q (w 0x19c2558057109a 0xfc40780eb0f8e 0x4c3a780750f5e 0x601f880f10ce) (w 0x4385848d1095 0xfe23282c28027 0x9844238a6f0dd1 0x32fa024c04504c6)) (q (w 0x211c1a281d70996 0x19cc024883d071a 0x114009884b00ea 0x15c29685ee80af) (w 0x1c2c42582db107a 0x4c03a87af0002 0x45c3a7405791be 0x212c07486730f8e))) (q (q (w 0x1d43d780010e16 0x74c242855c80cb 0x6d416a406793ce 0x1ffc03385a91a56) (w 0x1241c682ef108e 0x15c4078065107a 0x212c339801308b6 0x1d43d780010e16)) (q (w 0x203c07282ae8027 0x212c16d8673018e 0x1d43d780010e16 0x4c161827d1aca) (w 0x4c6b280e909d2 0x126070815a8027 0x11ec21b838b0d91 0xa5202bc00908f2)))) (q (q (q (w 0x24bc425406581c2 0x438580750f5e 0x1dc1b380cc80f7 0x4c68480450ee2) (w 0x384425848d05b6 0x438580750f5e 0x1ec2f285e30262 0x212c032815b109a)) (q (w 0x1d43d7874f01c2 0x1de02280010e16 0x130456d80bd01b9 0x68403b8325083a) (w 0x34240228065025a 0x1d3c070872b0026 0x438580750f5e 0xebc6ab40658f8e))) (q (q (w 0x34241a28a5f133e 0x212c16d86730026 0x1d43d780010e16 0x13040e040778f8e) (w 0x1d3a03dcd65165e 0x1ec03b808181c2 0x1d43d7872b00ca 0x1eba032c0010e16)) (q (w 0x438580750102 0xfe16d803e80ef 0xab436284e70689 0x2041cd84288103) (w 0x2f946a681db0882 0xb6c0098d090bae 0x19cc03b803f091a 0x1ebc000870b1096))))))) (q (q (q (q (q (q (w 0x12bc416804500ea 0x213425581c10966 0xb6c5128065096a 0x1c2c4258673091a) (w 0x10d403a87af0002 0x4385884b091a 0x297c3e34013808a 0x212c16d80770026)) (q (w 0x1d43d780010e16 0x4e4ba83448003 0x3ea01fc0b902b5 0xfc39a4065888a) (w 0xfe140806901d6 0x87203bc4830c4d 0x1a541a24081836a 0x1924075809e810b))) (q (q (w 0x34019408f9a76 0xce106827a801b 0x5b203fc07f0cc5 0xd42048c73f061a) (w 0x32c02d409594e2 0x73408a807e812f 0x1b41eb807280ff 0x1ce0e6862b16da)) (q (w 0x1b82053c08b0af5 0x135445140a984be 0x2fc2058c5d9061e 0x315205cc0ff03f2) (w 0x374c0358543148e 0x99459b80a2817b 0x282064c4170106 0x15c41ce40a19bfe)))) (q (q (q (w 0x11fc07f8796819b 0x120407f817281a3 0x2ce40b940d388fe 0x3962c4807e81bb) (w 0x39a03fc07f1a11 0x14402c82cb1836 0x2fbc4b780e504ba 0x20c0e685890476)) (q (w 0x184c05380e480a3 0xca435d4059839a 0x1b1a053c7cf0e3a 0xbf438b40e5886e) (w 0x1e5a073c39d0186 0x29c21a810d172e 0x12ac0d987cd0f82 0x284c2f38334814f))) (q (q (w 0x32b40868d09172e 0x3b63098d650366 0x1cc409780730a39 0x2bc2039cd650bee) (w 0x1cc2218aed180a 0x12ac05380ed0652 0x1f3405687c081db 0x22841e38060815b)) (q (w 0x179c3058731070a 0x2c1442c40618bee 0x20943988405021a 0x17dc3058a8900c2) (w 0x3b449c80ad067e 0xfa030cd650366 0x3b64d08a0f0242 0x2bc2079c1730eee))))) (q (q (q (q (w 0xca42128aed0a62 0x29c0798b97021a 0x1842558d650366 0x24e419f80ac814f) (w 0x3594030862d014e 0x1f3432a87c080c3 0x179c45f8018814f 0x35940d98b970a7a)) (q (w 0x3ce35a81808033 0x179c07980ed0689 0x6cc5cb801902e6 0xf1c68440199aca) (w 0x2a2442c838506fa 0xd140d985f70bce 0x10946b28939015a 0x13040a480191272))) (q (q (w 0x209a00ccd6500c2 0x28140b884c1151e 0x12ac00c8063065e 0x1860ca87cc8033) (w 0x2b66b2842b0181 0x2b42a88b9701f5 0x2b60d98629152a 0x2b419480730689)) (q (w 0x18600c8d6500c2 0xfa4003842b0721 0x1e2c0813d01f6 0x1c1b68b970aa1) (w 0x6cc3148a47152a 0x128c0bf822a800f 0xae42514073826e 0x58403980e50d7a)))) (q (q (q (w 0x6cc2c085f70bce 0x640308d65068a 0x14f43768bbc80e7 0x1840038073172e) (w 0x640d98613110e 0x8ac54a40078b02 0x1860d98b970c52 0x1e6b280070849)) (q (w 0x28c2039c58900ed 0x214403bca0900f2 0x654056cd09100a 0x109400381b300e6) (w 0x94449c40079aca 0xfa072ca131a12 0x2bc201fc1730902 0xb5c01f806111a6))) (q (q (w 0x283c35a80e51342 0x64003893915da 0x2c2f38442800f 0x21ac19b85770033) (w 0x16246844007800e 0x1c27f833c807f 0xb140b940079aca 0x6cc3c186c701ee)) (q (w 0x3594212884b0012 0x235c07b819680c3 0x2e2072c7830012 0x17dc07f855705ae) (w 0x1c0ca806081db 0x3ce656866e80c3 0x212a07bc6130f8e 0x380a07ec61301e6)))))) (q (q (q (q (q (w 0x41630981cd06c2 0x4f4243839709cd 0x1cac6a685d70d86 0xc342e2864f0d36) (w 0x42e33383090616 0x10fc07d82291729 0x161c39582ab026a 0x57c0ab410d8c72)) (q (w 0x184c08684af055a 0x44e00487830d92 0x4b40ac822302ad 0xe5c07d8431043e) (w 0x12ac1e2810b0226 0x120444386551672 0x240d987830d92 0x1b14273410b8c52))) (q (q (w 0x2ce4243839b0692 0x176460284810cce 0x19bc085884d061e 0xb8c16f81051a12) (w 0x5cc3c18009059a 0xa82082c1b301ca 0xe6c65f810d047e 0x11041ff83c50a5a)) (q (w 0x120433386551672 0x19bc364884d0c52 0x24082812704a2 0x5cc07b87830c26) (w 0x3de07e81b301ca 0x3f630980f31059 0x3f407b80f30ee1 0x32b44d240f38c26)))) (q (q (q (w 0x267a079c61301e6 0x3ce0d980f300e6 0x31c406d80ef0c41 0x2446b8565032e) (w 0x152c65f40ef8f6a 0x9d407d82290a7a 0x3de09a841d0862 0x81407b88c10d8d)) (q (w 0x240d986290082 0x28c37740fd8f6a 0x28e11f8207049a 0x28c348806f04a5) (w 0x3ac3bd88370b1e 0x55c3da82cf05a6 0x3f452f8859061e 0x5cc07584cd0e62))) (q (q (w 0x1ed42bc866f01de 0x6cc3e688251096 0x28e003806101e6 0xe2408485150561) (w 0x3be2c3861101fe 0x29c21c83090d95 0x18a407781730186 0x1f3a077c0d10366)) (q (w 0x1e7c1d180ef076a 0x184079866701a2 0x1d6a068c0a3000e 0x1c6c10280f71182) (w 0x6cc184830d0b8a 0x1b02077c6290012 0x14f458c80fb0546 0x2a42d585ad0ac2))))) (q (q (q (q (w 0x195459c84ab07fe 0x55c11f80090b0e 0x73c4fe84928153 0x3bc05480fb810e) (w 0xb5c3d785570cde 0x3b40b980091232 0x28c03080f301a2 0x2a631481b3000e)) (q (w 0x64a07ec5b30f5d 0x3b40b985b301de 0x2a407e866f0366 0x3cc06880ed02e6) (w 0x6cc00380a300c2 0x359458080b08153 0x246416b87b70b0e 0x3cc06880ed02e6))) (q (q (w 0x6cc00380a300c2 0x16cc3db40b18152 0x5cc05480b1024e 0x6cc05180d101da) (w 0x28e003806101e6 0x2a6425856d10a1 0x3f42b680050d65 0x5cc07d80a905ae)) (q (w 0x2ed41418907133e 0x6cc03080f30146 0x113a051c0070012 0x16c0ae861300a2) (w 0x28145f4886b0016 0x20c13280b480a3 0x105c02880190cde 0x28c4358be9000e)))) (q (q (q (w 0x1462b681948033 0x21ac0b880191042 0x65200cc0a3065e 0x1f74051c0e30af2) (w 0x31c44f685ec8163 0x13fc3f180090172 0x3b631480f681a3 0x53c0c2806f0db9)) (q (w 0xc4c34884350956 0x4d407584810612 0x1c7c06782d105b2 0x1be3af87d71c16) (w 0x33e2ec82810549 0xedc2078de507f1 0x1f8c03785ec81df 0x1f94067869d0f42))) (q (q (w 0x5cc705871f01da 0x19bc07d876101a2 0x2c43d0828100c2 0x1ee400380090366) (w 0x643ea87dd0fc6 0x32404d8d0880c3 0xafc05180ed0fca 0x28145f484171b6e)) (q (w 0x240d9806102ba 0x1f743f187b9000e 0x1e00c84ff0faa 0x1f7400380510fbd) (w 0x1482003c0190fc6 0x2b200cc0070b02 0x1c576801901d2 0x3947698ab080a3)))))))) (q (q (q (q (q (q (q (w 0x142030c00906f6 0xd12028c007079a 0x1443da8e65057a 0x5040d2406f95da) (w 0x2c1402a8e770e22 0x1ed43e68731061a 0x11f202ac8af080a 0xdac1c78adf092a)) (q (w 0x155454a83eb0d8e 0x1e2c1bd84df0a46 0x201441288af00aa 0x20140378851019a) (w 0x144732832f000e 0x1c0c03e801a80ab 0x3fc1bd8ab101b6 0x26e07584cc80df))) (q (q (w 0xe042098de507f5 0x128a051c7b50b0e 0x22b413a842f08d2 0x5242aa86c7010e) (w 0x1cc41a2866f0146 0x1bc0b980eb0136 0x212c73287cd057a 0x22ba04dc0090f6a)) (q (w 0x26c054834500de 0x3994412805100aa 0x2fba028c007065e 0x16240e6896f0b96) (w 0xeb40368e811a12 0x1de435a87bd06f6 0x1f0400c87c9080a 0x56202ac0070f7a)))) (q (q (q (w 0x674286409b80f2 0x28e291855507d6 0xeba054ce5f0689 0x10140f240ad800e) (w 0x2002058c079075a 0x24e405889211312 0x15541f580308163 0x2c4018c37b0982)) (q (w 0x115a066c37b0d7a 0xbec75f40cf8bf6 0x3340b980cf1cbe 0x176a066c0e91a12) (w 0x12ac0a48a8501ea 0xdec35e80b10146 0x3a468480cf02e6 0x1c26f80cd165e))) (q (q (w 0x2c6056805500a2 0x140c0fe824913dd 0x33e0748d08819b 0x2c440f8821019a) (w 0x1c02a80ad1272 0x246c2bb842080ab 0x2c435833702e2 0x17f41ce405580aa)) (q (w 0x9f406d82ae8163 0x33605882c300a6 0x41a058c0b1046d 0x2cbc0588b2f00aa) (w 0x3464a1839c8163 0x19ec76080310349 0x10143bc8baf08fe 0x14400387bd0f92))))) (q (q (q (q (w 0xb5c06640e5815a 0xe82066c2370bfa 0x3340b988af01ce 0x154028800701ca) (w 0x1c05880ad1272 0x2b449c805500a2 0x14446480d080a3 0x14602a80ad1272)) (q (w 0xcdc45786370911 0x144005806310d6 0x1c1e6405180aa 0x36c03e405180a2) (w 0xeb41bd817280ab 0x1c00c874905ca 0x1f443ee85790faa 0x6602880e3186a))) (q (q (w 0x64005810f00b5 0x38c2bc87190fc6 0x5ca00cc0510fba 0x15e400c8061021e) (w 0x1c643f1800701c6 0xcf200cc0510fba 0x14400c89410e32 0x51c117837480c3)) (q (w 0x154287801b02a6 0x3fc1c4837b08fa 0x19bc2c384df018e 0x1841a2856d0fbe) (w 0x1c643ea80191282 0x15602887dd000e 0x1d8413a806d1159 0x2421d842f02b6)))) (q (q (q (w 0x18c1048b8880c7 0x1f7c02a817301d6 0x1f8c00383450ada 0x1e843ea87dd0e32) (w 0x18402880191282 0x18e38c834480ab 0x1f602880191282 0x15b423680bd0191)) (q (w 0x28145f4807d0cde 0x64030805502ba 0x1c02887dd0faa 0x6603b8d08800f) (w 0x1462c380830815 0x359400381450681 0x186003845080ab 0xde3d680370f5d))) (q (q (w 0x1c0a281f30689 0x1c01040779aca 0x27c3d6407d9aca 0x10dc0438110813f) (w 0x9d41a1841d07f6 0x4b409783730866 0x3c0048d650b06 0x23ac2d183d8810f)) (q (w 0x1944055823913fa 0x42421980570982 0x1c2c184830d01b6 0x21c08b811b055e) (w 0x242c180fd02e6 0x27c16b8281001e 0x175c2a7830680af 0xc244bc84c10c9e)))))) (q (q (q (q (q (w 0x2ae2ba82810236 0x5cc21380eb1455 0x4b4043899b083a 0x27c02b85750156) (w 0x3c63182050ab2 0x3594003814500fa 0x18403b80090c52 0x5146b2808500aa)) (q (w 0x1854195400f800e 0x37a02acd09002e 0x3e0038145001e 0x3c42c866d0329) (w 0x15646844057800e 0xd14030c1d71aae 0x2166ef809e80fb 0x15c03b807d068a))) (q (q (w 0x3c228860d028a 0x47440e400f800e 0x1c007881f0f82 0x1c7258020801f) (w 0x3c0038509001e 0x865288172801f 0xf202bc5851a11 0xe64656403d800e)) (q (w 0x130400d80b280ef 0x4bc09688590e62 0x211420e899a80fb 0x4b445385f906f6) (w 0x1c01e807d068a 0x3e400b407d801e 0xa343e0805f010f 0x109c53b405f825a)))) (q (q (q (w 0x1f140968abb0157 0x5cc240802d0f7a 0x1f0400b800300be 0x1c007807d0f9a) (w 0x193c25384a2815b 0xb0c32a83090956 0x5cc3e687c10186 0x1f3c02f80ad0f3e)) (q (w 0x4b400780070f9a 0x21c146405f80fa 0x13042538a48810f 0xc39582c31576) (w 0x4bc31b812d002e 0xe73288c9005a 0x5cc10480ab0945 0x4b400b80870cf6))) (q (q (w 0x209c0168099108a 0x1cb2001c00310b2 0x20fa04ccc0716b6 0x13c2055cbaf14ee) (w 0xb7c171819f049e 0x1fe43b1829b0326 0x107421380ab1002 0x19ec00881730132)) (q (w 0x4bc0968017010e 0x399446481310266 0xc597802d05fa 0x17c03e800f000e) (w 0x399406187ae8007 0x17c31b82fd0006 0x1c5c0b9400380fa 0x17e45883448023))))) (q (q (q (q (w 0x34241a2809b0e45 0x9a03ec399195a 0x1894004837b01b2 0x1f427480b3004f) (w 0x660e5801880fb 0x194407c801f1629 0x1ca418484c10062 0xdec1cc83150606)) (q (w 0x13a414c827d0a5e 0x263c39180190bf2 0x9a00cc8ab00fa 0xd14455801909d2) (w 0x6402588448033 0xc0078007007a 0x2eba00cc00700be 0x1e472f401f8cf6))) (q (q (w 0xb403b8d0902b2 0x9e00780030032 0x3994464801f0055 0x9c0168e5f1d7e) (w 0x7e0078019000e 0x13a473980c70021 0x1c0018019003e 0x21b401e4003801e)) (q (w 0x12ec04940118006 0x17e440e40198e62 0x6c00c8087068a 0x2cc096839906f6) (w 0x3c31c8007025e 0x6600180110c62 0x18c4181827d0285 0x18c400c80b3061e)))) (q (q (q (w 0xc00780070022 0xc43683448023 0xe00880071162 0x4600180071a31) (w 0xa2421385d709d5 0x15542a1845f0872 0x19540b184ab0866 0xb5c0b9808f0902)) (q (w 0x199c030809f018e 0x440f9869509d2 0x19b400780070006 0x212007c003000e) (w 0x1c0f9869500c2 0xe008800f0006 0xc498850900c5 0x2c0594003800e))) (q (q (w 0x460018007001f 0xc00881711191 0xc00381710d2a 0x1c38c800e8023) (w 0x1f52007c0030022 0x9941eb80af003a 0x2fa420b8d090106 0x3c32388ef0afa)) (q (w 0x57400887e30fb6 0xd12001c0070006 0x237c684400f8846 0x6601c83448023) (w 0x11e423d842b02a9 0xaf4751401b8c22 0x1e40c1889f07c6 0x14c03a80e91a12))))))) (q (q (q (q (q (q (w 0x137c1bd847d06ee 0x36c0758173031e 0x1ef44828532803b 0x3ac0b98053003a) (w 0x760c7807501b6 0x740c780e9056d 0x7e00088c8803b 0x1d400e89050151)) (q (w 0x9e03a875d003b 0x9c11b83af0741 0x30200ec075003a 0x63c32e855701fe) (w 0x72013c01d00ea 0x1c6a00ec027079a 0x56c4508501011a 0x1ebc5da866f00ea))) (q (q (w 0x2d2013c075003a 0x2ed433782631602 0x9c03680750f5e 0x5cc00e80750f6a) (w 0x1c2010c021004f 0x43378bef036a 0x742b580090cce 0x5cc013802100da)) (q (w 0x9e09f89a48043 0x19ba010c021003a 0x440f402b81d2 0x74010802b0073) (w 0x2fbc265834a8043 0x15ac2408a5100da 0x98c03a879f0012 0x743e3866f120e)))) (q (q (q (w 0x843e681730f82 0x7a463782fe8043 0x15ac0d988d717e2 0x7403a80210c22) (w 0xf40378026807b 0x8ea010c01d0042 0x15ac528806d0102 0x3ac13182810cce)) (q (w 0x1d44d08a131a12 0x8400e86b51272 0xf6112821c804f 0x24e2013c02702e5) (w 0x37fc008404b875e 0x74010804b004e 0x17e1c987bc80a7 0x342200dc1090035))) (q (q (w 0x1dd43908a13011a 0x1c0400d8629100e 0x1e9440280db01c2 0xf40ad401b80ea) (w 0x1d43d282810cce 0x12c01380530036 0x31bc00e80211a12 0x7402580270c22)) (q (w 0x15dc000401b8042 0x400d87bc8003 0x843fb801d0042 0x42bf80108003) (w 0x74010804b004e 0x4618f8a9a8003 0x25a00dc0e9133d 0x1d400080350016))))) (q (q (q (q (w 0x18246b280ba803b 0x2c02d8075006a 0x182419f40218002 0x95412c800c804f) (w 0x5741af825b04c2 0x1d40138034807b 0x4013c00b00b6 0x38846d882388097)) (q (w 0x23b402882610106 0x5bc0d980fb0db6 0x12c3e0802902fa 0x842c3800102ba) (w 0x14353404b8012 0x40c02280830ada 0x242c3813f01f6 0x8400081b30096))) (q (q (w 0x16c3048442800b 0x403a80350016 0x34130827a8043 0x5744868bf7135e) (w 0x12e03a8124801b 0x140008939004d 0x359402587cc80a3 0x4002805100be)) (q (w 0x19bc02289a4800b 0x9e0008027008b 0x3ac013848b0079 0x2c02d8075006a) (w 0x11401040278002 0x1f040be8029001a 0x142c08001004e 0x3631b801e800b)))) (q (q (q (w 0xebc002801b003a 0x34146224005800a 0xa40be8e3517ee 0x43e0816f0db6) (w 0x1d406a4001800a 0x13a403a8018800b 0x6e00680011a02 0x132002c0010009)) (q (w 0xbdc198401d8002 0xec10281c3035a 0x12403682390476 0x2403a82630b0a) (w 0x10cc046870903ae 0x142ba8001025e 0x161409c801b0072 0x1d4726801b04c6))) (q (q (w 0x1d472680370002 0x104c0ff40058002 0x3bc033820f197e 0x10cc04680c702e6) (w 0x4b4097801d03ae 0x161400084e900ea 0x76002801b04c6 0x161407585c902e5)) (q (w 0x1400d801d023e 0x1d411b8106803b 0x1d4002801d013e 0x20c05a40058002) (w 0x19bc00c401d882e 0x1d42748039000a 0xcc40b40058002 0xf41ae8a6d18be)))))) (q (q (q (q (q (w 0x403a858504c6 0x1141a2401982ba 0x43d3801b0032 0x1600280750016) (w 0x1200cc12d0519 0x1d40074005801a 0x3600080051a32 0x31425184ab014d)) (q (w 0x31c14481730876 0x2cbc6b282c3002a 0x1d4002800109d2 0x11c43de400f801a) (w 0x13042aa8288802b 0x359459782c300f6 0x1f0403a800f02fa 0x56a007c00d000a))) (q (q (w 0x160c2308b3913aa 0x3c3e687c10846 0x31c0b980eb0f2e 0x4274800d1aca) (w 0x5403a80050f3e 0x3ac3e687c10f8a 0x346b280c702e6 0x143cf800109d2)) (q (w 0x1ac027400180ea 0x2cbc6b2800102fa 0x143e0800d001e 0x7d46b8400180ea) (w 0x162c5808304c2 0x369462f829d0401 0x6242c58083000a 0x473340059a12)))) (q (q (q (w 0x3e000892a801b 0x8145368c1d04f5 0x25ac337804104c6 0x15ac00080391a76) (w 0x24006800f068a 0x1c5417c8172802b 0xb3447487550172 0x3a41af835d0366)) (q (w 0x25ac33783c104c6 0x3c1a280391a76 0x43ab8747001a 0x439d400d802a) (w 0x3603a800d001f 0x439e89750321 0x399c0d14015801a 0x7e49c801b8002))) (q (q (w 0x7a010c0010345 0x197c3a6401f801a 0x31c0008e670e86 0x9e1d784e900ea) (w 0x7a014c0010e8d 0x3c0068015004e 0x3ec359400d80ea 0x22a42b680bf0012)) (q (w 0x180c1a281b3133e 0x180c22b8d650072 0x340400d40099aca 0x54015801a802b) (w 0xd12004c0390012 0xe0c0008e671a76 0x2e416a8172802b 0x23cc1e681b50366))))) (q (q (q (q (w 0x68c337897504c6 0x340c386f505b6 0x24ac00a85810072 0x2402080010eaa) (w 0xfa4008818c803f 0x98c479801d038a 0x7c010866f12ea 0xe4006800100ea)) (q (w 0x2402080150b02 0x7e04487148023 0x26c4479851318dd 0x61c474820f06b2) (w 0x343aa80d3003e 0xb7400887570782 0x2413180150b02 0x1d401c801b0cde))) (q (q (w 0x415e80130002 0x2400a858105ba 0x73468440098052 0x466498d08801b) (w 0x342200dcc511a11 0x244c684401f8aca 0x9e2268d088043 0x3422014c8f31a11)) (q (w 0x884022402b822a 0x7600e8d088067 0x342201ac0591a11 0x1cc68440378a16) (w 0xee0648d088073 0x1cda01ec00b00b5 0x1d1c0ae80050202 0x44b589750002)))) (q (q (q (w 0xb74004803d0196 0x172002c015007e 0xf430480010066 0x1d400780050012) (w 0x161a98dd08003 0x1cf2004c0430039 0x292007c0010006 0x25aa00acd650c06)) (q (w 0x63c00a8001000e 0x400181a2800f 0x40018e671a02 0x89c00380ce802b) (w 0x5400080031256 0x1e00080031cce 0x1cfa00ac0010005 0x4f200ec0010006))) (q (q (w 0x144c62185ad0826 0x1040148677004e 0xc0d9800700ae 0xc4ba8d3b0002) (w 0x24438a80b70002 0x63c4ba800917d2 0x400182a906a6 0x260078007003a)) (q (w 0x34ea013c09d0ea9 0xc7338027019e 0x1c00e82bd0002 0x399c1f040098012) (w 0x400180278e9e 0x260048007057a 0xf61c1802982ce 0xf400080031a75))))))))) (q (q (q (q (q (w 0x18242e48068807b 0xf42c082a90052 0x1d5a014c18f000e 0xc00482a9000a) (w 0xec4ba40058002 0xcc0ae8be9140a 0x74002800e8067 0x1c00482a90066)) (q (w 0x1600080030052 0x1e00280150e75 0xb4004cd3b0045 0x3e0008003000e) (w 0x2600080030011 0x3e0078ef5000d 0x5ca011c67b0851 0x1d5404a803900aa))) (q (q (w 0x40018747001e 0x1d52003c1b3000e 0x101400380298142 0xc3a187510e8e) (w 0x3c0008d65003a 0xd14067889c800f 0x3c73380071272 0x10140144007802a)) (q (w 0x1d0c3a887471cce 0x400380150e7e 0xc44e4007801e 0x24a402e40158002) (w 0x3c49680070016 0x22003c0010006 0x2600080031cce 0xc00ec1510e75)))) (q (q (q (w 0xa1c014c0050002 0x3c3a187550bee 0xb600080030012 0x1874255837b0145) (w 0x1d5c1a2830f1252 0x25d439f873d0eaa 0xce00780010006 0x24a2009c00f0025)) (q (w 0xb401980130062 0xc39d80090c26 0x372009c0050002 0x9ac01283ff0276) (w 0x3274621841917d6 0x4c078802f05d2 0x2430981c91cce 0x1cec3aa80070e8e))) (q (q (w 0x4e0008003000a 0x1cec30980310065 0x24a43aa85f7000a 0x1d0c014857f068a) (w 0xc0048e67001e 0x106c03240258002 0x2f5c35e81d10ed2 0x15fc1a28929004a)) (q (w 0x184c2c08e670052 0x1c00980098012 0xc3a180050e76 0x72009c00f0002) (w 0x614004401d800a 0x1439d80070026 0x3c00080030e86 0x1cec30c85208013))))) (q (q (q (q (w 0xd140038057000a 0x4001800f12e6 0x18640114013802a 0x1d1c2038017068a) (w 0x1d0c002873b0eaa 0x3c4b980150da6 0x5600480010006 0x6c0cd8047003d)) (q (w 0x8401a80110116 0x3c07a802b00fe 0x1cec00680070b02 0x1d1c20380dd000a) (w 0x1b4c00787430eaa 0x5400080030012 0xdc01a85208023 0x1cfc007812b047e))) (q (q (w 0x3400385810002 0x4440480050e76 0xc00a80090e7e 0x22143a740078002) (w 0x1c00787430e7a 0xc00486d30e7e 0x7400940078002 0x1902004c0010006)) (q (w 0x3c06b400d9012 0x7f400c8d52801f 0x17dc494874f01ea 0x1439d8755001e) (w 0x1cf439f8715061a 0x3400080031cce 0x1cf400387150012 0x1600080030e7e)))) (w 0x140058929004d 0x80030012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  intro h79 h93 h95 h97 h109 h111 h112 h117 h124 h125 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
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
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2383728 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4110,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1052,Z2013,(R u63 Z3030 63)⟩,⟨Z333,Z1248,Z2229,(R u63 Z3269 63)⟩,⟨(R Z563 u79 79),(R Z1469 u157 157),Z2600,Z3928⟩,⟨Z796,Z1778,(R u127 Z2837 127),Z4017⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4137 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,(R Z2061 u112 112),Z3081⟩,⟨Z393,(R u82 Z1329 82),(R (R u109 Z2324 109) u111 111),Z3495⟩,⟨Z612,Z1540,Z2641,Z3949⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),Z2898,Z4035⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4155,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1184,(R u34 Z2125 34),(R Z3201 u190 190)⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),(R u109 Z2365 109),Z3774⟩,⟨Z703,(R u63 Z1572 63),Z2683,(R Z3967 u79 79)⟩,⟨Z948,Z1905,Z2946,(R (R Z4056 u93 93) u112 112)⟩⟩,⟨⟨Z282,Z1216,(R Z2195 u171 171),(R u63 Z3238 63)⟩,⟨Z518,Z1411,(R Z2460 u176 176),Z3907⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),Z2794,Z3988⟩,⟨(R u18 Z985 18),(R Z1982 u167 167),Z2972,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4115 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1081 18),Z2021,(R u63 Z3037 63)⟩,⟨(R Z347 u79 79),(R Z1282 u93 93),Z2240,(R u63 Z3273 63)⟩,⟨Z593,Z1500,(R Z2616 u179 179),Z3934⟩,⟨Z817,Z1789,(R u127 Z2850 127),Z4022⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4141,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1153 u151 151),(R Z2086 u45 45),(R Z3094 u188 188)⟩,⟨Z401,Z1341,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3602⟩,⟨Z616,Z1546,Z2645,Z3955⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R Z2907 u128 128),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4159 u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1191,(R u98 Z2151 98),Z3223⟩,⟨(R u65 Z452 65),(R Z1392 u95 95),(R u63 Z2388 63),Z3854⟩,⟨Z715,(R Z1629 u160 160),(R Z2699 u124 124),(R Z3973 u79 79)⟩,⟨Z952,(R u98 Z1936 98),Z2958,(R Z4061 u93 93)⟩⟩,⟨⟨(R Z296 u66 66),Z1223,Z2200,(R u63 Z3242 63)⟩,⟨Z529,Z1423,(R (R Z2537 u97 97) u117 117),(R Z3913 u117 117)⟩,⟨Z783,(R u34 (R Z1729 u2 2) 34),(R Z2804 u117 117),(R Z3999 u112 112)⟩,⟨(R u82 Z1000 82),Z1987,Z2998,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4120,Z88,Z88⟩,(R u82 Z1109 82),Z2041,(R u127 Z3061 127)⟩,⟨(R Z352 u79 79),Z1288,Z2258,Z3319⟩,⟨Z598,Z1507,Z2624,(R Z3938 u124 124)⟩,⟨(R (R Z827 u79 79) u112 112),(R Z1794 u97 97),Z2869,Z4027⟩⟩,⟨⟨⟨Z175,Z4146,Z175,Z175⟩,Z1162,(R u109 Z2097 109),(R u63 Z3128 63)⟩,⟨Z405,(R Z1366 u155 155),Z2343,Z3635⟩,⟨Z630,(R u63 Z1557 63),Z2653,(R Z3959 u124 124)⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),Z2912,Z4046⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4163 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1202,(R u98 Z2158 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z497,Z1398,(R u63 Z2401 63),Z3896⟩,⟨Z721,Z1644,(R Z2721 u181 181),(R Z3977 u79 79)⟩,⟨Z963,(R u98 Z1943 98),Z2962,Z4067⟩⟩,⟨⟨Z308,Z1227,Z2211,(R u63 Z3246 63)⟩,⟨Z546,Z1432,(R u34 (R u18 Z2557 18) 34),Z3917⟩,⟨Z787,(R u98 Z1739 98),(R u63 Z2814 63),(R Z4007 u117 117)⟩,⟨(R u82 Z1011 82),Z1997,(R Z3015 u124 124),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4133 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1119 82),Z2053,Z3073⟩,⟨Z387,(R u82 Z1322 82),(R u109 Z2309 109),Z3412⟩,⟨Z607,Z1516,Z2633,Z3943⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),(R Z2884 u184 184),Z4031⟩⟩,⟨⟨⟨Z187,(R Z4150 u124 124),Z187,Z187⟩,(R Z1179 u95 95),Z2106,Z3177⟩,⟨(R u65 Z437 65),Z1375,(R u109 Z2361 109),Z3651⟩,⟨(R (R Z665 u79 79) u93 93),(R u63 Z1566 63),Z2670,(R Z3963 u79 79)⟩,⟨Z926,Z1882,(R Z2938 u185 185),(R Z4050 u93 93)⟩⟩,⟨⟨⟨Z275,(R Z4167 u124 124),Z275,Z275⟩,Z1212,Z2170,(R u63 Z3234 63)⟩,⟨(R Z510 u66 66),Z1403,Z2450,Z3901⟩,⟨(R Z748 u143 143),(R (R Z1654 u95 95) u128 128),Z2755,Z3982⟩,⟨Z967,(R u98 Z1950 98),Z2966,Z4072⟩⟩,⟨⟨Z320,Z1231,(R Z2219 u111 111),(R u63 Z3265 63)⟩,⟨Z558,(R Z1446 u124 124),(R u98 (R u82 Z2586 82) 98),Z3922⟩,⟨Z792,Z1763,(R u63 Z2821 63),Z4012⟩,⟨Z1027,(R Z2008 u111 111),(R u63 Z3023 63),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4111,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1071 u93 93) u117 117),Z2016,(R u63 Z3031 63)⟩,⟨Z336,Z1264,Z2230,(R u63 Z3270 63)⟩,⟨(R Z564 u79 79),(R Z1470 u157 157),Z2603,Z3929⟩,⟨Z797,Z1779,(R u127 Z2840 127),(R Z4018 u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4138 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1139,(R Z2062 u112 112),Z3083⟩,⟨Z395,(R u82 Z1331 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3496⟩,⟨Z613,Z1541,Z2642,Z3950⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),Z2901,Z4036⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4156 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1187,(R u34 Z2128 34),Z3220⟩,⟨(R u65 Z447 65),(R Z1389 u95 95),Z2374,Z3794⟩,⟨Z705,(R u63 Z1573 63),Z2692,(R Z3969 u79 79)⟩,⟨Z949,(R u34 Z1911 34),Z2947,(R Z4058 u93 93)⟩⟩,⟨⟨Z287,Z1217,(R Z2196 u171 171),(R u63 Z3239 63)⟩,⟨Z519,Z1412,Z2488,(R Z3909 u112 112)⟩,⟨Z780,(R u34 (R u1 Z1666 1) 34),Z2795,Z3993⟩,⟨(R u82 Z997 82),(R Z1983 u167 167),Z2977,(R Z4077 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4117,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1103 82),Z2028,(R u127 Z3055 127)⟩,⟨(R Z348 u79 79),(R Z1283 u93 93),Z2241,(R u63 Z3274 63)⟩,⟨Z594,Z1502,(R Z2619 u179 179),(R Z3935 u117 117)⟩,⟨Z820,Z1790,(R u127 Z2852 127),Z4023⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1154 u151 151),(R u109 Z2091 109),(R Z3096 u188 188)⟩,⟨Z402,Z1344,Z2329,Z3613⟩,⟨Z617,(R Z1547 u93 93),Z2646,(R Z3956 u117 117)⟩,⟨(R u82 Z909 82),(R u98 Z1838 98),(R Z2909 u128 128),Z4043⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4160 u117 117) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1192,(R u98 Z2152 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z455,(R Z1393 u95 95),(R u63 Z2390 63),Z3866⟩,⟨Z718,(R Z1630 u160 160),Z2704,(R Z3974 u79 79)⟩,⟨Z960,(R u98 Z1937 98),(R Z2959 u125 125),(R Z4062 u93 93)⟩⟩,⟨⟨(R Z298 u66 66),Z1224,Z2204,(R u63 Z3243 63)⟩,⟨Z531,Z1425,(R Z2538 u97 97),Z3914⟩,⟨Z784,(R u98 Z1735 98),Z2806,(R Z4000 u112 112)⟩,⟨(R u82 Z1007 82),Z1988,Z3010,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4121,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1113 82),Z2043,(R u127 Z3062 127)⟩,⟨Z362,(R u18 Z1299 18),(R (R Z2270 u112 112) u124 124),Z3325⟩,⟨Z599,Z1509,Z2629,Z3939⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1795 u97 97),(R Z2880 u184 184),Z4028⟩⟩,⟨⟨⟨Z176,Z4147,Z176,Z176⟩,(R Z1176 u95 95),Z2100,(R u63 Z3135 63)⟩,⟨Z406,(R Z1367 u155 155),Z2344,Z3639⟩,⟨Z632,(R u63 Z1560 63),Z2654,Z3960⟩,⟨(R u82 (R Z916 u66 66) 82),Z1850,(R Z2933 u185 185),Z4047⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4164,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1205,(R u98 Z2160 98),(R Z3229 u128 128)⟩,⟨Z498,Z1399,(R u63 Z2402 63),(R Z3897 u79 79)⟩,⟨Z722,Z1646,(R Z2722 u181 181),(R Z3978 u79 79)⟩,⟨Z964,(R u98 Z1944 98),(R Z2963 u125 125),Z4068⟩⟩,⟨⟨Z309,Z1228,Z2212,(R (R u63 Z3247 63) u191 191)⟩,⟨Z547,Z1437,(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨Z789,(R u98 Z1742 98),(R u63 Z2815 63),(R Z4008 u117 117)⟩,⟨(R u82 Z1012 82),Z2003,(R Z3017 u124 124),(R Z4099 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4134 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1120 82),Z2056,Z3074⟩,⟨Z388,(R u82 Z1323 82),(R u109 Z2311 109),Z3488⟩,⟨Z608,Z1525,Z2636,Z3944⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),Z2888,(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4152,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1180 u95 95),(R u109 Z2109 109),(R Z3198 u190 190)⟩,⟨(R u65 Z440 65),Z1376,(R u109 Z2362 109),Z3697⟩,⟨Z671,(R u63 Z1568 63),Z2671,(R Z3964 u79 79)⟩,⟨Z935,(R u109 Z1887 109),Z2940,(R Z4051 u93 93)⟩⟩,⟨⟨Z276,Z1213,Z2180,(R u63 Z3235 63)⟩,⟨Z512,Z1404,(R Z2456 u176 176),(R Z3902 u93 93)⟩,⟨(R Z749 u143 143),(R (R Z1655 u95 95) u128 128),Z2756,Z3984⟩,⟨Z970,Z1955,Z2968,Z4073⟩⟩,⟨⟨Z329,Z1234,(R Z2221 u111 111),(R u63 Z3266 63)⟩,⟨(R Z559 u79 79),Z1456,(R u98 (R u82 Z2587 82) 98),Z3923⟩,⟨Z793,Z1768,(R u63 Z2823 63),(R Z4013 u124 124)⟩,⟨Z1032,(R Z2009 u111 111),(R u63 Z3024 63),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4112 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1074 u93 93) u117 117),Z2019,(R u63 Z3035 63)⟩,⟨Z342,Z1265,Z2233,(R u63 Z3271 63)⟩,⟨Z565,(R Z1471 u157 157),Z2606,(R Z3931 u112 112)⟩,⟨Z814,Z1780,(R u127 Z2841 127),Z4019⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4139 u112 112) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1148,(R Z2063 u112 112),(R Z3092 u188 188)⟩,⟨Z399,(R u82 Z1332 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3500⟩,⟨Z614,Z1542,Z2643,(R Z3952 u112 112)⟩,⟨(R u82 Z903 82),(R u98 Z1829 98),Z2904,Z4038⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4157,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1189,(R u98 Z2145 98),Z3221⟩,⟨(R u65 Z449 65),(R Z1390 u95 95),Z2375,Z3799⟩,⟨Z713,Z1606,(R Z2695 u124 124),(R Z3970 u79 79)⟩,⟨Z950,(R u34 Z1916 34),Z2948,(R Z4059 u93 93)⟩⟩,⟨⟨Z288,Z1218,Z2198,(R u63 Z3240 63)⟩,⟨Z522,Z1413,Z2499,Z3911⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),Z2799,Z3994⟩,⟨(R u82 Z998 82),(R Z1984 u167 167),Z2978,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4118,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1107 82),Z2031,(R u127 Z3056 127)⟩,⟨(R Z350 u79 79),(R Z1286 u93 93),Z2242,Z3317⟩,⟨Z595,Z1503,(R Z2620 u179 179),Z3936⟩,⟨(R (R Z825 u79 79) u112 112),Z1791,(R Z2855 u117 117),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4143 u117 117),Z139,Z139⟩,(R Z1155 u151 151),Z2093,(R u63 Z3125 63)⟩,⟨Z403,(R Z1363 u155 155),Z2341,Z3632⟩,⟨Z618,(R Z1548 u93 93),Z2647,Z3957⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),(R Z2910 u128 128),Z4044⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4161 u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1196,(R u98 Z2154 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z484 u2 2),Z1394,(R u63 Z2392 63),Z3868⟩,⟨Z719,(R Z1631 u160 160),Z2709,(R Z3975 u79 79)⟩,⟨Z961,(R u98 Z1938 98),(R Z2960 u125 125),(R (R Z4063 u93 93) u124 124)⟩⟩,⟨⟨Z300,Z1225,Z2205,(R u63 Z3244 63)⟩,⟨Z541,Z1426,(R (R Z2539 u97 97) u117 117),Z3915⟩,⟨Z785,(R u98 Z1736 98),(R u63 Z2808 63),Z4005⟩,⟨(R u82 Z1008 82),Z1991,(R Z3012 u124 124),(R Z4093 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4122 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1114 82),Z2044,(R u127 Z3063 127)⟩,⟨Z373,(R u82 Z1316 82),(R (R Z2275 u112 112) u124 124),Z3327⟩,⟨Z601,Z1510,Z2630,(R Z3940 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1796 u97 97),(R Z2881 u184 184),(R Z4029 u117 117)⟩⟩,⟨⟨⟨Z184,Z4148,Z184,Z184⟩,(R Z1177 u95 95),(R u109 Z2102 109),(R u63 Z3137 63)⟩,⟨(R u1 Z417 1),Z1369,Z2345,Z3641⟩,⟨(R u109 Z651 109),(R u63 Z1562 63),Z2664,(R Z3961 u79 79)⟩,⟨Z917,Z1852,(R Z2934 u185 185),(R Z4048 u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4165 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1210,(R u98 Z2161 98),(R u63 Z3232 63)⟩,⟨Z501,Z1400,Z2440,Z3899⟩,⟨Z723,Z1649,(R Z2726 u181 181),(R (R Z3979 u79 79) u124 124)⟩,⟨Z965,(R u98 Z1948 98),(R Z2964 u125 125),(R Z4070 u112 112)⟩⟩,⟨⟨Z310,Z1229,(R Z2217 u111 111),(R u127 Z3257 127)⟩,⟨Z548,(R Z1442 u124 124),(R u98 (R u82 Z2577 82) 98),(R Z3919 u79 79)⟩,⟨Z790,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2817 63),Z4010⟩,⟨Z1021,(R Z2005 u111 111),Z3018,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4135 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1121 82),(R Z2058 u112 112),Z3075⟩,⟨Z389,(R u82 Z1325 82),(R u109 Z2320 109),Z3489⟩,⟨Z610,Z1538,Z2639,(R Z3945 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z2895,Z4033⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4153 u117 117),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1181 u95 95),(R Z2114 u97 97),(R Z3199 u190 190)⟩,⟨(R u65 Z441 65),Z1381,(R u109 Z2363 109),Z3745⟩,⟨Z700,(R u63 Z1569 63),Z2679,(R (R Z3965 u79 79) u93 93)⟩,⟨Z936,(R u109 Z1893 109),Z2941,(R Z4053 u93 93)⟩⟩,⟨⟨Z277,Z1214,(R Z2191 u171 171),(R u63 Z3236 63)⟩,⟨Z513,Z1406,(R Z2458 u176 176),Z3903⟩,⟨Z777,(R (R Z1656 u95 95) u128 128),Z2757,(R Z3986 u93 93)⟩,⟨(R u18 Z972 18),Z1958,Z2969,(R Z4074 u117 117)⟩⟩,⟨⟨Z330,Z1235,(R Z2222 u111 111),(R u63 Z3267 63)⟩,⟨(R Z560 u79 79),Z1457,Z2594,(R Z3924 u93 93)⟩,⟨Z794,Z1769,(R u63 Z2824 63),(R Z4014 u124 124)⟩,⟨Z1038,(R Z2010 u111 111),(R u63 Z3025 63),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4113,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,Z2020,(R u63 Z3036 63)⟩,⟨Z345,Z1277,Z2236,(R u63 Z3272 63)⟩,⟨(R Z588 u140 140),(R Z1473 u157 157),(R Z2615 u179 179),Z3933⟩,⟨Z815,Z1781,(R u127 Z2849 127),Z4020⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4140 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1151 u151 151),Z2064,(R Z3093 u188 188)⟩,⟨Z400,Z1337,(R (R u109 Z2327 109) u125 125),Z3546⟩,⟨Z615,Z1545,Z2644,Z3954⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),(R Z2906 u128 128),Z4039⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4158 u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1190,(R u98 Z2148 98),Z3222⟩,⟨(R u65 Z450 65),Z1391,(R Z2381 u112 112),Z3823⟩,⟨Z714,Z1607,(R Z2697 u124 124),(R (R Z3972 u79 79) u112 112)⟩,⟨Z951,(R u98 Z1932 98),Z2954,(R (R Z4060 u93 93) u117 117)⟩⟩,⟨⟨Z293,Z1222,Z2199,(R u63 Z3241 63)⟩,⟨Z525,Z1421,Z2512,Z3912⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),(R Z2802 u117 117),Z3996⟩,⟨(R u82 Z999 82),Z1985,Z2997,Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4119 u117 117),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1108 82),Z2040,(R u127 Z3057 127)⟩,⟨(R Z351 u79 79),(R Z1287 u93 93),Z2253,Z3318⟩,⟨Z596,Z1504,Z2623,Z3937⟩,⟨(R (R Z826 u79 79) u112 112),Z1792,Z2859,Z4026⟩⟩,⟨⟨⟨Z172,(R Z4144 u117 117),Z172,Z172⟩,Z1161,(R u109 Z2096 109),(R u63 Z3126 63)⟩,⟨Z404,(R Z1364 u155 155),Z2342,Z3633⟩,⟨Z621,(R Z1551 u93 93),Z2652,Z3958⟩,⟨(R u82 Z912 82),(R u98 Z1840 98),(R Z2911 u128 128),(R Z4045 u117 117)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4162,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1197,(R u98 Z2157 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z486,Z1395,(R u63 Z2399 63),Z3895⟩,⟨Z720,Z1643,Z2713,(R (R Z3976 u79 79) u117 117)⟩,⟨Z962,(R u98 Z1942 98),(R Z2961 u125 125),(R Z4064 u93 93)⟩⟩,⟨⟨Z305,Z1226,Z2210,(R u63 Z3245 63)⟩,⟨Z542,Z1428,(R u34 (R u18 Z2551 18) 34),(R Z3916 u124 124)⟩,⟨Z786,(R u98 Z1737 98),(R u63 Z2811 63),Z4006⟩,⟨(R u82 Z1009 82),Z1996,(R Z3013 u124 124),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4123,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1115 82),Z2047,(R Z3068 u124 124)⟩,⟨Z382,(R u82 Z1319 82),(R u109 Z2307 109),Z3328⟩,⟨Z605,Z1513,Z2632,Z3942⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,(R Z2883 u184 184),Z4030⟩⟩,⟨⟨⟨Z185,(R Z4149 u124 124),Z185,Z185⟩,Z1178,(R u109 Z2103 109),(R u63 Z3139 63)⟩,⟨(R u65 Z434 65),Z1370,(R Z2354 u45 45),Z3644⟩,⟨(R u109 Z653 109),(R u63 Z1563 63),Z2665,(R Z3962 u79 79)⟩,⟨Z924,(R u109 Z1880 109),(R Z2935 u185 185),Z4049⟩⟩,⟨⟨⟨Z244,Z4166,Z244,Z244⟩,Z1211,Z2166,(R u63 Z3233 63)⟩,⟨(R Z509 u66 66),Z1401,Z2448,Z3900⟩,⟨(R Z747 u143 143),(R Z1653 u95 95),Z2753,(R Z3980 u79 79)⟩,⟨Z966,(R u98 Z1949 98),Z2965,Z4071⟩⟩,⟨⟨Z317,Z1230,(R Z2218 u111 111),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128)⟩,⟨Z554,(R Z1444 u124 124),(R u98 (R u82 Z2583 82) 98),Z3921⟩,⟨Z791,Z1746,(R u63 Z2820 63),Z4011⟩,⟨Z1023,(R Z2006 u111 111),(R u63 Z3019 63),(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4136 u112 112) u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1126,(R Z2059 u112 112),Z3079⟩,⟨Z391,(R u82 Z1328 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3493⟩,⟨Z611,Z1539,Z2640,Z3946⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2897,(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z194,Z4154,Z194,Z194⟩,Z1182,Z2117,(R Z3200 u190 190)⟩,⟨(R u65 Z443 65),Z1387,(R u109 Z2364 109),Z3756⟩,⟨Z702,(R u63 Z1571 63),Z2680,(R Z3966 u79 79)⟩,⟨Z940,(R (R Z1901 u97 97) u117 117),Z2942,(R Z4054 u93 93)⟩⟩,⟨⟨Z281,Z1215,(R Z2193 u171 171),(R u63 Z3237 63)⟩,⟨Z517,Z1407,(R Z2459 u176 176),Z3906⟩,⟨Z778,(R (R Z1657 u95 95) u128 128),Z2793,Z3987⟩,⟨(R u18 Z974 18),Z1968,Z2971,Z4075⟩⟩,⟨⟨Z332,Z1245,Z2223,(R u63 Z3268 63)⟩,⟨(R Z561 u79 79),Z1467,Z2596,Z3925⟩,⟨Z795,Z1777,(R u63 Z2826 63),Z4016⟩,⟨Z1039,Z2011,(R u63 Z3029 63),(R Z4109 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
