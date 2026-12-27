import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2576071 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 114912858284177) (lf 15435874328) (lf 9518817198302440800262)) (node (lf 32437673615371) (lf 139103053652125) (lf 133052584837166) (lf 32437673615371)) (node (lf 12684992653) (lf 139104396091627) (lf 15704342618) (lf 12684992653)) (node (lf 1450145) (lf 8255332411) (lf 1450145) (lf 1450145))) (node (node (lf 13355901063) (lf 1089988771796639938) (lf 126454307012636) (lf 13355901063)) (node (lf 423355959239426062) (lf 1843297) (lf 13087752250) (lf 423355959239426062)) (node (lf 16174686381) (lf 1925295) (lf 16913309820) (lf 16174686381)) (node (lf 1876173) (lf 1139544861982818492) (lf 1876173) (lf 1876173))) (node (node (lf 25840603750407) (lf 118211661586583) (lf 15435874334) (lf 25840603750407)) (node (lf 123156108116112) (lf 106994141352965631956762658) (lf 1597530) (lf 123156108116112)) (node (lf 64874877435942) (lf 4501537042520553046066) (lf 64874877435942) (lf 64874877435942)) (node (lf 14027399305) (lf 3162467) (lf 14027399305) (lf 14027399305))) (node (node (lf 14161240211) (lf 15101272265) (lf 15704809578) (lf 14161240211)) (node (lf 95668720124038) (lf 1908841) (lf 128656685744206) (lf 95668720124038)) (node (lf 102816283967642) (lf 7986896983) (lf 102816283967642) (lf 102816283967642)) (node (lf 423382350740144198) (lf 128652524994576) (lf 423382350740144198) (lf 423382350740144198)))) (node (node (node (lf 1597575) (lf 123709085556881) (lf 16912449560) (lf 1597575)) (node (lf 85772310036618) (lf 1135030266232406172) (lf 1597494) (lf 85772310036618)) (node (lf 26391433527334) (lf 139104396091597) (lf 15369764960) (lf 26391433527334)) (node (lf 811075) (lf 4722929499901061333084) (lf 811075) (lf 811075))) (node (node (lf 10403045515) (lf 14564368595) (lf 138548935098396) (lf 10403045515)) (node (lf 18144022470673) (lf 4722803383716452892704) (lf 123157785346106) (lf 18144022470673)) (node (lf 1466419) (lf 1080992568866095278) (lf 138553901154406) (lf 1466419)) (node (lf 56630687948871) (lf 1007735) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 113809185431687) (lf 118761685827734) (lf 16912449566) (lf 113809185431687)) (node (lf 1368227) (lf 827491) (lf 15436636262) (lf 1368227)) (node (lf 1531963) (lf 134706483585203) (lf 1531963) (lf 1531963)) (node (lf 1663051) (lf 9663922192) (lf 1663051) (lf 1663051))) (node (node (lf 17044108140563) (lf 4501428942383386017818) (lf 11677384750) (lf 17044108140563)) (node (lf 129205167038635) (lf 1080992019110461640) (lf 14362034262) (lf 129205167038635)) (node (lf 68723570860061) (lf 7986667575) (lf 68723570860061) (lf 68723570860061)) (node (lf 14027448519) (lf 10469212184) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 1335443) (lf 132506252353681) (lf 10469425180) (lf 1335443)) (node (lf 121506840682651) (lf 6510338127) (lf 15033172022) (lf 121506840682651)) (node (lf 792729753094504590) (lf 9298240007368016167116) (lf 133055940280416) (lf 792729753094504590)) (node (lf 1859779) (lf 139104664527069) (lf 1859779) (lf 1859779))) (node (node (lf 86321394720907) (lf 16443449557) (lf 12482723870) (lf 86321394720907)) (node (lf 53328528793617) (lf 123709622460577) (lf 131953878499386) (lf 53328528793617)) (node (lf 133603213598867) (lf 576522881690370096) (lf 133057014022256) (lf 133603213598867)) (node (lf 118211393151111) (lf 8658067553) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 7674566190327676371080) (lf 53332287332377) (lf 12483584058) (lf 7674566190327676371080)) (node (lf 10773348927599370633250) (lf 2007269) (lf 16107724912) (lf 10773348927599370633250)) (node (lf 549472143847866394) (lf 133605831098546) (lf 549472143847866394) (lf 549472143847866394)) (node (lf 14027432139) (lf 102264245534736) (lf 14027432139) (lf 14027432139))) (node (node (lf 47832447000599) (lf 68725718605853) (lf 113261375242286) (lf 47832447000599)) (node (lf 8633859947400709554314) (lf 549498535348355114) (lf 126458199326806) (lf 8633859947400709554314)) (node (lf 139100906021037) (lf 1908953) (lf 139100906021037) (lf 139100906021037)) (node (lf 53331750412305) (lf 442392) (lf 53331750412305) (lf 53331750412305)))) (node (node (node (lf 10134560903) (lf 1728595) (lf 117658213859356) (lf 10134560903)) (node (lf 17044242358287) (lf 6376087583) (lf 15704342582) (lf 17044242358287)) (node (lf 62125695688721) (lf 1974479) (lf 16107044965) (lf 62125695688721)) (node (lf 1679561) (lf 139104597410012) (lf 1679561) (lf 1679561))) (node (node (lf 25840603766799) (lf 4353854988144777773126) (lf 14362001438) (lf 25840603766799)) (node (lf 10805813393) (lf 123709555343520) (lf 13826023502) (lf 10805813393)) (node (lf 30239992635415) (lf 132507057856721) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564270279) (lf 3326211) (lf 14564270279) (lf 14564270279))) (node (node (lf 10403111059) (lf 123709622509769) (lf 14362632278) (lf 10403111059)) (node (lf 1368103) (lf 15638257891) (lf 13825163342) (lf 1368103)) (node (lf 103916399648923) (lf 139104664576213) (lf 103916399648923) (lf 103916399648923)) (node (lf 15906513101) (lf 9664413712) (lf 15906513101) (lf 15906513101))) (node (node (lf 32437673631771) (lf 139103322218701) (lf 15369355310) (lf 32437673631771)) (node (lf 15906218155) (lf 1062978719843958954) (lf 138552827412566) (lf 15906218155)) (node (lf 16980091037) (lf 8389615707) (lf 16980091037) (lf 16980091037)) (node (lf 123709085573325) (lf 14362001432) (lf 123709085573325) (lf 123709085573325))))) (node (node (node (node (lf 1138823) (lf 132506252353743) (lf 15704342552) (lf 1138823)) (node (lf 50031738740763) (lf 1135030266232471756) (lf 138550143057966) (lf 50031738740763)) (node (lf 15906349229) (lf 132507057873101) (lf 16107044954) (lf 15906349229)) (node (lf 12617908384) (lf 8255266907) (lf 12617908384) (lf 12617908384))) (node (node (lf 13422895238) (lf 963886882651390098) (lf 128653330300956) (lf 13422895238)) (node (lf 423355409148067854) (lf 4722803383716721393744) (lf 113262180548666) (lf 423355409148067854)) (node (lf 132503030833297) (lf 1892559) (lf 128658296356966) (lf 132503030833297)) (node (lf 1876181) (lf 1056891) (lf 1876181) (lf 1876181))) (node (node (lf 43433863667727) (lf 118761685926086) (lf 15704342558) (lf 43433863667727)) (node (lf 319523) (lf 133606435250403) (lf 15033983072) (lf 319523)) (node (lf 64874877435926) (lf 4501537042520552914994) (lf 64874877435926) (lf 64874877435926)) (node (lf 15638143177) (lf 3187075) (lf 15638143177) (lf 15638143177))) (node (node (lf 14161436819) (lf 4501428942933745877066) (lf 16107462768) (lf 14161436819)) (node (lf 1400875) (lf 16175145191) (lf 131955220676686) (lf 1400875)) (node (lf 1548349) (lf 7986896951) (lf 1548349) (lf 1548349)) (node (lf 423382350740144142) (lf 131951059927056) (lf 423382350740144142) (lf 423382350740144142)))) (node (node (node (lf 1204363) (lf 132506252353737) (lf 10469228572) (lf 1204363)) (node (lf 102264984453258) (lf 1135028616360984732) (lf 13825065014) (lf 102264984453258)) (node (lf 26391433527310) (lf 139104396091565) (lf 126458870415456) (lf 26391433527310)) (node (lf 1630403) (lf 4722929499901061201980) (lf 1630403) (lf 1630403))) (node (node (lf 11476787339) (lf 14832804051) (lf 1335326) (lf 11476787339)) (node (lf 53328528793629) (lf 123709890961617) (lf 15369453626) (lf 53328528793629)) (node (lf 32439284441139) (lf 1974385) (lf 131957099724906) (lf 32439284441139)) (node (lf 118211393167559) (lf 1007711) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 927820697673220230) (lf 118211594469526) (lf 11678277678) (lf 927820697673220230)) (node (lf 1400995) (lf 1876195) (lf 15704342595) (lf 1400995)) (node (lf 67623924949019) (lf 134156727894226) (lf 67623924949019) (lf 67623924949019)) (node (lf 58829979639883) (lf 10939924496) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 17044108140551) (lf 1810525) (lf 102266258800686) (lf 17044108140551)) (node (lf 102816082649227) (lf 59930564976683) (lf 123159664394326) (lf 102816082649227)) (node (lf 12685107373) (lf 16443580633) (lf 12685107373) (lf 12685107373)) (node (lf 936862535504150670) (lf 245784) (lf 936862535504150670) (lf 936862535504150670)))) (node (node (node (lf 1597587) (lf 8855446076609906966728) (lf 102265050841116) (lf 1597587)) (node (lf 121508719763613) (lf 6510338079) (lf 827446) (lf 121508719763613)) (node (lf 1450033) (lf 8855504637150434525356) (lf 138553498501216) (lf 1450033)) (node (lf 11953940565911115726914) (lf 139104664527037) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 95118293082253) (lf 16443482325) (lf 548894) (lf 95118293082253)) (node (lf 18143888220177) (lf 123709823844560) (lf 133053390143546) (lf 18143888220177)) (node (lf 102266595197074) (lf 16175177961) (lf 138554572243056) (lf 102266595197074)) (node (lf 127008023044231) (lf 8657969249) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 7674638247921714299016) (lf 53332287234073) (lf 1597603) (lf 7674638247921714299016)) (node (lf 1417379) (lf 1892455) (lf 16241942642) (lf 1417379)) (node (lf 549472143847800858) (lf 2007157) (lf 549472143847800858) (lf 549472143847800858)) (node (lf 14832738507) (lf 13087408144) (lf 14832738507) (lf 14832738507))) (node (node (lf 47832447049751) (lf 68725987057693) (lf 117659421818926) (lf 47832447049751)) (node (lf 11879686315) (lf 549497984988561450) (lf 128657222615126) (lf 11879686315)) (node (lf 139100906021021) (lf 16376463576) (lf 139100906021021) (lf 139100906021021)) (node (lf 62127843434513) (lf 12482723864) (lf 62127843434513) (lf 62127843434513)))) (node (node (node (lf 10134610055) (lf 63228026216531) (lf 10469720092) (lf 10134610055)) (node (lf 3468132018089646800910) (lf 6376054863) (lf 16107044918) (lf 3468132018089646800910)) (node (lf 11879702701) (lf 1974447) (lf 16108003440) (lf 11879702701)) (node (lf 1745097) (lf 139104597409980) (lf 1745097) (lf 1745097))) (node (node (lf 43432789811215) (lf 4353854988144777773078) (lf 737310) (lf 43432789811215)) (node (lf 123705863938193) (lf 1013430876934635680) (lf 14362001475) (lf 123705863938193)) (node (lf 65424633258023) (lf 132507057660081) (lf 65424633258023) (lf 65424633258023)) (node (lf 15638012103) (lf 3178789) (lf 15638012103) (lf 15638012103))) (node (node (lf 12013723795) (lf 15101272279) (lf 1335386) (lf 12013723795)) (node (lf 30239724216359) (lf 128108608643271) (lf 123159127523406) (lf 30239724216359)) (node (lf 103366643826858) (lf 16980549845) (lf 103366643826858) (lf 103366643826858)) (node (lf 15906611405) (lf 123154966773776) (lf 15906611405) (lf 15906611405))) (node (node (lf 50029859676187) (lf 123709890863261) (lf 126455514972206) (lf 50029859676187)) (node (lf 12685025453) (lf 1941613) (lf 15033172058) (lf 12685025453)) (node (lf 139100905906333) (lf 8389615675) (lf 139100905906333) (lf 139100905906333)) (node (lf 114912858316945) (lf 737304) (lf 114912858316945) (lf 114912858316945))))) (node (node (node (node (lf 1204359) (lf 123709085573265) (lf 16107044888) (lf 1204359)) (node (lf 102814874558611) (lf 1008927826794610844) (lf 12482723894) (lf 102814874558611)) (node (lf 15906218125) (lf 139104127639757) (lf 16241279066) (lf 15906218125)) (node (lf 581699) (lf 8255266875) (lf 581699) (lf 581699))) (node (node (lf 5033385995) (lf 1089987672217763986) (lf 131951865233436) (lf 5033385995)) (node (lf 1318945) (lf 4722803383716721393696) (lf 117660227125306) (lf 1318945)) (node (lf 16174686353) (lf 1892527) (lf 131956831289446) (lf 16174686353)) (node (lf 1026937276964864194) (lf 1056887) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 96216999387275) (lf 118761685926038) (lf 16107044894) (lf 96216999387275)) (node (lf 417827) (lf 8634112179769926238370) (lf 1876163) (lf 417827)) (node (lf 64874877337622) (lf 134706483716307) (lf 64874877337622) (lf 64874877337622)) (node (lf 14564270217) (lf 9663873040) (lf 14564270217) (lf 14564270217))) (node (node (lf 14228299922) (lf 4501428942933745877018) (lf 16241680498) (lf 14228299922)) (node (lf 58827831894059) (lf 15638257865) (lf 133054732320846) (lf 58827831894059)) (node (lf 68723570860085) (lf 7986798679) (lf 68723570860085) (lf 68723570860085)) (node (lf 423382350740111374) (lf 133050571571216) (lf 423382350740111374) (lf 423382350740111374)))) (node (node (node (lf 1335435) (lf 123709085524113) (lf 10940022812) (lf 1335435)) (node (lf 1286173) (lf 6510338139) (lf 14362001462) (lf 1286173)) (node (lf 26391433494542) (lf 132507057627309) (lf 128657893703776) (lf 26391433494542)) (node (lf 1663171) (lf 4722929499900524331068) (lf 1663171) (lf 1663171))) (node (node (lf 11476885643) (lf 16443416787) (lf 11677319198) (lf 11476885643)) (node (lf 18144022437905) (lf 123709890961569) (lf 126456320278586) (lf 18144022437905)) (node (lf 32439284424723) (lf 576522881959002192) (lf 133056611369066) (lf 32439284424723)) (node (lf 127008023060679) (lf 70376932425822) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 927837190347636870) (lf 1777753) (lf 442403) (lf 927837190347636870)) (node (lf 1466531) (lf 1908965) (lf 15705071722) (lf 1466531)) (node (lf 67623924883483) (lf 134156727894194) (lf 67623924883483) (lf 67623924883483)) (node (lf 927853687049044106) (lf 95667175669776) (lf 927853687049044106) (lf 927853687049044106))) (node (node (lf 30238650343447) (lf 68725987057755) (lf 11677491246) (lf 30238650343447)) (node (lf 129205167055019) (lf 549498535348551754) (lf 14362124374) (lf 129205167055019)) (node (lf 12685107357) (lf 2007273) (lf 12685107357) (lf 12685107357)) (node (lf 1712209) (lf 1335320) (lf 1712209) (lf 1712209)))) (node (node (node (lf 873787397950750854) (lf 8265082710607389065360) (lf 13087506460) (lf 873787397950750854)) (node (lf 6936696433977169445004) (lf 6376087639) (lf 1876022) (lf 6936696433977169445004)) (node (lf 62125695688749) (lf 1974507) (lf 15436914790) (lf 62125695688749)) (node (lf 1679555) (lf 139104664395965) (lf 1679555) (lf 1679555))) (node (node (lf 112711552966797) (lf 14832803989) (lf 1597470) (lf 112711552966797)) (node (lf 53328528777241) (lf 123709823844512) (lf 138550948364346) (lf 53328528777241)) (node (lf 133053390676130) (lf 16175145169) (lf 138554706460786) (lf 133053390676130)) (node (lf 8486430125394151096454) (lf 3162371) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 7674638256168252850316) (lf 123709622509781) (lf 13825761358) (lf 7674638256168252850316)) (node (lf 1876141) (lf 65427989127207) (lf 16913031292) (lf 1876141)) (node (lf 549471593488007194) (lf 16980549875) (lf 549471593488007194) (lf 549471593488007194)) (node (lf 13758980237) (lf 113259361976336) (lf 13758980237) (lf 13758980237))) (node (node (lf 10134634630) (lf 139103322218709) (lf 11677679662) (lf 10134634630)) (node (lf 12684992683) (lf 15906726115) (lf 131955757547606) (lf 12684992683)) (node (lf 12684992669) (lf 8389615731) (lf 12684992669) (lf 12684992669)) (node (lf 62128917192781) (lf 1597464) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 13355835527) (lf 133605092925651) (lf 123155772080156) (lf 13355835527)) (node (lf 423355959239458838) (lf 6376054815) (lf 16241279030) (lf 423355959239458838)) (node (lf 11879702673) (lf 1925351) (lf 16242221170) (lf 11879702673)) (node (lf 1876169) (lf 139104597278908) (lf 1876169) (lf 1876169))) (node (node (lf 43433863553039) (lf 4353854988144777674774) (lf 15033171998) (lf 43433863553039)) (node (lf 15100813469) (lf 1859683) (lf 14362894422) (lf 15100813469)) (node (lf 65424633159703) (lf 1085497268139327664) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564335817) (lf 3350935) (lf 14564335817) (lf 14564335817))) (node (node (lf 14161207443) (lf 14564384969) (lf 15033720928) (lf 14161207443)) (node (lf 30239724199943) (lf 15638257863) (lf 15369617486) (lf 30239724199943)) (node (lf 103366643826842) (lf 1135041812513980628) (lf 103366643826842) (lf 103366643826842)) (node (lf 14832738445) (lf 15369109520) (lf 14832738445) (lf 14832738445))) (node (node (lf 50031738724379) (lf 139103322218653) (lf 128654538260526) (lf 50031738724379)) (node (lf 11879686285) (lf 68727060930667) (lf 1876058) (lf 11879686285)) (node (lf 1548465) (lf 8255332459) (lf 1548465) (lf 1548465)) (node (lf 123709085573321) (lf 15033171992) (lf 123709085573321) (lf 123709085573321))))) (node (node (node (node (lf 1335431) (lf 132506252353741) (lf 16241279000) (lf 1335431)) (node (lf 102814874558603) (lf 1135030266232471708) (lf 548918) (lf 102814874558603)) (node (lf 1433647) (lf 139104127639725) (lf 16912449626) (lf 1433647)) (node (lf 614467) (lf 8255135803) (lf 614467) (lf 614467))) (node (node (lf 11476770955) (lf 1089988771729391762) (lf 133051376877596) (lf 11476770955)) (node (lf 18144022470681) (lf 4722803383716721328160) (lf 12482986042) (lf 18144022470681)) (node (lf 1080961229026328720) (lf 1695919) (lf 133056342933606) (lf 1080961229026328720)) (node (lf 1630279) (lf 1056863) (lf 1630279) (lf 1630279))) (node (node (lf 96216999387271) (lf 972895731106496662) (lf 16241279006) (lf 96216999387271)) (node (lf 811043) (lf 8929260084949279064226) (lf 15435874371) (lf 811043)) (node (lf 531454995955236886) (lf 134706483716275) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15638012041) (lf 85771570872336) (lf 15638012041) (lf 15638012041))) (node (node (lf 1237015) (lf 4501428942933745811482) (lf 16912769148) (lf 1237015)) (node (lf 102816082665643) (lf 16175145161) (lf 138552290541646) (lf 102816082665643)) (node (lf 68723570860077) (lf 7986798647) (lf 68723570860077) (lf 68723570860077)) (node (lf 423381800648753166) (lf 138548129792016) (lf 423381800648753166) (lf 423381800648753166)))) (node (node (node (lf 1597579) (lf 132505178546321) (lf 95667980976156) (lf 1597579)) (node (lf 103914654638235) (lf 6510338135) (lf 737334) (lf 103914654638235)) (node (lf 25841342136334) (lf 139104127393965) (lf 131956428636256) (lf 25841342136334)) (node (lf 1728707) (lf 4612235521360850026556) (lf 1728707) (lf 1728707))) (node (node (lf 13624369291) (lf 14832836821) (lf 442398) (lf 13624369291)) (node (lf 53328528793625) (lf 123709890896033) (lf 128655343566906) (lf 53328528793625)) (node (lf 63225878470707) (lf 576522881958805552) (lf 138554169589866) (lf 63225878470707)) (node (lf 127008023109831) (lf 8658067569) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 6493974569610265067656) (lf 53332287348761) (lf 1335350) (lf 6493974569610265067656)) (node (lf 1859747) (lf 1941733) (lf 16107044931) (lf 1859747)) (node (lf 549472143847866410) (lf 134156727763122) (lf 549472143847866410) (lf 549472143847866410)) (node (lf 1053954476615417994) (lf 9664118800) (lf 1053954476615417994) (lf 1053954476615417994))) (node (node (lf 47830836387863) (lf 53332555816989) (lf 13087653934) (lf 47830836387863)) (node (lf 129205167022219) (lf 549498535348551722) (lf 15369683030) (lf 129205167022219)) (node (lf 16980091067) (lf 2007257) (lf 16980091067) (lf 16980091067)) (node (lf 62128917192783) (lf 11677319192) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 9597689991) (lf 8855378520966094717072) (lf 113260167282716) (lf 9597689991)) (node (lf 8117414157133615939724) (lf 6376087631) (lf 15435874358) (lf 8117414157133615939724)) (node (lf 62125695688745) (lf 1974503) (lf 15705350250) (lf 62125695688745)) (node (lf 1745091) (lf 139104127525053) (lf 1745091) (lf 1745091))) (node (node (lf 1171471) (lf 1761367) (lf 13825064990) (lf 1171471)) (node (lf 53328528744465) (lf 123709823778976) (lf 13825065027) (lf 53328528744465)) (node (lf 133052920774802) (lf 16174948529) (lf 133052920774802) (lf 133052920774802)) (node (lf 14027399367) (lf 3187075) (lf 14027399367) (lf 14027399367))) (node (node (lf 7674638256168252833928) (lf 14564384981) (lf 14362001443) (lf 7674638256168252833928)) (node (lf 15302230178) (lf 531481387455791142) (lf 117661569302606) (lf 15302230178)) (node (lf 103916399648939) (lf 16443662549) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832771277) (lf 117657408552976) (lf 14832771277) (lf 14832771277))) (node (node (lf 1269787) (lf 123709890928797) (lf 123156980039726) (lf 1269787)) (node (lf 11611234445) (lf 15906726059) (lf 133055269191766) (lf 11611234445)) (node (lf 16980091053) (lf 8389615723) (lf 16980091053) (lf 16980091053)) (node (lf 62128917192721) (lf 13825064984) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 11208417415) (lf 133605092909203) (lf 15369207836) (lf 11208417415)) (node (lf 423355959239458830) (lf 6375989279) (lf 16912449590) (lf 423355959239458830)) (node (lf 11879686289) (lf 1925327) (lf 16912449637) (lf 11879686289)) (node (lf 1745101) (lf 139104060407996) (lf 1745101) (lf 1745101))) (node (node (lf 25840603750411) (lf 119311441748119) (lf 1875998) (lf 25840603750411)) (node (lf 15100813457) (lf 63229100089443) (lf 737347) (lf 15100813457)) (node (lf 30239925518358) (lf 1990771) (lf 30239925518358) (lf 30239925518358)) (node (lf 15638077641) (lf 3342661) (lf 15638077641) (lf 15638077641))) (node (node (lf 12013756563) (lf 15101272277) (lf 15436374118) (lf 12013756563)) (node (lf 56628540203047) (lf 1044962122311188646) (lf 126457662455886) (lf 56628540203047)) (node (lf 103366643761306) (lf 7986896999) (lf 103366643761306) (lf 103366643761306)) (node (lf 1695823) (lf 126453501706256) (lf 1695823) (lf 1695823))) (node (node (lf 32437673615379) (lf 139103053717661) (lf 131953073193006) (lf 32437673615379)) (node (lf 15906250925) (lf 68726792478765) (lf 15435874394) (lf 15906250925)) (node (lf 1548449) (lf 8255332443) (lf 1548449) (lf 1548449)) (node (lf 132505178595529) (lf 1875992) (lf 132505178595529) (lf 132505178595529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14de1ed811908ed 0x14e60f7829103c1 0x42a29dc1bd0349 0x37c16b453d8072) (w 0x14fe041809c85af 0x6922a0c3870759 0x4220fdc1fb0402 0xe14253420181be)) (q (w 0x20c04f45438706 0xa34149843a8a8b 0x13ec14c843c8a8f 0x39408545478a8e) (w 0x152e21684310a93 0x153606681310029 0x153e0db81bd0491 0x2bc2a8c06d0141))) (q (q (w 0x3d407c839a8aa7 0x155e1aa834e8aab 0xae22acc2030571 0xa5421d455b8416) (w 0x129c1bc84b48abb 0x130422d80148abf 0x1174261801488b7 0x1284228801488bb)) (q (w 0x9d40fe81a488a3 0x130e15a82b904f2 0x158613c82750349 0x158e14b829b09d1) (w 0x135a2b2c1f90349 0x158e2b18437053a 0x159e16782d10731 0x15a621783690871)))) (q (q (q (w 0x113e244844f0029 0x5dc2b5c11b0305 0x13bc22c80d68adb 0xb3c168839a88b3) (w 0x148423380d68adf 0xb2c168834c88cf 0x15ce0b7815c8ae3 0x15d60c5818f0495)) (q (w 0xdca2bbc3550699 0x4840c1457986aa 0x10241d784048af7 0x15fe050842c8afb) (w 0x1606216829d08e5 0x150c25783870a01 0x160e0f284368a87 0x1616238829f0859))) (q (q (w 0x13a22aec55d0871 0x15762ae829d0532 0x522c1c0a10b05 0x52225c44b08de) (w 0xd2a22ac4b908aa 0x54a25cc2cb05a2 0x12a22c3c16901ca 0x4bc0a8458982ba)) (q (w 0x123c06f84fe8b17 0x163e17e83888b1b 0xe322c8c1130215 0x394087459382d2) (w 0xeec1e183b48b2b 0x22cbc0d10002 0xe321dac3b7076a 0x4a40a143b785fa))))) (q (q (q (q (w 0x166e06f81448b33 0xe222cec0df021d 0xb2c163459f84d6 0xd4c1a042c7819e) (w 0x168609781408683 0x4322d1c1190215 0x1b40a145a581be 0x16a609781428b4f)) (q (w 0xc4a06cc0d90281 0x1c40a1433b8676 0x16b610182b28b57 0xe720e2c1c500ad) (w 0x6ac12445af82de 0xbf419745b184b2 0x16ce02c8244865f 0x16d612a82590349))) (q (q (w 0x6922dbc2610349 0xd741b945b98456 0x16f601e810a8b77 0xdca2dfc12f0685) (w 0xbf419645c185d2 0x15960fe85648b87 0xfb61fa83ed0029 0xb120f4c1e90485)) (q (w 0x165a2e2c3250642 0xa2a096c12b025a 0x6922cbc16f02da 0xb442dd45c78416) (w 0x75c15a45c986e6 0x46408645cb8572 0x173e0b5815e8b9b 0x174615b81bd0569)))) (q (q (q (w 0x174e238829b08e5 0xb122eac2710719 0x67c14442c58596 0x8cc1a54287850e) (w 0x11a401c83ce8513 0x17661c385028baf 0x2722edc3830a05 0x143a2eec29d00de)) (q (w 0x82415b45df84b6 0xec41d645e1817e 0xe1c10d82648bc7 0x179e03c85dc8bcb) (w 0x85a2f4c25b0489 0x66c15982b50176 0x7bc0f145eb833e 0xddc17e82ec8bdb))) (q (q (w 0x17c604182668bdf 0x171a2dbc25f0b6d 0x1ec13345c7840e 0x27a2f9c3830396) (w 0x1e404e45f58076 0xf1405483e88bef 0x15400b80228bf3 0xde423a401780ae)) (q (w 0x17f60f881e28bf7 0xec05045ff8076 0x180e039809c8c03 0xe22302c26d0549) (w 0x5cc207460784da 0x64e1df81928c13 0xd2a1dfc37b0759 0xce41b9460b86ae)))))) (q (q (q (q (q (w 0x183e13682a28c1b 0xbd41a546118906 0x18561bc83ac8c27 0x782309c3570c25) (w 0x1f40a841e18352 0x10b230cc1690c2f 0x84122461b80f6 0x6a423840218486)) (q (w 0xecc2db84768c3b 0x11bc23c847f0b82 0x840da82428c3f 0x188e1a983888c43) (w 0xbd424183af0696 0xde4181847f05f6 0x694182848304da 0x189623c846f0c26))) (q (q (w 0x11e42e0824d0545 0x18a61b283ac8c4f 0xaca315c25b0b81 0x18a4239462d84b6) (w 0xde41d7862d0c5f 0x11ec23f82970906 0x189423b831f08e2 0xc1418181db03b2)) (q (w 0x184c23c846f034a 0x189a309c31d08ea 0x189623f83b30692 0xd32313c3b30c45) (w 0x7bc31382f50c4a 0x184c17d831f08e2 0x20c13242f588fe 0xde413682f48c4b)))) (q (q (q (w 0xbd614683050906 0x8a4313c22d0b81 0x11bc23c82f5034a 0xc7c23842f58c26) (w 0xbd617a84768c63 0xbd2319c1a90471 0xaca17ac475062a 0x69431ac1db03b2)) (q (w 0x8e231bc21d04b6 0x76c0ec82b3049a 0xc7c2e984730432 0x6942db86268473) (w 0xc7c30e82388c4f 0x18dc313847306ca 0x11e4237861305ea 0x1834159423988f6))) (q (q (w 0x6942db822d0456 0x11bc23c82390606 0x98a11cc2f50c26 0x7bc15142f58392) (w 0x11a2309c4710607 0xc7411c461d86d2 0x18de17183728473 0x99231cc22d06e5)) (q (w 0xa34307463b80ee 0xe6413582a28c7b 0x8e431e848306aa 0x11bc310824d051a) (w 0xc7c23f847103de 0x19061aa83988c7f 0x2d415246118c22 0x19041358281081e))))) (q (q (q (q (w 0x18fe31f84748c87 0x96c322c31f0c41 0x18fe237863f08ee 0x1902323c06d0139) (w 0x120c23b86498ac2 0x11bc23c83af0766 0xde4314847a8c97 0x18fc18f85d308e6)) (q (w 0x11d411c847f0c96 0x160430984768ba7 0x9ac13c824d063e 0x120c1aa86410b82) (w 0x11e423781a50ba6 0x8e423f864b0c7e 0xadc05d83cc8ba7 0xeb2309c1ed03e6))) (q (q (w 0x18fe21683790532 0x1882326c0af0549 0xec0f1464f84b6 0x194e13682a68ca3) (w 0x20c03d860908d5 0x174e18a85d28c13 0x191232ac24d0549 0x1842322c46f04ae)) (q (w 0x17040f7824d045e 0xc54238847f0c3e 0x67c11c8479063e 0x184623b858106ae) (w 0x18442db83150b81 0x67c23784790c8a 0x174e23a85d306ae 0x99a2f8c3870be1)))) (q (q (q (w 0x1882308c38700fa 0x9d41cc461f84aa 0x9b41cc84828c8b 0x5b40ae465784d6) (w 0x196e0d782428cb3 0x11d22e9c31d0ba5 0x11ec23983650c7e 0x18fc32484828c7f)) (q (w 0x18fe11c846f08f2 0xa5c324c07b04c9 0x10b42418379081e 0x9e413d826b0432) (w 0x11e4237821d034a 0xc7c23884750c7e 0xd9c234463f8ba6 0x120a32fc47b0cbb))) (q (q (w 0x197c1d683790c82 0xc7c2388475052e 0x11fc32582390c7e 0xf3211cc239062a) (w 0x644163463f8076 0xb1606782c4858f 0x88a070c0c901c1 0xb441ae4223831e)) (q (w 0x4de066813686bb 0x3c2112c18f0449 0x6340e640f18196 0x8860c78220839b) (w 0x6d2113c18f044d 0x33409a41b58316 0x4ce0668132826b 0xc4a0c6c18d039d))))))) (q (q (q (q (q (q (w 0xb3417441cf859e 0xc46167831085d3 0xb02189c0cf0b89 0xa4c2a940c7818e) (w 0xcee167833a8583 0x161a2a9c2990a7d 0x9dc2f5458786f6 0x8f6147823c8b8b)) (q (w 0xaa2147c37904c5 0xa7c2fa45eb8522 0x181614686048beb 0xeb2325c2930139) (w 0x16042bf466186d2 0x158e2b185828aff 0x22c1c0ad0aa5 0xeec06840018772))) (q (q (w 0xee61e183c081a3 0x52000c3bd0001 0x33c00a40c98192 0x32e0658014819f) (w 0x52066c0cd0029 0x10ac00a40d381a6 0xef622f80148777 0x521e0c4650029)) (q (w 0x103400a43c388c6 0x10ae2308014881b 0x35a00ac3cb0029 0x3406b4007800e) (w 0x4600880d6801b 0x31a06bc45301ad 0xb12063c2c90312 0xb2c18942c98322)))) (q (q (q (w 0x33e0c880ce8627 0xcea06bc4c501ad 0x10d41dd433b83b2 0xef626483bc8777) (w 0xf0a1e0c4d30781 0x105420643c389a2 0x1036266842a8797 0x180a00ac3d30029)) (q (w 0xa442f6442b853a 0x117e14c85f088a7 0x1792230c3b10c09 0x74c1594463852a) (w 0x8e618e823888cb 0x182a0f0c1cb03c1 0x131611c846f058a 0xdca2f2c3830759))) (q (q (w 0xacc31385ed866a 0x13141158229045a 0x13162378479034a 0x17c600680070199) (w 0x11d4301c2990859 0x99403e840e8c4f 0xd2a331c26b04f6 0x199611c846f058a)) (q (w 0x11c4333c1cb04c5 0xacc13583830632 0x170410c8603040e 0x8e423e84c508f2) (w 0x11cc2c086288cd3 0x1994334862984b6 0x11f423a838308f6 0x169c23446658472))))) (q (q (q (q (w 0xe94094842d07de 0x8e423782c5069a 0x18c1a646658cca 0x7e419446698446) (w 0xdb419e466b840e 0xe2417e847f0302 0xe0c13581db03ae 0x120c1a9847d08ea)) (q (w 0x172c11c866506aa 0x784239466d898a 0x7e42388621052e 0x11ec33682b303da) (w 0x1314237847d08ea 0xe0c23d86290472 0x19b611c847d08ea 0x103a337c02d01e1))) (q (q (w 0xb4044461b8c36 0x186c132402d82ba 0x57407a80f08c37 0x2c03080f582c2) (w 0x11d41c1861a8ce3 0x9ec135821908fa 0xaca301c4750c06 0x8e426286030cd6)) (q (w 0xe0c23d86290cda 0x180e11c847d08ea 0x103c13585f30859 0x18a618c847104f6) (w 0xfbc036803b0afd 0x178405283cd085a 0x11c43278629056e 0x11bc23e84690632)))) (q (q (q (w 0x15fe26282070472 0x54c13382eb071d 0x11fa175c1690706 0xd5424183af0afe) (w 0x72c134438f874e 0x72c13582628aff 0xc6411184710c5a 0x11d41c1819f0ce2)) (q (w 0x18a6103821908fa 0x11f423a83830cc5 0x9c417546638432 0x2f4216840f0106) (w 0x18a42358663056e 0x120c1d7847f040e 0xe9c1c7834906aa 0x11f433283530c06))) (q (q (w 0xbae23a84c50472 0xd42144c22b0511 0x50a1c7c34d045a 0x72c2f744c580e6) (w 0xc8c18b847108fe 0x180e16c83728bdf 0x120c23a85ef08f9 0x196c23845ef857a)) (q (w 0x9d42f782888c53 0x11bc2db86028bdf 0x11e40d2835708f2 0x11c2331c2eb08de) (w 0x198c30546658646 0x182e2378479034a 0xe74331c103039d 0xa3a322c6450cd7)))))) (q (q (q (q (q (w 0x1914207848304e2 0x11c40e586370b8a 0x11d419185ef08fa 0x182c10c8229045a) (w 0xbac2378479034a 0xc8c2c245ef8472 0x17522f7c2eb0bde 0xd5c31b45d582d2)) (q (w 0x19b60ba81828c17 0x103c338c2710be5 0x18fe31f81e28ce7 0x88a33ac31708fd) (w 0x7cc328467780ba 0x82405d82b68ca3 0x184c31f867984f6 0x11fc338840f04f6))) (q (q (w 0x3c2309c47d0396 0x184c216463f8056 0x10b211cc2390bde 0x8e433246138ce6) (w 0x1c225423985d6 0xd3a225c00d0022 0x8e2339c1290432 0x27211cc2eb062e)) (q (w 0x10b4052806f0c12 0xe740ec82b707de 0x9e423983550c82 0xbae2f782390906) (w 0xbac32081d90c59 0x17bc11c848304f2 0x103c03d85dc8473 0xbae05280bd07de)))) (q (q (q (w 0x2822eec16f073d 0xddc1d645ef80e6 0x189c11c84748c13 0xbae175842c8473) (w 0x192233dc0a90be9 0x11f2324c42d0436 0xa5c314467d8b1e 0x1702314c4750b02)) (q (w 0x11e40d28233045e 0x72c147467f88de 0xc74191847d08e2 0xb74121428f8436) (w 0xa3c241468188e6 0x9ac33f83730d02 0x8cc1158275045e 0x11bc23c81a508ea))) (q (q (w 0x18aa147c2390902 0x8bc14785810c52 0x11e40d282330456 0xdfc324428f88de) (w 0x192618c864e8c53 0x8e4240862908e6 0x103c23a822b04d6 0x8bc147863704ee)) (q (w 0x11bc23c81a50466 0x112e23c844a8c53 0x18dc31486490b01 0x8cc115822f051e) (w 0xa3e2378479034a 0xeb22c0c07d04c9 0xbec196462986fe 0xd0e0948342865b))))) (q (q (q (q (w 0x8e4314c6290901 0x19fe32384688c93 0x27a340c1730739 0x1a1601d868380f6) (w 0x29405e842d081e 0x18ce10d86328d0f 0x26a344c37d0759 0x5ac0c1409b80f6)) (q (w 0xcd431c468b8242 0x11ec1af86488c73 0x11d411c8481063a 0x1a3e03780a08d1b) (w 0x97c23885c50c25 0x1a462378479034a 0x192418b835f08f5 0x192634882390902))) (q (q (w 0xe641ce860d0cc5 0xacc324848306b6 0x11e40d2825f051e 0x11d4346847d08de) (w 0x11ec1af83ac851f 0x11d4240837f0646 0xe62147c28f0472 0x19261ad860d8cd6)) (q (w 0x992147c627051d 0x98a331c07b04e2 0x199c23e466b86fe 0x1a4610c86668d1b) (w 0x692349c30308fd 0x98a34ac27f0502 0x86412146978432 0x14e629c8263034e)))) (q (q (q (w 0x924121805d0449 0x1a6e10c82648d33 0x11ea34ec1250305 0x14234fc47f062e) (w 0x6b4121405183aa 0x1a860f782a883ab 0x922351c16f02bd 0x21c0af41b38366)) (q (w 0xada353c0ef0d4b 0x3a40af46a98b8e 0x95415a46ab82d6 0x81c14746ad8d52) (w 0x1a62103c2b30416 0x1a62357c19b036e 0xf32358c19b035a 0x112a342c42d0d0a))) (q (q (w 0x72c0f146b382e2 0x1ade0cd85ba8d6b 0xe6235cc1ef054d 0x95c0d246bb8612) (w 0x75c29d46bd84ba 0xb9c2dd453b845e 0x7c07046bf8336 0x4da00fc24905be)) (q (w 0x3860ad815f00be 0xb1a16fc2f70726 0xc7423d42f7863a 0x66c0df85ba8727) (w 0x18a631484748b77 0xa3e0cd819f051d 0x112a360c07108d1 0x7bc2e146c3860e)))))))) (q (q (q (q (q (q (q (w 0x18a41b184688b87 0x5ec22544698902 0x18a6171869282f7 0x19d615181ef0ce9) (w 0xd7c319469384da 0x6ec12143938726 0xea413145d38ba6 0x1b1e18e865e8d8b)) (q (w 0xd2a314c62908f5 0xb4c364c2c50d2e 0xea4234846f0c52 0x934136836b0396) (w 0x19d423d436b88fa 0xc34091833c8c53 0x7b40f883cd0896 0x9b4181847f0c1e))) (q (q (w 0x93423784790d7a 0x934349412386d6 0x48c239836508f6 0x48e23b86c70906) (w 0x9bc1ce817b081d 0x864362417b84d6 0x195c184832886d7 0xb4c162834b06d6)) (q (w 0x11f40e581df08de 0xb140bd8628858b 0x93423c846f0d7a 0x11ca162c46906aa) (w 0x11dc09182c50c3a 0xb8c32f41238d8e 0xb8423e85c308fe 0x9b41d4858e858b)))) (q (q (q (w 0xb141b983530d3e 0xb1632e847d0906 0xe6a169c1770895 0xb840f782d3065a) (w 0xdae234835506e6 0xdac23f82e30d91 0x11f40e583a908de 0x11a4162835506e6)) (q (w 0x48c162835502f6 0x11d4363847708d2 0x120c23a86150247 0xc1432183ee82f7) (w 0x11dc23c846f0d7a 0xb16234817b049a 0x93411e86c107dd 0x11dc18e847b0352))) (q (q (w 0xb1616284730246 0x11f4171c1230bc9 0xa12162c475058a 0xd54320839b02e6) (w 0x6640cd832d06d7 0x11f4235831d0b82 0x11e423a8383070e 0xcac1aa837305c2)) (q (w 0x48c23b81ef075a 0x48e0bd8469058a 0xc5423e82e308e9 0xa2a091c12308fe) (w 0x5ee31682b9017a 0x5ea162c6690695 0x8e413081bf0332 0x18bc2348123051e))))) (q (q (q (q (w 0x48c11c82e508f6 0x5ee24185fb08d2 0xd4c24186c70cf9 0x8e4130817b06e6) (w 0x17ec1d6812308d2 0xd9c1d6417b8906 0xa2c05e812285c3 0x5ec23f82070ab6)) (q (w 0x8e41308199051e 0xad20bdc12308d2 0x9ac1308207817a 0x48c11c8271081e) (w 0x5ec241847508d2 0x11d413e861a82f7 0xd541b981bf0566 0x48c11c826102f6))) (q (q (w 0xdcc2e9821908d2 0x11a411c826106aa 0x11ec317817b0246 0x9841aa837305ca) (w 0x5ec09184690472 0x1acc361839a851f 0x11d4147838708d6 0xca40bd846906aa)) (q (w 0xdcc17282e703be 0x8e4130817b06aa 0xacc13584690246 0x5ec1aa8373037e) (w 0x11a4091823904c2 0x66c1ad85c08247 0xa3e183839a82f7 0xdca171c6490349)))) (q (q (q (w 0x48c318432d837e 0x66c0d5869888d3 0x48e09186648b87 0x11d22e9c19b0509) (w 0x48c32f45fb8bca 0x48e234847d0bf6 0x16e2234c13102c1 0xb941b945b983a6)) (q (w 0x31e06382f28bf7 0x90a179c21b0475 0x572307c1ab043e 0x1bc179461b8a9a) (w 0x18cc240461d86c2 0x18be1b6839a8c53 0x112a199c33305a6 0xc2c22546318242))) (q (q (w 0xe6429d83728c67 0x1f413782668c87 0x5e40b7840f08d6 0x11e4237853b073e) (w 0x19261d884830746 0x69410d86af08e5 0xe7c13581d70cd6 0xd6c240864905a6)) (q (w 0x18cc19e864306aa 0x11f40e583330c62 0xec423f8483062a 0x11e423784770766) (w 0x118a169c47108ea 0x1a1c15a433380fa 0x1582318c3730466 0xae415b863384c2)))))) (q (q (q (q (q (w 0x192603d85f48c87 0x96c11c862908e5 0x18a61d2824d04c2 0x18a415c80bd0c25) (w 0xc5c18a847b08fa 0x11ee09183af08fe 0xfbc240861d0859 0x98412d823908e6)) (q (w 0x86c3354613849a 0x48c30982d28c53 0x2fc342461388ea 0x9f420782b9014a) (w 0x11ec24186130566 0x11d4238812305a6 0x97c31883cc88f7 0x11fc2e38211066a))) (q (q (w 0x48c23c846f075e 0xe4e1c984808c27 0x1f41c9857f08f9 0x5bc0bc846b081e) (w 0x764239839f0436 0x8e424085b704b6 0x11bc12681bd0a76 0x120c09183a308f2)) (q (w 0xd5419643938c26 0x19241e6432d8472 0x2f405f842d081e 0x11c41c982b5014a) (w 0x48c169847b08ea 0xb1c17a82f8879b 0x120410d83a3063a 0x60c079868d08ea)))) (q (q (q (w 0xe441ca844b0436 0x6fc357837308e6 0xf341358561055e 0x11e4237832d0902) (w 0xe4c30984830746 0x11c409182d308f6 0xc6423f42d388ea 0xb4c09183b305eb)) (q (w 0xb4c1d782f4865b 0xada091c1230906 0x15840fc847305d6 0x11bc13085b704b6) (w 0x11dc169847508f2 0x19fa175c123065a 0x11d41f7842d00f6 0x11e416984c3014a))) (q (q (w 0xacc13e840f08de 0x48c196847705d6 0xabc18f82e285eb 0xbd40fc81fd0406) (w 0x11dc09182eb0986 0x11e423782d3065a 0xb4e0fc85b68247 0xbe2171c0ff0735)) (q (w 0xde424742eb868e 0xcb61c1849885eb 0x123a1c9c377076d 0x9dc0d243958396) (w 0x3422743b784f6 0xf3600384950022 0x8c611882290695 0x88a207c5530909))))) (q (q (q (q (w 0x8a433b446b8452 0xf3624a83cc88df 0x572238c11f0cd9 0x5d41e644758262) (w 0x15c0e3801688ef 0x71e0b583cc80af 0x11e60af805f02b5 0x99a179c36105e5)) (q (w 0xa6404f447b8396 0x394177447d80f6 0x6c402481ea88ff 0x6c609983508093) (w 0x92c12281b90369 0x12a4072850c8373 0xe6c0ed82848497 0x4641e84483873a))) (q (q (w 0x15fe19185148a77 0x70e0e181bb0491 0x4ae0958165029d 0x184e15c82770ac9) (w 0x4ca318c2d30c85 0xe6c0e982f902ae 0xb120abc3050732 0x18c0ab818f0d7a)) (q (w 0x8c41aa834d0696 0x8c60b7839a82af 0x18c0ab82cf0266 0x55e1aa834d0696) (w 0x17c418381710735 0x55c1b98133059a 0xd341a5818f00c6 0x10c1e4415786aa)))) (q (q (q (w 0xe41ea4649807a 0x48a324c649086e 0x15441fe45858b0a 0x28232bc491087a) (w 0x197e036865d8086 0x51a332c3b30d41 0x1e420b466980e2 0x1e4212466b886e)) (q (w 0x1112336c4b1088a 0x24414546758856 0xf0233bc2b30572 0x19f628e800d000e) (w 0x4233fc11b000d 0x1c2284685887e 0x116a343c4ab001a 0x32346c00d000e))) (q (q (w 0x1a349c3bb087e 0x1a163428693087e 0x382343c0110d0d 0x8ac111469382e2) (w 0x1a8614283988d3f 0x1ace0f881f709c5 0x6e2360c30f0735 0xc5c16441b9864a)) (q (w 0x172c14546c3862a 0xd541cd46c5856a 0x1b260ed81ce8d8f 0x8f2329c1f70ca5) (w 0x66c145423d849e 0x17462e886cb8332 0xd3a177c2bd05dd 0x110a366c47500c2))))))) (q (q (q (q (q (q (w 0x1b241ce46cf85fa 0x8403a46c98736 0x1141dd46d1848a 0x8340d24045808e) (w 0x158414240478412 0x1b4e119869503ae 0x10ea304c6090885 0x158436ac44906f2)) (q (w 0xb1a36bc43f086a 0x1b4c1cf42c7868e 0x192435a43478736 0xc6c18a842d0886) (w 0x82c2a3820f03da 0x7fe21d81ff086e 0x10d40ff8177068d 0x16020ffc30b087e))) (q (q (w 0x171c159420f870e 0x160603885a8885b 0x7a2369c5610739 0x140da41e9845a) (w 0x11aa36cc2250d32 0x9b421d46db8d7a 0x1b7e17281a48dbb 0x1882370c1cb0a5d)) (q (w 0x1922371c2430376 0x1102372c2030422 0x29c32346e7863a 0x34008840c8c8f) (w 0x122a374c517000e 0xf32375c49b03de 0x9542b246ed823e 0x16d415c4255856e)))) (q (q (q (w 0x171c02381268ddf 0x1bce021848a8de3 0xcea189c1910625 0x8fc237433b81fe) (w 0x16e60c785b888df 0x17c2197c3af065d 0xdec09545f18022 0xe4e1d783928257)) (q (w 0x17ca179c29505e5 0xa5c0f045f3852e 0x198e14c866283c3 0x19c230cc3790c31) (w 0x6f43574671852e 0x151614c85448d5f 0x48a35fc19d0d7d 0xa742f746f58a8e))) (q (q (w 0x1b6e0c786da8bdf 0x11fa35cc3b30d71 0xdec2ea447f870a 0x5ee0d1817a8bab) (w 0x194237bc3b30759 0xa541344651853e 0x1bee14682a68df3 0x1a3a30ec2990c39)) (q (w 0x35c2f8429d853a 0x198e1bc86628be3 0x1ae20dcc3270371 0x4c4366468f8522) (w 0x199614886648d73 0x1792148c2910ded 0xa5431446cd852e 0x18a61b08688852b))))) (q (q (q (q (w 0x632344c0f9039d 0x12ac34346fd805e 0x139c0f883e68d0f 0x17ae0f785ea83e3) (w 0x1bfe21e80bf0791 0xaca380c1010305 0x66c0cf822b042e 0xf6c0f984da8e07)) (q (w 0x1be610d86f88e0b 0x16d202cc05902b9 0x7cc197470784f6 0x1c2e00280888e13) (w 0x1c0068011019d 0x4406440cf8596 0xd76116835c8193 0x138c21286710a55))) (q (q (w 0x1c3622285330a06 0x11e40af802f0111 0x1c461a486d08e1f 0x2389c2710725) (w 0xbdc17c400180d6 0xbde05c818280d7 0x10da38ac1190791 0x185421d47178352)) (q (w 0x11041b386088c2b 0x151c2178317062a 0x5bc224843d0762 0x151c1d886148c13) (w 0xd9c0b78449087a 0x110a30ac441085e 0x1854139831d0726 0x58c21e8609088a)))) (q (q (q (w 0x5bc224816d0816 0x3400883ec8c13 0xfb61ff800707fe 0x32a30ac0e708f1) (w 0x115238cc011000e 0x1374008800d000e 0x1c6e03c841a88ab 0x11fa38ec09f0a8a)) (q (w 0xe4086471f857e 0xe1407282f08e43 0x136c0e584fa8e47 0x162e1c0858a8e4b) (w 0xe6238dc0830e35 0x171a393c3730556 0xcf439382d106b6 0x1ca62b082b48e4f))) (q (q (w 0x1c9c16682e706e2 0x5dc0be817f01ae 0x60419b82b886e3 0x60c157833c866f) (w 0xe6c1b7839f066e 0x10b219bc3710c5e 0x16dc1b9835b0722 0xc2c06b82cf0612)) (q (w 0x5fc15d4371866e 0xb9c19c86d30ac2 0x35c2db837106da 0xcdc167830b0612) (w 0xcde0e5845e8577 0xc2c19cc31b0895 0x112e0b7815a86e3 0xc5c1de871f0d0e)))))) (q (q (q (q (q (w 0x15dc1e080cb06e2 0x17c400880070dd2 0xc2c06780d7001a 0xc0616782fb0602) (w 0xc2e1b380df0b41 0x15dc33e844b0d0e 0xf3406680cb077a 0x19f2066c0d7019e)) (q (w 0xdc609985770616 0x168606783cd0292 0x14542d082310955 0xc04066800705a2) (w 0x8c41b88686819b 0x33400682d10a2a 0x33606783cd0602 0x68c0d081790d41))) (q (q (w 0x33400882d10576 0xc2c28e43718602 0x8c434383710d8e 0x33400882d10a2a) (w 0xce418b83cd0602 0xce618d8122819b 0x18721b8c2bb0a8e 0x168624883f1049e)) (q (w 0x149a350c03d09c9 0x168424646d386ce 0xfe22d0c49d091e 0x28438fc07300da) (w 0x19240db86990b42 0x75c3638547042a 0x2e41424215814a 0x75c0c181ff042a)))) (q (q (q (w 0xdbc1ad833d0632 0x48415d839b06da 0xdc418080cd02ee 0x1214072849883ff) (w 0x5dc0ff839e842b 0x1172066c301019a 0x7fe0068011000e 0xaee03e80830815)) (q (w 0xc0614b8299086d 0x12321b8c07b0825 0x168638f83f100de 0x1c7e05680af07b5) (w 0x7fa00ac00d0029 0x1c1de41ff8a12 0x1c9e28a800d0022 0x19f2313c6270245))) (q (q (w 0xc2c1ef467d8022 0x1cae085803907ca 0x80639582010881 0x12b421880390b49) (w 0xe423e472b87a2 0x111c01c85488e5b 0x79e14f81e68e5f 0x16fa398c0430219)) (q (w 0xda427b45bf8436 0xb341b9473386c6 0x4740c142cd85a2 0x1cde02d82448e6b) (w 0x79239cc11f0305 0x168404e473b8352 0x1cfe01c84388e7b 0x13a23a0c08309d1))))) (q (q (q (q (w 0x2041da474386f2 0xed610282b88103 0xe3e1a8838f0445 0x2f40c1817508b1) (w 0x1574041873c8e8b 0x1cf6252843909d2 0xfe23a3c32309ad 0x46c22c4749815e)) (q (w 0x29c3a284188e97 0x1d2c3a484eb07f2 0x194a39ec73d0872 0x5a40a84653875e) (w 0x1c4e0b487128e8b 0x60a149c2930a7d 0x3f404a453f8e96 0x1d261c384e881fb))) (q (q (w 0xa123a5c3550739 0x1594159474d8456 0x1aa412f82b48e9f 0x1d4603c86468d53) (w 0x53a3a9c17708b1 0x1d5e08487558276 0x1d66278831709e9 0x1c8e17e81cb0e45)) (q (w 0xcf23abc37b0ead 0x4bc0a7475b80ae 0xec41df84a48ebb 0x1d54087475f89f2) (w 0x13d23aac4f906f6 0x4b40a747618632 0x12ec3b08115022e 0x135c1bd845709da)))) (q (q (q (w 0xfc02080430eae 0x13e439e84730eaa 0x456246875f094a 0x3440aa807f0101) (w 0x37403fc13b01b6 0x13b425d8081821e 0x12341bd847308ae 0x4fa09dc16502ce)) (q (w 0x1d8408b85a1025a 0x115c27684bb0212 0x12ec03f4117891a 0x1041bd845709da) (w 0x10402184d7022e 0x59c0b2813b007e 0x11cc246875f022a 0x10625284f90e7a))) (q (q (w 0x13ac27c83b1077d 0x13c203fc4a50a8e 0x1fc08ac367063a 0x129402080e509e6) (w 0x151c39e8473091a 0x1d62020c43909d6 0xeb41d7810f01be 0x19e42db407f891a)) (q (w 0xe426b83d7076a 0x106405e807f0086 0x12f4277815302d2 0x1fe21c874106f6) (w 0x54c0b381650101 0x10c3a3408186f6 0x1fc1b384f10102 0x123422b84ed0976))))))))) (q (q (q (q (q (q (q (q (w 0x1fe2ae84390e82 0xeb41d7831509e9 0x1fc07284f306f6 0x11cc25284f90082) (w 0x45424640818e7a 0x4542ae8080822b 0x11cc03f80e509e6 0x129439e804109f2)) (q (w 0x15942db82b88083 0x16da03fc27704f6 0x20615b82b904f6 0x33a08ac2c302ad) (w 0xbec23f411782ee 0x4ee15e81170d8e 0xd2c09fc0630265 0x1bdc27a41558aee))) (q (q (w 0x13ac2a38041019a 0x59e246836702cb 0xd54279813b02a9 0x1cf423984a5022a) (w 0x1ccc0b384f10082 0x12943a4848d02ca 0x5562d084388277 0xb142db85fb0591)) (q (w 0xc1c187856104ea 0x1d4c22c86c70e96 0x1041aa84bd09de 0x81432140418276) (w 0x16842d4413b817e 0xad20b2c48d0872 0x58c2c5416786de 0x13dc3998164857b)))) (q (q (q (w 0x10624684a50082 0x15120b2c0670aa5 0x8342b042c38086 0x9dc2e38080861f) (w 0xddc1bc8500877f 0x11fe1ba850488af 0xe2a075c0eb0d49 0xde423f438b86f2)) (q (w 0x6a60d482d688ff 0x141a252c3690989 0xf8a25dc53506fe 0x131635983d503de) (w 0x127a23fc47f0975 0xebc28744bb86ee 0xda41b2849689db 0x162e379842e86cb))) (q (q (w 0x8dc2d0807107d5 0x35c00687188b53 0x4400680888d4b 0xdfc1c1852c8d67) (w 0x1bde1c1850c8de7 0x110a33ec51d0cf9 0x10c23e47198d9a 0x1b7636e84488e7b)) (q (w 0x582014c0290111 0x91a3a0c5f10d4a 0x1e42154747836a 0x1d4e1bd85068e93) (w 0x1bcc280837d0a09 0x1c2e001870a8de7 0x5600380110029 0x22e00180050115))))) (q (q (q (q (w 0x1d4a3aac0830909 0x37c3984753870e 0x1b9e1b386e68e63 0x115c28383830a5d) (w 0x176e2ed852a88af 0x6a2196c32d091d 0xde428141a986d2 0xd9c24647578a66)) (q (w 0xf2a1b2c36509e2 0x123600680070022 0x3400380110785 0x1d661c3843a89e3) (w 0x1d7e1a5813f0699 0x5720d4c2bf0351 0x9bc2f9476180c2 0x1d9607986a48ec7))) (q (q (w 0x3400883630781 0x10ba1e0c3cd000e 0x125a3b3c44706c6 0x12723b4c36306be) (w 0x14aa369c7690da6 0x19423b5c52f019a 0x441c7476d8396 0xe14218476f8be2)) (q (w 0xe0c27f47718886 0x1c5422247738a46 0x10dc23e84168e2b 0xe3e2f8838e8eeb) (w 0x17d23bbc37b095d 0xddc25a477980f2 0xec4299477b870a 0x394295477d8766)))) (q (q (q (w 0xddc224477f8962 0x10c21847818886 0x14ec25847838946 0x1e1608985488a77) (w 0x10c43c3c47d094d 0x1d4c2af47898826 0x1b9e373842e8abf 0x10c23a9c7870825)) (q (w 0x19b42fa47598eb2 0x13e2336c3e3088a 0xaec2c347438e86 0x10ec22184310816) (w 0x1e2e37383ac8f0f 0x127a3c6c37909f9 0x5ac39c42f585ea 0x1e46215843c8f1f))) (q (q (w 0x1e4e1bf83870965 0x1e4c25383810a09 0xfc41b384008703 0x123c1c384848f27) (w 0x44067838e8f2b 0x1a36008868c871f 0x2bc1e2811f07d9 0x2ac1f447978162)) (q (w 0x2d42054799815e 0x13c23ccc79907d6 0x10c14e44f18a36 0x11ee1c1847a853b) (w 0x112a346c4fd0d19 0xf7400a479b8d4a 0x47c09284f0802b 0x1e76347850287bb)))))) (q (q (q (q (q (w 0x1cf6214873d09cd 0x1e7e05880b707d5 0x1e7c1e480af0789 0x136401e83d88f3f) (w 0x173628183d90b9a 0x1e861fb80b5082d 0x1e8e20280b50849 0x25404b823500c9)) (q (w 0x25e3bd8776812b 0x136211ac1750d19 0x2e434e47778aa6 0x1e962f885768d3b) (w 0x25e3bd80970a5d 0x7de0fb8119065d 0xbe2197c26d0d1d 0x3dc01a8105039a))) (q (q (w 0x5d40c080fc806b 0x1dee057855281fb 0x105a238c0b908e1 0x39429747a78b0e) (w 0x6bc12447a9896a 0x16560218594835f 0x159c1cd81790509 0x1eae16881a1059e)) (q (w 0x3406b80070191 0xb8e17186c88193 0x1362147c177051d 0x12c23d6c4a3070e) (w 0x4642a445d98bb2 0x3fc09345498072 0x17dc2a9841a8f5f 0x123620f848c8f63)))) (q (q (q (w 0x93e202824f09e9 0x8a3d9c3930a05 0x13e02780550382 0x15ea02ac219041d) (w 0x1a841f241c182ea 0x1a860e986fc8af7 0x16214dc29b0e75 0xa34329405980b6)) (q (w 0xdee1bd8592851b 0x16ea2c9c2750c89 0x8a438145bb833a 0x16fe1bf85be8453) (w 0x1972062c0c50259 0xa5c23d412d853e 0x11ee1ac8592852f 0x16fa2c9c1bd0b75))) (q (q (w 0x2ac23e45bb86d2 0x16fe07c86a488fb 0x17f2322c5f10f35 0x17f61e884a3007a) (w 0x1102329c0f301e1 0x464384465d8e2e 0x1c0e01e829a8dfb 0x73238bc18f0695)) (q (w 0x10a239dc06b063e 0x2b41e3479b80fa 0x17e62fc83ea8f6b 0x1ed22fbc0a70bed) (w 0xa6a3dac5f9014e 0x71400b41f383e6 0x5d42b541c58572 0x1ede053841c8ad7))))) (q (q (q (q (w 0x5460a88673041d 0x19b605280bf0cd9 0x104c1e8872d094d 0x101c05384268ce7) (w 0x7560ea81a48e5b 0x13fa2a5c54b0885 0xd323dcc4ad070e 0xe6c06782cf0be2)) (q (w 0x2cc1e447bb851e 0x17e63da85f90816 0x1ed615d871b0875 0x19b23dec07d052d) (w 0x19cc218466d817a 0x16f62de83da8ce7 0x19243dfc7150215 0x1ce60bb87388f83))) (q (q (w 0xadc0c1833b073d 0x1a9219dc27d02f2 0xc7c2a147c381ce 0x1eb618f87ac8f8b) (w 0x4323e3c21d069d 0x6dc0da42d585aa 0x110c14b84368f93 0x10ec14f84d88f97)) (q (w 0x2f419d429f8602 0x141c14c84488603 0x10fc14c84fc8677 0x1f3e191829e8f9b) (w 0xeee1dd829908b5 0x116e28182990889 0x18aa1acc3590f8d 0x158415947c786ae)))) (q (q (q (w 0xc7c16447d18a8e 0x140414c84428fa7 0x1f5612d82cc8533 0x151c0bd85650fa1) (w 0x63c0c582428fa3 0x3c00983ba8faf 0x1f662c982168777 0x17023edc0390d09)) (q (w 0x15942c987cf03d2 0x1f342ae825b0fae 0x18b42d6829f0a8e 0xa7c2ae854704b6) (w 0xeee00483ba83d3 0x1f762ae862d0a8d 0x7e42da87cf0fa1 0x15743ee820303fa))) (q (q (w 0x151c0f487cd053e 0x16a40aa41e98776 0x7e423d856482ab 0x87432d87c68b53) (w 0x7f40fc85650b6a 0x151c3ee820303f3 0x15741dd87cd053e 0x96c3eb41e983d2)) (q (w 0x1f460d585608f9f 0x116c2e082fd0c45 0xe9c14c83190646 0x96c14f826b0756) (w 0xeec2b0833b0aba 0xc7c2a381e90f9a 0xc7c0c64299853e 0x1d4001801b03d6))))))) (q (q (q (q (q (q (w 0x6ac2e1860f0b62 0x96c14f82990332 0x170214cc55d0a8e 0x159411582330cb6) (w 0x96c14c820303fa 0x157414f87cd0776 0x193a0f4c54703d2 0xa6612d860b043a)) (q (w 0x18aa14fc17f0e95 0xb3411582330cb6 0x6dc121433b84b6 0x63c00981b0874f) (w 0x1abc2b041b18322 0xeee0f483ac8757 0x127c24c85870821 0x139c14b850688b7))) (q (q (w 0x1e6c28345478a5e 0x182e3d985008abb 0x922311c76d07cd 0x151a00ec01d0036) (w 0x7a43d845478aba 0x102c38984448f37 0x141a389c43b0886 0x112429784e7066e)) (q (w 0x10fc19b85168f63 0x1ece2e384fd09ba 0x1c6621d8719086d 0x864312c1e90c49) (w 0x199e0f486668f9b 0x10f2366c3670d99 0x1434392845f88be 0xff438f843c8fbb)))) (q (q (q (w 0xa4c286471f8f3e 0xb8424847df866e 0x1f860f4861085c3 0x1576283855d052d) (w 0x18823f1c1e90549 0x864331405580aa 0xc6c2c385848fcb 0x139c20b866b09c2)) (q (w 0x161e38d85868fcf 0xaec18b869b0c41 0x9ac36581490abe 0x161c20d47e983d2) (w 0x16143f4843b0a02 0x157429745858636 0xc5413587e70b0a 0x1ecc05e82b88abb))) (q (q (w 0x154a2c2c27704d6 0xc542c247b380da 0x66c141455d8aba 0xd9c38c45858332) (w 0x91238cc441085e 0x1f3431046978d2e 0x1f9e18b87188f9b 0x1fa623b869d079d)) (q (w 0x9ac3f383170f99 0x15742c281490abe 0x1f341d887dc8f9b 0x1f3618a855d04d6) (w 0x7043f483670e4d 0x1402d87468fbb 0x49405c875a8e8f 0x1f9e0ee81db03ae))))) (q (q (q (q (w 0xeb43f4c367091d 0xc5c3f6c4ff0fd7 0x1fbe0f481490abe 0x178e1b381e90bc5) (w 0x1f3427d83b10fdd 0x9ac3d8455d8aba 0x15762ae83150f63 0x8cc1a787470265)) (q (w 0x12e40ea434f8456 0x83610682b883ab 0x16923a3c21f0265 0x1b7c1b947cd8232) (w 0x1b7e13b827b059a 0x10923d3c7a709c1 0x7a3f7c52b0f7a 0x6b41a287f1864a))) (q (q (w 0x1b7c1db81d505ca 0x122a3f9c27704f6 0x12623fac4df06ce 0x4ca3fbc52306ce) (w 0x9141a887f980b6 0xaec34d864e8ff7 0x5242af826b0d96 0xb342e0469b83d2)) (q (w 0x8cc30182888b83 0x6b41a2801e8c07 0xd3c362401f85ca 0x10c38e434f8d96) (w 0x48c36287a7014a 0x1c4c15d83250c06 0x180e2ae831d03d2 0xedc36f801f03a9)))) (q (q (q (w 0x180c00fc27704f6 0xd2a301c2cd064a 0x1dea389c37305b6 0xfdc245877b80da) (w 0x110a3d3c4db086e 0x1f7a3fec4450e46 0x100c24c80af00da 0x1e9c3fe83370a1a)) (q (w 0x1e9e057868e866f 0x9ac19283370245 0x1b3c222433783d2 0x180c18e83368d9f) (w 0x1d1c1a643378aba 0x1c62301c34b069b 0x1fec10c87198c4a 0x5242af826b0592))) (q (q (w 0x2f40404747866e 0xdcc36581bf0fbf 0x1a6a3fec2cd0c56 0x5d404a469b866e) (w 0xc0458007006a 0x90c10f834500ea 0xedc15c81b70a9e 0x1d1c3fe869b017a)) (q (w 0xcdc166855d0292 0x138c14683d4806b 0xd9c24d408b89b6 0x7a43c5469b8a4a) (w 0x188410c87190c4a 0x1d1e1b383ce8e33 0xcdc01a85850e31 0xd60a4855f04d6)))))) (q (q (q (q (q (w 0x7e19282cd003d 0x138c0a4866d069d 0x160c222434f8aba 0x153c1f18067080a) (w 0x2f41db82b9008e 0xcdc3fe8233069e 0xd41d883af0a1e 0x90a01ac55d059a)) (q (w 0xcde11582330e26 0x48c28085870f0d 0x7c192841b063a 0x1fb40f480350292) (w 0x140c1d781490abe 0x7e0f4855d006a 0x1a3c21d80af07f5 0x7c27d826b069f))) (q (q (w 0x157401a850309b2 0xd61a784fa803f 0x7c135831d0a8d 0xd3e00f85210fe6) (w 0x14bc0e581e90a71 0x9ac1a78513063a 0x141c27381490abe 0xd3e2ae801f0a66)) (q (w 0x9ac36580550851 0x112202ac1e90a0e 0x90c29cc2190c4a 0x2f41db82b9036e) (w 0x5242af826b00aa 0xd3c00f85070a42 0x161429c862080ab 0x157c135834f00aa)))) (q (q (q (w 0x7e00f85070292 0x9ac22f405584b6 0x13ec26d850d0396 0xfdc3268436869f) (w 0xec4126826b08bf 0x1c7c152453983d2 0x151e0f4826b0fce 0x7a41d883030d35)) (q (w 0x11143bd849a8a9f 0x7a41d88303080a 0x93413585390a8e 0xec41178283050e) (w 0x193421d4539869e 0xd3c1d8853907f6 0x7c02a824d04d6 0x7bc281434f83d2))) (q (q (w 0xf42d2453989b2 0x7a4170850a8a8f 0xebc18a850e85c3 0xc740a4855f05c2) (w 0xeb22aec055069e 0xeb60f483b10fea 0x9341d6854f0775 0xd9c1dd43ad8762)) (q (w 0xeb618a83ac8a9f 0x111222fc1e908bd 0xa442c1c405015e 0xeb22c3c1e9054a) (w 0x7c18e855d0abe 0x7e0a4834f04d6 0x127a1a7c7e909fd 0x15761dd83ad86ce))))) (q (q (q (q (w 0x144c2ae83150ef9 0x1543d8831d0a52 0x7e0a4855f003e 0x48a02ac1e904c9) (w 0x1842132c1e90586 0x7a4286841d0e4a 0x2760f4809c8abb 0x174a2a0c1e90a81)) (q (w 0xe1c31245a58332 0x18461b384908ba7 0xfea123c713048d 0x189621d848f0aa2) (w 0x832090c1210679 0x1b404e420d817e 0x193605c8734867b 0xb6c0d2822b0485))) (q (q (w 0x1b1c16481db05ca 0x180c0678117051e 0x5241aa82cd06e6 0x96c2ae42db803e) (w 0x7a43d082a48abb 0x19b603e81508c07 0xa9415181ef0f45 0x138a152c1e90c06)) (q (w 0x33415283b30fde 0x7c126826b0aba 0x5dc34642a585b6 0x96c1178483054a) (w 0xa9600f835505b6 0x137425c86910a2d 0x150c152869509fa 0x97400f814904d6)))) (q (q (q (w 0x105a152c1e905b6 0x7a41c3866b02a2 0x7a41c3866c82a3 0x180e1aa841d0abb) (w 0x109414883670821 0xe1c0a8855d0842 0xd5412d80cd0c06 0x3343ce415182c6)) (q (w 0x13ec1fd841b016a 0xc74241815109b2 0xd5412d822f04d6 0x54615282db003e) (w 0x54434a81790add 0x7e00f82db04ba 0x6540cb87cf0505 0x6440c7834b06aa))) (q (q (w 0x112200fc01f02a3 0x8ac30f41958e7a 0xb6e03d8646854b 0x10da2aec0a70679) (w 0x110a301c4170cc6 0x180c0e584230cc6 0x654301c1e904c6 0x2fc11c86490c4a)) (q (w 0x29432782190636 0x9ac14c86c5062e 0x115c143825b0d96 0x1c241e3429983d2) (w 0x1f1a211c423084a 0xcde12d82cd066e 0x12c4218876d07a1 0x1dd230fc4a3095e)))))))) (q (q (q (q (q (q (q (w 0x38c23446258c92 0x86403b87c10da2 0x11a630182970be6 0x29423486830885) (w 0x108a234c1e90c92 0x11a421283c70232 0x65430f80a50c4a 0xf620cac0a508ae)) (q (w 0x141c28085030dfa 0xc9411c819509b2 0xe220cac0bf04b6 0x188c2244389875e) (w 0x180c273852f0a66 0xbf41c443c788ae 0x141c28085030713 0x193c1a98219078e))) (q (q (w 0x1b1405f81950b82 0x9ac22b8299066e 0xa1c12d86cb003e 0xf3a14cc315032b) (w 0x126a19bc3df01be 0x7a420284450aa2 0x123c06f85cc878f 0xe2e1d7838b09fe)) (q (w 0xf1c1c585a307cd 0x3bc044815d02c6 0x8e405f86490ce6 0xd1417c832101c6) (w 0xa642e083530692 0xa2c36281db014a 0x193c152821f0b72 0x96c1668195063a)))) (q (q (q (w 0x7c13586cb050e 0x65607385f081df 0x186a11cc7370da1 0x7a42ff428781d6) (w 0x57c0ca815c8533 0x27e0f4809e832b 0x3c207ac54d01e9 0x1a5a018c0310066)) (q (w 0xa96126803383d2 0x24c23a871102b9 0xb9c2ad867706e6 0x96c16683b70b8e) (w 0x7a4131409384f6 0x86432a862084c7 0x7a43fb81cb04c6 0x1244398843c84c7))) (q (q (w 0x171c15c438b8a16 0x17f21e3c25b017a 0xf1c25482830fce 0x128c25781230396) (w 0xfda211c1e90956 0x7a421b848b0aa2 0x16e6308850a88d3 0x192423483bb04c6)) (q (w 0xec427342638e3e 0x7a432b446989b6 0x14bc0f886b48b9b 0x98c23485cd0762) (w 0x9ac09186490e3e 0xa0c3f3858508ae 0xb2414484230126 0x3bc00f831b062e))))) (q (q (q (q (w 0xec43f5409383d2 0x13fc14483c709f6 0x13f428383170592 0x7a422b80ef0126) (w 0xb940d687f08127 0x7541668345076e 0x9dc13d825b0dbe 0x214065815a835b)) (q (w 0x3ac14381d58a9a 0x14ac3d3840281d7 0x7a4135863a83e3 0xa5c0f887ca84c7) (w 0x75604381d483e3 0x3d2143c1e9054d 0x197c20240f583aa 0xa5e0f4849b088a))) (q (q (w 0x10c4326829907a1 0xa9e0e5839302c6 0x1bd4251878308a5 0x12c425481cb054e) (w 0xa9e25184af096a 0x16f2045c08b09cd 0xa1a1a2c50f0a6e 0x22c1a284c50efa)) (q (w 0x9c04a80a50172 0x3d40af847501c6 0x9e37a816d03aa 0x22c05c878f000d) (w 0x137421b83f7015e 0x38c1a2408b89b6 0x5b404880b902be 0x1c7c03b809e81eb)))) (q (q (q (w 0x1c079847102be 0x10f402180f50306 0xa1a07ac16d0a12 0x9ac05280b9098a) (w 0x1dc329815e83ab 0x1df40ea818303e2 0x9c001808b01ea 0x9e37a816d04d6)) (q (w 0x6b413582a7064a 0x136401a85028117 0x7c13581ad0116 0x121201ac09301de) (w 0x12c425683af0d9a 0x22e25184af096a 0x60c194867f01d5 0x96c166816d017a))) (q (q (w 0x7c07780930116 0xd242e040f5806a 0xd9c14841d58c42 0xa46048818283e3) (w 0x5b4075867f032a 0x3d414181a1004e 0x24c077801f0116 0x9e01a82c90512)) (q (w 0x58c0ca81bf0ced 0x163c1a9860b06e6 0x9ac13d825b076e 0xebc280828908ae) (w 0x13f428380930a06 0x9c25380350592 0x123a045c0ef003e 0x115c04584fb03e2)))))) (q (q (q (q (q (w 0x13fc049850309b2 0xd41948035004e 0xd619080278126 0x22e115822f0c41) (w 0x144c22487a70811 0x6840d182828127 0x48c29d854681d7 0xf1c1e886870ad6)) (q (w 0x12b424280bd041a 0x6b413b801f0946 0x3bc12d82cd076e 0xb1c0ad40f583d2) (w 0x73407f80f305f2 0x60c04087fd0de2 0x5b405e83c70d4e 0x9dc01380f5006a))) (q (q (w 0xb3407781ad04f6 0x37c24d403584b6 0x178c25440f58a4a 0x12d42af84ad090a) (w 0x9c01a831d003e 0x32c0748006832b 0x18840ea821f02b6 0x32e0b686a7062a)) (q (w 0x143a0d0c45f09b5 0x14da0d6c69b0b0e 0xc0c1c5811305ee 0x7a40b681a1035a) (w 0x1df427685128343 0x1d5c04984e6835b 0x9340d681a106f2 0x65418a81230196)))) (q (q (q (w 0x1614077826b0642 0xd40758027063a 0x8cc2e0409383d2 0x1e9c18a85028197) (w 0x10ec1fd803509f6 0x24c26c802704d6 0xfcc16d8430804f 0x9f42098485094e)) (q (w 0xd60f4801f004e 0x12b2049c7630861 0x128a075c4af0d9a 0x104c25384af0126) (w 0x17ec0754093803e 0x24c14086950d7a 0xd5406684b10766 0x128c25384ab004e))) (q (q (w 0x7c01a84a9090a 0x10c43d383f28127 0x128c13583150962 0x7c01a84a90126) (w 0xd6021809e803f 0x1542049c1e90c01 0x7a42f240eb83d2 0x48e036812c81df)) (q (w 0xb60b7802d0895 0x1e920cac1cb0531 0x1d40e141a1819e 0x1d20eac5610e16) (w 0x170411582470e16 0x11e40ea85a50906 0x1af41b985bf0d46 0x5bc118856f03b6))))) (q (q (q (q (w 0x9c1aa801f019a 0xb8c14886a283ab 0xdcc17387bb0b7e 0xdac2b786950d7a) (w 0xa0413f827d02e6 0x9c00f835503aa 0x9e1aa834a803f 0x1b6200fc151003d)) (q (w 0x54600f86210116 0x7561db87070d61 0xaa2050c1e90141 0x7a405141f183d2) (w 0x8ce0f482668147 0x8ea123c1e90545 0x7a4134423b83d2 0x78e0f481e284cf))) (q (q (w 0x19820f2c1e903c9 0x7a4107426983d2 0x9de0f48628841f 0x1d4213fc1e90e39) (w 0x7a404d428383d2 0xa460f485f68137 0x14d20f4c1e90671 0xecc1d88531019a)) (q (w 0xa8e39684468533 0x27a153c1c10cf9 0x48c24e42a980f2 0xa9c39641238902) (w 0x13942038123014a 0x48e223831b0632 0x694153c1910e2d 0x159c32083550612)))) (q (q (q (w 0x8ee1d2823a858f 0x5562d08155085d 0x96c16dc6c30589 0xbe6395848485ef) (w 0x51a181c2710fc1 0xc34090430981be 0xc360aa80a08243 0xbda181c1cb0605)) (q (w 0x1bc04d42f786de 0x12f41fa83cb086a 0x130405280bd0dca 0x2400780130fae) (w 0x10b415a82b30c4e 0xbde17b82cd0636 0x17b417b825f0565 0x48c17b825f06ae))) (q (q (w 0xce603e815285ef 0xb6a1a2c0670141 0x158216dc35504ea 0x96c166837305ce) (w 0xb6e1aa82a705b6 0x1d4a0e0c0bd0381 0xdb4090427f84fe 0x1dbc0e0828b03ae)) (q (w 0x1b0c144801f058a 0xbdc16d82cd0632 0xdbc16241218246 0x96c12f81230d86) (w 0x72c24c41218242 0xa26138820e8383 0x102c22484310436 0xfea16dc0cd0876))))))) (q (q (q (q (q (q (w 0x48416d841b0bce 0xdc2173c0a5017a 0xb6c17bc09d0aa6 0xdae05280bd0242) (w 0x1022173c2e7094d 0xdac03783e90cc6 0x2f416d82e70436 0x104037c0cd0242)) (q (w 0x10b418c815085b7 0xcd431642e78fae 0x18dc1b982e70456 0x91416686bf06ba) (w 0xcfc06682db04b6 0x17b431642db8242 0x89c112822b045a 0x48419f846f00ba))) (q (q (w 0xc5c0da422785b6 0x33401082430d7e 0x1bc0208121067e 0x8412d80408043) (w 0x96c121402180de 0xc64113802080df 0x18b431c842c8043 0xb343eb864f02a2)) (q (w 0x6d6090833f0d7e 0x89e18b825b019a 0x89a16dc0390141 0x1cfc1eb42278632) (w 0xcd6359874085cf 0x10bc1aec59d0881 0xc6432481550142 0x38405280e3062e)))) (q (q (q (w 0x89c05f862702fe 0xc6c090833f0042 0x13c41d784668043 0xdae0b780e0844f) (w 0xdb627384dd0f86 0x13e41b580e708b1 0xdac2b787c286e3 0x24c224438b82de)) (q (w 0xc9c1d7836d07ce 0xe2c05280bf02aa 0xf8c04984e286db 0xc9c1b68393888a) (w 0x55401080bf014a 0xe4e0aa839286db 0xd2c35c82290445 0xc4c193835502de))) (q (q (w 0x112404984e68453 0xe4c1d7822907ce 0x55401080bf014a 0x14121b6c36d064e) (w 0x1d9c036864b00f6 0x2e42888427080e 0x1b4a1c9c0a5017e 0xeac15c43c78646)) (q (w 0xeae269851d056a 0x64a211c3250c4d 0x2820c9c25104a6 0x1b4a128c03b015a) (w 0x1ec2ae4253862e 0x1714213850508a7 0x134c28e8213034a 0x1d9c1298407078e))))) (q (q (q (q (w 0x11be05780a088bf 0x11bc276c0430845 0x164c22f82090a22 0x101c03683c709ca) (w 0x82636983e50ece 0x5e00b80570d6d 0x147400b87010781 0x5c08f83c0802f)) (q (w 0x8241c983e50a3a 0xb04288401787ca 0x5c1c983ab09da 0xf1c27286d30e66) (w 0x5e1f28767080e 0x96c28880af0bd5 0x1ccc1d28017049a 0x14c420383c709ca))) (q (q (w 0x1394128876704a6 0x101c3b3806d078e 0x78a02bc49d002f 0x1dc04e42098396) (w 0xb06193862684a7 0xcee0fe833b0ac9 0xba21c9c1ed050d 0xe943f141c38386)) (q (w 0xeae02b83ba85d3 0x111a1e0c3b30775 0xeda1e3c407015e 0x19e42db82b5041a) (w 0x294269851d08bf 0x111a1e3c3c70a22 0x101c1e383e5015a 0x11be08081c4878f)))) (q (q (q (w 0xeea151c3c70545 0xc8431343c7875e 0x79e02181e689db 0x144e02b86f30775) (w 0x1a8204dc03b0135 0x1be229bc1eb063e 0x72c13345478396 0x15460e981cc84cf)) (q (w 0xb222aec12f0c2d 0x72c14a42d985b2 0x16163eb84bc852b 0x8822c3c55b0e51) (w 0xe404f42218db2 0x1e6c17b84a68b1f 0x16861d784e68b27 0x294020878f08b1))) (q (q (w 0xfe405684388b7b 0x1b1a1ebc5bd07ae 0x1d941fcc0e101fe 0x13bc1d784f908b2) (w 0xda424c45bd8082 0x5b40af45cd89e6 0xc601880948bc7 0x135a04ac1550259)) (q (w 0x5541eb8323025a 0x10e41b283250c4e 0x17961bb83ba89af 0x13e42f3c377078d) (w 0xd5436445eb82de 0x17ce26b83ba8bdb 0x3be26b80ef09d1 0x4da030c0610445)))))) (q (q (q (q (q (w 0x1aac35245f780c6 0x17ee27780770d46 0x11d420c80b90061 0x1dc03d85fb0d46) (w 0x5540b783d7013a 0x16f41dd40318082 0x1040b784d70306 0x2fc1e084ea88eb)) (q (w 0xc427b837f08ea 0xf5c050403189ae 0xc40aa847305ce 0x3cc1fc403189d2) (w 0xc6018843885cf 0xc427c83af0be5 0xf0401887428783 0x13cc1be85f28063))) (q (q (w 0xc41d7837086fb 0xdc619f837d0082 0x3be1d980ef09e5 0x10427984d70bd5) (w 0x179c11484f886fb 0x13cc19584d7017e 0xdc4018804109ee 0xdf429f80ef09d6)) (q (w 0xc601883210062 0x13ac010868b08b1 0x33427a40ef8762 0x19bc0ad42298062) (w 0x8ac030437182ba 0xc542f284f280c3 0x8a427c80ef09ae 0xc6020803109ea)))) (q (q (q (w 0x10ec2218547088d 0x1d940c14041886e 0x8a6066849e81df 0x8ae18382eb051d) (w 0x21604280870785 0x15a043c3630775 0xe43e642eb86be 0xebc090853086fb)) (q (w 0x1460e880508783 0x1a320e8c5c50425 0x60a109c67d06fe 0x9d41578047024e) (w 0xf0e183867c86ff 0xe02014c05f0051 0x84a02fc47f06d6 0x17c379838101d2))) (q (q (w 0x84e126866480bf 0x10f21fcc05f0775 0x100222cc4450766 0x11ce220850b015e) (w 0xdd62048375080d 0xeec23ac36100ad 0x14c07b80f088ff 0x3de31884c281e3)) (q (w 0x130e2b282d302f5 0x143a26bc47507f1 0x1122262c4c50e0a 0xc8c27144e98762) (w 0x7060e0865089d7 0x122424585650101 0x13ce18c848a8103 0x122a27ac2db07a1))))) (q (q (q (q (w 0xd5417144f9864e 0x14fe2d084e285c7 0x14b21e0c3c10a69 0x1a4c0e745478e5e) (w 0xb3c2df45a18d12 0x16f637b84fa859f 0x11ea00bc363002d 0x1f5c310447b833e)) (q (w 0x17163eb86e28b7f 0x1f1a1a3c56f068d 0x66c04545e78336 0x17ae1b383088117) (w 0xc42173c0fb05cd 0x1f5c0a843118b42 0x7460cd81d082a3 0x179a040c4950101))) (q (q (w 0x65c04545a18346 0x65e0cf81d08117 0x13320e8c4bb0931 0x33a25dc4c10706) (w 0x76c36345e782e2 0xb942f381a5073a 0x1840ae45f386aa 0x150c1aa8237073a)) (q (w 0x15dc2f386f308ae 0x155c2a184570de6 0xaca0aec4570de6 0x150a2abc5ad0b52) (w 0xa0424145a982de 0x1af412d85a90e96 0x64416485f30af2 0xd642a1857706aa)))) (q (q (q (w 0x574018857108ae 0x74069415d8de6 0x1d6a00ec63f0056 0x1912015c1010206) (w 0x1092069c16f0ade 0x7ca140c429075e 0x1edc1fe41f3807a 0x1b424743598f32)) (q (w 0x1d1c1ef442987f6 0x87c09883508907 0x11042a7842e8ae3 0x141e37085068b53) (w 0x14a2274c4e90879 0xcbc1a743ad875a 0x17ce2d384048bcf 0x12b22fdc0670b25))) (q (q (w 0x19022fec48506ce 0x16a2081c74b0206 0x16a621d844906f2 0x17fe222804309c5) (w 0x159c21686bb0b69 0xe6412d86348c03 0x1dca1ccc4570c1a 0x14da301c0df0646)) (q (w 0x159435181ab0052 0x8c42b786890ac2 0x7c0c783490b2e 0x57413e827904ea) (w 0x1f4412142318a86 0xe6229bc2370b0a 0x115c25d83490c02 0x145a1ccc05f02ba)))))))))) (q (q (q (q (w 0x8c22cbc4fd0706 0x17c00f85370632 0x8c62cb825b08ae 0x14de22b805f0c82) (w 0x6942df831708f5 0x155c1598243036e 0x69410e8398834b 0x8c4159853703b2)) (q (w 0x17c22b84bb04b6 0x5c42f841a58b2e 0x165c2a1815d08ae 0x5c602f84570e96) (w 0xcb409483a90281 0x180c160414182ba 0xcb40b8801f0282 0xd542d7414180be))) (q (q (w 0x150c067815682e3 0xd542a1828f00be 0x8bc065423180be 0x8be118855e8197) (w 0x65a118c1ef0961 0x16d410280470422 0x18620cbc6790dde 0xc8c220432d825e)) (q (w 0x15a400f842f06ce 0xc5c1ccc445078e 0x10d42b084490dae 0x1b5c1dd4537887e) (w 0x11141d785370ece 0x10fc21a85610892 0x118e15d84628a6f 0x192229bc3170a6d)))) (q (q (w 0xf1c22245578632 0x10d42b084490dae 0x14dc22082eb087e 0x96c2ac815085d7) (w 0x10c434586848b2f 0x165c21c821b041e 0x102c21d826b0042 0x14dc21f8435076e)) (w 0x482107c2eb088e 0x83c1cc820f067e 0x10fc2b086d70892 0x20f886a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1012654900665982928595003260938),(3,15302230151),(6,15302230155),(8,15302230163),(10,11543904272),(11,16241319991),(14,579421228312790904320029769871),(15,133605495595214),(16,16175079585),(19,139104530219218),(20,98416760938639),(21,72845455328593169156931729),(22,1139513522008588434),(24,1753174),(25,65289927034748691030958154),(26,355810211233259546),(32,73148646090720160426213402),(34,788210208870621214),(35,8412728724089973784721),(36,7933036814230610911367),(39,6493974569610265067654),(40,7564079388915934544008),(42,549489738181656602),(43,16241320050),(44,103366643605651),(47,1982587),(48,121510397894811),(53,1090000867967975594),(55,123709488251078),(63,68917073748276362379264157),(64,8301989684261767725110),(66,8855279414832968810608),(67,70376932401207),(69,1035949424760234190),(73,355801964828868625),(74,963813754120962079),(75,138554170097787),(77,27505977125928692286144529),(78,17594266632214),(79,17594266632206),(80,17594266599438),(81,17044175241230),(98,2028404386284037923462673126735878),(99,106994436554917855330123818),(100,15302230183),(101,1080990369238917320),(102,2072817),(103,1859756),(104,14315123789751604543522),(105,16980074668),(107,1597612),(108,91817140215858),(112,133053524959402),(117,247715573772001294),(119,125356943433888),(120,4746598883509989897574609851596936),(122,1080990361922691111),(123,9335079445721024839840),(126,797232252337733780),(129,139104530170029),(138,139104530292967),(139,16980402365),(144,16175079538),(145,16242319474),(149,562982392705753130),(150,355810211233259542),(153,12483715218),(154,16241868979),(155,16241811602),(157,9335079445721024839825),(159,14161494195),(160,15705235579),(168,8486497688185728516296),(170,1753111),(171,139104530292962),(174,15704932475),(178,680093575471693855),(179,134705275699360),(184,139104530170043),(189,1139542662556877013),(198,128656552321162),(201,123314123386405014953541657),(202,3948040130970779901969),(203,68917073721247615507734673),(208,139104530235564),(210,128657961705595),(212,34760565381070958293868591),(214,138554573062273),(215,1040450275608486038),(216,16309051578),(217,1040450275608019079),(218,76171219002316789860982990),(220,968389380350853254),(224,70726329821487465503121425),(225,1080992019110355094),(226,8301971678659553140876),(227,12685107254),(230,113263389532298),(231,1080994218401956012),(232,138554169581622),(234,599232802892935526924194168989),(240,3948067152569081397327),(241,43985767317518),(242,43985767284750),(243,355825057190502431),(244,1974318),(248,576514084523606048),(249,4169428079254035619857),(251,4612194984015662800913),(252,601711403054600417090698076354),(253,8412670175645416308881),(255,15033794656),(256,599232497561679930074878828586),(259,123709823844509),(260,481935193277063182),(262,123709555286161),(263,123709890822174),(265,977343248056573984),(266,1053944571010342955),(272,73148498561853053369696456),(273,117661972979858),(274,133055135768722),(275,138554572636289),(276,16174252086),(277,76473524266702093262626986),(279,1523835),(280,8855274878243026100282),(281,549489738181591066),(282,12684861530),(284,118761685926067),(285,581012736281559062),(286,4353868498392762753046),(291,576514084792107088),(293,8634085135073625366571),(295,1080981565830078553),(296,355801414670401553),(297,85214298890262),(298,564568668109031520007813087392),(305,995380737988059218),(306,6419876808651683659807),(307,4501487489178541875226),(308,70376932171831),(315,70376462573655),(319,837755294745616398),(320,1135039057962737692),(321,265742616665235481),(323,576514084792041504),(324,562999986703786013),(326,4612194978517701885969),(327,139104597401773),(328,265729422391451670),(329,3579078210303484485654),(330,4243233072696968011855),(331,1080925488522059808),(332,133049564938337),(333,463918595744325646),(334,3210089279036695240729),(335,139104530170017),(337,16241279009),(338,64985297376998169187655754),(339,16376553667),(340,265729972281516046),(349,85768014356507),(350,851243555451494426),(352,1695790),(353,3357663238224448061471),(354,1099011914909532372),(355,9335147008512400982216),(356,15705358563),(358,1876184),(359,1941675),(361,8412728726838752960706),(362,4390798024131817627662),(363,4353895526037841174575),(364,15705383139),(365,211686776753012753),(367,9335156016262552576187),(368,1035951068188459104),(369,9335147007963584495793),(371,139100771721389),(372,535981688145772576),(375,1022384192871030826),(377,517963990832963606),(378,16912441398),(379,6862891406991749799958),(380,8486340022605814562863),(384,139103926231197),(385,4612167953620597694493),(388,4353895502396998934550),(389,517970585956311087),(390,117649891909646),(391,76472970819354333076275345),(392,8929305125893824938171),(393,1859759),(406,4612203982416274448413),(407,4612194978517702271008),(409,4243165518152532975645),(410,125356876333212),(411,1035907082286850064),(412,4501415414540529909789),(413,594280135930730812713012420802),(414,247715573772009497),(416,9039454100151123853362),(417,6604483882421530288210),(418,83015275634702),(419,9335115465721481019580),(422,9003105606938956292282),(423,15436013658),(428,123155771564063),(430,8485749997727241191438),(434,15436791927),(437,139104462790826),(438,8301998706305638080641),(440,8633923006042299809964),(442,138554706452504),(445,4722929492202868924445),(446,4169428061659701960721),(447,42041703709571509027373613433740443820),(448,16241868923),(452,4612235521361185693788),(453,139104462790831),(455,133605965349036),(457,941322697374924832),(458,58829174300726),(467,972895731106586825),(469,133049497895026),(470,138553901154423),(474,1013428677307007121),(475,8412728729037172129949),(476,3187043),(477,8590934134),(478,1035908187906162790),(479,72846193360510444545245341),(480,1135040162104877170),(481,1139543762538422386),(483,68727664984177),(485,702641815480746012),(486,1409078),(491,14362001441),(494,11879456880),(502,1409048),(508,16241393782),(518,1053922586415644778),(519,6862598652675005603862),(529,1892398),(532,6040051735),(533,391843406298734618),(534,72846193360509896266252482),(549,139100771729578),(551,80273610948662),(552,837749804301860922),(553,409857804741091353),(554,13825835086),(555,16913350779),(556,131956428775454),(557,76170960414542115163725850),(558,1008886590141939808),(559,8412728714191080497297),(560,563003285842886688),(561,5755902115538170208315),(562,1013428677374484683),(563,16912842876),(564,1135030265225158734),(565,119311374639250),(567,68009752050134652458107025),(568,11611119761),(569,126458870415393),(570,16241320023),(571,12684861494),(572,103366643761299),(573,9335147007963584798933),(574,436899193714614286),(575,133049497894999),(577,126453501845520),(582,11544002588),(594,47832447205407),(604,16309330130),(605,15705071739),(609,626470203914108515179959017666),(610,1080987069696835665),(619,16241393751),(628,138553498542110),(629,131956898398286),(630,1925166),(632,16107536496),(633,16173875254),(634,56220363535608104033181718),(636,11744690230),(643,1135035757279961163),(649,133056611483762),(668,1080977166776877137),(669,8855274904080005603375),(670,216198623455862801),(671,1135039061318180942),(672,70376663769147),(673,15704998011),(674,409860003831472142),(675,73148645676354357474746385),(676,4169446078257234698257),(677,8633913991687494156302),(678,8965991420966902775942),(679,70376932302903),(680,121509860958346),(681,409860003831472150),(682,139104596893867),(683,132500815208463),(684,1085491219751624864),(685,1085491219751575712),(686,36876480659243698424832029),(687,16912957563),(688,9335079445721964413122),(689,64685131768267484426321934),(690,8412728724089973891266),(691,16980418780),(692,14362271774),(693,96218878574749),(694,139099966382240),(695,16980418748),(696,1094498968694907027),(697,139100771729562),(698,14430003350),(699,139104530219186),(700,139104530268376),(701,8929151952371149299727),(702,138554572283928),(703,15369625702),(704,4353949563185317470233),(705,131948912320545),(706,14497112150),(707,76473450448213247899746464),(708,8264988119618695200826),(709,113253321924623),(710,126449877377063),(711,211686776753045521),(712,97309933518862),(713,837755294745616406),(714,3947959048583153762335),(715,72846267147486740793065632),(716,98414209982486),(717,531481384569921558),(718,463901001343385614),(719,8154037410059590205548),(720,8966198610192349454549),(721,508932599234830350),(722,123160135016604),(723,531454995955179545),(724,138553901187102),(725,531472588476923929),(726,1085491220020134095),(727,139104597278907),(728,1013428127551529110),(729,972895731106144403),(730,8412728726839155589314),(731,1026944424662892738),(732,126458870554720),(733,4280162589091381600311),(734,128657893843040),(735,8486475169637500305608),(736,1099010265910542536),(737,1089989871509561545),(738,8597218685024632193230),(739,8892357587952331268290),(740,1135040162575352020),(741,123709555318944),(742,128657222721642),(743,102815948423322),(744,1135030814645682332),(745,414381199000559647),(746,4722929492202801815581),(747,783705503623798799),(748,131953878589552),(749,131957099815024),(750,139104060407995),(751,1080983222009856096),(752,123709823754385),(753,102815746990234),(754,70377133752427),(755,69517846849850089507774496),(756,123709488251030),(757,463901001544753174),(758,9335147007963584495788),(759,391843406298734606),(760,15302287532),(761,8854968641712957046815),(762,355801964828901393),(763,16242073779),(764,10470162465),(765,837755302731579423),(766,126456320417850),(767,1080977167783157775),(770,4722929486155488100384),(771,38690238463189494440665179),(772,123157987418142),(774,9335151511563212128460),(775,8966090515553747280019),(777,564568668145920500156685615261),(778,846779546028318867),(782,4243161012903637934105),(787,1425454),(789,73753330469601033963888840),(790,123709823836368),(791,139104060514492),(793,9335079445721964552386),(794,130307229155533),(798,4722929486155488100432),(800,139104530301148),(801,9335079445721091948704),(804,113259361722383),(806,103365838348433),(808,508950193568473105),(809,1053939631262097546),(812,102816283861146),(813,1040450275608510671),(814,1035941169831927838),(818,508960090113040416),(819,4501487489728901693519),(820,4353823444802960932889),(824,4612167953620597465117),(826,8854941606371297329178),(829,355801414938869777),(830,16241754226),(832,1139544860908806301),(834,1409054),(835,12483657786),(837,132503701921952),(838,1409114),(839,508960090381475872),(841,1139543759182471338),(844,1089989871509602502),(845,131956831346800),(846,132503768899729),(847,121510397894802),(849,139100771664026),(850,15302230187),(852,8892357587952868016288),(853,129205167038618),(854,72846193360509896198996128),(855,133055337078985),(862,1026940026482163906),(864,1139544859902181549),(865,1974499),(867,139104530301116),(871,1080992561818869790),(872,118761685926034),(874,16912441374),(877,1026940026213728402),(878,138544975421470),(883,15771557918),(884,15704883306),(885,1080977166776803382),(886,11879456822),(887,68917073721255315042222240),(889,16242262139),(893,4722803382617142591520),(894,4612194984014454841361),(895,88517128732688),(897,3800421136337515962385),(900,4612194984014454849553),(901,10470252679),(902,9298240005716869087344),(903,914334090999971996),(906,1080943078694838302),(909,85765866643483),(911,15033565217),(912,216198623187427345),(913,37783101309053013278023727),(915,15436447846),(924,139099832058001),(925,8929287110393790283914),(930,4612235490020875804698),(932,3209999211442194341917),(933,139104530170044),(934,1008927826727501980),(935,68917073743777711762563266),(938,837719562094108699),(939,138554572234864),(940,12483256350),(942,4501523500931586908202),(943,134156727894202),(944,950362888019001491),(945,3948040130970779901981),(946,15302271147),(948,15436013683),(949,128651182866538),(952,128655343706142),(955,7600409871577010921494),(956,2914851293618390671377),(959,8855491099955487432747),(960,138554169581598),(961,927843781712404495),(962,797195961876471822),(964,837755296490455054),(966,15368953979),(967,102815948341393),(968,8264573738418553749530),(969,15436013592),(970,12483256374),(971,97313288888351),(972,10469777441),(975,9664471073),(979,4169401060405050335257),(980,9298212957725321977899),(981,139103590678740),(982,129205099520078),(983,1080994214576504976),(985,3357573164031870754841),(986,10469466139),(988,126456320450662),(990,3948017612972643278877),(991,8855085699568268197902),(994,13893058683),(996,1035942827086372998),(999,15101255875),(1001,15436898511),(1002,15369773271),(1004,76171255940832136789590160),(1005,94561154244623),(1006,8892366559413766381584),(1007,1026944424058831005),(1009,576514084792107040),(1010,950328246959071261),(1018,126457662595150),(1019,128658296463466),(1020,12483715223),(1021,8966135552100313743546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2576071,get4 s2576071 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2576071 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6e1ef829b07a9 0xf3a0b3c1670741 0xe7a0e0c49b0382 0x13da175c0fb01fe) (w 0x3fc31743998d32 0x17c11943a181f6 0x8ce282842700fa 0xf940e4806b0a8d)) (q (w 0x46c240811f0466 0x9f413580f30226 0x3ec07f86c705d6 0x72434984b28393) (w 0x3ec07f86c701e6 0x123c2c083fa8393 0x16ec20842338666 0xccc26043df8836))) (q (q (w 0xd4c11983de8667 0xbac13e826b06e6 0x3fc36384750742 0x1d2421d423381f6) (w 0xe861ef8463091e 0x104a119c2330391 0x1ec02a43df8d26 0xb9c02f826b0862)) (q (w 0x3fc36383df0436 0x3ec07982eb04fa 0x15434984a680ab 0x1b1c07981c90466) (w 0x15601880fb01fe 0x15840db81810571 0x15411b85850d32 0x3ec07f80d50d8e)))) (q (q (q (w 0x104a02ac2eb04ea 0x158207dc07b0576 0x3fe13e841f082a 0x72625584a10ac1) (w 0x3ee38d80fb094d 0x8ce0bb80550305 0x123a15dc2e50ac1 0x3bc0af42e58eaa)) (q (w 0xf7e16681a085d7 0xd2e1ce874d0695 0xf7a1cec7910921 0x194c07844398206) (w 0x1fc16982b481e3 0xf8c01c844485a7 0xfec1bc8408887f 0x13de1d8876a88c7))) (q (q (w 0x105a174c24d05d1 0x1d8401645378cca 0x86c11d454782de 0x76432084270836) (w 0xfa4038824d0c86 0x9e412d84190822 0x76620a841f0b6e 0x8ee0f6862d0989)) (q (w 0x7a20ac25b0571 0xda401884198632 0x110220fc36300ae 0x9b433344c58ba6) (w 0x1fdc3fd8219069e 0x10e429483150d86 0x5241b180570752 0x18b4285831909be))))) (q (q (q (q (w 0xc5c20f83690062 0x9b4174458186ce 0x95c1638529069e 0x160412e836300ae) (w 0xda4018862d0a16 0x95e1b38317083e 0x2dc05a87dd0841 0x1e4c12b80a5016b)) (q (w 0xda4018862d0a16 0x2de1b38317083e 0x2941b380b50f25 0x82c10e85be816b) (w 0x16fa105c25b0b8e 0x2d41434257874e 0xe9421c852904da 0x82c28581ed083e))) (q (q (w 0xc41b180570632 0x132428a80b706d2 0x7c212ec31706ce 0xe9412e824d016a) (w 0x2dc105850b03da 0xc641b385150992 0xc41b18057062e 0x2d618b834f06d2)) (q (w 0x86410382890841 0x14a41a7862d04ae 0xda4018801f0872 0x2de1b3836300ae) (w 0xd3c285826d0989 0xc400f84390a52 0x15c1b380b706d2 0x11cc149420b86c6)))) (q (q (q (w 0x86412280670882 0xda4018834f0416 0x2de1b380b70a16 0x7bc126863d069d) (w 0xe9426f80b50d36 0xc405b825b0a16 0x11ca105c36706d2 0xda4018836704b6)) (q (w 0xa261a6802684bb 0x19041aa83050592 0x2dc35e820b075a 0x15c1b48031003e) (w 0x132428a814906c6 0xd5414440b786ce 0xa263e9875e8417 0x15c1aa80b70292))) (q (q (w 0xa2402b429386c6 0xa2605b814906c6 0x96c12e86050a15 0x167c3a7425d849a) (w 0x132428a83a9074a 0xd9c1498529016e 0x15c144835706a6 0x181c28542c786c6)) (q (w 0xa241a9834f058e 0xea41b382930a52 0xc7c3fb4289874a 0x2d434d828905fa) (w 0xd9c1498529016e 0xd3c149852904ba 0xda40188367074a 0x460ba8010816f)))))) (q (q (q (q (q (w 0xeaa0cbc0bb032d 0x1b416d425d80be 0x15c14c83f88513 0x1b402b81428527) (w 0x111c094849d080e 0xad42f085b6858f 0x111c14483e485d3 0x112c0b780ef017e)) (q (w 0xa641d785110a6a 0xb1c24e851d04ba 0xa8c2408531080e 0x144407b8534858f) (w 0x134c28e8299075e 0xd5e0b6869c869b 0x111a163c123058d 0x139428282a30586))) (q (q (w 0xb1c24084b30632 0x127419e8446874f 0x9f4213807d080e 0xb1c15184b3073e) (w 0x5dc33e43ab8786 0xce421343ab8756 0x39402f816302f2 0x12cc28283ab0a5a)) (q (w 0x14441e082c70902 0x152422343398532 0x1e121e1c0bf07ca 0xd340c187390af6) (w 0x14b419c867d0786 0xf041d385310756 0x12cc24082990a22 0x97612e8505058e)))) (q (q (q (w 0xa6614c83c10a21 0x972163c0e70d25 0xc9412e43398642 0xa6614c83ba869b) (w 0xa4c288836d04b9 0x139404d850486db 0xb1c31a81cf0406 0x1444151825d0bba)) (q (w 0xa44259409b8526 0x26c2138447080e 0xf9403685130782 0xac42138447080e) (w 0x144405e80bf055e 0x15b433e409b8526 0x15c04d829904ba 0xf1c29a409b8de6))) (q (q (w 0x134c28e82b30ac2 0x1bcc149851100ae 0x48e09185310136 0x134c28e85610531) (w 0x1bcc149851100ae 0x96c1b6859280af 0x111c203806d0a26 0xadc09182a3017a)) (q (w 0xa4c288809b00ae 0x14140f0839880af 0x111a04dc34d0a4e 0x1474321412388a6) (w 0xa4c28883c109a6 0x2f40918426839f 0x14141498511080e 0x26c2724123839e))))) (q (q (q (q (w 0x7b40fe81bd036e 0x15c0cd85130246 0xce414985110a5a 0xdd41dd4057893a) (w 0x10b410e82568137 0x1064091c5ad0566 0xc6412d81b48337 0xc5c0cd41b5862e)) (q (w 0x66e12d83f507fe 0xfbc052812d07d5 0xfdc2c380670636 0x10b40cd85610b86) (w 0x6d41fa83ff04b6 0xc5420181cb0066 0x158413585c307ee 0x96c216805f07f6))) (q (q (w 0x66c0da83f507fe 0xfcc0b9839e8067 0x1ec04182fb07d2 0xafc0e5809f05da) (w 0xfec02f83150806 0xfd41ff8587014a 0xec200819b00ae 0xacc10883c507d6)) (q (w 0xcc13a85ad07ee 0xce18b825b036a 0x5ce21c82bb0af1 0x66e1dd83230f25) (w 0x1b420dac07b07f5 0x8cc06941bd844a 0x18d416f8310839f 0x7862ee85af053e)))) (q (q (q (w 0x1ec2e185f507ed 0x57a101c3eb07f6 0x16c403a870b059e 0x5bc00f86c70c1e) (w 0x2fc10183c4844b 0xfa40f08561044a 0xffc0e780a5017a 0x73e019825b07ea)) (q (w 0xebc1f880170135 0xcc20281cf0812 0xfbc1be8400802f 0x5c00f83270646) (w 0xfc405f83c507d6 0xfb204dc033080a 0xcec00f87d90f1e 0xffc04d82b90b96))) (q (q (w 0x73c019825b07ea 0xfdc0da867a8137 0xf141f5801703f2 0x81c15980bf07d2) (w 0xfd41ff809b056a 0xfaa00bc03304b6 0x2fc1f483c50ef2 0xad4103809b814a)) (q (w 0xfcc12d801f036b 0x6d20e7c3f7002e 0x5c1f983f704b6 0x75c3578216836b) (w 0xfec196840883af 0x8340cb856107d2 0x73c02b81b503ae 0xfc412d83f507fe))))))) (q (q (q (q (q (q (w 0x6d6019801707e6 0x6d415c87df0135 0x96c1fa83ff07ee 0x158204dc01707e6) (w 0x4bc3a284090b86 0x26c11783f100ae 0x96c1f580790566 0xffc1fa87df07d2)) (q (w 0xb220dac01707e6 0xd540d0875f051e 0xebc0cd41cf82e6 0xffc0da81cf0812) (w 0xcc202825b07ea 0x66e04d8017045e 0x102402b812f0e89 0x8bc1f884c30b42))) (q (q (w 0xfa41f580790aca 0x26c0cd833b040e 0x96c1ff83f50066 0x6ba0dac01707e6) (w 0x2941f581b50bf6 0x66c19d82b5040e 0x96c1fa83ff0136 0xeea019c0170066)) (q (w 0x334202409b86ca 0x66e1d884090766 0x6d61e7803b0915 0xc6c0b783210bd9) (w 0x1d2c030802683af 0xc4c0eb80e70b9e 0x1242030c38b02de 0x50c0ebc49b0766)))) (q (q (q (w 0x1bcc01884750776 0x3340aa85730252 0xff20fcc69301d2 0x10ac22c419b8336) (w 0xecc33a420383ae 0x85c04e843c842f 0x11d40aa83bb03ae 0x3340fc80770062)) (q (w 0x3bc05280e90de6 0x7e60b786930ade 0x85e21d82db07b1 0x86c13183430ae5) (w 0x2fc3138155042e 0xd4c2ee80a503f2 0x155407c80ef0de6 0x15c23a869301d2))) (q (q (w 0x1840b7856f0062 0x3a61aa855480c3 0xab401381730591 0x3c23d82230ade) (w 0x5bc23c83010112 0x3e03080e90b9e 0x2260b782e70305 0x184044800f02e1)) (q (w 0x3c387822a801f 0x56c04481710122 0x1840b780e90b9e 0xe4c029400f819a) (w 0x169438580290046 0x1b1c082826b0302 0x1d2c10180910182 0x3c2e78077019a))))) (q (q (q (q (w 0x3a40ad8089014a 0xe74018816f00c2 0x2242e780a500ee 0xc4030800f01d2) (w 0xecc27d400f81a6 0x1c424d40238a06 0xecc1254029880a 0x14e31380cd0efe)) (q (w 0x18605180830a01 0xe4270813b07c1 0x20e28b84cd0086 0xc2074c3b309ed) (w 0x17442cb814700e2 0x148c06f86a9077e 0x8409783170806 0x12641d280cd0242))) (q (q (w 0x3a42868517099a 0x41625780f98a56 0x414010868b0dd1 0x416074850d0a56) (w 0x38421c82250ac1 0x5bc007830104b6 0x20c03680608277 0x14bc09d84af0932)) (q (w 0x3a42868105075e 0x110c07184cd0a2e 0xec43d440618806 0x39408380530952) (w 0xa54018405380c2 0x6dc2bc869900ae 0x158415584a7037e 0x12ac250826b04ea)))) (q (q (q (w 0xf410484a68107 0x7b404182e907a2 0x12ac07b86430946 0x20e03080e50942) (w 0x20e041808901a5 0xc5c038859b0e4d 0xe9434583ed079a 0x5c62cc815a820b)) (q (w 0x5ce1d2849b0052 0x127c204807102e1 0x89c0b58173075e 0x96c01883a5020a) (w 0x1c9a082c0e30106 0x1a2c0b9c3cd0352 0x18418b84550242 0x6a608285590d16))) (q (q (w 0x156c0dbc31702a1 0x15640d48031056a 0x1e3c11341a9820a 0xb3419d801f0fb2) (w 0x161415c85cb056a 0x5ac11341f98062 0xf9c1d783e28407 0x127c1d7849a8413)) (q (w 0xe942d584088437 0x50a112c21b03f2 0x4a411283af0052 0x86c113816b02b6) (w 0xe9408281a903f2 0x512082c08301c6 0xfcc06f83a500e2 0x6da0a1c0e5095a)))))) (q (q (q (q (q (w 0x96c356855b0632 0x12c418b81430062 0x128425587a9075e 0x3940418105042a) (w 0xec4233408380c2 0x41634580cd03fe 0x5bc0c182e301c1 0x20c0298105035a)) (q (w 0xb642bc408381c6 0x76c04886bd0696 0xd54363874b054e 0x3c351856f01c2) (w 0x4ea082c1ad02de 0x15bc11b825b0b0a 0x13420a1c16f001e 0x3aa0a2c4d5075e))) (q (q (w 0xebc2028445087e 0x112414484088353 0x6a6104821b0352 0x6de28c83af0a3d) (w 0x7e622483af0889 0x8960aa806d002d 0x2fc05281430351 0x50e04180e3020a)) (q (w 0x10c20d4c22505b5 0x2fc1f983d10512 0x3940a1821500a6 0x50e04180a500c2) (w 0x39402980bf09e9 0x14e04180a500c2 0x85628583b10a51 0x14c1d2817f02e1)))) (q (q (q (w 0x8a2029c08301c6 0x5c601084910762 0x8a620483b107f9 0xc40368017019a) (w 0x50c0b8805300e6 0x14c03683f30106 0x394041814302e2 0x840a1401780c2)) (q (w 0x5c27440538106 0x5e0a180cd00a6 0x127a029c0e90a19 0x42a030c4910762) (w 0x5c09281130aae 0x3a61d784088107 0x47c104853d03f1 0x20c00b8113044e))) (q (q (w 0x50e2fb82388217 0x38409b800b0ca5 0x41c171813505c6 0x9a041c10b0106) (w 0x414099806305de 0xe8c36382fb059e 0xdbc122405380a6 0xdac06980590aaa)) (q (w 0x4d409b85f7001e 0x60c00b80cd00a6 0x1642f440538106 0x4d409b85f7001e) (w 0xb3c09d81ce80b3 0x1d2c36382a7055a 0x4642f9410b86aa 0x15bc08541378a7a))))) (q (q (q (q (w 0xe942d3835c8217 0x14c08580588277 0x822029c0830306 0x8410d81f9026e) (w 0x169a02cc3a5017e 0x66c2748061074a 0x4a400b818300b2 0x552029c0530106)) (q (w 0x284041c06d0066 0x4de0fc821b014a 0x5c610480a90141 0x8ae29483af0a49) (w 0x18c14084b90021 0x460fc813302e2 0x14005804d009d 0x40409981370022))) (q (q (w 0xc4039822702d6 0x7e4021821b020e 0xdca008c3230a7e 0x17a4124834905ba) (w 0x5ac3fc404d84b6 0x460088227009a 0x4600882030269 0x17a40188073028d)) (q (w 0x80c099805b00c6 0x7e4008822b01be 0x14c09483a50436 0x18c25c85f08023) (w 0x5bc0bb8133026a 0x5f40298011009b 0x1ec04e401180a6 0x1a143468225014e)))) (q (q (q (w 0x5ac0e383ed091a 0x48419f813502da 0x11a2008c01100a6 0x13e27480430632) (w 0x8542f5806d0451 0x440308129062e 0x16e00880cd09d2 0x16c026c04d0359)) (q (w 0x15a008c0530022 0xe8c3ae40538eba 0x37c027810e80b7 0x5c0308317042a) (w 0x123c18184f2809f 0x16c24f84770822 0xcac00b812101f2 0x1e22030c163009e))) (q (q (w 0x2cc18c84a3007a 0xfcc34381750826 0x1a1201ec06107a2 0x541f680b30352) (w 0x5ac0b681c7091a 0xaa201ec04f007a 0xc2030c0390152 0xc5c22a8173082a)) (q (w 0x2fc37481210632 0x2fc015804f0422 0xae027803d0422 0xac02780210305) (w 0xf600b810e8057 0xac089853d0881 0xc5c19b8317002e 0x10ba027c02b024a)))))))) (q (q (q (q (q (q (q (w 0xcdc02780df0a7a 0x5c01581250226 0xac0898109062e 0x1642015c0cd002e) (w 0x1ef4346404f802e 0x184208406384d6 0x151c2d94061879e 0xb60078573005a)) (q (w 0xb2054c0770ae5 0x112c1b8855506de 0x29413f40b38602 0x440c180b30602) (w 0x5c05f87bf020e 0x116207cc1830056 0xac0eb80a501d6 0x3e607c81830336))) (q (q (w 0x42625883b30951 0x48621283b30839 0x15a07cc04f01f1 0xebc295412585c6) (w 0x4e405041358a5e 0x2940fc8059007a 0x86c0d6804f0306 0xf6015801701f2)) (q (w 0xe8c17881cb0a05 0xac29f8135002e 0xc8c0b6870c80b3 0xac10d80df0456) (w 0xee401280c681f3 0x53c06880c5025e 0x3e4258812b02a6 0x133c299805905fe)))) (q (q (q (w 0xf40b180170746 0x36c0618135036e 0x37c115832301ba 0x5c2d1802b0436) (w 0x140a012c02b0412 0x4d40e58507075e 0x4040e281ed03c6 0x9405f804f044e)) (q (w 0x37c11583230a7e 0xac0d6821b007a 0xa403880e8804b 0x9408740298436) (w 0xecc0ff4025802e 0x15dc029404f89e2 0xe8c3438117079a 0x5bc0b18011002e))) (q (q (w 0x9601e802502ee 0xf60fc843501ed 0xe410483d301ed 0x7e201ec649007a) (w 0x52029c2090072 0x16601280bf0fb6 0x3dc2b7816300b5 0x15dc021805708aa)) (q (w 0xf3406b80cf0d0a 0x4400b80d30d0e 0xac1138059004a 0x60c102846e80b3) (w 0x10c05f811f0a7e 0xf202dc1f900a6 0xf12038c0d50e72 0x175c01c80fb067a))))) (q (q (q (q (w 0x80421840c3820e 0x2cc061842f0e2a 0x5dc1808017020e 0xc8c1648577014a) (w 0x4403880bf0c92 0xac012805900b6 0xf6c1d9843e802f 0x13a01cc4590072)) (q (w 0x1e42c44059823e 0x484036809d00ee 0x60c05280b90336 0x5dc027405b83ae) (w 0x1164008805b00e3 0x6b4012803900b2 0x13c202dc02b002e 0x27203cc1ad02ee))) (q (q (w 0xc2c03684b10152 0x1e40c180a50336 0xb24292857700ae 0x16c1d984e30646) (w 0x1164021803900b2 0x6b40eb80250022 0x60a008c02b002e 0x149200bc1ad00e2)) (q (w 0x8a012c50b0766 0xccc0e4402b80fa 0x9840ec85b70062 0x9ac13c827d04b6) (w 0x49c0b380d500aa 0x73a01cc1810f5e 0x1560d8874b0c66 0x166018825b0b09)))) (q (q (q (w 0x2fc321830f05d1 0x1c6067857680b7 0x1e625883af0969 0x37c02c83a50cd1) (w 0xc7402b84c9025e 0x44250813306a2 0x1224009818f0322 0x514037800e80b3)) (q (w 0x63c0088059062a 0x8aa02cc3f50316 0x86c1d2831d0b36 0x1722014c0110052) (w 0x22c0a8801f037e 0xc7415a82b9063e 0xa4018406f84b6 0x682014c01100de))) (q (q (w 0x55c1aa82cb051e 0x158c30e865c80df 0x55401e85f9042e 0x984018834702f2) (w 0x15c18e824d04b6 0x3dc02d801100de 0x164014864303da 0x34352873a807b)) (q (w 0x44037803d0b96 0xe5c1bf403d8052 0xf418285b7056a 0xa43218011020e) (w 0xe40c1403d80b2 0x41c01e81770112 0x16c008806f00ae 0x157201cc02900b2)))))) (q (q (q (q (q (w 0x3fc069868702c6 0x12542b3856f09fa 0x15c01c819d01aa 0x441d1802900de) (w 0x42014c011062a 0x1c0c1fb4039862a 0x3dc20081ed078a 0x15f418e864300b6)) (q (w 0xffc01980310072 0xa600880590052 0xf141f5815505b5 0xa405f80a50066) (w 0x16618e8010807b 0x14e02980eb03f1 0x784016801f0285 0x2f4007825b063e))) (q (q (w 0xb600880290042 0x1cea037c53b05f1 0xacc1c8813b01c6 0x95c0cc83730016) (w 0x19242df85c50da2 0x1bc0978011063e 0x16401e8053005a 0xa405280bf0042)) (q (w 0x4ea03ec25b00ae 0x7341c8806b01c6 0x6ec00582b306e6 0x1a640de81990d5e) (w 0x1bc09786490442 0x96c0bd831f00ae 0xb42b7805500fa 0xf402c80530022)))) (q (q (q (w 0xa405280bf0042 0xc1c252868480fb 0x22e008839f0113 0x2241cd83530741) (w 0x1f4018808b04d6 0x15bc02a8057025e 0x14c016806f017a 0x2940108059007a)) (q (w 0x5fc01480bf0022 0xaa4242403d8052 0x104421785d7005a 0x294083803d0436) (w 0xa401080bd017e 0x4343d9853a8043 0x24432484590d56 0xdbc0a885a508e2))) (q (q (w 0xa3c00b839f014a 0x37c18f802302ee 0x440d6831d004a 0x13c010803903ae) (w 0x190200bc0210072 0x5c0cd4025803e 0xc1c02740178042 0x6b400880170053)) (q (w 0x4200bc0210072 0x8401c81ad0052 0x8401c804e8053 0xa1403280fc805b) (w 0x15440e9800b005e 0x3cc1cf835b00d6 0x940168177051e 0x6b418f80170052))))) (q (q (q (q (w 0x5e01c80210022 0xd5402b85bb0045 0x440eb828f06a6 0x5c00781090062) (w 0x13c01c8021035a 0x7a4008c0210072 0x96c1798030802f 0x17e404e4021849a)) (q (w 0x20c08e808d00f6 0x81a012c0110c4e 0x94010848d04fa 0xb8c02b811b0106) (w 0x860088627019a 0x44313811b0799 0x46c02740218042 0x33401080110c4e))) (q (q (w 0x1ecc1c581088043 0x75c0088627067e 0x1ecc0844025819a 0x15c1aa8555020a) (w 0x13c0eb819b004a 0x840c180a5019a 0x29404182f6804b 0x9405e810b0716)) (q (w 0x4431380210306 0xa40e084f88053 0x840c18025017e 0x8606680110c4e) (w 0xfea012c0110581 0x123c20d84a70506 0x842b6810b0716 0x1a3400886270602)))) (q (q (q (w 0x33401080230042 0x8e06684590043 0x3542db836f0d81 0x6ec34c80308053) (w 0xdcc2e087b50082 0xb1c21880bd0746 0xa40bd80250216 0x334010856d086a)) (q (w 0x443138023064a 0xc9422082bf0682 0x4bc22183a50746 0x42c02b82c70862) (w 0x44313856d085e 0x1a12011c0210046 0x123a010c0230042 0xc840104023881e))) (q (q (w 0x13b2010c0110c4e 0x5f401040258022 0x5e4031848c8053 0xc9c22a80250dd2) (w 0x840bb80110c4e 0x16c0258110804b 0x1a94064800d000e 0x189c19380250ace)) (q (w 0x5dc06b80290022 0xaf402b400d8042 0x334026817700e2 0x4840158021001a) (w 0x840bc800d019a 0x340bb83cc801b 0x5dc343400d8042 0x36010816f001a))))))) (q (q (q (q (q (q (w 0x44313831b03f2 0xa0414180788043 0x89c2be856b02d6 0x8400886270306) (w 0x9600680170436 0x189c19382510a7d 0x84041857d0022 0x9405f82090436)) (q (w 0x860068017035a 0x5c010811b044d 0x3600680110c4e 0x153437940118776) (w 0x16005800502ba 0x2e20183770811 0x5e273837709c1 0xd62010c3770a45))) (q (q (w 0x26a012c0a50ad6 0x341344029801a 0xb600683308057 0x140c24d84530849) (w 0x21a017c445080a 0xde42734039801a 0x10600681f0807b 0x15a025c00d0fc5)) (q (w 0x87402b404d86aa 0x14e10f8056809f 0xe3202ac34900ad 0x341434059801a) (w 0x196006824680c7 0x1752035c13100ad 0xcfc357406f801a 0x1e6162805680e3)))) (q (q (q (w 0x15a03ec00d0df5 0x3413b40878aee 0x22e36380568113 0x15a046c74b00ad) (w 0x342a0409b822a 0x2ce006837a8153 0x15a061c5a100ad 0xe3c02b401f803e)) (q (w 0x31e19f80e0818b 0x15a013c02700ad 0xcfc1c040c98af2 0x34e00685e481a3) (w 0x35e19f800d08fd 0x1bca02fc33f00bd 0x40c02b40db867e 0x37e1ef805681bb))) (q (q (w 0x386006833f09ad 0xb82071c00d0b51 0x15c402b40e9801a 0x3ce105805681d7) (w 0x15a07bc00d0a9d 0xcfc1fc40f98872 0xcfc0ea400d801a 0x3fe091805681fb)) (q (w 0x4202bc1cf00ad 0x1da4008410186be 0x41607b83bc8207 0xc2084c26b0095) (w 0x35e02f825b01ae 0x42085c0af085d 0x29c1f8410d85ea 0x117a08ac42f0822))))) (q (q (q (q (w 0x4540528489092a 0xf3c056842e822b 0x124208ac3f1022a 0x42e1f881150216) (w 0x125424480bb08bd 0x2f412a82068177 0x9ec0fe86ee822b 0x45605e8115076e)) (q (w 0x3208bc6130569 0x3f410341218ed2 0x125400683610062 0x3f609080d70912) (w 0x48e05e82d30fbd 0x1fc0da801f0619 0x10bc0858489092a 0x24c040407f81fa))) (q (q (w 0xad412d825f02aa 0xf3c217810b00fe 0xbaa03fc0bd0176 0xd92040c0b902da) (w 0x8bc008409384b6 0x3f62a180108177 0x2ae22e80ab0795 0x32093c31f003d)) (q (w 0x1e6421e400d86c6 0x40608084968257 0x7bc24d83170205 0x4be02f80d70922) (w 0x4c600883230ed1 0x4bc24583230201 0x42c126804100be 0x123a06bc0d70922)))) (q (q (q (w 0x49c2b341018152 0x17c1bc81410a42 0xb2c02f807909fa 0x119a03cc1a305a2) (w 0x68c3d541278f1a 0x354093812f8542 0x93403241278022 0x13f416681ef04da)) (q (w 0x12541b3857f09ba 0x49c06a812f08ce 0x34c28b40658a36 0xd9c0978467062a) (w 0x19406a83170e4e 0x1e40084065892a 0x34e0b6818280f3 0x12541b487d509dd))) (q (q (w 0x19603c80650a12 0x4203cc32502a1 0xd9430680d588ae 0x1a7c0cf8323063e) (w 0xc6402e8223045a 0x4be2af8010824f 0x4ce21880af07e5 0x4d621780f70881)) (q (w 0xc8c18f81270282 0x1da40a08010826f 0x4e618f81270646 0x189c00882db0905) (w 0x2dc2fe413b864e 0x1d20a1c323016f 0x51602e80038006 0x504033871f0275)))))) (q (q (q (q (q (w 0x49c1918137063e 0x56c047870a8277 0x1704011805502c2 0x1702011c01106ce) (w 0x12b4129816100aa 0x14401184ff0aa6 0xc9c078818d0332 0x6400d83190092)) (q (w 0xc7c0a0823f00ce 0x7ec0a28323026e 0x4e4027818f0276 0x113a011c065024e) (w 0x50402e8023020a 0x49c0a28323063e 0x14400c80748047 0x90402e81eb031a))) (q (q (w 0x4ec0fd831f028a 0x49c09c804f031e 0x660328023014a 0x39403b85e308a1) (w 0xef4055859d0146 0xdc00d801d081a 0x63c03386270032 0x4dc18f823f00ba)) (q (w 0x42c09381450646 0x63200cc3270046 0x13a00ec1eb08ca 0x69400e85650262) (w 0x1d200ec065031e 0x8fc02e801d0036 0xc7c00c81270482 0x1212001c05d0006)))) (q (q (q (w 0x65a00cc48f0152 0x2f42e5401b80ca 0x8e03285b4803b 0x11a01bc0650c55) (w 0x19436d404780ca 0x1e03280068093 0x312027c065076d 0x19419a405180ca)) (q (w 0x23e03287de80bb 0x3ba054c0650ddd 0x1943b240ab80ca 0x396032845e818b) (w 0x1aa2077c06505d1 0x19402b40f180ca 0x16e032805a80af 0xefa07fc06501fd))) (q (q (w 0x19408a410580ca 0x45e0328116822b 0x202091c0650245 0x2d4008406580ca) (w 0x16f419280e88103 0x4441b380d8816b 0x56c02284410252 0x1a140738615064a)) (q (w 0x116304842f023a 0x31c04880dd01c5 0x1a1406080e70b9e 0xc9402286090306) (w 0x11408d8684808b 0xe0c25f40458862 0x196c00181ae8123 0x6140f384328183))))) (q (q (q (q (w 0x61416b40c7830e 0x36626383670312 0x362048c0910995 0x11b406384b70646) (w 0x440488321018f 0xd9c19284c68123 0x24624380c70122 0x2063c31d0975)) (q (w 0x18b2000c09100d2 0x5bc0554069808e 0x1d5c2ff80a1014a 0x1114036831f088a) (w 0x3b4313849b080a 0x36618e84568157 0x12c020826f0a71 0x1d5c055844a8083))) (q (q (w 0x3a618f85da81cf 0x3a400f808d0ead 0x56435140e980be 0x2ac073875701d2) (w 0x2bc14b40ab8bb6 0xc9400d86270a1e 0x1094222840509a2 0x126c128845307c6)) (q (w 0xc8c2718445080a 0x12a073c50300ce 0x12e126826d0b06 0x12c299804d0b5d) (w 0x7c28180e70366 0x39c0d985df03be 0x214032404b89d6 0x1d8c0f184250476)))) (q (q (q (w 0x14ac0e584450bfe 0x189c0258503063a 0x42073c01f09c6 0xc8c38640e98d36) (w 0x1764055800e81db 0x2ac2ec41118eae 0x2440c940ab8022 0x5bc084808c8123)) (q (w 0xc8c07341098a66 0x426230810881cf 0x39a074c11101d1 0x42412780e9064a) (w 0x13c40b58183014a 0x3a61ee879e81cf 0x12c22280f50e41 0x57c313802f010a))) (q (q (w 0x314127816b0236 0xf741f1811309e2 0x31607380e90212 0x1ac124804b00e9) (w 0xdcc02a86d081cf 0x96c03580e705ba 0x143c062850280ab 0x1a6c055405580aa)) (q (w 0x2ac02a86588157 0x15602a80aa818b 0x31402a857301d9 0xba02ac0ab063a) (w 0x2aa017c055010a 0x4aa017c02f0096 0x414078404b86b2 0x216058858e80ab))))))))) (q (q (q (q (q (q (q (w 0xb2055c0b70021 0x344008402d85aa 0x3160e180c88163 0x1352064c0750ae9) (w 0x11c434240d1804e 0x2bc3cc80e78e3e 0x1c7c23883ed0542 0x42074c7990542)) (q (w 0xcc1fe40ed88c6 0x2c61b180b08067 0x3bc1da820d00f1 0x6e203cc0a504b6) (w 0x240c7801300ea 0x2b41e9407980f2 0x2b400a40f1886a 0x3a401980a50ad6))) (q (q (w 0x1a1200ac0790bf2 0x1e42fc80150ad6 0xc8405a4015814a 0x7fa00ac0e9002a) (w 0x32203cc0e908e2 0x6c004c0090026 0x8340a8401380f2 0x83c2f0401b856a)) (q (w 0x1e621a82590046 0x1e415a820d041d 0x28c3c780fa80f3 0xed420b8043091a) (w 0x1b400a862704b6 0x29403c80a70216 0x3a401980130096 0x42c006801e8027)))) (q (q (q (w 0x3a401980f1022a 0x56009871f0bf2 0x1c7c00a825b0569 0x10c2009c0a50026) (w 0x1c402740158102 0x8c08b82b5003e 0x6ac00182428047 0x8c05440338b62)) (q (w 0x13e00784568047 0x173400885430026 0x13c2a140718026 0x1e6008804f8282) (w 0x1e603c83250fed 0x13c19187f70021 0x189c038812c8103 0x1b404084e100f2))) (q (q (w 0x1c622184030932 0x4203cc12d09d9 0x4940c140818b7a 0x36400840a782ee) (w 0x32601580308153 0xf5a01ec03d09b1 0xb0c21140d98056 0x1264133848a81d3)) (q (w 0xb942fa40f1891e 0x128a07ac3cf0916 0xc8413240fb8462 0x4262fe8010820b) (w 0x164c05e801d0045 0x7611b85850106 0x123c24580e90909 0x7612d801c8047))))) (q (q (q (q (w 0x924121805300e9 0xda400e803080a7 0x193200ec0230176 0x154c2c983d9046a) (w 0x4b431380a10076 0x374067403b8eee 0x1654211407581e6 0x1b409e83f700e2)) (q (w 0x18a01dc03b063a 0x129c136831701f6 0x12a400f8075096a 0xec008401d803a) (w 0x8bc064822f003a 0x36006801d8046 0x91410c810501e1 0x35c245848f00be))) (q (q (w 0x641b0803102ca 0x3424782e5090a 0x11dc326400d803a 0x36191800c8033) (w 0x34085801301b1 0x4c07083d6801b 0x8e1c28070803b 0x3618e85430019)) (q (w 0x60a01dc0230206 0xf3c0b180b90dda 0xbf422d808500b2 0x1c4011849f04da) (w 0xb9424784910c4e 0x3cc1b240638936 0x3416480630202 0x8c00680ab0076)))) (q (q (q (w 0x18e01180108077 0x104400c83270369 0xec24f854502d2 0x9b40118059091e) (w 0xbf4247803b016a 0x3cc24d8071093e 0x125c031835f06ca 0x34055800d0592)) (q (w 0x4c01440198046 0x3401180190077 0x9601283ec8033 0x2aa02cc3210031) (w 0x162c2a24063801a 0x164313831f091e 0x43a042c0630032 0x1ee204cc0990b1a))) (q (q (w 0x53404c80b58bd6 0x136204cc3870296 0x2641c3831f006a 0x6402c8627010a) (w 0xd60428795001a 0xa2042c00d0076 0x189a04cc013001a 0x1cc0068059016a)) (q (w 0xd4085801307ae 0x1eb202cc0850296 0xf5c03980a30086 0x189c02c810b0026) (w 0x6401a80850642 0x162a01ac31b0033 0x18c24785450632 0x26400c80350c4e)))))) (q (q (q (q (q (w 0xd418a8022806b 0x3408480198032 0xd600681088047 0x10e0118321009d) (w 0x7940d382130491 0xc7c25180fb0f06 0x12a403380730062 0x121402186270962)) (q (w 0x4b425140598032 0x10c3138059063e 0x4cc011804f0032 0x13c18a80190952) (w 0x8bc01a40198046 0x123c082848a8047 0x8bc18f802300c6 0x8e117800d0076))) (q (q (w 0x642a180ab00fd 0x4201ac023001a 0x8c07e40438126 0xd4c138838880b3) (w 0x15c01b8411075a 0x1fdc049834f0066 0x1da405b869b06ca 0x3400c854300b2)) (q (w 0x2aa019c0350046 0xde011800d0a86 0x441b280930035 0x8c00680190a86) (w 0x704245401b8066 0x6c02bc037091e 0x15a00dc0330046 0x8c00c801b017e)))) (q (q (q (w 0x10c15c401b8066 0x8c2a1800d0422 0x3d2019c01b0032 0x6c18c8033006e) (w 0x8c2a1800d0076 0xdc03084848067 0xd400d831b0c4e 0x6600c8033017e)) (q (w 0x150c00c80ab0911 0x9a006c00d0046 0x112200cc087027e 0x10ec1e48445051a) (w 0x1f140a180108037 0xce006842f0047 0x3437387590021 0x6405380ce806b))) (q (q (w 0x1a3a01bc0b1006a 0x10dc222803b8dba 0x10f401b8033001a 0x3400a4033801a) (w 0xd401980cd012e 0x15a400f8074802b 0x1122019c00d0022 0x111421d80330e46)) (q (w 0x10c40388771086e 0x542174033801a 0x9cc0594015801a 0xde06d8038806b) (w 0x2da01ac2fd0069 0x4bc05880bb0136 0xe418e80b68073 0x189c19180328073))))) (q (q (q (q (w 0xe400c82c9064a 0xd422240198162 0x102c05c801a8067 0x3421884490066) (w 0xe403880150032 0xc5400ac00d087a 0x6e11780aa8033 0xc5c05b801901f9)) (q (w 0x47c0e24015802a 0x11c14581dd00a2 0x3bc2e8801f0196 0x19242a5401981ca) (w 0x3f2019c6270e2a 0x41c19440358072 0x11e18986268087 0x189a02bc56b0c4d))) (q (q (w 0x943134045808a 0xce0838032804b 0xd202cc01307ad 0x10bc00a805906d2) (w 0xac25e4015801a 0xe401940358f9e 0x6c2118023001a 0x1a12019c01500b6)) (q (w 0x3941e486fd00ae 0x110c21d806f0816 0x15e22486cf088a 0x2f4205806f0875) (w 0x10dc22486cf00ae 0xe4011800d0862 0x6a011c0150066 0x150c01a8023062e)))) (q (q (q (w 0x3421780150072 0x11ac34f80f8801b 0x30c00f8068802b 0x8e00f80fe8037) (w 0x32019c015004d 0x2bc01240358292 0xe60b6800c804b 0x3202bc16f0019)) (q (w 0x1a2c006405b80d6 0x18e355800c80c3 0x32034c78f0019 0x3ac006405d80ba) (w 0x1be340800c80d7 0x32039c3570019 0x14006400f801e 0x196032800c800b))) (q (q (w 0x11203ac0d30019 0xbc0064035806a 0xbe2768080801b 0x1bc12680410a6d) (w 0x3400f80dd01be 0x134013805b002a 0x13b41648103010e 0x1401940158582)) (q (w 0x54002c05f0282 0xeb200ac4ed0592 0x35434d87f50bce 0x5600a82c109da) (w 0x5600a80250069 0x7a400a85b9005d 0x160028456802b 0x6c0e586510905))))))) (q (q (q (q (q (q (w 0xd943fa87f7069e 0x1409a80110d36 0x7a416084ed008e 0x1242002c0150242) (w 0x108c0024015865e 0x6e0348454800b 0x9240d3839503cd 0x122c24c80d7000a)) (q (w 0x441b08031068a 0x10bc090832301b6 0x2240184025806e 0x1264012858b0182) (w 0x484002803701ae 0x12012c121063a 0x1c54384402f825a 0x52019c4450792))) (q (q (w 0x123c338841100fe 0x1264245849f0936 0x7600e8024802b 0x1c7c08f879703fd) (w 0x96052804b00ea 0x14a01ac0e70095 0x28201bc2b30f92 0x5c00840418b16)) (q (w 0x1160e88010802f 0x4b200bc7f5002d 0x96c01140478106 0x7c0464023803a) (w 0x12e0078057003a 0xf2026c06d005d 0x44036804b005e 0x16e413687a6805f)))) (q (q (q (w 0xbc3fa83ad069e 0xc54006831d0096 0x12c18e80e3003a 0xbc3c980ec805f) (w 0x120a017c31d0096 0x46401c81830172 0x11f401684110226 0x124424786eb021a)) (q (w 0xbc217858b092e 0x34002831d0096 0x12006c01d062a 0x44076803d053a) (w 0x10f2016c3650062 0xb41f5865d047a 0xd940aa80310096 0x1a006c31d001a))) (q (q (w 0x81c01b870b00c6 0x3418e825b003e 0x2fc00d4007803a 0x1e42f7801f8c92) (w 0x554018800d000a 0x1bfc00c402d800e 0x110422281f30792 0x12c002802d086e)) (q (w 0xc400682a1063a 0x3600e8315000e 0x140068041085d 0x105a003c00702aa) (w 0xf5400d80b908a6 0x139c00284d903ee 0x1c02584e109b6 0x3400f80a0801b))))) (q (q (q (q (w 0x14036804d09c6 0xcbc1fd400d862e 0x6c02383fc8037 0x341fb8409080a) (w 0x3618b80050096 0x6e21b804b0075 0xcc05f80690d09 0x1124222801b087a)) (q (w 0x12c00284370886 0x5200dc317000e 0x12c18b801b001a 0xa94230400d800e) (w 0x10241fe826d0396 0x4b4033806d0852 0x1c4002804b009e 0x560028095000e))) (q (q (w 0x6e00280230085 0x5200fc0210a51 0x12c00b8005008e 0x104200ac00d000e) (w 0x44338848300e6 0xa200bc48f032a 0x74400b84910036 0x54245849f0932)) (q (w 0x1400680430096 0x1e0407b4015800e 0x3400a842f0882 0xc8c003c0070096) (w 0xc02480c4801b 0x234045802703b6 0xb24035831900ae 0x1c00e800f063e)))) (q (q (q (w 0xc2400f4003801a 0x574005806d0252 0x3400283a90f02 0x44003831f0006) (w 0x1dc03284208017 0x120c036809d08a6 0xd9c22084ff03ee 0xeb43c9869b0b72)) (q (w 0xc00280710016 0x34003831f0632 0x108422984fe802b 0x2c3c983670882) (w 0x3400380150246 0x1b443f2848e8017 0x10bc00e806b04b6 0x11200ac07f0822))) (q (q (w 0xc003831f0016 0x1ec0328410802f 0x7d403e401b80ee 0xfc00084610122) (w 0x120c00d809d013e 0x113400281f704da 0x5424840018926 0x5c1b2848f0002)) (q (w 0xfc424f84990936 0xc7c164800b085e 0xc00680070632 0x401280348003) (w 0x1b5405684628007 0x23c0f680110536 0xc5400c85f90c92 0x294002831d063e)))))) (q (q (q (w 0x42c02c8369001e 0x7400180010026 0x2e0348050800f 0x1641b4800f0151) (w 0x3600080130216 0xc030805500b9 0x17e2007c001014a 0x3c021800b0246)) (q (w 0x740028007001a 0xc0008013014a 0x2001c1910003 0x31c0004005831e) (w 0xac00484bc800f 0x400384890002 0x41b38488800f 0x17c1bc80d08013))) (q (w 0x1400180010982 0x1c26480090022 0x2 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h79 h92 h95 h96 h109 h119 h123 h124 h128 h136
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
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
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2576071 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2044,(R Z3934 u76 76),(R (R u1 Z18 1) u2 2)⟩,⟨Z632,Z2375,Z4031,Z632⟩,⟨(R u82 Z1119 82),Z2781,(R Z4128 u109 109),(R u82 Z1119 82)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R u63 Z3137 63),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩⟩,⟨⟨(R u65 Z129 65),(R Z2111 u109 109),Z3955,(R u65 Z129 65)⟩,⟨(R (R Z749 u31 31) u143 143),Z2435,Z4052,(R (R Z749 u31 31) u143 143)⟩,⟨(R u96 Z1223 96),(R u127 (R u119 Z2847 119) 127),Z4152,(R u96 Z1223 96)⟩,⟨(R u98 Z1740 98),(R Z3229 u128 128),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z317,Z2211,(R Z3975 u79 79),Z317⟩,⟨(R (R Z825 u76 76) u79 79),Z2512,(R Z4084 u109 109),(R (R Z825 u76 76) u79 79)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z2934 u185 185),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨(R u98 Z1838 98),Z3765,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨(R u65 Z450 65),(R u124 Z2266 124),Z4008,(R u65 Z450 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z2647,Z4109,(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3030 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z1979 u55 55) u167 167),Z3913,(R (R Z1979 u55 55) u167 167),(R (R Z1979 u55 55) u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2052,(R Z3939 u76 76),(R u65 Z27 65)⟩,⟨(R (R Z666 u79 79) u109 109),(R Z2379 u109 109),(R Z4037 u91 91),(R (R Z666 u79 79) u109 109)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2793,Z4134,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z3198 u190 190),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z2145 98),Z3960,(R u65 Z231 65)⟩,⟨Z779,(R Z2460 u176 176),Z4056,Z779⟩,⟨Z1235,(R u119 Z2855 119),Z4157,Z1235⟩,⟨Z1763,(R u63 Z3237 63),Z1763,Z1763⟩⟩,⟨⟨Z333,(R (R Z2221 u111 111) u123 123),(R Z3980 u79 79),Z333⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u18 Z2551 18) 34),Z4092,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1447,Z2948,Z1447,Z1447⟩,⟨Z1852,(R Z3897 u79 79),Z1852,Z1852⟩⟩,⟨⟨Z513,(R Z2302 u173 173),(R Z4017 u91 91),Z513⟩,⟨Z1058,(R Z2696 u84 84),(R Z4114 u109 109),Z1058⟩,⟨Z1510,(R u63 Z3037 63),Z1510,Z1510⟩,⟨(R u119 Z1990 119),(R Z3918 u76 76),(R u119 Z1990 119),(R u119 Z1990 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2057,(R Z3944 u91 91),(R u65 Z31 65)⟩,⟨Z701,(R u63 Z2390 63),(R Z4041 u91 91),Z701⟩,⟨(R Z1176 u95 95),Z2800,Z4138,(R Z1176 u95 95)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3220,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z275,(R u98 Z2157 98),(R Z3965 u79 79),Z275⟩,⟨Z786,Z2479,Z4061,Z786⟩,⟨Z1280,(R (R Z2884 u55 55) u184 184),Z4162,Z1280⟩,⟨Z1790,(R u63 Z3267 63),Z1790,Z1790⟩⟩,⟨⟨Z401,Z2236,Z3986,Z401⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u82 Z2587 82) 98),Z4096,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1470 u31 31) u157 157),(R (R Z2964 u123 123) u125 125),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩,⟨(R u98 Z1932 98),Z3902,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨Z522,Z2339,Z4022,Z522⟩,⟨Z1072,(R (R Z2724 u55 55) u181 181),Z4118,Z1072⟩,⟨Z1535,(R u124 (R u92 Z3117 92) 124),Z1535,Z1535⟩,⟨Z2020,(R (R Z3923 u76 76) u91 91),Z2020,Z2020⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2064,Z3950,(R u65 Z116 65)⟩,⟨Z735,(R u63 Z2398 63),(R Z4045 u91 91),Z735⟩,⟨Z1192,(R u127 (R u119 Z2840 119) 127),Z4145,Z1192⟩,⟨(R u98 Z1735 98),(R (R Z3224 u125 125) u128 128),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z308,(R Z2191 u171 171),(R Z3970 u79 79),Z308⟩,⟨(R u96 Z817 96),(R (R Z2486 u111 111) u128 128),Z4080,(R u96 Z817 96)⟩,⟨Z1355,Z2897,Z1355,Z1355⟩,⟨(R u98 Z1827 98),Z3327,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2254,Z3996,(R u65 Z443 65)⟩,⟨Z917,(R u119 Z2621 119),(R Z4104 u109 109),Z917⟩,⟨Z1479,Z2997,Z1479,Z1479⟩,⟨(R u98 Z1943 98),(R Z3908 u109 109),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨Z621,Z2369,Z4027,Z621⟩,⟨(R u82 Z1109 82),(R Z2751 u125 125),Z4123,(R u82 Z1109 82)⟩,⟨(R u96 Z1542 96),(R u63 Z3127 63),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2039,(R Z3929 u76 76),Z2039,Z2039⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2045,(R Z3935 u76 76),(R u65 Z24 65)⟩,⟨Z634,(R Z2376 u109 109),Z4033,Z634⟩,⟨(R u82 Z1120 82),Z2782,(R Z4129 u109 109),(R u82 Z1120 82)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u63 Z3138 63),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R Z2112 u109 109),Z3956,(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R (R Z750 u31 31) u143 143),(R Z2456 u176 176),Z4053,(R (R Z750 u31 31) u143 143)⟩,⟨Z1224,(R u127 (R u119 Z2849 119) 127),Z4153,Z1224⟩,⟨(R u98 Z1742 98),(R u63 Z3232 63),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z320,(R (R Z2217 u111 111) u123 123),(R Z3976 u79 79),Z320⟩,⟨(R u18 (R u1 Z833 1) 18),Z2525,Z4086,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R Z2935 u185 185),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R u98 Z1839 98),Z3866,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u65 Z452 65),(R Z2297 u173 173),Z4010,(R u65 Z452 65)⟩,⟨Z1023,(R u124 Z2678 124),Z4110,Z1023⟩,⟨Z1500,(R u63 Z3031 63),Z1500,Z1500⟩,⟨(R (R Z1982 u55 55) u167 167),Z3914,(R (R Z1982 u55 55) u167 167),(R (R Z1982 u55 55) u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2054,(R Z3940 u79 79),(R u65 Z28 65)⟩,⟨(R (R Z670 u79 79) u109 109),(R Z2380 u109 109),(R Z4038 u91 91),(R (R Z670 u79 79) u109 109)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2794,Z4135,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z3200 u190 190),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z2148 98),(R Z3962 u79 79),(R u65 Z232 65)⟩,⟨Z781,Z2472,Z4058,Z781⟩,⟨Z1236,Z2859,Z4158,Z1236⟩,⟨Z1777,(R u63 Z3239 63),Z1777,Z1777⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z2222 u111 111) u123 123),Z3982,(R Z348 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u82 Z2577 82) 98),Z4093,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1466,(R (R Z2959 u123 123) u125 125),Z1466,Z1466⟩,⟨Z1866,Z3899,Z1866,Z1866⟩⟩,⟨⟨Z517,Z2329,Z4018,Z517⟩,⟨Z1063,Z2710,Z4115,Z1063⟩,⟨(R u96 Z1528 96),(R u124 Z3111 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2006 u111 111),(R (R Z3919 u76 76) u79 79),(R Z2006 u111 111),(R Z2006 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2058,Z3945,(R u65 Z32 65)⟩,⟨Z713,(R u63 Z2392 63),(R Z4042 u91 91),Z713⟩,⟨Z1182,Z2802,Z4140,Z1182⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3221,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z287,(R u98 Z2160 98),(R Z3967 u79 79),Z287⟩,⟨Z788,(R (R Z2482 u111 111) u128 128),Z4062,Z788⟩,⟨(R (R Z1282 u90 90) u91 91),(R u119 Z2886 119),Z4164,(R (R Z1282 u90 90) u91 91)⟩,⟨Z1792,(R u63 Z3272 63),Z1792,Z1792⟩⟩,⟨⟨Z402,Z2241,Z3992,Z402⟩,⟨(R u82 Z902 82),Z2594,Z4098,(R u82 Z902 82)⟩,⟨(R (R Z1471 u31 31) u157 157),Z2965,(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩,⟨(R u98 Z1936 98),Z3905,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z531,Z2345,Z4023,Z531⟩,⟨(R u82 Z1103 82),(R (R Z2726 u55 55) u181 181),Z4119,(R u82 Z1103 82)⟩,⟨Z1536,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z1536,Z1536⟩,⟨Z2021,(R Z3924 u76 76),Z2021,Z2021⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2076,(R Z3951 u109 109),(R u65 Z125 65)⟩,⟨(R Z746 u143 143),(R u63 Z2399 63),(R Z4046 u91 91),(R Z746 u143 143)⟩,⟨(R u96 Z1210 96),(R u127 (R u119 Z2841 119) 127),Z4146,(R u96 Z1210 96)⟩,⟨(R u98 Z1736 98),(R (R Z3225 u125 125) u128 128),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z309,(R Z2193 u171 171),(R (R Z3971 u79 79) u109 109),Z309⟩,⟨Z818,(R Z2487 u128 128),Z4081,Z818⟩,⟨Z1356,Z2901,Z1356,Z1356⟩,⟨(R u98 Z1828 98),Z3488,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u65 Z446 65),(R u124 Z2255 124),(R Z3998 u109 109),(R u65 Z446 65)⟩,⟨Z922,Z2623,Z4105,Z922⟩,⟨(R (R Z1495 u95 95) u125 125),(R u124 Z3003 124),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u98 Z1948 98),Z3909,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z622,Z2370,Z4028,Z622⟩,⟨(R u82 Z1113 82),Z2753,(R Z4124 u109 109),(R u82 Z1113 82)⟩,⟨Z1546,(R u63 Z3128 63),Z1546,Z1546⟩,⟨Z2041,(R (R Z3930 u76 76) u109 109),Z2041,Z2041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2046,(R Z3936 u76 76),(R u65 Z25 65)⟩,⟨Z650,(R Z2377 u109 109),(R Z4034 u91 91),Z650⟩,⟨(R u82 Z1121 82),Z2787,(R Z4130 u109 109),(R u82 Z1121 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u63 Z3139 63),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u1 Z212 1),(R Z2115 u109 109),Z3957,(R u1 Z212 1)⟩,⟨Z777,(R Z2458 u176 176),Z4054,Z777⟩,⟨(R u96 Z1228 96),(R u127 (R u119 Z2850 119) 127),Z4154,(R u96 Z1228 96)⟩,⟨(R u98 (R Z1745 u66 66) 98),(R u63 Z3233 63),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨Z329,(R (R Z2219 u111 111) u123 123),(R Z3977 u79 79),Z329⟩,⟨(R u18 (R u1 Z838 1) 18),Z2537,Z4090,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u155 155),Z2946,(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R (R Z1366 u28 28) u31 31) u155 155)⟩,⟨(R u98 Z1840 98),(R Z3895 u76 76),(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R Z2299 u173 173),Z4012,(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨Z1038,(R u124 Z2681 124),Z4111,Z1038⟩,⟨Z1507,(R u63 Z3035 63),Z1507,Z1507⟩,⟨(R (R Z1983 u55 55) u167 167),Z3915,(R (R Z1983 u55 55) u167 167),(R (R Z1983 u55 55) u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2055,Z3942,(R u65 Z29 65)⟩,⟨Z671,(R u63 Z2385 63),(R Z4039 u91 91),Z671⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2795,Z4136,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z3201 u190 190),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z2151 98),(R Z3963 u79 79),(R u65 Z237 65)⟩,⟨Z782,Z2474,Z4059,Z782⟩,⟨Z1247,(R (R Z2880 u55 55) u184 184),Z4159,Z1247⟩,⟨Z1780,(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191),Z1780,Z1780⟩⟩,⟨⟨(R Z352 u79 79),Z2223,(R Z3983 u91 91),(R Z352 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u82 Z2583 82) 98),Z4094,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1467,(R (R Z2960 u123 123) u125 125),Z1467,Z1467⟩,⟨(R Z1900 u109 109),Z3900,(R Z1900 u109 109),(R Z1900 u109 109)⟩⟩,⟨⟨Z518,Z2332,Z4020,Z518⟩,⟨Z1064,(R (R Z2721 u55 55) u181 181),Z4116,Z1064⟩,⟨(R u96 Z1529 96),(R u124 (R u92 Z3112 92) 124),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2011,(R Z3921 u76 76),Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z2059,Z3948,(R (R u65 Z34 65) u66 66)⟩,⟨Z718,(R u63 Z2394 63),(R Z4043 u91 91),Z718⟩,⟨Z1186,(R u127 (R u119 Z2834 119) 127),Z4142,Z1186⟩,⟨(R u98 Z1731 98),Z3222,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨Z293,(R u98 Z2161 98),(R Z3968 u79 79),Z293⟩,⟨Z790,(R (R Z2484 u111 111) u128 128),Z4064,Z790⟩,⟨(R (R Z1283 u90 90) u91 91),(R u119 Z2891 119),Z4166,(R (R Z1283 u90 90) u91 91)⟩,⟨Z1795,Z3317,Z1795,Z1795⟩⟩,⟨⟨Z403,Z2250,Z3994,Z403⟩,⟨(R u82 Z912 82),Z2603,Z4102,(R u82 Z912 82)⟩,⟨(R (R Z1473 u31 31) u157 157),(R u124 Z2992 124),(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩,⟨(R u98 Z1938 98),Z3906,(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z2367,(R Z4024 u109 109),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨(R u82 Z1107 82),(R u119 Z2727 119),Z4120,(R u82 Z1107 82)⟩,⟨(R u96 Z1540 96),(R u63 Z3125 63),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2025,(R Z3927 u76 76),Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2093,Z3952,(R u65 Z127 65)⟩,⟨(R (R Z747 u31 31) u143 143),(R u63 Z2401 63),(R Z4047 u91 91),(R (R Z747 u31 31) u143 143)⟩,⟨(R u96 Z1216 96),(R u127 (R u119 Z2843 119) 127),Z4148,(R u96 Z1216 96)⟩,⟨(R u98 Z1737 98),(R (R Z3226 u125 125) u128 128),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z310,(R Z2195 u171 171),(R Z3972 u79 79),Z310⟩,⟨(R u96 Z819 96),Z2488,Z4082,(R u96 Z819 96)⟩,⟨Z1361,(R Z2911 u128 128),Z1361,Z1361⟩,⟨(R u98 Z1836 98),Z3613,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u65 Z447 65),(R u124 Z2257 124),Z4000,(R u65 Z447 65)⟩,⟨Z934,(R u119 Z2626 119),Z4107,Z934⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3016 u90 90),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u98 Z1949 98),Z3911,(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩,⟨⟨Z628,Z2371,Z4029,Z628⟩,⟨(R u82 Z1114 82),Z2755,(R Z4126 u109 109),(R u82 Z1114 82)⟩,⟨(R u96 (R u92 Z1643 92) 96),(R u63 Z3135 63),(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨Z2042,(R Z3931 u76 76),Z2042,Z2042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2051,(R Z3937 u76 76),(R u65 Z26 65)⟩,⟨Z652,(R Z2378 u109 109),(R Z4036 u91 91),Z652⟩,⟨Z1129,Z2788,(R Z4132 u109 109),Z1129⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u63 Z3140 63),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z226 65),(R Z2116 u109 109),Z3958,(R u65 Z226 65)⟩,⟨Z778,(R Z2459 u176 176),(R Z4055 u109 109),Z778⟩,⟨(R Z1231 u84 84),(R u127 (R u119 Z2852 119) 127),Z4155,(R Z1231 u84 84)⟩,⟨Z1746,(R u63 Z3235 63),Z1746,Z1746⟩⟩,⟨⟨Z332,(R Z2220 u123 123),(R Z3978 u79 79),Z332⟩,⟨(R u18 (R u1 Z840 1) 18),Z2538,Z4091,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1367 u31 31) u155 155),Z2947,(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩,⟨(R u98 Z1841 98),Z3896,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨Z512,(R Z2300 u173 173),Z4016,Z512⟩,⟨Z1051,(R u124 Z2690 124),Z4113,Z1051⟩,⟨Z1509,(R u63 Z3036 63),Z1509,Z1509⟩,⟨(R (R Z1984 u55 55) u167 167),Z3917,(R (R Z1984 u55 55) u167 167),(R (R Z1984 u55 55) u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2056,Z3943,(R u65 Z30 65)⟩,⟨Z700,(R u63 Z2388 63),(R (R Z4040 u91 91) u109 109),Z700⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2799,Z4137,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z3202 u190 190),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z2154 98),(R (R Z3964 u79 79) u91 91),(R u65 Z238 65)⟩,⟨Z784,Z2476,Z4060,Z784⟩,⟨Z1248,(R (R Z2883 u55 55) u184 184),Z4161,Z1248⟩,⟨Z1789,(R u63 Z3266 63),Z1789,Z1789⟩⟩,⟨⟨Z400,Z2230,(R Z3984 u91 91),Z400⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u82 Z2586 82) 98),Z4095,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1469 u31 31) u157 157),(R (R Z2961 u123 123) u125 125),(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩,⟨(R Z1903 u109 109),(R Z3901 u91 91),(R Z1903 u109 109),(R Z1903 u109 109)⟩⟩,⟨⟨Z519,Z2333,Z4021,Z519⟩,⟨Z1069,(R (R Z2722 u55 55) u181 181),Z4117,Z1069⟩,⟨(R u96 Z1530 96),(R u124 (R u92 Z3113 92) 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2019,(R Z3922 u76 76),Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2060,Z3949,(R u65 Z115 65)⟩,⟨Z721,(R u63 Z2396 63),(R Z4044 u91 91),Z721⟩,⟨Z1189,(R u127 (R u119 Z2837 119) 127),Z4144,Z1189⟩,⟨(R u98 Z1732 98),Z3223,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨Z300,Z2170,(R Z3969 u79 79),Z300⟩,⟨Z795,(R (R Z2485 u111 111) u128 128),Z4079,Z795⟩,⟨(R (R Z1285 u90 90) u91 91),(R u119 Z2895 119),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨(R u98 Z1826 98),Z3318,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z405,(R u124 Z2252 124),Z3995,Z405⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R (R Z2620 u55 55) u179 179),Z4103,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90)⟩,⟨Z1478,(R u124 Z2994 124),Z1478,Z1478⟩,⟨(R u98 Z1942 98),Z3907,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨Z618,Z2368,Z4025,Z618⟩,⟨(R u82 Z1108 82),(R u119 Z2730 119),Z4121,(R u82 Z1108 82)⟩,⟨(R u96 Z1541 96),(R u63 Z3126 63),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2031,(R Z3928 u76 76),Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2106,Z3954,(R u65 Z128 65)⟩,⟨(R (R Z748 u31 31) u143 143),(R u63 Z2402 63),(R Z4049 u91 91),(R (R Z748 u31 31) u143 143)⟩,⟨(R u96 Z1222 96),(R u127 (R u119 Z2846 119) 127),Z4151,(R u96 Z1222 96)⟩,⟨(R u98 Z1739 98),(R (R Z3227 u125 125) u128 128),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z314,Z2200,(R Z3974 u79 79),Z314⟩,⟨(R u96 Z823 96),Z2499,(R Z4083 u109 109),(R u96 Z823 96)⟩,⟨(R (R (R Z1362 u28 28) u31 31) u155 155),Z2912,(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R (R Z1362 u28 28) u31 31) u155 155)⟩,⟨(R u98 Z1837 98),Z3641,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u65 Z449 65),(R u124 Z2261 124),Z4006,(R u65 Z449 65)⟩,⟨Z935,(R Z2644 u123 123),Z4108,Z935⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3029 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z1958,Z3912,Z1958,Z1958⟩⟩,⟨⟨Z630,Z2374,Z4030,Z630⟩,⟨(R u82 Z1115 82),Z2762,(R Z4127 u109 109),(R u82 Z1115 82)⟩,⟨(R u96 (R u92 Z1644 92) 96),(R u63 Z3136 63),(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨Z2043,(R Z3933 u76 76),Z2043,Z2043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
