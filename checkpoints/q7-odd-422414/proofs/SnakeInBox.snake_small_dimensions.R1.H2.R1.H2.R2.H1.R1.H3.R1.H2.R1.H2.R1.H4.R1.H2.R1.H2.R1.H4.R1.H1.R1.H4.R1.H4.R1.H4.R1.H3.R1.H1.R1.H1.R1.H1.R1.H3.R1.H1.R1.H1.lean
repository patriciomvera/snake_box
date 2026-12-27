import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138550679928886) (lf 141838208024582) (lf 141838208024582)) (lf 7315267629) (lf 132505178579089) (lf 2040039)) (node (lf 936845489248239752) (lf 7852204085) (lf 136903762026649) (lf 3244303)) (node (lf 50029859676187) (lf 1548349) (lf 794719) (lf 3178841)) (node (lf 15100780697) (lf 5302231115) (lf 7584194637) (lf 3416479))) (node (node (node (lf 891803995751907463) (lf 2031736) (lf 891803995751907463) (lf 891803995751907463)) (lf 11142112670088899674126) (lf 12470512453668838203410) (lf 16712114393)) (node (lf 12013756563) (lf 34638307581975) (lf 121510733439179) (lf 3326247)) (node (lf 87421711769739) (lf 4228341807) (lf 15101305041) (lf 3514795)) (node (lf 56628540153895) (lf 7315529805) (lf 70926084153393) (lf 119856431841296))) (node (node (node (lf 10403029131) (lf 133055940280416) (lf 10403029131) (lf 10403029131)) (lf 132503030849705) (lf 14832804051) (lf 139104664527037)) (node (lf 30238650327059) (lf 66524279136281) (lf 51133398294557) (lf 3522871)) (node (lf 8043492070650799079562) (lf 5302181895) (lf 15638257863) (lf 3506539)) (node (lf 1384489) (lf 12322848423588720590862) (lf 64329148555347) (lf 138548666662936))) (node (node (lf 43432789811215) (lf 63225878437907) (lf 1777753) (lf 8658034785)) (node (lf 819738705199775878) (lf 33539064422427) (lf 139103053766869) (lf 3162439)) (node (lf 34636696870927) (lf 7047094345) (lf 128108608430249) (lf 3473779)) (node (lf 3959791659) (lf 53331750412305) (lf 68727597867061) (lf 123155906297886)))) (node (node (node (node (lf 9799024774) (lf 123157785346106) (lf 9799024774) (lf 9799024774)) (lf 15906218155) (lf 8265082710607389065360) (lf 1892535)) (node (lf 3422740499) (lf 16443154611) (lf 136903761928345) (lf 3522845)) (node (lf 50029725442059) (lf 68723570860077) (lf 6376087583) (lf 3440987)) (node (lf 123155906789520) (lf 5302214667) (lf 13429788193594314162220) (lf 3408255))) (node (node (node (lf 92918464454791) (lf 126457662455886) (lf 92918464454791) (lf 92918464454791)) (lf 96768768688294) (lf 119860996235410) (lf 136905641238745)) (node (lf 15944596496403) (lf 11437260579116744491030) (lf 120960977617098) (lf 3408175)) (node (lf 120407060603027) (lf 4228243487) (lf 7718363235) (lf 3457383)) (node (lf 56628540137479) (lf 15906480331) (lf 13577380161132188794928) (lf 136349106503696))) (node (node (node (lf 13624369291) (lf 133056342933606) (lf 13624369291) (lf 13624369291)) (lf 797232803100295312) (lf 14564368533) (lf 139104597409980)) (node (lf 2080563207) (lf 101717107974297) (lf 68725987057749) (lf 3440955)) (node (lf 8043618172539877081226) (lf 127007486189767) (lf 1044962122311188646) (lf 3309933)) (node (lf 7046897705) (lf 114363102478534) (lf 1666395641519685682) (lf 1277980))) (node (node (lf 43433863536651) (lf 102816485367955) (lf 8120967257) (lf 3195139)) (node (lf 48929945346069) (lf 11584834534455803985946) (lf 139103053766813) (lf 3440975)) (node (lf 10551960982613777399822) (lf 14564270279) (lf 136904835670185) (lf 3277173)) (node (lf 10994520702001000833034) (lf 53331750363153) (lf 139104664576213) (lf 136350046027806)))) (node (node (node (node (lf 4764852231) (lf 136351925076026) (lf 4764852231) (lf 4764852231)) (lf 15906349229) (lf 6107603027) (lf 66528306077785)) (node (lf 5570453523) (lf 12685058197) (lf 1794139) (lf 3490079)) (node (lf 32437673615371) (lf 103916399599773) (lf 1843297) (lf 3244381)) (node (lf 160532187676712) (lf 120410416439435) (lf 139104127393965) (lf 3539327))) (node (node (node (lf 900812294652559497) (lf 138552290541646) (lf 900812294652559497) (lf 900812294652559497)) (lf 11745444006) (lf 1744981) (lf 68727329366109)) (node (lf 1237015) (lf 100617327796375) (lf 990912328639266970) (lf 3522863)) (node (lf 102815008776339) (lf 1745097) (lf 1892455) (lf 3211625)) (node (lf 96218610196615) (lf 15906611405) (lf 132507057660081) (lf 100065759117336))) (node (node (node (lf 918820095555379338) (lf 138554572243056) (lf 918820095555379338) (lf 918820095555379338)) (lf 1466419) (lf 9003002018649834406036) (lf 1056863)) (node (lf 100615582834835) (lf 136901614297241) (lf 68725718491165) (lf 3350935)) (node (lf 10478164980977407000588) (lf 113263121064070) (lf 62129454243881) (lf 3408241)) (node (lf 12416589993) (lf 1712209) (lf 16309182643) (lf 126454307012636))) (node (node (lf 81605370723237347941498886) (lf 133603213598867) (lf 66526963769429) (lf 3326211)) (node (lf 14563877015) (lf 103916399583387) (lf 123709890863261) (lf 3162451)) (node (lf 10671571094) (lf 15638077641) (lf 7315677259) (lf 3375481)) (node (lf 102816082649227) (lf 114912858316945) (lf 139104933028021) (lf 102266795671606)))) (node (node (node (node (lf 13355786375) (lf 1835104) (lf 13355786375) (lf 13355786375)) (lf 26941189349391) (lf 7718264915) (lf 13872528070710125199416)) (node (lf 14161191059) (lf 1499191) (lf 12765570287955625001034) (lf 3260709)) (node (lf 50031738707979) (lf 139100905906333) (lf 12987084341976450695256) (lf 3408225)) (node (lf 12081004712) (lf 5436448843) (lf 1974385) (lf 100065222246416))) (node (node (node (lf 5033287691) (lf 136354072559706) (lf 5033287691) (lf 5033287691)) (lf 62125695688721) (lf 6241853525) (lf 14020102025498824900668)) (node (lf 30238650343447) (lf 828762948696850582) (lf 53332555817037) (lf 3408183)) (node (lf 120409073901723) (lf 5302198343) (lf 1612345848116297798) (lf 3359083)) (node (lf 127005338427527) (lf 44535523139599) (lf 132506990543024) (lf 123155503644696))) (node (node (lf 17043571204107) (lf 63225475784723) (lf 1540282755513466950) (lf 8658067577)) (node (lf 100615985488019) (lf 1116994424628740264) (lf 123709890978005) (lf 3227973)) (node (lf 8117414155484147122316) (lf 5973286983) (lf 13282196226605859799080) (lf 3506545)) (node (lf 15637881001) (lf 53331750412361) (lf 66528306159701) (lf 102265185058846))) (node (node (lf 10035389073414974177288) (lf 3825639475) (lf 66526963769369) (lf 3482023)) (node (lf 1269787) (lf 103366643826842) (lf 8265136760400524181660) (lf 3424599)) (node (lf 10671562897) (lf 15638012041) (lf 199018852991018) (lf 3187075)) (node (lf 102266259726474) (lf 132506252353743) (lf 1117027414004367540) (lf 123157516910646))))) (node (node (node (node (node (lf 1138823) (lf 1523770) (lf 1138823) (lf 1138823)) (lf 7315365933) (lf 132506252353737) (lf 2039991)) (node (lf 1204243) (lf 12416622771) (lf 136904298930377) (lf 3522833)) (node (lf 32437539397651) (lf 33539064504349) (lf 6510338127) (lf 3211609)) (node (lf 15100780689) (lf 6107537483) (lf 7584194605) (lf 3441021))) (node (node (node (lf 13745036271623) (lf 2064508) (lf 13745036271623) (lf 13745036271623)) (lf 11142112670088899641358) (lf 133605361361107) (lf 16712114361)) (node (lf 14161240211) (lf 11437260579666835947558) (lf 121510733439131) (lf 3162411)) (node (lf 102815008792731) (lf 4228341791) (lf 15101272273) (lf 3359079)) (node (lf 30239724199943) (lf 7315628109) (lf 62129454063665) (lf 123154966773776))) (node (node (node (lf 11476770955) (lf 136354475212896) (lf 11476770955) (lf 11476770955)) (lf 132503030849681) (lf 16443416787) (lf 139104664395965)) (node (lf 2080563219) (lf 66524279119897) (lf 68725718605901) (lf 3211577)) (node (lf 8043618172539944263826) (lf 56630151012359) (lf 15638257831) (lf 3539307)) (node (lf 3825541159) (lf 12322848423038629232654) (lf 64329148424243) (lf 86871887822876))) (node (node (lf 43433863553039) (lf 11289668611578937106450) (lf 6510288981) (lf 8657969249)) (node (lf 819742003801809030) (lf 32439015923739) (lf 121510733455517) (lf 3342663)) (node (lf 34636696838159) (lf 7047159881) (lf 136905372803273) (lf 3506547)) (node (lf 3959808043) (lf 62127843434513) (lf 13724936101522781667380) (lf 126454441230366)))) (node (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 8855378520966094717072) (lf 136355684073654)) (node (lf 5570224147) (lf 12685090997) (lf 1117015867454554264) (lf 3408159)) (node (lf 50031738724379) (lf 68723570860061) (lf 778319) (lf 3473755)) (node (lf 123155906756752) (lf 6107521035) (lf 139104396091597) (lf 3441023))) (node (node (node (lf 110511187370119) (lf 131955220676686) (lf 110511187370119) (lf 110511187370119)) (lf 96768768688294) (lf 133055135768722) (lf 136905641238713)) (node (lf 46731190542357) (lf 12416639155) (lf 990912328639266970) (lf 3440943)) (node (lf 102814874558603) (lf 11732412989545260630046) (lf 1884387) (lf 3506535)) (node (lf 10846928735012546469894) (lf 13758980237) (lf 13577380161131920359472) (lf 138548129792016))) (node (node (node (lf 13624500363) (lf 136354877866086) (lf 13624500363) (lf 13624500363)) (lf 1080961229026328720) (lf 16443482325) (lf 139104597278908)) (node (lf 3691241495) (lf 136901614297269) (lf 53332555767837) (lf 3473723)) (node (lf 1286173) (lf 113812943986823) (lf 1908841) (lf 3342701)) (node (lf 11879653543) (lf 13960339658) (lf 1666395090623021106) (lf 113260167282716))) (node (node (lf 25840603750407) (lf 133603213615283) (lf 6510288921) (lf 3227907)) (node (lf 10330573028832560988180) (lf 11584834533905444192282) (lf 139103322218709) (lf 3457359)) (node (lf 10551960982613777367054) (lf 15638012103) (lf 1080992019110232232) (lf 3309941)) (node (lf 102816082665643) (lf 62128917192721) (lf 139104664576181) (lf 138549069316126)))) (node (node (node (node (lf 2617434119) (lf 138550948364346) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 7718215763) (lf 70926621024345)) (node (lf 10134659219) (lf 16443220149) (lf 51133398278171) (lf 3522847)) (node (lf 50029859659787) (lf 139100906021037) (lf 53332555800657) (lf 3293533)) (node (lf 1417385) (lf 113263389532298) (lf 138554573168844) (lf 83572547584016))) (node (node (node (lf 1138699) (lf 123159932829786) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 5973385299) (lf 68727329366077)) (node (lf 17044108140563) (lf 12282388647) (lf 120410617757850) (lf 3277107)) (node (lf 120407194820755) (lf 1745101) (lf 57731273482311) (lf 3260777)) (node (lf 127005338443943) (lf 15906480269) (lf 132506789224625) (lf 1245208))) (node (node (node (lf 918828891648401546) (lf 138554706460786) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284441139) (lf 5973368903) (lf 1056831)) (node (lf 87421443301511) (lf 136901614280857) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 10537361549) (lf 126457260597382) (lf 66527500755017) (lf 3441009)) (node (lf 11879653513) (lf 53331750412365) (lf 1099011914909499570) (lf 136349911810076))) (node (node (lf 1187857) (lf 1089971177462849682) (lf 53332287332377) (lf 3350935)) (node (lf 12416393353) (lf 102816351084699) (lf 139103322218653) (lf 3342675)) (node (lf 10671595673) (lf 14027399305) (lf 7315480619) (lf 3408249)) (node (lf 102266259734699) (lf 123709085573321) (lf 139104664330421) (lf 1490998)))) (node (node (node (node (lf 11208417415) (lf 1884262) (lf 11208417415) (lf 11208417415)) (lf 26941189316623) (lf 6107586579) (lf 13872528070710125068344)) (node (lf 10403111059) (lf 31339772796951) (lf 12765570287955625000986) (lf 3309861)) (node (lf 85231410240267290920763402) (lf 851282596235411612) (lf 12987084341976450695248) (lf 3440993)) (node (lf 1368103) (lf 6241755211) (lf 70926084186217) (lf 102264245534736))) (node (node (node (lf 2885902347) (lf 138553095848026) (lf 2885902347) (lf 2885902347)) (lf 62125695639569) (lf 7852466261) (lf 14020102025498824769596)) (node (lf 2080579607) (lf 1515577) (lf 68725987057755) (lf 3424567)) (node (lf 120409073868947) (lf 56630151028807) (lf 1612345848116297766) (lf 3391851)) (node (lf 127005875298439) (lf 44535523106831) (lf 132506722107568) (lf 126454038577176))) (node (node (lf 43431850270731) (lf 32439284424723) (lf 1540282755513466902) (lf 8658067569)) (node (lf 100615985488007) (lf 1531963) (lf 123709890977997) (lf 3260741)) (node (lf 1302559) (lf 7047028807) (lf 136905372803303) (lf 3359091)) (node (lf 8560118009301034123400) (lf 62127843434569) (lf 66528306159669) (lf 1294366))) (node (node (lf 10035389090457605750796) (lf 4094074931) (lf 103972048137830297449857048) (lf 3514795)) (node (lf 17044376608787) (lf 103366643761306) (lf 9298167940976811344028) (lf 3473751)) (node (lf 15100797081) (lf 8560262142083443769480) (lf 199018181902378) (lf 3219847)) (node (lf 3288703019) (lf 123709085573265) (lf 1135041812513849524) (lf 126456051843126))))) (node (node (node (node (node (lf 1204359) (lf 113262180548666) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 132505178546321) (lf 1990887)) (node (lf 3422724115) (lf 12685058227) (lf 123709622395033) (lf 3522841)) (node (lf 50029725442067) (lf 68723570860085) (lf 778331) (lf 3359067)) (node (lf 15100747921) (lf 6107553867) (lf 8389501005) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 119860592590926) (lf 40133852274697) (lf 40133852274697)) (lf 11142112669538808283150) (lf 120410819158163) (lf 16712016089)) (node (lf 14161436819) (lf 11437260579666835947542) (lf 121510733373595) (lf 3309867)) (node (lf 120407194837147) (lf 4228309039) (lf 123709823844560) (lf 3408231)) (node (lf 56628540203047) (lf 14027432139) (lf 13577380161132188991568) (lf 126453501706256))) (node (node (node (lf 13624254603) (lf 138553498501216) (lf 13624254603) (lf 13624254603)) (lf 132503030833297) (lf 14832836821) (lf 139104127525053)) (node (lf 3691175955) (lf 11511025036863824265240) (lf 51133398229021) (lf 3359035)) (node (lf 8043618172539944263818) (lf 6912794631) (lf 128108608413863) (lf 3178861)) (node (lf 7046766631) (lf 114912858300615) (lf 1666395641519816786) (lf 100066027552796))) (node (node (lf 25840603750411) (lf 11289920815357093109778) (lf 5973385241) (lf 3162371)) (node (lf 819742003734659206) (lf 11584834534455804051498) (lf 139103053766861) (lf 3359055)) (node (lf 10551960965571011592206) (lf 7047028745) (lf 136905372803241) (lf 3539315)) (node (lf 3154468875) (lf 62128917192781) (lf 13724936103172250435636) (lf 131951999451166)))) (node (node (node (node (lf 1543626759) (lf 131953878499386) (lf 1543626759) (lf 1543626759)) (lf 11879686285) (lf 8855446076609772716176) (lf 2039929)) (node (lf 3422773267) (lf 12416622741) (lf 1117012018828214424) (lf 3440927)) (node (lf 32437673615379) (lf 103916399665309) (lf 778271) (lf 3490139)) (node (lf 123155772539024) (lf 120410416455883) (lf 139104396091565) (lf 3473791))) (node (node (node (lf 110512261177481) (lf 133054732320846) (lf 110512261177481) (lf 110512261177481)) (lf 11812593834) (lf 1089990970819895442) (lf 1121530463204868280)) (node (lf 810733705035423890) (lf 12416639143) (lf 120960977617050) (lf 3457327)) (node (lf 120407060603019) (lf 178126521466952) (lf 16242229475) (lf 3539303)) (node (lf 10847144907794660253702) (lf 14832771277) (lf 132507057856721) (lf 85772107743256))) (node (node (node (lf 909820593553113227) (lf 138553901154406) (lf 909820593553113227) (lf 909820593553113227)) (lf 1080961229026295952) (lf 14832803989) (lf 139104060407996)) (node (lf 3691175943) (lf 101717107875993) (lf 68725987057741) (lf 3522875)) (node (lf 51129237069837) (lf 127007083520135) (lf 66528037642343) (lf 3285391)) (node (lf 12416524455) (lf 13960339654) (lf 16443662547) (lf 119857237147676))) (node (node (lf 43432789794823) (lf 102816619585683) (lf 5973286937) (lf 3260675)) (node (lf 10330573028832560988168) (lf 103916399648939) (lf 123709890928797) (lf 3490127)) (node (lf 86441664369572064459407374) (lf 13490512009) (lf 1117020816129196200) (lf 3342709)) (node (lf 96218878664843) (lf 123709085573325) (lf 134706483601589) (lf 1425454)))) (node (node (node (node (lf 4764917767) (lf 1687630) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488486540) (lf 63228026200147) (lf 70926620893241)) (node (lf 10403094675) (lf 16443154581) (lf 51133398212635) (lf 3178789)) (node (lf 50031738740763) (lf 139100906021021) (lf 70925010280529) (lf 3318163)) (node (lf 1482921) (lf 119860459298954) (lf 131957301805228) (lf 85771570872336))) (node (node (node (lf 1812062219) (lf 126458467762266) (lf 1812062219) (lf 1812062219)) (lf 62125695688749) (lf 6241820755) (lf 68727329235005)) (node (lf 1677910035) (lf 12282388631) (lf 1810525) (lf 3309875)) (node (lf 102815008776331) (lf 14228750536) (lf 57731273482279) (lf 3309929)) (node (lf 100617059360903) (lf 8707854109071898132620) (lf 132506990739664) (lf 113259898847256))) (node (node (node (lf 918828892453707914) (lf 138555109113976) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225610018867) (lf 5973368855) (lf 778303)) (node (lf 100615985504407) (lf 136901614182553) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 12684861595) (lf 1646665) (lf 66527500754985) (lf 3457393)) (node (lf 15637815465) (lf 62127843434573) (lf 2007157) (lf 138548935098396))) (node (node (lf 44531361898509) (lf 1089973376486105234) (lf 66526963769417) (lf 3416479)) (node (lf 14564139161) (lf 846779546229620890) (lf 139103053717661) (lf 3359063)) (node (lf 10671595665) (lf 15638143177) (lf 199018853187658) (lf 3424633)) (node (lf 95669055742090) (lf 132505178595529) (lf 1135043461982863572) (lf 113261912113206)))) (node (node (node (node (lf 13355901063) (lf 1966192) (lf 13355901063) (lf 13355901063)) (lf 25841409253391) (lf 7718199315) (lf 13872528070709319761976)) (node (lf 12013723795) (lf 34638307680295) (lf 12765570287955624935450) (lf 3326245)) (node (lf 85232590957988797898440714) (lf 1135011022027194524) (lf 12987084341976450662480) (lf 3473761)) (node (lf 30239724216359) (lf 7315497035) (lf 62129722695729) (lf 1179664))) (node (node (node (lf 5033385995) (lf 126458870415456) (lf 5033385995) (lf 5033385995)) (lf 132503030849709) (lf 7852499029) (lf 14020102025498287898684)) (node (lf 1677910023) (lf 66524279136309) (lf 53332555816989) (lf 3473719)) (node (lf 120409073868939) (lf 6912811079) (lf 1612345848116068390) (lf 3441003)) (node (lf 1035927981128999046) (lf 12322848423588720623686) (lf 1085497268139327664) (lf 133051108442136))) (node (node (lf 43431850270727) (lf 63225878470707) (lf 1540282755513368598) (lf 8658067553)) (node (lf 711652314142883974) (lf 33539064487979) (lf 139103322218715) (lf 3293509)) (node (lf 17044242358287) (lf 4899528713) (lf 132506789404873) (lf 3391859)) (node (lf 1400875) (lf 44535523123217) (lf 68727329415253) (lf 113260301500446))) (node (node (lf 11879456909) (lf 7852171315) (lf 136904298930389) (lf 3547567)) (node (lf 17044376608779) (lf 846779546229620890) (lf 9298167940976811278492) (lf 3490135)) (node (lf 15100797073) (lf 1663051) (lf 1941613) (lf 3375485)) (node (lf 4094009387) (lf 132505178595473) (lf 1135043461982617780) (lf 131953610063926))))) (node (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (lf 12684992683) (lf 132506252353681) (lf 1990839)) (node (lf 1812127763) (lf 12148170901) (lf 136904298930329) (lf 3244315)) (node (lf 32437539397643) (lf 33539064438813) (lf 6376087631) (lf 3391835)) (node (lf 86871888822416) (lf 50033081278475) (lf 8389500973) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 123159127523406) (lf 84122371432583) (lf 84122371432583)) (lf 97318524510375) (lf 133605361344659) (lf 16711884985)) (node (lf 7748434236364146507923) (lf 11437260579666835849238) (lf 120410684874907) (lf 3359023)) (node (lf 102814874558611) (lf 4228309023) (lf 1859683) (lf 3424615)) (node (lf 56628003266567) (lf 14832738507) (lf 13577380161132188991536) (lf 131951059927056))) (node (node (node (lf 11476885643) (lf 131956831289446) (lf 11476885643) (lf 11476885643)) (lf 132503030800529) (lf 16443449557) (lf 139104597410012)) (node (lf 30238650327047) (lf 11511308765289616048152) (lf 68725718605853) (lf 3391803)) (node (lf 8043618171440365453450) (lf 12027736546106405347334) (lf 15503777959) (lf 3244397)) (node (lf 7046832169) (lf 114363102478534) (lf 1666395641519816754) (lf 102265050841116))) (node (node (lf 43432789794827) (lf 102816619602099) (lf 6510288969) (lf 3187075)) (node (lf 1253401) (lf 11584834534455804051482) (lf 121510733389981) (lf 3408207)) (node (lf 10551960982613777399830) (lf 14027399367) (lf 132506789159081) (lf 3178869)) (node (lf 3959775243) (lf 62128917192777) (lf 139104933028083) (lf 133051511095326)))) (node (node (node (node (lf 2617368583) (lf 133053390143546) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 1728595) (lf 70926621122649)) (node (lf 5570256915) (lf 16443187381) (lf 1117015867454455960) (lf 3473695)) (node (lf 50029859659795) (lf 139100906021045) (lf 6375989279) (lf 3539291)) (node (lf 434217) (lf 120410282221707) (lf 132507057627309) (lf 3506559))) (node (node (node (lf 900812294652502150) (lf 136353267253326) (lf 900812294652502150) (lf 900812294652502150)) (lf 11812593830) (lf 133055538421906) (lf 2072701)) (node (lf 954862087519248530) (lf 12416639127) (lf 120960977551514) (lf 3506479)) (node (lf 120409073885339) (lf 1679561) (lf 1982691) (lf 3178857)) (node (lf 100617059377319) (lf 15906513101) (lf 132507057856689) (lf 86871619387416))) (node (node (node (lf 774704907479523466) (lf 136355548954736) (lf 774704907479523466) (lf 774704907479523466)) (lf 1080961228892078224) (lf 16443416725) (lf 1139544861982818492)) (node (lf 87421443301523) (lf 136901614297257) (lf 68725987057693) (lf 3162431)) (node (lf 51131384569883) (lf 127007486173319) (lf 62129454243913) (lf 3375473)) (node (lf 15637749927) (lf 13893189830) (lf 16443662515) (lf 123155772080156))) (node (node (lf 43433863667727) (lf 133603213631667) (lf 8120901657) (lf 3293443)) (node (lf 12416393367) (lf 103916399648923) (lf 139103322218701) (lf 3539279)) (node (lf 10671579287) (lf 14564335817) (lf 1117024664621220008) (lf 3252619)) (node (lf 102815948431499) (lf 132505178595533) (lf 139104933028053) (lf 123156980039726)))) (node (node (node (node (lf 11208302727) (lf 1785946) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 63227623530515) (lf 13872528070710125199448)) (node (lf 12013707411) (lf 9002857885867424759956) (lf 50033349713947) (lf 3195173)) (node (lf 50031738707987) (lf 139100905971869) (lf 12986944728738600517712) (lf 3375457)) (node (lf 1482925) (lf 1679437) (lf 138554371571884) (lf 86871082516496))) (node (node (node (lf 2885804043) (lf 131956025983066) (lf 2885804043) (lf 2885804043)) (lf 62125695688745) (lf 7852433491) (lf 14020102025498824900700)) (node (lf 17044108140551) (lf 12282290327) (lf 53332555817045) (lf 3326259)) (node (lf 120407194820747) (lf 1630279) (lf 57731273252903) (lf 3342697)) (node (lf 127005875364007) (lf 1695823) (lf 132506990739632) (lf 119856968712216))) (node (node (lf 918828892453732493) (lf 63225878454323) (lf 5570617367) (lf 210015311609918)) (node (lf 100615582834823) (lf 833265998702641304) (lf 105181121531399715324264476) (lf 3195205)) (node (lf 14832607389) (lf 5436416071) (lf 13282160193960348811304) (lf 3482023)) (node (lf 12416524425) (lf 44535523155985) (lf 68727597867123) (lf 100066161770526))) (node (node (lf 44533509398543) (lf 1482805) (lf 53332287234073) (lf 3449251)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 139103053652125) (lf 3408215)) (node (lf 15100797085) (lf 14564270217) (lf 199018853187626) (lf 3449251)) (node (lf 102266125508746) (lf 114912858284177) (lf 1135043461982863540) (lf 119858981978166)))) (node (node (node (node (lf 13356032135) (lf 1982578) (lf 13356032135) (lf 13356032135)) (lf 11142112670088899674150) (lf 63228026183699) (lf 16712114409)) (node (lf 14161207443) (lf 30239992635415) (lf 12765570287405265141786) (lf 3211559)) (node (lf 87421711769747) (lf 4228341815) (lf 15101305049) (lf 3490145)) (node (lf 56628003282983) (lf 6241787981) (lf 70926084186193) (lf 113259361976336))) (node (node (node (lf 5033517067) (lf 131956428636256) (lf 5033517067) (lf 5033517067)) (lf 97318524493969) (lf 14564368595) (lf 139104664527069)) (node (lf 3691192343) (lf 66524279136297) (lf 68725718605909) (lf 3506487)) (node (lf 6862900449933387776138) (lf 6912860231) (lf 1612345298024710182) (lf 3457387)) (node (lf 1035927981531652230) (lf 12322848423588720623630) (lf 1990771) (lf 136349643374616))) (node (node (lf 25840603766799) (lf 63225610002451) (lf 1540282755110715414) (lf 8658034801)) (node (lf 819742003801809042) (lf 33539064487963) (lf 123709890977949) (lf 3342661)) (node (lf 34636696870935) (lf 5973352521) (lf 132506789404841) (lf 3424627)) (node (lf 3154485291) (lf 62128917192783) (lf 68727329415221) (lf 119857371365406))) (node (node (lf 14027202705) (lf 4094107701) (lf 123709622493337) (lf 3383707)) (node (lf 32437673631771) (lf 102816283967642) (lf 6510338139) (lf 3539287)) (node (lf 10537345169) (lf 50033081294923) (lf 8389533805) (lf 3391869)) (node (lf 7315234859) (lf 132506252353741) (lf 2040051) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215e3ce82390fd9 0x21661ef85030779 0xf2a42dc36f0669 0x14e242ec3cf06ce) (w 0x215c2d5485f866e 0x1c8e3c3872290c3 0xbe2355c7770d55 0x1ddc3ba48638136)) (q (w 0x1dd43bb875290cb 0x1c6a434c5ab10cf 0x21b63ba886b8eee 0x195a437c54d0c2d) (w 0x1a4433d88718f1e 0x195a43ac16b10e7 0x1dc443bc67f0f0a 0x1c5c3c3878490f3))) (q (q (w 0x21f628e887b8cae 0x21bc29c87230ee1 0x1c5434d487f8a9a 0x220619681910dba) (w 0x1ca2441c8790c35 0x221e29f88858cf2 0x216a444c87910dd 0x1d3a445c3cd074a)) (q (w 0x1e163c2888d8f0e 0xfc61f883f70669 0x87a349c67d0d25 0x21a4437488f834a) (w 0x224619b83ce90d3 0xbe2449c3370799 0xfac28e48958262 0x226619087ec912f)))) (q (q (q (w 0x226e3f983270fb5 0xf3a44ec11502d1 0x1534430488b9116 0x227e0f1822090c3) (w 0x22450c4690a39 0xc1431c427184e2 0x169a2f0c6590bc2 0x1534451c61d10ce)) (q (w 0x1922452c6590afe 0x2062453c2070412 0x137441148a98302 0x1b62455c8171032) (w 0x134c19687110ede 0x208c18a880289a7 0x1dfc3c08718915b 0x22c618a82f8915f))) (q (q (w 0x1baa459c7210e3d 0x1c8437646eb8eae 0x1aea357c6af0ddb 0x1e1c38248b58cee) (w 0x1b1a45bc7170e0b 0x197441148b98f02 0x49c09580089177 0x22fe382877c917b)) (q (w 0x230626d83f30669 0xcd23c5c78b0cad 0x2052461c4ef09d6 0xe3425748c58722) (w 0x19e435648c789ca 0x232e28088189193 0x50e0a280070285 0x20540a2c3ed0669))))) (q (q (q (q (w 0x233e28687da919b 0x4cc468c1370011 0x23563bb86f891a7 0x236622e88d78d1a) (w 0x1dc437ac7870de9 0x237645a868c91b7 0x1e3246fc3230fb5 0x1ab632b86ad0eae)) (q (w 0x19f435848e18446 0x238e37f82230d63 0x1174472c8d50dd1 0x139419a48e78782) (w 0x1fe423487fe91d3 0x23b637a871691d7 0x1a42477c7810efd 0x1dec34b467b8cf6))) (q (q (w 0x592478c1910d86 0x1b5419648f391b2 0x23de15b823091eb 0x19ce0c886730d39) (w 0x146a34ec09f0959 0x4e40b848f990f6 0x23f60f8800891f7 0x23fe09a81310011)) (q (w 0x1fb2480c13502e1 0x22e435c4903864a 0x22482c2a905ce 0x137425649078722) (w 0x242e280851a9213 0x1c5c372c7870dc9 0x243e3c08706921b 0x244e24d89118dee)))) (q (q (q (w 0x214248ac6591041 0x208248bc84d0ab6 0x1bac34749198cbe 0x208248ec3c11237) (w 0x1bea48fc8190cc2 0x248e29e8921910a 0x1aac35d492588ba 0x1aee46c816a8d57)) (q (w 0x8c2493c7770dd1 0x106441a4929836e 0x24b60f882309257 0x205c497c419103d) (w 0x1f6c19487ec9263 0x24d628288169267 0x20ca473c8e71029 0x8b249bc7cf0202))) (q (q (w 0xdc42b6493983e2 0x1e3a49dc5b90b6e 0x1a46348878f8e42 0x24f61b783750b75) (w 0x20ca49fc6790ea9 0x1f3e3e78845098e 0x1dc44a0c7870e71 0x25161a783cc9287)) (q (w 0x9ca4a3c3c50b69 0x252617b82fb0142 0x1b244a5c7770ebd 0xf3c1d28394929b) (w 0x223439c494f879a 0x1d6e3c3875a8e73 0x165a3c3c1730639 0x22362dd85b7075e)))))) (q (q (q (q (q (w 0x15b42dd495183b2 0x165c19783af12a7 0x25464a889559276 0xb624abc1730fb5) (w 0xe4a4acc193032e 0x256e25684b3074e 0x1df24aec1d10491 0x25862ba895f9282)) (q (w 0x15e24b1c7710c39 0x1e0a4b2c5a90e72 0x19de3ba863b0cee 0x1dd6141828b05f1) (w 0x7d23c1c8ef0ee5 0xbe44b3c2ff040e 0x25ae3bc866492d3 0x25b60c880010d2a))) (q (q (w 0x186a4b7c1df03ca 0x11e430d49718bb2 0x25d63c0875c92e7 0x25de3ae87810e49) (w 0x24bcc5d71045 0xd4a332c6670cca 0xf2c304866786ce 0xe44070897b879e)) (q (w 0x224bec003000e 0x1d424bfc0db01b2 0x25f40b8475191de 0x260e00e83cc9303) (w 0x1a76099869d02e1 0xf2a4c0c1371301 0x7da333c3cf0cce 0x1e043544985840a)))) (q (q (q (w 0x251e4a38548930f 0x262606a898112fd 0x262e1188985045d 0x12b24c6c1e31005) (w 0xa14139498f8272 0x264e1fa83349323 0x18ea33ec67d0d99 0xb0430d46cd8bae)) (q (w 0x25ce1608972932b 0x14fa4cbc0b102e1 0x19e435e4999834a 0x16e41b884089337) (w 0x153430e499d8b6e 0x26862ea8646933f 0x6624d1c01f045d 0xc0432549a5861e))) (q (q (w 0x1fe43018842934f 0x181c304852c9353 0x23a627088e88a5b 0xa2432549ab8952) (w 0x1d764c3875c935b 0xc3c4c3c3130331 0x17142be89a0935f 0x12d42ea864a9363)) (q (w 0x26d609d84ac9367 0x1cfa4dbc3910965 0x26ee36589b98eae 0x26f632682930c8d) (w 0x26fe104820f0459 0x2706103820b0459 0x8b24dfc9bf0c9a 0x6c0de49c38396))))) (q (q (q (q (w 0x271611682310396 0x262c4e3c0470461 0x1ca64cd87289393 0x193432382930bf1) (w 0x272e12e82e69337 0x26ee2bc89bb05d1 0x1e0439d49cd83c6 0x191a4e8c6b9139f)) (q (w 0x110c21549d38b9a 0x181429585d293ab 0x27661fa83cc93af 0x16524edc28904e5) (w 0x33c00449dd8b62 0x14a42bd49df81a6 0xc042be864c93c3 0x1b1c32a82e90af2))) (q (q (w 0x1ddc39e473b8e76 0x1d7e2e285750ebe 0x16d24f1c67d05c9 0x66c2a449e58aba) (w 0x27a62be85b493cf 0x1bc24f5c44b0c99 0x1eca378c6d50ef2 0x136446049ed82f6)) (q (w 0x27be1fc85249183 0x4e440149f189ba 0x191c18e49f3902e 0x12b412789d5032a) (w 0xe3429083f913ba 0x1400e83cf079a 0xa4c316860a93eb 0xc741b583490eea)))) (q (q (q (w 0x137426d83cd066a 0x1a7428f852109b2 0x200c17c89f501c2 0x5dc118822f040a) (w 0x27d60b888cb02fa 0x27de1e58521095d 0x25f44fa89691005 0x25f64f98171102e)) (q (w 0xdb61b6836b03b5 0x206c2378651133d 0x267e2ff86051042 0x267c40f825d12f9) (w 0xa9415382510336 0x195435c87b3017e 0x232c0bd82990a0a 0xbec11781f4933f))) (q (q (w 0x6540cb8285049e 0x200c0b8809d04e6 0x26040be897d13e6 0x142c40a8505102e) (w 0x18f24bec8cb02f6 0x257c31e49f38afe 0x15fc0ee83010af2 0x12d445582ff05f2)) (q (w 0x1444328869d013a 0x205c09c81711196 0x26242cc897c92bf 0x148425684230036) (w 0x741e683f3119a 0x27dc1be895f0012 0x4e40b8817b1302 0x205428288171006))))))) (q (q (q (q (q (q (w 0x23424afc8cb0a16 0x234625484af0146 0x136c19a83f30795 0x232c00f88d109b2) (w 0xf3c40a497d919e 0x20724fac50b1313 0x27de2be857f0b6a 0x2054282897d102d)) (q (w 0x208a4bec9f50a16 0x1cec2d489f98afe 0x1aa433f86750e9e 0x215c0f1821f0d4e) (w 0x1a9e32a86510fda 0x191c32682930331 0x15fc41189bf0e77 0x93c11649fb8afa))) (q (q (w 0xb0441049fd83ee 0x17fc3b9899f13ff 0x9743bf881f0cea 0xc2c2ea89050c72) (w 0x26fc056882308a2 0x2fc4fd89fd032e 0x1a9c0da81b10fe6 0xfe42918335103a)) (q (w 0x19441e683d107e6 0xe441be819b0caa 0x142858815071a 0x129c25280f9003e) (w 0x4943e4817d12fa 0x205c0b881391006 0x6c0bd87b30a0a 0x208a353c8cf1196)))) (q (q (q (w 0xbe24cfc57d0c9a 0x64c0ca81f7063a 0x151c0df81bd138a 0x12b426e8521079a) (w 0x27c06c809d02ee 0x1a9c469800902e2 0x25f41c888cf1196 0x141440b850b102a)) (q (w 0x1a9e00d8170837f 0x16a24bec4a702e1 0x1ddc39349fb8afe 0x20541f988cc8eef) (w 0x27f626d8334919b 0xcd2500c30b0f91 0x14a429f4a03888a 0x281e00f83ce940b))) (q (q (w 0x93a504c3a70959 0x8c43f64a0b832e 0x208c2bf8964941b 0x215c2ca831b0c9a) (w 0xc440e8193032a 0x841e883f307f2 0x78c0df8651079a 0x15b2507c8030fda)) (q (w 0x28462da85b903aa 0x15e42be857f103a 0xba436586790e7e 0x26ea509c6550616) (w 0x191c325857d0602 0x11f42238a131046 0xd2c1e283350a4a 0x1fb40f18a0f069e))))) (q (q (q (q (w 0x1f241c688031316 0x234c252813902fa 0x205440b80f90092 0x14140b8817702f6) (w 0x195446588cf0a16 0xcd21e2c37d037e 0x9743f949bb8906 0x284e3008820941f)) (q (w 0xf144fa4a159036 0x87c29a857693eb 0x1d3c354873f0b4e 0x1b2c33f86750cf2) (w 0x15fc17486c50d8e 0x78c32a86510616 0x19e626c89fc8a6b 0x200a29ac8570a69))) (q (q (w 0xc04185867f85f2 0x1b16237861a8d53 0xf1428583cb1029 0x272429a87ec8d97) (w 0x14d640180f9037e 0x1cfe32582110b29 0x14d44118a178c8e 0xfe4221881b103a)) (q (w 0xd3c3e483ed07f6 0x4e40928815119a 0x12bc467850b11a2 0x1b2c4fa83c50952) (w 0x64c12543c5926a 0x14841e2424b849a 0x206a126c8cb0d96 0x26c42ba43c58a52)))) (q (q (q (w 0x14f439482a68a6b 0x233c0b7824c8d97 0x19444b0863c8e53 0x17542378994926b) (w 0x1dcc2ff89d71042 0x1dfc2948675103e 0x1aa44fb863d126a 0xd24004881b013a)) (q (w 0x19441e6801d06d6 0x1fcc4ef87b306fa 0x233c126839112fe 0x233428088ab096a) (w 0x20541c684d9066a 0x232c26f87c90a16 0x141440b8729095a 0x1aa64dc85788ceb))) (q (q (w 0x1fb442b81e312c9 0x15fc4af82db1316 0xf441fd83f9103a 0x232c0df8651079a) (w 0x27c070801d06fa 0xe444bf89df0cea 0x141440b850b102a 0x285a0dfc24d119e)) (q (w 0x23341fc88230886 0x38400e83cd037e 0x25fc33a809f0942 0x9341c6839113be) (w 0x142c40a88cf1196 0x26220dfc505102e 0x6fc40b88d1003a 0x934467850b0a0a)))))) (q (q (q (q (q (w 0x136446683ca849b 0x232c2828817049a 0x6fe0df850b102a 0x1b520a2c3f30289) (w 0x936196800112d6 0x2ac05480250046 0x17f2055c0eb01da 0xcd22fec6430526)) (q (w 0x9bc17f46518806 0x19d6223864684df 0xd4a36ac43f0951 0xa4c18e436d86da) (w 0xb419a47298c86 0x13ec19984fc805b 0x13f6390875889f7 0x12ca3b9c4dd0c95))) (q (q (w 0x2ec0b348cb9412 0x1e0434548cf8a1a 0x24d62eb888291a3 0x1e2243dc87b0a31) (w 0x195c24c895f921e 0xdfc1c3824c92c3 0x12a4024839292cb 0xec42cb496b895a)) (q (w 0x26c609c82f8932b 0xb8e2bd82e30b95 0x16ea4ebc57f0ae9 0x23b428e49df8ab6) (w 0xc8c0b349f588ba 0x234438349f7822a 0x106c208824c8e0f 0x121423f833491a3)))) (q (q (q (w 0x28262a585ba890b 0x19424ddc47d1375 0x40424e465187fe 0x83c4ca4a19870a) (w 0xbda50dc5bb0b6a 0x59a50ec2890526 0x127250fc32301fe 0x270c1184a218976)) (q (w 0x288e02483ca9387 0x126c512c8b70a31 0x195c3488168944f 0x171439087628d23) (w 0x13f438f4a298e1a 0x153c1f385a489fb 0x21ce43981668e3f 0x146246ec8dd0549))) (q (q (w 0x21ea37cc6f910d6 0x23640b3486b897a 0x28ae19380cb11b3 0x1462516c3d90a39) (w 0x4544394a2f88f2 0x195c3c786fc9463 0x1462519c45d0f1f 0x28d63bf87810e32)) (q (w 0x21ea51bc7890cad 0x12ec43d4a39899e 0x1dfc3c087889477 0x1e2631b877f8cae) (w 0x195a36fc6df0659 0x1c8437e478d8f1a 0x32c1938a328dfb 0x28f60bd80e09467))))) (q (q (q (q (w 0x195c175867d0f21 0x1b0636986c0947f 0x290632b82a50f22 0xf1a521c0bf0582) (w 0xfe41e54a4587a2 0x29261ef851a948f 0x1472525c8b70a35 0x16943aa87570e3a)) (q (w 0x1d5e06581668eab 0x29361d883af0a49 0x14e23c2c7850cad 0x235422d4a4f8a9a) (w 0x1b641964a518e36 0x289651284988db3 0x1b1e3638781146d 0x179c323478185d2))) (q (q (w 0x28ee27f8a3a94a7 0xcb252ac1150939 0x21b430b46dd8dba 0x14fc0e2855890db) (w 0x10444b24a578a72 0x1bc419644118836 0x1bc6390870c8837 0xa92386c13d0965)) (q (w 0x1b1c17347218196 0x1c9e49387268d8f 0x17a4493c4eb0c8d 0x195c4af849a94b3) (w 0x296e461864692bf 0x216252ec33f0779 0x156c2da4859867e 0x29860cd853a94bf)))) (q (q (q (w 0x5a2531c06102d1 0x17f248ec061123a 0x197c43745fd8896 0x25ce330897290df) (w 0x28824fbc50913ed 0x198c44b4a2189fe 0x21fe32f887e912f 0x22823abc3270ead)) (q (w 0xc7c4824a658a02 0x27d628089f4920b 0x2472513c4ff144d 0x6fc473491d8a1e) (w 0x19be337800091cf 0x2338c6710001 0x19ac00046698cd2 0x633680008cd7))) (q (q (w 0x642336c6950321 0x1a640c846958d2e 0x64634d81908d2f 0xcb2195c6cf0655) (w 0x1b6c19646998dae 0x195e3c88656865b 0x1a12341c6d30d05 0x1b4c34446858da6)) (q (w 0x1a6e3bc86e08d13 0xcaa351c7790d45 0x1dec334432b8ef2 0x1a563bd86948cd3) (w 0x19aa34cc77b0d31 0x1dbc36c466b8ede 0x1b4e3a687328d9f 0x1a5a000c74d0001)))))))) (q (q (q (q (q (q (q (w 0x1d3419646978e9a 0x1b5e38a8712865b 0x1b72337c7150cdd 0x1b4435046d98e2a) (w 0x1ade36886b68d43 0x2772338c6d10ce1 0x14343ab46d1875e 0x1b763308a648db7)) (q (w 0x28ea370c65f10c1 0x143451947138cba 0x1cce49085388e2b 0x127c22f815d0785) (w 0x1e3448788d50dd6 0x29723a6ca370f16 0x243c3734757870a 0x83c0c989528edf))) (q (q (w 0xe144b047798b2e 0x154c2aa88808ef7 0x1c05189688f23 0x24863c285a890c3) (w 0x116a4a9c66f0d69 0xf2a4b0c61b11b6 0x103c2e949dd871a 0x28ee47283c29467)) (q (w 0x284252ec1010db5 0x246c0b44a658b16 0x244424f4a678786 0x16ec107859694d3) (w 0x1cfc4934a6b8b6a 0x32406186708e7f 0x1e142d2492782d6 0x29b633886f28f0b)))) (q (q (q (w 0x233a537c005028d 0x15fc4904a718202 0x157c10582489243 0x162c2da85b90c9a) (w 0x3e420784ac94e7 0x252c3744a7588b6 0x1dbc24c4a778b8a 0x29ee477872494f3)) (q (w 0x116a45fc8bf0935 0x2ec53ec49b1222 0x126a53fc41908de 0x2582540c7630de2) (w 0x1bc43954961817e 0xcfc29c84991507 0x22fc31d4a85870a 0x18da543c30b0216))) (q (q (w 0x23bc24c85c50ae2 0xc1a983cc8ae3 0xf2c545c3951513 0x2a3e49f86e0951b) (w 0x192a548c4430c95 0x2fc22d4a93862a 0x25861608960952b 0x1cd233bc6770c35)) (q (w 0x19c439b4a978db2 0x2a6e4ba85c49533 0x1a4254ec6d90e91 0x26e437d469180c2) (w 0xcfc29484590aea 0x275a54fc419070a 0x175c294886f1286 0x2a8609c84ae9287))))) (q (q (q (q (w 0x23ce19f806111e5 0xd1a543c4c7150d 0x285a371c6710dc6 0x3e42564aa38bde) (w 0x2a9e2f78646954b 0x2aa6207837d0951 0x1262555c94b0e11 0x152c2da4a299452)) (q (w 0x2abe036824c955b 0x15d2558c1c90aad 0x13dc19a4ab38a52 0x19cc3a54ab589ea) (w 0x19d622286748e97 0x15fc31b4ab79336 0x27a62a589e88c6f 0x2ae61b583670b69))) (q (q (w 0x2aee2dc83710b6d 0xd0422e800d0785 0x187414085e2957b 0x162c4b54abf8c2e) (w 0xe7c1cd83bc9583 0x117404584209587 0xea41c94ac588b2 0x185c558861a958f)) (q (w 0xa6e14d82629563 0x2b26367871109a9 0x15d2565c3df10f9 0x1cda566c3a30736) (w 0x28d431d4acf8ce6 0x18de2eb8636946b 0x2b4617f831303e9 0x14e2528ca510a31)))) (q (q (q (w 0x133c28c4ad3955a 0x2b5e1e885b495ab 0x2b6617f899105f5 0x2b6e36082510549) (w 0x10aa56ec12b05f5 0x116256fc4af0146 0x2944304ae1867e 0xcbc2ae8a6a90c3)) (q (w 0x2b961be84ae95c7 0x12ba573c58b1335 0x1c0518ae98726 0xcd2575c96b0856) (w 0x191a273c4e709c6 0xdf429a4aed8b16 0x14d625684af081e 0x2bbe20e80c308bd))) (q (q (w 0xcd2578c5630669 0x216a240c4890902 0x66242dc445075a 0x2b7c2544af383a2) (w 0x17c4187864a95bf 0x1e2c4a585c495eb 0x2be62a5853c95ef 0x19322fdc2930bf5)) (q (w 0x22dc24e4afb8632 0x106457048b78a32 0x93257ec78f15c3 0x8443254aff8982) (w 0xec41d484a89603 0x2c1645987409607 0xbea583c3ad0669 0x16343244b098272)))))) (q (q (q (q (q (w 0xcd42c58a529617 0x2b7a586c42311d2 0x14a429c4b0f871a 0x172c13e85e49623) (w 0x11ac54a4b138b8a 0x2c565518334952b 0xcd258bc333161d 0x3da553c8e9154e)) (q (w 0x2c661a9801d0032 0x171a58dc4fd0b51 0xd1a58ec5df04aa 0xd1e22d8459002a) (w 0x14ea58fc33109f1 0x5aa0d0c5550342 0xdf41e54b218196 0x280e1d38a029647))) (q (q (w 0x264a592c3a90b69 0x19d419a499387de 0x27de06589f6964f 0x29aa3bcc3a90ef1) (w 0x1de45084b29964a 0x1ace35982628ef3 0x1daa595c2510b95 0x152c5354b2d8db2)) (q (w 0xf2c19b838d0a72 0x10942564b2f879a 0x2cce0f3857a9663 0x1d8a436c86d0a39) (w 0xccc5734b358dfa 0x2cde1d7833495cf 0x16aa59cc3330b29 0x13f61f5889709fa)))) (q (q (q (w 0x116a59dc34b0799 0x106422c4b3d8832 0x2d062a685aa967f 0x25825a1c27105f1) (w 0x117a5a2c5d70832 0x2c3a5a3c4991222 0x136c56f4b0f89b6 0xda41e64b499376)) (q (w 0x1ade35b86de9697 0x2d3e13e8b4d84c6 0x1d5a43cc8790c39 0x191a5a8c38514f2) (w 0x2a6c37b4b538b5a 0xcd41d885b49537 0x2d5e314864696ab 0x24125acc58b0b6a))) (q (q (w 0x10fc4b5490584ba 0x2942154b5b866a 0x2d7e1f689ba96bb 0x19225b0c66f0ed5) (w 0x2c6c44b4b63841e 0x133c51a4b1b87d6 0x21a62a6886896cb 0x19da5b2c65316c9)) (q (w 0x15da33bc6530bae 0xeac0294b6783ba 0x2da6085849a8757 0x19c25b5c1f105f5) (w 0x19ba5b6c10d0222 0xcd25b7c10f0226 0x13b629284f109da 0xbfa278c3a10b11))))) (q (q (q (q (w 0x17125b8c2fb050a 0x12f45134b738bae 0x2dde2a1822896eb 0x8ba5bcc3150c99) (w 0x8f41164b7b8b66 0x4cc067817096fb 0x2e062a18b7a96ff 0x2e0e4e181bd0461)) (q (w 0x244e59f84191225 0x27f25c2c01f0461 0x28c25449fd888a 0x2ec35d4b87895e) (w 0x111421f84ac8d77 0x14ac2e9860a9713 0x258e37a89629717 0x2b825c6c4bd1449))) (q (q (w 0x2b8251dc33f1476 0x1162534c41914d2 0x123a488c49f1222 0x2afa245c48b0662) (w 0x90c49e448f965a 0x2cb62a381bc957f 0x2e3e105820f0c99 0x8a25c8c1cf0379)) (q (w 0x28417b4b938366 0x82c2dc40a185f6 0x4042848168972b 0x2e661a48334972f) (w 0x2b4a5cdc19b0461 0x23a42564ad3910a 0x2e7e1fa83c6973b 0x19ca5d0c9770b89)))) (q (q (q (w 0x1ce42d54ba383be 0x24ea39cc54d0af6 0x8825d2c193047a 0xe942044ba78d62) (w 0x82c142831c9753 0x2eb604e80089757 0x12cc2578441160d 0x18e25d7c367160f)) (q (w 0x7c456c4bb18b0e 0x2ed619b853e9767 0x2ebe1e78baf0795 0x25b25dbc9b90af5) (w 0x17220cfc1a7033e 0x25d42e44bb984ba 0x2ef6358821e9777 0x1c925dfc25d0545))) (q (q (w 0x14fc2bd8bc1939e 0x17ee32185fa9787 0x5c25e2c1d301ed 0x2f260998bc7813e) (w 0x2f2e09284e9095d 0x12ba568cad105f1 0x1c36386842b0882 0x2f36001800701c1)) (q (w 0x18e25e7c3d11645 0x110421547838f06 0x27661a589d897a3 0x29ac5e9c36b0799) (w 0x2a445ce4bd587ea 0xd4a548c33109c2 0xf445044bd787ea 0x94c18282e49413))))))) (q (q (q (q (q (q (w 0x34c0044253863e 0x16462c8864c860b 0x2f660f185290aed 0xd4a5edc3491185) (w 0xda41a94bdd86d6 0x2f862b185b497bf 0x1e5a5f1c3e31239 0x1e7a3cbc06300de)) (q (w 0x1e5e3cb87dd00be 0x8925f2c33f0781 0x240c3f946ad8d5a 0x198c1ef87549207) (w 0x2f9e03788748eab 0x205a470c1a511c1 0x32c22d4be98e26 0x2fb61ef83be97d7))) (q (q (w 0x20ac423833f0785 0x2fc61ef881497df 0x278c32b4bf38b4a 0x205403787da93c7) (w 0x12f4525849c97eb 0x1a92525c6550ca6 0x289a352c1e90cde 0x7ac1164bf788d2)) (q (w 0x2fee20c8a2697f3 0x10b625184410859 0x1934324844b0bf1 0x2ff615582f68947) (w 0x18625ffc2ad0451 0x6623c1c6530f06 0xb345fe8c0183d6 0x200c499889b0592)))) (q (q (q (w 0x15343c14c0391be 0x82c5ff47838afe 0x200c60081991806 0x24cc44d82c9059a) (w 0x24ec40e4bff91be 0x181c40f85d70f06 0x82c41083011036 0xaec16681990422)) (q (w 0x25643c347838516 0xa2c3178bff0f06 0x240c4e081988f07 0xa2c3c182d105aa) (w 0x1e1e60082308f07 0x1fcc18f88031206 0x744117890292b3 0x33c09881709807))) (q (q (w 0xe141f08a4a980b 0x289c519881e980f 0x8419b84691226 0x131c0bd80f31032) (w 0x4e409188170f92 0x14ac32a865301f2 0xb4c41080d3051e 0x2ffc60189590506)) (q (w 0xbe43f9831f1006 0xa0c11881f10012 0x200c3c18c0312b2 0x225448187f3063e) (w 0x200c60189590506 0x1e0c5ff87f3063e 0x133c2348676912b 0x25663e488190616))))) (q (q (q (q (w 0xc84519c9c90fd9 0x2a042e24c039006 0x205c3e48419098e 0x3e460181390246) (w 0x25644014a818caa 0x2a0417c817302f6 0x181c40f85d70a52 0x225416888210556)) (q (w 0x1e0c40d8bff0576 0x253c60388148557 0x1f243ce8819102e 0x5e40bd80f90272) (w 0x34c001817102e6 0xc7c00f88030f07 0x7345ff87f3037a 0xaae15582ad0556))) (q (q (w 0xc7c141828b0cfd 0x200a33fc7f305b2 0x6ec3f688ff0642 0x23fc4014895836e) (w 0x240c3f981b9063e 0x2942594895912a 0x2254077817092b3 0x207a540cbff0556)) (q (w 0x126c20c8c038c0a 0x133c32a87170e0a 0x200a604c17101f2 0x30364c58c0b9132) (w 0x303e4a28a2311fe 0x24608c34f0041 0x302440b8133026e 0x5c460783d10a36)))) (q (q (q (w 0x133c32a8653102a 0x4e409b8c0c9813 0x5c407c8c07102e 0x1f240bc879d1812) (w 0x30260bd881902e6 0x1fca606c6070855 0x304e18f8c0f8c12 0x2ffc07780f31811)) (q (w 0x1f22079ca810556 0xcfc40d42ab82e6 0x200a604c6051503 0xa2c17b4c1585ee) (w 0x7440e68228982f 0x112c30385f89833 0xc4c168864d0c92 0xb340cc80f31046))) (q (q (w 0x8245fe4c1b8592 0x3cc41183131836 0xb3616482cd0332 0x5c25fec7230a75) (w 0x1fb45ff80d51392 0xab416688030642 0x194c20c8bf6859b 0xbe441080f917ef)) (q (w 0x200c14182d30516 0x12f416687f3063e 0x5cc3e4817b1032 0x7446004c1b97fe) (w 0x252260ec231045e 0x6646008c1f8626 0x306c610cc1d039a 0x1fcc18f88031206)))))) (q (q (q (q (q (w 0x207c0798823059a 0x179c5b1822c9837 0x66416c8c010626 0x1e0a16ccc1d039a) (w 0xe541e54783803e 0x20541d886d116c7 0x2064603864b0c92 0x8bc0bc817b0f3a)) (q (w 0x23fc09187c90f06 0xbdc33f81f101f2 0xa0c14782d30516 0x306c16c8195032e) (w 0x200c4818bff102e 0x208c16687f3063e 0xa0c16c467f81e6 0xbe414582d88f07))) (q (q (w 0x3cc41189030f06 0x200c5ff867f0272 0xb6616687f3063e 0x3cc411828b1841) (w 0x1fcc18f88031206 0x30823c1c2d9059a 0xb643c182f90506 0xc7c401867f0272)) (q (w 0x2ffc16689030fe6 0x17e2079c0f31046 0x2c0432342cd93d6 0x19fe2c68ba485b3) (w 0x1e0e0f589c105f5 0x17da4f5c283182d 0xfac41542cd859a 0x12f43ea45f787c2)))) (q (q (q (w 0x6d411847d58976 0x1f1c60388069603 0x4dc402c8050f36 0x20125d2c0f9026a) (w 0x2407c81310266 0x23fc4044805974a 0x2dd63298b74974b 0x2ffe41c84790f6d)) (q (w 0x1fca603c6510b75 0x306e4018c17863e 0x308640484bd0f8d 0x15ea611c3850779) (w 0x29e41e14b05960a 0x133c41d4a798caa 0xbfa3eac7d50f9a 0x194c5a24c2584e6))) (q (q (w 0x29f25a2c46f0caa 0x179c3244a7d8caa 0x30a619f87f4984f 0x1fea37cc6f91679) (w 0x194c5284c2b8a52 0xec42ca4c2d8caa 0x30c618782f6985f 0x1f3a619c6051715)) (q (w 0x30bc32547cf8faa 0x30d61478c2f8c92 0x8ba61bc1b9045d 0x6c11741b18362) (w 0x90411e81989873 0x230c47484f89877 0x30f62258ab5075a 0x30fe0e881cd045d))))) (q (q (q (q (w 0xef2620c54d0b4d 0xa6a621c45911ca 0x2b8a14dc2790112 0x1932571c3310ca2) (w 0x16da61ec649187a 0xc3c3244c458ab6 0x19442924c478be2 0x312e2f886469893)) (q (w 0xcd2626c3850939 0x4bc2564c4f880a 0x1c9e393853898a3 0x1e125d0cba10a71) (w 0x15da3c2c65b0afe 0x12ec3ef4c5383c6 0x315e357822298ab 0x19324b0c46f12c1))) (q (q (w 0x1240a44c59896a 0x22ee45d881898b7 0x221e29488870f19 0x1ec262ec419168d) (w 0x208262fc7ff08de 0x2da2630c7b308de 0x180c3f94c638832 0x319e18f8c6118cb)) (q (w 0x82634c3710add 0x1ee2635c0db036a 0x210a636c46908de 0x1efe63687bf08d6) (w 0x31be29c89770b95 0x31c619883330815 0x14ea639c46b0f69 0x11ac4204a7b94f6)))) (q (q (q (w 0xf4429247bd8f7a 0x31de234882098eb 0x306c40c8c798c06 0x237c633817b05b6) (w 0xfe4203879698cf 0x2cf459a85ca8f2f 0x73c1174b358832 0xcbc5ea4c7b83aa)) (q (w 0xcbc1ca885c97ab 0x31fe2b2888c98fb 0xbe2640c0d902e1 0xcfc4fa4c8384d2) (w 0x321e47f8170990b 0xbe417d81f11759 0x1ff41ef87f49913 0x323603787f49917))) (q (q (w 0x1b42647c5f30669 0x112c2fd46d1841e 0x10b6051842c8bf7 0x2cb21d5c0450755) (w 0x142452a4b2d803e 0x27ee32d89fa94ab 0x1b32648c3f517c1 0x196c4f946cd8cb2)) (q (w 0x2fae2868bea93e7 0x286259ec5051679 0x141c3ab4a198a0e 0x298e2878a628eaf) (w 0x2b8244ec5091139 0x14345774ae18a0e 0x2d2e1b78b4a95df 0x1d52590c50d1641))))))))) (q (q (q (q (q (q (q (q (w 0x198c52447558a06 0x29fe2828a7e9493 0x31fa57ec50715f9 0x197c4444c7f8326) (w 0x24d632c89349113 0x29a255ec50b1579 0x14144884a698a0e 0x2c6e3318b1a9223)) (q (w 0x2fca5a3c505168d 0x143435d4bf38cc6 0x310e2858c428d77 0x249a436c66110d9) (w 0x142c47949278a1a 0x2d2623e8b4891e7 0x1d32542c50b1509 0x14071474d8a1e))) (q (q (w 0x198c38f40df81be 0x1c7e2808a9481c7 0x2cfa191c3231139 0xc9c590489d8a0a) (w 0x2c862818bec952b 0x18da524c5031491 0x1c5d946378cbe 0x1dee283877a967f)) (q (w 0x28ea489c5051225 0x142c5a84a3b8a16 0x2ece2828c5c96a3 0x165254fc50b153d) (w 0x18c1e04bed8412 0x3176280833f07c2 0x324e335868100e1 0x325602484a50729)))) (q (q (q (w 0x4fe0018005027d 0x2dd264bc243180d 0xd041e04c998832 0x12b264dc65500ba) (w 0x42c5fd4c9d896a 0x14ea5fdcc670ca6 0xc5374c9f8a52 0x7c2a28b9094df)) (q (w 0x20c41f087aa8a8b 0x1e541f087ca9943 0x32960fb822c9947 0x8ba653c2b702e1) (w 0x82449d4ca98336 0x8b40d781f71957 0x302c3048603045e 0x32b660b800705b6))) (q (q (w 0xf3a657c17111bd 0x32ba658c3cb17ae 0x6d40048047056e 0x302c656822f045a) (w 0x2132656cc1705b6 0x2d92659c831067e 0x5dc3e44b658caa 0x194c05889f4996b)) (q (w 0x31f41a94cb798ce 0x199a65dc94f1973 0x12f45fd4cbd8096 0x32fe3018c1697f7) (w 0x17542f98a871045 0x2334291852108a2 0x2442543c6550ca6 0xf341e5833706fa))))) (q (q (q (q (w 0x2dd440c8815150e 0x305c303881f0832 0x248c5704a8798ce 0x182465d4cc1867e) (w 0xb6c6058c17036a 0x33041168047102a 0x66c0da88d3102e 0x237c16d8c0b18ce)) (q (w 0x206c2a68607103e 0x32b440e8c170c12 0x302c1178cbf1042 0x11c1164cc185b6) (w 0x249632a89249987 0x249419b833f1311 0x6dc025881b0a9a 0x24117822d0336))) (q (q (w 0x319c05880db01b2 0xb6c60588df182e 0x32fc656881d1042 0x262646f8cc102e2) (w 0xcfc2a6896308b9 0x32124b1c6550ca6 0x32b61ef8c858ca6 0xb1634a86c30589)) (q (w 0x22da361c607182d 0x6d400448b7897a 0x205c252869d1392 0x5c40ba87c917f6) (w 0x207c46f889905b6 0x305c4bf8c170c0e 0x23dc0b84bfb91be 0x2fec65fca230096)))) (q (q (q (w 0x237c3ce88150796 0xf2a5fdc899182e 0xf7c5fd4cbf997e 0x20825fdc3d107d6) (w 0x24942a68cc18c06 0x8c4058881b0336 0xcdc02581711252 0x20541e683cb1446)) (q (w 0x20640be879d07c6 0x2fec1e88c1718ce 0xf8c41349259132 0x106448849298f46) (w 0x331e0da898a998b 0x331440b4cc98012 0xcdc1be80f90266 0x20541e683cb02e2))) (q (q (w 0x3640be879d07c6 0x249440c881f1992 0x305c63382db0c0e 0x237c5fd83d11132) (w 0x5f428e8818924b 0x15342d587591166 0x65c40d8821049e 0x319c32a8653032a)) (q (w 0x24942cc89890466 0x305c301860911be 0x12d463188aa97f7 0x2e3c18d864a98c7) (w 0x5dc41187c918c6 0x147443788190bae 0x1d4c38288b310ca 0x15342d5874f0eb2)))))) (q (q (q (q (q (w 0x194c40d881f1042 0x8cc63382db0caa 0x182446f89251312 0x2fec60b86030c0e) (w 0x206c43488208ea7 0x26241198c670ca6 0x305c3018609124a 0x6d406d82b88eb3)) (q (w 0x1d4c2ea875890d3 0x1d661c88bae8ea7 0x24964208b3d1065 0x15ea5c7c385093d) (w 0x14d44114bfb870a 0x206434a85210b0e 0x32bc0d58cb70d3e 0x16d440b83d11936))) (q (q (w 0x15dc2bd857d070a 0x7142a5823103ba 0x25d429f85390336 0x1bdc37588851372) (w 0xc8432a845d0df6 0x90c3ce831f18ce 0x90411e819904ee 0x262444c8753103a)) (q (w 0x304c40d8529067e 0x2054361881f132e 0x304c3a9881d1962 0x25fc02588f68357) (w 0x226460b81ab02e2 0x205c52587c88357 0x2440c8133023e 0xdf402483d107f2)))) (q (q (q (w 0x1d4c40e83cf079a 0x2f5a18fc1ab01f2 0xc7c3a9881d1826 0x195432988b6863f) (w 0x205c54387c88643 0x4cc0518095023e 0x205418f8a230012 0x2074120823d0332)) (q (w 0x3e44c488990ea6 0xe1466240a38356 0x181c40f431f98ce 0x205c19f831f0d3f) (w 0x206c60b80090266 0x28c0d580f91826 0x207c19f831e8ea7 0x1d4c09b88170d86))) (q (q (w 0x6ac07c8c131036 0xc66340a38146 0x305c16d80a30357 0x152051c8df1132) (w 0x49c17c40558766 0xece2c6864c863f 0xb362c682cd1615 0x15fc2948a7b0c71)) (q (w 0x131c53f46c38ca6 0x14410a47538202 0x2266133819880a3 0x1ffa45bc9a3079d) (w 0x1240a048df8bae 0x9ca4c4c0a105f6 0x268e17b80a10bfe 0x1862525c5230795))))) (q (q (q (q (w 0x256417c4a7b8a9a 0x3ec33849598276 0x4bc25740fb81fa 0x226418882fa81fb) (w 0x27cc3a889fa94ff 0x2a1e121822c8ea3 0xbd253fca7f05fd 0xbfa5ebc30d04ce)) (q (w 0x65c61a4c138136 0x19543298a2e982f 0x122e28f848a945f 0x17e261ac46f1679) (w 0x17e661784a31672 0x2f5a59cc4a51311 0x22fc3664bd78256 0x195620c8655098e))) (q (q (w 0x1b0e2eb854d0d85 0x22fe2fc820f0945 0x12ca633c4191509 0x103c64e4c9b86fa) (w 0x32be02583ca993b 0x1dfe32c877f0d99 0x22be28c88af0d99 0x1e3e3ef878f1679)) (q (w 0x18b265bc33f0fb9 0xa922fdc5fb0a3e 0xc3c17c4cc584ba 0x21c437683c29993) (w 0x33360f580a09997 0x333e41481a50fe9 0x319a3e6c0ff0f99 0x1d7410f4c678a52)))) (q (q (q (w 0x28c4e6475d8b8e 0x209c1c28832939b 0x28c19287f099a3 0x1f3608a87cc99a7) (w 0xa8a315c62b0c91 0x14a40d28c5313a2 0x2a5a4e8c25d064a 0x71c2ac839d086e)) (q (w 0x15ec2e585c706b6 0x274410f853b0a7e 0x2214464852903c6 0x1ae44ba86bd1372) (w 0xc940d2825d0546 0x2cf447685168d73 0x14228bc0bf08d6 0x694365405183f2))) (q (q (w 0x1b2e0f187f083f3 0x21f2476c66111f1 0x28c5df49d18cc2 0x2efe0018ca4952f) (w 0x329606580bb0f61 0x69410f86ab152d 0x1fe4404883d03c6 0xefa355ccd31082)) (q (w 0x195a357c2210d5e 0xff42dd4bbd977a 0x299e2878a6699a7 0x335619f806f0785) (w 0x1b1a66bc0cb054d 0xa040c846c78146 0x17c448f4cd98386 0x111c2fa4cdb9176))))))) (q (q (q (q (q (q (w 0x337637e89248beb 0x20725dcc4191771 0xf8c4904cdf90ae 0x132436f4ce18cb6) (w 0x11d45164ce3899a 0x320e0938c82945b 0x19ca009c0130359 0x220d6c2bf057a)) (q (w 0x26e42bb4ce5824e 0x33a60da822e99cf 0x1992675c3910795 0x28c43b41118222) (w 0x33be07c817099db 0x18f631e85730939 0x2c3a678c3ed13b9 0x31c3324b0f8666))) (q (q (w 0x28663838a1899e7 0x149267acabb11d1 0x12f45b44cf7828a 0x10de21b85e499f3) (w 0x33ee16a85650c59 0x272a4d6c2851359 0x179c32549cb8146 0x33fe12e86c699fb)) (q (w 0x29ea183c3070cd9 0xd6c2ac4d018cbe 0xcd2681c53b0a7e 0x34162dc893d0762) (w 0xafe15f819d0545 0x341e112815d0551 0x436336810d0221 0x341c18481a3033a)))) (q (q (q (w 0x1ac451f82e504a6 0x28c32b867d0d82 0x33ce0608cf28223 0x278e05181e313c5) (w 0x172a683c5ef1325 0x19ba21bc5c7086e 0x192a684c06b00ca 0x11146824d0b8bd2)) (q (w 0x19b6679866c9a0b 0x16e2686c3f90b75 0x163c5784d0f8486 0x313a2c7c5b90b76) (w 0x313e2c78af18802 0x1922688c1e305c9 0x172a147c28f0516 0x3440044d138a52))) (q (q (w 0x1d2e3a585889a2b 0x30ba68bc37d0791 0x273c2bd4d198be2 0x340a68dc529146e) (w 0x12142924d1d8e6e 0x348603783229a3f 0x2a2a691c5670669 0x2c8c2bc4d259696)) (q (w 0x2fa65f488229a4f 0x2a52132c95304c9 0x7c456e495380c2 0x11a41f0882e95bb) (w 0x334a694c5190a36 0x81c18e4cd38abe 0x472695c2f905fe 0x1fb208ec66b0d0e))))) (q (q (q (q (w 0x66c10d8d2d845e 0x2341324d2f8466 0x32c46e86da84cb 0x19c036811c91bb) (w 0x119c1ec89f4823b 0x17c3ca4d318672 0x34d623487a89a67 0x2282694cd290a32)) (q (w 0x228269bc7d31946 0x34dc26788551942 0xf7c3d348a19a52 0x1eca3cfc5f70f3e) (w 0xf8441247a788d6 0x146428e84bb1a53 0x159412385ba9a6f 0x32343eb4d3987fa))) (q (q (w 0x27fe4ff87b2991b 0x1ebe65280bf0f5d 0x8fc69dc1af045d 0x2ff65fe87169a7b) (w 0x2b1a435c46910d5 0x18c3ce4ac78096 0x88e1118d3f902a 0x2be04a844f015d)) (q (w 0x113e3d584bb0f41 0x1d1262acc550fd5 0x28645cb4d418cca 0x69462b8be49433) (w 0x272c4a68bb898af 0x2d5e2c58b569a87 0x1fda6a2cabb1751 0x43c1264d478196)))) (q (q (q (w 0x352e33d8b969a93 0x23e448783990939 0x30426a6c4b9146e 0x6ee01380d70376) (w 0x30460cc88991991 0x334a6a7c2890331 0x9b418f4cd3848e 0x19ac343811a863f)) (q (w 0x1a1e2bf882a8237 0x354623383d910f9 0x354e25c84b70dbd 0x35562db82111119) (w 0xb1a6abc8ad0f91 0x103c25842c791e2 0x23c6209824c8963 0x194c2e5894d05d5))) (q (q (w 0x356625e87c8929b 0x44c6adc38b093d 0x357e10281989abb 0x328a6b0c1a5193d) (w 0x358e43e8ca11472 0x35963da8479105d 0xf843d484790f25 0x146e28c851b1aca)) (q (w 0x21523cdc05f0f35 0x21ea6b2c7c108f2 0x32826b3c5110f9e 0x35a628e85190976) (w 0x359628d84bb1ac9 0x35a26b5c46b0f81 0x11ac3dd4d659aca 0x1a1e34388309ad3)))))) (q (q (q (q (q (w 0x1e2c43988d514e9 0x219421e848e94eb 0x153444483e7073e 0x35b64e8887b0f16) (w 0x314417c8a9116b9 0x34da5aec12f09d2 0x3594227883b17fe 0x153443c444f8a36)) (q (w 0x2ffe61088068a37 0x642610c55f1119 0x8e427e4235846a 0x34de294853489fb) (w 0x128a31bc4cf0c6d 0x133c6514d658c06 0x11ac3d64ca19942 0x32561d38c948f5b))) (q (q (w 0x2ba02ac21300a9 0x85c66f40af852a 0xa561868c828427 0xb9a3d7c2990f5d) (w 0x28c17442e78146 0xbae05182ea85d3 0xcaa172c0a305c9 0x28c44f432b8146)) (q (w 0x2f962858be4913f 0x308a60bc28b182d 0x13fc67c4c238a0e 0x14262848d5c9907) (w 0x3352431c09d10c5 0x140c516450b8a16 0x28b632f8c408a07 0xb3239fc4eb0e7d)))) (q (q (q (w 0xc9c46e42cd832e 0x14362868a2a91bb 0x28fa470c32511c1 0xc940fc4a2b8146) (w 0x145e280851683f3 0x1e0251fc50f17cd 0x13fc37c47818146 0x1be618a8b5c89ff)) (q (w 0x201259ccb3905f5 0x6fc63148058146 0x2f9e2838cca96bb 0x2282287c50f0d21) (w 0xc9c66b45018a02 0x22860518cc48d23 0xafa281c6610a05 0xc9c39042bf864a))) (q (q (w 0x141e2838c4c864f 0x1cfa390c0a31a21 0x141459a473f8bd2 0x248632d89208a0b) (w 0x28fa59ac245189d 0xc9462b43298652 0x11041998ae8947f 0x662574c95b0856)) (q (w 0x2b9c6474c418412 0x13f2626c8e90c96 0x2a6c22c44fd8a9a 0x243c4ba8570989f) (w 0x185c29985c48ae3 0x244c38488651296 0x16f2489c4190936 0x32dc3f145bd8a96))))) (q (q (q (q (w 0x21143e7877e98af 0x3142420c8431082 0xcfc41a4c63881e 0x28b265bc45d167a) (w 0xf8c5f24cc58afe 0x28b4433886e9997 0x21be136800890cf 0x1aca516c4691011)) (q (w 0x18435d40018002 0x1eac3e088311966 0x11a442246b38fd6 0xc2c07f82e68f57) (w 0x3e45ce87cc8f83 0x19342be88668f9b 0x28b440848678baa 0x335625e8838945b))) (q (q (w 0x1f4266bc19b1315 0x322266fc7e3143e 0x2f9267cc0dd0136 0x13f43ce4d1187be) (w 0x1fb427ec81b103a 0xe4409b84ae9abb 0x35c615a82fe9adf 0x226b9c31105e9)) (q (w 0x291440a4d75827a 0xdf419b875510da 0x175c4a1852910fe 0x208c40f854d0afe) (w 0x181c63c881d1036 0x21fe05188028eab 0x2c427f81751ab1 0x260440a4a4582e2)))) (q (q (q (w 0x2c406c8cad0012 0x291440b81711036 0x23fc40f89331aba 0x5e427e49819266) (w 0x31e449987ed1302 0x270c0cc44fd8c0e 0x24187831303e2 0x260647f80d91912)) (q (w 0x291617d83131821 0x28ba6aec4bd09fd 0x12cc25a837d160a 0x14a46ae8817095a) (w 0xc5417f87c903ba 0x37467c809b013e 0x1ecc05882b51302 0x199c0248a449303))) (q (q (w 0x32b4517c8151386 0x7c448087db0176 0x7441174b059036 0x300267cc1af0572) (w 0x1f226bbc2ff1992 0x49c40b8d799932 0x35ee6bb80f90276 0x2c14004826d19f2)) (q (w 0x260640d87b31302 0x2465681f1145d 0x28be40d80b101a2 0x12f428c852917f9) (w 0x4ac09e87c9102e 0x7c40cd81af148a 0x35ea582c1f10462 0x2413682b9035e)))))))) (q (q (q (q (q (q (q (w 0x3cc40d8a2f160a 0x2b7418f8008945f 0x28bc4c0431f862a 0x207c63c881b0a9a) (w 0x200c3aa84fd0c0e 0x304227ec81d0146 0x1f9a4c0ca4503de 0x21bc17c478f8f1e)) (q (w 0x103c25a8a50945f 0x1162522c4b3095e 0xf3419b8a4f0b82 0x274456583d1102a) (w 0x21c437e88891ada 0x206c63c878b0eee 0x13f627e87550c5e 0x21ec3aacd59102d))) (q (q (w 0x294627484ac9113 0x2c1640b8b8f1029 0x1c227ec4fd1039 0x1b7c3408d5107d2) (w 0x3406186710cd6 0xfa627e882080e3 0x205c40f89971ab9 0x12ec45682f489fb)) (q (w 0x2c428284ff04a2 0xb6c33381710096 0xf841c28c4289ff 0x14a427f88151502) (w 0x5d43ce84191036 0x205c23484fd0f92 0x13f63ed8607103e 0x1f2423481011931)))) (q (q (q (w 0x21ac3e444ff903e 0x354a335c60709fe 0x227428c8671067a 0x11a459e80c90186) (w 0x22cc37e881b103e 0x30c19e824c8d03 0xcf659e889d0192 0xcc499868110e1)) (q (w 0x1d8c5b9486b82b6 0x1a0420c85291046 0x21ac40d881f063e 0x13f433586070066) (w 0x15c438c44fd902e 0x11a420c85d70a32 0x2e322b8c81f1046 0x19ae40f87c90832))) (q (q (w 0x241368967145d 0xd5c2ed8b4c8d03 0x11640418af70b96 0x213400485290832) (w 0x1c4c25b84b910a6 0x21c437e887b13a2 0x344a429c78b1296 0x13f4340486b8832)) (q (w 0x208c25d857089fb 0xe1465888148ae3 0x15c418f866b06fa 0xc7e63c83e909fa) (w 0x207a27ec46910a5 0xc7a2b8c81b110e 0xf3a18fc8170c0e 0x205419b866b86fa))))) (q (q (q (q (w 0x2b8444e81e31a36 0x1bf440d8803103e 0x21fc3f6887108d2 0xcf43ee4681863e) (w 0x34843f1485395c2 0x1c4c41149679052 0xd141ab88d0969b 0x2cf4424845d08b6)) (q (w 0x221c4498852868b 0xc8a449c0330fce 0xcf44078b7380e2 0x12dc43886fd0cf6) (w 0x8c219ec87b0972 0x224c429819b195e 0x85c019833d0fce 0x12e425b88710dfa))) (q (q (w 0x202a449c3d110f6 0x5c444987e316e6 0x12dc25c83450162 0x21ec4e8867b0dfa) (w 0x11a410b803310e2 0x181c340831f10fe 0x224e53283348d03 0x2d3a532c2411a75)) (q (w 0x22742e58af706ae 0x252c43886fd0832 0x12dc25c8b4f8f16 0x1c5c14c85190a3a) (w 0x14a40418c0b10ee 0x242888a2d1016 0x28c43c74a2d901e 0x214c28487dc8f1f)))) (q (q (q (w 0x20b25b9c41915c2 0x259c5b987e71a42 0x2d325c6c66712cf 0x14a45a74b4d90fe) (w 0x202c004880f0106 0x206c6408b728107 0xf4444e8337079a 0x12dc25c8009103e)) (q (w 0x21ec43e86fd0de2 0x1a04234887f10e2 0x29940cc431f863e 0xccc1f788928d03) (w 0xc7e303831e969f 0x2dce12081af0451 0x1c3218fc31f102d 0x2c24517804b000e))) (q (q (w 0x2419f88c49613 0x12bc2078861189e 0x28d43e484b518a2 0x24cc584830116ca) (w 0x28ba430c81f0a52 0x7745db48c596d6 0xdf42e28b730ec2 0xc34257840f0332)) (q (w 0x1f2425a8c510622 0x23141808b65146a 0xc4640f852910c2 0x2bdc3e484b518c5) (w 0x14a41888a3910f6 0xc4640f881b07d2 0xc7a299c53308b1 0x31e440f85d70622)))))) (q (q (q (q (q (w 0x138429a43119046 0x1bdc01689b912ea 0xf4412380810df6 0x2a04642818d08ba) (w 0x5c440a80b101aa 0x1c341c8838f008a 0x206c2948511000e 0x2b421c7c6f9103e)) (q (w 0xe3c4c0486190de 0x34da1c7c93310c2 0x28dc25a894b139e 0x206c40f887b0f16) (w 0xfa418f8311071e 0x191467a438f98f2 0x2314187868090c3 0xfa4188838f0cfe))) (q (q (w 0x103c2998af68623 0x21ec30b84b5095a 0x200c67687710bae 0x28c40d88710dfa) (w 0x207c63c88231006 0x21fa1c7c31f0622 0x34dc40f43118622 0x10c447a45339036)) (q (w 0x1c019842b0cca 0x1a041e683928d03 0x5419b87e30186 0x1a06207845b08b2) (w 0xcfc69b83cd1059 0xcdc1ab81710d02 0x103c22d84590162 0xe7c25684af15ce)))) (q (q (q (w 0x252c4e784b507a2 0x28dc43d887d0dfa 0x11a418888710f16 0xc4618f83e9071e) (w 0xc4218fca811029 0x11a443d43118c0e 0x4d409589330faa 0x49c4998d66871f)) (q (w 0xc4423480090262 0x2fa21c7c311071e 0xe3e1c78c0b08d2 0x13fe3ed84ff102d) (w 0x4ac54386671ac6 0xc440248047026a 0x13fa1c7c3e9071e 0x1a060048131024e))) (q (q (w 0xb6c34084fd102d 0x11a41888299071e 0xe3e2348817169a 0x1f2227ec13b1ae9) (w 0x21ec340c823099e 0x2606096887f0fab 0x21fc00481290fa9 0xe3c23484fd1302)) (q (w 0x13fc444438f8622 0x2409a812b09ff 0x49c27f47d58622 0x11a418887d50262) (w 0x2ed227ec31109fa 0x66c38b83cf0e46 0x8c42948519100a 0x202c4078bff150e))))) (q (q (q (q (w 0x12428880a31816 0xc440a38889008e 0x22023c4fd07d2 0x11e18880470242) (w 0x214c24f83851051 0x259c19e41218832 0x48442487e7101e 0x205c1a284b70cce)) (q (w 0x5240198c5b01f2 0x1bc437e867b0622 0x21ec43e839f10e2 0x11a427e804710fe) (w 0x201c64c87c68067 0x1e82023c0a3101e 0x11c44441479a52 0xcc23480f9023e))) (q (q (w 0x20a023c4fd0622 0x10d41ca8ac9171a 0xd4c22c832f06aa 0x1bc437e867b066e) (w 0x47e1cf887f10e2 0x19ec51684b712cd 0xe7c43886f10dfa 0x21ec3f6811f079a)) (q (w 0x18bc00381430296 0x21f41e8838f0532 0x21fc188803308d2 0x47e40b84fd008e) (w 0x4820a1ccb90799 0x1c2090c4191ab6 0x1f9c416832300ce 0x20c3c781430242)))) (q (q (q (w 0x1bc437e867b096e 0x21f41cf83d110e2 0x47c10b881710f6 0x11a400380f90532) (w 0xc44019804710fe 0xc7c22c403389fa 0x12451184a9081e 0x21c437e84b50012)) (q (w 0x21fc43d887d07a2 0x11e27e80330622 0x200c40f81e31a35 0x1c2041c7ed1036) (w 0x29d40b484cb03ce 0x207c3ed87c91a36 0x19ec25a881b1006 0x21ec43e839f10e2))) (q (q (w 0x2e1c1be8083042e 0x4a443f887b096a 0xc4407c80470266 0x199a019c4fd0066) (w 0x2f6440f40478092 0xc6a038c81b1006 0x11a401940838516 0x294441140338c0e)) (q (w 0x4862948bfa823f 0x207c0a1c817102a 0xc461fe83cc8293 0xc4219ec41d11e1) (w 0xcc4104311866e 0xe3e1fe8cea868b 0x26ea27ecb4f0729 0x219c32544ff871a))))))) (q (q (q (q (q (q (w 0x1f1e0f882fe8f1f 0x2b423eac8c30a49 0x4f4386480584da 0x78c174470d800e) (w 0x21260998b30905b 0x214e19983a915bd 0x219e1c88a23095d 0x51243fc3910e19)) (q (w 0x13a444c3ed0e7e 0x108c4b540418082 0x2f340b848f18666 0x26065d6817092cf) (w 0x2cb2516c57f0af1 0x28be4c581f70326 0x2e0a51ac19b152d 0x264417f4a7583e2))) (q (q (w 0x2cc61d283929613 0x1fca5a6c2bb0c59 0x5cc3d94b6593fe 0x6fc0d286ac96d7) (w 0x2e3632d881c8d5b 0x23e25c7c57f0fc9 0x15fc41f48f9837e 0x21ee0df887a976b)) (q (w 0x33b248cc9191039 0x29043f94bb7837e 0x8ba5ecc1bf16ca 0xcbc58f4bfd8486) (w 0x1f741ef87e4963f 0x302e331881c97ff 0x208a28cc1bf0a31 0x18c1e14915922a)))) (q (q (q (w 0x6fc40a879d070a 0x1e940d287989823 0x31461358c00989f 0x2d0a610c1931841) (w 0x314417c4b4395ba 0x9c44b44c5185f6 0x2b746728b4298b7 0x2d0e5da884495bb)) (q (w 0x1fe25c6cb8d1045 0x1ff25dac8010e26 0x23b2631c847034a 0xe0c12648ed837e) (w 0x1e2e0df878a990b 0x21da50cca190f91 0x32b638b8877837e 0x59a4afc1bf12bd))) (q (q (w 0x6fc0b54167837e 0x11660df845882d7 0x5a228ec1bf0a39 0x6fc0b24169837e) (w 0x5b60df816c82cb 0x127244bc1bf112d 0x6fc24d449d837e 0x12660df84988937)) (q (w 0x117a22ec1bf08b9 0x6fc22d445f837e 0x127e0df849e88b7 0xf021dfc1bf077d) (w 0x6fc1de43c1837e 0xf0e0df83c2877b 0x24d243ac1bf10e9 0x6fc50f4935837e))))) (q (q (q (q (w 0x29060df8a40943f 0x220a521c1bf1485 0x6fc32b4883837e 0x28de0df8a368caf) (w 0x1e32438c1bf10e1 0x6fc514478d837e 0x25860df89609453 0x2b12515c1bf1455)) (q (w 0x6fc4394ac5837e 0x2b0e0df8ac290e7 0xd1a58dc1bf1635 0x6fc5f74347837e) (w 0x21f60df887c97df 0x1e125b4c1bf16d1 0x6fc4434785837e 0x2bde0df8af6910f))) (q (q (w 0x1aba436c1bf10d9 0x6fc3c446af837e 0x1dfe0df877e8f13 0x3382363c1bf0d8d) (w 0x6fc4e84cb1837e 0x18f60df863c93a3 0x24824f1c1bf13c5 0x6fc0884921837e)) (q (w 0x32e60df8d1a8223 0x23825dec1bf1779 0x6fc51f48e1837e 0x33860df8d4c947f) (w 0x33fa3c0c1bf0f01 0x6fc6b64ce5837e 0x146e0df851a99db 0x2102489c1bf1225)))) (q (q (q (w 0x6fc65b4841837e 0x2b560df8ad4996f 0x21e2227c1bf089d 0x6fc51c4879837e) (w 0x22be0df88ae9473 0x15c2019c1bf0065 0x6fc5824571837e 0xfa60df83e8960b)) (q (w 0x2362565c1bf1595 0x6fc51848d9837e 0x29160df8a449463 0x289266fc1bf19bd) (w 0x6fc1a24a25837e 0xd166a58870837f 0x234267ac6f110e1 0xf0c1eb805b00ba))) (q (q (w 0x16e19f83850eae 0x2a2a67cc9c502e1 0xfe42dc83cb0752 0x344e310864699ff) (w 0x18945924d1b8752 0x2362592c3f91376 0x1fb246cc6530176 0x34a60318d21845a)) (q (w 0x1f5a69bc6fd08b9 0x11623d7cca50f5e 0x1cce659884d0e66 0x34ee1fc84ff0795) (w 0x1f410681530081 0x1162020c5b9076a 0x238c22e41539246 0x238e32980bf034a)))))) (q (q (q (q (q (w 0x1c9e19f87270785 0x2ec3f982d10f65 0x17fc40f42d18196 0x200c18587209247) (w 0x117a390c8230f92 0xcfc22f48d791ae 0x353633c85249a97 0x5aa6a8c1bd045d)) (q (w 0x11dc36f4d5380c2 0xe8c2d4447388e6 0xf9438b874f1216 0xf4c25c890a87cb) (w 0x356648d83c088ef 0x29fa6adc09902b1 0x23c1264a7f825e 0x16345ca4d63886a))) (q (q (w 0x359e3498656972b 0x192a6b6c8ef146d 0xddc0174d7593b6 0xdde0f18a2a805f) (w 0x5c407c81231af1 0x194c63c803301b6 0x208430480a31006 0x291c1274d798c06)) (q (w 0x21a448881d106fa 0x253c0f582f3066e 0x23fc0da8231045e 0x5f4480817101f2) (w 0x21a60518803102e 0x36c4bf8cbd0461 0x1eca6bdc609056e 0x35ec0bd886908de)))) (q (q (q (w 0x205c20c8d791032 0x2062434c6031042 0x5d40be87c9097a 0x11ac0bc87b29af3) (w 0x35e43ed4d7b9032 0x2c143b783c29afb 0x57e1db815f02c6 0x243c1e181611609)) (q (w 0x117c37d86f70dd6 0x35f40afc3b702be 0x124419f8385168e 0x1f240828afe82c3) (w 0xf7402e881902ee 0xd40b0879d07c2 0x308c1e18ac3160a 0x1bec37b86eb121e))) (q (q (w 0x1f6c1db845f168e 0xcfc248838502be 0x1bac608832a80bb 0x2fc236870b11ea) (w 0x3e43d98b051222 0x2c4248817102f6 0x131426081618fb6 0x12440af8073076e)) (q (w 0x12440af87db196a 0x77467e814880e7 0x1b9c17d8821139e 0x1d5c18a812308d2) (w 0xf8441187c91886 0x1cc40c84bb097a 0x1f6c1db80a31006 0xcfc248838502be))))) (q (q (q (q (w 0x1e72039c4b500ba 0x57c3ed80731af2 0x1ce19f8491070a 0x57c3ed817d1af5) (w 0x1c2446a84590922 0xcfc1c280730932 0x58423287b28293 0xf5c1f0881902f6)) (q (w 0x235422c81490f3a 0x1cc24c8b510e12 0xe140af87db00ba 0x176248833f076e) (w 0x54453c80750779 0x117c05a80e912ca 0x1c2434486eb11aa 0x119424d870f0e16))) (q (q (w 0x31d41de407388da 0x20845fb881e80eb 0x3e425e86030c0e 0x4e440b81230f92) (w 0x23540398ae081d3 0xc7c20c849b0e12 0x284a039c8151036 0x2fc607414988de)) (q (w 0x2c039814914fa 0x205c40f841901f2 0x20641f0890a80e7 0x205403987b302f6) (w 0x1400181410ca6 0x126c38287170296 0x205c07c881f0832 0x1ecc2358c9880e7)))) (q (q (q (w 0x1e740be81791032 0x205c07c881f00e6 0x52c00280030282 0x2fc07487f280e7) (w 0x289c19084111a62 0x5f440b881908d6 0x28c40186530272 0x181c44d40e981f2)) (q (w 0x3a600580e90293 0x3a43d981790291 0x206c452882281d3 0x207415d8609182e) (w 0x208423782cb1042 0x307411982430596 0x1ecc499889b045e 0x526051880301e6))) (q (q (w 0x93a0a5cb3d102d 0x526499822f0292 0x9401180851909 0x3ac2bd850912e2) (w 0x26e4487877101da 0x1bec37b86f50d0a 0x106459e85050dfe 0x932011c0bb0ca6)) (q (w 0x16401280a9073a 0x3ac2bd857712e2 0x26e43b8816501da 0x1bec37a86930d0a) (w 0x82012c6530dfe 0x9422e8337055e 0x205400589d90062 0x4ec47987c90012)))))))))) (q (q (q (q (q (w 0x205c3ba80f9025e 0x7c4121879d0046 0x524118822f03ba 0x2084303881f0a52) (w 0x226c0ca81970596 0x200c499881b0576 0x3cc3d980bb0146 0x28c4018c1d0fb6)) (q (w 0xb2c60e40239266 0x200c011846f1042 0x1ecc44d89330146 0xe1440a402381e6) (w 0xc61368c12804b 0x57a042c6091501 0x12443ed8085070a 0x226c303881f0832))) (q (q (w 0x3ae19b894e8153 0x3432079c9c31265 0x253a0a4ccff0ace 0x205407981f10922) (w 0x24cc05188030152 0x25dc5274151866e 0x180c12888210b96 0x207400e85290572)) (q (w 0x182412083531036 0x5441178c7d129e 0x2a440a80f303e2 0x181c40f84910832) (w 0x200c44d8933035e 0x2f0452740f38146 0x9041be881d0af6 0x2441081b1175e)))) (q (q (q (w 0x180c40d826d05e6 0x226c0d786090572 0x28c40181f103ba 0x250c40e41519266) (w 0xcc120846f1156 0xdf440d836d1042 0x12cc25686090c06 0x4ec068809f0f66)) (q (w 0x207c329801d0012 0x226c49981af0c0e 0x28c40180f3102e 0x18241e2815082bf) (w 0x181c40f833702be 0x7c407988171136 0x54649980a31006 0xf441be87391039))) (q (q (w 0x260c1e782330482 0x57e49986531872 0x12b426e84df1a55 0xcc09d809f1032) (w 0x194c15a815f0012 0x200c0f881dd032a 0x208440d89330146 0x820afc89b0c06)) (q (w 0x9b400481b103a6 0x206c294815f0572 0x205c40f81510c12 0x226c0d7860701e6) (w 0x24cc051880303e2 0x9b41798ae882a3 0x1841f188e682bf 0x1ecc3ce881d08de))))) (q (q (q (q (w 0x30e406b8d3d0482 0x205444d89330fb6 0x27c4ad41618162 0x58400441638276) (w 0xae4301882102c6 0x54440a808502be 0x24cc0d7860703e2 0x205c05188031136)) (q (w 0x24cc0d7823101e6 0x35cc0cc40859136 0x28c4018bd70256 0x200c4d782f681e7) (w 0x182440d41518146 0x4f432a881682bf 0xbfc410830101f2 0x180c3e4882305ee))) (q (q (w 0x28c40180f302a2 0x172c555849e81e7 0x205c29483850832 0x182440d80f9027a) (w 0x7c440f80f304a2 0x21449980a31006 0x270446241619136 0x3cc44c800302c2)) (q (w 0x226c49981f1103e 0x181c0518803010a 0x106402e41619136 0xae4133878682cb) (w 0x24cc0518803010a 0x1b0c40e42af9136 0x89c180882112aa 0x2314301882303d6)))) (q (q (q (w 0x9b409d8d7705fe 0xabc0cd81b50012 0x205c0b08085103e 0x206c05188030152) (w 0x181c44d89330c12 0x1845f242af9136 0x90c2da879d07a2 0x15dc40e854b0afa)) (q (w 0x22144dc8a4f0a72 0x11bc22e86fb0dd6 0xc7c41081dd0a52 0x180c5808c391036) (w 0x2406b87b30c12 0x2c4303881f02c6 0x5840548817055e 0x1f6c0518803076e))) (w 0x54c89b1266 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,10847144907794660253719),(17,1035929630262149183),(18,13825171531),(22,954875282531164297),(23,977373488317800582),(24,842273747041968275),(25,74961887142613322904313953),(32,72846488485890479674179739),(35,1035941724151701638),(40,39216363952735839507381492535377657994),(42,130302598029450),(45,100949106376973921381056529),(46,463920794901798975),(56,13356532706931859357743),(57,599228873072049740874984710173),(58,100953607963565375965708358),(65,851282596570955932),(66,101166412447807),(80,103366643761299),(81,516155),(84,101165673603135),(85,5679292589441038684265956960772106),(87,134700644655253),(111,100066162573463),(113,13577312604388663763017),(116,601685710318368698389796216861),(117,119860660092999),(121,55314924053963830301974591),(125,1841989291971141638),(126,990912328102273181),(134,17833574498879822037737478),(136,316950431165883833704062992415),(141,17530531315172179787726854),(142,222853085496267777941774155791),(143,986403777652408444),(144,13355960679953819361322),(159,837756402579759239),(161,13356424607341898162218),(162,123709286916303),(163,8043708236831950323793),(164,72846267147485090988556457),(165,1540350927046377494),(168,1139508573669490751),(169,3837386686477221019686),(175,1499238),(177,8080601748622493769866),(178,517970588103991359),(179,1288063580369010710),(180,1288063580369010702),(181,1288063580368977934),(182,10551816850382935736334),(200,222104838832168),(207,31131758528153741401669642),(208,13208413748962376736809),(213,102266863739015),(214,1842038771873669164),(216,96768768680071),(221,8523328107792261324935),(223,9150620989088540393569),(252,31435871654542306642878486),(265,131951059410991),(273,91281500088015305449005094),(282,14905478146905801613352),(293,131953275027600),(294,3099395317538511470598),(297,11585118260682304167978),(306,34456525915544701768908806),(311,1094477526070542490),(312,1094477525801844870),(327,139104060121269),(330,102816485187731),(333,1378133375638200343),(341,10671562780),(351,11437526291494759424041),(354,2103172047373022330904),(355,4427475311459307946008),(358,9335169527061702738093),(360,136901613051927),(364,139104597278893),(369,916185041101049062167285293083),(370,1414163272303001642),(371,1414163272303001626),(372,1414163272302936090),(373,1414162721943142426),(386,716156463526068362),(387,14314948153214964662301),(392,132505043869767),(399,15436726343),(400,29319808829433625991946266),(401,1288079525166702606),(403,1396146674501828639),(404,576504186167091222),(406,220457719136328),(414,4243124977508542398470),(418,4722776344522677002254),(419,103375185313602399072010312),(443,576493191252271130),(455,1085487920612253835),(469,111611974123661),(473,1139543211641372845),(478,1504246261309063238),(479,1504246261309063182),(480,1504246261309030414),(481,1504245711217672206),(482,15435980899),(498,15200693639617891115056),(500,74962256289190918019350625),(504,116562259992721),(520,3357681263619953197062),(525,186372858675272),(534,133055739748507),(539,921139219441970303187357696050),(551,7140032177226632345236223594332257),(556,188022394601542),(557,188022394601494),(558,188022394503190),(559,188021991850006),(569,1837521980254421017),(571,12987084341976249262157),(576,136903761952921),(578,123709622419609),(581,136354274680984),(583,62476312257366017395436919340032163912),(588,1558296054712647754),(589,1558296054712647706),(590,1558296054712582170),(591,1558295504352788506),(593,9335169527061367193780),(600,990912328102002771),(617,29017651170518961222123548),(627,121510733349021),(630,1013428677374443677),(632,13429788193594314203180),(637,1135030266232520860),(638,5132063720829625281828850555748490),(639,9187491979034602627275),(640,871585959134056323021737558113),(641,1585333595798102089),(642,4243192539750364233750),(643,1558296054712623130),(644,1558295504352436235),(645,12322888955435275378719),(646,396355253806817306),(647,4722722301327148531729),(651,34760196396652087292125209),(652,1585337444088905816),(653,38690090848697359949873208),(654,1585337444088873040),(662,1859767),(665,916185046192999026231122550938),(666,916185046192899940987576410210),(674,128106460790951),(696,8929260029963160502310),(711,9187564032779745624237),(712,1139531665762648237),(734,1085497266528452713),(752,14020088512500382261301),(762,1135043461982863577),(763,1080977166776803345),(764,76473708765688919074701484),(765,75264561540101164989128888),(766,136355885326525),(789,9335174027362258354361),(795,114852565094406983399514141),(798,7708172342585058572317944185184282),(808,132506252378321),(810,309521584070549410415246549018),(811,28992077886),(818,213856219643910),(819,126457730384006),(820,216055242899462),(821,13893156939),(822,16624648679265192862998538),(823,222652312666118),(824,224851335921670),(825,224853617901608),(826,139104060383445),(827,309521584070553927758970847288),(828,123709890977992),(829,3514655),(830,3547451),(831,9335169526511208620205),(832,138548934877277),(833,3547409),(834,3547417),(835,1135039061318017102),(840,1396146674501730335),(841,3547423),(842,216057524879400),(843,220455571390504),(844,216059672625224),(845,3187015),(846,120960977199251),(847,1499250),(848,3350823),(849,3186987),(850,17531121683048928624328710),(851,91819892490375),(852,233653469265962),(853,4908912644208484424444254643159087),(854,38689426536200734379425806),(855,198094285300995605387404460046),(856,3547439),(857,5111736734803801787668172156633150),(859,168780672630856),(860,297140370178339762276472905775),(861,3246942243033738059790),(864,3547447),(866,13872528070710124806169),(867,576493741612089370),(869,837769589873303595),(870,14020088512500852293692),(871,218258695880776),(872,15906513073),(873,3285353),(874,990912329109119178),(875,3318109),(876,222656742391880),(877,157233854013466),(878,193522167455824),(879,224306009833544),(880,111227595520068409375907920),(881,30830486416546749686562822),(882,3383631),(885,3481935),(886,3514703),(888,3514715),(890,3383639),(892,1139543761330069661),(894,3514711),(898,3383643),(899,2842911),(902,1089991519904424075),(905,563003285842886718),(906,576509135513116703),(911,1540284404378034201),(912,11585690287660746555439),(913,3383655),(915,3837386691974577864718),(916,1103503417425625244),(921,623991300635076561630015455314),(925,1139540462862172328),(927,9335147007962980720844),(933,37480832969660159670714408),(934,316940156145075436333457457183),(936,4612194975768184848432),(937,37783396492986986428342297),(938,119857237205085),(939,1504258906498138191),(940,120410416038027),(941,3383667),(942,2353044269853599608671035514503206),(943,4280162598437968822346),(951,2842959),(953,1139544861244612796),(954,102816753819802),(955,3449191),(956,76171477306276165937881288),(957,4722780864068645937214),(959,4612231017210392854588),(960,576493741612023834),(961,102816082665626),(962,563012082808258622),(964,4722929496601989447742),(965,28186771518),(966,28455206974),(967,626464157735001993102588837936),(968,36573880323514957748928556),(971,8892344068353730928655),(973,6862837345655286128655),(975,1080977169931051089),(979,10201342041),(981,1135030259722166361),(982,702645111263797276),(983,100066162573335),(990,1089994265327452249),(991,136354475475033),(992,11585118260681968443421),(995,842270998598467723),(998,76472306623941944652587035),(999,1135030266030686301),(1002,1139534415280079048),(1026,76471457997163262328856714),(1046,1414163272302977050),(1056,5111781311527983705351631355232316),(1060,990912328840241299),(1065,1090001416717295821),(1067,95667176218673),(1068,12322934004627232383050),(1069,14832836817),(1070,13893189833),(1071,1612398074985767010),(1072,9335137990317962666160),(1073,103366643605651),(1074,3449209),(1075,990912328505090187),(1076,65894094945298755523338303),(1077,1666395090958639154),(1078,4464634540575601393744),(1079,842273747645841542),(1080,28723642430),(1081,576494839244472342),(1082,576494839244439566),(1083,27717009470),(1084,4722911475605067776056),(1085,576514084792107070),(1086,576514084523606078),(1087,1089991520239968395),(1088,3099395317540793450536),(1089,4722911482202137542712),(1090,3481959),(1091,4722884453456339779622),(1092,9335147007962980688079),(1093,119311240388806),(1094,1135039612819210412),(1095,91277699689437103546294314),(1096,13893189703),(1097,76473708761179823500034248),(1098,1040423333815083071),(1099,1585329197751664657),(1100,842273747646120104),(1101,12215107647),(1102,1540294300586934342),(1103,1360119526280519694),(1104,11437499272096421175318),(1105,316949224232551299505336025136),(1107,139104596893867),(1108,10537345120),(1109,121504357154906),(1110,103914385932346),(1111,316950433453550340663233151036),(1112,1139513522008596634),(1113,3514721),(1114,3449143),(1115,932356185352691847),(1116,3416379),(1117,16913268865),(1118,102814874558598),(1119,76473708765688919074701489),(1120,1013431426891784399),(1121,139103322218696),(1122,6936818045462168944774),(1123,1139531116141191322),(1124,3481903),(1125,120410617782426),(1126,123709286916174),(1127,1288063580369010713),(1128,3357681261970483920902),(1129,120407194820742),(1130,3449175),(1131,157785422086166),(1132,4759656326269260480537),(1133,3088727),(1134,252231819058208794),(1135,9150404784419448447030),(1136,4722830383871055749134),(1137,2616685881118109096442356755013646),(1138,2810191),(1140,139103053766856),(1141,1117015865104736310),(1142,544988887400448062),(1143,3416445),(1144,1094495670428672206),(1146,213310893555784),(1147,100617059385495),(1148,576514084792041534),(1149,120409073901718),(1150,842269349062525062),(1151,102815008776326),(1152,102815008735371),(1153,12215238719),(1154,34758831188952051053969430),(1155,986402131471908998),(1156,1139534415481421978),(1157,1585337444088905808),(1158,2892111),(1159,3416411),(1160,3357703783267290365978),(1161,2596448045820012860174318277689370),(1162,16913465473),(1163,9298280537558256320614),(1164,16644964481),(1165,2744607),(1166,24181431293142290460262417),(1167,16644833409),(1168,563012081197498416),(1169,2039922),(1170,103372086810108639601950742),(1171,15090724715874782134282),(1172,8265069165717538734161),(1173,1035947768780996691),(1174,102816082608267),(1175,16241090643),(1176,16242131027),(1177,11678236735),(1178,4612231017210124419128),(1179,8265123215508995563547),(1180,102816149790859),(1181,9150670557827942449320),(1182,132505715417264),(1183,3481969),(1184,3383659),(1185,37783396492999085888569418),(1186,127007553347719),(1187,596758434119240261596547211430),(1188,8929070911221921120426),(1189,3449203),(1190,319423290368873197568212156442),(1191,119860660584586),(1192,76171477306276164394156204),(1193,1288072927828500497),(1194,76171477306276163790143656),(1195,10537345054),(1196,986399381686542483),(1197,986403780940742794),(1198,833263249520951440),(1199,4722780864068645797914),(1200,4722911482201734832153),(1201,299615645461891779186087362582),(1202,27506161805062804009533446),(1203,819742553691848843),(1204,842270998531358858),(1205,990912328639299788),(1206,1918659564040838266886),(1207,1918673076490464280582),(1208,113643749955256794804297784),(1209,13872496542762679066649),(1210,3416435),(1212,138546586230899),(1213,113813010964614),(1214,986404330495271062),(1215,100615985488010),(1216,806231754809622662),(1217,114363102060679),(1218,102266461053066),(1219,1139514622124392616),(1220,65893947393870761792094364),(1221,102266326794378),(1222,12482633771),(1223,990912328639144095),(1224,1089975025887764626),(1225,132505379938511),(1226,138554371711148),(1227,10671570967),(1228,13208332681418425950255),(1229,9335169527061367455956),(1230,72846488503903778604712080),(1231,120958896537709),(1232,139104060407925),(1233,9187325328253854843050),(1234,1139514622124327080),(1235,139104597278781),(1236,123153356161078),(1237,1139531116342493384),(1238,139102986346675),(1239,139100906021032),(1240,986391685037965471),(1241,139100838338653),(1242,990912328639144083),(1243,986403781007851659),(1244,3481963),(1245,136904298930380),(1246,139104060407989),(1247,139102986297517),(1249,11745444009),(1250,1035927981598785687),(1251,96218408771723),(1252,102266326794395),(1253,11585073225236054728730),(1254,3984830019282997207066),(1255,3416427),(1256,544988887132012606),(1257,1139544312227004627),(1258,134706416476306),(1259,1630371792168960074),(1260,132505044328583),(1261,1103514961828012178),(1262,120410483581133),(1263,1121528813870252208),(1264,1630366293939535914),(1265,576493741612089391),(1266,1085497268072218825),(1267,1044962122311188519),(1268,132505110683753),(1269,102816753819818),(1270,15100796952),(1271,1085491220020134095),(1272,9335137992516986142927),(1273,1711436585461579836),(1274,4722803380417381056534),(1275,1288079525166899231),(1276,16912359533),(1277,1657393389933035568),(1278,1013431426891849928),(1279,136349642858551),(1280,85770296074299),(1281,121510599155912),(1282,1612351895430021158),(1283,113813010833543),(1284,132502963167313),(1285,1080963428250878096),(1286,11409866798),(1287,100063276130355),(1288,9150670557827942711496),(1289,1892472),(1290,983142),(1291,1139544862251253964),(1292,47151501575751101332054030),(1293,1135039612819579088),(1294,134702725243050),(1295,1288061931101593622),(1296,12765709902292852490266),(1297,114363102093451),(1298,38689205310399632647012426),(1300,35063091961364546388115530),(1301,576493191252230170),(1302,1630371792168763434),(1303,7342641910934396035210),(1304,4722776344524556066838),(1305,102265722724398),(1306,11437733490063571353655),(1307,27918336062),(1308,4722929486155286560797),(1309,34760417753075722844979214),(1310,8301854575722788700294),(1311,31132791689943105130586126),(1312,4722645736836559159318),(1313,4722911452513108901913),(1314,66196141802131443843530774),(1315,132506252337354),(1316,1585329197751697487),(1317,123709622444234),(1318,130307229155533),(1319,13208413754460270772294),(1320,1139531116342124698),(1321,1139547611231781084),(1322,12765561280205473407007),(1323,891425031574052344718489616454),(1324,1139544312227045589),(1325,1139544861982859464),(1326,1288079524898267165),(1327,1121528814205984976),(1328,1612380482799722594),(1329,10551893428619366842385),(1330,132503433502889),(1331,23879015370797896071069710),(1332,34760417753075722844979226),(1333,1135039612819472588),(1334,186368428949510),(1335,981886983818403975),(1336,10551947471814895312921),(1337,626470506182420868841535291536),(1338,8486344547104015343750),(1339,1508769654561849426),(1341,113643749955257346237980728),(1342,27808651554919737570050070),(1343,8080516178031825715357),(1344,15435685959),(1345,2941275),(1346,31435871780662889834758223),(1347,132502896590993),(1348,1035942277397676171),(1349,69521278345119850548519112),(1350,8486484172988263006408),(1351,128454788449576875115470928),(1352,1139531116543705242),(1353,1139544860908806301),(1354,157233854013454),(1355,11437499272096421175334),(1356,198463056855046),(1357,1544798451580813394),(1358,200666509836360),(1359,4243237582343909343311),(1360,990912328102273183),(1361,9335174029560409399500),(1362,120960977616923),(1363,9335174027361318961352),(1364,120960976576587),(1365,3039579),(1366,132506990542953),(1367,207997805689110650529914150922),(1368,7627077366491404415415201427030088),(1369,1630366294275317834),(1370,139103053611165),(1371,9335169527061367455961),(1372,132506990485703),(1373,132506990485680),(1374,12619077197076688879623),(1375,1085486820698218641),(1376,76473450488742895968469198),(1377,1504253408134668358),(1378,103375628089504463544025158),(1379,130305953980587),(1380,37480131907821365445066780),(1381,4722875442959758254142),(1382,199018182058061),(1383,198465338834984),(1384,9334894772295564476554),(1385,128457260727661745998151750),(1386,12987084357369814777885),(1387,132506990739537),(1388,8929066404872709161106),(1389,15975686546254390026262),(1390,8965964399368870273158),(1391,1089992070801293514),(1392,12618090917005437370447),(1393,1135039612752502985),(1394,120960977158219),(1395,9335169527061703000269),(1396,8929210533253850742922),(1397,8929215044004196499660),(1398,1139544862318362829),(1399,1540294299177181203),(1400,132505379938449),(1401,101716906614956),(1402,1139547609687875765),(1403,4722888963654916128830),(1404,1612416766616059942),(1405,1139540462862180509),(1406,38689869442725882091921470),(1409,130306826453197),(1410,1558365331662716954),(1411,986403230916870298),(1412,73146985798218124566413458),(1413,1139544862318100653),(1414,76473745663681217957617864),(1415,1089994819580321997),(1416,1612351895497400390),(1417,921139219441970303187357958226),(1418,9335174029560409325768),(1419,1089992070801252557),(1420,69521204522110359302250644),(1421,4169450602750334599185),(1422,13651153627726985224245),(1423,1008927827197239452),(1424,12322934001327489499150),(1425,13960339531),(1426,9187564039927175438539),(1427,1139540462661107912),(1428,1135039612819472587),(1429,1666430276136091730),(1430,109413622153383),(1431,886441239347285044675279118434),(1432,114912791191690),(1433,1630356946144419851),(1434,1121528812594897041),(1435,130306356682952),(1436,66800641758581733673123996),(1437,114363102470279),(1438,1540294300586934294),(1439,8929066404873044705419),(1440,111225898316026437949849648),(1441,1135039062525976672),(1442,37783396492986988576038937),(1443,3394610782213591580694),(1444,9187568543526937108682),(1445,14564319433),(1446,1121530463204868153),(1447,76473708761179823164465352),(1448,3800443660383168364623),(1449,9335151512112900833489),(1450,8892375600151817486536),(1451,76473745654669620723523789),(1452,76473745654662473696542925),(1453,8117553800061434560712),(1454,104580237416055585389371421),(1455,1121520016837714127),(1456,205060126621702),(1457,981899081869262986),(1458,136351656902713),(1459,199023081128034),(1460,12765561280206010277917),(1461,10671595544),(1462,1842004685268148230),(1463,1824007878944710662),(1464,102816485294234),(1465,1085468127255675049),(1466,29319808829438024038457370),(1467,1049465718582927530),(1468,1139540462862295197),(1469,1085495617328111782),(1470,132502896615594),(1471,120407194804371),(1472,1085495618804785327),(1473,1035927981598785670),(1474,109413152407687),(1475,120960977551507),(1476,120411087610010),(1477,9150684065326947549362),(1478,16913399937),(1479,1080950780377014302),(1480,1049465169229701254),(1481,1040428282691272873),(1482,1139543210836074669),(1483,10551947471814895312910),(1484,1040448076048335047),(1485,11745443879),(1486,1139531116342476954),(1487,1085481323207401670),(1488,35063091988392191936053318),(1489,1842000838051323944),(1490,8264857502583775559738),(1491,15975159617400802197518),(1492,8265082710607321956496),(1493,1135011021960126620),(1494,98416425255046),(1495,120410416431258),(1496,14020102025498824507437),(1497,4243165518151660650518),(1498,76170591596771825752195126),(1499,27717009467),(1500,13651113095329869160503),(1501,1878064824006098994),(1502,4722645732437975711782),(1503,837766299459616903),(1505,3800470672634278133798),(1506,65288783458239153595138196),(1507,116009148301459),(1508,120410684514451),(1509,1139531115805270173),(1510,100065759912075),(1511,13892198475),(1512,133055739748498),(1513,128107064975561),(1514,138554640031945),(1516,74960116115567355374223382),(1517,9335092956520846581959),(1518,128108541304966),(1519,126458401448070),(1520,1121528814205796553),(1521,34155069304962981151588369),(1522,1504258905759932430),(1523,38688983890914605919617038),(1524,1135026959375073342),(1525,1540279456575709215),(1526,131957301805227),(1527,100954161410918088182415374),(1528,113257281757265),(1529,13577731441903123890273),(1530,113260301246479),(1531,36574249231379233228972058),(1532,102816149790893),(1533,1630356947285434410),(1534,132502896558225),(1535,8855364983771751915550),(1536,842272098110234792),(1537,1892466),(1538,102815008759955),(1539,1085495068646342832),(1540,16308101191),(1541,16107184225),(1542,116562394013842),(1546,103366039781434),(1547,139104328556725),(1548,101716571013289),(1549,12483739711),(1550,842274847224881318),(1551,76473487157030168680571050),(1552,1135039612752101545),(1553,1504252308690165830),(1554,73146911988722732079726738),(1555,1139547611231781052),(1556,927841585709244470),(1557,1035927977571672118),(1558,3579082729849386164246),(1559,1139544862250991788),(1560,1139513522210095274),(1561,9150684072473773129906),(1562,12618117945200270843926),(1563,127005405601927),(1564,96768768532615),(1565,132503232192687),(1566,1139540462124204220),(1567,12416573609),(1568,130304208887976),(1569,3246996296128092782662),(1570,1121528814205984944),(1571,1139547610761617589),(1572,1085491220020134100),(1573,1139547610761887925),(1574,626472622208528145703354466485),(1575,8486322008206566809616),(1576,8965964399368870363290),(1577,1630362445313171503),(1578,9298140884736309698590),(1579,1035941174596657182),(1580,139104060145757),(1581,8965959888621007880326),(1582,12322888965331215573009),(1583,1116992773347287094),(1584,16644243545),(1585,8855473083357954695207),(1586,2039862),(1587,4243219567945466994767),(1588,1117024664621293736),(1589,7305734908138730094727),(1590,123155503849561),(1591,34760454700612563551961138),(1592,1080981022584717456),(1593,927825092632322126),(1595,16643792985),(1596,12281716825),(1597,15637799081),(1598,119860660609162),(1599,1135044011469701289),(1600,100615985512595),(1601,12765583798204147130397),(1603,102815008735366),(1604,6936818041062713122950),(1605,8855364996965891448886),(1606,7600878300365559554063),(1607,1139545409590984885),(1608,1121528814205788361),(1609,23575750664013640577925126),(1610,14832722075),(1611,8892375602350840471697),(1612,34760196392146837256249370),(1613,120410617364555),(1614,120406858768467),(1615,1612351895497400358),(1616,76169927396920719559073873),(1617,7600761199081552486428),(1618,100065758928919),(1619,100616522424474),(1620,11812593703),(1621,74962293182675219765354664),(1622,23690477630),(1623,114363102224523),(1624,4612194968620151210001),(1625,1135033563760001095),(1626,15100796956),(1627,103371644061172647422713878),(1628,4722884453456608215082),(1629,1035947774955307142),(1630,1035941725225443462),(1631,7674777880403098460299),(1632,1499256),(1633,96768768565387),(1634,13577366654731688927280),(1635,837770147750035591),(1636,1139513522210095258),(1637,12322934004626023915534),(1638,846779546028318867),(1639,8486430115490425069607),(1640,1008926177123631179),(1641,1085494517682217105),(1642,9150566911255912357917),(1643,102266326564903),(1644,1819518574713471015),(1645,134705208270977),(1646,129666223386726824151810070),(1647,86446682316374402262327318),(1648,4722803382066447106074),(1649,1837537373954220104),(1650,4722884429816101527578),(1651,233653469462570),(1652,100617126535303),(1653,120410483581067),(1654,2596455474971368998528150712025150),(1655,10671538203),(1656,123709756661965),(1657,1751930493697449994),(1658,23287824446),(1659,1013430876934668495),(1660,8486322025257252413594),(1661,9187577559522083152025),(1664,13872496542763753201720),(1665,891425031574052344718489354278),(1666,1085489020795486384),(1667,9335174032310597722319),(1668,1823983689688825871),(1669,1139544311153205436),(1670,1085495068646301872),(1671,1085497266528444561),(1672,12322934004627232382990),(1673,1139547610761887961),(1674,824242854582894726),(1675,114363102445643),(1676,9335174029558261653676),(1677,9335174018565091729611),(1678,1010267275345448851108805279782),(1679,1013430876397731993),(1680,11812552750),(1681,1085495617529675945),(1682,69521278385652797152002251),(1683,1630417428209827882),(1684,792726998207307791),(1685,9298001285247925452954),(1686,11812519982),(1687,3288653839),(1688,576514083919568918),(1689,5756032695184325312527),(1690,1116971878935371792),(1691,235851150311446),(1692,1121528812259319953),(1693,9187564039927309738191),(1694,100617059377297),(1695,113259361722383),(1696,200662080110598),(1697,35063091929821754662772762),(1698,596758433823993266230007300240),(1699,981884780364947479),(1700,225330477396380492665574211590),(1701,1540287702913114134),(1702,1013430327178821832),(1703,134702188298408),(1704,8486322025807343845510),(1705,10551893428619366809617),(1706,1135039612819316912),(1707,103912170799132),(1708,1292577078822617102),(1709,66498705451566761984024716),(1710,38689869415704284327288854),(1711,98967926169768),(1712,13208386727914703872047),(1713,28110587807869520008265734),(1714,9335142502161846821044),(1715,19261292606),(1716,1035911484024823897),(1717,1134990677303369817),(1718,25569525822),(1719,990912328437588107),(1720,842273747041992855),(1722,76473487305652255052947602),(1723,9334894772295631700122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93c1fc851d1031 0x2d0440e416187a2 0x22cc3a7816107fa 0x20843a0894108de) (w 0x206c29486030af6 0xf443d9823306fa 0x7740f583cf0c12 0x744c180d71872)) (q (w 0x21432981b50462 0x181c40f80a9102a 0x28c40189331136 0xabe1fc8b2e82c3) (w 0x1cf440e88170eee 0x1f242bd89430ea6 0x14a41be846f1032 0x199c4108033061a))) (q (q (w 0x182430188c51036 0x205444d87db0ca6 0x30040ee88230152 0x21405188031266) (w 0x28c4018d77103e 0x1ecc0188933010a 0x245d6809b01a2 0x28c401860702c2)) (q (w 0x7c447b40319136 0x24cc05188030062 0xacc07940319136 0x226c0428607103e) (w 0x28c40181f10462 0xacc118409b9266 0x205c32a87c881a3 0x3e409d81270602)))) (q (q (q (w 0xbdc0da80091046 0x34415c815105fe 0x207c3018821010a 0x24cc018809b0c0e) (w 0x34644d80a31006 0x230446684251369 0x2f0c19b894f079a 0xcc333881906fa)) (q (w 0xae40cd81b50012 0x7740f588990a52 0x181c410881f01a2 0x182440d809b0c06) (w 0x21405488150062 0x24cc05188030ca6 0xab401140319136 0x8e018889b0c12))) (q (q (w 0x2052018c8db0d89 0x175c018408582ca 0x32ec0424031986a 0x32d204dc8171036) (w 0x26a054c819098e 0x30fc60040d18c02 0x27409882ff0eea 0x28c40180d91206)) (q (w 0x2f4c2fd40f38046 0x208a0a8c8c10cf2 0xf3431d83f711d2 0x11742bd83370b82) (w 0x1c6437a894111de 0x11ac28c8c2d0e2e 0x207c0a88819031a 0x55c25a87b30ca6))))) (q (q (q (q (w 0xdea0a8c5ff0602 0xfdc5c5822f0a8e 0x63463d802d047e 0x2e7426e8d7709c2) (w 0x30cc40f86771046 0x20845b2848b08de 0xc040b1872902a2 0x55c1be81dd03d6)) (q (w 0x12cc17f82f9096a 0x1c05889b51196 0x240c04f809d0262 0x200c06c80cf0f66) (w 0xb607980230146 0x230c24c8c7d0049 0x1bdc4118819121e 0x30d401884191aba))) (q (q (w 0x12d440b8653103e 0x17f45b28c3308de 0x55c3e487b31042 0x346068881e804b) (w 0x342012c0250bfe 0x3462ff8007000a 0x253c079cc091029 0x1dc437a845d066e)) (q (w 0x194c61985d50c36 0x123452641519042 0x285c323832f0666 0x357411788190482) (w 0x35dc3e485d50366 0x26c41188ad12c2 0x54440f80310832 0x3444108b6508de)))) (q (q (q (w 0x1fcc00380050ca6 0x4c448188170f66 0x9405188030046 0x2a2012c007000a) (w 0x9417c40318976 0x27404f80cf005a 0x28c401813101b2 0x2852012c0b10046)) (q (w 0x2d1a016c165168a 0x300204dc3851812 0x54440e826b0482 0x20845b2846f12c6) (w 0x2a62ff89c51872 0x26c20786051036 0x2c4018802d103e 0x205c05188030fe6))) (q (q (w 0x253c40a80d30f66 0x8c0128009003a 0x2c4054402d9206 0x253c40a80d30f66) (w 0x8c0128009003a 0x206c05188031206 0x26c20780a98c0a 0x253c40a88170162)) (q (w 0x26e0128009003a 0x1c2446a8c351425 0x10640b284991036 0x1ecc058809b103e) (w 0x253c40a838501a6 0x8c0128009003a 0xc3c6ba409b902e 0x152463d81991aee)))))) (q (q (q (q (q (w 0x14bc0b2881b0f06 0x28c4018903103e 0x206c207805c81a3 0x12d406886050152) (w 0x205401688230136 0x2400d801d129e 0x94011816f102e 0x270c3c18198805b)) (q (w 0x26e0f882ff04d6 0xb459f80a31006 0x28c401816f1206 0x27644ad402d8046) (w 0xa1c0ac84a109ce 0x664127830d05f2 0x2a61d580a31006 0xbe458d857f1159))) (q (q (w 0x6541208273103a 0x1e0c61c82330152 0x200c0b78b3f0012 0x1e7448180230146) (w 0x2cfc00480d3031a 0x240c051880302de 0x10aa068c8190046 0xf344ad83930666)) (q (w 0x291461c80d100fe 0x2c4329881908d6 0x2406987b3003a 0x200c0b7802d167e) (w 0x8c01289030146 0x285c1398d2a81a3 0x93c4c78443032a 0x2c3c1fc8521119a)))) (q (q (q (w 0x5dc0be83b71306 0x2cfc0048c390f06 0x8c051880302de 0x2cfc0688ae91206) (w 0x8c0b78903004a 0x3460518803005a 0x14844668423131d 0x58605188030046)) (q (w 0x1c7c4fd840f023d 0x90437a893f103a 0x147405487170e3a 0x58440c818d08d6) (w 0x30e41e8807f0466 0xedc4c18baf0f06 0x5bc48187f30ca6 0x3440518803005a))) (q (q (w 0x9400480d30f66 0x90c40e40a98046 0x14741f083df0f3a 0x1c7c37a8c390e2e) (w 0x240c3f9865308d6 0x58601180d30f66 0x152c5948a1b095d 0x1bd423787710c3a)) (q (w 0x17fc22f882116ca 0x3144302830f063e 0x194c12086510332 0x1ecc05188031206) (w 0x22ac2be89d2850f 0x194c4fd85a91046 0x1bd4079845e855b 0x20741f182ad0e9e))))) (q (q (q (q (w 0x1e0c61c8233050e 0x34c24889030162 0x5f43ce80d10846 0x256c20781611032) (w 0x2a440a802d02de 0x28c40180250012 0x240c068809b0046 0x8c051880302de)) (q (w 0x205a04dc607005b 0x36c00481650e1a 0x28c401802d004a 0x20540af881f0046) (w 0x36c4bd802d0136 0x35c204dc023005a 0x12c051880311fe 0xb406d80090136))) (q (q (w 0x14fa012c0250046 0x205a016c5cb053a 0x8c051880311f6 0x5c4011409b804a) (w 0xd7412640a9804a 0x30d403c8c43017a 0x41426284c108de 0x1f243d98109029a)) (q (w 0x1b7440c817702f6 0x235438b8499093e 0x1ba43728683121e 0x8c1df86ef0dce) (w 0x127a03cc09b0832 0x1a1448780ab0212 0x2fc61a86ff0dee 0x183420c87f316ca)))) (q (q (q (w 0x28ec40d86090f66 0x5dc0bd84610f92 0xf5c1f088190a4a 0x26c011807907a2) (w 0x2ae1c2809a80f3 0x3465f288e515c1 0x172203cc0ab00f1 0x25c42ec86b50536)) (q (w 0x194c05189650cde 0x219444e8339070e 0x1c5c38d86f50eb6 0x41405e8a250a32) (w 0x1f246ae8c99097a 0x5d440c87b318da 0x8c329817d02f2 0x206a055c09b0832))) (q (q (w 0xedc042c09b010a 0x4160dc8c8681e7 0x8c0518c871005 0x267c2bc4109804a) (w 0x1c2c03989b90062 0x48c1788b050f92 0x28c401817101f2 0x16fc24880250046)) (q (w 0x4240ee809b0832 0x3cc0828231070a 0x1e7403c8d3f0fda 0x28c40183b70156) (w 0x1e604d80250046 0x2ae480834f129d 0x182a079c46916e9 0x23fc05585bf10d2))))))) (q (q (q (q (q (q (w 0x9404d849102e2 0x183405188030046 0xf445478760820b 0x27bc29285c5103a) (w 0x16fc3238ab70baa 0x298415c41098c1a 0x1d3c15d82ef0e46 0x215c2d388a30f1e)) (q (w 0x13f452341618a9a 0x4242be8161103a 0x12443298c7d0a52 0x206c306809b0832) (w 0x5f409a89030c12 0x5ec3d9846f004a 0x28c40181050152 0x4260118079102a))) (q (q (w 0x208c2eb80311225 0x5ec3d9846f0212 0x182440d80a901f2 0x240c04d80230ca6) (w 0x1e603c8815020a 0x3e409180f30f91 0x94051880302e2 0x1e440c80230136)) (q (w 0x1ca03cc09b0832 0x1ce04d8491076e 0x48c3e488ff0b7e 0x41601180a31006) (w 0x1fcc5d982a11409 0xf2c301833706fa 0x206c48583d1079a 0x1c5c08288150156)))) (q (q (q (w 0x126c3858705110a 0x23fc09187c9097a 0x28c401865301f2 0x106424880250046) (w 0x5c4082c8190136 0x1e441080250046 0x22144ba802c8213 0xcdc22f86fb0dee)) (q (w 0x1064248894f0a52 0x200c01289010136 0x1fcc05f80230146 0x2140bd87b30c06) (w 0x42401186011036 0x208a016c0791042 0x248a03cc64b0062 0xd9430e4085805a))) (q (q (w 0x1bac3b880ed00b6 0x1bfc37d86f50d0a 0x194c19f805d08ba 0x206a076c46f0136) (w 0x2fc07681098c0a 0x5f43ce87f316ca 0x2084011817b0f66 0xc843e440ed8c0e)) (q (w 0x28c40180f90246 0x11a41c280a90046 0x21441080ed1032 0x216016881f0136) (w 0x17541e8855310d9 0xe0c61983cb11a2 0xc84207837d0716 0x29f2076c46901e6))))) (q (q (q (q (w 0x103c214844300f2 0x2d9423780bf02a2 0x3b440c817b0f66 0xbc417985ff1042) (w 0x3e44a7801f0462 0xb440f81350262 0x1fcc09187c90016 0x205448180ab1036)) (q (w 0x26c24888ff010a 0x28c4018023004a 0x5c4016881f0c0e 0x16a012c0250046) (w 0x1e74375875707ba 0x141c074805d0e16 0x206c4a78815005b 0x26c2488895003e))) (q (q (w 0x4d407c8025096a 0x2a409187c911fe 0x17605188030046 0x9425a802d0135) (w 0x48c3e488ff01f2 0x28c40180230152 0xbc461e84fa805b 0x8c411785210da2)) (q (w 0x124440a8c7d0796 0x325409181350136 0x200c3038903004a 0x17405480230146) (w 0x174016810880bb 0x9425a8072805b 0x2a409187c911fe 0xb401180a31006)))) (q (q (q (w 0x4145fb882080bb 0x9425a809b1032 0x2a4016881f01f2 0x2fc632882080e7) (w 0xcdc44e845f08de 0x14840bd87b3079a 0x235402e881500e6 0x207c20c849b0e12)) (q (w 0x12d405480f9005a 0x8e011809b004a 0x2a9a012c41912bd 0x2372016c4050802) (w 0x4046ab405d84ba 0x106424f4073822a 0x2163298be280f3 0x1fb204dc8a90f65))) (q (q (w 0x1c1c24f40a98482 0x3a62948a848157 0x118432986010d65 0x221442f40ed890e) (w 0x2cf429486fb1116 0x2ca440b854b122e 0x2ec07683cb09fe 0x16640c181770fd6)) (q (w 0x1ecc23e84611246 0x24544dd83ff090e 0x2e32076c8bb171a 0xf2c45d8915164a) (w 0x22ec48a89bb07fe 0x14a439940f3971a 0x16d420c884d0a96 0x27f41d8881714be)))))) (q (q (q (q (q (w 0xffc24184611246 0x22ec5c689151376 0x10640a9410581e6 0x8c4255819b102e) (w 0x92400380430856 0x1594106807d009e 0x1042dc83b50a96 0x118449185bf0b6a)) (q (w 0x24544dd83ff08fa 0x205a020c8bb171a 0x1042be8a9f1692 0x248c2df884d1966) (w 0x3cc40a80ed08c2 0x180445d8915020a 0x35042c44041922a 0x15ec0ff8037009f))) (q (q (w 0x1bf44e78abd0aea 0x107439587250dda 0x152c39985390e4e 0x166449185290b6a) (w 0xdf440a839708c2 0xea452f8cb3109a 0x2e344dd83ff0082 0x10607988bb122a)) (q (w 0xdf41c28a4b1029 0x3b605f8c6480fb 0x121c3d98461167a 0x3ce45d89151246) (w 0x1bdc487807d0931 0x1064020803101e6 0x1f645d89151246 0x152c2ad8b111035)))) (q (q (q (w 0xf2c1e68b29066e 0x60c3ce8d53102a 0x1a4c4428a710f92 0x2ec59e86ff0df6) (w 0x248c329807d0fb6 0xffc24387b308c2 0x22ec5c689151376 0x3ce1ff89dc80fb)) (q (w 0x1843f68d0f0f39 0x297c18f86bb00de 0x205c1ff80f3102a 0x26ec24387b300fa) (w 0x22ec5c68461122a 0x248c2df88530ca6 0x120c03e88170cf2 0x3ce45d89151376))) (q (q (w 0x2412082cbc90855 0x66c0da87f3017e 0x4dc099898b0012 0x200c18584ab01f2) (w 0x189459441519542 0x1fb4082815102a7 0x1ecc23e85bf1a7e 0x5dc3e4817d090e)) (q (w 0x205c33c80f30fb6 0x26ec1ff848300fa 0x24545c689230082 0x2ab439340419176) (w 0x1045a4837d0752 0x248c2df881b0a52 0x26ec1ff807d102e 0x205445d8b8d122a))))) (q (q (q (q (w 0x205c58789150c02 0x248c2df89bb00fa 0x286a020c8bb122a 0x2e3402089ef07f2) (w 0x2ec5d9407d9176 0x1f6c1e687b3066e 0xfe4491817d030a 0x158c33c8817096a)) (q (w 0x22ec4f7891500fa 0x2c62079c041171a 0x13b43ed818705a2 0x2ecc1d38335089a) (w 0x12d433c8817066e 0x1f42b183cb06fa 0x248c4f7860107f2 0x2e3448a80411176))) (q (q (w 0x5ec07687b282a3 0x12d419b8bb302a2 0xf2c33c837d102e 0xfe4020892313de) (w 0x245403e85631176 0xdf407983cd171a 0x2e3445d83f90796 0x3b60bd87da80fb)) (q (w 0x22ec05f80cb0f66 0x5c596837a81e7 0x319c40b4151837a 0x286c2a585630cf2) (w 0x206c25a807d102a 0x22ec49185250c02 0x58648a8b8d0082 0x235422f80f318c9)))) (q (q (q (w 0x1a4c0b441658dd2 0x2aa422f41bd8dde 0x1afc37586fd077a 0x246c36d420d8d7a) (w 0x12b41be80f9077a 0x283c2e542878952 0x2a8420786031006 0xdf433c896b0fb6)) (q (w 0xf041de881700c2 0x1c9437689751846 0xcfc29485390e56 0x248c2a5855b1036) (w 0xf4403e8815122a 0x101c3ce840307fe 0xa6e45d8b8d02c2 0xef43ed837d1541))) (q (q (w 0x1a4c37588031aa6 0x83437f86fb1142 0x180c3f980f308be 0x103c221862d0576) (w 0x248c329867912d6 0x1f440a8041122a 0x194420183ff07a2 0x2e340b084070f3a)) (q (w 0x308a020c29b1176 0x10440b841902ca 0x1f440a89151246 0x206a020c16107a2) (w 0x10419f80f38c02 0x10603e8815122a 0x194c0308d591aa5 0x204022805480fb)))))))) (q (q (q (q (q (q (q (w 0x90c04041618796 0xa6e105819882cb 0x1fca14ecc0b1031 0xa8640d881f0d72) (w 0x2e5412442ad8fda 0x311c4c38648856b 0x2ae41e642d18082 0xfe44f788c30643)) (q (w 0xcae0208919123e 0x26e440f8ab31035 0x32fc3ed8a550e16 0x31f45c1837d0c0e) (w 0x246448f83f90796 0x174c40f435d902e 0xdb6207841906cb 0x207c4fb86070fe5))) (q (q (w 0x14e40bd85290fb6 0x116423786130f66 0x1c24349888511aa 0x1f245b4870f0e16) (w 0x13cc25a88211036 0xf341a48337102e 0x1044f788c309ba 0xe1e48c891f07f2)) (q (w 0xbac0f1835d0fd9 0xbae40b810b0cfa 0x6a422e86130a79 0xe2c1c188d1019a) (w 0x1bfc387872d093a 0x42c30387f305d6 0x208440d87c9103e 0xdb4128841906aa)))) (q (q (q (w 0x12d41c388170a56 0xd241a5833709e6 0x27bc46184dd079a 0x246448f83f90082) (w 0x23fc511814085d7 0x247c1fc82fb0142 0x13cc17588031232 0xd2c322863f0afa)) (q (w 0x230c26e832b079a 0x247c1fc804113de 0x32bc63e432b9232 0x27bc26e88c30656) (w 0x10448f891907f2 0xd766578b628657 0x10427584ef119a 0xa3c0cc4387876e))) (q (q (w 0x264c2f7862d03a2 0xe5e10285b30b62 0xe5c1ae83a70795 0xeae0208387053a) (w 0x16d41d8c61f15d9 0x14941ae829d0b16 0xe5c02043b58082 0x18b42f788cc872f)) (q (w 0x92c1278c7b03a2 0xeac1da8397053a 0xcac1db8041040a 0xe5e466829c840b) (w 0xfb41cb84eb1629 0xedc020829d07e6 0x1042f788a6876b 0xf5e0018cbc8783))))) (q (q (q (q (w 0x159416843dd83ee 0x7d21ffc5b705a3 0x22dc33343d787ae 0xf5c49c8395089b) (w 0x18041f783c107ba 0xcac1da82051326 0x32bc2c58b62876b 0x106445543c18b72)) (q (w 0x302c020862f0917 0x1494277835c8983 0x8141da83c1053a 0x2f6c1e642058082) (w 0xa3c14d8c3c876b 0x1b442d9862d03a2 0x42c4a6429b8082 0x78c3f987c904ba))) (q (q (w 0x1064294822d0fda 0x205c30185ff103e 0xf060208ab51036 0x17640f805d0fe5) (w 0xffc40183c10c8d 0x180410280410bde 0xfbc19a85ef0536 0xf0619583f50082)) (q (w 0x1fcc3d984bd0a2d 0xffe18a88190f92 0xb543f682a11006 0xaec14581991832) (w 0x17fc3168603103e 0x18341e0858d0b5a 0x205c1e88599040a 0xfbc19a86010bde)))) (q (q (q (w 0xfe4020832b07ea 0x200c4f589488783 0x183430185ff0542 0x16b461e44e78576) (w 0x139c69044ed8c5a 0xf0427684fb8b32 0x18042f782050536 0xcac1fa83ef066a)) (q (w 0x7442dd429b8082 0x158c54641d18aca 0x16e44ef85bb0b16 0x2e5414581988783) (w 0x16bc31544ed8082 0x2cb411844fd8782 0x163412483cd0c06 0x81427684fd0b6a))) (q (q (w 0xa6c0e880410782 0x6943f944fd8656 0x1c43a186b1043e 0x206c12087ed03c6) (w 0x19044a488030332 0x18b430186010be2 0x194c2be858d0b5e 0x13fe02085ff0466)) (q (w 0x26f428bcb950331 0xe9c2e0c0410c9a 0xf2c2b28a89072a 0x13fc6488a5f0b6a) (w 0x10414d83c109fa 0xf2a14dc2050656 0x18fc10a8051008a 0x230c1b5862d0bf6)))))) (q (q (q (q (q (w 0x149427984ef079a 0x180c60f40518bfe 0xa74102824b00a2 0x10419585ff0536) (w 0x8563018b8280a3 0xf34461834b0c02 0xa74292820500a2 0x146020832b0536)) (q (w 0x200c5dc8aab16d1 0x17ec2ea89490fe6 0x230c2b4862d0c06 0x1440cc88170f92) (w 0x130427984b5040a 0x10419585ff103e 0x14614d829d0a4a 0x18b43008bd30ad5))) (q (q (w 0xcac02881950be2 0x2eca028c29b0082 0x2fc19b881f1646 0x7643d9837b0bfe) (w 0x12d419582d503ae 0x104461881700a2 0x75e14d829d0a4a 0x17fc40f8b5d1829)) (q (w 0x13cc3e48c0b0c5e 0x1afc3788041053a 0x8b43f681a5054e 0x81419586531036) (w 0xa7429280510576 0x2fc30087f30536 0xa0c14582d30f66 0x1fcc0eb8199049e)))) (q (q (q (w 0x75e14d80510656 0x75c16582cf0331 0xcaa0ebc0510656 0x122c49141d98c06) (w 0x404345890f0936 0xb5c0bd87db14ba 0x205c3e481d90fe6 0x12d4605832b0c5e)) (q (w 0xa74020852509e6 0x64c0cb80510536 0x2ac52e405183ae 0x2a8c19540ab8202) (w 0xfb41cb804109d6 0xa6c14e83b700a2 0x75e0ca824e80a3 0x149467883f31629))) (q (q (w 0x10414e81d989ba 0x1db2102c32b00a2 0x172c2bb827d1746 0x1ef429485c51626) (w 0x273c4ba88d508b6 0x1fb40b3868b0d1a 0x2a8411687db0f5e 0x104317865305e2)) (q (w 0x30fc156424f81f2 0x93a14dc2bb1006 0x1044d58b07081e 0x129c0568450849f) (w 0x10944c842ad8276 0x8bc1568b9d12d2 0xa6c37c887f049e 0x6640e082d5039a))))) (q (q (q (q (w 0x16b42d8862d0516 0x16642ff86030c1a 0x192c21886011036 0xcc4553857d05b2) (w 0x27c419585ef0666 0x7360208051040a 0x93e2b281d10c59 0xab63ed87af02d5)) (q (w 0x14410289f10319 0x2c641e642cb8082 0x66414883170596 0xb640e6824f09da) (w 0x180419885ef0c96 0x73602082050656 0x336c165c2d30c59 0x6640e88bc4859f))) (q (q (w 0x62a16bc5bb059e 0x26404f82d7020a 0x158c4c984ad0856 0xe3419a8c910b1a) (w 0x27c40e685ff15be 0x814020832b00a2 0x13fc15d805c8133 0x4cc40189850fb6)) (q (w 0x2202ec0f9136a 0x264253805d13b2 0xcd464885630b76 0x2b7c4c9838d0722) (w 0xcac2ff8603039a 0x13202ec051040a 0x1361c88a23195e 0x14402e885d11d1)))) (q (q (q (w 0x1dd44c540998082 0x9240268099094a 0x93c316819902a2 0x163431f85bb00ae) (w 0x13a464883f50ac6 0x81402e88e909ca 0xcac02886030c02 0x120c14e404d8082)) (q (w 0x356c25640519232 0x2d2c02640578252 0x26632982ac80bb 0x4a648f81d109d9) (w 0x200c1ee89cd1a41 0x62e07c837d131e 0x62c3ed87af02cd 0x194c30183cd0b62))) (q (q (w 0xc0433a858d0afa 0x12045ce80f90c96 0x104474843f0c02 0x1741c68335088e) (w 0x5a43ed418b809a 0x15d42948922839b 0x206c0c5868b139e 0x19d42be837d0c02)) (q (w 0x13402e838d066a 0xfe41e6418b8082 0x62e0c5891f03a3 0x243f6801f1315) (w 0x21244c78803139a 0x247c2428155030e 0xc0433a857d087e 0x3e402084470c96))))))) (q (q (q (q (q (q (w 0x7dc4e68a0c840b 0x1eca156c98f1006 0xab43ed82d791b2 0x12043008bdf003e) (w 0x3e40c58337040a 0x15f42c68b9d0602 0x111c33a843f0c96 0x13423088e9066a)) (q (w 0xe341be804100ba 0x26ec14e418b8722 0x1341c6818b1232 0x8162ff8ade8317) (w 0x246414e84dd08fa 0xab60c58041009a 0x2e1c21f8b0d0855 0x17402688e91356))) (q (q (w 0xcae156818b0082 0xcac1a5ca47123d 0x2d820c5c18b055a 0x2c4c08b8119002a) (w 0x252c1748b3d113a 0x1d0c39e867d11aa 0x18bc401807103c6 0x207c29484190082)) (q (w 0x1041ff81179036 0x207c1e8804d08c2 0x466180818b102e 0x16c408c844d0fd9) (w 0x180c32586750afa 0xfbc240885b0c1a 0x18044c984470862 0x1341a58a470796)))) (q (q (q (w 0x4661a585ff0082 0x11f41e583b7072d 0x46448c804d053a 0x14ec10e807a8233) (w 0x2d400a811b029a 0x166c0f181e50176 0x227424f84990b3e 0x1bc42ba857b167a)) (q (w 0x1a0c44289b90dfa 0x10643b287610ec6 0x26842e2407b8a52 0x207c20c852900f6) (w 0x26ec3d983a914a6 0xa7440e8213090e 0x1e741be84610082 0x464501818b102e))) (q (q (w 0x193a03dc05d009a 0x16d43148565056a 0x1041f7858b0782 0x191a05ac18b009a) (w 0xe5454480410b62 0x2d419a84470316 0x13408c805d1406 0x15f42ff8116829b)) (q (w 0x6642b2814d0b6e 0xc0418a83170632 0x205c230804102b2 0xc02380450c1a) (w 0x1124218818b072a 0x280c10b80b5066a 0x634026811900ba 0x1ec05a84811376))))) (q (q (q (q (w 0x13408c8a031036 0x2a2a022c21700ba 0x247c48c8b4f07f2 0x174020804500f7) (w 0x33ba022c1190316 0xcdc5ef8911003a 0x15d205ac461079a 0x26e419b85390b36)) (q (w 0x116c37d894f110a 0x14a405a87db0176 0xea4529881f0832 0x2d7c4dd87b31512) (w 0x10414e881d090e 0x62c40b837d08c2 0x13408c8a031036 0x2d641ca40b580ba))) (q (q (w 0x280c0c580411512 0x2d402e804d0232 0xc0258214822f 0x2d408b83ef072a) (w 0x1143f681190316 0x62c02e804100f6 0x180448f40458232 0x1f6a05ac04500f7)) (q (w 0x45e0858115196a 0x10432586091611 0x106408b8910829b 0x300c2df814d1006) (w 0x1241fc83cd066e 0x246440b80070096 0x111c222847d072a 0x62c02684610666)))) (q (q (q (w 0x2d4022811906fa 0x246453980408093 0x56411e873a82b3 0xea42dc85b50abe) (w 0x12341fc84851406 0x17402680411232 0x12405a80450232 0x205a022c0450c02)) (q (w 0x10407c8101118e 0x13619b888a8093 0x1f6c3d9804911b2 0x118423e89bb0f92) (w 0x6140c1817d0a4a 0xccc246405d808a 0x279459340b5865e 0x5661b4888a8233))) (q (q (w 0x5943f6418b866a 0x12a402a837d139a 0xb5a0b2c57d071e 0x200c3e683cd066e) (w 0x111c21f864b061e 0x16340cc818b0662 0x1f6c66980b50232 0x1184020805d1232)) (q (w 0x6140c1817d0a4a 0x654017405d808a 0x200c18d813f02ca 0x1140c2818302fa) (w 0x192c18086750b1a 0xe545ce80f9088e 0xccc02e8a4b1512 0x104292843f0662)))))) (q (q (q (q (q (w 0x91c0b040b59232 0xc3c00481990052 0x16341ca80b5136a 0x10fc33a8a890c96) (w 0x60c1988333088e 0x24640208a4b008a 0x1232014c05d0a4a 0x614292802902b2)) (q (w 0x294c4974029808a 0x292c67883a9102e 0x1a3446a845b0082 0x1f240248653119e) (w 0x120c23e83350306 0x1f6c0c287b30176 0xa4230804502fa 0x90c11540298a4a))) (q (q (w 0x5943f6802f002e 0x15f425680f9139a 0x10fc0268458802f 0x3492017c461081e) (w 0x1cf446a802f002e 0xf2c1ee837d0aea 0x200c2c5857d0902 0x14a418b830115ea)) (q (w 0x180440d85ff103e 0x16340cc8cdb0c96 0xa7469c80410b82 0x5e014891f008a) (w 0x240b080190799 0xf042288a89084a 0x18b42b185af066a 0xc5c1488601002e)))) (q (q (q (w 0x66466d864b0252 0x34e42e0858d0b16 0x114014891f053a 0xfec14e40178082) (w 0x139a014c04507fa 0x90c31687ed07ae 0x18042dd86450c7e 0x13842b18c91166a)) (q (w 0xa4022804111d2 0xbe14e8599123e 0x16bc1d584e70c59 0x90c3f685990c8a) (w 0x9140cc8cdb0c02 0x104014802f0782 0x247c14e80451a72 0x2a241d383948093))) (q (q (w 0x324402ec3cb009b 0x5c01786010092 0xbe48f829d0052 0x1114020858b0315) (w 0xa740148017005e 0x12431285b48093 0xa448f829d005e 0x15f41758802805f)) (q (w 0x2d2c19083870c7e 0x5c01784dd1186 0x205a024c0410052 0x1f6c3018ca51766) (w 0x61425a80491246 0xf2c1be833702fa 0x5c01784dd079a 0x2ce402080450052))))) (q (q (q (q (w 0xc8432283870796 0x137402288c302fa 0xa400b802f09e6 0x130449140498082) (w 0x233c345890f0936 0x205c48c84b50ca6 0x5f43ed81010f66 0x1243e48817030a)) (q (w 0x5c01784dd09e6 0x5e01480450082 0x2052014c6f10a0d 0x2b4c37d402f802e) (w 0xcfc54f8ae10afa 0x78402740458a52 0x10f43af404983ce 0x1cf44a584931626))) (q (q (w 0x1184022404f8aea 0x205c491802f053a 0x2d645ad4045923e 0x107454c40b591d2) (w 0x116452b8069001e 0x23543bb889f043e 0x1c43a1873d0d62 0x247c306865303c6)) (q (w 0x14a416d829d0b32 0xbc40d833f103e 0x46655f818c80d3 0x2bac2748489053a) (w 0x104198832f002e 0x8cc48f80690fda 0x2f842be846106aa 0x1142ff80b5127a)))) (q (q (q (w 0xa7448f80170082 0x18a416840459036 0x1a614e891f0b6a 0x118440b8a9f1245) (w 0x1a52094c02f123e 0x15dc0e2873103be 0x26e429c853f14ae 0x23ec3d74159910a)) (q (w 0x56437d845d0162 0x118413b81190fda 0xcfc14e85990c1a 0x1be43018355005e) (w 0x17fc40f85290082 0x12c3864119923e 0x2524120815983ea 0x2bac32281190332))) (q (q (w 0x15f400b86030bfe 0xa742c584810b1a 0x466198891f0082 0x5862f3863f15d5) (w 0x4a405a81191279 0x11440180690afa 0x247c00b80411036 0x11648f8601053a)) (q (w 0x1d72034c5ff123d 0x2d632981a504ba 0x344a08cc0171a7d 0xa74020885b0b62) (w 0x205a0b2c045123e 0x206c40f80d181a2 0x1046228a53005a 0xf44017829d123e))))))))) (q (q (q (q (q (q (q (w 0x15f409480f28317 0x216c0b2891f0316 0x10fc4b5804508c2 0xa7400b8af10802) (w 0x732094c04510b6 0x20b4401418b8ca6 0x1a4c33e818b1542 0x175429485c50eca)) (q (w 0x191c20780f90602 0x2ea42548b07187a 0x17fc40f8409075e 0x34448f8041002e) (w 0xebc40f8c451036 0x59409484090bfe 0xa7448f8461002e 0xdbc42d83d1005e))) (q (q (w 0x2a7c07940d1808a 0x205c01784610afa 0x5c42d840112d6 0x2bc421f85ff103e) (w 0x19d448f829d008a 0xa74020804515e2 0x34606881190253 0x8f41208c4b0331)) (q (w 0x59614e891f0082 0xebc0b28b570b6d 0x3443f681290812 0xa74022885b06de) (w 0x11600b8041123e 0x3462e9852d1865 0x1fca094c5230089 0xa920c5c7b3017e)))) (q (q (q (w 0x1bfc36087f316ca 0x206c19f818b08ba 0x34412886050c0e 0x10fc22384610ca6) (w 0x11423e802f08fe 0x15240028350839b 0x157c2dd81cb029a 0x15e40cc881b03ba)) (q (w 0x15f42c6830f153e 0x45c4018ab70c96 0x26e4487849f01f2 0xcc423086fb0dee) (w 0xbc1c28129088e 0x73440f84190a5e 0xccc21f896b102e 0x11f40208017088a))) (q (q (w 0x18240c5414d808a 0x2b8440d847f167a 0x207c230802f029a 0x10fc4b58817039a) (w 0xccc0228017088a 0x80c0ff82e8829b 0x73626e8aea8397 0x243c55b84b50931)) (q (w 0x2a7c20c86f70afa 0x73440b838515c2 0x11423080411036 0x2b9a0f3c017102a) (w 0xa9c3f9421589de 0x62c59e86ff0d82 0x205c304819b16ca 0xdd41b481cd0a92))))) (q (q (q (q (w 0x79c19a84850a5e 0x5c0208653042a 0x11440f814d08c2 0x79e02289bb039b) (w 0x1040f384ef16b1 0x73602281cd0252 0x53402085311125 0x4a40e685bf1246)) (q (w 0x157c28b41e786ea 0x26f409481e71036 0x4a42da80410c9a 0x79e19f88e28253) (w 0x5c40a84610212 0x24f2115c1cd0fe6 0x181c11542778466 0x162c24287b30fda))) (q (q (w 0x1140e680410252 0x34fc0be8bf48457 0xab413b822a855b 0x53419a80170fda) (w 0x11402081290b16 0x262c4e489668457 0x1bfc36082a70336 0x1fcc5b2818b08b2)) (q (w 0x181440d8607067e 0xc3c18b840f030e 0x17ac4d6864b01a2 0x325c49e82410332) (w 0x121419a83750456 0x194c094858d0b16 0x2054020814d08c2 0x7342df8923002e)))) (q (q (q (w 0x2b6c1b64129808a 0x62c22e8b470dfe 0x194c30387f316ca 0x147c094414d902e) (w 0x17fc48c4129808a 0x2462115c129039b 0xab609482778c02 0x118400b831f1885)) (q (w 0x23435242b5870a 0x15ec17181ff001e 0x2a7c29f80350a0a 0x211c5f78529067e) (w 0x1bec4dc88850dd6 0x1bdc487849f12ea 0xb461c2841908b6 0xb442cf8a9f1035))) (q (q (w 0x118400b82ad056a 0x8ac40f8419042e 0x33bc53442b58252 0x2c405d87db01e6) (w 0x1184115881f056a 0x11448c84870f66 0x1fca079c3850252 0x79c51d822b8d3e)) (q (w 0x118400b82131a7e 0x11448c84870f66 0x206c07987ed070a 0x299a0f3c129055a) (w 0x1f243ed8bf50202 0x5c0f3818302fa 0x194c07987ed070a 0x114156881b067e)))))) (q (q (q (q (q (w 0x79e54d845881e7 0x14419a84ef1a35 0x10448c804508fa 0xcd427782050252) (w 0x114028891908fa 0x10409480f3102e 0x6143d94045805e 0x2cf437f869314e2)) (q (w 0x60c3e489230ca6 0xefa028c29d1232 0x2354375845b0822 0x1a3434783410672) (w 0x184329816b00fa 0x2074028879d07c6 0x1440658c6480a3 0x6143ce40519232))) (q (q (w 0x17fc497845e81e7 0x1a3446a8277063e 0x6143d980bb14e2 0x5c32981830f92) (w 0xc7a094c29d1232 0x5c08080850c02 0x4a43ce881d1232 0x1c4426b849a810b)) (q (w 0xdfc4b286cf021e 0xd0448786eb077e 0x1f4345868f08a6 0x2ec236846502d6) (w 0x2143e481810f66 0x302c020862f0ca6 0x20741f18051053a 0x146094879d00c2)))) (q (q (q (w 0xef4042c8e508bd 0x18043f9831f0196 0x12bc207837d0c06 0x205c48c8017095a) (w 0x144455852507a2 0xa74020862f1816 0x103c46b4129808a 0xc7c06582870db6)) (q (w 0x5c30186010fe6 0x14941e888171232 0x18bc60580511156 0x3e414e80450082) (w 0x194c11140518252 0x9741544129802e 0x1fb463587f30316 0x1ddc29e85a10252))) (q (q (w 0x1bbc37486b10d82 0x66c40d831f00ea 0x2440180210c02 0x4cc09c813702de) (w 0xdf40bd881d0ca6 0x17fc40f836706e6 0x1f6c0be83a50816 0x1374292801700a2)) (q (w 0x10448c8045053a 0x17fc638810480eb 0x5c02887db02fa 0x12b448c80450a4a) (w 0x10414e84dd00ea 0x1d40e68ade80eb 0x1374292817d18e2 0xa7402280170082))))) (q (q (q (q (w 0x29da03ac0510fb6 0x4a620c87570a52 0x117c37d86eb1845 0x1e741f1817b0316) (w 0x180418f8603103a 0x17fc40f8419002e 0xa7402887db02fa 0x14603a88171232)) (q (w 0x126203ac17b0315 0xcfc20c83bd0ede 0x816262824c839b 0x16d203ec0cb00f9) (w 0x187c3288c490c7e 0x62c0fc42238bde 0x117213bc7f316ca 0x14e439586fd18c2))) (q (q (w 0x1924142836d0a4e 0x1fb433f81990bd6 0x62c2a5856703f2 0x181c2da87f316ca) (w 0x230c4f2881b067e 0x207c52c86511892 0x247c020804502f6 0x7e602884191246)) (q (w 0x141c0ee80f919f1 0x1afc4dc86f10af2 0x30cc12882a50d7a 0xe142be84b50c7e) (w 0x25c4d680ac850f 0x17a42288c33012f 0x2d940c582871892 0x194c30286070fe6)))) (q (q (q (w 0x247c022817b02ee 0x342143c04100a2 0x13ac2f48451012e 0x1ea4375805a812f) (w 0x9dc15286130d7a 0x181c62f845516ca 0x194c298852b029a 0x312425a83850922)) (q (w 0x94448f8051008a 0x5f4084840f01a2 0x312431f82870fda 0x5ec04b833506aa) (w 0x11448f881f02ee 0x248c02081f90b16 0x3024028840f0832 0x25aa04bc419103e))) (q (q (w 0x13742548525074a 0x5c020891f102e 0x24c0b84109808a 0xa4418d80ad0262) (w 0x1144323864b0b1a 0x88c0bb86510a42 0x5ec20780970212 0x24e020804500a2)) (q (w 0x18bc04988ab0a49 0x25c02080450a22 0x82c59a8d448127 0x19342f7831b172a) (w 0x5c0208647137a 0x12b44c781251582 0x2b602080170952 0x18b20a6c119147d))))))) (q (q (q (q (q (q (w 0x1140208cdb051e 0x18040a6881a83f3 0x144120814d8fda 0x14a405a42778466) (w 0x207c30081e31036 0x82c32485d50fda 0x8cc13b8199047a 0x2aec3f983d1080a)) (q (w 0x200c05ac60317c2 0x23a42b181f90bfe 0x24c0208817015a 0x14420780970212) (w 0x1c0258c2484ef 0x12cc301895b050f 0x5c0fc82770272 0x2b447485630bfe))) (q (q (w 0x25c0848093102e 0x9de0208051081e 0x139c0b889c50fd9 0x5c25283930096) (w 0xa76301804109ca 0x1fb42d881510461 0xa6c0fb82a109f6 0x12cc09c81371006)) (q (w 0x18b430182bb053a 0x1634322863f0c02 0x23a42b185ff04ee 0x18340498817015a) (w 0x10420780970212 0x24e0288599008a 0x1fb42d881511315 0x139c27d86030536)))) (q (q (q (w 0x18fc0fb86010c5a 0x18342cc858d0c8a 0x247c02285630bfe 0x7e405a40978082) (w 0x23a42b185ff012e 0x10448f8051015a 0x12cc09c8803026e 0x8cc08c86ae812f)) (q (w 0x2f8455d83d1080a 0x23a4329880303c6 0x104028891f015a 0xa1a05ac09706fa) (w 0x2b425285ff0c06 0x9040cc4119923e 0xa8661d87ec84ef 0x7e408c80b51576))) (q (q (w 0x13941c988e90ac6 0x104028891f015a 0x18b205ac097002e 0x191431f8601053a) (w 0x23a42b18097016a 0x16640228041015a 0x10aa04bc91f00a2 0x1c48f85ff0662)) (q (w 0x5c020858b0726 0x664143829a815b 0x2a44316828b0c06 0x2b419a85ef0c02) (w 0x166400b84a70726 0x17fc2c5858d0c1a 0x2b6020891f008a 0x2a8432580830c59))))) (q (q (q (q (w 0x11419a88e90bde 0x20e0208bcb123e 0x2bac215842d178d 0xcc448f85ff002e) (w 0x1042c6858b0106 0x9746374083815a 0x14a43f98803067e 0x206c301881f15ea)) (q (w 0x156c4748b0d0332 0x20c2a585630aca 0x247c04980510b1a 0xec2041c0970082) (w 0x247c2b18aa711d2 0x82c2db40ad8082 0x8cc0b2814c816b 0x16d42db83d115e2))) (q (q (w 0x10432385ef00a2 0x2b430187f3123e 0x20e48f808300a2 0x17fc04184e10209) (w 0x20e48f8041012e 0x1d5c369835f14ad 0x13c3b48a9f067e 0x1bb4378849f0932)) (q (w 0x15d439e87410eee 0x1442cc862f0a52 0x17fc40f83850c1a 0x2e8204bc041123e) (w 0x66419f820b0b7a 0x193432389bd0baa 0x206c29480930082 0x14448f892300f6)))) (q (q (q (w 0x191c2ea8128815b 0x10405683d1020b 0x248c03d881b102e 0x102056c083123e) (w 0x1ec40d8817020a 0x2b5c041891f1246 0x14448f80ad0aca 0x145414f89a8815b)) (q (w 0x252c44e853f0b96 0x2d445a3888511aa 0x12643858709067e 0xe1429480ad096a) (w 0x206c40b860d0126 0x20c48f892300f6 0x2b42be8096815b 0x20c40b807b1036))) (q (q (w 0x16b43ea407b8126 0xd433240838ac6 0x308c1df8343012f 0x12d43b3852507a2) (w 0x127c24c808d009e 0x252c37686f10b96 0x14a42ba873d0e82 0x206c027c3850c1a)) (q (w 0x248c300857d0c5e 0x104022809300f6 0xa1c57440ad902e 0xa2c18d81391542) (w 0x17bc42487730c5a 0x2b426e8c490c06 0x5dc00b858d0106 0x248c2df8041008a)))))) (q (q (q (q (q (w 0x28a2041c05100f6 0x88c02840ad870a 0x416020807b008a 0x19242db80b515e5) (w 0x104082862d051e 0x2d60418051008a 0x41629c8a83093d 0x2d430f856314b5)) (q (w 0x104028807b0106 0x16d42a580e88107 0x14429485750afa 0xe1424c870b1372) (w 0xcdc4f340b58126 0x2d940c5845f054e 0x1824074c6530fe6 0x235405a881b0aba))) (q (q (w 0x126438787090d82 0x230c290852f070a 0x1440bd8093096a 0x205c2df807b0082) (w 0x235407440b58106 0x34a43ce40e9916a 0x1ba42bc83bf03ba 0x24c30480e90e7a)) (q (w 0x1ec041817b02fa 0x46a094c3850233 0xcec01a8117040a 0x127c24c808d0686) (w 0x1bc42e583bd077e 0x1cf43a0894b0dda 0x4a440d85290aea 0x10c4297857d070a)))) (q (q (q (w 0x191c1e885ad0b62 0x56c05a85251892 0x114028807b0126 0x2d640b85bf0082) (w 0x149437583d10ead 0x2b42e284b50ec2 0x1ec04980450a52 0x2b605a85d5102e)) (q (w 0x1e743f68063077d 0x16dc07482410dd2 0x182418981990abe 0x5f404981171006) (w 0x1ec020805102f6 0x20c1c285bf0a5e 0x6642af80e8822f 0x200c02086090626))) (q (q (w 0x45c24f8d430e12 0x5ec0498c3d0602 0x206c30487f30baa 0xe142df852f015a) (w 0x17cc20183d1102e 0x1ec04180510ca2 0x46208bc041016a 0x45c2be85ad0b62)) (q (w 0x16fc29780ad1036 0x1441e88817070a 0x18fc4f288c2822f 0x2b440d81170a4a) (w 0x104028807b008a 0x1cc452b40ad816a 0xe043b08699110a 0x1d7c2e2861306c6))))) (q (q (q (w 0x14a419f8ba103ce 0x77410e8a0c816b 0x2f9429f85770336 0xcfc37588851372) (w 0x11643078820822f 0x14a405a81170df6 0x20c0498599067e 0x272c40140b580a2)) (q (w 0x1b242578aa101f2 0x4643f980e906fa 0x16c405a881b0c12 0xc04297857d0b5a) (w 0x10c422187730c8e 0x4242928c4907a2 0x16fc056849109ba 0x144041817b0126))) (q (w 0x20e03d8041008a 0xcfc04240ad9806 0x205c30387570316 0x149462483d111e2) (w 0x1440bd8093002e 0x20c40f807b008a 0x42c0ad1036 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,10847144907794660253719),(11,1695873),(17,63),(18,4722884447410435112986),(20,1932094823784374298),(22,76473745654671269923790993),(23,1056846),(24,87419563778139),(25,74961887142613322904313953),(32,2064513),(34,1777793),(35,1035941724151701638),(36,307042983687456031870715838470),(38,69521389070620839036674248),(39,41376785445793906084906297487511928911),(40,16107184207),(42,130302598029450),(43,8117553784115227156620),(45,100949106376973921381056529),(46,8486497689284770390216),(52,16309289089),(56,13356532706931859357743),(57,851248505401106459),(58,123707273240599),(60,1558308699096301594),(61,123155973677135),(62,38990809517446441573015569),(65,87419832393807),(66,120956950421583),(73,87419832131663),(75,1751915099662180358),(76,10552357352165665153038),(77,10536878104),(80,103366643761299),(81,516155),(84,132503030800430),(85,3357676757270204243997),(86,127004264374351),(87,134700644655253),(104,1117026864315646130),(111,100066162573463),(113,13577312604388663763017),(117,119860660092999),(118,15100747806),(121,15100747792),(125,1841989291971141638),(126,990912328102273181),(130,257522661627185884978372722714),(134,17833574498879822037737478),(136,316950431165883833704062992415),(142,222853085496267777941774155791),(143,986403777652408444),(144,13355960679953819361322),(159,837756402579759239),(161,13356424607341898162218),(162,123709286916303),(163,8043708236831950323793),(164,72846267147485090988556457),(165,1540350927046377494),(168,574473699432974587808892387495),(169,9298280541962544742603),(172,8929210522809832669355),(175,1499238),(176,626472924550645499405201424588),(177,8080601748622493769866),(179,1288063580369010710),(180,1288063580369010702),(181,1288063580368977934),(182,10551816850382935736334),(197,12215058455),(200,222104838832168),(207,31131758528153741401669642),(208,13208413748962376736809),(213,102266863739015),(214,1842038771873669164),(216,96768768680071),(221,8523328107792261324935),(222,1508739962110165006),(223,9150620989088540393569),(229,1414190210337841178),(230,34760417757580971806941258),(232,132506252337350),(235,1080963428250910864),(236,76473745650161622982525135),(252,9187541525777798832257),(262,94002100028762154697539606),(265,131951059410991),(266,9335169527061703041229),(273,9335174032310597853400),(277,933942),(282,14905478146905801613352),(293,131953275027600),(294,3099395317538511470598),(295,9187577559522083471529),(297,11585118260682304167978),(306,34456525915544701768908806),(311,1094477526070542490),(312,1094477525801844870),(315,1085466478122492076),(330,102816485187731),(336,132503232192558),(341,10671562780),(343,886441239347312072320357294178),(351,11437526291494759424041),(354,2103172047373022330904),(355,4427475311459307946008),(357,9187577554574280925337),(358,9335169527061702738093),(359,75264192569185943292158081),(364,139104597278893),(369,916185041101049062167285293083),(370,1414163272303001642),(371,1414163272303001626),(372,1414163272302936090),(386,716156463526068362),(387,14314948153214964662301),(392,132505043869767),(399,15436726343),(401,1288079525166702606),(403,1396146674501828639),(404,576504186167091222),(406,220457719136328),(414,4243124977508542398470),(418,4722776344522677002254),(419,103375185313602399072010312),(430,981899081869263019),(434,1099002567986659442),(443,576493191252271130),(473,1139543211641372845),(474,9335092956520846590159),(478,1504246261309063238),(479,1504246261309063182),(480,76473745654661373580927152),(481,1504245711217672206),(482,15435980899),(491,1035941725427040427),(498,15200693639617891115056),(500,74962256289190918019350625),(504,116562259992721),(525,186372858675272),(539,921139219441970303187357696050),(551,7140032177226632345236223594332257),(556,188022394601542),(557,188022394601494),(558,188022394503190),(559,188021991850006),(569,1837521980254421017),(571,12987084341976249262157),(576,136903761952921),(581,995363695088107603),(583,62476312257366017395436919340032163912),(588,1558296054712647754),(589,1558296054712647706),(590,1558296054712582170),(591,1558295504352788506),(593,9335169527061367193780),(600,990912328102002771),(617,29017651170518961222123548),(627,75264118620063018699849775),(632,13429788193594314203180),(640,871585959134056323021737558113),(641,1585333595798102089),(643,1558296054712623130),(644,1558295504352436235),(645,12322888955435275378719),(646,396355253806817306),(647,4722722301327148531729),(652,1585337444088905816),(653,38690090848697359949873208),(654,1585337444088873040),(665,916185046192999026231122550938),(666,916185046192899940987576410210),(674,128106460790951),(696,8929260029963160502310),(711,9187564032779745624237),(712,1139531665762648237),(752,14020088512500382261301),(762,1135043461982863577),(763,1080977166776803345),(764,76473708765688919074701484),(765,75264561540101164989128888),(766,136355885326525),(795,114852565094406983399514141),(798,7708172342585058572317944185184282),(808,132506252378321),(811,28992077886),(818,213856219643910),(819,126457730384006),(820,216055242899462),(821,13893156939),(822,16624648679265192862998538),(823,222652312666118),(824,224851335921670),(825,224853617901608),(828,123709890977992),(829,3514655),(830,3547451),(831,9335169526511208620205),(832,138548934877277),(835,1135039061318017102),(840,1396146674501730335),(841,3547423),(842,216057524879400),(843,220455571390504),(844,216059672625224),(845,3187015),(846,120960977199251),(847,1499250),(848,3350823),(849,3186987),(850,17531121683048928624328710),(851,91819892490375),(852,233653469265962),(853,4908912644208484424444254643159087),(854,38689426536200734379425806),(856,3547439),(859,168780672630856),(864,3547447),(866,13872528070710124806169),(867,576493741612089370),(869,837769589873303595),(870,14020088512500852293692),(871,218258695880776),(872,15906513073),(874,990912329109119178),(875,3318109),(876,222656742391880),(877,157233854013466),(878,193522167455824),(879,224306009833544),(880,111227595520068409375907920),(881,30830486416546749686562822),(885,3481935),(886,3514703),(888,3514715),(890,3383639),(894,3514711),(905,563003285842886718),(906,576509135513116703),(911,1540284404378034201),(912,11585690287660746555439),(927,9335147007962980720844),(933,37480832969660159670714408),(934,316940156145075436333457457183),(936,4612194975768184848432),(938,119857237205085),(939,1504258906498138191),(940,120410416038027),(953,1139544861244612796),(954,102816753819802),(955,3449191),(956,76171477306276165937881288),(957,4722780864068645937214),(959,4612231017210392854588),(960,576493741612023834),(961,102816082665626),(962,563012082808258622),(964,4722929496601989447742),(965,28186771518),(966,28455206974),(968,36573880323514957748928556),(971,8892344068353730928655),(973,6862837345655286128655),(975,1080977169931051089),(979,10201342041),(981,1135030259722166361),(982,702645111263797276),(983,100066162573335),(991,136354475475033),(992,11585118260681968443421),(995,842270998598467723),(999,1135030266030686301),(1026,76471457997163262328856714),(1056,5111781311527983705351631355232316),(1060,990912328840241299),(1068,12322934004627232383050),(1069,14832836817),(1070,13893189833),(1071,1612398074985767010),(1072,9335137990317962666160),(1073,103366643605651),(1074,3449209),(1075,990912328505090187),(1077,1666395090958639154),(1079,842273747645841542),(1080,28723642430),(1081,576494839244472342),(1082,576494839244439566),(1083,27717009470),(1084,4722911475605067776056),(1085,576514084792107070),(1086,576514084523606078),(1087,1089991520239968395),(1088,3099395317540793450536),(1089,4722911482202137542712),(1090,3481959),(1091,4722884453456339779622),(1092,9335147007962980688079),(1094,1135039612819210412),(1095,91277699689437103546294314),(1096,13893189703),(1099,1585329197751664657),(1100,842273747646120104),(1101,12215107647),(1102,1540294300586934342),(1103,1360119526280519694),(1104,11437499272096421175318),(1109,121504357154906),(1111,316950433453550340663233151036),(1112,1139513522008596634),(1113,3514721),(1114,3449143),(1116,3416379),(1118,102814874558598),(1119,76473708765688919074701489),(1120,1013431426891784399),(1121,139103322218696),(1122,6936818045462168944774),(1124,3481903),(1127,1288063580369010713),(1128,3357681261970483920902),(1129,120407194820742),(1130,3449175),(1131,157785422086166),(1135,9150404784419448447030),(1136,4722830383871055749134),(1140,139103053766856),(1141,1117015865104736310),(1142,544988887400448062),(1146,213310893555784),(1148,576514084792041534),(1149,120409073901718),(1150,842269349062525062),(1151,102815008776326),(1152,102815008735371),(1153,12215238719),(1155,986402131471908998),(1156,1139534415481421978),(1157,1585337444088905808),(1158,2892111),(1159,3416411),(1166,24181431293142290460262417),(1167,16644833409),(1168,563012081197498416),(1169,2039922),(1170,103372086810108639601950742),(1171,15090724715874782134282),(1172,8265069165717538734161),(1173,1035947768780996691),(1174,102816082608267),(1176,16242131027),(1178,4612231017210124419128),(1179,8265123215508995563547),(1181,9150670557827942449320),(1186,127007553347719),(1187,596758434119240261596547211430),(1188,8929070911221921120426),(1189,3449203),(1191,119860660584586),(1192,76171477306276164394156204),(1193,1288072927828500497),(1194,76171477306276163790143656),(1195,10537345054),(1196,986399381686542483),(1197,986403780940742794),(1198,833263249520951440),(1200,4722911482201734832153),(1202,27506161805062804009533446),(1203,819742553691848843),(1204,842270998531358858),(1205,990912328639299788),(1206,1918659564040838266886),(1207,1918673076490464280582),(1209,13872496542762679066649),(1210,3416435),(1212,138546586230899),(1214,986404330495271062),(1215,100615985488010),(1216,806231754809622662),(1217,114363102060679),(1220,65893947393870761792094364),(1221,102266326794378),(1222,12482633771),(1223,990912328639144095),(1225,132505379938511),(1226,138554371711148),(1227,10671570967),(1228,13208332681418425950255),(1229,9335169527061367455956),(1230,72846488503903778604712080),(1233,9187325328253854843050),(1234,1139514622124327080),(1235,139104597278781),(1237,1139531116342493384),(1238,139102986346675),(1239,139100906021032),(1240,986391685037965471),(1241,139100838338653),(1242,990912328639144083),(1243,986403781007851659),(1244,3481963),(1245,136904298930380),(1247,139102986297517),(1249,11745444009),(1251,96218408771723),(1253,11585073225236054728730),(1255,3416427),(1256,544988887132012606),(1258,134706416476306),(1259,1630371792168960074),(1260,132505044328583),(1261,1103514961828012178),(1262,120410483581133),(1263,1121528813870252208),(1264,1630366293939535914),(1265,576493741612089391),(1266,1085497268072218825),(1268,132505110683753),(1269,102816753819818),(1270,15100796952),(1271,1085491220020134095),(1272,9335137992516986142927),(1273,1711436585461579836),(1274,4722803380417381056534),(1276,16912359533),(1277,1657393389933035568),(1279,136349642858551),(1280,85770296074299),(1283,113813010833543),(1284,132502963167313),(1285,1080963428250878096),(1286,11409866798),(1288,9150670557827942711496),(1289,1892472),(1291,1139544862251253964),(1292,47151501575751101332054030),(1293,1135039612819579088),(1294,134702725243050),(1295,1288061931101593622),(1296,12765709902292852490266),(1297,114363102093451),(1301,576493191252230170),(1302,1630371792168763434),(1303,7342641910934396035210),(1304,4722776344524556066838),(1305,102265722724398),(1306,11437733490063571353655),(1307,27918336062),(1308,4722929486155286560797),(1310,8301854575722788700294),(1311,31132791689943105130586126),(1312,4722645736836559159318),(1313,4722911452513108901913),(1315,132506252337354),(1316,1585329197751697487),(1317,123709622444234),(1319,13208413754460270772294),(1320,1139531116342124698),(1322,12765561280205473407007),(1323,891425031574052344718489616454),(1324,1139544312227045589),(1326,1288079524898267165),(1329,10551893428619366842385),(1330,132503433502889),(1333,1135039612819472588),(1334,186368428949510),(1335,981886983818403975),(1338,8486344547104015343750),(1341,113643749955257346237980728),(1343,8080516178031825715357),(1344,15435685959),(1347,132502896590993),(1348,1035942277397676171),(1353,1139544860908806301),(1354,157233854013454),(1355,11437499272096421175334),(1358,200666509836360),(1362,120960977616923),(1363,9335174027361318961352),(1364,120960976576587),(1366,132506990542953),(1367,207997805689110650529914150922),(1368,7627077366491404415415201427030088),(1370,139103053611165),(1371,9335169527061367455961),(1372,132506990485703),(1373,132506990485680),(1376,76473450488742895968469198),(1377,1504253408134668358),(1378,103375628089504463544025158),(1379,130305953980587),(1380,37480131907821365445066780),(1381,4722875442959758254142),(1382,199018182058061),(1383,198465338834984),(1384,9334894772295564476554),(1386,12987084357369814777885),(1388,8929066404872709161106),(1390,8965964399368870273158),(1391,1089992070801293514),(1393,1135039612752502985),(1394,120960977158219),(1395,9335169527061703000269),(1396,8929210533253850742922),(1397,8929215044004196499660),(1398,1139544862318362829),(1399,1540294299177181203),(1400,132505379938449),(1402,1139547609687875765),(1403,4722888963654916128830),(1404,1612416766616059942),(1405,1139540462862180509),(1406,38689869442725882091921470),(1409,130306826453197),(1410,1558365331662716954),(1413,1139544862318100653),(1415,1089994819580321997),(1417,921139219441970303187357958226),(1418,9335174029560409325768),(1419,1089992070801252557),(1422,13651153627726985224245),(1423,1008927827197239452),(1424,12322934001327489499150),(1425,13960339531),(1428,1135039612819472587),(1429,1666430276136091730),(1430,109413622153383),(1432,114912791191690),(1433,1630356946144419851),(1435,130306356682952),(1437,114363102470279),(1438,1540294300586934294),(1439,8929066404873044705419),(1440,111225898316026437949849648),(1441,1135039062525976672),(1443,3394610782213591580694),(1446,1121530463204868153),(1449,9335151512112900833489),(1450,8892375600151817486536),(1458,136351656902713),(1459,199023081128034),(1461,10671595544),(1462,1842004685268148230),(1463,1824007878944710662),(1464,102816485294234),(1465,1085468127255675049),(1467,1049465718582927530),(1468,1139540462862295197),(1469,1085495617328111782),(1470,132502896615594),(1471,120407194804371),(1472,1085495618804785327),(1473,1035927981598785670),(1474,109413152407687),(1475,120960977551507),(1476,120411087610010),(1479,1080950780377014302),(1480,1049465169229701254),(1481,1040428282691272873),(1482,1139543210836074669),(1483,10551947471814895312910),(1484,1040448076048335047),(1485,11745443879),(1486,1139531116342476954),(1487,1085481323207401670),(1490,8264857502583775559738),(1491,15975159617400802197518),(1493,1135011021960126620),(1494,98416425255046),(1495,120410416431258),(1496,14020102025498824507437),(1497,4243165518151660650518),(1498,76170591596771825752195126),(1499,27717009467),(1501,1878064824006098994),(1502,4722645732437975711782),(1503,837766299459616903),(1508,120410684514451),(1510,100065759912075),(1511,13892198475),(1512,133055739748498),(1513,128107064975561),(1514,138554640031945),(1516,74960116115567355374223382),(1518,128108541304966),(1519,126458401448070),(1520,1121528814205796553),(1522,1504258905759932430),(1523,38688983890914605919617038),(1524,1135026959375073342),(1525,1540279456575709215),(1526,131957301805227),(1528,113257281757265),(1529,13577731441903123890273),(1530,113260301246479),(1532,102816149790893),(1533,1630356947285434410),(1534,132502896558225),(1535,8855364983771751915550),(1537,1892466),(1538,102815008759955),(1539,1085495068646342832),(1542,116562394013842),(1547,139104328556725),(1549,12483739711),(1550,842274847224881318),(1551,76473487157030168680571050),(1552,1135039612752101545),(1553,1504252308690165830),(1555,1139547611231781052),(1556,927841585709244470),(1557,1035927977571672118),(1559,1139544862250991788),(1560,1139513522210095274),(1563,127005405601927),(1564,96768768532615),(1566,1139540462124204220),(1568,130304208887976),(1572,1085491220020134100),(1574,626472622208528145703354466485),(1575,8486322008206566809616),(1576,8965964399368870363290),(1577,1630362445313171503),(1578,9298140884736309698590),(1579,1035941174596657182),(1580,139104060145757),(1581,8965959888621007880326),(1582,12322888965331215573009),(1583,1116992773347287094),(1585,8855473083357954695207),(1587,4243219567945466994767),(1588,1117024664621293736),(1593,927825092632322126),(1595,16643792985),(1596,12281716825),(1597,15637799081),(1598,119860660609162),(1599,1135044011469701289),(1600,100615985512595),(1601,12765583798204147130397),(1604,6936818041062713122950),(1605,8855364996965891448886),(1606,7600878300365559554063),(1607,1139545409590984885),(1608,1121528814205788361),(1609,23575750664013640577925126),(1610,14832722075),(1611,8892375602350840471697),(1613,120410617364555),(1614,120406858768467),(1615,1612351895497400358),(1616,76169927396920719559073873),(1617,7600761199081552486428),(1619,100616522424474),(1620,11812593703),(1621,74962293182675219765354664),(1622,23690477630),(1623,114363102224523),(1624,4612194968620151210001),(1626,15100796956),(1627,103371644061172647422713878),(1628,4722884453456608215082),(1629,1035947774955307142),(1632,1499256),(1633,96768768565387),(1634,13577366654731688927280),(1635,837770147750035591),(1636,1139513522210095258),(1637,12322934004626023915534),(1638,846779546028318867),(1639,8486430115490425069607),(1640,1008926177123631179),(1641,1085494517682217105),(1642,9150566911255912357917),(1643,102266326564903),(1644,1819518574713471015),(1645,134705208270977),(1646,129666223386726824151810070),(1647,86446682316374402262327318),(1648,4722803382066447106074),(1649,1837537373954220104),(1650,4722884429816101527578),(1651,233653469462570),(1652,100617126535303),(1653,120410483581067),(1654,2596455474971368998528150712025150),(1656,123709756661965),(1657,1751930493697449994),(1658,23287824446),(1659,1013430876934668495),(1661,9187577559522083152025),(1664,13872496542763753201720),(1665,891425031574052344718489354278),(1666,1085489020795486384),(1667,9335174032310597722319),(1668,1823983689688825871),(1669,1139544311153205436),(1670,1085495068646301872),(1672,12322934004627232382990),(1674,824242854582894726),(1675,114363102445643),(1676,9335174029558261653676),(1678,1010267275345448851108805279782),(1679,1013430876397731993),(1680,11812552750),(1681,1085495617529675945),(1683,1630417428209827882),(1685,9298001285247925452954),(1686,11812519982),(1687,3288653839),(1688,576514083919568918),(1689,5756032695184325312527),(1690,1116971878935371792),(1691,235851150311446),(1692,1121528812259319953),(1693,9187564039927309738191),(1694,100617059377297),(1695,113259361722383),(1699,981884780364947479),(1700,225330477396380492665574211590),(1701,1540287702913114134),(1702,1013430327178821832),(1703,134702188298408),(1704,8486322025807343845510),(1706,1135039612819316912),(1711,98967926169768),(1712,13208386727914703872047),(1713,28110587807869520008265734),(1714,9335142502161846821044),(1715,19261292606),(1716,1035911484024823897),(1717,1134990677303369817),(1718,25569525822),(1719,990912328437588107),(1720,842273747041992855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568015 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfc5a386070315 0x12d426e8817070a 0x1040bd8093010a 0x206c041881f00f6) (w 0x6f41df407b815a 0x12a45ce837d01f2 0x97c33487028107 0x2fac154861508f6)) (q (w 0x66c3f986910196 0xefc2a483890c12 0x22d446a86eb1036 0xcfc1a0833901ce) (w 0x61c346868f066e 0x3e40aa8169123a 0x10c4203879d0a22 0x14bc40f864b081e))) (q (q (w 0x110c32385ad0846 0x1f6c1e884030106 0x1484328865300f6 0x2160288041123e) (w 0x14d43f9852902bd 0x1a4c4e78975152a 0xdf41df86ef0dce 0x108c40f8085095e)) (q (w 0x1ec3ed86530106 0x104290840307a2 0x20e48f80510ca2 0x2ec3d981810f91) (w 0x247c329816b172e 0x24e1c283be810b 0x205c042868f0dd6 0x1ec3ed83d10106)))) (q (q (q (w 0x13cc50c88168107 0x20c29284b509ba 0x247c03d87db0ca6 0x8b2041c041008a) (w 0xde404080550086 0x14942dd85b91186 0x1e7420381830486 0x20c03780610fda)) (q (w 0x114020891f0fb6 0x1fea021c07b00a2 0x1e54027860114ba 0x2f8464b857d0c06) (w 0x11431788c30ac6 0x1a4c02084f309d6 0x248c20c84990e1e 0x12d41c280510086))) (q (q (w 0x158c64b404f8a42 0x1fb402787a11186 0x10c028806f00c2 0x2f82027c04109d6) (w 0x13c3ed40558b1a 0x57422f404f80f6 0x1ba448788d5093e 0xe1419f87570dce)) (q (w 0x20430087a48103 0x1f6c03087a10832 0x13c29283d1080e 0x10c491807b008a) (w 0x73440f404f80a2 0x180440d83850bfe 0x12d440b804307a2 0x17fc633881e8107))))) (q (q (q (q (w 0x277c2dd881b0a96 0x205c02184b50106 0x412041c0510486 0x45440f84190a52) (w 0xe1457a880300d2 0x15942c6833f0332 0x16ec2dc881b0a96 0x10c028804113be)) (q (w 0x248a034c07b0fb6 0x180440d80810832 0x90c041806907a2 0x1bc03087ed0f3a) (w 0x14402787db102e 0x1a42027c04300f6 0x8342d685ef169a 0x32c1e8802d15e2))) (q (q (w 0x66457a8bbe805b 0xb42dd85651722 0x1fcc40d819b067e 0x180c30089bf045e) (w 0x1fb4030879d0486 0x10c02787db00de 0x14403d8041008a 0x1a62b185ba805b)) (q (w 0xb427088e915e2 0x1843f6879d0486 0x10402787db00de 0xb6021807b00a2) (w 0x1914273815903e5 0x66466d81f90c5a 0x91412387ed0c02 0x16ec2ff85990486)))) (q (q (q (w 0x139427083350ac6 0x114028804309ba 0x58455c404f8082 0x25740e9862d06f6) (w 0x158c2dd80170492 0x10c27284e1066a 0x13c020804500a2 0x1394270833500aa)) (q (w 0x5e02080510086 0x1a2c11889cf16cd 0x54440d85290132 0x15f416786030c02) (w 0x90411e8be10332 0xb403d85bb002e 0xcd42b185ff103e 0x11402884e509c2))) (q (q (w 0x5e02084dd0086 0x1fcc40d833f00f9 0x1f6c02186030c02 0xf44202879d00f6) (w 0x13942708335002e 0x10a00bc04100a2 0x2aa41e140418c06 0x1a3c46a86eb08be)) (q (w 0x11654a80cb0d1a 0xcfc02280410fe5 0xb402186011036 0x5e03d87db002e) (w 0x235a020c58d15f5 0x2a540658419067e 0x17fc40f86030fe6 0x205c03d87db005a)))))) (q (q (q (q (q (w 0x10c300881b002e 0xb65a9862c802f 0x5a200bc017005d 0x106424d402f80be) (w 0x116474864a8087 0x13e4078bb3100d 0x16bc1e5804d0c8d 0x1361e085630c3e)) (q (w 0x14600b8a31102d 0x13a03dc01710e9 0x1ebc1e5837d00a2 0xf3419b85ff0fb6) (w 0x27ac3018c1b05a6 0x12d42da858b06ba 0x134316828b0c96 0x259c1ca404f8be2))) (q (q (w 0x192c02783cb192a 0x17c4316828b05a6 0x1342da858b0c06 0x14620c845e809f) (w 0x1fb451b89cf00e1 0x2e0c13982ff1206 0xe5400180071446 0x162c1ae804f0796)) (q (w 0x5c02685b50afa 0x13630086030bfe 0x66434e863f049d 0xcd42f7824e809f) (w 0x13c00489d90332 0x1344ee83cb0722 0xcd44748848809f 0x1aac3d3887a80e3)))) (q (q (q (w 0x7dc25a8b830fda 0xb4c3ba864b1836 0x18b411982bb0516 0x4cc03885630b76) (w 0x180c2ff80170012 0x180402689dd13e2 0x1142038c04f0be2 0xf34148801d12fa)) (q (w 0xf2c19a88e9008a 0x13c2f8807113b2 0x1160268ceb13ba 0x14ca027cc91154d) (w 0x1e2c51b894b139e 0x66457a8317027e 0x93c325889b002e 0x1142038c58d0bde))) (q (q (w 0x6641488009084a 0x17bc325824f00e2 0xf2c19a88e90722 0x13c2c686030bfe) (w 0x93c0cc407193ba 0x2062c6864100fb 0x622041c0f910e5 0x66469c805300ae)) (q (w 0x27c443380810012 0x1f2029c58d13ba 0x14e2c680530c7e 0xf2c2508c95014d) (w 0x10ac51189b680af 0x192c06f80570012 0xa0c146828b05a6 0x276402985f10c5a))))) (q (q (q (q (w 0x11403883310ac6 0x1344ee804f0b1a 0x11630085ff0c06 0x5c01183d111f1) (w 0x5c47c8818809b 0x11401183f907a2 0x11ac16a87b2809f 0x206400b887d0332)) (q (w 0x8c1fc83d105b2 0x341c325802d0516 0xb6022804f096a 0x21f2022c01711f1) (w 0x8f45fc404f88d6 0x171c4a5878a80a7 0x1c6016881480af 0x1f623780bb08b5))) (q (q (w 0x18e2040c6fd08bd 0x5c43840859ada 0x21c433d81688133 0x2eec51b40a780de) (w 0x127c2848d48815b 0xce448784c3097e 0x1d3451b877b0682 0x1e3205ac419070a)) (q (w 0x1aa43c640bb8dd6 0x41625d851881d3 0x212084c9b90f19 0x2e62042c57f0cb6) (w 0xfc41e583cd071a 0x4660528272822f 0x21da08dc1850f5d 0x6e41184129802e)))) (q (q (q (w 0x5360cb8d18827f 0x5461878a1d0c91 0x8ba0aac547079d 0xb0444141598366) (w 0x3a61c280e882bf 0x2c120b0c0170cad 0xe1424f41659262 0x1fdc3fa81bd8832)) (q (w 0x1f7c0de87e6839b 0x293c40d41bd8fba 0x340f0896c83a7 0x21cc0b482e9006e) (w 0x28dc45c88710cf6 0x119c36f41e78146 0xf5436f41f388c6 0x14bc2a441f987b6))) (q (q (w 0x133c47c42058c0a 0x151c118420d8cba 0x12c51742479706 0x91e1e683cb048e) (w 0x21c2124c01710f9 0xa0e19f824f9a6e 0x1e22143c01713e9 0x14a457b428b8bae)) (q (w 0xa3e15982fe851b 0x21d2148cc170bf1 0x28da14dc0170046 0x15ea14ec0170046) (w 0x351c3ef41098212 0x1f82156c89d08ba 0x17f425642b58db6 0x17fc2e785cd05f2))))))) (q (q (q (q (q (q (w 0x8443228994859f 0xb4e00b810885a3 0x278a16ac5d70b8d 0x163449d42d7802e) (w 0x97451541938326 0xc6e1a6854885d7 0x1082190c2411725 0xcae22e845f0866)) (q (w 0x3da191cd670645 0x35c68a402b8056 0x32c46b8a9481ef 0xcee42d8d048673) (w 0x248202bc52900ad 0x14a441e434187be 0xd3623587928697 0x235443d8c9d08b5))) (q (q (w 0xcfc02843518f16 0x13bc189859080a3 0x5c011887086ab 0xd8e65b882486bb) (w 0x20fa1b3cc550fc1 0x23e21b4c79f1252 0x28c518436d86ce 0x5c4fc85a48147)) (q (w 0xdce05f845c86df 0x11a1bac01f129d 0xe941e640478006 0x21ac40b437b879e) (w 0x207a1bfc81b103e 0x15e00b881b00ae 0x307a1c3c4e5162d 0x348c603438f832e)))) (q (q (q (w 0xe9e2728ae6872f 0xeae5f6838f0b29 0x16ea1d7c4690a31 0x301418243b18aca) (w 0x5c21e0c171060b 0x218c0b843d581b6 0xf76199873e87b7 0x2df21f7c65d15a9)) (q (w 0xc9444741ed83da 0x41632e810487e3 0xca1fac37117a5 0x198c1f240338cc2) (w 0x58e003816287cb 0x268a1ffc0071009 0x8c2b844018c06 0x6fe00b81be8807))) (q (q (w 0x28e21d5c3ab0b25 0x196445744058cba 0x56612081588813 0x2f6202bc02300ad) (w 0x5c43d440b802e 0xce30680328823 0x100a216c65f0a35 0xc943564403802e)) (q (w 0xa2e32c828a864b 0x102a223c6631595 0x8442cb440b8046 0xb3e16785d28893) (w 0xce619f80610671 0xe52226c0d302e1 0x4f43e344518752 0x11960658d4a88a7))))) (q (q (q (q (w 0x11b64f788890a49 0x11f642e8b370795 0x1eb223fc3091761 0x120e43e8d6b041a) (w 0x21ea242c0bb1995 0xd72244c87d1942 0x26b40cc448d8cf6 0x126e18a8adc8927)) (q (w 0x20ea1b6c89b06d9 0xf8447c44bf870a 0x99613c82648983 0x1f82261c447109d) (w 0x5c656436d86da 0x135e19f8458898b 0x12ce2578bd10965 0x168c1e483370a79))) (q (q (w 0x13961e883f1034a 0x8343e481730f4d 0x139e011801710fa 0x13b62268b7f0011) (w 0x25f2273c3d109cd 0x632277c3cb1306 0x1fc36884a116f2 0x30e44c58823079e)) (q (w 0x5c435384e7003a 0x2f2400484ef1032 0x129c503898a89f7 0x2427d813909fb) (w 0x139c08f44fb9792 0x263c4608819031a 0x260c61c898b00fe 0x47e0b884ed0d4e)))) (q (q (q (w 0xa9c12e892316c9 0x200c3d980bf0552 0x1fcc3c588b50336 0x47c09c898b036a) (w 0xaa273c023002e 0x285c2068623015e 0x1184234882100e2 0x2064485887d0d02)) (q (w 0x1c5c273817902f6 0xdec43b84a507a2 0x262c00f83cf079a 0x4e41db8023002e) (w 0xae08f816f024a 0x1fe03f88c10319 0x2be40c846b06a1 0x1ecc0588023002e))) (q (q (w 0xac469817109da 0x34ac55c81d6823f 0x47c26e817d0cf2 0x55c168807f079a) (w 0x8bc1ed89b503d6 0x27427682311316 0xac46981710012 0xf340ca8b2c80ff)) (q (w 0x55c26e88c11a56 0x32041ed89b5023e 0x234c0b88009013a 0x91a03fc07f0056) (w 0x2bc46984ad1182 0x320405887b300fe 0x234c004817109da 0xae01180170056)))))) (q (q (q (q (q (w 0x207450b89211045 0x13ec0a283f90886 0xf3c1bd82330942 0x5c4276801d1872) (w 0x2427783d10046 0xaa03fc02b1792 0x4e4469813709fa 0xac3ac807e8057)) (q (w 0x1fe00b82ea8057 0x2be3fd80cb0fc5 0x47e222885b16a9 0xec20abcbf11039) (w 0x30a405741d78482 0x315c22d845917d6 0xf64671424188b2 0x1932123c5190a3a))) (q (q (w 0xbae55a83350b16 0x134a1d8c33708b1 0x34ec6a644458746 0x18c11c8a3e88b3) (w 0x1296001894e8473 0x207440d8a7b1041 0x134e00b88770ee2 0x207440d8b411041)) (q (w 0x1bac1e144e7802e 0x14a452744ed8f1a 0x33d40b244ef867e 0x298c3cc4165802e) (w 0x21c4065867b0fea 0x78c3c044fb90e6 0x1e344dc857489fb 0x13fe00b8817070a)))) (q (q (q (w 0x9442ea860900ad 0xc4c326820905ee 0x252c1bf450585b2 0x8c00b85158f16) (w 0xc4c10482f704a2 0x3594282860909ba 0x20d2104c313032e 0x822282c83909de)) (q (w 0x130c42142098c0e 0x12f40a344c3905e 0x51e43d887d1946 0xe661cc83a10ae9) (w 0x70e0e481c30a75 0x202a1d0c4f51a15 0x7c25244f58a52 0xfc2252c2311706))) (q (q (w 0x8c0b043f183c6 0x146e0118be88a2f 0x13b228fc6ed0785 0x13b601180171502) (w 0x13b2246c48d02d1 0x84a291c817070a 0x2742293c3fb07f2 0x13c3d9452d88d2)) (q (w 0x206400b802301ae 0x13e00b804e8a67 0x15f42ce8aa709cd 0x275c2ba853b1046) (w 0x206c01085290336 0x13c3d981bb004e 0x1e343a788851372 0x5c0118877072a))))) (q (q (q (q (w 0x2074299881906fa 0xff41fb83fb103e 0xdec1e783cd07a2 0x27a42ba40278012) (w 0x1e3444289b90a72 0xf2c1be80170a52 0x8c40d881f07fa 0x22145278cc0809f)) (q (w 0x13c40e85290f1a 0x9c19b834f1036 0x207c00480170046 0x13e0c187c8804f) (w 0x217a013c607004d 0x84c4fd41bb8a96 0x31e443e43f7903a 0x5c01183f91032))) (q (q (w 0x180c273453387a2 0xf2c1e885330426 0x5c01188770e9e 0x14d666387ec8a67) (w 0x207a299c6090a66 0x4243038609078a 0xdf400b880303c6 0x2429985350046)) (q (w 0x123602f848c8a67 0x3e409c802f0fb5 0x177c455402f8f3a 0x11544438519033e) (w 0x21dc38b887508ae 0x1f6c25a841d002e 0x1f6c02f84910046 0x77c0f284ad07aa)))) (q (q (q (w 0x172c02b8cb9081e 0x25a4259825106fa 0xd7433d879d005e 0x14a400b8a3712ea) (w 0x207c00486091036 0x14cc01187ed0c0e 0xccc23e402f804e 0x208c5238a170c8e)) (q (w 0x1d54263837d1032 0x9424f87c9096a 0x67e1ea80f90246 0x5c011805f0fb6) (w 0x181c40f88170832 0x5c011819e88ab 0x181c40f88170832 0x234061816c833f))) (q (q (w 0x67c3ed85090002 0x2bdc2ea827d08aa 0xbc1bf88170832 0x25d4304881b0a52) (w 0xd7451b867b0de2 0x8c3f68607103e 0x2400580170532 0x9c29982db0f3a)) (q (w 0x224448845e805f 0xdf41c586fd0002 0x182440d8cb910e2 0x5c14c8023103e) (w 0x9f440b82db0016 0x6d411881dd0c0e 0x181c304851482db 0x5b600b802302da)))))))) (q (q (q (q (q (q (q (w 0x207c304828d1035 0x10640b680170046 0x5b640b8607103e 0xae43d982c91839) (w 0x3e4179801d119e 0xdf433d84b3079e 0x182440d8cb910e2 0xac30387db103e)) (q (w 0x6d411881dd02da 0x240138533005e 0x14013c0170046 0x21f466e402f8006) (w 0xb2415c416d90e2 0x116a0cfcd5f1132 0x181c13a428d8dfa 0xb264c983cc84eb))) (q (q (w 0x20643ce88971039 0x9d613a82b88717 0x8a222ac00314e9 0x115e0da81eb047a) (w 0x208a23ec1951415 0x35a441e450987ee 0xfbe23483ee8a2b 0x349a041c0230105)) (q (w 0xeca299c78d1372 0x22c24f43b38626 0x21c4378810f10e6 0xcfc234845c8a6b) (w 0x156e1be8a208a7f 0x21ca041c0170105 0x159e011855f802e 0x8322b4c2c1054d)))) (q (q (q (w 0x11bc1b9457187be 0x2aec61e85b886e7 0x164600b87808af7 0x164e1e7804b129d) (w 0xd4c333804b18f9 0x9d44d682b88b2b 0x35e00280d7036a 0x6de0da81b70065)) (q (w 0x16ec11785450799 0x15161a48b9e84eb 0x1f222cbc5af0a91 0x42c3e4459b943e) (w 0xb8e1be82e28b3f 0x1b3c12c84170b95 0x1d2c3a287470cca 0x8040e3859d0b12))) (q (q (w 0x2ef41ad80390022 0x195c3588c9f044a 0x28dc4ba878d110a 0x4262948109073a) (w 0x212100c30b0efd 0x2ec61140858bae 0x89600b877a8177 0x96625b84b911e9)) (q (w 0x20ba088c1e30221 0x209a20bc7a900c2 0x1fe43d1883f0472 0x8e61b487ef107a) (w 0x10643db846f1071 0x249225bc45d08be 0x1e6a25cc7b9017e 0x34cc439887501fe))))) (q (q (q (q (w 0x2e43d945a190ea 0x168e19b8d168173 0x15b4198836b0591 0x16962df860a8adb) (w 0x332a251c5bf0945 0x18c457b406180c2 0x1e344dc85750ef6 0x16b600b83850046)) (q (w 0x2072287c0170a1d 0x29a2d7c823010a 0x175c57b40a7802e 0x20722dec0170832) (w 0x18c66741d383a6 0x26cc43d45c1989e 0x173e00b847902be 0x207a135c26b103d))) (q (q (w 0x17ac40f45d38bda 0x9c6138881e8bcf 0x9ca297c5bf0a5d 0x5c28e42738b7e) (w 0x146600b85188a3b 0x185a2f4c0170c39 0x5c30c45eb802e 0x108e211881e8bdb)) (q (w 0x10ba215c5bf0855 0x109c40f442f8b7e 0x17462e8881e884f 0x169a2d4c0170b51) (w 0x5c31c45a7802e 0x17c600b890a8bdf 0x16aa2e6c5cd103d 0x16fc4ea45ab802e)))) (q (q (q (w 0x17fe00b8a408bfb 0x207a302c0171485 0x5c38a460794b2 0xf761ee881e8c17) (w 0x2ac2307c5bf1335 0x5c3c54613802e 0x185e00b878c8c2b 0x2baa30cc01712c1)) (q (w 0x16fc56f461b8b7e 0x187e00b8afc8c3b 0x2eda311c5bf156d 0x16fc59f462b802e) (w 0x123e00b848e8c73 0x2bda31dc017110d 0x16fc1664641802e 0x1916613881e859b))) (q (q (w 0x17e22fdc5bf0bf5 0x16fc45f45f98b7e 0x194e00b86c48c9f 0x2f9a32ac0170d8d) (w 0x5c31e4657802e 0x19662df8b0e8c7b 0x2ef232dc0171971 0x5c470465d802e)) (q (w 0xca600b83288cbf 0x34c2330c01719c1 0x5c2804663802e 0x19a62df89488a03) (w 0x33b233ac01719c9 0x16fc4204677802e 0x1a162df8c4c8d07 0x21e2227c017089d)))))) (q (q (q (q (q (w 0x16fc2014689802e 0xfa600b83e88807 0xe9a051c0170145 0x16fc43f43a78b7e) (w 0xc9600b83248d1f 0x207a34ecc51103d 0x16fc10a46a798b6 0x11de00b8476842b)) (q (w 0x207a012c0170049 0x16fc574426f84de 0x346068881e8d53 0x79a355c5bf13b5) (w 0x5c14141e7802e 0x2d600b80b48507 0x3a21a2c0170689 0x16fc0de40e9802e))) (q (q (w 0xebe00b83ae837b 0xeaa1a8c01706a1 0x5c12743ab8b7e 0xdfe2df837e849f) (w 0x207a2fac5bf0be9 0x16fc02b446d88da 0x120e00b848280af 0x2b621c3c5bf070d)) (q (w 0x5c24446ad8b7e 0x2b600b80ac8913 0x1212167c2cf103d 0x5c23f4485802e) (w 0xe3e2df838e88ff 0x51a259c5bf0965 0x5c27d4147802e 0x5962df816489f7)))) (q (q (q (w 0xdda24dc49b103d 0x5c0af4377802e 0xc8e00b832282bf 0xdb2123c017048d) (w 0xe8440f436d802e 0x13f600b84fc8743 0x462260c0170981 0x16fc0b641198b7e)) (q (w 0x5c299416d802e 0x14d600b85348a67 0x2ea084c0170211 0x5c08840bb802e) (w 0xa462df82908223 0x168225cc5bf0971 0x33544214017802e 0x50e0a1881a8b43))) (q (q (w 0x8c34145bf9372 0x1abe094877c8d07 0x8c26380290131 0x4a438b838a8053) (w 0xc2c31e82e88d67 0x2052174c10b098e 0x12c11644c18982 0x192c2c58c8e845b)) (q (w 0x3a43fa458b8c9a 0x185c2948ce68c7b 0x1ad601188290c97 0x1ae641984691071) (w 0x1f4a35dc6091a8d 0x1fc235ec8431906 0x15a35fc80b1ac2 0x1fca361c7f304ba))))) (q (q (q (q (w 0xdda362c81b1ac2 0x111c3fe46c784ba 0x1b3e36a861c8d93 0x17ba369c17b16c9) (w 0x11162eb86cd088a 0x2cf436ac8d50c29 0x147638b851c8dcb 0x112034c24300d1)) (q (w 0x18c402246e78976 0x206423484108c63 0x12d441080230dd3 0x300c0c946ef89ba) (w 0x1bbc326820b0327 0x2182377c9230b1a 0x2f8237bcb0b0416 0x197a37cc04507a2))) (q (q (w 0x8cc11e87ed00c6 0x15457887a30af6 0x138403886f9107a 0x137437b88e90c86) (w 0x18e011858d096a 0x18c23085191031 0x4a438b84b509ba 0x12c2031c6010046)) (q (w 0x97433a85c901f2 0x17545ca83a51006 0x2a9c01186151296 0x163432683010ac6) (w 0x18c16c86ef0766 0x18c326820b0b6e 0x97416b40638b1a 0xc0433f87ed1006)))) (q (q (q (w 0x1bbc03182cd0626 0x17265bb87ec85b3 0x81c180825d05ae 0x82c2c682d90b6e) (w 0x200c3778063059a 0x1bbc03182cd0626 0x65c18984a280c7 0x1634279864c840f)) (q (w 0x15455a42d98632 0x1d5c41e40558082 0x185c02286eb1066 0xf443008071096a) (w 0xb64011806300aa 0x235425c40558082 0x118424086150822 0x10425a84f700aa))) (q (q (w 0x1634322802305b2 0x206a020c31900c6 0x13cc374405587e2 0xc642c6864d096a) (w 0x10602088210046 0x1f4a16cc6bd1071 0x116022852d0b42 0xc663148c91023d)) (q (w 0x128e5fd81dd0cd1 0x128c038885b0b69 0x14c3f686c50a96 0x200c189864d0a52) (w 0x16340cb8299102e 0x185c4dc86150eee 0x200a251c0630046 0x89225cc58d040e))))))) (q (q (q (q (q (q (w 0x20a227bc8351256 0x12d427b80710632 0x202c189864d0c92 0x8c2c684b90946) (w 0x1754361431980c6 0x42c33a83010c92 0x18c2c68299102e 0x42e02087c90632)) (q (w 0x205a166c6010599 0xc044e583198b3e 0x19f40858041059a 0x200c011806302c2) (w 0x16340858601040e 0x42c49181930217 0xeb46018a108327 0x13e40858b1f0c8a))) (q (q (w 0x193403186490896 0x1042c681930416 0x5843588054840f 0x8f43f682330046) (w 0x1560858c030326 0x17b20c9c3b31005 0x175430a8865155a 0x15440183130c92)) (q (w 0x163430386510046 0x1232105c10b040e 0x5ec3ce87db0202 0x1f2410589ff030a) (w 0x1fb40208063102e 0x64c46189e50cfe 0x248c02a86070ca2 0x163401182070216)))) (q (q (q (w 0x10608589231042 0x15640a8d3f0a45 0x4e15280130545 0x18e209843d0c81) (w 0x662085c419068d 0x175c30c419398f6 0x1fd436487f8840f 0xb3609a86388417)) (q (w 0x1e8a1a3cc73104d 0x1c7c40c434d869a 0xf6a1d6c8170832 0x244d283b38262) (w 0x18240d981b9059a 0xbe4134800887b7 0x170c1d8444b861e 0x102c102846f0ca6))) (q (q (w 0xf040c98b650f66 0x1854058886511aa 0xb3418782f102e2 0x8c430480230c02) (w 0x9dc327419387b6 0x192400e859684ef 0x5c417c82890896 0x4e40b243b18a5e)) (q (w 0x8c1d883c181f2 0x26c407c81648763 0xec4617828905f2 0x8c166819304ee) (w 0x18241ed8601045e 0x31a20c9c6011042 0xd3c2a485b303aa 0x1b5425b41d5928a))))) (q (q (q (q (w 0x2c4015894f066e 0x23f4602813102e2 0x8c4117819303aa 0x180401183db0a5e) (w 0x64e3f68609059a 0x1ecc4118419040d 0x1fcc602802b102e 0x30dc0dc81d4840f)) (q (w 0x180429782070012 0x7565098609059a 0x1dfa040c0810131 0x208c40b87c9098e) (w 0x9de5e486a8840f 0x205c09c8453131e 0x1f243bf84b5098e 0xc3414288231042))) (q (q (w 0xa160ea80230602 0x6643df81590d65 0xc740bb817502e6 0x2082142c023050a) (w 0xecc00442898b5e 0x14043fc43b18372 0x4a445a87170552 0x5ec0bc82510c2a)) (q (w 0x2f3417a80b102e6 0xec40f88901026a 0x26c217ac0230336 0x1a242ff883904a2) (w 0xcdc2a4854b0fe6 0x1efc1d8c6e5049e 0x14bc011830516ca 0xbe2118c23103e2)))) (q (q (q (w 0x317c2ff825102de 0x8c40bd8b650762 0x5c2118c52f0046 0x2c411843058782) (w 0xa1417a8023060a 0x1824300819303aa 0x280441141938fda 0x8c6263804283ab)) (q (w 0x192a142c6af13e5 0x6ac01942f58afe 0x1a7c347842e860b 0xece1e885a88763) (w 0x3721e0c1bf1031 0x37607b809f005e 0x27c07bc42f0d3d 0xf6c1c883ce87b7))) (q (q (w 0x8c04040dd81ba 0x2c419b840f07b7 0x108a06ec0dd0897 0x3944c181450b4a) (w 0x347a229c0dd013e 0x12361e484a1071a 0x9cc3f68d2b002d 0x65463d8a170fb6)) (q (w 0x129c2b785fd0302 0xfcc46083fb07f2 0xf3c1bd82051806 0x2c40118453128a) (w 0x39400e801b01be 0x207200bc0dd013e 0x2c54094874f06de 0x110c077862d0a96)))))) (q (q (q (q (q (w 0x23040a283f907da 0x121c24683d107e6 0x7406f8023002e 0x5e06e809f01ca) (w 0x152c077c0ef0c59 0x18543bb80df0d8a 0xb2c60e898a87e7 0x1fb45bd84538c5a)) (q (w 0x6c00180df07e6 0x37c240802301ca 0x10ac198840d0bfa 0x741bd80171306) (w 0xfce06e809f01ca 0xc2298c7b0ad5 0x7d40cb8272881b 0x327a229c6ad12d2))) (q (q (w 0x5fc1b78cdf18c6 0x114c077854b0d7e 0x1d3c3bb840d0fda 0x26409486150cf6) (w 0xcc41f983fd162a 0x2c4011842b0bfa 0x260c1e8801b0006 0x12041e784a1094e)) (q (w 0x39400e837b01be 0x37e49180dd013e 0x139a077c7ab10a9 0x20821b7c1290e9e) (w 0x8c1f9c8190a5a 0x260c215c3d1081b 0x37c06e809f01ca 0x75440140df802e)))) (q (q (q (w 0x37c300842a83ab 0x37404f80e51306 0xccc1ca4017802e 0x39400e8003079e) (w 0x37400b809f0852 0x191c1398d2a802f 0x8bc4c586d108fa 0x5bc0708bcd0036)) (q (w 0xfe41fd817b02ee 0x5c0a284410886 0x248c1b740dd813e 0x6c11782331806) (w 0x8c06e817b01c2 0x5c1fc83d1013e 0x1d3c50b85088037 0xfe41fd83d10252))) (q (q (w 0x514220844307da 0x6e011801b0fda 0x5c4c1809f1479 0x1104606401b8036) (w 0x37600d809f0a4a 0x27c06e843f1819 0xc43a840dd8036 0x205c1ee81d51046)) (q (w 0xc640e8177085e 0x149c00483b11ade 0x11041fc83d10fda 0x8cc11640df828a) (w 0xac30480310cce 0xfe406f80090762 0x36c06e83d1028a 0x6e00b809f0036))))) (q (q (q (q (w 0x3da018c6f50a39 0x2422583cf0722 0x37600b809f01b6 0xc206fc01b1031) (w 0x11ac38f898307a2 0x103c3d987f301c2 0xc606f80dd013e 0x376199838d0851)) (q (w 0xfca06fc2d91021 0x300c4918a8907a2 0xcc4217801b0046 0x27c06e83950852) (w 0xc404f80d3120e 0x112c1e74017802e 0x17045d34017802e 0xc1a00dc65d02c2))) (q (q (w 0x40c16b86650606 0x68c363825d020e 0x2fc2b44031833a 0x396207895a81bb) (w 0x10cc0478a6d0841 0x1b419f82830102 0x3de03d855f006a 0x2c52081cab91421)) (q (w 0xed4292416189c2 0x19c089816882df 0x8c1e282d28347 0x8be57885b8845b) (w 0x116a16cc4790821 0xd413243039ac6 0x1b6c54a82a90d22 0x182a183c6930d82)))) (q (q (q (w 0x44371436f866e 0x2042338035021e 0x1064372807b0abe 0x14e41ac85ea80f7) (w 0x12c25940818aa6 0xf76563860e8763 0x1c021f6c23d0b1d 0x11ec1e1849f012e)) (q (w 0x8c262409792ca 0x12241f0834c87e7 0x4a21a6c0230906 0x8c12441298046) (w 0x68c679825887f7 0x924208867b07b2 0x2ea04cc0230132 0x8c289825906b2))) (q (q (w 0x66444c8c308843 0x10be1f983ae8853 0x922219c0230bfd 0x926011824f0776) (w 0x8c31d829f08bd 0xeee1f985f0853f 0xf021f9c0230821 0x69406e44118c06)) (q (w 0x8c11040dd8046 0x87e011821e8443 0x5aa0b3c02302cd 0x8c0b4416b8046) (w 0xa9601182a482d3 0xa8a153c023054d 0x8c15442a38046 0x110601188ce8553))))))))) (q (q (q (q (q (q (q (q (w 0x1c4a221c0231269 0x8c302444b8046 0x11ee011861488a7 0x892240c0230c2d) (w 0x8c49342258046 0x12360118a628907 0x1e1224fc0230c3d 0x8c31d44a18046)) (q (w 0x129e01186408947 0x32c225cc0230efd 0x8c32b44c58046 0x139e01189d089c3) (w 0x248227bc02311d9 0x8c28744f98046 0x143e011865a8a13 0x1982289c0230cb9))) (q (q (w 0x8c33b451d8046 0x10b6011842c8a47 0x1012293c0230d11 0x8c22344058046) (w 0x960118024888f 0xa0a145c0230515 0x8c05a42838046 0xd160118344816b)) (q (w 0x3a2169c02305a5 0x8c10640e98046 0xd460118350841b 0x1222127c023049d) (w 0x8c05644898046 0x12160118484815b 0x130a0a3c023028d 0x8c27d44c38046)))) (q (q (q (w 0x596011816489f7 0x13fa269c02309a5 0x8c0af44ff8046 0xc8e011832282bf) (w 0x14ca0b6c02302d9 0x8c29a45338046 0x152e01185708a6b 0x4221a0c0230681)) (q (w 0x8c05341098046 0x2ee01180ba814f 0x14b22afc0230b79 0x8c042452d8046) (w 0x15a601185ce810b 0x112103c023040d 0x8c00d40458046 0x130601184c08037))) (q (q (w 0x80217ac02305e9 0x8c37242018046 0x15c601186e68ad7 0x192a142c0230509) (w 0x8c31e458d8046 0xa2601182888b1f 0x82a009c0230025 0x8c318420b8046)) (q (w 0x18e01180628b2f 0x68a07bc02301ed 0x8c16c41a38046 0xc1e011830685b3) (w 0x1ea2cfc0231769 0x243c14e40238046 0x1c02384b280f7 0x1686304869f0722))))) (q (q (q (q (w 0x16be40186750fe5 0xf3c2a389c7175d 0x151e1c880030cce 0x16f606588d70db5) (w 0x1fca2e0c0cb07b5 0x17fe14d85cf8196 0x1faa302c0cb0535 0x8363f087c3041a)) (q (w 0x181e1c880030ccd 0x1fb230ac25f0551 0x1f5c07c85470d8e 0x4f409b87d90b42) (w 0x4de3038c030eb2 0x1642303cc030c0d 0x16f436587f1134e 0x26ac474840f0bfa))) (q (q (w 0x3e42a387ed000e 0x4dc1e7833710ba 0x4f430385a10722 0xc2c2c843918eb2) (w 0x1b2c3e287f11002 0x32c2b3430b8fda 0x151c1c8830b0c0f 0x4dc09e812d01f2)) (q (w 0x1a92096c5a10eb2 0xe145fd857503fe 0x327c4428480826f 0xd742e1828c8617) (w 0xb0405f815f0866 0xd5c1cf8d6282bf 0xb0637e835c851b 0x20743ed80610f39)))) (q (q (q (w 0x2bbc08e40619036 0x2cca08ec051067e 0xec17343918712 0x15fc07442e785ca) (w 0x1686084858c8a8f 0x128a2e1c4971655 0x147c1ae46178336 0x2ad42c5451f867e)) (q (w 0xe6c1dd4317862e 0xd7437683d3077e 0x2ce059866e8737 0xf0e03683430785) (w 0x186640b81151005 0x441ac866504b1 0x43c24a83bd077e 0x11c447a43bd8346))) (q (q (w 0x19ec0d18cf30132 0x66c154409986ba 0x12564c587ec877f 0x1fb230fc1d50ce9) (w 0x2fcc40c4629950e 0x90c3f6462d8a9a 0x26604c85668c63 0x2db231dc0f906a1)) (q (w 0x335c154463d80da 0x149a320c5170d82 0x159a321c3fb1412 0x442514645821e) (w 0xf4169464b801e 0x974154403b8076 0x8f611e87ec8c9f 0x1fb20f5c1eb0fd9)))))) (q (q (q (q (q (w 0xcfc28a445788ae 0x195e3c187ec8ca7 0x1fd43fb849f0ff5 0x926124829a8cb7) (w 0x5a232ec4bd07e5 0xe7c18146618076 0x1bf41ab8011006a 0x93c2b3829b07e6)) (q (w 0x15ac0b6883306ba 0xfcc14683fa82db 0x159c14d80350022 0x11741ae86fd08b6) (w 0xd7414186fd104e 0x20a4124883c851b 0x446494249851a 0x42c34d82588023))) (q (q (w 0xfec37e889d06ae 0x1f7a085c35d07e6 0xa363f187dd093e 0x13241ec841b1589) (w 0xfec46a86eb1586 0xc0e23d848107e6 0x9261248c57049d 0x2fc46a856b06c5)) (q (w 0x147a127c65b08f6 0xcf40338169007a 0x1bac56183d909ae 0xfec064869311aa) (w 0x145c23d848107e6 0x201a1abc33f0506 0x171c2e2825d0832 0x52e46a814a86c7)))) (q (q (q (w 0x1e921ecc0cb0c9d 0x12c220dc7fb12a6 0xd5c3fa44b1896a 0x2bc01143578196) (w 0x211a28fc7e3106a 0x3362327c829088e 0x2abc5f2465b8db2 0xf7c5618aef0712)) (q (w 0xe26524833f10b2 0xfea1f2c3e50679 0xd5c32743e787ce 0x10642d642498492) (w 0xd5e29487df0fd6 0x142334c0b50fed 0x23ac10546758196 0x73636d81cc8417))) (q (q (w 0x1ffa33bc4690a45 0x11f2344c7fb0a46 0x90c117417f82fe 0x212c07b882e845f) (w 0xeec1dc849c81ef 0x105e5fe841688fb 0x28a24eccf30841 0x205c30487f30196)) (q (w 0x13342f8468f9006 0x55c20643d387a6 0x22ac0ea86cc8d37 0x124425a84df09ba) (w 0x12d41d746af8a22 0x103c2348bea8d67 0x91a35ec3a712d6 0xf4c28186df08e2))))) (q (q (q (q (w 0x2a5c0e28012848f 0x91c35081ad0bda 0x9742eb847f0222 0x1a3c35986bc8027) (w 0x4c411835d0dfa 0x11ec45a86090fe6 0x4a438b87710efa 0x14c44018821102a)) (q (w 0x2b22009c8190d36 0xf32088c1170862 0x103423483d106de 0x1fcc40c88210026) (w 0x5aa009cc030c12 0x18ec2b34117818e 0x159a2f6c469035b 0x19c231dc29b0c7a))) (q (q (w 0x18ee31d80c70182 0x18f63f980b90815 0x32c33d81810b35 0x974009835d0c7a) (w 0x300c30487f31006 0x15d429a80488027 0x28c191800d05a6 0x166e2ba8a550746)) (q (w 0x15da171c40f05c5 0x11022c3c1e10b0e 0x1d2a220c58d05c2 0xb6456684410406) (w 0x19ec41088030f66 0x70c14e89cf06ba 0x4c40d847b0eee 0x19b4162444184fe)))) (q (q (q (w 0xfc17081fd0ace 0x1ddc0e185750b1a 0x13da162c27f08f6 0x80c3a583990746) (w 0x9fc22080e7058a 0xa744e788211006 0x206c23d87770386 0x2b9430c40e78026)) (q (w 0x13f4220c22d01f2 0x12d418287ed03c6 0x4c3d98b6505b2 0x186227bc8211006) (w 0xca31ec0f9095e 0x12d431e85af01ae 0x15d43f6837d085e 0xa744e7880318a6))) (q (q (w 0x72a06bc3c50576 0x7fe40181ff0882 0x1d2c2ed825700ad 0x10bc25a8acd03fe) (w 0x70c07384f701ae 0x206c4108803078a 0x11ec3bb85991046 0xa744e785170cfa)) (q (w 0x2dc05940d78026 0xb840fe85670322 0x15d42c682c5007e 0x9fc23d87770386) (w 0x2de455864c8167 0x1d2c1d1839d14aa 0x9fc059857d0406 0xd7437888230602))))))) (q (q (q (q (q (q (w 0x1ddc0e1829d139e 0x137431e40e788f6 0x95c0f3427f8c32 0x79e2b386550112) (w 0x186413f82e31211 0x39c0f3827f81f2 0x35c40c83c50386 0x1664411881b1006)) (q (w 0x273c23d894b0eee 0x17a206bc013053a 0x19bc0c8855508d2 0x172c00685db0116) (w 0xb742b3816900ae 0x163401f82e103fa 0x1dc440d88030aea 0x252c1ae867b0252))) (q (q (w 0xf1414e89cf08f6 0x13c42388a9c807f 0xeec1f9839906be 0x15f41018c5901cf) (w 0x208c2cc8301007e 0xfe1e2829d139e 0x12d431e83050b5d 0x15d43f6837d085e)) (q (w 0xa744e7880318a6 0x13a43e441fd878a 0x72c0ff861901fe 0x10c430741ff9006) (w 0x200c08a80ff09aa 0x12215dc4b51046 0x19540b4800d04c2 0x1b5c15d85670b22)))) (q (q (q (w 0x39c56685890e92 0xfc0fe857d03fe 0x19ec2cc88211006 0x273c28b867d06ba) (w 0x4c1e280d7053a 0x13fc40a403f9046 0x15c2ea8a470ee6 0x15d42c6837d05ba)) (q (w 0xf1414e89cf1036 0x2dc41140498602 0x15cc5238142816f 0x2dc248859b06fa) (w 0x200c18080490afa 0x273c1ae86f10b32 0x208c00983c5053a 0x200a024c03f1032))) (q (q (w 0x273c23d894b04fe 0x2e6c18540b7853a 0x79c3f681dd0aaa 0x12405b84fd0b22) (w 0x200c1e2803f1032 0x208c009881b1042 0x2944171863c807f 0x186407f87c909d2)) (q (w 0x11ec4a5880301f2 0x8b2024c29d139e 0x78c50640b78cd6 0xcdc18f80b703ba) (w 0x1ddc2a6853b0336 0x200c40d83c508f6 0x11ec3bb83c503a6 0x4c410803f103a))))) (q (q (q (q (w 0x1e4423485ea807f 0x178426684c90612 0x175c401828b0bde 0x2de094877d0ee2) (w 0x1e4206bc2610ce1 0x11a428c85eb0992 0x1c5c40d80b70b0a 0x1df42eb847f0ee2)) (q (w 0x2de40182570252 0xb7c25c84350889 0x205a073c11501fe 0x32ac4aa41158abe) (w 0x1e7469e8243150e 0x20545fa848d0fda 0x454157816902b6 0x2dc07388190c5e))) (q (q (w 0x1ddc3b880810d86 0xf14253881b08f6 0x4a43be85d700ae 0x19ec4018821007e) (w 0x2ca05bc01306ba 0x20741448d010afe 0x1dc44e783c5016e 0x206c4018129053a)) (q (w 0xfc2eb862f0026 0xef4524403f9042 0x114432640b387be 0x39e36d820a816f) (w 0x45623486890ff9 0x1fb20d5c1ab0fd9 0x32c29f41e7845e 0x7fe67487ec83fb)))) (q (q (q (w 0xfe45ea8779148d 0x103c2ea80d0845f 0x90e34f85ce81a3 0xfc40188170146) (w 0xd74378847c8147 0x8aa12bc8150646 0x90c0d6422b8db6 0xfc051882108d2)) (q (w 0x12b426f87c8835b 0x26a121c0f901fe 0x90c3e4840f00fa 0x6b4115881901fe) (w 0x28c1ae867b0dfa 0xfe01f88031042 0x5b204dc3c503a5 0x15c440940a38196))) (q (q (w 0x1b408b40ff900e 0x75c1f68198822f 0x285c5818646835b 0x171c2e585d5081e) (w 0xf3c5c28b8283af 0x90e1be850e8457 0xf9a13fc8eb0d11 0xff413a42af88ea)) (q (w 0x22d465482a884eb 0x9544b742bb88f6 0xa6c154806b04be 0xa9a162c47b116a) (w 0x69403582a904ca 0xf45904265806a 0x5aa01ec06702d2 0x1a4c360816704ca)))))) (q (q (q (q (q (w 0x426084899880cf 0x78c1f880770649 0x5ae234844680ef 0x9965ff83670775) (w 0x3444233864b0679 0x14a41c88acd0b96 0x1f9412e84471492 0x1bb43ec87dd0fc6)) (q (w 0x11ec4a5835d1166 0x314a16ec29d139e 0x112c18141098212 0x12241a6834685bf) (w 0x103c64d82d285c3 0xb8e23d894b0b96 0x57a181c5370a4d 0x16c3d4415f88de))) (q (q (w 0x14942b18a1a80b7 0xc161fc8d3b08b2 0x1fb20d7c1af0fd9 0x6e43f641b5836a) (w 0x8a611487ec8373 0x1fb20fac21703e9 0x6cc3f641f183e2 0x8fe11f87ec8367)) (q (w 0x1fb2125c2170495 0x85c3704227844e 0xc2e4e187ec8613 0x1fb2191cb810fd9) (w 0x18e43f643479706 0xd9e10b8ad0869b 0x1fb21cec67f0fd9 0x31ec3f643bd9912)))) (q (q (q (w 0x6c60d887ec87cf 0x1fb21f6cccd0fd9 0x23143f6443196e6 0x110653287ec886b) (w 0x25a2222c69d0fd9 0x85c353444b842e 0xf5e10b83d688a3 0x1fb222ccd510fd9)) (q (w 0x7b43f644719986 0xffe10b83fe83db 0x1fb20acc1590fd9 0x4fc3f643218642) (w 0x11d649687ec827f 0x1fb2015c02b0fd9 0x11543f6447d894a 0x85e10b823888ab))) (q (q (w 0x1fb211cc49b0fd9 0x23f43f641b7836e 0x14e02987ec8913 0x1fb2034c0690fd9) (w 0x19043f642cd859a 0x12965fe87ec8937 0x1fb213ac2750fd9 0x105c3f642bb8576)) (q (w 0x8ae11587ec882f 0x1ffa0d6c1ad0fd9 0xfc3ed44cd8a5a 0x13a6234851a89ab) (w 0xb7e18f846905bd 0x1b0414c8075054d 0x206c0d286d30a2e 0x14dc1b940758532))))) (q (q (q (q (w 0x1b6c007810c89e3 0xc9a086ca9507b2 0x153c44044f784ba 0x55c2b8881689ff) (w 0x2dac3e445199046 0x9d631882748a6f 0x186441184bb04ad 0x95e40c87db102e)) (q (w 0x130634084c10f39 0x42a29fc02b0fb5 0x208440c881708d2 0x20740b588148abf) (w 0x27b20b5c8211032 0x208412e857388a6 0x11ec4a583628b0b 0x4ce099817086c7))) (q (q (w 0x126a28cc5191031 0x14fc12e849b8196 0x5822c4c12d1006 0x12436d41618662) (w 0x145c34987db078a 0xb7616e87e08b23 0x1c259804b1419 0xf6424d80f90336)) (q (w 0x200c12e82dd0db6 0x145c36086930b12 0xf14024860687b3 0x2dbc3b585e48093) (w 0x9545f5843b0c96 0x10641b18a950db6 0x145c349862f10d6 0x11ec4a5835d0dfa)))) (q (q (q (w 0x201c27a880b0c1a 0x3fc5e789d686c7 0x20243ec83631026 0xa744e784f5101a) (w 0xdfa07fc3d909aa 0x9741b1c47b1296 0xb7207fc0ff07b2 0x3fc40182570092)) (q (w 0x742ca404987b2 0x164c03f80f902e2 0xac03fc47d03ba 0x12d40eb40ff8532) (w 0x20640ab83c50776 0x3fc12e847b1296 0x9741b180491006 0x49430f40ff9006))) (q (q (w 0x2c41df425781f2 0xb760968171092a 0x29242e5837d0961 0x207440a83c513ae) (w 0x4a438b88191046 0xa744e7847b1296 0x145c360825705ba 0x3fc401825d0092)) (q (w 0x12414c807e84af 0x95c28c82571006 0xf140eb404981fe 0x12423d894b09ba) (w 0x20a03fc80304ba 0x60426f84ab0172 0x172c1be87c9081e 0x14fc1e289d70f82)))))))) (q (q (q (q (q (q (q (w 0x145c33e8823103a 0xa744e7847b1296 0x1fc401825d0092 0x7e42a784a08107) (w 0x17741c0863b0dbe 0xf1436189d70722 0x208c40e88150fb6 0xa744e782991036)) (q (w 0x3fe041807f1006 0xe04250823b09fd 0x177c2ee83e3098a 0x1b0c3ce858713ae) (w 0x208c40e8815078a 0x5f414e89cf1036 0x200c03f808301fe 0x9741b180490532))) (q (q (w 0x6a44b640499006 0x128c29c841d038a 0x161c1c885cb0bbe 0x20541e286c3063e) (w 0x1ddc14c881b1046 0x252c12e829d139e 0x1674629407f88f6 0x20741e286c507e2)) (q (w 0x1ac440182991036 0x273c23d87770a2e 0x129a024c049053a 0x14fc2af408384fa) (w 0x15cc0b58531076e 0x12400988210fb6 0x124300880304ba 0xe1c4748b1481ff)))) (q (q (q (w 0x180400987da838b 0x4442af40138092 0xe2c085839f029e 0xedc234842f09ce) (w 0xabc09487170a62 0x5ac40e88191042 0x97416b86c70092 0x12430080ff1006)) (q (w 0x18042c241118c5e 0x200c00980490222 0x1e741f583f68093 0x1d3c40c8175103a) (w 0x19f439080130252 0x124411825d0a2e 0x1c840bb80ff1006 0x4c07f85170cfa))) (q (q (w 0x4e024880304ba 0x19dc41040499246 0x4c317881b1032 0x1240098c03103a) (w 0x208429f84e881ff 0x5ac07f803f1032 0x15e41be84e48223 0x15342bf84a10c5a)) (q (w 0x1d3c40d88231042 0x11ec3bb85170d62 0x78c40e829d139e 0x44440180ff0252) (w 0x4c49180131806 0x44601f80ec81ff 0x1ecc5b2846f0859 0x2084601881b0222))))) (q (q (q (q (w 0x3fc009881d0532 0xba465a40138092 0x56c29f8049902e 0x34b45b28a3481ff) (w 0x200c14c863102f2 0x44601f87db0026 0x1b720ebca3302e1 0x10ba0fcc81507c2)) (q (w 0x7e429f823b8eaa 0x18ac38b803f1042 0x1b04088879d1006 0x66c0eb41118a2e) (w 0x102c54b81d78162 0x1b04088817316ca 0xfc3ed82990a2e 0x44640c880304ba))) (q (q (w 0x1d541f0853f1029 0x1f6c0bc81730f3a 0x149c27882a683f3 0x7e45b287b30316) (w 0x1b0437e840d07e6 0x206c234851706ba 0xa6440c81111806 0x1614088c03f1042)) (q (w 0x7e6401803f0fb6 0xa9c237830306e5 0x5ec5b287b30316 0x145c1ae86c10dfa) (w 0x4440fc8c031036 0xfc3ed88210532 0x10bc0a782aa8223 0x1b1c01f87db1042)))) (q (q (q (w 0x444401825d05ae 0x53c22987b2829f 0x53e410880304ba 0x1e720fcc03f12ad) (w 0x12b203bc07702f2 0x4b44698009084e 0x63c2f14257928a 0x1da439885570c26)) (q (w 0x140c1968699091e 0x1dc40d8257102a 0xe7c25a87550996 0x11a429683af07a2) (w 0x18bc2cc81f90f92 0xfc3ed88211006 0x4a43b8835d1166 0x4c08885170d62))) (q (q (w 0x206a03bc819029e 0x53e28b86c101ba 0x96c01a800f0ce1 0x13f444f821f0dbe) (w 0xe7c1b0843d05ae 0x139c1f983010466 0x25cc29385690c86 0x1dc5b287b308f2)) (q (w 0x78c41082991032 0x1ac409487711006 0x3e00981110a2e 0x2a5c0bb80310f91) (w 0x3a018c5170d82 0xfc3ed811100ea 0x5ec5b280311806 0x200c3ed8111001e)))))) (q (q (q (q (q (w 0x1562007c03f0532 0x75c4504075959e 0x145c3608077952e 0x78c0d28108831f) (w 0x273c3bb881b078a 0x1642084c47b053a 0x18bc0848803031e 0x80c172418f9006)) (q (w 0x1da434b81e10b1a 0xf1414084370386 0x145c33e80571036 0x63c23d894b0eee) (w 0x1834317880304ba 0x18040078923001e 0x47c576400f801e 0x25e402b411f865e))) (q (q (w 0x200c12e818f9042 0x16433041d7801e 0x43202cc5170d26 0x177c2c384f70386) (w 0x206c1e288230fb6 0x145c360869300ae 0x97414e89cf0eee 0x23c337410d88f6)) (q (w 0x97414c85af05ce 0x17c41cc847283c3 0x6a40f0863507e6 0x1a5433987311a06) (w 0x1dc0e182c70322 0x208c2ef85870b96 0x206402b881b078a 0x1b0409487170b32)))) (q (q (q (w 0x273c3bb85170cfa 0x252c12e860d053a 0x75c401810d08f6 0x314a03bc013001e) (w 0xf1408482d70c66 0x97414e89cf00ae 0x1de03b81099006 0x208c03f80ff0219)) (q (w 0x4a43be80771006 0xd7437885170cfa 0xfa03bc109001e 0x2be4594407f9246) (w 0x264c16483cb066e 0x1dc03f87da81ff 0x42603b892280ff 0x205c23c82e90a6d))) (q (q (w 0x2052086c8230a36 0x1dc086802b05be 0x145c33e81290efa 0x1fc401835d0de2) (w 0x2082086c00f1046 0x206408681a99246 0x11bc141410d80ee 0x206c0158815017e)) (q (w 0x19f407687b30092 0x208c094877d0a2e 0x56c007835d0de2 0x1fc08680770352) (w 0xfbc29b40499006 0x1b04094871701ba 0x206c28b882300fe 0x208440c8049001e))))) (q (q (q (q (w 0x5f469f40778212 0x374084822e81bb 0x206c0f1832500ee 0x124401800f0026) (w 0xd84309404980fe 0x1cdc23484e70bd6 0x175c15f847f0ce6 0x14c4009859904ba)) (q (w 0x4a43be87710092 0x19f40f182530d82 0x3c41188030a2e 0x1c82009c0491806) (w 0xc412e8b650302 0x1f6c401800f0532 0x4c40c8c03007e 0x145c33e80491042))) (q (q (w 0x1804024400f8222 0x4e3f9800f801e 0x180c00940318c12 0x208c1e289d6807f) (w 0x4cc0044049903a 0x58203bc12d12fe 0x180c26a407f8666 0xadc50640dd8026)) (q (w 0x32ec023804b02e2 0x3740d580770cce 0x40a03bc0310026 0xf341be85750afa) (w 0x29ba076c3f9148e 0x40e06d817102ea 0xc22084c3d10b45 0xcdc0be83c907a2)))) (q (q (q (w 0x78c28781d306fa 0x207440d8821078a 0x1ddc094874f1006 0x135440c807708f6) (w 0x4a03bc01307d2 0x1a7c03b810d805e 0xf1434f40778026 0x206414e89cf01da)) (q (w 0x4340098077037e 0x1de01f80130c12 0x111a076cb290795 0x207440a87f318f2) (w 0x1fda086c077001e 0x2062088c8010ae2 0x34bc29e410d821a 0x12143a788850b56))) (q (q (w 0x18ac240854d07c6 0x206c410879d063e 0x5f403b8803102a 0xfc40e84d5021a) (w 0x1292086c0130c12 0x11e43214133836e 0x1fe43ff8b650f62 0x329a007c10d001e)) (q (w 0x34b41ce81f708e2 0xec44bf415b821a 0x6d4469817101b2 0x43431486311a5a) (w 0x6fc34140d981ba 0x56c0ba81d501b2 0x18c4696800f036a 0x43406e862902f2))))))) (q (q (q (q (q (w 0x1c5c2808818801f 0x3660b980770252 0x4940adc99706a1 0x1dc3df881905c2) (w 0x113c40c40d981b2 0x14b2092c0770e2e 0x16c06f416187c2 0x119c35c882f1096)) (q (w 0x1204375814708d2 0x16e03b835d0de2 0xc0da81f71419 0x4c086839d0782) (w 0x75402d868281bf 0x37c06c812502e6 0x3e06e800f0252 0x16e41083d50065))) (q (q (w 0x2b3426582610499 0xddc28182d90722 0x20543d983c50f92 0x26e41ae88b31006) (w 0x5c407c80770902 0xcc00580db02ea 0x267206cc1791042 0x227c2c682330afa)) (q (w 0x200c40d8d3f131a 0x145c3588077021a 0xe9c009881901b2 0xe4406b40d9821a) (w 0x208c1e2818f048e 0x26e403b8803102a 0xcc06c800b0902 0xd7445988191042)))) (q (q (q (w 0x35e06e800f0026 0x3660098103037d 0x206406c807700a9 0xc406e800f01ae) (w 0x35e0bb80dc801f 0x43403b83a712d5 0xcf408381ca81b3 0x134416185530f22)) (q (w 0x80422185eb0bde 0x36441181d50bae 0x135c05e840f0826 0xc440d846f0506) (w 0x5ec3d98077102a 0x145c33e877101ba 0x35c3e4835d0dfa 0x200c315877d0d5e))) (q (q (w 0x3a018c00f1042 0xc640b2400f81ae 0xc400780771006 0x1443dd400f807e) (w 0x20c2018c7b50f6e 0xfe41387cb080a 0x3e009800f0d3d 0x4e0f684410331)) (q (w 0x30ba028c2db001d 0x10ac1e340778d56 0x8b40e9837d066e 0x12044428821078a) (w 0x3c1218958817b 0x212c17a885481af 0x20f45a1858c81b3 0x1b6c07c8bae81bb))))) (q (q (w 0x143c17a837d1002 0x20a42a587d081bf 0x33cc3b3410385ea 0x3e420785671626) (w 0xb4c1be84af0952 0xf429484b50872 0x20c442684471492 0x1a4c09487171002)) (w 0x252c24086eb0a2e 0x40e081810788f6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(7,186),(8,23576673127319215200657418),(9,1085468127590965294),(11,14161666199),(13,69520835506133846121111594),(17,34760380886610822390079510),(18,63228093358106),(19,113811735593098),(20,562999986502213658),(21,120410416078894),(22,1139547611097399503),(23,13893034119),(24,846820508149536190439750828054),(25,1035928528602734689),(29,6576889867),(30,100955857984391787460157451),(31,9298167932726312370254),(32,139104395567159),(33,1558308699163549722),(34,9150593986733705797712),(35,126457729998987),(36,13356577748428644048970),(38,14026547292),(39,15100682268),(40,59),(41,132503701921838),(42,1035947774888247343),(43,126451622764594),(44,53878150275083),(45,9150620989090218328161),(46,8486497689284770390216),(48,12323506031602990973007),(49,63228496027733),(51,1072090532207288853196399960086),(52,9187564030580252352558),(56,1139547611097399374),(57,851248505401106459),(58,36271907132028932963270696),(59,626470202364374822114246672499),(60,1558308699096301594),(61,347),(62,1540297598517370905),(63,1139547611030315221),(64,113652235457531251960594505),(65,517967838720729139),(66,563016481593237564),(73,1504252308690165774),(75,258938448241298791826545500775206501218662569782427654),(76,2454411749915450809180565459427354),(77,13208949747138566185030),(80,103366643761299),(81,8265123192968470519839),(83,43433863667738),(84,132503030800430),(85,3357676757270204243997),(86,63779392602162),(87,1035927980457377815),(89,58492806847479776270408966350062215195),(90,563013181447462943),(91,9335043413075446694026),(92,83566574952471),(93,50033148420166),(94,74962256289213462906560554),(104,1116990571975426131),(107,8080520661836552265770),(108,76171477256676090655416362),(110,76171182108828085907095594),(111,47525012558811168510552373494697771039),(113,13577312604388663763017),(114,986401578427695187),(115,708176664727499699210158333978),(116,59379735453738),(117,119860660092999),(118,1135039612819472591),(119,1135043460572610649),(121,15100747792),(123,614087780320775510529333780502),(125,1841989291971141638),(126,990912328102273181),(127,108208159100006533071429670),(129,2810206991184220790867637906421526562899050527),(130,1585335794821455960),(131,2810206991184220790857966499864609529501401119),(132,113804889907271),(133,4243210557447610237006),(136,9298140897930449125430),(138,5030631862444421048867759619579958),(139,1288072927828500487),(140,950359589014364275),(141,1013409982320877591),(142,56826829551949100026424170850034040847),(143,9335151512112833700045),(144,13355960679953819361322),(148,413),(150,14698537099),(153,8892154881982526660654),(155,7342474940275581871033313390575622),(159,127005002620974),(161,13356478657140603379754),(162,123709286916303),(163,8043708243432174264408),(164,72846267147485090988556457),(165,1896135297608646678),(166,1139547611030061237),(167,1035894438440067097),(168,1139540460647653546),(169,9298280541962544742603),(170,127007486197927),(171,131955220553809),(172,132506654679086),(173,986375739904106584),(175,66528171450393),(176,66526963687441),(177,986401580642394259),(178,119860592795674),(179,157232243359766),(180,157232243359758),(181,136355549806798),(182,8265123192968470323222),(183,9335092956520511045839),(191,1080963428250787993),(197,12215058455),(199,1135043460975190066),(200,222104838832168),(201,8523238029752802369582),(207,3793263735438554786575352534868118),(208,13208413748962376736809),(209,1288079526508879883),(214,9187564032779745656878),(215,100616656707630),(216,96768365748270),(217,127004935774254),(218,100616522227758),(219,824250549150687278),(220,127004801294382),(221,1612416773058781282),(222,104580127104909953351270426),(223,1117019163707097185),(226,76473745650158323642204275),(230,856740953425293853940064182298),(232,132506252337350),(236,76473745650161622982525135),(243,1085497266796634158),(245,102815948431406),(248,102815813951534),(249,224306882355276),(250,94569476735023),(254,103367622153040725384028191),(255,100617126207534),(258,127558852591782),(259,9298140883638408863804),(260,1139534413333717165),(261,9150666047629634748470),(262,9298167906338033238046),(265,131951059410991),(266,9335169526510873321587),(267,594280740356679559739465269295),(271,1360113478899417126),(272,1360113478899417102),(273,9335174032310597853400),(274,50583642456143),(275,97318256042030),(276,96768433111086),(277,8486434630092149047342),(278,126451555319850),(279,9298276038363789926607),(280,12765709912188456771610),(282,14905478146905801613352),(284,9334894760748007702574),(285,119857237401697),(286,132503030833198),(287,97318121644078),(288,103371644007166290231492690),(289,111608148582442),(292,39881505382415720066198711033341345823),(293,131953274781743),(295,69521278336098901424799769),(300,1747449987975569480),(306,623994323614131779300588527646),(309,102816485367922),(311,842273747041992818),(312,842271545871089778),(313,819754100241612915),(314,1085481321864765486),(315,66196474077728997494571123),(319,5030607101830246611836469517230134),(322,68727060791356),(323,436897547735842838),(324,1135043461646278716),(325,563016481593196636),(326,69521278336085707285266462),(327,842273747042099354),(328,76473708756653132316246131),(330,102816485187731),(333,2080555022),(334,416),(335,103367400792103593928220723),(336,132503232192558),(337,1396146674501828646),(338,1396146674501828630),(339,1396146674501730326),(340,1396146124410372118),(342,103371201177208933120147526),(343,66528037576777),(346,10552546503346256011290),(349,792663774342791190),(352,343),(354,284742833499844784083408510998),(357,9187577554574280925337),(358,6899902026120057217070),(359,68312389427989571186147442),(360,15906611389),(361,6577274922),(362,13651153631026661310514),(369,8080367521855894339626),(373,9335137985368885264541),(378,563013182924054570),(386,9298280541963081703631),(387,1072090530547068366416735551494),(389,11409891374),(392,132505043869767),(395,1139543210299138205),(397,8560329705973458714759),(399,15436726343),(400,1085494515199189038),(401,1085495618804785198),(402,463901001343385614),(403,1396146674501828639),(404,43433863667734),(405,103375628089504462335557650),(412,3800398617788012552209),(413,132505983983792),(414,4243124977508542398470),(416,563012082338488368),(418,50029859676174),(419,1035927981262946350),(421,1035951067315855456),(422,6899902023371278147630),(424,986372987299758102),(426,1139534414541709485),(427,76170370127769745326989342),(430,428),(434,1099002567986659442),(435,9334894772294222168111),(436,1080987069696835665),(438,76170591758951444814364702),(439,109407312994335),(441,1540297597712261145),(442,981898529428553863),(445,13893214406),(447,1666458320594952242),(452,479174403896110729694646514365172353138719),(453,1585399025263312984),(455,9334894774494520754291),(459,8892344070006086434985),(461,53331616178190),(462,9335169526511208603694),(464,1139527816330846322),(467,9335169526510470668403),(469,8855504620655008465011),(470,12618581872588349693977),(471,193522167455836),(472,8080444104493258334323),(473,1657439569421631536),(474,9335092956520846590159),(477,6510313552),(478,6936818029517639565358),(480,1117019166458962054),(481,12322888955435275247623),(482,15435980899),(489,1585335794821357645),(490,100615985512583),(491,1035941725292814383),(493,5503500310),(494,626472621396740794924316057715),(498,8356637517069257298431422878531590),(499,15637749806),(500,9150666050926625734753),(502,846779545893888046),(503,1585335796432117789),(505,6510313560),(506,15638061257),(509,6510280784),(511,9334894775043001311279),(512,1121499673859096746),(513,126451555287078),(516,37783396492990289057349692),(518,16644833360),(520,126458871079046),(523,614091104866986619638005358607),(525,86446682424454196249616415),(528,14315110301495865319503),(529,120410819158130),(531,120410684416114),(532,9334894775044209459368),(533,16644833489),(535,8120967260),(536,1085468126920122414),(537,30790016974870),(538,6936818045460759494702),(545,563016481593032760),(546,6936818037214422122542),(547,62128917250127),(548,138554371571901),(549,842270997189050415),(550,87421510426759),(552,6899775913785283199023),(554,1035930730847363118),(555,8892172917275247042606),(556,8486322025806873804846),(557,188022394601494),(558,188022394503190),(559,188021991850006),(562,12618036862264231256095),(566,9335065932173967745138),(570,102815478407214),(571,1585320401255915597),(573,420),(574,8486484172436829192238),(576,424),(577,1842129479837794314),(580,842267148361449518),(581,995363695088107603),(582,1288072926217846801),(585,1139531664017686696),(588,1558296054712647754),(590,1967624015907865384346557849198602),(591,517970588104065103),(593,63228831383590),(594,132502292406318),(595,63779392733266),(601,986399379404505203),(603,103372308143979643743551510),(604,563016481593065532),(607,1135026961186938955),(608,1135020366265188449),(609,9150666047629634240600),(614,1116992769656225846),(617,1117024664419205176),(624,409871001766641678),(628,138553095823457),(630,126449139400718),(631,13208413755560453529679),(636,68727060693040),(637,927841588460380186),(640,106394770402106484743864417),(641,1585333595798102089),(642,886440030015632505691267874895),(643,1558296054712623130),(644,43432789884945),(645,12322888955435275378719),(646,396355253806817306),(649,26391433527334),(650,1035951069798907993),(651,432),(652,1135039062526869710),(654,53332421484570),(655,569518311243770398543784452174),(657,37481165033591828967596120),(663,1859699),(665,114363101708330),(666,50032745373715),(674,1085494517682487497),(675,563012081935835178),(685,12766061198457352970266),(687,9150593986730954375246),(691,2080587798),(693,63228026224662),(694,9150670556178675261608),(696,68725987041360),(701,1139543212715114672),(709,9335137989766931775669),(711,7600878272880251945002),(713,119860660584619),(715,563014282167197776),(719,9298167919527810760758),(720,37480943623100255049170982),(722,136354878374003),(723,1657386792527921200),(724,1657386792527724592),(726,4612203986266712850511),(734,369333656042594330),(735,15680768410428006883370),(736,45084674809887),(737,111832242766699426004688923),(740,1049465718582886446),(742,16443400306),(743,12214067223),(744,14161436786),(745,134704470073458),(755,139104664068210),(758,986354845357432854),(759,1711436585663037500),(760,193520556802128),(762,1135043461982658675),(763,1080977166776803345),(764,76473708756653131980701811),(765,75264192573692292235722867),(766,134704335569011),(767,12214067214),(770,3691241486),(771,3691241498),(773,48383209693215),(775,9335169523761758765171),(778,11437499269896189689875),(779,91816939282502),(781,8117553797312655491187),(782,990912328773484659),(785,9335169523761758806131),(788,132502560841774),(792,132503030603822),(795,114852565094406983399514141),(802,50029859618835),(807,8855473096551423549528),(808,132506252378321),(809,8486511163791781781575),(811,102815948292142),(812,1013430326574817395),(813,35364179619045444489150503),(814,53332421574685),(815,463901001410535438),(817,53331616145430),(818,213856219643910),(819,126457730384006),(820,65893172346853300940226591),(823,222652312666118),(824,224851335921670),(826,103367400792108542334525471),(828,123709890977992),(829,3514655),(832,138548934877277),(834,626472622171535567917967384691),(835,1135039061318017102),(836,5030607089134385638533765771493430),(840,1396146674501730335),(841,3547423),(847,1499250),(849,3186987),(850,17531121683048928624328710),(852,8080601730480216293491),(854,6899902032168378056819),(856,3547439),(858,8486430078658799058986),(859,168780672630856),(860,1117015867520663641),(861,1040451366730063895),(864,3547447),(866,13208904684753610670127),(871,990912329109028979),(872,15906513073),(873,1117016414861123641),(877,157233854013466),(878,193522167455824),(879,224306009833544),(881,30830486416546749686562822),(886,3514703),(888,3514715),(894,3514711),(938,119857237205085),(953,1139544861244612796),(954,102816753819802),(971,8892344068353730928655),(983,100066162573335),(991,136354475475033),(999,1135030266030686301),(1070,13893189833),(1072,9335137990317962666160),(1077,1666395090958639154),(1079,842273747645841542),(1090,3481959),(1094,1135039612819210412),(1099,1585329197751664657),(1100,842273747646120104),(1109,121504357154906),(1112,1139513522008596634),(1113,3514721),(1114,3449143),(1118,102814874558598),(1120,1013431426891784399),(1121,139103322218696),(1124,3481903),(1128,3357681261970483920902),(1135,9150404784419448447030),(1141,1117015865104736310),(1146,213310893555784),(1149,120409073901718),(1151,102815008776326),(1152,102815008735371),(1156,1139534415481421978),(1158,2892111),(1159,3416411),(1169,2039922),(1179,8265123215508995563547),(1186,127007553347719),(1187,596758434119240261596547211430),(1189,3449203),(1191,119860660584586),(1192,76171477306276164394156204),(1194,76171477306276163790143656),(1196,986399381686542483),(1197,986403780940742794),(1203,819742553691848843),(1205,990912328639299788),(1206,1918659564040838266886),(1207,1918673076490464280582),(1210,3416435),(1215,100615985488010),(1216,806231754809622662),(1217,114363102060679),(1220,65893947393870761792094364),(1223,990912328639144095),(1225,132505379938511),(1228,13208332681418425950255),(1239,139100906021032),(1242,990912328639144083),(1244,3481963),(1245,136904298930380),(1255,3416427),(1259,1630371792168960074),(1260,132505044328583),(1262,120410483581133),(1264,1630366293939535914),(1271,1085491220020134095),(1276,16912359533),(1286,11409866798),(1289,1892472),(1293,1135039612819579088),(1297,114363102093451),(1302,1630371792168763434),(1315,132506252337354),(1316,1585329197751697487),(1317,123709622444234),(1323,891425031574052344718489616454),(1326,1288079524898267165),(1333,1135039612819472588),(1343,8080516178031825715357),(1353,1139544860908806301),(1354,157233854013454),(1362,120960977616923),(1372,132506990485703),(1376,76473450488742895968469198),(1379,130305953980587),(1382,199018182058061),(1393,1135039612752502985),(1399,1540294299177181203),(1402,1139547609687875765),(1418,9335174029560409325768),(1422,13651153627726985224245),(1425,13960339531),(1432,114912791191690),(1437,114363102470279),(1438,1540294300586934294),(1458,136351656902713),(1464,102816485294234),(1471,120407194804371),(1475,120960977551507),(1476,120411087610010),(1479,1080950780377014302),(1490,8264857502583775559738),(1493,1135011021960126620),(1494,98416425255046),(1495,120410416431258),(1508,120410684514451),(1510,100065759912075),(1514,138554640031945),(1518,128108541304966),(1519,126458401448070),(1522,1504258905759932430),(1525,1540279456575709215),(1526,131957301805227),(1530,113260301246479),(1535,8855364983771751915550),(1537,1892466),(1538,102815008759955),(1552,1135039612752101545),(1557,1035927977571672118),(1559,1139544862250991788),(1566,1139540462124204220),(1568,130304208887976),(1572,1085491220020134100),(1579,1035941174596657182),(1582,12322888965331215573009),(1588,1117024664621293736),(1593,927825092632322126),(1595,16643792985),(1598,119860660609162),(1599,1135044011469701289),(1600,100615985512595),(1605,8855364996965891448886),(1606,7600878300365559554063),(1609,23575750664013640577925126),(1623,114363102224523),(1629,1035947774955307142),(1634,13577366654731688927280),(1636,1139513522210095258),(1640,1008926177123631179),(1641,1085494517682217105),(1649,1837537373954220104),(1656,123709756661965),(1657,1751930493697449994),(1659,1013430876934668495),(1661,9187577559522083152025),(1665,891425031574052344718489354278),(1668,1823983689688825871),(1670,1085495068646301872),(1678,1010267275345448851108805279782),(1680,11812552750),(1685,9298001285247925452954),(1686,11812519982),(1690,1116971878935371792),(1692,1121528812259319953),(1695,113259361722383),(1699,981884780364947479),(1703,134702188298408),(1706,1135039612819316912),(1711,98967926169768),(1712,13208386727914703872047),(1713,28110587807869520008265734),(1720,842273747041992855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568015 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfc1a6811912b5 0x2172086c00f16e2 0x2eba08cc22d06fa 0x77408c412586fa) (w 0x15e208cc5a5038a 0x37c426857f024a 0x12044dc85170d26 0x1f8c17a87ea824b)) (q (w 0x3e4057856682eb 0x145c349812501be 0x1f9206fc81d03ba 0x77406f812582ea) (w 0x99c00740df8232 0x5d6134800e8233 0x3a0d4c26b001d 0xc3400741ab861e))) (q (q (w 0x716138800e8387 0x3a09ec13d001d 0x4bc007413b8276 0x4e609c800e825f) (w 0x3a09ac135001d 0xbbc00741cb85e6 0x4ae095800e83a7 0x3a091c123001d)) (q (w 0x49c00741318262 0x75617b800e824f 0x3a0ebc2fb001d 0xbe400741e185fa) (w 0x7b618a800e83c7 0x98a0fbc2ff001d 0x1440f441f980a2 0x7ae0f5800e83d3)))) (q (q (q (w 0x3a0f8c1f1001d 0xbb4007420184da 0x7be0f7800e8407 0x3a123c313001d) (w 0x23fc007424d85e2 0x95e3ba800e84a7 0x3a12dcaf5001d 0x26d4007425d91f6)) (q (w 0x286050800e84c3 0x3a131c34d001d 0x144352426786ce 0x9ae0288ba484d3) (w 0x3a136cc05001d 0xef400742718cae 0xa0e44c800e8503 0x3a155c989001d))) (q (q (w 0x332400742b792b2 0xb0e1f6800e857f 0x3a14ac295001d 0x22f400742c7935e) (w 0xb5e21a800e8593 0x3a16cc901001d 0x34ac00742db888a 0xb7e225800e85bb)) (q (w 0x3a170c451001d 0x9bc00740fd81fa 0xb964c7800e84df 0x3a0b1c163001d) (w 0x29fc00742e79ae2 0xbb61ff800e85d3 0x3a0a8c151001d 0x1004007428f851e))))) (q (q (q (q (w 0xbc61d5800e85df 0x3a179c355001d 0x1ab400742f788ea 0xb3e167800e85f3) (w 0x3a17dc38f001d 0x2a4c00742098412 0xbfe22a800e85fb 0x3a000c0510001)) (q (w 0x115c007419f833e 0xc265b8800e8607 0x3a11cc239001d 0x14c007430d8912) (w 0xb36166800e80a7 0x3a0c9c193001d 0x144183430f90de 0xc4e214800e860f))) (q (q (w 0x3a09bc051026d 0x14408e400f9162 0x1460288066823b 0x187425a8a491029) (w 0x1c5c29482d306fa 0x1fc40d81dd0252 0x117a033c0df0b4a 0x32c19f80f901ca)) (q (w 0x1f8441e88270db6 0x1a4c40e80670ff2 0x7c41ae86fd0a2e 0x12d407e406781be) (w 0x1ad42bc8a4906fa 0x1c5c08181070afe 0x207424089b90252 0x183403380dd024a)))) (q (q (q (w 0x19e06f81dd0b4a 0x16a203fc30b0331 0x1d3c2c181fb02ae 0x30ac2e540dd8252) (w 0x22606080890116 0x1fa045c0dd04d1 0x3e406fc30904e2 0x1a4c3f980e58db6)) (q (w 0x19e3ed80670a2e 0x9fc06585ed1041 0x1f6c40c881d0c5e 0x109c16740fd80ce) (w 0x1f12081c30d038a 0x41e3ff880107de 0x2002134ca2d10a9 0x9a42f680cb145a))) (q (q (w 0x2064134c4811372 0x1b6c266881884ff 0x2ebc1e580f907a2 0x1f6c40e827f06fa) (w 0x3f40ee85170d26 0x3da07ec0671246 0x1f6c06588190bda 0x6c207bc4910416)) (q (w 0x3f407b420b847e 0x3de033892300ce 0x1f6c40c80e50229 0x248c28b86931042) (w 0x3f607b80670c5e 0x41e083812f01bd 0x41e08380e50fb5 0x41c3fc80e50fc1)))))) (q (q (q (q (q (w 0x4a428b87170d26 0x19c49180fd01ee 0xfe223803e80cf 0x2f60ee80bd0d3d) (w 0x14072c1f10d51 0xae207ec3e901ef 0x159c3ed41078522 0x72c12681070162)) (q (w 0x6d40f580fd01f2 0x18dc06c411587d2 0x4bc3e4803f01de 0x4a43be811501fa) (w 0xfe34f81dd103a 0x120444284ef1079 0xfc42188270d3e 0xfe033881d017a))) (q (q (w 0xc3c004813b03ed 0x283205ec12d005e 0x209a06cc3e9036a 0x364421883d09de) (w 0x1a7c40e8481110a 0x180c033803f017a 0x2a40d8403f80ce 0x212c232882e80cf)) (q (w 0x90447584690fd2 0x2a443084ae817b 0x6ac1d381990726 0x18c426040d983e2) (w 0x200446f85c481fb 0x1bf405e41159856 0x79c3ce427f86ba 0x20542bb848d0afa)))) (q (q (q (w 0x79e0ee83c50fb6 0xcd2148c6310311 0xc564c989d913ba 0x108c40c800904fe) (w 0xfc167840f084e 0x9fe29585a503e2 0x66421185d306c9 0x2b0218cc067062a)) (q (w 0x664054857b0c7e 0x82c4aa432d8bce 0xd9419685010c62 0x4bc12680bd081e) (w 0xd7437e81290e2e 0x9fc09d80090632 0x14c29585a503e2 0xad43fc420b807e))) (q (q (w 0x3e428b86930416 0x35c425420b84fe 0x98425a83f308d2 0x32c15d40d7814a) (w 0xa8406b87f90fc2 0x77401f830d02ea 0x35e105820304a2 0x27643428251031d)) (q (w 0x35c00282730406 0x3da0c7c03f0416 0x14a442540f78396 0x35c0c780f684c3) (w 0x19c16d40d78416 0x72c10180d7038a 0x35e01f81f10416 0x1f6a07bc0fd1031))))) (q (q (q (q (w 0x3f634987f30db6 0x63e029830900fd 0x145a0e2c1ab0331 0x7dc105c0f901fa) (w 0xad61508d2084ff 0x35c2d2827f0352 0xc7c22e40d7807e 0x264c5ef83cc84ff)) (q (w 0xb60168b89062a 0x7745d7837d0459 0xfc06b8923031e 0xfc13a8188845b) (w 0x186a116c22d025e 0x21842db8b870752 0xafc0cc80a90aca 0x116218ac1e31246))) (q (q (w 0x109418a800518fe 0x98c354895b014a 0x3da18cc0531246 0xc640548d5f052a) (w 0x1aa40528425062a 0x14c131818f12b6 0x8b406b803f1246 0xcfc30b84a4831f)) (q (w 0x159c36d80af0fea 0x1f6c28b869309f6 0xfc491818f01f2 0xf02057c22d01ae) (w 0x2bc30180d7805e 0xe4c15b86a8831f 0x8b61d381f101b2 0x8b4147c28f0451)))) (q (q (q (w 0xae218ac603073a 0xcb64aa8951035e 0x7c4354820102c6 0x58e18a860303d6) (w 0x9441a582d51089 0x20840fb8229036e 0x11ec4a5831502c6 0x70c07b41638c06)) (q (w 0x7dc0f18d5f01b2 0x58c11e80a90506 0xfc0c786030d3e 0x7fc1864163815e) (w 0x2bc0b1813b1a42 0x1a1419881e6831f 0x1a4c07c824d1abe 0x9c24089b90a2e))) (q (q (w 0x2a40b1813d0276 0x2bc01f8603031e 0x63c054823d0626 0x7520dbc03f015e) (w 0x6dc07b41e78602 0x4ec013812f031e 0x2bc01f8163027a 0x17e2013c0af0d3e)) (q (w 0xdd4696403f82ea 0x1fec17a8800815f 0x11a4305868881ef 0x18bc4a787db066e) (w 0x2064410881d05fe 0x262097c5a5004e 0x206c29180b308ee 0x1fcc40a88170fb6))))))) (q (q (q (q (q (q (w 0x4a438b85170d26 0x18bc157835d0dda 0x140c46880bc8133 0x20ac0d18477022e) (w 0x2643f288370ffa 0x145c34985a5004e 0xd7437e81290e2e 0x12742b34099825e)) (q (w 0x20e401e80b31492 0x1fa43ff84c3105e 0x1c5c3768099109e 0x145c094835d0d26) (w 0x26640c812f004e 0x26405ec4e91041 0x44204cc819004e 0x1e46a341119916))) (q (q (w 0x1e61ae85670de2 0xf6c20c83e5106d 0x2c05783370466 0xd42338cbb129e) (w 0x4a40658a9502da 0x1f12097c5170d26 0x21ac0808251001e 0x252c17f812f0fee)) (q (w 0x20c000416388f6 0x324615841910d6 0x5a401c8d470186 0x58c03c81670db6) (w 0x11ec4a585170d26 0x20e1db851f0fb6 0x19c428e81f3112d 0x30c06487fd1926)))) (q (q (q (w 0x1b6c0b480391a8e 0x145c349807902ce 0x1f0a01cc1290e2e 0x12d425e85d505fa) (w 0x14a420c8025094e 0x20c07c80390fbe 0x1e61db89230a3e 0x14a400785c305a5)) (q (w 0x77423d894b0f96 0x1f2c0f681d71052 0x20dc1c488348107 0x19d43fe40c3904a) (w 0x40404180b3108e 0x73423384630186 0x1bb437e86f10492 0x4a41ae86930e2e))) (q (q (w 0x2ce49180790a2e 0x24c01b80dd03d1 0x1bb44dc81210d46 0xd7424089230842) (w 0x2ffc3ef83fb0776 0x2cc3f287dd0fc6 0x24e013809900f2 0x1a4c059c0f90399)) (q (w 0x1f6c1ae86f10a2e 0x9c049892300f2 0xdf411540798132 0x14a417a89d703ba) (w 0x26e441b88351076 0xe0c35b40938902 0x119c231827d03f2 0x167c43589d70b8a))))) (q (q (q (q (w 0x43c3fe8c2b1002 0xe428f8419025e 0x26e417f83b70126 0xe623d894b0902) (w 0x14a41e88b230ae9 0x1f8c3f5836d171e 0x9c01c84811372 0xe604c892300f2)) (q (w 0x45c049c535026d 0x20c425f8529007a 0x1a4c428883b109a 0x26e41ae86ed0a2e) (w 0x1a8c0f440c38902 0x132407181fb11ea 0xf417a857f0682 0x20dc41a83d31492))) (q (q (w 0x1c5c28b8693104a 0xd7437681290e9e 0x37634386b48193 0x126422f83b90021) (w 0x32c54a810f0226 0x12ec2fb81cd0832 0x1bc406180c90ae2 0xd7408886930dfa)) (q (w 0xe449182650a2e 0x4604c802700f2 0x3e449b8251001d 0x1fe449186db10d6) (w 0x4440c40399066 0x6640d582da8023 0x159c07c8cbb00ce 0xe844ec82ea80cf)))) (q (q (q (w 0x19a03cc1ed0472 0x23ac32e40678196 0x1f6a04cc7c50fee 0x169403c809900ce) (w 0x4402982ff004e 0x118405187f280cf 0xedc3ed80711246 0x1e4033881880f3)) (q (w 0x2f4033c011004e 0x6ec0764079804e 0x208c2b883d1129e 0x221440b881b078a) (w 0x19c01382ff0902 0x206403c89230022 0x20540fe881a80cf 0xd7437e88210fe6))) (q (q (w 0x4da03cc0670fb6 0x1e440c4099883e 0x295c07d873680f3 0xcfc2948663023a) (w 0x20d46a38a95022e 0x221437e87f7104a 0x145c34981cd0902 0x120a051c35d0de2)) (q (w 0x9040f9867100da 0x44c080808308ee 0x1c5c0518419021e 0x73407c86fd0252) (w 0xd7437885170d26 0x20c01c883c8107 0x1a4c30685990fb6 0x248c23d894b0a2e)))))) (q (q (q (q (q (w 0x18342cc80a28073 0x2642d640839246 0x20541e281a3022e 0x26e428b86931046) (w 0x1fcc04189230902 0x24a01cc0390fb6 0xd2c0d1811719a2 0x1fe43f08833104e)) (q (w 0x120434989b90072 0x9c03c89230a2e 0x6fa008c0670022 0x35c0084039805e) (w 0x2214282882480cf 0x22a03cc81d0902 0xe14090803d0a6a 0x1bb428b8693102a))) (q (q (w 0x207424089b906ba 0x193a041c3e90016 0x24a041c08308d2 0x20bc1308385007a) (w 0x1bb428b86930106 0x207424089b906ba 0xf603c83e90016 0x1f8c3f484ef0fb9)) (q (w 0x20742408885007a 0x20940b087a0807b 0x96420a822480f3 0x14d433886650dbe) (w 0xe1423b81a30a06 0x145c3498079102a 0xa3203cc1290e2e 0x4cc005807908d2)))) (q (q (q (w 0x9c01e88210066 0x1382019c0670022 0x68c09b806d0686 0xd2c66888270a6a) (w 0xcc3f0883d1066 0x145c24086931372 0x4434f802700ce 0x3b40dd83cc804f)) (q (w 0x180c01340338a52 0x91c16140118022 0xf0c09b40278332 0x9201ec3850a52) (w 0xac0084067897a 0x1b6058825c8057 0x4409c8c7702b5 0x17405b40799032))) (q (q (w 0x30f2041cc7d0796 0x2bc63e80830da2 0x156c1e540839976 0xf4437886b901de) (w 0x1f3c022835d07e6 0x934041812301f2 0x253c65d801d02e2 0x4403c82ff08fa)) (q (w 0x2c413f408b9032 0x1bf422681710f7e 0x1d541d7409386ba 0x169404982391042) (w 0x22c094871700f2 0x12f428340938022 0x8ec41c882f0fa6 0x1bc404980f90246))))) (q (q (q (q (w 0x44045807906ba 0x206403c80bd1032 0x3543df856a8117 0x20cc13581710162) (w 0xe6017869f0072 0x24e41280670f95 0x34b40c680a9033d 0x207418184a5141a)) (q (w 0x1a7c022809307be 0x4c400480db036a 0x16c07c8123026a 0x1844253405b8072) (w 0x221420c849f0a72 0x20cc240869f0a52 0x210c413883d067e 0x4403c803900b6))) (q (q (w 0x278428a40398116 0xb3c24083511372 0x245d681dd16fe 0x2c4295812d068e) (w 0x5c400b8baf06fa 0x260a02dc0110272 0x12b425a805b009a 0x4409c8171002e)) (q (w 0xc345e4895a809b 0x4409c810d059a 0x16e01c8923009a 0xf6c1a8865318e5) (w 0x256c12e840f0162 0x13402d8003089a 0xa7a026c0110272 0x774171895b081e)))) (q (q (q (w 0x4e4086834b059a 0x20f4413833f0ff2 0xe4491835d0dfa 0xae02680110056) (w 0x5c44a7801d1975 0x11ac127401d85fe 0x16e0b88010809b 0xc4067830d05f1)) (q (w 0x1bf4026805b0162 0x44015801d06ba 0xc202dc0391246 0x5c40588923009a) (w 0xd7402d86fd089a 0xac0088039003a 0x4409a80828063 0x20d412183ca809b))) (q (q (w 0x7741dd802507a2 0x1343e7892308fa 0xac01c847d049a 0x44018812301f2) (w 0x1e607c816480b7 0x248c015803100b6 0x93402640318072 0x136008801d08fa)) (q (w 0x20cc02687cf0049 0x7409180f90062 0xe449180110056 0xd7c03180968023) (w 0x1bc406680bf018a 0xf6c05d82250dda 0x106424f835d0696 0x209c19f88330ff2)))))))) (q (q (q (q (q (q (q (w 0xc40088923107a 0x180c01c860d0056 0xf7425740118072 0x2cec19a402b89ba) (w 0x108c2564031828a 0x33c4018403989b2 0x4b406f852b0206 0x40a018c0110072)) (q (w 0x1ebc219404d83e2 0x16e3f9818116ca 0x7da031c5ff0fb5 0x13406f408b8ba2) (w 0x902049c5a50a56 0x14941ae84610dfa 0x13742578393074a 0x149204bc95b081e))) (q (q (w 0x22aa04cc4af1662 0x28e25a881d050a 0x2c4057c31f08bd 0x2ae411383790042) (w 0xb444aa865114d6 0x19e416e81950146 0x118404c84df09b6 0xc041ae86fd0482)) (q (w 0xe4248851103c6 0xc04b895b081e 0x24c0f580110062 0xc4ad85d10b4a) (w 0x22c2d280310126 0xc4049800312b6 0x80c2fc40218b4a 0x22e2df84808073)))) (q (q (q (w 0x7740a1409383ba 0x28e1808288812f 0xbd441d40b783c6 0x73c69640bb906a) (w 0x20da05fc88d12aa 0x15fc2c740bb8176 0x18c0ae80fc8187 0x11b4230845d0fb6)) (q (w 0x31f42c988c3066e 0x841ae85170dfa 0x18e2d2801103e2 0x205c3f98a5d0f91) (w 0x3161ae867b0472 0x1f6a064c1a9057d 0x18440a40c5818a 0x312030c35d0dda))) (q (q (w 0x3240cc80210362 0x182062c1eb0b4a 0x66403180c5047e 0x1860f585a50192) (w 0x84031c1f11975 0x125c4fc8578818b 0x23c33886f30656 0x1b6c54a83db006a)) (q (w 0xd7437e867b0196 0x1f6c40e84811372 0x2c2c983370fe6 0x1840ee85a5018a) (w 0x45c40a40358042 0x34b2062c0cb060e 0x2002062c0c50336 0x312061c7f70186))))) (q (q (q (q (w 0x30c28b835d0cf6 0x1840ee85a5103a 0x3a2061c021006a 0x1fac3ee87df171e) (w 0x206c6628822819b 0x4a43a7881d1042 0xd406680c30466 0xd60ee802100c2)) (q (w 0x145c33d80c50fe5 0x5243ed80a906ba 0x8406481990152 0x1694008803503d6) (w 0x205419c879c8043 0x103c40d87db0fe6 0xb6c0d4829306ca 0x18c4054822f0332))) (q (q (w 0x14ac01a8021017e 0x37c2d2801103d6 0xd607b87fc8043 0x18640a85090f39) (w 0x1ffc40080850ff9 0x861058020810b 0x2fe27d811b0acd 0x117a061c5cf0acd)) (q (w 0xc7c04d40c581d6 0x1f8c1ab87dc8137 0x2ebc1be80488193 0x4467889bb03b2) (w 0x126010829d139e 0xd406e84650835 0x121c0c2809909ba 0x103c1ae86fd0cf6)))) (q (q (q (w 0x4340ee826312b6 0x118412040d58022 0x35405c80ae81b7 0x4340ee84dd006a) (w 0x256c20780db0132 0x124131835d0dfa 0x137409280110042 0x103c0ee80db0132)) (q (w 0x1bf4024895b021a 0x126131801106ba 0x44010802d0609 0x17ec2b18678805b) (w 0x36c0f182571892 0x109405281990dfa 0x1aa4054835d081e 0x14c016831912b6))) (q (q (w 0x4401082630092 0xccc67b402d8416 0x230c1568b1508c2 0x844a78c7d066e) (w 0xb41ae86fd0022 0x32c062404985fe 0x2ec09280350832 0xd617f835d0dfa)) (q (w 0x12401a81dd01bd 0xb40494035805a 0x9441bf4035806a 0x25d401a804983ee) (w 0xd6105802d053a 0x26ec3128621023d 0x101c67d81868127 0x96c29282fd0332)))))) (q (q (q (q (q (w 0x6b41658186815f 0x13ac29080690ac6 0x88c05784f31186 0x14c00880210126) (w 0xfd450d4053806a 0x54c525405d80ba 0x1761fc805d13de 0x440108053005a)) (q (w 0x25c06f4035806a 0xb4034c29d139e 0x32405f80f9006a 0x440168053006a) (w 0xf6a010c0211246 0x944167840f063e 0x1b04369806d054a 0xc400887f30a2e))) (q (q (w 0x8409c85a50a56 0x134c06883da805b 0x934041822f0316 0x253c23e83370396) (w 0xbfc00e817b0da6 0xb42d280210022 0x208418f8372805b 0x5ec1ae86fd0f66)) (q (w 0x8400887f3005a 0xc7412b85fa805b 0xf344c1836b0502 0xb9448488c10cf2) (w 0x5c4491801704e2 0x840088177003a 0x9dc4ad4017805a 0x5c016892304c6)))) (q (q (q (w 0x5c034401d8042 0x5e0168923003a 0x2ec20c818b07b5 0x774126808300ba) (w 0x11f4491817b066e 0x4e409a8011129e 0x1e400b802d0042 0x5e01080170272)) (q (w 0x205c3e480291045 0x5c491401d902a 0x4f40044017805a 0x109430740218276) (w 0xa24014c4dd1212 0x33c45f682d70602 0xc3c0fb830d0022 0x5c34f802f025a))) (q (q (w 0x18a016c0170c06 0x6641858031805e 0xb400882090356 0xa2400b802f05ae) (w 0x1a7c01782d70602 0xb600b8603002e 0x9c21280a9072d 0xc3411789090356)) (q (w 0xb5c18781f719e2 0x4400b802f025a 0xc60188016804f 0x8f401ac28303ed) (w 0xc4218856d0b76 0x441fc8017004e 0x14e3018016804f 0x1732013c02d004e))))) (q (q (q (q (w 0x26456386470c46 0x256c00884dd095e 0x28c16b402d83e2 0x14ac026802d002e) (w 0x1aa434f404d804e 0x5c0f8804d000a 0x1a7a026c0df004e 0x13401380170116)) (q (w 0x6d4004405d83ba 0x252c026804880c7 0x5c02e826f08f6 0xd610480348093) (w 0x12600b86030091 0x12044dc802d0285 0x77401380170d3e 0x66412b82b8805b))) (q (q (w 0x80419682270152 0x1a7c4ad86a9013e 0x1360f881eb002e 0x7ac0d7822712a9) (w 0xb4026814280bb 0x1a7c24089b903ba 0xb601380170092 0x75c0fb8bab051d)) (q (w 0x14d401e404d85d2 0x205440b83850346 0xd74376867b1036 0xf63ed84811372) (w 0xb42188035009a 0x44024869f004e 0x9e00b8603002e 0x159a016c02f1975)))) (q (q (q (w 0xd7433d8169001a 0xbc04d8820801b 0x2214013813b061a 0x50a024c0170902) (w 0x12044dc80490062 0x12600b869f03ba 0xc342fe802f12d5 0x4409d84dd0ee6)) (q (w 0x1a6013824d002e 0x85403480310079 0x5c00880490d3e 0x129403087da807b) (w 0x3e409d830d005e 0x12401e805d004e 0x18c4196405d802e 0x3242b380610162))) (q (q (w 0x1a7c01e805d0062 0x5c0f581cb0092 0x17e2018c02701f2 0x1fa01ec11903a6) (w 0xf40ea80498356 0x5c1048031004e 0xf600b869f0022 0xc401e81e70511)) (q (w 0xc41598a0c807b 0x5c34f8017007a 0x8240e281d4807b 0xcf402c879c80bb) (w 0x2042e28acd0c52 0xf1400685d70972 0x1f6c40d88211046 0x4a43b880f90602))))))) (q (q (q (q (q (q (w 0x252c24089b9110a 0x9c0ea869f08f6 0xc401e843100ba 0xad2006c011002e) (w 0xc401e800d0232 0x5c2006c053002e 0x3400b81f112fe 0xbda018c1f7004f)) (q (w 0xc418782d90562 0xc6006801707aa 0x1a7c01781070039 0x72c126897f061a) (w 0x48c09c80f903d6 0xc409a813100c6 0xb200ec017001a 0x2832016c1350272))) (q (q (w 0x4d40988063003a 0x7600680170062 0x7841808177040d 0x134410800d0d3e) (w 0x9c2188011006a 0xc3a008c017003a 0xf5400881190026 0x4600e800d002e)) (q (w 0x4409c802d00f1 0x180c00b869f001a 0xfac206400d802e 0x34b411f879d1032) (w 0xafc14440118366 0x340f580110332 0x4640e81e30602 0x1ae447584190b81)))) (q (q (q (w 0x4e1ae86fd055a 0x19641788029016d 0x32c0398566802f 0x18bc3f987db102e) (w 0x205a00ec3010512 0x1f6c013c7f314ba 0x740f140298f92 0x15ba008c011002e)) (q (w 0xf342a4837107ce 0xc3400bc1b9069e 0x300c006852f0022 0x760b58011801a) (w 0xd7433d800f0051 0x7c400886a90512 0xaa016c1e30602 0x1f24013895b084a))) (q (q (w 0xd7433d81f1001e 0x4418087db0512 0x205a007c02d003a 0x4640a88230a8e) (w 0x34601800f03c5 0x31a4102400f83ee 0x6e41a78945032a 0x76006830d04e6)) (q (w 0x3c00e81750071 0xdf4134402b83d6 0x206405e82b7103a 0x812016c7db03ba) (w 0x12b2018c3490ac2 0x16c01440358cf2 0xd7433d8031006a 0x6cc015802d014a))))) (q (q (q (q (w 0x740f581750332 0x3400782510406 0x80c0f58076803b 0xae10181eb007e) (w 0xc9c15d817f16c9 0x33401487f30196 0xd7433d82730d52 0x7401585170d82)) (q (w 0x3c12881dd03e2 0x20744ad80108053 0x740158029014a 0x300c00781f103ba) (w 0x52c346400f801a 0x3e00780de8023 0x7617d83090331 0xd3c2a483230799))) (q (q (w 0x150c69640298372 0x11a4204402b9aaa 0xb641188190d02 0x23ac3fc84cf0811) (w 0xc63ff88010f8a 0x251c2d985410799 0x89c5d7838d0892 0x3c297802b001a)) (q (w 0x4042de4035801a 0xb441c87d30832 0xc43ed8593066e 0x7ac0ac8199052a) (w 0x150407640318602 0xd401883f90b26 0xafc014830d03c6 0x14bc00681590332)))) (q (q (q (w 0xc340ba81eb001e 0x340ac81990052 0xc629781eb001e 0xaa01ac0a91841) (w 0xd40cc81c30522 0xb045f5402b83d6 0x19e462484610fe6 0x394212802b15c6)) (q (w 0x344ad80d9081e 0x1f6c0f881eb001e 0x5640cc402b8062 0x1fd201cc1eb057e) (w 0x20e201ec8010cd2 0x81c42a882f016a 0xc043ed802b0386 0xe401a819903c6))) (q (q (w 0x7ac006800f0062 0x205c05a88148057 0x157418d40398fb6 0x205c0808164807f) (w 0x10bc3f0404d8f92 0x1662c787f680a7 0x1812026c04d00a5 0x16402687e9082e)) (q (w 0x6e401f88c3062e 0x192425a830d0afa 0x6646a7849302ea 0x3c0068159045a) (w 0xc429781eb03ba 0x208a026c02b0406 0x6640ba80e50072 0x7ac006800f006a)))))) (q (q (q (q (q (w 0xae018804d0056 0xc2415085c91aa9 0x3c190801d03ae 0x34601802b001a) (w 0x1fe4475810a801f 0x1b6a00ec6070fee 0x11843f980cb0022 0x17cc0a2816f0023)) (q (w 0xedc298801d185e 0x7ac07c801d8fb6 0x5c186813b049a 0xae006800f0a5e) (w 0x1f7c3f584c70049 0xd63e480c30063 0xc34093813b0056 0x3e4297800d002e))) (q (q (w 0x17e401a402b801e 0xc3409d81270056 0x7ac07c800d002e 0x5e297800f049a) (w 0xd7433d80bf01cd 0x3c00b80f90fb6 0xae27d87da802f 0xc340dc8029094a)) (q (w 0x3c07c800d0276 0x1fe201ac0170a5e 0x32c35d87c500ce 0x15142c540398ace) (w 0x8541fc8395076a 0x9d412681f10312 0xd40f581590332 0x14bc014830d024e)))) (q (q (q (w 0x136007800d002e 0x52c48780430d71 0x1b6c065868b0d1a 0x286a021c7cf0fe6) (w 0xa5a029c3cd0a82 0x27bc2fa818701ea 0x1f6a02cc3f900a6 0x25402680590086)) (q (w 0xa40cc830d024e 0x3e4006827502b2 0x3c0e5824d03d6 0xa601a80170a5e) (w 0xc5c18681b9007d 0xe201fc00d024e 0x66401f80f9017e 0x7ac006802902b2))) (q (q (w 0xd4007852f002e 0x5c03d81bc802f 0xa401a800f01f2 0x1f6c303803c802f) (w 0x3e401a8029002e 0x5e0068c03001e 0x205a014c2fb0091 0x3a01ac8230462)) (q (w 0x5c09f40218042 0x22010c021001a 0x4ec09e8039827e 0x4ac01c403d801a) (w 0x181c018403f824e 0xc0401480850f92 0xbec00e85f88053 0x5c010803f0052))))) (q (q (q (q (w 0x76006800f01f2 0x1fdc2bf84c70515 0xc430387fd1002 0x208401f801d0f92) (w 0x5c00780f9001a 0x2cc007401d8042 0xd74378867b0042 0xd7437881bd003a)) (q (w 0x3c07c8021003a 0x16c45118008803b 0xa840d581510142 0x86006813f1a42) (w 0xfe402980110a49 0x3e418087db005a 0xaac0aa8a0c8023 0xf401082c90022))) (q (q (w 0x74007813f1042 0xaa008c00d002e 0x3c07c8d210c62 0x300c0088017003a) (w 0x18040068609001a 0x7ac01c400f801a 0x3c0988135001a 0x4413881928023)) (q (w 0x300c007800d0326 0x32c162400d801a 0x100c2a885a1001f 0x206c3f981a50d8a) (w 0x1204442862f0fb6 0x3a008c81d001a 0x1b140d282f50aa2 0x1204442881b1046)))) (q (q (q (w 0x20743ed87f3001f 0x15a008c00d0022 0x31c4b782550bb6 0x128c2d082c50112) (w 0x1fcc36281a50aaa 0x22143ed881b1042 0x5e23d894b0902 0x7946818cf30e5d)) (q (w 0x6642d081c1058a 0xf140d280411332 0x16643ed881b0fe6 0x183424088850c5e) (w 0x76008800d0b4a 0x8612a82bd0545 0x14a433781a10321 0x22406381e503be))) (q (q (w 0x1204442829b064a 0x22d40d280211296 0x19c468e402188f6 0x22406381c703ca) (w 0x252c14d865f064a 0x22140d2853b08f6 0xc4420140298902 0x8402f8bf50f3a)) (q (w 0x3440d8821034a 0xe8c6b140218fb6 0x413d84b90bde 0x54251402b8122) (w 0x5a401d802b034e 0x1df41ae867b0536 0x20423d894b0b8e 0x4a43b88481110a))))))))) (q (q (q (q (q (q (q (w 0x9ec67184b8802b 0x8bc00086710ff2 0x540358065191a 0x237c2e380810122) (w 0x4544008c2b0ffe 0x252c01087fb0fae 0x120423d8771110a 0x74008800d0252)) (q (w 0x69406582a88003 0xae006847b116a 0x14ec68181c90d21 0x34e43d2402d834a) (w 0xc6037805f1052 0xb2014c5290051 0x342439a802d8a52 0x18342cc802b04be))) (q (q (w 0x11ec45a8481110a 0x18342cc8029001a 0x3104177402b801a 0xff412285b90422) (w 0xc441487a50332 0xac302806f00be 0x77c03a402b801a 0xc632f8325038e)) (q (w 0x165c256840f094d 0x1f84106857509c6 0xf443cb837d06da 0x221407f8033079e) (w 0x1fac00684811372 0xc462b87e30a52 0x266419b835b163a 0x1fac29481a51ac2)))) (q (q (q (w 0x22144a5802b0fc6 0x1664006848108f6 0x44000860d003a 0x461fe80328003) (w 0x2072000c0010fe5 0x760ce8513046e 0x18bc0d5814d002d 0xac007881c8057)) (q (w 0x400687f30fb6 0xae0d28512801f 0xc624088c90441 0xb2019c0c10c29) (w 0xcc03586710e6e 0xdc30681a50b32 0x2fd4008879c805b 0x22142cc802900be))) (q (q (w 0x8430687db0902 0x46006881b001e 0x197c00b802d0fb5 0x22d424088850056) (w 0x1c2010c62f08f6 0x96c014806f0676 0x1664006860d0fb6 0x18bc01080170466)) (q (w 0x3c000881b0022 0x181a000c7f3001a 0x1fcc3ed800101f2 0x7840e082c68003) (w 0xaa412881dd058a 0x87a007c5170d82 0x9e4007801d046a 0xcc15482a71a12))))) (q (q (q (q (w 0x3e28b86b10d82 0x4a43a783b30a65 0x10cc15e8a128023 0x1ac032896d04aa) (w 0x5e006819d02ba 0x2b421d83590cb5 0x23c577843308b6 0x160c2c08017011a)) (q (w 0x3c10d821d0022 0x3e4006835d0dfa 0x4303881d02ba 0x460378814801f) (w 0x122a007c00d001e 0xdbc1ed858b08d2 0xf340d583370692 0x208466983fd0332))) (q (q (w 0x10402f862f0f3a 0x181c0ae800d0c02 0x4006800f0022 0x3e3f987db0c0a) (w 0x1f6c00886050fb5 0x60c40c4011801a 0x205c01380230f92 0xd7433d805f0f3a)) (q (w 0x7242d34017801a 0x87410c82c5054e 0x2ebc1be857f0af2 0x145c36083b7002e) (w 0xa744e781290e9e 0x3e40ae881d001a 0x208c29886050c0e 0x5e000800f0022)))) (q (q (q (w 0x1ae41ac86450dc5 0x13a009c16d0026 0x205c3ce84190156 0x20ec0778b3c803b) (w 0x20842f688188043 0x1432011c6010196 0x27bc230843f154a 0xf3433c8335066e)) (q (w 0x8c1fc8ae30cb2 0x32c1db80128047 0x72009c06b00ca 0x8c0098a4706fa) (w 0x1804298829b00be 0x44065800f002e 0x1fcc3ed800d0002 0x2007c6090003))) (q (q (w 0x1b3c29240118c06 0x142c5f2837d07a2 0x5600a84a68027 0x15a00bc1ab0299) (w 0x199412888f50bb2 0x140c001800b04ce 0x22cc41081bf0736 0x1374009400b86ba)) (q (w 0x1cc0eb4013902a 0x4c0a1881703ba 0x21c4e7800b1032 0xa7401d86ed01f2) (w 0xf141ae8329014e 0x206c40a800d1046 0x175c1e280148017 0x2fd440d88210016)))))) (q (q (q (q (q (w 0x3c00680010532 0xb7a005c7db0022 0x4b4004830f0276 0xc3c16f4013801a) (w 0x3ca00ac00d025a 0x6043e4834500be 0x206420c807d0f66 0x1bf40068821102e)) (q (w 0x3c00983e906ba 0xbc000800b0022 0x215200ec0010016 0x8e4218839020a) (w 0x2840eb80470281 0x29ac16884f307ae 0x16d419789ef041e 0x2f741a98bdf1a1a))) (q (q (w 0x4c06b83f9079a 0x3400e800f005e 0x1f6c008800b0002 0x2e0bc89668003) (w 0xbe40ee8d3f0061 0x144c0400f8426 0x34007800704ce 0x11ac143400f8002)) (q (w 0xc7c3d9818b02ae 0x430081791032 0xbe40ee801a8023 0x3e008800e8027) (w 0x4e409187550775 0x441b48217001e 0x180c3008001001a 0x9cc0cb81f4801f)))) (q (q (q (w 0x1400ec2df05f2 0x344c082de804f 0x7dc00389808053 0x400d81dd05f2) (w 0x3400882130c02 0x1410980128037 0x3430080110036 0x4409c85188023)) (q (w 0x3e301800f0002 0x4617c81ef07ad 0x1804007800d0012 0x11ac1a883ac801f) (w 0xd7437e818b0f66 0x9b4009c7f31032 0x3e000800f0037 0x3c0b880d30025))) (q (q (w 0x1d54012400f8002 0x4e40918819102e 0x4007801381f2 0x13b440a400f8c06) (w 0xae007816a804b 0x22cc3d981790715 0x1fcc000835d02be 0x2064007882108d2)) (q (w 0x3c30483c0805b 0xb400083d5005a 0x24017802a801f 0xb400781350262) (w 0xec4004400f8002 0x180402a402b85f2 0x3401580090016 0x6e000801b0002))))) (q (q (q (q (w 0x51c40a83e11a69 0x5c40708173008a 0xac00080090016 0xa2005c8190036) (w 0x4005801b800e 0xc00e800c8017 0x2e0058005800a 0x2c3018609037d)) (q (w 0x2064005800107aa 0xa630484108017 0xae0068bad04cd 0x3c465780710855) (w 0xac0038bcd05f2 0x5c4007800b076e 0x2eb416f402b8002 0x2062016c00d025a))) (q (q (w 0x1f3c1e683d10be2 0x22cc5ea817306a6 0xb7a018c0e106ba 0x18040188007013a) (w 0xb4007802b001a 0x157a003c0010016 0x2c0168007076e 0x14c4008801c801f)) (q (w 0x3e005800d001e 0x1efc5b284430045 0x1c010800f019e 0x2c00080b1005a) (w 0xac1ae88b30dfa 0x9a003c00102e2 0xe00680070006 0x1824333804b05cd)))) (q (q (q (w 0xf540148002800f 0x400980010006 0x2e0af88208007 0x6c00080e102e1) (w 0xdf4259400f8002 0x34fc304802500aa 0x4001800f02fa 0x40078c81001a)) (q (w 0x1fcc00587b28023 0xf6c08484988017 0x131c27c80b10de2 0x20740b8835d0832) (w 0x4e41188170f92 0xbb4004800702e1 0x440078001001a 0x261098012800f))) (q (q (w 0x12dc004833703a1 0x540b880b102ee 0x180c003835d0dfa 0xc008817d001e) (w 0x14003c00d0002 0x5ec000800707aa 0x94c002c0030002 0xd43e440078002)) (q (w 0x1e2004c35d0de2 0x3e00080050272 0x7c313862503b5 0xdec67b81990032) (w 0x230c58a833305e6 0x4d400b824b18fa 0xc007817d04a6 0x3400080050272))))))) (q (q (q (w 0xc04980708023 0x2c008800f076e 0x2c01780068017 0x3e40044007801e) (w 0x400281390246 0x4001817b000e 0x1a7a001c9230003 0x460140058002)) (q (w 0x260288516800f 0x4601814f0019 0x434f87f30f66 0x32005c0031042) (w 0x206c06580010012 0x143ed80070fe6 0x4b422682e0800b 0x140bc800a8013))) (q (q (w 0x3409c8008801f 0x2a004c00b0002 0x243436e401182e6 0x205441083e118ba) (w 0x3c40c881b0f3a 0xe0038003001a 0x2440c823b1041 0x1400080111246)) (w 0x14005817b0006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h80 h95 h96 h107 h117 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u53 := (R (R (R Z4074 u32 32) u96 96) u117 117)
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4049,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1089 18),Z2053,(R u127 (R u123 Z3049 123) 127)⟩,⟨(R Z402 u71 71),(R u18 Z1303 18),Z2265,Z3385⟩,⟨Z622,Z1500,(R u63 (R u43 Z2388 43) 63),Z3725⟩,⟨(R u80 Z816 80),(R u53 Z1855 53),(R u53 Z2756 53),Z3875⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z4077 u32 32) u96 96),(R Z139 u71 71),(R Z139 u71 71)⟩,(R Z1153 u55 55),(R Z2089 u33 33),(R u123 Z3100 123)⟩,⟨(R u65 Z449 65),Z1358,Z2307,Z3506⟩,⟨Z646,(R u63 Z1568 63),(R u80 Z2476 80),Z3763⟩,⟨Z926,(R u34 Z1917 34),Z2877,Z3908⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4138,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1215,(R u98 Z2148 98),Z3221⟩,⟨Z524,Z1404,Z2336,Z3579⟩,⟨Z666,(R u43 Z1764 43),(R u123 Z2628 123),Z3808⟩,⟨Z970,(R Z1983 u55 55),Z2920,Z3939⟩⟩,⟨⟨Z309,Z1254,Z2223,(R u63 Z3270 63)⟩,⟨(R Z562 u107 107),Z1455,Z2361,Z3642⟩,⟨Z738,(R u34 Z1811 34),Z2683,Z3839⟩,⟨(R u53 Z1032 53),Z2020,Z2978,Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4056,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1109 82),Z2059,(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u1 Z420 1),(R u82 Z1323 82),Z2269,Z3458⟩,⟨Z627,Z1509,(R u63 Z2398 63),Z3737⟩,⟨(R (R u80 Z827 80) u96 96),(R u53 Z1868 53),(R Z2779 u50 50),Z3882⟩⟩,⟨⟨⟨Z173,Z4108,Z173,Z173⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2112 u97 97) u107 107),Z3111⟩,⟨Z460,(R Z1367 u59 59),(R (R Z2323 u111 111) u125 125),Z3538⟩,⟨Z651,(R u63 Z1573 63),(R u53 Z2499 53),Z3789⟩,⟨Z937,(R u98 Z1937 98),(R Z2883 u55 55),Z3916⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4155,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1229 u96 96),(R u98 Z2158 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u43 Z530 43),Z1423,Z2341,Z3593⟩,⟨Z670,Z1778,(R Z2643 u119 119),Z3816⟩,⟨(R u18 Z985 18),(R (R Z2006 u71 71) u111 111),(R (R Z2935 u59 59) u61 61),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨Z316,Z1267,(R u43 Z2229 43),Z3319⟩,⟨Z569,(R Z1471 u61 61),Z2365,Z3683⟩,⟨(R Z748 u16 16),(R u98 Z1827 98),Z2693,Z3847⟩,⟨(R Z1044 u17 17),Z2029,Z2997,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4063,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1120 82),(R u43 Z2065 43),Z3085⟩,⟨(R u1 Z426 1),(R u82 Z1331 82),Z2276,Z3465⟩,⟨Z632,Z1534,Z2435,Z3745⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1893,Z2799,Z3886⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4113,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2117,Z3194⟩,⟨Z512,Z1381,(R Z2327 u125 125),Z3543⟩,⟨Z656,(R u98 Z1736 98),Z2594,Z3794⟩,⟨Z949,(R u98 Z1948 98),Z2901,Z3923⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4164,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1235,Z2166,(R u63 Z3235 63)⟩,⟨Z541,Z1430,Z2349,Z3613⟩,⟨(R Z693 u16 16),(R (R Z1794 u97 97) u107 107),Z2654,Z3827⟩,⟨(R u82 Z1007 82),Z2011,(R u123 Z2954 123),Z3955⟩⟩,⟨⟨Z323,Z1280,Z2235,Z3327⟩,⟨(R u80 Z598 80),Z1481,Z2370,Z3697⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1837 98),(R u53 Z2706 53),Z3858⟩,⟨Z1063,Z2041,Z3004,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4070 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1132,(R u43 Z2076 43),(R Z3093 u59 59)⟩,⟨(R u65 Z441 65),Z1341,(R Z2297 u61 61),Z3493⟩,⟨Z638,Z1546,(R Z2458 u16 16),Z3759⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1906 34),Z2859,Z3901⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4131,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1192,(R u34 Z2128 34),(R Z3199 u61 61)⟩,⟨Z518,(R Z1388 u95 95),Z2331,Z3574⟩,⟨Z660,(R u43 Z1751 43),(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨Z962,Z1962,(R (R Z2909 u119 119) u128 128),Z3931⟩⟩,⟨⟨Z302,Z1245,(R (R u43 Z2191 43) u59 59),(R u63 Z3265 63)⟩,⟨Z550,(R Z1442 u96 96),Z2356,Z3635⟩,⟨Z722,(R u34 Z1801 34),(R Z2673 u50 50),Z3831⟩,⟨(R u82 Z1011 82),Z2016,Z2968,Z3965⟩⟩,⟨⟨(R Z375 u16 16),(R u18 Z1290 18),Z2242,Z3335⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),Z2377,Z3719⟩,⟨(R u80 Z808 80),(R u98 Z1841 98),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3866⟩,⟨(R (R Z1075 u81 81) u117 117),Z2045,(R Z3015 u114 114),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4050 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1094 18),Z2054,(R u127 (R u123 Z3051 123) 127)⟩,⟨Z406,(R u82 Z1316 82),Z2266,Z3399⟩,⟨Z624,Z1506,(R u63 Z2390 63),Z3726⟩,⟨(R u80 Z818 80),(R u53 Z1860 53),(R u53 Z2757 53),Z3876⟩⟩,⟨⟨⟨Z146,(R (R Z4078 u32 32) u96 96),Z146,Z146⟩,(R Z1154 u55 55),Z2096,(R u123 Z3101 123)⟩,⟨(R u65 Z450 65),(R Z1363 u59 59),Z2309,Z3517⟩,⟨Z647,(R u63 Z1569 63),(R u80 Z2479 80),Z3784⟩,⟨Z934,(R u34 Z1922 34),Z2878,Z3909⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4139,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1218,(R u98 Z2151 98),Z3222⟩,⟨(R u43 Z525 43),Z1410,Z2337,Z3582⟩,⟨Z667,Z1765,(R u123 Z2629 123),Z3809⟩,⟨(R u18 Z972 18),(R Z1984 u55 55),Z2922,Z3940⟩⟩,⟨⟨Z310,(R Z1256 u17 17),(R u43 Z2224 43),(R u63 Z3272 63)⟩,⟨(R Z563 u107 107),Z1464,Z2362,Z3651⟩,⟨Z741,(R u34 Z1813 34),Z2690,Z3840⟩,⟨(R u53 Z1038 53),Z2021,(R Z2990 u50 50),Z3975⟩⟩⟩,⟨⟨⟨⟨Z88,Z4059,Z88,Z88⟩,(R u82 Z1113 82),Z2060,(R u123 (R Z3068 u107 107) 123)⟩,⟨(R u1 Z421 1),(R u82 Z1325 82),(R Z2272 u107 107),Z3462⟩,⟨Z628,Z1510,(R u63 (R u43 Z2399 43) 63),Z3738⟩,⟨(R (R u80 Z828 80) u96 96),(R u53 Z1872 53),Z2793,Z3883⟩⟩,⟨⟨⟨Z176,Z4110,Z176,Z176⟩,(R (R Z1178 u71 71) u119 119),(R (R Z2114 u97 97) u107 107),Z3112⟩,⟨Z472,(R u123 Z1371 123),(R Z2324 u111 111),Z3539⟩,⟨Z652,(R Z1574 u32 32),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3791⟩,⟨(R Z938 u17 17),(R u98 Z1938 98),(R Z2884 u55 55),Z3917⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4156,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1232 u96 96),(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u43 Z531 43),Z1424,Z2342,Z3594⟩,⟨Z671,Z1779,Z2647,Z3817⟩,⟨(R u82 Z997 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z3949⟩⟩,⟨⟨Z317,Z1268,(R u43 Z2230 43),Z3321⟩,⟨(R Z588 u16 16),(R Z1473 u61 61),Z2367,Z3684⟩,⟨(R Z749 u16 16),(R u98 Z1828 98),(R Z2696 u114 114),Z3848⟩,⟨Z1051,Z2031,Z2998,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4064,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1121 82),(R u43 Z2067 43),Z3088⟩,⟨(R u65 Z434 65),(R u82 Z1332 82),Z2283,Z3467⟩,⟨Z633,Z1535,Z2446,Z3747⟩,⟨(R u82 Z906 82),(R (R Z1901 u97 97) u117 117),(R (R Z2800 u114 114) u117 117),Z3895⟩⟩,⟨⟨⟨Z194,Z4124,Z194,Z194⟩,Z1182,(R u34 Z2119 34),Z3195⟩,⟨Z513,(R u123 Z1382 123),(R (R Z2328 u111 111) u125 125),Z3559⟩,⟨Z657,(R u98 Z1739 98),Z2597,Z3797⟩,⟨Z950,(R u98 Z1950 98),Z2904,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4166,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1236,(R u43 Z2172 43),(R u63 Z3236 63)⟩,⟨Z543,Z1436,Z2351,Z3620⟩,⟨(R u80 Z699 80),(R (R Z1796 u97 97) u107 107),Z2655,Z3828⟩,⟨(R u82 Z1008 82),Z2013,(R Z2963 u125 125),Z3959⟩⟩,⟨⟨Z353,(R Z1285 u81 81),Z2236,Z3328⟩,⟨(R u80 Z608 80),Z1490,Z2371,Z3706⟩,⟨(R u80 Z804 80),(R u98 Z1838 98),(R u53 Z2710 53),Z3859⟩,⟨(R (R Z1071 u81 81) u117 117),Z2042,Z3010,(R (R Z4035 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R (R Z4073 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1135,(R u43 Z2077 43),(R Z3094 u59 59)⟩,⟨(R u65 Z443 65),Z1344,(R Z2299 u61 61),Z3495⟩,⟨Z639,(R Z1547 u96 96),(R Z2459 u16 16),Z3760⟩,⟨Z917,(R u34 Z1910 34),Z2870,Z3902⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4132,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1201,(R u34 Z2131 34),(R Z3200 u61 61)⟩,⟨(R u43 Z519 43),Z1394,Z2332,Z3575⟩,⟨Z663,Z1752,(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨Z963,Z1965,(R (R Z2910 u119 119) u128 128),Z3934⟩⟩,⟨⟨Z304,Z1247,(R (R u43 Z2193 43) u59 59),(R u63 Z3266 63)⟩,⟨Z555,Z1447,Z2357,Z3637⟩,⟨Z724,(R u34 Z1802 34),Z2678,Z3833⟩,⟨Z1021,Z2017,Z2969,(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨(R Z377 u16 16),(R u18 Z1293 18),Z2249,Z3337⟩,⟨Z619,(R (R Z1497 u95 95) u125 125),Z2378,Z3721⟩,⟨(R u80 Z810 80),Z1850,(R (R (R u53 Z2726 53) u55 55) u61 61),Z3868⟩,⟨(R u18 Z1077 18),Z2046,(R Z3016 u114 114),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4053,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1103 82),Z2056,(R u127 (R u123 Z3055 123) 127)⟩,⟨(R u1 Z414 1),(R u82 Z1319 82),Z2267,Z3439⟩,⟨Z625,Z1507,(R u63 (R u43 Z2394 43) 63),Z3733⟩,⟨(R u80 Z821 80),(R u53 Z1866 53),(R u53 Z2761 53),Z3880⟩⟩,⟨⟨⟨Z159,Z4104,Z159,Z159⟩,(R Z1155 u55 55),Z2097,(R u123 Z3105 123)⟩,⟨(R u65 Z452 65),(R Z1364 u59 59),Z2311,Z3524⟩,⟨Z648,(R u63 Z1571 63),(R (R Z2482 u111 111) u128 128),Z3786⟩,⟨Z935,(R u98 Z1932 98),(R Z2880 u55 55),Z3912⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4140,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1224,(R u98 Z2154 98),Z3223⟩,⟨(R u43 Z528 43),(R Z1415 u32 32),Z2338,Z3589⟩,⟨Z668,(R u43 Z1766 43),Z2630,Z3810⟩,⟨(R u18 Z974 18),Z1985,(R (R Z2933 u59 59) u61 61),Z3944⟩⟩,⟨⟨Z314,(R Z1260 u17 17),(R u43 Z2227 43),Z3317⟩,⟨(R Z564 u107 107),(R Z1469 u61 61),Z2363,Z3680⟩,⟨(R Z746 u16 16),(R u34 Z1815 34),Z2691,Z3841⟩,⟨(R u53 Z1039 53),Z2025,(R Z2991 u50 50),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4061,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1114 82),Z2063,Z3071⟩,⟨(R u1 Z423 1),(R u82 Z1328 82),(R Z2273 u107 107),Z3463⟩,⟨Z630,Z1532,(R u63 (R u43 Z2401 43) 63),Z3739⟩,⟨(R (R u80 Z829 80) u96 96),Z1880,Z2794,Z3884⟩⟩,⟨⟨⟨Z186,Z4111,Z186,Z186⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2115 u97 97),(R Z3123 u128 128)⟩,⟨(R Z506 u66 66),(R u123 Z1376 123),(R (R Z2325 u111 111) u125 125),Z3540⟩,⟨Z653,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3792⟩,⟨(R Z940 u17 17),(R u98 Z1942 98),Z2897,Z3918⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4157,(R Z244 u71 71),(R Z244 u71 71)⟩,(R Z1233 u96 96),(R u98 Z2161 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u43 Z532 43),Z1428,Z2343,Z3596⟩,⟨Z680,Z1782,Z2652,Z3823⟩,⟨(R u82 Z998 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u123 Z2941 123),Z3951⟩⟩,⟨⟨Z318,Z1273,(R u43 Z2232 43),Z3323⟩,⟨(R Z590 u16 16),Z1478,Z2368,Z3686⟩,⟨Z750,(R u98 Z1829 98),(R Z2697 u114 114),Z3849⟩,⟨Z1052,Z2039,Z3001,(R (R Z4019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4067 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1126,Z2070,Z3090⟩,⟨(R u65 Z437 65),(R u82 Z1334 82),Z2285,Z3488⟩,⟨Z634,Z1536,Z2452,Z3756⟩,⟨(R u82 Z907 82),(R (R Z1903 u97 97) u117 117),(R (R Z2802 u114 114) u117 117),Z3896⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4127,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1186,(R u34 Z2122 34),Z3196⟩,⟨(R u43 Z516 43),(R u123 Z1383 123),Z2329,Z3560⟩,⟨Z658,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2598,Z3799⟩,⟨Z960,Z1955,(R (R Z2906 u119 119) u128 128),Z3928⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4167,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1239,(R u43 Z2174 43),(R u63 Z3246 63)⟩,⟨Z544,Z1440,Z2354,Z3632⟩,⟨(R u80 Z700 80),Z1799,Z2656,Z3829⟩,⟨(R u82 Z1009 82),Z2014,Z2965,Z3960⟩⟩,⟨⟨Z357,(R Z1286 u81 81),Z2240,Z3331⟩,⟨(R u80 Z610 80),(R Z1494 u95 95),Z2374,Z3716⟩,⟨(R u80 Z805 80),(R u98 Z1839 98),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3860⟩,⟨(R (R Z1072 u81 81) u117 117),Z2043,(R Z3012 u114 114),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),(R (R Z4075 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1141,(R u43 Z2080 43),(R Z3096 u59 59)⟩,⟨(R u65 Z446 65),Z1352,(R Z2300 u61 61),Z3496⟩,⟨Z643,(R Z1552 u96 96),(R Z2460 u16 16),Z3761⟩,⟨Z922,(R u34 Z1911 34),Z2872,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4135,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1212,(R u34 Z2134 34),(R Z3201 u61 61)⟩,⟨(R u43 Z521 43),Z1398,Z2333,Z3577⟩,⟨Z664,(R u43 Z1754 43),(R (R Z2619 u55 55) u59 59),Z3805⟩,⟨(R Z967 u81 81),(R Z1979 u55 55),(R Z2911 u128 128),Z3937⟩⟩,⟨⟨Z307,Z1248,(R (R u43 Z2195 43) u59 59),(R u63 Z3267 63)⟩,⟨(R Z560 u107 107),Z1452,Z2358,Z3639⟩,⟨Z735,(R u34 Z1803 34),Z2679,Z3835⟩,⟨Z1023,Z2018,Z2971,Z3969⟩⟩,⟨⟨(R u80 Z393 80),(R u18 Z1297 18),Z2261,Z3339⟩,⟨Z620,(R Z1498 u125 125),Z2379,Z3722⟩,⟨(R u80 Z812 80),Z1852,Z2753,Z3873⟩,⟨(R u18 Z1081 18),Z2047,(R Z3017 u114 114),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1107 82),Z2057,(R u127 (R u123 Z3057 123) 127)⟩,⟨(R u1 Z417 1),(R u82 Z1322 82),Z2268,Z3445⟩,⟨Z626,Z1508,(R u63 Z2396 63),Z3735⟩,⟨(R (R u80 Z824 80) u96 96),Z1867,(R u53 Z2762 53),Z3881⟩⟩,⟨⟨⟨Z172,Z4105,Z172,Z172⟩,Z1156,Z2109,(R u123 Z3107 123)⟩,⟨Z455,(R Z1366 u59 59),Z2320,Z3536⟩,⟨Z650,(R u63 Z1572 63),Z2488,Z3787⟩,⟨Z936,(R u98 Z1936 98),(R Z2881 u55 55),Z3914⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4154,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1227,(R u98 Z2157 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z529,(R Z1420 u32 32),Z2339,Z3591⟩,⟨Z669,(R Z1769 u33 33),(R u123 Z2640 123),Z3813⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z3945⟩⟩,⟨⟨Z315,Z1262,(R u43 Z2228 43),Z3318⟩,⟨Z565,(R Z1470 u61 61),Z2364,Z3682⟩,⟨(R Z747 u16 16),(R u98 Z1826 98),Z2692,Z3842⟩,⟨(R u53 Z1043 53),Z2028,Z2992,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4062,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1115 82),Z2064,Z3083⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),(R Z2274 u107 107),Z3464⟩,⟨Z631,Z1533,(R u63 Z2402 63),Z3741⟩,⟨(R u18 Z891 18),Z1887,Z2795,Z3885⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4112,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2116 u97 97) u107 107),Z3177⟩,⟨(R Z510 u66 66),(R u123 Z1377 123),(R (R Z2326 u111 111) u125 125),Z3542⟩,⟨Z654,(R u98 Z1735 98),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3793⟩,⟨Z948,(R u98 Z1943 98),Z2898,Z3919⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4163,(R Z294 u66 66),(R Z294 u66 66)⟩,(R Z1234 u96 96),(R u98 Z2163 98),(R Z3229 u128 128)⟩,⟨Z539,Z1429,Z2345,Z3606⟩,⟨Z681,Z1791,Z2653,Z3826⟩,⟨(R u82 Z1000 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u123 Z2942 123),Z3952⟩⟩,⟨⟨Z320,Z1274,(R u43 Z2233 43),Z3325⟩,⟨(R u80 Z597 80),Z1479,Z2369,Z3688⟩,⟨(R u80 Z751 80),(R u98 Z1836 98),(R Z2699 u114 114),Z3854⟩,⟨Z1057,Z2040,Z3003,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4069 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,Z2074,(R Z3092 u59 59)⟩,⟨(R u65 Z440 65),Z1337,Z2294,Z3489⟩,⟨Z637,Z1545,(R Z2457 u16 16),Z3758⟩,⟨(R u82 Z910 82),Z1905,(R (R Z2804 u114 114) u117 117),Z3897⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4129,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1189,(R u34 Z2125 34),(R Z3198 u61 61)⟩,⟨Z517,(R u123 Z1387 123),Z2330,Z3561⟩,⟨Z659,Z1746,Z2604,Z3800⟩,⟨Z961,Z1958,(R (R Z2907 u119 119) u128 128),Z3930⟩⟩,⟨⟨(R Z299 u66 66),Z1242,(R u43 Z2185 43),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z546,(R Z1441 u96 96),Z2355,Z3633⟩,⟨(R u80 Z713 80),(R u34 Z1800 34),(R Z2670 u50 50),Z3830⟩,⟨(R u82 Z1010 82),Z2015,Z2966,Z3964⟩⟩,⟨⟨Z363,Z1288,Z2241,Z3333⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),Z2375,Z3718⟩,⟨(R u80 Z807 80),(R u98 Z1840 98),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3861⟩,⟨(R (R Z1074 u81 81) u117 117),Z2044,(R Z3013 u114 114),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R (R Z4076 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1151 u55 55),Z2083,(R u123 Z3099 123)⟩,⟨(R u65 Z447 65),Z1355,(R Z2302 u61 61),Z3500⟩,⟨Z645,(R u63 Z1566 63),(R u80 Z2474 80),Z3762⟩,⟨Z924,(R u34 Z1916 34),Z2873,Z3906⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4137,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1214,(R u98 Z2145 98),Z3220⟩,⟨(R u43 Z522 43),Z1403,Z2335,Z3578⟩,⟨Z665,(R u43 Z1763 43),(R (R Z2620 u55 55) u59 59),Z3806⟩,⟨(R Z969 u81 81),(R Z1982 u55 55),Z2912,Z3938⟩⟩,⟨⟨Z308,Z1251,(R (R u43 Z2196 43) u59 59),(R u63 Z3269 63)⟩,⟨(R Z561 u107 107),Z1453,Z2359,Z3641⟩,⟨Z736,(R u34 Z1810 34),Z2680,Z3837⟩,⟨(R u53 Z1027 53),Z2019,Z2972,Z3971⟩⟩,⟨⟨(R u80 Z399 80),(R u18 Z1299 18),Z2262,Z3341⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),(R u63 Z2385 63),Z3724⟩,⟨(R u80 Z814 80),Z1854,(R u53 Z2755 53),Z3874⟩,⟨(R u18 Z1083 18),Z2051,(R u127 (R u123 Z3045 123) 127),Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
