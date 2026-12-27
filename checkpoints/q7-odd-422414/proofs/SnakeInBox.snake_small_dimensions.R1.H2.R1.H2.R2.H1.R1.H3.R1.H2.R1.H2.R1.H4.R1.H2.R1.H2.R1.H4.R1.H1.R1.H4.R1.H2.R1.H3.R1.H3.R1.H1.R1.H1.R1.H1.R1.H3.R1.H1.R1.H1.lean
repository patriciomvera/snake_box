import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539297) (lf 155655) (lf 155655)) (lf 30239724216359) (lf 13490512009) (lf 62129454243881)) (node (node (lf 774704907479523466) (lf 126453501706256) (lf 774704907479523466) (lf 774704907479523466)) (lf 12685025453) (lf 53331750395921) (lf 1666395090623021106)) (node (node (lf 14161207443) (lf 133054732320846) (lf 14161207443) (lf 14161207443)) (lf 133602945163411) (lf 48934106587207) (lf 16980353213)) (node (lf 6107127827) (lf 11584834533905444192282) (lf 123709890977997) (lf 3277107))) (node (node (node (lf 13355786375) (lf 3506539) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 120410282221707) (lf 1117020816129196200)) (node (node (lf 96216999387275) (lf 100066027552796) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510375) (lf 132505178579089) (lf 13724918087124272185396)) (node (node (lf 954862087519273109) (lf 126458870415456) (lf 954862087519273109) (lf 954862087519273109)) (lf 16443187381) (lf 66526426882133) (lf 3195139)) (node (lf 981886983818403978) (lf 139100906021037) (lf 6510338139) (lf 3522875))) (node (node (node (lf 110512261177481) (lf 3506547) (lf 110512261177481) (lf 110512261177481)) (lf 12416589993) (lf 13758980237) (lf 68726792233005)) (node (node (lf 82209907429036952849072136) (lf 117659958689846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11215841098488869093392) (lf 63228026183699) (lf 13872528070710125199448)) (node (lf 118207768879251) (lf 828762948696850582) (lf 51133398278171) (lf 3375377)) (node (lf 4228079639) (lf 1630279) (lf 106389051217826615441096736) (lf 3408207))) (node (node (node (lf 10403045515) (lf 3359103) (lf 10403045515) (lf 10403045515)) (lf 102815948431499) (lf 114912858267791) (lf 13577380161131920359472)) (node (node (lf 7674638256168252850312) (lf 136351925076026) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225610018867) (lf 1089990970819895442) (lf 1794235)) (node (lf 101715094462613) (lf 136901614297241) (lf 53332555817045) (lf 3309861)) (node (lf 53328528744465) (lf 127008023109831) (lf 1892455) (lf 3211609)))) (node (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (lf 56628540203047) (lf 1044949476249747592) (lf 13282196222757367775272)) (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 101553310987325458780586000) (lf 16309313747)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 12617996333166656897094) (lf 1056863)) (node (lf 50031738707987) (lf 12550824091) (lf 121510733455517) (lf 3424567))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (lf 1035927981531652230) (lf 119860593516682) (lf 199018853187658)) (node (node (lf 113811198713999) (lf 117658213859356) (lf 113811198713999) (lf 113811198713999)) (lf 792729753094504590) (lf 132506252353681) (lf 136905641320661)) (node (node (lf 3691192343) (lf 138553498501216) (lf 3691192343) (lf 3691192343)) (lf 9002857885867424759956) (lf 53332287348761) (lf 3326211)) (node (lf 121506572181645) (lf 1135011022429913260) (lf 6376087639) (lf 3547567))) (node (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (lf 15637881001) (lf 15906611405) (lf 132507057627309)) (node (node (lf 114908697059465) (lf 131953610063926) (lf 114908697059465) (lf 114908697059465)) (lf 97318524493969) (lf 133605092925651) (lf 136905641238713)) (node (lf 118209782145171) (lf 101167352037526) (lf 12765570287955625000986) (lf 3522841)) (node (lf 10551960982613844508694) (lf 56630687948871) (lf 123709890896033) (lf 3539279))) (node (node (node (lf 13624369291) (lf 3473791) (lf 13624369291) (lf 13624369291)) (lf 102266125508746) (lf 114363102478478) (lf 132506789224625)) (node (node (lf 1812127763) (lf 1785946) (lf 1812127763) (lf 1812127763)) (lf 63225878470707) (lf 6241820755) (lf 68727329366077)) (node (lf 101715094446217) (lf 1116994424628740264) (lf 68725718605909) (lf 3309863)) (node (lf 123705863905425) (lf 963883583378350214) (lf 1612345848116297766) (lf 3473755)))) (node (node (node (node (lf 1543626759) (lf 3506535) (lf 1543626759) (lf 1543626759)) (lf 10847144912192706764806) (lf 6107537483) (lf 132506789404841)) (node (node (lf 5301739535) (lf 1245208) (lf 5301739535) (lf 5301739535)) (lf 26941189349415) (lf 123709085573321) (lf 2007157)) (node (node (lf 99516339626131) (lf 136353804124246) (lf 99516339626131) (lf 99516339626131)) (lf 7852204085) (lf 118211661586583) (lf 8658067577)) (node (lf 120407060603027) (lf 68723570860085) (lf 123709890928797) (lf 3211577))) (node (node (node (lf 13745036271623) (lf 3457393) (lf 13745036271623) (lf 13745036271623)) (lf 7046766631) (lf 7315497035) (lf 1941613)) (node (node (lf 927820697673220230) (lf 131951865233436) (lf 927820697673220230) (lf 927820697673220230)) (lf 96218677297294) (lf 1728595) (lf 139104933028021)) (node (node (lf 5838659603) (lf 138553901154406) (lf 5838659603) (lf 5838659603)) (lf 11437260579666835947558) (lf 66526963769429) (lf 3482023)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 778327) (lf 3260741))) (node (node (node (lf 5033287691) (lf 3506553) (lf 5033287691) (lf 5033287691)) (lf 3154485291) (lf 1695823) (lf 138554371571884)) (node (node (lf 114908697043081) (lf 1523770) (lf 114908697043081) (lf 114908697043081)) (lf 132503030800529) (lf 133604958691475) (lf 136905574121656)) (node (lf 963870386017198226) (lf 66524279136297) (lf 14832853203) (lf 3440927)) (node (lf 1318945) (lf 12027664488512367419398) (lf 123709823778976) (lf 3293523))) (node (node (node (lf 86321394720907) (lf 85771570872336) (lf 86321394720907) (lf 86321394720907)) (lf 7315234859) (lf 53331750412365) (lf 132506990543024)) (node (node (lf 5570256915) (lf 1982578) (lf 5570256915) (lf 5570256915)) (lf 11289920813158069854226) (lf 14832804051) (lf 14020102025498824900668)) (node (lf 828746454143238280) (lf 1531963) (lf 53332555767837) (lf 3408175)) (node (lf 123156108083344) (lf 5436416071) (lf 127558852821190) (lf 3244381)))) (node (node (node (node (lf 4764917767) (lf 3359083) (lf 4764917767) (lf 4764917767)) (lf 127005875314855) (lf 6107521035) (lf 136905372803241)) (node (node (lf 3154239495) (lf 123155503644696) (lf 3154239495) (lf 3154239495)) (lf 11142112670088899674150) (lf 123709085573265) (lf 68727329415253)) (node (node (lf 117110136348821) (lf 131956025983066) (lf 117110136348821) (lf 117110136348821)) (lf 12148170901) (lf 118211594469526) (lf 8658034785)) (node (lf 120409073868947) (lf 11658900734476825231388) (lf 139103053717661) (lf 3391803))) (node (node (node (lf 110510650499207) (lf 3359091) (lf 110510650499207) (lf 110510650499207)) (lf 11879653543) (lf 7315496973) (lf 8389501005)) (node (node (lf 44532435656719) (lf 1425454) (lf 44532435656719) (lf 44532435656719)) (lf 26941189333009) (lf 63227623530515) (lf 1135041812513849524)) (node (node (lf 5838921751) (lf 138554706460786) (lf 5838921751) (lf 5838921751)) (lf 101717107957927) (lf 66526963769369) (lf 3211529)) (node (lf 2214813719) (lf 1679561) (lf 53332555800609) (lf 3211591))) (node (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (lf 3959775243) (lf 12322848423588720623630) (lf 13577380161132188991568)) (node (node (lf 6493974569610265067656) (lf 123157785346106) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1080961229026295952) (lf 133605361344659) (lf 2072795)) (node (lf 48929945346057) (lf 101717107974297) (lf 14698569883) (lf 3178789)) (node (lf 2214797329) (lf 127007486189767) (lf 7718363235) (lf 3424599))) (node (node (node (lf 95118293082253) (lf 113259361976336) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 62128917192783) (lf 64329148424243)) (node (node (lf 12013707411) (lf 119860592590926) (lf 12013707411) (lf 12013707411)) (lf 133602945179827) (lf 14832803989) (lf 16980549853)) (node (lf 3959660571) (lf 32439015923739) (lf 105180088500219139439820828) (lf 3522863)) (node (lf 1482921) (lf 7047159881) (lf 127008761233574) (lf 3408225))))) (node (node (node (node (node (lf 141838208024582) (lf 3162467) (lf 141838208024582) (lf 141838208024582)) (lf 56628003282983) (lf 15638077641) (lf 66527500755017)) (node (node (lf 918828891648401546) (lf 131951059927056) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686285) (lf 62128917192777) (lf 16443662547)) (node (node (lf 12013756563) (lf 136353267253326) (lf 12013756563) (lf 12013756563)) (lf 837769598330101906) (lf 48934106587159) (lf 139104664527069)) (node (lf 3959644171) (lf 12685107379) (lf 139103322218715) (lf 3309875))) (node (node (node (lf 10134610055) (lf 3539307) (lf 10134610055) (lf 10134610055)) (lf 819750800968704134) (lf 120410416439435) (lf 1117024664621220008)) (node (node (lf 113809185431691) (lf 102265050841116) (lf 113809185431691) (lf 113809185431691)) (lf 97318524510351) (lf 132506252353737) (lf 13724936101522781667380)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 12685058197) (lf 48934106603545) (lf 3227907)) (node (lf 981886983751221386) (lf 139100906021021) (lf 6510338135) (lf 3244349))) (node (node (node (lf 756688309946753158) (lf 3277173) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879653513) (lf 14832771277) (lf 13429788193594314162220)) (node (node (lf 79724190736521) (lf 119858981978166) (lf 79724190736521) (lf 79724190736521)) (lf 11216124826914660876304) (lf 12470404365078758055954) (lf 13872528070710125199416)) (node (lf 100615582834823) (lf 101167352135846) (lf 51133398212635) (lf 3490065)) (node (lf 4228079631) (lf 47834058006599) (lf 106390194929471084095537184) (lf 3440975))) (node (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (lf 102816082649227) (lf 113813078204559) (lf 132507057856721)) (node (node (lf 7674638256168252833928) (lf 138550948364346) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878454323) (lf 1089990970954113170) (lf 138554707230906)) (node (lf 101715631349911) (lf 136901614280857) (lf 53332555817037) (lf 3326245)) (node (lf 88521223381137) (lf 118211393151111) (lf 57731273482279) (lf 3359067)))) (node (node (node (node (lf 9799024774) (lf 3408231) (lf 9799024774) (lf 9799024774)) (lf 56628003266567) (lf 1663051) (lf 13282196226605859799080)) (node (node (lf 1140973579) (lf 85772107743256) (lf 1140973579) (lf 1140973579)) (lf 15906218125) (lf 123709085573325) (lf 16309313715)) (node (node (lf 86321931657363) (lf 126458199326806) (lf 86321931657363) (lf 86321931657363)) (lf 4094074931) (lf 12617996333166656897046) (lf 1056831)) (node (lf 50031738707979) (lf 12550758555) (lf 139103053766861) (lf 3473719))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (lf 3288670247) (lf 1679437) (lf 199018853187626)) (node (node (lf 113811198697611) (lf 119857237147676) (lf 113811198697611) (lf 113811198697611)) (lf 96768768688294) (lf 8265082710607389065360) (lf 136905641320629)) (node (node (lf 5838675991) (lf 131956831289446) (lf 5838675991) (lf 5838675991)) (lf 1499191) (lf 66526426882121) (lf 3350935)) (node (lf 121508719730837) (lf 4228341815) (lf 6376087631) (lf 3178821))) (node (node (node (lf 1812045835) (lf 3408249) (lf 1812045835) (lf 1812045835)) (lf 15637749897) (lf 14832738445) (lf 138554573168844)) (node (node (lf 97317584773263) (lf 133053121708086) (lf 97317584773263) (lf 97317584773263)) (lf 132503030849705) (lf 118211795902611) (lf 16712106216)) (node (lf 118209782145159) (lf 100617260679318) (lf 12765570287955624935450) (lf 3244315)) (node (lf 10551960982613844508686) (lf 47834057990151) (lf 15101296848) (lf 3244369))) (node (node (node (lf 13624500363) (lf 3506559) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 114363102445710) (lf 132506990739664)) (node (node (lf 3422740499) (lf 1835104) (lf 3422740499) (lf 3422740499)) (lf 63225610002451) (lf 7852433491) (lf 68727329235005)) (node (lf 6789122479188201341064) (lf 1116994424628740248) (lf 68725718605901) (lf 3326247)) (node (lf 88521156264080) (lf 1035941177416278150) (lf 1612345848116068390) (lf 3490139)))) (node (node (node (node (lf 2617368583) (lf 3178857) (lf 2617368583) (lf 2617368583)) (lf 100617059377319) (lf 6107553867) (lf 136904835915977)) (node (node (lf 43433863553039) (lf 113259898847256) (lf 43433863553039) (lf 43433863553039)) (lf 26941189349391) (lf 132505178595529) (lf 68727597867123)) (node (node (lf 117108525670547) (lf 138552827412566) (lf 117108525670547) (lf 117108525670547)) (lf 7852236853) (lf 14430126278) (lf 8658067569)) (node (lf 102814874558603) (lf 68723570860077) (lf 139103322218701) (lf 3277113))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 40133852274697) (lf 40133852274697)) (lf 3825606697) (lf 6241787981) (lf 8389533805)) (node (node (lf 927837190347636870) (lf 133051376877596) (lf 927837190347636870) (lf 927837190347636870)) (lf 1450033) (lf 50033618231379) (lf 136905641074869)) (node (node (lf 47832446984211) (lf 133057014022256) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835947542) (lf 53332287332377) (lf 3514795)) (node (lf 8117414157133615939724) (lf 516151) (lf 778319) (lf 3293509))) (node (node (node (lf 2885902347) (lf 3187075) (lf 2885902347) (lf 2885902347)) (lf 3959791659) (lf 44535523139599) (lf 1974385)) (node (node (lf 114910844559501) (lf 113262180548666) (lf 114910844559501) (lf 114910844559501)) (lf 797232803100295312) (lf 133605361377491) (lf 16712007864)) (node (lf 963870386017198214) (lf 66524279136281) (lf 121510733439131) (lf 3473695)) (node (lf 2214830105) (lf 12027736546106405347334) (lf 15101198496) (lf 3342675))) (node (node (node (lf 95117487743115) (lf 100065222246416) (lf 95117487743115) (lf 95117487743115)) (lf 4094042157) (lf 62127843434573) (lf 132506722107568)) (node (node (lf 5570453523) (lf 2031736) (lf 5570453523) (lf 5570453523)) (lf 11289920815357093109778) (lf 16443416787) (lf 14020102025498824769596)) (node (lf 828750302635278472) (lf 33539064487979) (lf 68725987057741) (lf 3440943)) (node (lf 1008894837687255184) (lf 5973286983) (lf 127558852821158) (lf 3342685)))) (node (node (node (node (lf 4765048839) (lf 3391851) (lf 4765048839) (lf 4765048839)) (lf 100617059360903) (lf 12175256455500821782538) (lf 132506789159081)) (node (node (lf 5301723143) (lf 133051108442136) (lf 5301723143) (lf 5301723143)) (lf 11142112670088899674126) (lf 132505178595473) (lf 68727329415221)) (node (node (lf 810733705035423890) (lf 133055537627226) (lf 810733705035423890) (lf 810733705035423890)) (lf 16443154611) (lf 14430027926) (lf 8657969249)) (node (lf 120409073868939) (lf 103916399665309) (lf 139103053652125) (lf 3440955))) (node (node (node (lf 110511187370119) (lf 3391859) (lf 110511187370119) (lf 110511187370119)) (lf 12416524455) (lf 14027432139) (lf 8389500973)) (node (node (lf 44533509398543) (lf 102266795671606) (lf 44533509398543) (lf 44533509398543)) (lf 62125695688745) (lf 63228026216531) (lf 1135043461982617780)) (node (node (lf 47832446984199) (lf 138555109113976) (lf 47832446984199) (lf 47832446984199)) (lf 101717107957911) (lf 103972048106303450790821912) (lf 3326221)) (node (lf 2214813711) (lf 1745097) (lf 53332555735073) (lf 3342663))) (node (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (lf 10994520702001000833034) (lf 12322848423588720590862) (lf 13577380161132188991536)) (node (node (lf 7674566190327676371080) (lf 126456320278586) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1080961228892078224) (lf 1089990970954121427) (lf 2072763)) (node (lf 84628054252200188107210772) (lf 136901614297269) (lf 14698504347) (lf 3195173)) (node (lf 6509830169) (lf 113812943986823) (lf 194621209362531) (lf 3473751))) (node (node (node (lf 112710479126669) (lf 117657408552976) (lf 112710479126669) (lf 112710479126669)) (lf 12684992683) (lf 53331750412305) (lf 1666395641519816786)) (node (node (lf 14161191059) (lf 123159127523406) (lf 14161191059) (lf 14161191059)) (lf 102816485367955) (lf 16443416725) (lf 16980549821)) (node (lf 6107144219) (lf 11584834534455804051498) (lf 105181121517887267174711324) (lf 3211569)) (node (lf 1482925) (lf 5973286921) (lf 1908841) (lf 3440993))))) (node (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (lf 56628540153895) (lf 14027399305) (lf 66527500754985)) (node (node (lf 918828892453707914) (lf 133050571571216) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 53331750363153) (lf 134706483716307)) (node (node (lf 14161240211) (lf 138552290541646) (lf 14161240211) (lf 14161240211)) (lf 1089971177462849682) (lf 48934106488855) (lf 139104664395965)) (node (lf 6107127819) (lf 12685107371) (lf 123709890977949) (lf 3326259))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (lf 1035923583082487942) (lf 113263389532298) (lf 7315677259)) (node (node (lf 96216999387271) (lf 1277980) (lf 96216999387271) (lf 96216999387271)) (lf 97318524477583) (lf 123709085524113) (lf 13724936103172250435636)) (node (node (lf 1677910035) (lf 133055940280416) (lf 1677910035) (lf 1677910035)) (lf 16443220149) (lf 53332287348809) (lf 3260675)) (node (lf 1286173) (lf 139100905971869) (lf 6510338127) (lf 3309885))) (node (node (node (lf 900812294115631238) (lf 3309941) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 15906513101) (lf 139104396091597)) (node (node (lf 88520417992841) (lf 123157516910646) (lf 88520417992841) (lf 88520417992841)) (lf 97318524526737) (lf 12470512451469814947858) (lf 13872528070710125068344)) (node (lf 118207768879239) (lf 101167352135830) (lf 50033349713947) (lf 3522833)) (node (lf 4228046863) (lf 56630151028807) (lf 106390194929471084095471648) (lf 3457359))) (node (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (lf 102266259734699) (lf 114363102478534) (lf 132507057856689)) (node (node (lf 1204243) (lf 1687630) (lf 1204243) (lf 1204243)) (lf 63225475784723) (lf 1744981) (lf 2072701)) (node (lf 101715094462601) (lf 136901614182553) (lf 68725987057755) (lf 3162407)) (node (lf 123705863938201) (lf 127007486173319) (lf 57731273252903) (lf 3391835)))) (node (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 50033081294923) (lf 136905372803303)) (node (node (lf 1140973575) (lf 100065759117336) (lf 1140973575) (lf 1140973575)) (lf 8707709976289488486540) (lf 132505178595533) (lf 16309182643)) (node (node (lf 99516071190675) (lf 131955757547606) (lf 99516071190675) (lf 99516071190675)) (lf 7852171315) (lf 12617996333166656798742) (lf 778303)) (node (lf 85232590957988797898440714) (lf 846779546229620890) (lf 121510733389981) (lf 3506487))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (lf 3825541159) (lf 5436448843) (lf 199018852991018)) (node (node (lf 113811198697607) (lf 123155772080156) (lf 113811198697607) (lf 113811198697607)) (lf 96768768688270) (lf 8855378520966094717072) (lf 139104664576213)) (node (node (lf 47832447000599) (lf 133056342933606) (lf 47832447000599) (lf 47832447000599)) (lf 31339772698647) (lf 48934106505241) (lf 3416479)) (node (lf 6936696433977169445004) (lf 4228341807) (lf 778331) (lf 3195205))) (node (node (node (lf 1812062219) (lf 3424633) (lf 1812062219) (lf 1812062219)) (lf 8560118009301034123400) (lf 15906480269) (lf 138554573168812)) (node (node (lf 114909770817679) (lf 136351656640566) (lf 114909770817679) (lf 114909770817679)) (lf 132503030849681) (lf 133605361361107) (lf 136905574121656)) (node (lf 819738705199775878) (lf 1515577) (lf 12765570287405265141786) (lf 3359007)) (node (lf 10551960982613844475918) (lf 56630151012359) (lf 123709823778976) (lf 3162451))) (node (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288703019) (lf 113813011087502) (lf 132506990739632)) (node (node (lf 5570224147) (lf 1884262) (lf 5570224147) (lf 5570224147)) (lf 63225878437907) (lf 6241853525) (lf 68726792364093)) (node (lf 720660063086346376) (lf 1116994424628641944) (lf 68725718605853) (lf 3162411)) (node (lf 123156108116120) (lf 1035945575462789254) (lf 1612345298024710182) (lf 3539291)))) (node (node (node (node (lf 4764852231) (lf 3309929) (lf 4764852231) (lf 4764852231)) (lf 127005338443943) (lf 50033081278475) (lf 136904835915945)) (node (node (lf 3154239499) (lf 117657945423896) (lf 3154239499) (lf 3154239499)) (lf 26941189316623) (lf 114912858284177) (lf 66528306159701)) (node (node (lf 99516339658901) (lf 123159932829786) (lf 99516339658901) (lf 99516339658901)) (lf 12416622771) (lf 118211594469526) (lf 8658067553)) (node (lf 120407060603019) (lf 68723570860061) (lf 123709890863261) (lf 3309881))) (node (node (node (lf 9740205152083657170950) (lf 3506545) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046832169) (lf 7315529805) (lf 7584194637)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (lf 26941189365777) (lf 63227757764691) (lf 1135043461982863572)) (node (node (lf 3691175943) (lf 136355548954736) (lf 3691175943) (lf 3691175943)) (lf 11437260579666835849238) (lf 66526963769417) (lf 3547567)) (node (lf 8117414155484147122316) (lf 516143) (lf 1843297) (lf 3342661))) (node (node (node (lf 5033385995) (lf 3219847) (lf 5033385995) (lf 5033385995)) (lf 3959808043) (lf 43435743043599) (lf 70926084186217)) (node (node (lf 114910844559497) (lf 117660227125306) (lf 114910844559497) (lf 114910844559497)) (lf 1080961229026328744) (lf 120410953375891) (lf 136905574121656)) (node (lf 963870385950048390) (lf 11511025036863824265240) (lf 14832853195) (lf 3490079)) (node (lf 2214830097) (lf 12027736550504451858438) (lf 123709823778976) (lf 3359063))) (node (node (node (lf 112709673787531) (lf 102264245534736) (lf 112709673787531) (lf 112709673787531)) (lf 7315267629) (lf 53331750412361) (lf 1085497268139327664)) (node (node (lf 10134659219) (lf 2064508) (lf 10134659219) (lf 10134659219)) (lf 102816619602099) (lf 14295916693) (lf 14020102025498287898684)) (node (lf 828750302635262088) (lf 33539064487963) (lf 53332555702301) (lf 3457327)) (node (lf 160532187676712) (lf 7047028807) (lf 1044962122311188646) (lf 3318163)))) (node (node (node (node (lf 10134560903) (lf 3441003) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 120410416455883) (lf 136904835670185)) (node (node (lf 5301985295) (lf 136349643374616) (lf 5301985295) (lf 5301985295)) (lf 11142112670088899641358) (lf 132506252353741) (lf 68727597867093)) (node (node (lf 954862087250813074) (lf 136354072559706) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685090997) (lf 118211594469526) (lf 3162371)) (node (lf 981870491076804746) (lf 139100906021045) (lf 9298167940976811344076) (lf 3473723))) (node (node (node (lf 92919001391241) (lf 3424627) (lf 92919001391241) (lf 92919001391241)) (lf 11342766217) (lf 14832738507) (lf 68727060930637)) (node (node (lf 44533509529617) (lf 1490998) (lf 44533509529617) (lf 44533509529617)) (lf 62125695688721) (lf 50033618214931) (lf 2039929)) (node (lf 84023517546404981246148614) (lf 101717107859607) (lf 1794139) (lf 3162383)) (node (lf 2214780943) (lf 1745101) (lf 53332287299617) (lf 3342667))) (node (node (node (lf 11476770955) (lf 3441021) (lf 11476770955) (lf 11476770955)) (lf 102816082665643) (lf 12322848423038629232654) (lf 13577312604388730732592)) (node (node (lf 7674638247921714299016) (lf 131953878499386) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 981902380739747986) (lf 1990875)) (node (lf 84628054252200188107210760) (lf 101717107875993) (lf 990912328639266970) (lf 3227941)) (node (lf 6509830161) (lf 127008023060679) (lf 1884387) (lf 3490135))) (node (node (node (lf 112711552868493) (lf 119856431841296) (lf 112711552868493) (lf 112711552868493)) (lf 11611234445) (lf 62127843434513) (lf 1666395641519816754)) (node (node (lf 10403111059) (lf 126457662455886) (lf 10403111059) (lf 10403111059)) (lf 102816619585683) (lf 1098999269653364884) (lf 16980484317)) (node (lf 50031738724379) (lf 11584834534455804051482) (lf 105181121531399715324264476) (lf 3244337)) (node (lf 12081004712) (lf 14027399367) (lf 66528037642343) (lf 3490145))))) (node (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (lf 30239724199943) (lf 15638012041) (lf 13282160193960348811304)) (node (node (lf 918828892453732493) (lf 136349106503696) (lf 918828892453732493) (lf 918828892453732493)) (lf 12684992653) (lf 62128917192721) (lf 134706483585203)) (node (node (lf 14161436819) (lf 119861129461846) (lf 14161436819) (lf 14161436819)) (lf 1089973376486105234) (lf 47834326425623) (lf 1139544861982818492)) (node (lf 6107389979) (lf 12550824107) (lf 139103053766869) (lf 3408183))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (lf 1035927981128999046) (lf 119860459298954) (lf 7315480619)) (node (node (lf 113809185431687) (lf 113260167282716) (lf 113809185431687) (lf 113809185431687)) (lf 96218744414351) (lf 132505178546321) (lf 139104933028083)) (node (node (lf 1677910023) (lf 136354475212896) (lf 1677910023) (lf 1677910023)) (lf 16443154581) (lf 66526963769431) (lf 3293443)) (node (lf 51129237069837) (lf 139100905906333) (lf 794719) (lf 3350935))) (node (node (node (lf 900812294652502150) (lf 3252619) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 14027432077) (lf 139104396091565)) (node (node (lf 97316511015049) (lf 126456051843126) (lf 97316511015049) (lf 97316511015049)) (lf 132503030849709) (lf 120410953392339) (lf 13872528070709319761976)) (node (lf 118209782161559) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3277079)) (node (lf 10551960966120767406094) (lf 56630687899719) (lf 106390194929471083827036192) (lf 3490127))) (node (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (lf 95669055742090) (lf 936862535504150670) (lf 132507057660081)) (node (node (lf 3422724115) (lf 1753174) (lf 3422724115) (lf 3422724115)) (lf 32439284424723) (lf 5973385299) (lf 68727329366109)) (node (lf 101715631349909) (lf 833265998702641304) (lf 53332555816989) (lf 3211559)) (node (lf 123705863938193) (lf 127008023044231) (lf 1612345848116297798) (lf 3440987)))) (node (node (node (node (lf 2617319431) (lf 3457383) (lf 2617319431) (lf 2617319431)) (lf 10847144907794660253702) (lf 5302231115) (lf 132506789404873)) (node (node (lf 3154255887) (lf 102264782405656) (lf 3154255887) (lf 3154255887)) (lf 1433647) (lf 114912858316945) (lf 1099011914909499570)) (node (node (lf 117108257235091) (lf 133055269191766) (lf 117108257235091) (lf 117108257235091)) (lf 4094107701) (lf 12617996332616565440534) (lf 210015311609918)) (node (lf 102814874558611) (lf 1548349) (lf 139103322218709) (lf 3522871))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 2751782921) (lf 6241755211) (lf 199018181902378)) (node (node (lf 783705509597364358) (lf 126454307012636) (lf 783705509597364358) (lf 783705509597364358)) (lf 96768768655502) (lf 8855446076609772716176) (lf 139104933028053)) (node (node (lf 3691175955) (lf 136354877866086) (lf 3691175955) (lf 3691175955)) (lf 30239992635415) (lf 66526426882073) (lf 3449251)) (node (lf 8117288054694580748428) (lf 516155) (lf 6376054863) (lf 3227973))) (node (node (node (lf 2885804043) (lf 3449251) (lf 2885804043) (lf 2885804043)) (lf 1400875) (lf 8707854109071898132620) (lf 131957301805228)) (node (node (lf 97316510998665) (lf 138550679928886) (lf 97316510998665) (lf 97316510998665)) (lf 132503030833297) (lf 120410819158163) (lf 16712106168)) (node (lf 963853893275631750) (lf 66524279136309) (lf 121510733439179) (lf 3408159)) (node (lf 10551960982613441822734) (lf 56630687883271) (lf 15101296800) (lf 3277139))) (node (node (node (lf 9887797121271134789642) (lf 83572547584016) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094009387) (lf 1712209) (lf 1085497268139327664)) (node (node (lf 3422773267) (lf 1966192) (lf 3422773267) (lf 3422773267)) (lf 11289668611578937106450) (lf 7852499029) (lf 14020102025498824900700)) (node (lf 828750302635278484) (lf 1116994424494424216) (lf 68725987057749) (lf 3309867)) (node (lf 123156108116112) (lf 1646665) (lf 128108608413863) (lf 3178845)))) (node (node (node (node (lf 2617434119) (lf 3342697) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 5302214667) (lf 136905372803273)) (node (node (lf 5301723147) (lf 119856968712216) (lf 5301723147) (lf 5301723147)) (lf 25841409253391) (lf 132506252353743) (lf 66528306159669)) (node (node (lf 117108525703317) (lf 126458467762266) (lf 117108525703317) (lf 117108525703317)) (lf 12685058227) (lf 14430126230) (lf 8658034801)) (node (lf 120409073885339) (lf 68723570745373) (lf 139103322218653) (lf 3359035))) (node (node (node (lf 84122371432583) (lf 3539313) (lf 84122371432583) (lf 84122371432583)) (lf 7046897705) (lf 7315628109) (lf 7584194605)) (node (node (lf 26940249612303) (lf 138548935098396) (lf 26940249612303) (lf 26940249612303)) (lf 62125695688749) (lf 63228026200147) (lf 1117027414004367540)) (node (node (lf 5838659591) (lf 138554572243056) (lf 5838659591) (lf 5838659591)) (lf 11437260579116744491030) (lf 53332287234073) (lf 3383707)) (node (lf 8117414157133615890572) (lf 178126521466952) (lf 53332555800657) (lf 3162439))) (node (node (node (lf 5033517067) (lf 3375485) (lf 5033517067) (lf 5033517067)) (lf 3154468875) (lf 12322848423588720623686) (lf 62129722695729)) (node (node (lf 114910844690577) (lf 119859250413626) (lf 114910844690577) (lf 114910844690577)) (lf 1080961229026328720) (lf 133605092909203) (lf 2072819)) (node (lf 1253401) (lf 11511308765289616048152) (lf 14698569931) (lf 3522847)) (node (lf 6509830173) (lf 118211393167559) (lf 1859683) (lf 3408215))) (node (node (node (lf 95118293049483) (lf 1179664) (lf 95118293049483) (lf 95118293049483)) (lf 7315365933) (lf 62127843434569) (lf 1990771)) (node (node (lf 10403094675) (lf 117661569302606) (lf 10403094675) (lf 10403094675)) (lf 100617462112403) (lf 16443482325) (lf 16980549869)) (node (lf 1269787) (lf 33539064422427) (lf 68725987057693) (lf 3506479)) (node (lf 1417385) (lf 5973352521) (lf 127558852591782) (lf 3375457)))) (node (node (node (node (lf 11208302727) (lf 3457387) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 113813212455051) (lf 1080992019110232232)) (node (node (lf 81605370723237347941498886) (lf 138548666662936) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11142112669538808283150) (lf 123709085556881) (lf 68727597867061)) (node (node (lf 954862087519248530) (lf 138553095848026) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622741) (lf 53332287348821) (lf 3187075)) (node (lf 981886983818403986) (lf 103916399599773) (lf 9298154428528259072156) (lf 3506491))) (node (node (node (lf 110511187435657) (lf 3473779) (lf 110511187435657) (lf 110511187435657)) (lf 15637749927) (lf 15906480331) (lf 68727060930605)) (node (node (lf 82209907429036952849072140) (lf 113261912113206) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695672337) (lf 63227757748243) (lf 66528306077753)) (node (lf 100615582834835) (lf 100617327796375) (lf 51133398278219) (lf 3244303)) (node (lf 1812127759) (lf 14228750536) (lf 106390194929471084095537232) (lf 3359055))) (node (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (lf 96218878664843) (lf 114912858300615) (lf 13577380161132188794928)) (node (node (lf 7674638256168252850316) (lf 133053390143546) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32439284441139) (lf 1089988771796639890) (lf 1990843)) (node (lf 84122774184073) (lf 136901614297257) (lf 1810525) (lf 3260709)) (node (lf 53328528777233) (lf 118210990497927) (lf 1982691) (lf 3539287))) (node (node (node (lf 112711552966797) (lf 123154966773776) (lf 112711552966797) (lf 112711552966797)) (lf 15906218155) (lf 62128917192781) (lf 1666395641519685682)) (node (node (lf 12013723795) (lf 131955220676686) (lf 12013723795) (lf 12013723795)) (lf 133603213631667) (lf 1761367) (lf 16980484285)) (node (lf 3959644179) (lf 11584834534455803985946) (lf 123709890978005) (lf 3162419)) (node (lf 1368103) (lf 15638012103) (lf 62129454243913) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24f643b82bd1171 0x24fe23c85a508ad 0x250623683fd08d1 0xa6a4a1c3c10bcd) (w 0x218c4044945811e 0x1d36431874c928f 0x21324a4c84f0ee5 0x61c46c494b909e)) (q (w 0x213442787fa929b 0x253e36285c7109b 0x1fda4a8c5fd0d81 0x21ac38749538e9a) (w 0x1d544abc73312ab 0x1c3a4adc1cd12b3 0x21244aec73710c2 0x1fdc431886092bf))) (q (q (w 0x171c4b1c70f12c3 0x179c4a3884892cb 0x1d824b3c5fd12a2 0xedc0fa87b30fea) (w 0x25ae4af86c492d3 0x17b44b6c731101d 0x25c611d834492df 0x25424b9c08f1101)) (q (w 0xd341a2497592be 0x25e611f862292ef 0x20ba4bdc02308d5 0x2186430897d90c6) (w 0x25fe2478495077d 0x1d5a428c73310a1 0x61c0e587578e6a 0x1d0a4c0c70f10da)))) (q (q (q (w 0x260e41a87438ffe 0x21b24c2c2090531 0x1d4a4c3c70f0e6a 0x11aa4c4c7751066) (w 0x48c1a2498b8782 0x263e1d688b8931b 0x146a4c8c3b31179 0x61c0e54993828a)) (q (w 0x265e12a829a932b 0x266648383e1122d 0x1dfa4cdc49908d5 0x7d4178875910a6) (w 0xffc2f786208eff 0x123420f8464933b 0x1aee19086ba933f 0x1c4434f83910de1))) (q (q (w 0x19cc222866c9343 0x26961fe851a9347 0x72a404c97d1011 0x4a40e649a79312) (w 0x23aa4d4c3b303b6 0x160c47a49ab83ca 0x1eba4d6c8e911d6 0xedc3f889af908e)) (q (w 0x8742f949b18af2 0x22f4476860d1367 0x26d647988ef1172 0x26de42c885b0ff1) (w 0x1b2a4dcc4970ba5 0x1ffc3fe49bb8c2e 0x26fe41987c4937b 0x1f1a4e0c4a30ba5))))) (q (q (q (q (w 0x1cbc3c447c78ffe 0x270e4a985c48e5f 0x271647585a7038e 0x271e0c881950015) (w 0x1fdc3f1c8630fc5 0x1e7e399879e9393 0x1faa4e5c85b0f31 0x64c005479f8f3e)) (q (w 0x1f8c42b49cd831e 0x274624883be939f 0x173c2e985930b1e 0x27561f0846493a7) (w 0x1c3a4e8c58113a1 0x261c3c7486790ce 0x164c2c783be930f 0x2766398877493af))) (q (q (w 0x67a4edc34d0669 0x22f20cfc1a10012 0x122c1df41a1866a 0x239a4efc8e513bb) (w 0x214436249e18b62 0x1e36399878c90a3 0x1d443ecc84f0fb1 0x1f524f2c50d13c7)) (q (w 0x279e42487d590c6 0xcda4f4c72f0ea1 0x21a23c6c7550f1a 0x1dd638787751066) (w 0x1cd43bc49eb853a 0x214642887dc8ef3 0xd2a4f6c7d90f85 0x162c1df49ef843a)))) (q (q (q (w 0x230429388cc8b17 0x1f543fb49f1918a 0x27d642d885893e7 0x1d6a399c7330ea9) (w 0x1d560fa879110aa 0xeda4fbc3610689 0x1cac3b149f98f56 0x1a9c367472b83ea)) (q (w 0x27ee26a85168ec7 0x1e1a4fec3b11171 0x27fe19b837d1396 0x1fdc500c8630f7d) (w 0x281642d87e49407 0x1c444794a078fae 0xefc24e85ca9413 0x1b4c357861713ae))) (q (q (w 0x1a9c3654a0b8d9e 0x283638b88f28d4f 0x116c507c9bf0ea5 0x23ac38c88f29423) (w 0x28560a081709427 0x47a3c4c9490f11 0x6ae19184f90356 0x11ac2328065015d)) (q (w 0x25264f281cc8647 0x17da4f2c84f0f85 0x8741584a17843a 0x11a41f6806b1433) (w 0x245a50dc0ab08d6 0x23c250ec92d0976 0x1b7c50fc8e90976 0xed445c4a218dc2)))))) (q (q (q (q (q (w 0x28962fe85ea9447 0xab2513c319023d 0x28ae0558a2984c6 0x1882516c4cb0a2d) (w 0x28be338866d0806 0xd12435c7ff10d5 0x20c2518c13f05fa 0x15b448a48318e62)) (q (w 0x12ba519c8ad1252 0x206251ac3bb077a 0x11aa40cc84910c6 0x9541bf4a3787ca) (w 0x7e41b54a39872a 0x213c41e436b86da 0x109a3cdc79b06db 0x28ee235846d0876))) (q (q (w 0x28f602e806301b1 0x11aa41cc8631071 0x7ec1b4486387c6 0x9041694a3f83ee) (w 0x290e41c882e9483 0x1b1a522c2490811 0x27d44254a479092 0x2926429871c9097)) (q (w 0x292e0fa80030eb2 0x1b12526c25104ae 0x216c41d46958d2a 0x294641c8848949f) (w 0x17b2529c255053d 0x216c4054a5583fe 0x1a042f6883b9076 0x296616e834094af)))) (q (q (q (w 0x1c7638f871d0005 0x19fa38fc3fd07d9 0x1c7c2344a5b8d26 0x9e4134471f88da) (w 0x297e15882af14bb 0x1e82530c493077d 0x1a4c37947358e6a 0x298e10485ec8f43)) (q (w 0x291a532c7310f15 0xaf43304a478bfa 0x25f43df4a67890e 0x161e2c3858a8f7f) (w 0x207a2c5c5fb0811 0x29a63ce897d9066 0x29ae13d82810559 0x203a536c2390559))) (q (q (w 0x954316480f94ca 0x18b4534837e94cb 0x216c40d4a6984aa 0x7ca537c7871037) (w 0x13cc26f41f38936 0x199e333864e94e3 0x2072539c5d90c5d 0x18a441ec83d109e)) (q (w 0x20f43174a758cf6 0x29de39a837a907b 0x1f3253cc60f0cd5 0x29ee3d587cd90a6) (w 0x241253ec5fb0bcd 0x15fc4e84a7f8d26 0x2a0624b85ca93a3 0x23ca541c6330de9))))) (q (q (q (q (w 0x27ec005435386a6 0x2a162d688e90846 0x2a1e2d6842311d1 0x23a2544c1490016) (w 0x2a245424a8b8b5a 0x16cc4724a8593c2 0x146a542ca851513 0x117c28d4a8d87ae)) (q (w 0x145c1df84f10b96 0x942354a8f951a 0x2a4e016851a9523 0x2a1454ac02913c2) (w 0xb4012846d150b 0x18cc32f4a979512 0x2a6e37088d09533 0x892427c84f1019))) (q (q (w 0xc1c1a2497192e2 0x2a7e1f0846c953b 0x277e472849113bd 0xf5c1df85810b95) (w 0x11a2550c465098e 0x277c5504aa380c2 0x2a9647284c71543 0xefa553c3d7077d)) (q (w 0xf5c2ae8aa98b02 0x2aae234846500c2 0x145a556c57f0b95 0x2aac0058aaf8292) (w 0x7ac2e74aab955a 0x15fc0a3855d138e 0x2aac24c89df0a2e 0x16b447588e9154a)))) (q (q (q (w 0x2a5c2d988e50b4e 0x2292542c9e1150a 0x27fc4e38a97872a 0x23c4091802905d2) (w 0x5dc28b88f511a2 0x157436c86e10dba 0x27840ff870d0afe 0x277c5458a85117a)) (q (w 0x169c47549ff88a2 0x11924ffc9ff154b 0x2ab42ae8581154e 0x1b644d1864c954f) (w 0x271c2c08081089e 0x23a45568aa7077e 0x2ac05483d70b5a 0x8e411f846908ca))) (q (q (w 0x2a14114822703ee 0x27844ff89d5154a 0x9401684668103 0x20654489ff0102) (w 0x11924d1ca8d11c9 0x23944ef89ff87ae 0x16cc55088e4954f 0x2a86545808113c2)) (q (w 0x278455084c71515 0xa454940818102 0x2060408aa49527 0x1ac13486e11515) (w 0x7dc11c8081055a 0x27841f08229044e 0x23ca542c02d150a 0x2a8634886930d96))))))) (q (q (q (q (q (q (w 0x2a22542ca851511 0x118e0408a8508c6 0x118c4f084d50a25 0x194542c00b1516) (w 0x277c2354aab8102 0x169c2d988eb11ca 0x2aae1dd8aab08c6 0x2a12556c1fb05b5)) (q (w 0x144a543c081150e 0x23a421083bf098e 0x2aac23189e10b56 0x2392040c081150a) (w 0x20654a8081150e 0x1882231c2b11171 0x2a163358671048a 0x118a543c51d11cd))) (q (q (w 0x1b1254ac24f04aa 0xd2a528c67b14a2 0x7dc1b74aab85ba 0x2ace12a88d09563) (w 0x1ae255ac4f1077d 0x2ade36586d30642 0x268e4f085b31345 0x196c14c85e30c55)) (q (w 0x1cc44178771103e 0x1e643ce87370e5a 0xe54319837f0f2e 0x178e12a870d0e12) (w 0x2aa2384c1050a2d 0x268c1df472d8afe 0x172c474857f0b02 0x24f42f147318b5a)))) (q (q (q (w 0x1cde29786c48bc7 0xb5a2f1c5e31171 0x145a16bc2d903ee 0x16cc47489df098e) (w 0x2a9439889e10b5a 0x144c2a78aa685b3 0x15fc1df845107ae 0x23b2398caa50b02)) (q (w 0x1cc454447978bb2 0x2c01585128e63 0x117c289479d81fa 0x23943ce855d0b96) (w 0x1cc455282d90b66 0x15742118a8885b3 0x23b23cec2d90e62 0x125c1f088ef0bc6))) (q (q (w 0x2394234846d0932 0x1b642d982b111ea 0x19c03088d1114a 0x5dc034819b032a) (w 0x2a9404082d90f3a 0x172c2d989de8103 0x2042638731154a 0xb6636f88f08103)) (q (w 0x178e2f5880f0669 0x1b2c36782490c3d 0x2060408a8a8e63 0x27823cec97d0c59) (w 0x12444ee40818102 0x277624b84649347 0xd2a4f0c23b0449 0x2a26081897192e2))))) (q (q (q (q (w 0xedc0018a490f55 0xb7c1738a4a8f57 0x145c27885ce9493 0x2a9625183be9517) (w 0x2a9e2e984430b9d 0x23d2020c041077d 0x121c2e34aa98e2a 0x2aee034846c9573)) (q (w 0x1b3a55ec7ff1069 0x72255fc6cb0492 0xd12560c5b10256 0x216c3a74ac385ee) (w 0x2b1e349896a958b 0x2192564c9630b85 0x1c3c2a38acb940a 0x168438a8565159b))) (q (q (w 0x103420a87aa959f 0x100c1fe85f695a3 0xccc4f481cc95a7 0x173c0f384ac95ab) (w 0x2b5e1de83bb0b96 0x1a0256cc4490ca1 0x13f21bcc62f06f2 0x18cc3144adb8a22)) (q (w 0x84200804695bb 0x19ca570c24715bf 0xebc0e44ae38c1a 0x2b143f24ae5830e) (w 0x61c2a58ae50fcb 0xedc4d787ca958b 0x12cc3d544898912 0x127455247cb897a)))) (q (q (q (w 0x104c0bd854a935f 0x19ac1428ad8954b 0x20cc3f44ae78ce6 0x207e3178547103e) (w 0x97c0fe4ae98826 0x87c10a8aeb8016 0x2bbe4a985c695db 0x2bc61d781790391)) (q (w 0x2bce43781d51115 0x152a57ac3e10a39 0x29b41584af78aca 0x2a8e0348aa294db) (w 0x170a432c8650e1d 0x1faa57cc5491392 0x2af43fe495792ae 0x17fc2418658957b))) (q (q (w 0x261e4c3833295f7 0x20cc434c8690e1d 0x20ce22e87c58f8a 0xcca57ec9590391) (w 0x2444ad49e993d2 0x142c4f181cc95ff 0x2bbe57781c89603 0x1b2581c4790cb1)) (q (w 0x18442f94b0580e2 0x11d42e34b078432 0x2c2e11c82249613 0x21ae387886b0fb9) (w 0x25645724b0d8a1a 0x216e42d886492b3 0x2c3e377885990b2 0x2c4610b835d0691)))))) (q (q (q (q (q (w 0xeda589c5651591 0x198c36547b58f6a 0x1f763ff87dc962b 0x2c3609c83b31619) (w 0x1c3c1c0873510d9 0x1e3e3d4878e962f 0x2c66289802b0a2d 0x119258dc46f08c9)) (q (w 0x11b258ec469004e 0x217c37a4b1f8046 0xcda3fec7fd0ffe 0xfac289485f8f1e) (w 0x2c741f64b219632 0xa41124b2388ca 0x2c5a592c343068a 0x213c2f34b27830e))) (q (q (w 0x2cae09c81c89653 0x2cb622484450b95 0x179a430c8610e1d 0x9041a44b2f8bfa) (w 0x17cc11d86d29663 0x8642f94b338c2a 0xeda59bc615166b 0xb41f447af8f5e)) (q (w 0x17e259cc5f10be6 0x25e42fc4b3b87ca 0x216c3cc49798be2 0x1b2a42dc37f0f33) (w 0x61c1c04b3d8c1a 0x14661e08518967f 0x187a5a0c03701b5 0x61c2a54b43847e)))) (q (q (q (w 0x1ece3d983b6968b 0x1b025a3c5ad0e1d 0x8c4305484d909a 0x17125a4c5e70bda) (w 0x280e04884591406 0x1faa53dca7b076d 0x4e419947eb8ffe 0x2d2e04181b48fff)) (q (w 0xdf25a6c11709f9 0x279440647998f32 0x2d1c4b085c4901b 0x258c2e249618aca) (w 0x1c3c565854893cb 0x2d1e1e484569597 0x144a49fc3c9127d 0x18343354b4f87c2))) (q (q (w 0x2d4e04881ca96a3 0x28460488a110395 0x2542513c0f9144d 0x169c4d449518e2e) (w 0x2d560a08a2c9353 0x2c42572c5ad15c9 0x168457b4b118286 0x259e38b896695ef)) (q (w 0x2caa55cc71b1571 0x164456b4b2b8766 0x2b561d98ad495af 0x2bba589c5a11625) (w 0x168457c4aef8b4e 0x28462d98a1095f3 0x2b924b0c5a712c1 0x1c9c0014b5783b2))))) (q (q (q (q (w 0x1ca639480028e4f 0xa390c7210005 0x1c9400147238e46 0x1c963ac81f48007) (w 0x7d23acc75b03e9 0x1d7c0fa475b8eba 0x7d63b081f48ebb 0xeda3afc7ad076d)) (q (w 0x21b438743b78f62 0x1d163d487448e1f 0x200a3a4c7a90e91 0x214c3db476190a6) (w 0x1cf6429873c8f53 0x1db23b2c8530ec9 0x2154390476d90a6 0x1d6642a87588e43))) (q (q (w 0x1c8a3afc8550ebd 0x211c3ad4723908e 0x1eb642387ae8eb7 0x1d72001c82d0005) (w 0x20b41db475d905a 0x1ebe3fa87d0876f 0x1eca393c7f50e4d 0x1e9c39d47b18fea)) (q (w 0x1dae3d3876a8e77 0x1ca23c2c7a70f09 0x8fc4ce47298f4e 0x199e22286668f4f) (w 0x28e23d9c5b11655 0x16b456243ad875a 0x1f460028a1a8f6f 0x2c323fac7151625)))) (q (q (q (w 0x1c544b048038b62 0x211e1e08464905b 0x153428781bf08b9 0x21a450287d9137e) (w 0x2d1a429c86510ce 0x28143e048558826 0x7dc310867290db 0x2a144b0c651050a)) (q (w 0x7e00f8224933b 0x25a250dc4490ce1 0x18144b44a3987ee 0x27841a54ac58c06) (w 0x1c080897093c3 0x2c4e430865e961b 0x2c8a595c7270f05 0x5ec3d94b47883a))) (q (q (w 0x2d6e50781ca96b3 0x1942134b5d88ba 0x19425afc46b08ca 0x2d863358673050a) (w 0x2d8e09b81310e51 0x273c2a54b65839a 0x15b40be86f5139f 0x1aa459e4b67872a)) (q (w 0x2186430865896d3 0x11625b5c56d1549 0x79c2e847c58f8a 0x2dbe0ff85f696db) (w 0x24423e8b5b08b1 0x2dc60bd8ac096b7 0x18a25b9c60d15cd 0x18cc5894b759036)))))))) (q (q (q (q (q (q (q (w 0x2dde14082d29627 0xd0a5bcc1470a2d 0x7545084b7b8472 0x19ec1b687c296fb) (w 0x2e062608ad096ff 0x142a405c9f51015 0x14bc0958549140e 0x21643794b838976)) (q (w 0x2e1e3f58810970b 0x104c1e485e70a8e 0x19ec31286ee9713 0x11725c5c9f50a8e) (w 0xfb42354b8d937e 0x109c5c7c065000a 0x19e43794b919646 0x2e4e091851a8cf3))) (q (q (w 0x26325cac0250015 0x1ec440a4b9785ba 0x2e6e39488169733 0x2a414c7b11051) (w 0x206456e4b9d80ca 0x206634985d912a2 0x2e7e31f863d12d1 0x19625d0c2dd0cf9)) (q (w 0x1eec1e94ba38c66 0x183459c4ba58e52 0x2ea62588516974f 0x2eae1a686910d9d) (w 0x15225d6c3c90bcd 0x2c325d7c17b0ada 0xdb43f34b0d820e 0x6cc07b811c9763)))) (q (q (q (w 0x104c5664bb3836e 0x29ee53d84c4959b 0x1eaa5dac01507a9 0x1ca43dd4bb78136) (w 0x16642cd83be9773 0x1ab42648b4c9777 0x20ae395882a8d5b 0x13825dec6330ddd)) (q (w 0x2efe28d85130202 0xf745e0c60f0be1 0x2f1604d87289787 0x19aa5e3c3dd0be1) (w 0x19b25e4c3ff07fa 0x115a5e5c6710806 0x264a5dac459176a 0xc443514bcd87ce))) (q (q (w 0x115a351c6c10d8e 0x1ca25e7c433085e 0x116c22b80510022 0x2f4e21f842497a3) (w 0x2f563d687f10af5 0x18a25ebc3c10a35 0x205a5ecc437085e 0x26dc2e14bdb8e56)) (q (w 0x2ef63498bbc936f 0x17ca126c03d0499 0x146a5eec5f907fe 0x270c0e44bdf87ce) (w 0x2f860a0800a9387 0x26bc2e84be3828a 0x2f9e318867497cb 0x19625f4c3c90a11))))) (q (q (q (q (w 0xff45df463d8c7a 0xf745df4beb8776 0x17ec5f34bed8776 0xee43078b6097cf) (w 0x2fc60918ba897df 0x2fce16e84b10cfd 0xefa5fac2ff0685 0x18225fbc58d0b12)) (q (w 0x1ff42e24bf99732 0x88a3fec577072a 0x2fee2f985f1005a 0xd2c1a48315060d) (w 0x2ffe1ee851a97fb 0x300625f81310a1d 0x17c2601c617077d 0x184c5e34c058c26))) (q (q (w 0x15bc28f85be978f 0x302627b8ab6980f 0x2ada605c60d167a 0x1b3a606c3bb0c2e) (w 0x5640e64c0f8d72 0xd3452c41598182 0x1ac41ad86cc94b3 0x1da639387689823)) (q (w 0x147c3d888151691 0x100c55b4c138a4a 0x1db412d4c158776 0x51c0f54c178e4a) (w 0x219c1b6867a9833 0x17c260ec5d91837 0xbf41a54c1f8bf6 0x308e2fd85ea9843)))) (q (q (q (w 0x1ae2612c35b0d9d 0xd7c3694c27864a 0x5ca615c6151853 0x10f42e54c2d807a) (w 0x7e435c4c2f8876 0x102c2a64c318c3e 0x30d61d381fc9867 0x12dc5c04c37874a)) (q (w 0x170c4e4854a9703 0x2fa625d8be89393 0x11bc338486b90d6 0x30963558c249873) (w 0x19d261dcb3317f5 0x4a40e44c3d859e 0x31064de8820987f 0x2e8a621c3610d9d))) (q (q (w 0x12c45904ba388f2 0x311e03c80d8988b 0x14242a3840b108d 0x17c2423c7d50fc6) (w 0x17642f34c4987c2 0x1b3a626c3c11897 0x1d643bd4c4f8d66 0xf8c4bd851a8ef7)) (q (w 0xeec357873092f7 0x314e051800a98a3 0x19ec340830d0d49 0x315e35783be98ab) (w 0x30ee36983611875 0x27544bd8b9d08d5 0x840b84c5987c2 0xf4a62dc3ed0056)))))) (q (q (q (q (q (w 0x317628585090032 0xf8462c81010a35 0xf5c5df4c59969e 0x18c2344c5f8776) (w 0x318e4bd800a98c3 0xf42632c10f0211 0x17a43af801b0f72 0x181410285e88f73)) (q (w 0x319e09c81cc840b 0x11a2423c4bb108d 0x21143504c698816 0x1d5c57246a18f62) (w 0x2abe26b8aae98d7 0x2754636c43f0cd5 0x2982637c48d0c1a 0x185c5b04a61891a))) (q (q (w 0x27fa638c3bf0926 0x1b7421349ff8926 0x31d6120867298e7 0x258263bc13915c9) (w 0x31b45b04961887e 0x25864b08a8498db 0x1b745af83ff16c1 0x2ad263cc4930772)) (q (w 0x257c3634ab5887a 0x1e063c082ee92bf 0x171a63dc7b11089 0x2d8263ec659157a) (w 0xf0420e85e70bf6 0x18ba63fc46b08d2 0x88459d4c8184b2 0x41407e8af49907)))) (q (q (q (w 0x213642685c6990b 0x1b4a643c7dd1081 0x322e30a8c8986ca 0x88a602c3d91809) (w 0x11141df4c8d8472 0x324625d850a991f 0x1982649c4bb0a11 0x12ec5804c958bfa)) (q (w 0x25745234b018256 0x151c503850e948f 0x32663cf837e992f 0x1ed264dc55508c9) (w 0x327617787858f0a 0x1c0c3654c9f861a 0x203e40785e68e07 0x2112650c60d0be1))) (q (q (w 0x1a745cf4ca38e4e 0x5f42a44b9f8d3e 0x329e080800a994b 0xf8c28d4ca98052) (w 0x32b6033800a9957 0x32be236848f084d 0x11a2658c3950de9 0x60c3944cb38156)) (q (w 0x6143934cb582fe 0x16441df4cb78302 0x32ee2e58cb98b2a 0x19ea65ec4350c85) (w 0xa946464cbf8d26 0x159c57c4c8d804a 0x330e05282ae9983 0x11b2662c2c70559))))) (q (q (q (q (w 0x89c1584cc78156 0xb41584cc994da 0x252609589489997 0x1422666c2150be5) (w 0x1a8a503c54d140e 0x12642e84c7b98f6 0x4440c781b0999f 0x6cc07b81b699a3)) (q (w 0x335611f822699a7 0x19c266bc2150555 0xa1c0414cd98502 0x72a66dc1af0362) (w 0xefa66ec17b0b5a 0x29c2334cdf87b2 0x7fc2fc4ce187c6 0x302660486ca99c7))) (q (q (w 0x30c655b8c310e61 0x19ea672c49308c9 0x1a44368483b9076 0x33a618d830499cf) (w 0x33ae2898ca90a35 0x7dc676c2c7145d 0x33c633482ac99df 0x2a679c1ff0561)) (q (w 0x18ec3784cf581fe 0x33e64a586c299ef 0xd22212c4250ab9 0x9fc3364cfb843a) (w 0xf840358cc899fb 0x88a67fc46b08d2 0x34062f885f9047e 0x17e2681c49b10fd)))) (q (q (q (w 0x10040b64d0587c2 0x34261f08d009a0f 0x8940fc823b1539 0x80c5254a9d97fa) (w 0xaf443a4d0b8416 0x343e174867e9a1b 0x19fa257c443095d 0x1de414c4d11949e)) (q (w 0x345617483309a27 0x11a268bc3e10a35 0xffc28d4d19883e 0x2afc18e83669a37) (w 0x1c146134d1d8d9e 0x2a740128bfc8e0b 0x9401385f89a3f 0x31a62378c689a43))) (q (q (w 0x11aa425c84b0de1 0x348e2498b6107fe 0xdea692c60d0be5 0xeae1d582df0722) (w 0x349e2e985911345 0xf644eb4d298b9e 0x2aae0ff8aaa9a57 0x1b2a696c43d084d)) (q (w 0xffc1f64a7d94fa 0x34c62ec867c9a5f 0x21e2699c6170cd5 0x116a69ac09d011e) (w 0x11f43304d378792 0x1dd63ba829e9a73 0x31f24fec9fd1179 0x256a63ec71b08f2))))))) (q (q (q (q (q (q (w 0x1fd44744d3b813a 0x34fe09c850a9a7b 0x350647581dd10ed 0x350e4698179114d) (w 0x2b526a2c1791159 0x1c4c32c4ad58272 0x352623c84589a8f 0x2c0a6a5c47911c9)) (q (w 0x29dc3874b038e36 0x353604e88e494ef 0x1dbe12d87270edd 0xab415580611729) (w 0xecc1d788ba972b 0xe3436f83049a9f 0x154c27884e09aa3 0x2a643df84588aa7))) (q (q (w 0x2a0a6a9c47d0826 0x1c343858413139e 0x1c2c42586c2939f 0x355612e81fc9097) (w 0x23426abc2c71729 0x356e1d78d598db6 0x357610d81430695 0x23b442e85fd19f1)) (q (w 0xac42b6821d0dde 0x2c0c98061114a 0x23a438583891aba 0x1b7c47886930dc2) (w 0x1c2c6a9485d8c66 0x2ac0054cf98e1a 0x23946aec0ad1aa7 0xb14044887719f2)))) (q (q (q (w 0xce415582b10566 0x23cc1a6885d071a 0x7f45118d5506c2 0x23d44c8835906ba) (w 0x234437088e91ab6 0xce41c6485d875e 0x23bc1638d570556 0xebc4688d5510ba)) (q (w 0xd641ae81fd1446 0xf04543485d9322 0x251c5d785ed0976 0x33b24a3c70d0fc6) (w 0x2ef437788ef0c62 0x23b42ec894710ae 0x7fc10e86930ada 0xd2c47888e9114a))) (q (q (w 0x1b7c3708105031e 0x217409f82fd071a 0x35541b088f30e16 0x7f451183af11a2) (w 0x23d44c8835906ba 0x17f4425485d9ab6 0x23b451788ef0c66 0xaac478821d0d26)) (q (w 0xa0414488f30dbe 0x356c47a885d071e 0xd744688d5503fa 0x288c4c8835906c2) (w 0x22e2425c34d075e 0x1114328485d8556 0x2a1e3368673128f 0x23a2676c6e111d1))))) (q (q (q (q (w 0x9fc5174d5f8826 0x358e36f88d09ac3 0x239a6b2c21b1171 0xce41b44d678a4e) (w 0x33b26b4c23b062a 0x263c4684d6b8826 0xbe1f2802e931f 0x239a1f4cbdd07d1)) (q (w 0xaaa6b6c8ed0792 0x17e26b7c2410476 0x25bc3f44d718782 0x35d627884dc9ae7) (w 0x33ba01dc03b02d9 0x8ec1544cef8c8e 0x121c47f4d778482 0x159c45b4d7988f6))) (q (q (w 0x86c1584d7b8aca 0x2d9e2098b669afb 0x7f2660c70b1981 0x14e444b4d7f86b6) (w 0x346c3104d81923a 0x36164d786729b07 0x361e46c85671145 0x145a6c4c41308ad)) (q (w 0xe7c0fe4d8b89ae 0xf045c687e89b1b 0x86c1a54b8d8a8e 0x22ac2bb891e9b1f) (w 0x29fc4804d7b9af6 0x173c553859e94ff 0xe3407f8d509b23 0x36562ec88c69b27)))) (q (q (q (w 0x20d422d83f50cc1 0x3043a087431402 0x11f4386870b0066 0x105420687ca8e83) (w 0x112e2258082882b 0x167a41ac6db11e9 0x28ca6cbc3b90776 0x365c2e74a339af6)) (q (w 0x348410f82ae9b33 0x294050800a9b37 0x1b7c2ef85f29b3b 0x127c25283be9b3f) (w 0x8c01482ae9b43 0x369616381fc9b47 0x2d0c3694da78596 0x36a636786b90776))) (q (q (w 0x8cc18784331471 0x1bc4377865904e6 0xd251cc7130cb6 0x12aa007c3fb001e) (w 0x11e42e24035877a 0xabc03182688957 0x90411d81f71ade 0x36ae2fe865a8477)) (q (w 0x36b616782d103f9 0x2fba6d7c03f02d9 0x19b25f7c3bb135e 0x104c3e24db18c1a) (w 0x186463a47c58b56 0x36ce4d785ca98eb 0x1b326dac6b10d95 0x36de3588707063a)))))) (q (q (q (q (q (w 0xefa6dcc4130a95 0x13dc6c84dbb894e 0x20342f34dbd8b9e 0x20ee41d85e69b7f) (w 0x13845df800707d5 0x1c4c31988609b83 0x370e12a862a90c3 0xefa6e2c6150be5)) (q (w 0x1a40d14dc78c26 0x126405484689b93 0xfb421e8b5e9b97 0x2aa44754dcd9646) (w 0x2eec1d387069553 0x17644b788689b9f 0x325e25d8c969ba3 0x22626e9c4030c45))) (q (q (w 0x249a6eac5270a5e 0x22766ea889d0a52 0x375648485391129 0xc6c3438107060d) (w 0x375e19f82b08d0f 0x33c62018cf10c3d 0x37661dd83bd0959 0x37544884ddb8b96)) (q (w 0xc6c1a14911913a 0x37760a4800a9bab 0x377e28983ff1641 0xaaa405c80b0bd1) (w 0x3fc1834de180c6 0x1c1a6f1c3490686 0x37961de858f0c9e 0xaba67fc0ab19fd)))) (q (q (q (w 0x12a469a4de19bc2 0xe0c1a14de7892e 0x321c3404de99bc6 0xaba6f5c4bb1922) (w 0x11aa6f6c245047e 0x348a6f7cd2f19e2 0x109c4a04d238772 0x18645434df18772)) (q (w 0x30fe0e98c3e9be7 0x104c2ec8d730a99 0xf0c5fc4d738e1a 0x232423c88be97f3) (w 0x37de04e88be9beb 0x37e63da80950e51 0x37ee310840702e9 0x1c12333c2850ccd))) (q (q (w 0x4142a9470589ee 0x3e117800e8aa7 0x2a62117c5ad1689 0xe6c6684a998e26) (w 0x33462498d32968b 0x2a0a3d0c7110f41 0x16c469f4a838e26 0x37f62d48c909a7f)) (q (w 0x2a926c7c14b1b1d 0x16ac42a4aa58b56 0x2ebe2d68bae90ab 0x2daa5a9c5b316a5) (w 0x168c6034b6b8b56 0x26562d689948b47 0x30025f4c5ab17d1 0x74c5b84c018b62))))) (q (q (q (q (w 0x301e2d88c6696e3 0x12aa633c5a518f9 0x16a45c144ab8e36 0x2e8e38d8ba29707) (w 0x33fa435c5ab10d5 0x7dc6f94c7d800a 0x2fe61e48bf899ff 0x2b1a4bac71712e9)) (q (w 0x16ac5744ac78e22 0x2d1e1dc8b4695d3 0x281a5adc5b316b5 0x16b45804a078b52) (w 0x25262d889489603 0x2d92426c7191099 0x16bc5c44b658b62 0x214e2d988529713))) (q (q (w 0x5460a8800702a5 0x1ab20a9c71b15f5 0x1c542d146ad8b32 0x26561d789948b47) (w 0x301a57dc5a91925 0x16946a44c078766 0x12ae2d284aa9927 0x2b325dec7171779)) (q (w 0x1c543fe4acd8b56 0x325e2d48c968ffb 0x211a6a4ca6d1bdd 0x9fc32748478b52) (w 0x1c8c39f809e8c9f 0x37ce10d8bfc9bdf 0x21426ffc2cd1b09 0x3302428cafb0d26)))) (q (q (q (w 0x17642f44cc18976 0xb42f78cd49c03 0x241423d88889c07 0x21c423d88a69c0b) (w 0x382613f82689c0f 0x37847044e0b80d6 0xee43284e098556 0x383e36c88e89c1b)) (q (w 0xaba708c3c90bd5 0x892709c08903fe 0x17e270ac307000e 0xfac28d4e1788c2) (w 0x383670686209c33 0x2bae17c830115d5 0x386e47a86330c55 0x1c7a70ecdf107d9))) (q (q (w 0x32b45ca4e1f80d6 0xf042058a06995b 0x2f743114a0788d2 0xf0450b46238be6) (w 0x1e441aa4e218bf6 0x12b42e54e238eb2 0x38961dd83bd09e2 0x1f2a304cbdb0c11)) (q (w 0x159c4e44bdb878e 0x389e19286cc9393 0x38a643f847d11f5 0x177a715ccf50685) (w 0xfa42fc4e2d85f2 0x24546fe890887d3 0x104c2a64e2f924a 0x38ce34788f09c63))))))))) (q (q (q (q (q (q (q (q (w 0x18ba71ac6931225 0x1b6447a4e378826 0x38ee237899c9c73 0x1c36386870b1391) (w 0x6724e4c56511e9 0x101c0234e3d81fa 0x390605480dc9c7f 0x1c07e82250681)) (q (w 0x390e0a383448683 0x1bc22a7c54f0a25 0x1c2c31985d91016 0x5ec2b68b829017) (w 0x260e4c180c09c8b 0x1ae2723c2f503f9 0x11f44804e4989e6 0x1a4c4994e4b910a))) (q (q (w 0x290c32d4e4d926e 0x1c2c2ec85fd0cfa 0x393e34988cc9487 0x2eb2728c4f71861) (w 0x17f43614bad8bb2 0x1dee3bd82c09ca7 0x2de272ac1270e51 0xb341564b798962)) (q (w 0xe6c17a838c9caf 0x396e0c7838c9cb3 0xd1272ec02b0691 0x397e01482171c8e) (w 0x398600582fd0685 0x2a62731cd6f1445 0x15b44e74e6588fa 0x399e2978dfc939f)))) (q (q (q (w 0x1b3a6eecd8f1bb9 0x8c1a44e698d5e 0x100c3694e6b804a 0x321e643867e9cdb) (w 0x39be17f82f50d71 0xd12738c1931cb1 0x39ce17e838d01fa 0x202e34985fd1015)) (q (w 0x2a1a5c4c4bb1711 0x5241a24e0d9c1a 0x39de10e83429ceb 0xd141a482191c8d) (w 0x1c4442c87a09cf3 0x39ee0cc8b9490b3 0x7f273ec2e90665 0x2c6273fc35b06be))) (q (q (w 0x7aa740c6b909e6 0x2602741c00b0146 0xbdc1a149818122 0x3a1e0bc88aa9d0b) (w 0x2e22744c1cb132a 0x18345fd4b898bb2 0x29a61d78a6897f7 0x3a2e47d84131229)) (q (w 0x3a361d783b11175 0x3a1a747c4a1077d 0x29bc1984e87830e 0x1eda537c2091b86) (w 0x17645374e918826 0x2e62537c2e90762 0x8d4305843109d6 0x18bc340867d07ea))))) (q (q (q (q (w 0x29bc14c85e90bda 0x25b44ec85d904aa 0x1e1c527878b12fa 0xec410482e90662) (w 0x2c1138de08f17 0x4e4094889494df 0x178e10485e2912b 0x145a5ccc2551175)) (q (w 0x16c0414e938246 0x259274ac1b70362 0xebc68a4e978e32 0x3a660bd88a29a2b) (w 0x3a6e447812b11a9 0x2254446812b1181 0x7640ed887e911b 0xa6c4c48994912b))) (q (q (w 0x1e2468a48c1875e 0x248412a82090532 0x3a3449288c511b2 0x345435f85e88f13) (w 0x293c397884f0cfa 0x82414c87710ee6 0x245c12a82e90bb2 0x246c46b88c3123a)) (q (w 0x102c31646bf9d1a 0x230604788c08ee7 0x19ca4c4cd130e1d 0x16cc5ae4d138936) (w 0xebc389886896bb 0xf2404e845c9d3b 0x3a8609c83349d3f 0x1e62751c179187d)))) (q (q (q (w 0x5140054799875e 0xd8c1ad814c9d4b 0x284a753c009000a 0x1672754caa90d62) (w 0x3aae0d881ad00f6 0x343a717c7dd1c5d 0x24f44774d0f8976 0x173c37c8dbc9d5b)) (q (w 0x3abe3198dc29b7b 0x37c06d824305a9 0x2ac60fd8ab085ab 0x37a64ccc990a95) (w 0x6ca758c28b050a 0x23c0e54eb38abe 0x9544604eb5830e 0x3ade2b787b09183))) (q (q (w 0x1ed231ec47f0c79 0x2c2275cc5730ade 0x15cc75b4b098a6a 0x8840a183489d6f) (w 0x3af633b8de29d77 0x2cea75fc8050bb5 0x5c1074b3b843e 0x17cc6f686229d83)) (q (w 0xd441a7872a9d87 0x3b1e03881ac9d8b 0x11aa764c35d03f9 0x29c51b4ecb8112) (w 0x28a60508a289d9b 0x1712767c97d0c55 0x2ac1564ed18aca 0x3b5669083e89da7)))))) (q (q (q (q (q (w 0x1ca41eac7bb07a9 0x32a62118ca89daf 0x3b66051842308d1 0x257276dc1830e39) (w 0x18343664edd875e 0x371610a8dc49dbf 0x3b866d8827f150d 0x3682771c4990ba5)) (q (w 0x3b962e985cf0b22 0x3b9e37a86270a95 0xaa2774cb69135d 0x121c7684eeb83fe) (w 0x36842e94ed18e26 0x3bbe09a871c9ddb 0xebc0c385651385 0x19ca4e1c7150b4e))) (q (q (w 0x2a92778c407080a 0x3bd65a98ef38fca 0x172a66ac02519a9 0x159c6524ef79346) (w 0x3bee27586a49df3 0x361277ec7650e49 0xba43cc4d858c2e 0x250425784689dff)) (q (w 0x394e38b8e52895f 0x3c061d7856713c9 0x174a781c6911679 0xfd43054f0583d2) (w 0xefa783c5e90bda 0x6fc19b44498892 0x5fc76d4f09853e 0x804785c7251db7)))) (q (q (q (w 0xeac7848393040e 0x1e3c3bc8b1706f6 0x3c261d7870f0e6a 0x16fa777c12f1ddd) (w 0x95453b4f0d8a6a 0x19141df4a77875e 0x3c463578a609e1f 0x3bee33e8efb0d01)) (q (w 0x3c4e04c80950e4d 0x173a78ac4a90ba1 0x1f8429d4f1793ae 0x1924601453b8ebe) (w 0x36ea3afc6710ce6 0x36ee3af87e18942 0x37a78cc25506f5 0x368c67a4f1b80f2))) (q (q (w 0x87467d83431bc2 0x1b3c18d8da89e3b 0x3c862ec86809e3f 0x3c8e6f082690555) (w 0x2cd2792c6b10d9d 0x20ac3214b358492 0x3c9e20584669057 0x3ca61b086130da5)) (q (w 0x1764432881b0c5d 0x3cb640b8f069e57 0x3cbe18b831d0685 0x26525b6c58516d9) (w 0x79c2e94f31813a 0x1be44dd4f338932 0x104c53249bb93ae 0x3cd61098de294cb))))) (q (q (q (q (w 0x174a79bc1e90b9d 0x34f447a4f39935e 0xbce59582f29e77 0x2cae49d85651239) (w 0x363279ec091180d 0x18446894d8d8736 0x1c8c3a5818c9e7f 0x1d2e05682ae831b)) (q (w 0xbca7a0c2af1171 0xf0423342f381de 0x4e44f487b29e87 0x3d160558a6c93d3) (w 0x298a7a3c5650de5 0xa046d84f498792 0x35344ad4f4b8512 0x2b41584f4d9172))) (q (q (w 0x101e20380449e9f 0x35e443c84791105 0x3d4e30a85f69ea3 0x248a7aac4f71cdd) (w 0x14a44484f578e26 0x3d6e23d88f89eb3 0x3d762e185c70aca 0x19ca5c2c5651709)) (q (w 0x3d7e24d861905a2 0x3d8612e82c50559 0x7321a9c3531121 0x3d960958f63813a) (w 0x3d9e1648213055d 0x1ac47b4c3630d9d 0x1fac28185489ed7 0x27ae10489ea9edb)))) (q (q (q (w 0x139c21680991bf1 0x15242a58cdd0982 0x2b2450283f70eae 0x159c43289e50e1e) (w 0x3db457e4df982f6 0x142a7b6cac912aa 0x2b2457e87dd0a82 0x11e44b2454192aa)) (q (w 0x2f4e0358bd29edf 0x2394474885511d9 0x22242b2887c9ee3 0x289e27d8a269ee7) (w 0x33727bac71d1049 0x15c43da4ef39de6 0x1d5c66e45718aea 0x3db60c38f6c8aeb))) (q (q (w 0x350e69d8d4315f9 0x3dde47c817d114d 0x19b27bcc2191bc5 0x18343694f7b8472) (w 0x241c09c88c29efb 0x3e060c087aa9eff 0x3c6a7c1c73319b9 0x10b42a54f1b859e)) (q (w 0x21944f28a051f0b 0x37e44544f878ac6 0xba487c90f120e 0xdc0a180a70442) (w 0x3e2603c81b2805f 0x67600280070339 0x3c6a7c5c46f01c5 0x1fd44674f8d8936))))))) (q (q (q (q (q (q (w 0x3e460c388ba9f1f 0x3e227c9c07b035d 0x334c6e44f89874e 0x45c0d74f95889e) (w 0x5aa7ccc5891f2f 0x4c457e4f9b822a 0x30b61ae8c2c9f3b 0x3e7e1ac82f91c85)) (q (w 0x3e7279fc2d11e7d 0x3e7604c8f13196e 0x1b3a7d0c07101b5 0x3e540d94fa39cde) (w 0x3c3623a8f0c9f2b 0x2e062a58b810a91 0x3e961b186ab0d9d 0x24c2708c2091c21))) (q (q (w 0xd8c0fe4fa78aca 0x3da63598f689f53 0x7f27d5c63311fd 0x45c0b74fad874a) (w 0x149423a89649f5f 0xba425d86809f63 0x3ed62b087b49f67 0x8f400f4fb78ac6)) (q (w 0x19b41448a86803f 0xea414381ae9f73 0x3eee0c58726850f 0x295e1e485d914ad) (w 0x2c0a7ddc1891f75 0x306a60fc3c1183e 0x17ec5504fbd8d26 0x3efe1d081fc9543)))) (q (q (q (w 0x35c23aac75506ad 0x12d43d54fc183fe 0x1ca47c387b49f87 0x25404c81bd037e) (w 0x234412a8b269f8b 0x1432593c2dd05fe 0x1a8a5edc50b17b6 0x158442287b50c06)) (q (w 0x1fd45648f9d0e52 0x2545ed81bd0262 0x257442485270132 0x3e12351c8670fb2) (w 0x158c56485bf0376 0x21943fb8a050d46 0x2292351c52712ba 0x1e6c1c04f8583ae))) (q (q (w 0x2cfa3cdc70b0d02 0x159c4524b3f84aa 0x3f1e1b08f7c9f3b 0x6147e4c4190a99) (w 0x3f3613c81fc9f97 0x1a027e7c2091c01 0x15d43f645458a8a 0x104c0bd8b5a8aeb)) (q (w 0x21e675a88789fa3 0x3ad60eb81dd10e1 0xeb27bbcf7711a5 0x238449d88b502f2) (w 0x354067844e875b 0x1c6c38a8936819f 0x3f564ca88e29fa7 0x23722bac57516d5))))) (q (q (q (q (w 0x75c5784d0d9a1a 0x3f660ea88ac9faf 0x15027edc1db1121 0x23822a0c5290256) (w 0x1d140ac4fdd8a72 0x14e449d41598eae 0x3f744474fdf913e 0x3f862bb88b49fbb)) (q (w 0x171c2e185651c09 0x24dc2bb88b09c0b 0x227c29489129163 0x3f867f0893a9fc7) (w 0x21ba7f2c09d19b9 0x2412437c1dd03b6 0x3cbc6f14fe79f56 0x24147d586f49fd3))) (q (q (w 0x72c3f28db89f57 0x6cc27c811c9fd7 0xed46a1411d835a 0x3fb62778c7a9a87) (w 0x247a580c08f1601 0x14442fc4fd59faa 0x61c48f4fef867a 0x1cc06e4ff191c6)) (q (w 0x21f40c388749fe7 0x3fd60e681c9011e 0x5247fbc14b0015 0x3fee0ca855c9ff3) (w 0xed4469887911f1 0x117e22f855c90f3 0x2d3c5f68ca913a9 0xf8462489791ba6)))) (q (q (q (w 0xb454e49d58c46 0x3de2654cb0d17fa 0x13cc5df4f7983f2 0xc1a7fec3e1169e) (w 0x361c46b4fff8636 0x40063088a869b0f 0x212423f84831fd9 0x257474b8ac912ea)) (q (w 0x5ec46b4fed8bfa 0x8dc71150039146 0x2b0e09f8ac2a00b 0x51c721868d0a2d) (w 0x299e2fe8a66a00f 0x54a804c02d0449 0x1e4c3ae83b70c7e 0x257c34e869f06aa))) (q (q (w 0x17f431e884912a2 0x378a31fc95d105e 0x21826f1cb251c2a 0x2b944554e158bfa) (w 0x954539500b95e2 0x40363198b0e94e7 0x403e10c82450be5 0x5c24d3c9a70535)) (q (w 0x108c005501189ea 0x222c29488a8a027 0x192c2228eb0a02b 0x1a4c4ba464b8c9a) (w 0x37c20280469d63 0x92c71f501781b2 0x31e636b8c789c7f 0xdf2756c28f1d59)))))) (q (q (q (q (q (w 0xebc1bf437d875e 0xe061d7838086ff 0x265a1bdc3af06f5 0x16bc69b4997875e) (w 0x36262d58d889a6f 0x3f5a77cc5a11df1 0x16b47e545a78b4e 0x30fe1d98c3e9f97)) (q (w 0x3a8a74fc5af1d3d 0x1c4c31e4ea38766 0x2c262d28b088c7b 0x3b426d5c7171b55) (w 0x1c647864ed18b42 0x1c5e38b8a669e1b 0x3a221a0c1030681 0xebc64c4a67875e))) (q (q (w 0x16c62d88ad49933 0x27a256ac3bb1b09 0x16bc7b249e98766 0x27ae1d889ea8b5f) (w 0x2c5a6c2c1d51fa1 0x1c644a74b17875e 0x178e1d885e2929f 0x34ea5c2c7151709)) (q (w 0xebc42d45b38b66 0x29be0fb8a6e90b7 0x562419c5ab1065 0x16a45ed415983b2) (w 0x34ee2d08df897b7 0x39f26fcc3b31d41 0x1c645844e7d875e 0x16962d28f0c9613)))) (q (q (q (w 0x3d1a3ffc3b30ffd 0x16ac6dc4e898e2a 0x3a861d78f189b73 0x2cfa2d7c3b50b5d) (w 0x1c444284b3f875e 0x16a62d48dea90a3 0x36ea589c7131625 0x16845c24dbb859e)) (q (w 0x16ce1da85b28b43 0x26025c0c5ab1701 0x16b459345ab8b56 0x26060eb8d3a8b5b) (w 0x196a01ac3bb0069 0x9c28d4b278c66 0x34ee13f81fc970b 0x2e2a6f5c6470ce1))) (q (q (w 0x2bc25c5ca05149e 0x20c46d54f0d8256 0x21f40ec88969e33 0x3d960ec88709e8f) (w 0x24944948a3310b1 0x157c79b4fd1924e 0x2bcc0e98f649faf 0x3d963998a6695e7)) (q (w 0x11f469b501992aa 0x22bc0be8916a037 0x407e17e800aa03b 0x2362810c21d0c45) (w 0x1e0246ac8d50a4e 0x28e436147818006 0x38367068a2e9473 0x19ca778cef10089))))) (q (q (q (q (w 0x3f6443f50239a5e 0x3fb44984eb59d6a 0x2a6440485ec9fb3 0x11a4236846f0782) (w 0x40961e08b929013 0x3cd2813c7bb07a1 0x102c0364f3583f2 0x345c11f89d4a053)) (q (w 0xdf211fcc491a0a 0x36824eac39502f2 0x2fbc1df4a8b9516 0x33722c0c57f0b02) (w 0x235c4518875011e 0x1d9c0008210a057 0xc2c11587590efe 0x2cfc1bf829f04e6))) (q (q (w 0x2764000c255132e 0x61c3a787531396 0x1dfe5bd8b248eb3 0x248a5bdc2dd167d) (w 0x40b649a890d0a4e 0x2472817c8d511c1 0x7fc51250318ace 0x2aac2f650338782)) (q (w 0x146c25883c10d02 0x7fc52f4aab8a2e 0x40de17e8e74a06b 0x2cba81cc1dd1571) (w 0x1764555503b8782 0x40fe1098de0a07b 0x34da820c14913f5 0x28cc564504388f2)))) (q (q (q (w 0x37403881eca08b 0x8f411241ed81c2 0x23d475888f0a08f 0x412682383489d63) (w 0x23ba825cd4d053d 0xe32758c8ed1d62 0x16d4822504d873e 0x413e1d788d0a08b)) (q (w 0x414646883af1d61 0x23bc36e8d3d1fb1 0x11aa69ed04f0cee 0x3d0a7ecc0a91c3a) (w 0x2c6c4724f4388de 0x3f6c426cc67109a 0x17644b3840b0782 0x17f431986931032))) (q (q (w 0x23bc47a88f10a72 0x25c258dc89111da 0x2c6a633c2fd0292 0x1a4c2d04b1b8dbe) (w 0x414e29c88908b43 0x2c6c69e904f1d62 0x213258dd0531fb6 0x18cc4b3840b0782)) (q (w 0x17f434988190bb2 0x23bc47688f511e2 0x20640389028909b 0x229413181930142) (w 0x23b447a88f10016 0x16d45188d4103ae 0x288c477884d1096 0x12c441d48199636)))))))) (q (q (q (q (q (q (q (w 0x17f434985d90782 0x23c40a3851b0a2e 0x23bc47388ed11ea 0x206658d88190a4e) (w 0x2fcc4b8484d9d62 0x239c34981470a2e 0x259e29388f511e2 0x17f434986331471)) (q (w 0x28e647688f511e2 0x28e25f9c1472079 0x215c424882f0a62 0x12c460e4a3992ba) (w 0x24cc81681470a2e 0x213451c892b1c9a 0x1b7c58d85b51032 0x1b0c0ff8a589033))) (q (q (w 0x17f451286930cfe 0x213647688f511e2 0x3a2251cc81920a1 0x2ff24dbc565136e) (w 0x213252cc34b020e 0x219c4248a4f109e 0xf04258895d10ca 0x239c0a385170a36)) (q (w 0x28e458d904f0a4e 0x3c62426c8ef1032 0x291c74e86330466 0x23b447a88d10c7e) (w 0x206482781570656 0x401a31fc8ef1636 0x62438e4a399096 0x28942a489f90416)))) (q (q (q (w 0x20c44b687eb0c7a 0x3a74024856512aa 0x234400588e90bfa 0x14c445c88ed11ea) (w 0xf042588aaf0a6a 0x51c28b84d30a36 0x18fc29388e71472 0x206658d8819109a)) (q (w 0x102c472846f1965 0x15945678acd10c2 0x23b447a88e90bfa 0x12c455788190016) (w 0x28e40a3851709a6 0x213431f852711ce 0x1b6c31fc8ef1636 0x22444258e429033))) (q (q (w 0x2136293853911ce 0x28e61d7881911a1 0x2c6e0eb89cd1149 0x222c44b89811135) (w 0x245c4c0892c983b 0x25647074981915e 0x28e431f812311a2 0x256447c4cb39032)) (q (w 0x120c7da4d3d91a6 0x171c2e187291c9b 0x2a72744c539024a 0x1b5c54e4eb18cee) (w 0xfc5dd8f889e33 0x3c6216ac0db05aa 0x2440c863f1966 0x239c64886a29967))))) (q (q (q (q (w 0x32460918147039e 0x123c5dd8f97077d 0x1c405182d5092a 0xf045c98d6c85ab) (w 0x23940e7847908b6 0x61c45282d51a9a 0x1c5c43b8fdb03ae 0x255441787330f8e)) (q (w 0x23b446888e912ba 0x32cc36c81d11172 0xb5640c8a390c7e 0x149c7b68e4d0b8d) (w 0x1ca40018747027a 0x265404c80951d12 0x25547c387f70e66 0x4f60c3895912ba))) (q (q (w 0x239c448814713f5 0x383a3a3c5270a72 0x234445c832b027a 0x6c24fdc00b01ca) (w 0xfc5dd8f891f5a 0xe9c0d64b93807a 0xd641ae81fd00f2 0x22940858b9302d6)) (q (w 0x3f6c6a0813f03ae 0x16d400589fb03a2 0xb5440c8a390c7e 0x42c0f1816a85ab) (w 0x2394626846693f7 0x3a5c7f68f6f08de 0x3136433884f0bfa 0x15242db86250cb1)))) (q (q (q (w 0x2a72312c5fd0a9a 0x179c31288e909a6 0x146c28b83c10962 0x14e44738891028e) (w 0x1fac4278c4d0a4e 0x25744aa8867105e 0x2447685fd0dca 0x31360bb806900c2)) (q (w 0x4f670780e50279 0x149c659c51711cd 0x313409e800a9c9b 0x4f646888b90656) (w 0x1f743998c911e31 0x313647688b912aa 0x16e44738b790a91 0x25543f58c4d0a4e))) (q (q (w 0x75c452819511d2 0x4f40bb80091fb6 0x27ec01e834096f3 0xd0607e8fdb033e) (w 0x21da626c1911f09 0x20bc1a687170682 0x3934626895d12be 0x2de400580fd020a)) (q (w 0x22e447685fd027a 0x2c2c82380dc827b 0x206409e82d48683 0x4f6477863f1472) (w 0x120c2b0873d13f1 0x3a5c5648ab9013e 0xb564ae87f71ede 0x12c428d86252075)))))) (q (q (q (q (q (w 0xb542938e4d11ce 0x61c09180111f0e 0x20bc4688959132a 0x25543f5873312ba) (w 0x23b47078867109e 0x2b946c042d58092 0x189609181471fba 0x18fc36d828f05a9)) (q (w 0x2bf216ac13d1472 0x40d451247178246 0x21dc054846b0782 0x3dbc55c846f11ca) (w 0x213c4ae87f71d2e 0x40cc52c473d90ce 0x5245578e4d0a36 0x2c39e852711ce))) (q (q (w 0x6b239ec867109e 0x1cf4476481983c6 0x4f451c863f0db6 0x3e7447442d585aa) (w 0x7447638f848e7b 0x2de618383170632 0x31362938a1f0a15 0x1b5c36c8b79131a)) (q (w 0x239c2938a47069a 0x16d44aa87dd1a82 0x7fc5eb85ea931b 0x3782648cfdb028e) (w 0x291c2de86610566 0x51c6488349069a 0x219c417884f131a 0x3f6c36d85fd12ba)))) (q (q (q (w 0x27ea4c6c00b11da 0x149c523834d1726 0xd226c0c10b11ce 0x3a267ed813f1922) (w 0x32447268aaf14b1 0x3604744834d148e 0x35042fe8867109e 0x3f6c09f8f850b6a)) (q (w 0x263436d88ed03a2 0xb5409e8a390c7e 0x32460c98f84931b 0x1f7409186d71899) (w 0x5ba6c0c8e712aa 0x7441a283070632 0x360436b8fdb0012 0x239c2938a47069a))) (q (q (w 0x23a471888e49b03 0x147423684b11c63 0xd240ff85eb0782 0x3a267ed8147069a) (w 0xf041598eeb0bd5 0x291c2de851b0cc2 0x213c6c081471d12 0x2554433882f0fd6)) (q (w 0x23b47ed85fd12ba 0x19c6488f85032a 0x32460bb806900c2 0x39344768977148d) (w 0x2c08180fd020a 0x28e431f898d1922 0x27a09ec2d5027a 0x1ed439f8fb1090a))))) (q (q (q (q (w 0x4409887290e46 0xb5601f80da813f 0x29ea09ec13d11dd 0x2ea42a4448581da) (w 0x1c8e4aa87eb0c7f 0x362239fcafd0246 0x4f4479497790da 0x263636d8d7a827b)) (q (w 0x386251cc4fb0369 0x3302523c4e10776 0x239c452852702f6 0xf1c7db4c9191e2) (w 0x4c457d85c30e52 0x239c2938dfd026e 0x26f43ee88ed11e2 0x4c41e387aa9983))) (q (q (w 0x36066fe8afb026e 0x176447a8841197d 0x239c36d8cc10976 0x1b7c02488ed11e2) (w 0x2fcc4594cbf91d2 0x14e40bd8c1d1983 0xdb44c68ac90e7e 0x22e44338981109e)) (q (w 0x123404349819446 0x1b472b82c7010f 0x23940558a2b08d2 0x3076131840b0826) (w 0x2aac70cc1471121 0x1f9c29c896d06da 0x30742a5870d0fd2 0x22942ec856702f6)))) (q (q (q (w 0x22ba386c8ed11e2 0x14e40bd888b1982 0xdb44c68ac90e7e 0x26043868867109e) (w 0x3182386ccbf027a 0x1fd441a498d80d6 0x1b944b34aab9446 0x2aac29c88351122)) (q (w 0x20d6511886706da 0xe3c41c8ba10719 0x15942e189b70fee 0xf040ff896e9073) (w 0x19f428d8349107e 0x224416e884b028e 0x1a4c41c8539109a 0x23c436d85d911ea))) (q (q (w 0x28472b483991da 0x28ac7a28da492cf 0x23c45f9889092df 0x84c6d249b791da) (w 0x256c04482b1055a 0x25bc1f54aab8246 0x145c28d84e10776 0x2409e88391556)) (q (w 0x20d41318e71197e 0x1c3647486df0e1a 0x1a4c2e18b8b0ff1 0x239c47a884d0976) (w 0x319c005483991e2 0xfc434b8c9c92df 0x14240728c1b0d02 0x24c400585d90976))))))) (q (q (q (q (q (q (w 0x15842b189131272 0x1f745648e970fea 0x24e6433836d12aa 0x20e2555c4bb1e41) (w 0x2c47a82fd0aca 0x383241cc70d0db6 0x1b6c18e838d0542 0x84c4258ab103fa)) (q (w 0x52461082fd206e 0x20d438688390016 0x359c49c4835827a 0xcac1b886db1073) (w 0x23c249cc70d106a 0xf045d0c8ed1ba2 0x30840ff851b17e7 0x20d449c800b0292))) (q (q (w 0x1c3647486df0e1a 0x23f241ac6a31329 0x1fd447a49399e62 0x48c4ac88d0983b) (w 0x413c0048a9d18c3 0xfc43e54c678e1a 0x24b4286850b079e 0x291c28b4c9d9bfa)) (q (w 0x32fe04f8994948f 0x1f743998d8111be 0x2b242b1856112aa 0x3a2614780491983) (w 0x32747448cbf11b5 0x1ccc3ee85610ac6 0x1244aa8ac91d2e 0x32fe4738527051e)))) (q (q (q (w 0x2ac0ff8bf308d5 0x11bc6308a4717fa 0x2fce65f80091d2e 0xdb45f98539136d) (w 0x413c65f8867109e 0x7f25f9cc670e1a 0x258c7024c6786b2 0x32fe3518fd492c7)) (q (w 0x1fd4702c6d711e9 0x61c3914e89931e 0x25640758fc49d2f 0x25543998b3f1faa) (w 0x1fd2763c70f0e6a 0x149c78cc8f5075e 0x1ccc3128e969e43 0x23d42b283af12aa))) (q (q (w 0x234479088e71e32 0x2fce5f9870d0dae 0x327a74bc2cb207d 0x2bec3408c1b07e2) (w 0xdb44aa87dd0976 0x10647954c9f90ce 0xfc44fc871d04aa 0x3c866fe8afb0032)) (q (w 0x3e5e25d8fcb1b01 0x3e767cb8f311201 0x2a740728f211069 0x171c39989590246) (w 0x1fdc2e185630ac2 0x25543ee88e712ba 0x265241ac98f1172 0x2342790c71f0112))))) (q (q (q (q (w 0x153241ac70d106a 0x1c7462e818b082e 0x641f889f90f52 0x28740728dfd15f6) (w 0x239c41a800b125a 0x23444aa87eb0fba 0x158c2b085c717e6 0x263c4ae87f70b86)) (q (w 0x2c3428b418b8e1a 0x2fcc0c5800b0292 0x20d67ce89388317 0x393249cc8e71e42) (w 0x239c312851b1952 0x2554399818b0a4e 0x3a240c5c70d131e 0x2abc0054f9d8e1a))) (q (q (w 0x3e7429388e71f5b 0x327a0c5c18b17e6 0x2c46f80e50bb2 0x10fc5424c9f91b6) (w 0x3e765af84650772 0x158c4788f9711d9 0x2b243ee87eb0ac2 0x239c293904f12aa)) (q (w 0x22481a4f978e1a 0x3e741e089951ba2 0xde47184fb1875e 0x145c47284b10826) (w 0x1ccc0a485d91f62 0x219c1b689550fd6 0x23c41d788651036 0xebc4b2846f11da)))) (q (q (q (w 0x3e5c09e800b11a2 0x62e3868bf30316 0x146c1e083af1741 0x29640ff88d10292) (w 0x2c0a4818b1c9a 0x62e5f9870d1f2e 0x62c46886d71e31 0x3eb447385270e1a)) (q (w 0xaaa0c5cbf30316 0x23a2386c2cb0426 0x29541a4418b8316 0x306c41f884b12da) (w 0x295647685d90cf6 0x15725f9c6e10315 0x12c478cc5fb18da 0x157c2378c1b0d82))) (q (q (w 0x2b244b285d91092 0x23441d788ed12ba 0x29527cbc8f50d26 0x393428d84b10782) (w 0x14e44738891028e 0x23d43498f970a4e 0x4f40c58bf311e2 0x2fce0a38bd694ab)) (q (w 0x62a586cb0d1539 0x239252aca550db2 0x1b7452a4f979ada 0x104204418b8316) (w 0x298423240418c36 0x243c38b851694ab 0x35ec45c8ac90a4e 0x243e0bb81931446)))))) (q (q (q (q (q (w 0x2c0c78a232089 0x25be0c5896f1ace 0x243c271898111d1 0x62c4b780090326) (w 0x393431288e6921f 0x1894586496f8a4e 0x3cec293896f11ce 0x243c4c789550e66)) (q (w 0x25be64888e8921f 0xe5c25b84111589 0x2be42a583090d82 0x7f445286930f42) (w 0x23b447888e911ea 0x1fe44fa87f70fc6 0x35ec2e187fb1296 0x64c74b8d57072f))) (q (q (w 0x62c0bb800900ce 0x25ba3fcc13d121e 0x23a23fdc00b031e 0x1fee1b887fb1072) (w 0x2b244258ab1072d 0x40dc1a58d7b0426 0x2c08180fd031e 0x5dc19587f90ff6)) (q (w 0x145a1cbc90f0316 0xe5c29c8d671c32 0x213439f88e88ff3 0x3a5c6ab8d7b1c8e) (w 0x138c00580670326 0x5dc1cb87f9020a 0x1b8c09e890f0316 0x6640cd800a872f)))) (q (q (q (w 0x23d42bb88a48ff3 0x413c41ccac90ff7 0x64441c484d832a 0x1fe4426904f0016) (w 0x213c1b689b69073 0x149c473853910ce 0xe5c3fc8839209e 0x1fe636d83978316)) (q (w 0x36042a6841311f9 0x20d466048398976 0x1c7c41c892d11be 0x239c4748c9d0ac2) (w 0x1840248dc902ee 0x1f74399818b0346 0x259421989550fd6 0x21363fc904f1592))) (q (q (w 0x37242348c61148d 0x11bc0c581a300c2 0x23a43fc904f12ca 0xe94383484d909a) (w 0x33bc5ca81fd0cce 0x19c5fe8a9d0426 0x154c2708aa309e6 0x5dc38b8e4d148e)) (q (w 0x67c29388e7072e 0x62c426904f0346 0x21f238bc7f9027a 0x24e464f484d9eb6) (w 0xfbc274842717aa 0xf041f685090772 0x1fac3ee873311ce 0x243e219904f12aa))))) (q (q (q (q (w 0x239c46885611069 0x25543f587dd0e66 0x22e44878f9d0866 0x240cf81a51592) (w 0x11bc1cb832b0dca 0x3f40828e4d12ca 0x1fe4827818b0e2e 0x3c8241ac8e9027a)) (q (w 0x3e741f683b9084e 0x23c443588e4921f 0x3f2441c493991da 0x25c04f48398976) (w 0x243c41c8901132a 0x1ccc2b08c9f12b2 0x11bc4aa87eb0fba 0x23a456489650866))) (q (q (w 0x5dc1958835051e 0x413c0828e4d0012 0x4f40c5871701fa 0x2e8204fc7f911ce) (w 0x40c1e0834b03fe 0x3f428e87f9209e 0x62c38b8105013e 0x14760f88e94813f)) (q (w 0x1c5e03480610e3d 0x27e1cb86d9013d 0x32fc49843978dbe 0x1d5c3fa86770dae) (w 0x263c45c88e90e1e 0x258a3fcc8e70a4e 0x2c03389670e2e 0xef471d4835a09e)))) (q (q (q (w 0xd3435d894f0776 0x41434783450d22 0x1b5c41a810301fa 0x23a447385270ff2) (w 0x177404f818b027a 0x3a24474468f872e 0x238a35dc09f072e 0x1c8c2b286d71d8e)) (q (w 0x5dc38787570c4a 0x23a44c7868f0316 0x14c41cb88b9013e 0x247a35dc6bb0a6a) (w 0x3dcc60e8aa31eba 0x259456487f708de 0x3e7c7ef47f992ba 0x1594391483583fa))) (q (q (w 0x1c3c3ab862511d2 0x355c82787f9106a 0x2c0338e9712ce 0x1b5c347818b02ee) (w 0xe5c09e809f0d76 0x1b7404f868f155e 0x24e4474409f813e 0x2e3a1cbc8e70317)) (q (w 0x28c06d806d007e 0x1c41cb849b131a 0x16d47ed8d411f0a 0x4f40058a2303a2) (w 0xfb21cbc09f1ace 0x62c24d8f9d1a0e 0x239c09f810b0a4e 0x3f6c6a08f851446)))))))))) (q (q (q (q (q (q (w 0x74409e85b5072e 0x36b46a04397813e 0x2de41a346258b6a 0xd043128e7106b2) (w 0x126c4c680a301be 0x7440058a4700e2 0x51c7c285b51a82 0x168447a43419fb6)) (q (w 0x3aac1c788f111d2 0x3e142da8d4103a2 0x51c5c9816c8b43 0x2d542d086258216) (w 0x3e141cb83410216 0x16d45118fdb1a82 0xd0604f81d1027a 0xfb420080f702d9))) (q (q (w 0x126c38b8f9d0016 0x3134293818b0246 0x35047ed81d111ce 0x288c43387d90b6a) (w 0x291c24d8aa2872f 0x51c2da8d410016 0xe5c0a38a891fb6 0x27c09e83411fb6)) (q (w 0xc4410183548683 0x180c4af86c10bd6 0x152421685070f96 0x1fdc2b28af70b7e) (w 0x21945028867109e 0x3814293895d1092 0x4c409b87270f2a 0x23a43518187039e)))) (q (q (q (w 0x1d5c33b832b11a2 0x55c47380490e1e 0x18fa1cbc8ed1fb6 0x61c31fce050aca) (w 0x219450288d111d2 0x3f6c0058397028e 0x30cc232468f813e 0x23a47cb81870936)) (q (w 0x149c28483c111a2 0x42425884d711ce 0x1a3c180813f0216 0x219c43287d9140a) (w 0x3f6c6a08f850dbe 0x4f42da8a231172 0x23a2347c341013e 0x2c1cb81470c7e))) (q (q (w 0x21945028fdb02ee 0x5aa1cbc09f1636 0x3dc4f08347208e 0x22e41cb810301fa) (w 0xd043478fdb1446 0x119207bc09f03a2 0xf047cb849b0846 0x3ae41c888588683)) (q (w 0x1b0411b860306aa 0x3b744248693158e 0x1c8439487911c72 0xd042868c01026e) (w 0x1f6402488e70a4e 0xd0646888f110ce 0xcac1a0814712e1 0x288c4768157027a))))) (q (q (q (q (w 0x2c3708b791fb6 0x27c2da80f71a82 0xd3482489fa8683 0x1d1c36c88f5158e) (w 0x288c2da8d4111e2 0xd047c28fdb027e 0x3dc36e809f01ee 0x27c07b8f85138e)) (q (w 0xd062ec8e3681ef 0x23c41a3c8e911ca 0xd5436b8a8686ab 0x126c31088651036) (w 0x98c06f803f209e 0x28451e824f04be 0x74474b896700e2 0xb344768f851fb6))) (q (q (w 0x28c21aac5b51a82 0x17647de43979096 0x12c41cb88f111ea 0x23b417e86db0212) (w 0x3f6c005810b027e 0x2b1436043979f0a 0xe4c25884311c9a 0x2bdc2a48b0f0722)) (q (w 0x13942b2869310b2 0x61c47885a111ea 0x257442488e911a2 0x16868278865140a) (w 0x359c0c5849b1fb1 0x35040e8862511ce 0x3e147ed800b0b6a 0x42c09f85a1209e)))) (q (q (q (w 0xe5c7c28fdb0016 0x27c07b88ed06aa 0x126c4c545a1827a 0x110c310866e8c4b) (w 0xa240d7859d0772 0xd6475583a900f2 0xd2c1a284d10426 0x1b5c36f83010212)) (q (w 0x2c09f810b0b42 0x35047c282cd06aa 0x27c0e885b51fb6 0xfb21aac13d01ee) (w 0x126c23580e1007e 0x744473818b0152 0x16d46a082cd1fb6 0x10b4562418ba09e))) (q (q (w 0x1a7c34e85bf15ee 0x25ac4af87f7140a 0x9ac2b2895d10ca 0xd6447488f503fa) (w 0xd2c1a28213069a 0x393428b818b0dae 0x32b408180fd020a 0x23b458d82cd209e)) (q (w 0xd540bb8fdb1a82 0x4f407b809f0b6a 0x37c01f8e8e8207 0x1c40508a3d1f32) (w 0xe5a0c5c2cd12ce 0x35047c2818b0dbe 0x3dc0818fdb0b6a 0xd5609e809f03a2)))))) (q (q (q (q (w 0x38e416e86931a61 0xe5e085813f0212 0x3e5c054849b08d5 0x135447385090782) (w 0x1f641b683970962 0x2c3a388f110ce 0x3e1447681d10316 0x3dc7ed85b51a82)) (q (w 0x40c1aa904f027a 0xc040844355813e 0x4fc085835509b2 0x74409e818b0016) (w 0x16d46a08fdb01ee 0x271c04f81031f0a 0x27e04f81031f0a 0x12fc7e140f791e6))) (q (q (w 0xd5624d8ed88207 0x1b845fe802314bd 0xe5e00380050dba 0x2b452f44d98436) (w 0x9046aa459d8436 0x145a2d0c2af0562 0x19be4d1863f8992 0x5b2347c1ff1bc1)) (q (w 0xab445c469f89ea 0x1aee18e81fc8d47 0x7aa391c6f90d95 0xb3c7f94747836a) (w 0xfaa3c8c0a303fa 0x131c4d1479587fe 0x8fc7f786ce8ff3 0x2cd47bc4835969e)))) (q (q (w 0x2407e84249073 0x243e1eb89d6884b 0x145249cce510e61 0x90c021451587be) (w 0x1c8a021c6730812 0x33fa204cbbf07fe 0x18342f9894b8472 0x1324590494f97f6)) (w 0x2c54383496396d2 0x260665c85ce92df 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,427444833521986852773855329796914216648718),(1,220453289410566),(7,1188999232510689289),(15,126455515504777),(23,8523328107792261324935),(26,1008923428546789520),(29,7416311777694326096007),(32,596751179678757247349001887889),(33,596757224307841808043638653062),(64,95),(67,72845492303143909704466573),(79,614087779472288341232139903070),(103,71334740848004539675189385),(123,74961887142613322904117342),(129,34759827421229969580310534),(142,465519862336850895076083253388),(158,614090803521052000414520320094),(168,117659959230615),(169,13577312604388663763017),(172,8782516118010110189787700361568270),(197,4888602985113667842125120987603083),(198,27202970889757340920266758),(206,119857237680263),(207,119859250954395),(208,11437801014920722300950),(213,121508719665298),(246,554660008236408864685138469000),(249,72846045714492562034884760),(250,222104838832168),(258,13208413748962376736809),(279,1558296054712582203),(285,102266997956777),(287,74962330121229603585056975),(294,70124486732194071539032209),(323,5111711970866114490478215791067284),(362,62871558931738411075223692),(363,131953275027600),(364,1532018),(377,34456525915544701768908806),(401,7674777888649368436870),(416,13355960679953819361322),(419,13356424607341898162218),(425,136349642858551),(426,1085487920612253835),(437,136351858475160),(438,3449203),(444,916185041101049062167285293083),(445,1414163272303001642),(446,1414163272303001626),(447,1414163272302936090),(448,1414162721943142426),(459,986388935453491335),(469,11585118260682304167978),(470,94909975115756512467681327),(475,220457719136328),(490,15053002578592818323462),(500,8523413693231168536710),(515,1049431081818857606),(516,626472924439892976819351748809),(522,27506272503543844001349638),(530,66499000698578074529357971),(548,130306960687304),(549,995390085313699978),(559,66499000698579723998519450),(561,93469629595694),(578,34457559077345613054541847),(580,29017319088589939268976656),(597,12987016787981905813536),(599,72543814313632103021019278),(620,120408805597319),(650,968389382095683719),(652,118211594076231),(654,4543804506497413293108400376414352),(669,36271058496239748084465688),(672,316941969976580766388065665049),(674,111829881506892948152139803),(679,995415928602190022),(681,133055739748507),(696,1837521980522823709),(698,37782289526197034418413582),(704,9298244507668504617179),(707,139103053766856),(709,936859236700323945),(718,7637789816663504404615),(720,6899915548466227757198),(721,12987070831177098764368),(722,12987052816778924777545),(723,1288082823701569558),(724,34760233285634986286137366),(725,38688983890908008111407121),(726,73448995856134408210202671),(727,10551929466763308433433),(728,3209985700644520198158),(729,576504186167099414),(753,31435871654542306642878486),(772,36271648864101102147436584),(785,9150666051479267508390),(786,1085481319381712967),(798,13577366650333038387277),(799,133605092925590),(805,9298240007363049431182),(807,131957301805227),(819,15906513073),(823,8966131047950527881366),(828,940873120095320660024565923891),(835,134704335896755),(839,96768768434215),(842,113643749955256794804297784),(847,7859263322892843270280),(848,36272091640008665385730100),(849,96768432914478),(851,139104933011688),(854,9335146994218279608473),(861,103916265373864),(863,5030636814205906635218876694396975),(897,1139547610829095133),(898,134706416558269),(900,118207903088787),(902,1085468127255675049),(903,237503102304318),(907,8486466158036507517062),(910,213856219643910),(911,8486466158039661658246),(912,216055242899462),(913,139104932921565),(914,213308745809960),(915,222652312666118),(916,224851335921670),(917,224853617901608),(918,123709890977992),(919,3449143),(920,1121530463741853896),(921,3514655),(922,3547451),(923,113643749955257344492765209),(925,3350797),(926,119857237205085),(927,532352905987343453395267878938),(928,2292107901804066561900119276527630),(929,3514641),(930,3547409),(931,544750442739634438176733528204),(932,3547417),(933,932341891634348167),(934,3383583),(938,4427475311459307946008),(939,3547423),(940,5821333837407952465225613327065102),(941,218256548134952),(942,220455571390504),(943,9187564032779745624237),(944,3187043),(945,139104933011640),(946,3186983),(948,162179173138438),(949,3350823),(950,3186987),(951,17531121683048928624328710),(953,199025228611626),(954,38689094494803009225408526),(956,3547439),(957,1918682085339255078928),(959,8486331036855090684078),(960,17531416866987303042629638),(962,168780672630856),(964,4908912644208484424444254643159087),(965,297140370178339762276472905775),(966,10588710351726105116694),(967,3547447),(968,596749970715936040035852312712),(970,1049465170840576134),(971,15435980899),(972,4722789854223926706202),(973,319423290368873197568212156442),(974,233653469265962),(975,2842939),(976,14020088512500852293692),(979,136355079839911),(980,3187015),(981,3099395317538511470598),(982,218258695880776),(983,3318099),(984,222656742391880),(985,1288077325875019802),(986,224306009833544),(987,3394610777814538125334),(988,59485062437019035034756677438475403335),(991,3023183),(994,4722776354421503148046),(995,3514703),(997,27506272503542194532073478),(998,3187027),(1000,64685206127272410331078795),(1002,3383639),(1004,3449175),(1006,3514711),(1008,132505379938449),(1009,3383643),(1010,2842911),(1013,3514715),(1018,4612122917624927993888),(1020,8302021239699354034383),(1021,138548934877277),(1022,309517654397566396361548759069),(1023,1396163716999209010),(1025,576509136654090295),(1028,4198958958653245862689292671123494),(1029,309521584070648511597482836006),(1030,2941263),(1031,1400676665629884486),(1036,56825306493165181198278796),(1037,3416427),(1039,29622150982825471176687658),(1044,200666509836360),(1045,37480832969660159670714408),(1046,4612122917624391122976),(1048,3481969),(1049,38688983890914605919617038),(1050,4949507178814094298067711963881623),(1052,8929264587446643253417),(1053,35063091988392191936053318),(1054,203965984227370),(1059,1022601344229814078840305811543),(1061,12416393279),(1062,8043708236831950323793),(1063,3449191),(1064,309521584070549424160954171448),(1065,316940156329556390618482655294),(1066,12322888962033217830991),(1068,37783396492988639789695036),(1069,4722789854223926640666),(1070,96768433111086),(1071,15975159621249294188566),(1072,4612194982366194303038),(1073,968388282986643591),(1074,228707009282110),(1075,230906032537662),(1076,233105055793214),(1077,316947410474810426097557692478),(1078,2842959),(1079,83572548182049),(1084,5801308950768048714567620959264800),(1094,117659959230487),(1098,123154966257689),(1102,1117015863091470423),(1112,9298239962829606887517),(1120,3357573160184586698769),(1130,8265105217604838694970),(1159,9335065932723656450247),(1160,1117015867252736089),(1180,76171514204273412019036360),(1182,95667176218673),(1183,100949475365906288218857546),(1184,113813011112078),(1185,1612398074985767010),(1186,11142112670088899674129),(1187,138554371612844),(1188,26599578080276728229601294),(1189,1135044011469643943),(1190,1008908577555570715),(1191,76171514199764864320585902),(1192,13872496542763753201752),(1193,2892063),(1194,235304079048766),(1195,190773858123838),(1196,38689094625415645897162774),(1197,4722789855321626165262),(1198,227057741840446),(1199,38690090808160015501213752),(1200,76171477306276165937881288),(1201,75264598474116210959696072),(1202,38689205319405182097276960),(1203,1085463728873414795),(1204,3099395317540793450536),(1205,38690090862203211029659704),(1206,3481959),(1207,76473745668184817652080828),(1208,8486326530506415587462),(1209,1035907085977903119),(1210,36574286196931022201487422),(1211,1562799103845982278),(1212,9150666051479267770566),(1213,118211460325511),(1214,3481963),(1215,116562259992721),(1216,123708481208477),(1217,111526358554691710335696904),(1218,91277699689437103546294314),(1219,38689094494807957900247062),(1220,38689094494803559316799526),(1222,114363102224523),(1224,1491007),(1225,118210788794503),(1226,1288079525166710798),(1227,1360119526280519694),(1228,8043712770668483002454),(1229,1013423728900579470),(1230,76171477306276165937889480),(1231,1085481323408703627),(1232,14020088512500382261301),(1233,123709286916303),(1234,118211527385238),(1235,232751467506954641783738548238),(1236,1288082823433101326),(1237,88521223381088),(1238,121504357154906),(1239,132506252378321),(1240,29017651170518961222123548),(1241,1044962122311065775),(1242,8338468814851498491950),(1244,132506252337312),(1245,1139547611097473245),(1246,3514721),(1247,3481935),(1248,132506252288160),(1249,37782510941179011878092822),(1250,554635826620639246415076442126),(1251,120407060603014),(1252,138544975421531),(1253,3416379),(1254,102814874558598),(1255,309519165333412422423310213146),(1256,1013431426891784399),(1257,139103322103968),(1258,1414199006430904349),(1259,139103322218696),(1260,3481903),(1261,11437814525719537303574),(1262,1085491219147604166),(1263,123709286916174),(1265,2810143),(1266,38689205319407381120532512),(1267,3088727),(1268,3209985700644520198170),(1269,38689426680315922522431502),(1270,2810191),(1271,1040432131183337622),(1272,9150593984536427307062),(1273,2892119),(1274,3416445),(1275,1121496924475826326),(1276,213310893555784),(1277,55616380669045303061651592),(1278,12215238719),(1279,1085485721589465289),(1280,3383631),(1281,2596388618048186500223332623056913),(1282,3416411),(1283,4219253764885110406635521900691482),(1284,16644055165),(1285,1139547611097473208),(1286,16644055153),(1287,2744607),(1288,24181431293142290527371281),(1289,16644833409),(1290,7932928698149116207240),(1291,1044962120432017583),(1292,1040432130981970062),(1293,1085489020191482032),(1294,8929260079443331440723),(1295,133055537406035),(1296,12550070355),(1297,1425471),(1298,13208413754460270542886),(1299,134702188167317),(1300,842269899086766219),(1301,932347939015483531),(1302,118211795402899),(1303,9150670557827942449320),(1304,842274297670213779),(1305,1135030266030686301),(1306,1080987070167130256),(1307,1040445877024571527),(1308,74054823978158554413744268),(1309,981898531508961418),(1310,6494024117452704669832),(1311,136351858475181),(1312,833263249520951440),(1313,2454458798891753094048029967007792),(1314,7674750867052342616200),(1315,599232500292500697545736077446),(1316,17833685210871661313736710),(1317,1918659564040838266886),(1318,1918673076490464280582),(1319,3416435),(1320,316949224343263285846450257976),(1321,11142112676136213594126),(1322,1085484072322023622),(1323,34760417735058025800417318),(1324,8929174493463661822102),(1325,13651153631026661179442),(1326,102266461053066),(1327,837765749099577482),(1328,132505379938511),(1329,13208332681418425950255),(1330,13355929148158552530991),(1331,86446239585475346231984142),(1332,3984830019282997207066),(1333,103915594293390),(1334,96218677321870),(1335,69519950035413761118060678),(1336,1103514963975757970),(1337,13355960679952678346799),(1338,4280162598437968822346),(1339,4722789854223926706223),(1340,1085497268072218825),(1341,34457559077345613054541842),(1342,13208990287230585815110),(1343,9298248997517256466510),(1344,132506252443855),(1345,1711436585461579836),(1346,9150670557827942711496),(1347,1135039612819210412),(1349,8302003221998886633617),(1350,118211393167510),(1351,8302003220902328230038),(1352,936862535235461255),(1353,14429773959),(1354,91268995047467),(1355,85770296074299),(1356,1657393389933035568),(1357,1794106),(1359,1040449725315760270),(1360,68727329415273),(1361,114363102093451),(1362,1558296054712623133),(1363,15101173920),(1364,16913268865),(1365,13651108585133172252722),(1366,1080963428250878096),(1367,133605092679827),(1368,136351858401432),(1369,12482633771),(1370,121510196502728),(1371,1135044011537268948),(1372,106389641527148872540094481),(1373,932353984919879819),(1374,3023201),(1375,16712106153),(1376,10551929457416452915225),(1377,828762948898070675),(1378,36573880323514957748928556),(1379,37783396492988639521259576),(1380,38689205319407381657403424),(1381,38689094629935189986885658),(1382,4722780864068645937214),(1383,4612122917624525439038),(1384,27506161805062804009533446),(1385,127007620407462),(1386,1121528813467541680),(1387,1080987619922919581),(1388,138554371711148),(1389,73752592532275843088703636),(1390,1630371792168960074),(1391,109412682498185),(1392,109413823348873),(1393,1121528813870252208),(1394,1288079525166710806),(1395,1135039612819579088),(1396,3615976219646072840234),(1397,73448995856160252103032966),(1398,8523206506205483950226),(1399,316941969755170284161741307926),(1400,10551960980964577091606),(1401,85772108693537),(1402,1040449725517127830),(1403,12765709902292852490266),(1405,12618090910408166268998),(1406,4722789855321626198038),(1407,38689094571372448556695569),(1408,2332702436106670082203650411929617),(1409,13577312604388730871887),(1410,61057026490673648194666635),(1411,1085494518957400233),(1412,12987052816778052313120),(1413,1035925232752582790),(1414,599232500034115663481835536518),(1415,38690238436163497690366014),(1416,100616656593031),(1417,4612194976867696492592),(1418,1121530463809020113),(1419,4722789853673566847002),(1420,14430126215),(1422,114363102478471),(1423,932356186828890247),(1424,1035946125889749192),(1425,8486466158589753508040),(1426,8486331036855090659496),(1427,13577380167729594302512),(1428,1896072624640639046),(1429,9298276025712023183453),(1430,15906644173),(1431,13208413754460270772294),(1432,824256049930616982),(1433,136904701657257),(1434,1040455771153162409),(1435,1121523315976364201),(1436,8560329705974331457736),(1437,1040455772629491847),(1438,136905574195431),(1439,1414180314733232175),(1440,62870046267194771252543623),(1441,1080992019110232231),(1442,8117409665079062012051),(1443,8486488679886492393677),(1444,891425031574052344718489616454),(1445,4462635249165255837419295248351370),(1446,9003002017000365203609),(1447,127008023134415),(1448,1121528814205984976),(1449,10551893428619433951249),(1450,118211795427475),(1451,10551947470165225160721),(1452,10551947485560401297437),(1453,34155069322977379728179217),(1454,23879015370797896138178574),(1455,981899081869263046),(1456,1135039612819472588),(1457,224855966539786),(1458,123623216985053249566523402),(1459,316950432973840415855202492445),(1460,1121529914053157077),(1461,1558314196654481437),(1462,1013430326641533073),(1463,127558852591655),(1464,10551947485560871034905),(1465,9298280541963484373200),(1466,229255422951498),(1467,851277648030400656),(1469,1414228695392411695),(1470,24181431293142290326044689),(1471,1508769654561849426),(1472,856689267197407851383156326406),(1473,36574249208860685067567129),(1474,118207567487111),(1475,2941275),(1476,34760454700609265621196879),(1477,8458081755156015649684280656486482),(1478,492728548786953075409384194062),(1480,69521278372141998269890760),(1482,792729753094414482),(1483,101167351095319),(1484,837769589873303595),(1485,198463056855046),(1486,111610229284998),(1487,37783396502006285545832488),(1488,73148498165471405511524390),(1489,13577366650333038387279),(1490,30830486416546749686562822),(1491,75264524642109967228846280),(1492,14429634643),(1493,16711065657),(1494,13208386727914704134223),(1495,1558314196654506013),(1496,3039579),(1497,544757697290793403921059741836),(1498,6775131975356348764950071230414920),(1499,25390357139784014084825098),(1500,179771359182854),(1501,139103053611165),(1502,14020088512500852465756),(1503,1089990971021230278),(1504,1085494518957547718),(1505,1085494518957662409),(1506,1842015679511912458),(1507,1121523315976626377),(1508,132506990485703),(1509,132506990485680),(1510,127008022667399),(1511,12322848430735546228806),(1512,1012735900909727103666564030482),(1513,130305953980587),(1515,14429634631),(1516,199018182058061),(1517,6936839127603273488371326264623110),(1518,127008761258150),(1519,127008022642823),(1520,968358042658750598),(1521,118207768879242),(1522,1085491220020101280),(1523,1085481871217631337),(1524,103367400792108542938767439),(1525,1089990971021205705),(1526,1089998118048161993),(1527,1135039612752502985),(1528,14429085719),(1529,118209782161479),(1530,1094477526137757862),(1531,121510733349021),(1532,297137346941367964621597106216),(1533,75264524642109965081100456),(1534,8929061901822569136274),(1535,127008023060630),(1536,1540294300318351379),(1537,1121528814004502732),(1538,1121523315976560841),(1539,1288077325875019790),(1540,1135044011537268957),(1541,9298280542513911357661),(1542,1135044011537342665),(1543,9298280542511964815540),(1544,1139547610493149365),(1545,59485386977857125768675234441385836614),(1546,1135044011537080521),(1547,17531343052985563827470346),(1548,7932924198948072251536),(1549,38689906390261073732845630),(1551,911193692718559914615343013959),(1552,842273746773524627),(1553,1612416766616059942),(1554,136905506611381),(1555,1135041812513849533),(1556,136904768413865),(1557,136904701305001),(1558,6752269527285920612497),(1559,15101173963),(1560,76171514204273412018962632),(1562,1139514621654532253),(1563,139100905865373),(1564,132506990280785),(1565,9187523510829667696793),(1566,8892393620597372199057),(1567,10551960978765352484889),(1568,2974049),(1569,136905573720217),(1570,1035946125621264467),(1571,53199119357155448965939336),(1572,1044962122311327951),(1573,1612351895497400390),(1575,136903493353653),(1576,1139547611030405333),(1577,932325396946477190),(1578,921139219441970303187357958226),(1579,1139547611365736648),(1580,127008023118031),(1581,69521130735134064464044180),(1582,6937391252185562137352696987500616),(1583,1089990971021189321),(1585,968388282986676362),(1586,64383048328715367900954771),(1587,833266547921584281),(1588,113808983597131),(1589,1950108670390173718),(1590,1135039612819472587),(1591,9187564043225576104141),(1592,9298280541962209190092),(1593,133604354646154),(1594,1121528812326559913),(1595,10551947485560669921312),(1596,133606837706953),(1597,62476312257366017395436919340032163912),(1598,7933036814229268979851),(1599,7261726632732959085979889155498082),(1600,1630356946144419851),(1601,1040455772629557383),(1602,1040449725315375251),(1603,1544798451580682290),(1604,136904768299161),(1605,136904701190297),(1606,100067437764751),(1607,130306356682952),(1609,12322934001327489499150),(1610,111225898316026437949849648),(1611,34760011924705551143452694),(1612,232760536037143348928926007322),(1613,995415928132460742),(1616,1121528813870399686),(1617,205060126621702),(1618,104575551798932480008347677),(1619,116008611299462),(1620,599232500034174211926862971030),(1621,118211392749703),(1623,65894168840374084862853258),(1624,114852675792881974466011165),(1625,14094090326),(1626,224854087524358),(1627,222657211752454),(1628,123709890822301),(1629,123709018407069),(1630,13429788193594314203180),(1633,792729752825897095),(1634,1085463729074946190),(1635,932356186829086859),(1636,8486322025257252274310),(1637,896312544523829383),(1638,1044962122311000233),(1639,1013430876330262673),(1640,1121528814205788361),(1641,8117414157133615882380),(1642,1049465169229701263),(1643,1040428282691272873),(1644,1085497266528559277),(1645,544755278406032920444406988938),(1646,10551947471814962421774),(1647,1040448076048335047),(1648,7933036814230610911367),(1649,127008761233447),(1650,1085481323207401670),(1651,136904768422005),(1652,1103514961828012178),(1653,118210788909194),(1654,1531994),(1655,9335169526511208620205),(1656,70428415436174596618125454),(1657,96218677100583),(1658,98416425255046),(1659,14020102025498824507437),(1660,309519165333412422422504808462),(1661,1040432681274695830),(1662,1085495065357689003),(1664,8523413684433464967302),(1665,8892339564757392293904),(1666,1040455773166624934),(1668,69823804979453883109982342),(1669,31131758528153741401669642),(1670,8855274904080005603375),(1671,111829918476942290041921591),(1672,1878064824006098994),(1673,1085495067438088337),(1674,11437499272096421175334),(1675,127008023109782),(1676,936862535705018507),(1677,128107534688406),(1678,1121530460318908568),(1679,599232499111764944048062873743),(1680,127008760782983),(1681,1135039611141693582),(1682,1121528813870399654),(1683,1013431426086076573),(1684,123708950970525),(1685,9335092956520846581959),(1686,121510666264714),(1687,1049465171377447046),(1688,1666395641519857714),(1689,1121528814205796553),(1690,113259361722383),(1691,12322888959833724805134),(1692,111225898279992691517685777),(1693,130304208887976),(1694,4422075381112023131038135575904278),(1695,1540279456911474743),(1696,15033565217),(1697,510087516992149416944947429398),(1698,1008892084880891931),(1699,13577366650333306880080),(1700,576949579437753854169768378502),(1701,113257281757265),(1702,13824811023),(1703,12483739711),(1704,56826413423925238221193362),(1705,932341339932188806),(1706,842272098110234792),(1708,2072634),(1709,2072639),(1710,113811198722191),(1711,14630379595),(1712,74962293182675219765354664),(1713,1990714),(1714,100616522227758),(1715,117655865139289),(1716,136351858450599),(1717,12550004811),(1718,126458199138375),(1719,101716571013289),(1720,127008760971335),(1721,2332732147574122905174322905923610),(1722,995415378779332754),(1723,833262149740863630),(1724,1080977166776803345),(1726,824254950485901447),(1727,1121498024323154088),(1729,9150634525731381903510),(1730,4169374031659319664657),(1731,8265123232005697019962),(1732,1504252308690165830),(1733,133605092409491),(1734,103916399558813),(1735,968374537145409671),(1736,9298172442926768193692),(1737,56826413423925238221193367),(1738,1035927977571672118),(1739,1135028616763613340),(1740,9298172442926029996188),(1741,1040455770549117063),(1742,96217066512527),(1743,127558852501670),(1744,123709286916241),(1745,96768768532615),(1746,1085466478122492072),(1747,132503232192687),(1748,623997044361407791257462669479),(1749,13577348635934797389872),(1751,7416311777694326096017),(1752,1121528814205984944),(1753,132506252443860),(1754,139104932921525),(1755,9335174027362191507637),(1756,1558296054712623130),(1757,1121528812594897041),(1758,1103505618394939548),(1759,1508763056686776390),(1760,599232500292500700848365093064),(1761,1630362445313171503),(1762,1121523315976298665),(1763,1121524415823773900),(1764,981896331680506002),(1765,1013423729169260689),(1766,569519219266552935536223912070),(1767,9335151509361906786461),(1768,38689869442727530151264294),(1769,1117024664621293736),(1770,1103483076057931942),(1771,6752314571529672384654),(1772,1080981022584717456),(1773,8855450586257318068368),(1774,7932924208295196156042),(1775,1049465171444646094),(1776,96768768655499),(1777,599232499111769452597506064552),(1778,76473561182720885484126380),(1779,1085491219280551951),(1780,8929075413172348158118),(1781,1139543210835968173),(1782,128104850071694),(1783,23575750664013640577925126),(1784,981898531710288010),(1785,73146875099735434166681735),(1786,8855364996965891448886),(1787,927841582420713487),(1788,1396163716999208998),(1789,614088687900872197106937569428),(1790,12618090910408166268950),(1791,8892375602350840471697),(1792,1612351895497400358),(1793,128106460790951),(1795,7600761199081552486428),(1796,1067455378080784550),(1797,130305752514731),(1798,76171477306276163790143656),(1799,2072666),(1800,108202698242195238399959087),(1801,96768767614991),(1802,37783396483986388471644222),(1803,8523413690482456576143),(1805,1630441611157323818),(1806,569518312424582741825109966982),(1807,69521130766643865874161798),(1808,1040432130981437511),(1809,2103172047373022330904),(1810,8855450582408893153424),(1811,1121523863249158325),(1812,8265069165717538734161),(1813,6789226069126523469958),(1814,124806852157619),(1815,1062225701984066208323351543830),(1816,12766128796981783052314),(1817,1099002567986659442),(1818,9298122849998177460310),(1819,1630356947285434410),(1820,1794172),(1822,981870491076845706),(1823,128103306305670),(1824,62871780364736984255660168),(1825,968375087236792473),(1826,37783396492986990186438681),(1827,842273747646120104),(1828,1135041812513841332),(1829,8929151952371149840465),(1830,945838393240854617),(1831,9150404784419448447030),(1833,13872496542763753201720),(1834,1841985993033531402),(1835,1085463728873414798),(1836,6899906541816393212058),(1837,6936818042713054355603),(1838,896317493198766215),(1839,6899911046515666509959),(1840,6899911046515263619206),(1841,101716235460671),(1842,13577366650331360264209),(1843,103367622207080622914215958),(1844,139104932765880),(1845,101167351849095),(1846,136903225057464),(1847,9298262511619103187123),(1848,6899906541816393212043),(1849,6936818046012461760659),(1850,968375087236792467),(1851,1040432681274720431),(1852,8523238036351483216022),(1853,8080516174183870578843),(1854,11437499272096421175318),(1855,136901614297260),(1856,9298262528113656627335),(1857,62567851719293908819239046),(1858,828762948898177171),(1859,119857236893723),(1861,1008926177123631179),(1862,102266795712559),(1864,3394610780563317194774),(1865,14430126103),(1867,1085468127255666827),(1868,837755298705260571),(1869,963872585039691799),(1870,1909594969065898043),(1871,12322888959833657655343),(1872,1414163272303001647),(1873,10551960980966120595481),(1874,968358042658816138),(1875,1121498024188764299),(1876,134705208270977),(1877,41875225666782005104206695762565955729),(1878,131951059410991),(1879,13356005721448120803375),(1880,569508639874179046496250413171),(1881,6936696433977169379421),(1882,123155772473377),(1883,1824026575072108616),(1884,1837537373954220104),(1885,1040432681274515591),(1886,6863017558368784269427),(1887,222109000056931),(1888,10847144907794660253719),(1889,74962256293718159898493070),(1890,1842038771873669164),(1892,833266548458487961),(1893,114363102445583),(1894,1040445877024596103),(1895,233653469462570),(1896,106390084321065885076029457),(1897,932341891634380939),(1898,8523413693231168536719),(1899,30830781564451929039388678),(1901,213858971246598),(1902,227057741840443),(1903,1121530463808970936),(1904,76171514199765414411894955),(1905,123708950970513),(1906,123705796829329),(1907,63145347830456799898220095703066435610),(1908,9187573055923462873297),(1909,792729753094307879),(1910,123709286514833),(1911,213858702778378),(1912,8892123369431062618246),(1913,27808651514376343727087630),(1914,227808473205771007812301963281),(1915,123709823811791),(1916,12765583798204147130397),(1917,921139219441970303187357696050),(1918,162181455118376),(1919,38689869402176441069002778),(1920,316941969976580762539573641245),(1921,136905372786805),(1922,123709018022033),(1923,891425031574052344718489354278),(1924,316950432457173936011221524522),(1925,2176950012070290743302),(1926,86441664482177448709169177),(1927,1139543212782420168),(1928,9335174032310597722319),(1929,222654258888719),(1930,1085491220019675281),(1931,139103322046624),(1932,623994625698017236170212327529),(1933,72845455256526777952116878),(1934,1040432681274704047),(1935,623997044361407791257462661287),(1937,837766299459616934),(1938,139104932528309),(1939,936862535235256395),(1940,1121523314298642585),(1941,38689869442727530419699754),(1942,1010267275345448851108805279782),(1943,103916131229862),(1944,10551947481162623344672),(1945,123708950945937),(1946,8929061902373466005673),(1947,123709823328401),(1948,132506252378272),(1949,9298140851200600817696),(1950,10551929466763845304337),(1951,1085494517682217105),(1952,96768164479022),(1953,932356183070220359),(1954,932341341543014539),(1955,981868291314892833),(1956,108202661326189092844003375),(1957,1121528813870096557),(1958,62266099753603486932271126),(1959,932341341542989959),(1960,1080977169931051089),(1961,1121523314097201318),(1962,9298262516566905512115),(1963,1080987064529297504),(1964,83569393999959),(1967,1121528812259319953),(1968,842269349196734606),(1969,86441664446150301964304406),(1970,129665337636698339227729934),(1971,824254950418817166),(1972,136903493329049),(1973,139104932503705),(1974,2596388618048186549767325765558304),(1975,316946805790553200696800821280),(1976,12323460989012868259920),(1977,9298140877039728304144),(1978,200662080110598),(1979,8043708259925653831707),(1981,1085497268139008167),(1982,136905372786872),(1983,981902378725490711),(1984,27506161791550352840015878),(1985,15827716276895894183950),(1986,10469777441),(1987,316941969976580760890507526170),(1988,76472675437228434505547921),(1989,6493974569610130817105),(1990,72845418363038630533013646),(1991,623976789503702350425024282656),(1992,837769592356388891),(1993,66498483964537087903039633),(1994,39216688545572550453213186462837874828),(1995,126458200178759),(1996,66196547657538609962229900),(1997,55617266144289887205113992),(1998,74962293182698311858643142),(1999,1094492919233421465),(2000,62870046285209169762017416),(2001,76171514069136283052466355),(2002,136905506594969),(2003,9298194897145512566875),(2004,1121498023584923801),(2005,940910601038889697840082829372),(2007,7859141725703172726934),(2009,111829881506892948957519927),(2012,1135039612819316912),(2013,1824007880823758854),(2015,1139514622124392616),(2016,127008760193063),(2019,1121528813870047385),(2021,190221619183627),(2022,98967926169768),(2023,13208386727914703872047),(2024,41875712504037242514240564064210632764),(2025,138554572284001),(2027,123705326968925),(2029,10201341985),(2032,9298275991627162722397),(2033,9298122867041077305433),(2034,86441553765685859706994717),(2035,1135039061318017102),(2036,8929075414271926919334),(2037,232760536037165868024762417166),(2040,1135026965348057115),(2042,5801308944721869864794707848331286),(2043,968374535333232778),(2044,118209782145162),(2045,8117553796212875042955),(2046,9039994594235728453839),(2047,1103514962096447634),(2048,9298244507665215881385),(2049,981886983817609243),(2050,3874072990348069928984),(2052,1035937327380496551),(2053,86446239585475346231984150),(2054,38690238436166246469435454),(2055,1040455771018895529),(2056,7859263336086982803592),(2057,986402131471908998),(2058,7895909108658951888924),(2059,435805674616520401644369838214),(2060,539789009958180625717269889038),(2061,100949475365900790123339790),(2062,8486484144393913065499),(2063,842273747645841542),(2064,74962256293718160435437736),(2065,72846267097939996992471174),(2066,14428987415),(2067,15052930516600733884422),(2069,5801308944722312811832458984415264),(2071,9150593984536695742522),(2072,9150566911255912357917),(2074,837765747488931879),(2075,968376736571383955),(2076,12987016787982040104977),(2080,120410953146515),(2081,100949475365906288218857486),(2085,11142761196131822420006),(2086,6899884019420209848474),(2087,1523775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144a4c5c2631991 0xc7c08f498f87fa 0x257208fc16d02e6 0x25dc6dc49b78102) (w 0x278646b88d312ef 0x144a1a9c3531179 0x100c1fe86cb0d06 0x2a764ab8db89513)) (q (w 0x239447a871102fa 0x23cc46888e9114a 0xb6a57cc0811a9e 0x157c57c4b1b8506) (w 0x2de636b8af98dbe 0x1dda5c7ce090ce1 0x353404089971eca 0x3ea40f54b9391a2))) (q (q (w 0x2e4c45c82c7059a 0x1a0c33886cf0566 0x18642cf8b21165a 0x2b9c5bc896316e6) (w 0x74436b8d970dbe 0x8c28d4b798b92 0x1c4c5b34b93804e 0x23a447288f50c66)) (q (w 0x2d9e04088ef114a 0xe544538db91155 0x1d3c4e58a0506fe 0x2f560408e872016) (w 0x223a60ec6d716cd 0x1fb40f48757187e 0x5ec6c28aa510ea 0x235c46988a311ba)))) (q (q (q (w 0x157c5bc8c1d1176 0x2de604086df1a9e 0xd2a438c09110e1 0x145c28d868d0f4e) (w 0x1a34549834a8f4f 0x2abc7fb85170016 0x30ce12a88b88d1b 0x93c619896703d5)) (q (w 0x1e9c091814717aa 0x30625eac1d10d1a 0xfac0fe851b1b76 0x258c5b98c250c32) (w 0x172436b8ae7000a 0x2414748891e9833 0x30643d38bd50246 0x172436b8d9715ce))) (q (q (w 0x157c0e88b790d1a 0x1c4438989348d1b 0x23443468c1c8f4f 0x258c57c468d8dbe) (w 0x1a3436b8d911b2e 0x5ec4f04af9983a 0x23924f0c8d71146 0x1d4c4df88e91b12)) (q (w 0x1b7c23789e12016 0x2d9c2548af30102 0x48c4f08af9028e 0x13c428985170782) (w 0x1a342e98d9108de 0x1a3636f86d70abe 0x2a4c0118a5f1e99 0x282426b814d000a))))) (q (q (q (q (w 0x346c30b85130246 0x7945738cb907fe 0x1a3436b81d10b92 0x3ce404086df1a9e) (w 0x1eda4f0c68d0b22 0x2b9c0e88d1b0246 0x32e44d784131382 0x157c4f08905123e)) (q (w 0x278634685910dae 0x25644ad809110f9 0x1e9c4728af38102 0x1d4c4ec899695f3) (w 0x22e469a8ff51d5a 0x1aac1b3823b16cf 0x353c1ff86d30d96 0x2d9a5bcc0810dbe))) (q (q (w 0x14549802314be 0x2de428984d7029a 0x353c0918cb915f2 0x1a340f381e50dbe) (w 0x2be604089e103a2 0x1fac718818711d1 0x2d9e04087a712aa 0x2d9c36583ff1971)) (q (w 0x145c28d84b10d06 0x1b7c6a7868d15f2 0x2bcc69e468393c2 0x61c2a44af38102) (w 0x385448b4af98102 0x1fac57c8919123a 0x12c434485f112aa 0xff454485130f4e)))) (q (q (q (w 0x11bc36f8d4f0806 0x1a0c2e98cb90102 0x1a0e4f0868d0abe 0x7440f38b5b1111) (w 0x116404888888d13 0x1a242e9846f1b42 0x61c2a587e9137e 0x241448f89370826)) (q (w 0x157c4f086830d13 0x353c34685910dae 0x1b7c46880810dbe 0x2b943f28af88d07) (w 0x48c5048af293c3 0x2b9c65c8d1b0c2e 0xebc0e885c903ce 0x48c25889e08b93))) (q (q (w 0xffc68d891f0a26 0x2b9c0e885c91972 0x16442af89af0ba6 0x1d5c5a988768b93) (w 0x145c2588af90fda 0xebc0c38e910246 0x79c4f0c8e511d2 0x2bce346855f03a2)) (q (w 0x27847a3895715f1 0x144c0a387a70962 0x12b41fe89a51512 0x174c6d08081075e) (w 0x16542c8855f15e6 0x1b7c34685c90d06 0xebc2e486890dae 0x164436f86d70abe)))))) (q (q (q (q (q (w 0x1b7c46880810d1a 0x21bc44a88988b23 0x61c1d7873e8b2b 0xebc54e45c98102) (w 0x1a0e4748081030e 0x23aa344c18712ed 0x1a0c472468d9fb6 0x164436b8aa90abe)) (q (w 0x255a2c8c6df11a2 0x74c44846838102 0xe5464c473f914a 0x104c3d3c08102fa) (w 0x36e41bb8a8290df 0x25f43f588570c5a 0xebc74e895512ba 0x225604086330e26))) (q (q (w 0x1dd604082090ee9 0xdfa4abc4431435 0x1e7e0c38af90f3e 0x22524aec6191851) (w 0x3b4443b48958826 0x26961b08e4292ef 0x2d024f0c71311dd 0x18cc4914a1b9726)) (q (w 0x29963198a649513 0x2a7647c84791231 0x3c12579c41315b9 0x28344774b41894a) (w 0x264e1ef8992941b 0x22f25b3c0811db9 0x2de60408353130e 0xaba5eacf8511d5)))) (q (q (q (w 0x5040b64c19859a 0xf045084c1d8216 0x30a638d88ee9423 0x23d2574c25515d1) (w 0x5ec77a4a099412 0x234c451904f10ea 0x241455288b691a7 0x31365d788a69867)) (q (w 0x3186440820910e5 0x353447687751179 0x11ec5014c91876a 0x32660fb90009407) (w 0x330a501c0811405 0x2047f54c9d843e 0x14662588518993f 0x2e3253dc53114f5))) (q (q (w 0x20428b851b0962 0x1fa44be8af2971b 0x32fe10a8f52995b 0xf9e1f3821f0bf1) (w 0x3306040841308b9 0x280a544ca891251 0x278447a4a0383ba 0x330e131800a93c3)) (q (w 0x232267fc4f11641 0x24a2683c92b0412 0x1cc269ecfd31eae 0x24443a4d5789ee) (w 0x360620887aa9af7 0x2292433c08110cd 0x3f944574d919de6 0x2b2e0408aca9b5b))))) (q (q (q (q (w 0x16445908cff1b81 0x29fe53f89029c0b 0x7226eecddd0695 0x2040e641c98102) (w 0x14260408508839b 0x170a2e3c0810b8d 0x2040e545c38102 0x71e04081c68397)) (q (w 0x152a0e7c081039d 0x2042a4454b8102 0x151e04085468a93 0x17022e2c0810b89) (w 0x2042df45c18102 0x1436040850c8b7f 0x142a287c0810a1d 0x2042a6450b8102))) (q (q (w 0x116604084588a9b 0x115a22dc08108b5 0x20422e44578102 0x256e040895a88bb) (w 0x2ae2564c0811591 0x2045634ab98102 0x2bc60408af0958f 0x25aa4c3c081130d)) (q (w 0x204387496b8102 0x219604088648e1f 0x21a24aac08112a9 0x2045da48698102) (w 0x2f460408bd0976b 0x2bf258bc081162d 0x2045e74afd8102 0x1ff604087fc979f)))) (q (q (q (w 0x317240fc081103d 0x2044b24c5d8102 0x32960408ca492cb 0x3742430c08110c1) (w 0x20460d4dd18102 0x279604089e49837 0x30fa4bac08112e9 0x2045874c3f8102)) (q (w 0x299e0408a66961f 0x1e6242cc08110b1 0x20475147998102 0x38660408e9c9c2b) (w 0x29da71dc0811dcd 0x2045894a778102 0x390e0408f089627 0x3caa728c0811e01))) (q (q (w 0x2044c44e898102 0x3a3e0408f6c9313 0x3d324f5c08113d5 0x2047c34e958102) (w 0x216e040885a9d3b 0x56257fc08115fd 0x2042a041598102 0x3a8e0408efe8a83)) (q (w 0x40324d3c081134d 0x20443c4ec78102 0x3b660408fd090f3 0x402a76ec0812031) (w 0x2047fa4ee78102 0x3bd60408f0c9de7 0x350a4afc08112bd 0x2045c54d438102))))))) (q (q (q (q (q (q (w 0x27e040809e9717 0x38c25d0c0811741 0x20409e4e318102 0x3bfe0408f6e827b) (w 0x3d8a4acc08112b1 0x20481c4f018102 0x20604080f69e0b 0x255207bc0231af9)) (q (w 0x1d5c0e44d7d9f06 0x2a3c2a581230fda 0x2a3e385840b185e 0x1a8a784c72d1c09) (w 0x1432049c0890126 0x15b43d34f0d8fba 0x25260ec89488f4f 0x36fe1e48dbf08b9))) (q (q (w 0x4ac45e83611121 0x2d644384f218272 0x143c3ef8757039a 0x7ac0b384fd0962) (w 0xbca0b3c1d10e16 0x7243ff80970136 0x1d5c3c781cd15ca 0x13f4258850f0fbe)) (q (w 0x7941b38309063e 0xd3438588bd02ce 0x35ea0b3c1d10792 0x2b42179c1cd15ca) (w 0x115c25e852d0026 0x143c28685eb1a6e 0x1d4c3ec884f137e 0x1b7c44882f30ea2)))) (q (q (q (w 0x1c2c790816706c2 0x17ec3678abf09ca 0x7441e486a90d96 0x23b4254846f0b9e) (w 0x172c47388e516d2 0x36cc1dd8a8112c6 0x1b74474416791e2 0x59e478816705e7)) (q (w 0x3d02438c1d910ed 0x17ac0448de703fe 0x11bc4df896d1a6e 0x2a944524d7b8792) (w 0x1aa42244aa591ca 0x2392224c6cb0cd6 0x1e9c437840b1646 0x2c8c0028d2c8f4f))) (q (q (w 0x224679486f9b9a 0x26fc4b6845d0bd6 0x3e5c2098db90fd2 0x1e9c12782551172) (w 0x23d445288d102fa 0x17ec43788e511da 0x32e436f844916e6 0x23a40b3855f11e2)) (q (w 0x2dce30b8ae68f4f 0x10a3d3c1670f4e 0x79c0f2861707ae 0x2ad428940439972) (w 0x5ec5474f2193ba 0x2ac5f081ea951f 0x51c7414f2b9b96 0x22e410488bd155e))))) (q (q (q (q (w 0x17ac25885171e56 0x1d44502884f0a92 0x1c2c0bd8cdd0e9e 0x11a404488a503a2) (w 0x2294547897b0ba6 0x183479083c111da 0x10c6cb84490bf6 0x16442e9897b03a2)) (q (w 0x59c2af88f10f4e 0x35ec3f4404391d2 0x23b42fd8669154a 0x1aa45b488e70d96) (w 0x26bc65c896311ca 0x23a402184a3092e 0x10e0b3855f11e2 0x7f2224c9e30a1d))) (q (q (w 0x2b546998241050a 0x1b2c36986ab0946 0x23c4021872d0c2e 0x185c4eb404382ce) (w 0x16c446341678d96 0x1b5c02145b19216 0x9411347a791e2 0x2a3e39685ca92c7)) (q (w 0x89c6f080b1055d 0x236c17485b0954b 0x28142a445b1918e 0x33541564d7b8e9e) (w 0x12ec6264cd58556 0x313647b890511f2 0x245c4838e111185 0x7245728e989b2f)))) (q (q (q (w 0x36cc4ab859e9c23 0x21ee047887a8b3f 0x116a741c0910399 0xc847244e99a04a) (w 0x6ba795cb3d1efa 0x14dc3da4f3980e2 0xc841b345338a66 0x18344a58d9e8a6f)) (q (w 0x3d1e2c185ca9297 0x37561ad8dd50d9d 0x2ac472385df1669 0x3d3610e8cfb0696) (w 0x39d27a9c0a308d5 0x52451642f785ee 0x171421b865e945b 0x39d623f87f7105e))) (q (q (w 0x116a7abc14b1955 0x158c2e24f5b813a 0x11843af4f5d88e2 0x3d962af8a829ec7) (w 0x116a7b6c0d305b5 0x346c30f4f6f941e 0x3de60bc81ca9a37 0x396a7c1c1250e51)) (q (w 0x90479a4e5b85fa 0x14004814e9f0f 0x13a407887aa9f5b 0x3ed626a8af49f63) (w 0x33627dbc2890365 0xd741264cd98c8e 0x2cf210cc2190c22 0xa14571424d8d5e)))))) (q (q (q (q (q (w 0x26dc3fb435d96a2 0x1c6429385bf1f7b 0x3f163ab870e9f87 0x28c7d04fc9839e) (w 0x3f464fa88649f43 0x2c5a7e9c78f1bf1 0x1cbc6fc4fd584aa 0xaf44a24fd98ea2)) (q (w 0x21b422e4945876a 0x11440e081c51c62 0x11740e18e308383 0x1f6c3eb89bf140a) (w 0x104c22881c10a1e 0x70e29e83c90383 0x23a20e2c3af1535 0x1f540e2886d9bfa))) (q (q (w 0x23bc2fe86c71092 0x2244095834d0e16 0x39c6c04a9b9096 0x3f2c34a80330062) (w 0x21240ae815b0c5e 0x1f543a4897d140a 0x16a43ef87db0fae 0x4ac38584bb1bfa)) (q (w 0xb3443b8ced03b2 0x2a6c15882af049e 0x23cc36f88f10bb2 0x23b41a6899106b6) (w 0x22441d788d11446 0xebc46885a11096 0xd6c2d040339446 0x2344019852f11e6)))) (q (q (q (w 0x22444c88a23075e 0x3d8c68d40339096 0xa0455b8ceb0162 0x132c1c686db14d6) (w 0x87428b84d7020a 0xd6c6aa81fd05fa 0x234410d800b206e 0x26445118213075e)) (q (w 0x5ec6b988e481cf 0x229405483c10962 0x23c4675851711d2 0x1b7c370839f14d6) (w 0x87447681ff071a 0xd6c6aa81fd05fa 0x234410d800b206e 0x26445118213075e))) (q (q (w 0x86c005870901ce 0x20ea073c9911446 0x1a4c2ec88ef0bfa 0x1b6c15088f5150e) (w 0xf042588105071a 0x23c467585171b06 0x2ac41b7831d0dbe 0x23b410980e711e6)) (q (w 0x40dc42582fd043a 0x2644511821b0016 0x2942073c3af11a2 0x23c425886930bb2) (w 0xc7c47986df0212 0x264417e870b06b6 0x56e1a683af11a2 0x354a0aec0a11ec1))))) (q (q (q (q (w 0x1d5c0e344d79e9e 0xf0450b8d6c8b53 0x1c260ec88908d2b 0x3c723a4ca050a99) (w 0x7046b68695048a 0x23c447384bb0a7a 0x2644511821317ea 0x39ca0e0c3af11a2)) (q (w 0x3d3c7a2800b1bd2 0x288c1098bf503f2 0x1a561d788d11322 0x98c4c880ad1cc1) (w 0x1f561d788d11446 0x28ec4d98e5d07d9 0x177c3ea8ded1be2 0x704472869504c6))) (q (q (w 0x288c1098bf50a7a 0x7061d788d11322 0x7040e2c1c511d1 0x3c427587aa8383) (w 0x19f432f84390062 0x71c05f80c10d02 0x1d5c3a28a4f105e 0x1c2c3e487c11402)) (q (w 0x35ac22c403183b2 0x7642ec87410062 0x22443b88ed08fa 0xac415982c9201e) (w 0x239402482130556 0x98c38688ef1e8a 0x264451183af11a2 0x51c00588910bbe)))) (q (q (q (w 0xd2416e81230296 0x23c40e090370686 0xebc468821317ea 0x21da018c9911446) (w 0x1d5c4b381c70122 0x2dac4e787ed11de 0x288c1d788d104c6 0x23d41ce8fbe81e3)) (q (w 0xebc468838f01e2 0x9c4260876e81e3 0x38dc3148681079a 0x25b44be836d0bda) (w 0x7fc5b587e90fce 0x286415888a511da 0x26441da80610326 0xebc46882630092))) (q (q (w 0x21da0e0c4131446 0x273c0ea88ef12ce 0x39c4452817b01e2 0xe341c78a6b03fa) (w 0x98c4c882b1067e 0x48c51183af11a2 0x7542d487ec81e3 0x23ba0e3c17b16d6)) (q (w 0xacc163839d99f2 0xe3419f82ab0873 0x229473881fd073e 0x2240508877038e) (w 0x23d447481c101e2 0xc44c886db0dc2 0x288c1d788d104c6 0x7f2078c12311e2)))))))) (q (q (q (q (q (q (q (w 0x23447388193209a 0x2440e341c1875e 0x2bcc477896710ee 0x33b45b587e912fa) (w 0x7044528d5b11ea 0xc44c880f105ba 0x288c1d788d104c6 0xe7447440f18246)) (q (w 0x1b8443b82c711ea 0x2240508e470db6 0x3c7450c83430566 0x3c42ec88ed043a) (w 0x234413180311322 0x3c64788a23075e 0x32ca1ceccad16d5 0x15322d4c4b10976))) (q (q (w 0x295a34ac6811762 0x23a40ff88e70b52 0xb743708349148e 0x3c467d88ed068a) (w 0x14228899111e2 0x288c1d788d10012 0x3c61d788d10dbe 0x239c2d4c4bb0385)) (q (w 0x2c47690370e83 0xebc468821b043a 0x23c407889911446 0x234481b8ff68fab) (w 0x17e447647db875e 0x23c401585df0b52 0x1f543ed88e71c56 0x26441d788d10dbe)))) (q (q (q (w 0xd144c840f181e2 0x1f541a445a981e2 0x234407885a905fe 0x3c60e28991075e) (w 0x3d3c12e8e470685 0x3c447280310436 0xebc4688a231322 0x16a624b8c7e838b)) (q (w 0x35544c882a11d09 0xc41d788d11446 0x273e35e8e0c8fab 0x1b84528c2a71475) (w 0x23cc36983431a5e 0x3c44728031139e 0x3c741d788d104ba 0x1e024e7c9911446))) (q (q (w 0x3f2c2878681079e 0x1fac37088e90976 0x207441087d906da 0x273c47786330c56) (w 0x1f5478e88ed0bb2 0x26441278d550612 0x39447388f10766 0x234436d88f50016)) (q (w 0x1f565118031075e 0x23cc36783251b51 0x23d447888ef1016 0x202e47681ff071e) (w 0x229472286cf11e5 0xebc4688e59064a 0x125c4e249cf9322 0x19c40bd856d08de))))) (q (q (q (q (w 0xa2404488a50e7e 0x7f4662839f0502 0x23a410e880b139e 0x1f5473986e10686) (w 0x4fc36d889111ea 0x7140058cf501fa 0x3c447280310e16 0x288c36f88f10246)) (q (w 0x1f6c47383af11a2 0x1a41c641c59322 0x2344477880b1012 0x176447a81ff075e) (w 0x2023eac8ed11e2 0x33c424b88eb0da6 0x1f54002870b1546 0xcfc0188d5b0dbe))) (q (q (w 0xacc15889911432 0x234413180ab1456 0x23940e28a23075e 0x21c03647db81e2) (w 0x1b34479408788d2 0x215c2f487a10bf6 0x152c3f487e312da 0xe3c19280870816)) (q (w 0xb1c0fe87db071a 0x5ec2b687d512ce 0x1b8447888e90bb2 0x70447a88a50dbe) (w 0x7fc19f88ed1ab6 0x2ac15982b11432 0x23440e282631456 0xc44c88a23075e)))) (q (q (q (w 0x290a0e2c0f111ca 0x3c7c31988f30d26 0x331447786db11ea 0x23c41a282dd1c8e) (w 0x33ec47680310dbe 0x28ac1598991038a 0x98c47280ab0562 0x3c451183af11a2)) (q (w 0xd1410d901e8063 0x71401880f18692 0x264451183af11a2 0xe2c0ad88f48063) (w 0xd6c479852f0db6 0x22441d788d11aaa 0x23b410980311096 0x56e4c88a23043a))) (q (q (w 0x23c44748e451149 0xc7436f86e11cb6 0xebc46886bd06de 0xc442588911322) (w 0x17a4550867a838b 0x1fa43f3896d06da 0x1b844748a21175e 0x234436f88f10bb2)) (q (w 0xe7c72d46cd875e 0x1f5436688a48fab 0x714479835b03fa 0x239c0ad8d5b11ea) (w 0x84c073800b11da 0xd2c0ff821b043a 0x264451183af11a2 0x279c39b40e78062)))))) (q (q (q (q (q (w 0x28840e188e882b7 0x70e1d788d10dc2 0x23b401980ad11ca 0x2c01883391446) (w 0xebc468899105fa 0x16842ef8d208067 0xce417e800b0066 0xc407382ff05ea)) (q (w 0xebc4688a231322 0xbf45c2800a8067 0xebc468899101ce 0x23d2019c03311ce) (w 0xcc2d041c58d26 0xc419c82f51446 0xebc468899101ce 0x23a452387408067))) (q (q (w 0x23447a688ed0dc2 0x240028991075e 0xcc51180ab11ca 0x39e47880311096) (w 0x23b452381c311cd 0x23a421c8de1043a 0x7f436d88f50dc2 0x1b7c073835b06be)) (q (w 0x2ac05088e510ee 0x1401889910112 0xebc46880330012 0x202447240e79446) (w 0x23c403485d9073a 0x29ac47786df071a 0x7fc50c88ed198a 0x70445282ad0566)))) (q (q (q (w 0xac419c8d5b11ea 0xc40738d771322 0xebc468803304c6 0x125c47741c39446) (w 0x239c52388091546 0x27c72285d911d6 0xe3447988f100d2 0x7f418e835b0dbe)) (q (w 0x224438588e90386 0x23b400480051096 0xab415981ff1432 0x356c47a81c1114a) (w 0x35dc4c882b10672 0xcc131803101ce 0x1b8451183af11a2 0x7f2019c3af11a2))) (q (q (w 0x71c43b40e78502 0x2ac05088a511ca 0x2240918a230382 0xcc19d8d5b11ea) (w 0x39a0e0c0311322 0x2c07e838d063a 0xaac37088e90382 0x234407b8e630562)) (q (w 0xcec19e8a23075e 0x39e01889910066 0x23a439b89e71bf9 0x1b8447886930a5e) (w 0xd6c47a86df11e6 0xd343858d550db6 0x239c091884b1122 0xc419d833d1bba))))) (q (q (q (q (w 0xebc46882631322 0x56a07bc0331446 0x23c447a850b0d26 0x1c2c36f86db1442) (w 0x48c1a683af11a2 0x212c448852f0066 0x3dc1af88f30062 0xcec19e8ddd11ce)) (q (w 0x98c4c880310066 0x288c1d788d101ce 0xce2b288ea8063 0x2fa2073c2cd11dd) (w 0x17e207bcd3713da 0xb451d415b843a 0x70e24b835c8383 0x48626d81210211))) (q (q (w 0x27a20e3c4bb1595 0x3a7c45c439d85d2 0x168604884588873 0x2df2366c4bb0a99) (w 0x23c239bc70b08fa 0x1f942a647419896 0x1f6e4b68c4a8fab 0x2a023f2cf750c85)) (q (w 0x278402186771812 0x21ba3f3caa91412 0x302c3f386170e5a 0x10c33b84971502) (w 0x1f9e5548a0913c2 0x185c3968b8911d1 0x23944738ae70bf6 0x302c476855f0fce)))) (q (q (q (w 0x2aa402186770b96 0x3022404ca0913c2 0x2824021880b8cee 0x22e2425c9e11552) (w 0x32844764991853a 0x28244f083c10792 0x27163f388e511ce 0x173c44881d10b5d)) (q (w 0x17ec45e884b06c2 0x239c2ec85e71e92 0x1f0c42787c90eae 0x19dc2ef89c508b6) (w 0x34d44728a090086 0x1f9c55489e10952 0x53a425c80908de 0xe5c1b0834b084a))) (q (q (w 0xb7417481ff117a 0x293c427867d0bda 0x271424e87c10f86 0x13cc3488c090bb2) (w 0x1b8446889af0d96 0x2e9c476884b1172 0x128c02186770bbe 0x28243f38aa91012)) (q (w 0x33f4662439793c2 0x116c04481fd058e 0x2394370823b072e 0x212c45c89c508de) (w 0x19dc2ef8ba711da 0x1acc3f384a30086 0x20244d78a090d96 0x36221cbcaa913c2))))))) (q (q (q (q (q (q (w 0xe5c47484bb16fe 0x239447386cb0d22 0x23b42ec89c508de 0x128c33b85df174e) (w 0x278402187e71012 0x116a1cbcaa91412 0x179c40887c70122 0x23941cb849d8bf6)) (q (w 0x2714254887708de 0x177c5d388ed0bb2 0x1f9c40484a30cee 0x2aa450489e10086) (w 0xe5c24e86d2872f 0x27145d388ed0bb2 0x128c23787e711ca 0x177c40484a910ee))) (q (q (w 0x28244f080430cee 0x330c37143979552 0x22e415780931526 0x10c33b80891a6a) (w 0x125c47284a910ee 0x1b2c33484cb098e 0xe5c55489af09e6 0x1dba24ec9e11412)) (q (w 0x3bc18683cd1a16 0x17a41bc805304e2 0x18a433d86810bce 0x293c427854d1c6e) (w 0x1f043e18a051036 0x11623f3c4130bb2 0x11bc20987e7093a 0x23a425888ed11ca)))) (q (q (q (w 0x13cc36585fb098e 0x10c33b8c0d1642 0x2aa44f089af092e 0x3a0a24eca09072e) (w 0x1f9e38580911ede 0x145c28981230782 0x19dc0e8849d1e56 0x11bc50483970086)) (q (w 0x125c47284a910ee 0x33fa24ecaa913c2 0x26bc24e85cf1816 0x19dc1cb8c0d092e) (w 0x27845048aa90086 0x302c6318f08893b 0x10c33b8c0d0b96 0xe5c5048aa913c2))) (q (q (w 0xd6c3c88809893a 0x2b846048619145a 0x7ac6058f091e42 0x174c278851702c6) (w 0x32ec2e584f70d9e 0x19dc1cb8c0d093a 0x2aa44f08a090086 0x2141668e408f23)) (q (w 0x178c0fd8ea71172 0x7ac3c888bd06ce 0x48c0b1834d15c2 0x13c427b85170d9e) (w 0x23b465d85d3077a 0xf0460486190bf6 0x30346058f091e42 0x28240218677072e))))) (q (q (q (q (w 0x2aa424e85cb13c2 0x32c1b181ea810b 0x7f416380ae8bc7 0x7aa2f1c0cb0bc6) (w 0x1b3c35c8327142a 0xd840f547918196 0x20242f187909097 0x30bc23480cb008a)) (q (w 0x1cb4042859f077e 0x3c244bd85d31976 0x172c60486191816 0x19dc1cb8c0d093a) (w 0x27845048aa90086 0x7ec0b18c0e8bc7 0x13840f582d30a2e 0x32c2f180090156))) (q (q (w 0xefc2cf8c2f08d2 0x30247848619010a 0x172c65d8c0b0e5a 0xe5c606849d0ba6) (w 0x278450480430cee 0x1be422740439552 0x25ec021800b083e 0xe5e4608876810b)) (q (w 0x107447486db11a2 0x21400480af08d2 0x22e44bd82b31a82 0x7f41418043058e) (w 0x18643328ea9077e 0x1b4c3678a610c2e 0x2d7a042c0431416 0x160c2c989d707ae)))) (q (q (q (w 0x284c24ec4971502 0x3aa40fe459f8086 0x185c2f1c6470d96 0x23b23c8c04319a2) (w 0x299c3a8884f0e82 0x166c04483c117aa 0x31f43838a5f177e 0xc7446886d9044e)) (q (w 0x29040fe86db06b6 0x1b242fd8c6f12f6 0x1e441df86450cd6 0x2984021849d0482) (w 0xe5a042c59f010a 0x234447483979a82 0xb1c36d88b90db2 0x10c24e82b3010a))) (q (q (w 0x3c3a042c0430dae 0x21433986710c2e 0x216021859f14c2 0x25ec2358b9d08c9) (w 0x166e289851b0202 0x166a3a0cc2911d5 0x172c48787411346 0x10c04287411346)) (q (w 0x34740fd8de4810b 0x177c41a859b86ce 0x58c5a784c9157e 0x1d044e986af0d9e) (w 0x28340218c511a2e 0x1c0638080429013 0x13f40b080f50235 0x1e2c45e411b8a2e)))))) (q (q (q (q (q (w 0x32a40b0c8ed11e2 0x118415688b90a22 0x58445c483591a2 0xd9c0a28a6f1183) (w 0xd9e46881fd069a 0x22942b382550f3d 0xcf415588b911d6 0x132c41a851b06ce)) (q (w 0x23a4380811b0962 0xa0413d86d911a2 0x191c6e78cd90742 0xeec1c7831d03fa) (w 0x2afc24e86bd0ca6 0x1b5c35786cf069a 0x214404859f049a 0x1e2c462411b8086))) (q (q (w 0x23021b3c921124a 0xd6c00582271bc2 0x1b6c0fe897b11a2 0x1c1c32386650cc6) (w 0x1af432984cb09e2 0x1b3c1a68abf0d96 0x167c12686d70d5e 0x39f2380c0431012)) (q (w 0x23c445e85d9101e 0x17ec0218d5911da 0x48c367834d0d96 0x176459487508f17) (w 0x23b447888a50b4e 0x373c36d88d111d6 0x1e2c1ad81fd0c8e 0x145c28981230782)))) (q (q (q (w 0x17ec36b811b0e02 0x9343658abf0d9e 0x20242cf849d0d5e 0x21602180850776) (w 0x3e7208dc6db0085 0x125c4eb8bc914f2 0x284c5068a810b06 0x10c54086fd0086)) (q (w 0x1b2a24eca0d1426 0x19a4530859f8d5e 0x263436d82688b4f 0x1e7e13c80430f17) (w 0x277a2d3c5a70085 0x37b412086d50d5e 0x1d0416b82db0546 0x10c13c879f0b4e))) (q (q (w 0x1d022d3c49d08a2 0x9ec0fe479f93be 0x2026367831d157e 0x1abc2c7864f0e0e) (w 0x10c3a0848b0f3e 0xd847ac480f88a2 0xba43fb88bd0b82 0x12ec652879b0fc6)) (q (w 0x23c42ec817d03be 0x23ac43b88ed114a 0x46c36b88d11cd2 0x1e6e2af8043049e) (w 0x9a400280ab1c3d 0x2eec3cd483584ca 0x214473849308de 0x125c530824d11d2))))) (q (q (q (q (w 0x1e6e24e880f0086 0x2306323827b0e0d 0x1e6c46086db1069 0x203c53086af049a) (w 0x1e6e24e80850086 0x191430b84271645 0x2b8c3388673131a 0x20d6365849c901f)) (q (w 0x1b9447384bb1359 0x2e6a487cc290086 0x17b45a4850f002e 0x210420c896d0fba) (w 0x176433d881f107e 0x17b648689191256 0x20ec41f86551d9d 0x17b447685d90cf6))) (q (q (w 0x23c441a8691121e 0x2c1f780e50d4e 0xf0458e8b231a5e 0x1af44c68b5f084e) (w 0x172c2c9855f049e 0x169c3cd880f0e82 0x3960218085093a 0x3942f6cd2b16bd)) (q (w 0x203c3a085cb0b26 0x21402185a70f36 0xd947d440e5893a 0x195633486ca8b4f) (w 0xe76478839d1179 0x17a412a81ff10b9 0x1fa439a896d06fe 0x17640be8ef90fda)))) (q (q (q (w 0x23ac47888a50976 0x1b3c18e81fd1b9e 0x17ec30c88d10dae 0x239c072866d0236) (w 0x93447688e9010a 0x12341df86af0caa 0x125c24e84930086 0xefc3578b15071e)) (q (w 0x10c24e8493091a 0x67c084800a8f37 0x9419e83390156 0x9615582ad19aa) (w 0x1f8c29487f70b81 0x12ec0ef8ca51122 0x23ac47888a506c2 0x9445c816110ee))) (q (q (w 0x157c5dd84f109f2 0x46c36b870711a2 0x1b3c1a68b150d96 0x39435e86550f36) (w 0x214473846f0ca6 0xefc12686af11d2 0x127424b8493091a 0x185c5c840258086)) (q (w 0x19c457186730c8a 0x10c66c86ba81cb 0x1b2443787068237 0x39430b860d0cca) (w 0x124e75486ca83bf 0x46c0ef85e30cd5 0x9463a8043010a 0x185c38144f9893a))))))))) (q (q (q (q (q (q (q (q (w 0x13e454089d719a2 0x1b4a27cc043093a 0x20f47d945c18cca 0x95447888bd0bb2) (w 0x7f416388b91bc6 0x1b6c36788d10d62 0x102c47388e911da 0x2d443358b230c32)) (q (w 0x13e43b185c119a2 0x214021802501ca 0xffc5af4025893a 0x1d042e585930d96) (w 0x172c4eb86f90086 0x10c01284f98e82 0x1b5c47845c1893a 0x2afc2cd86ce8bc7))) (q (q (w 0x166e02186af0e82 0x166a32ac40b0d99 0x24f22cdc74103ca 0x143c32e83c102b6) (w 0x1d443a987d91062 0x23c446884bb16ae 0x1b5c2ef86310db6 0x17ec1ad81fd1b9e)) (q (w 0x2afc36786cb0b36 0x1274357846f18a2 0x4ac47488ef10ee 0x794448808511ce) (w 0x12443cf804313a6 0x943a084510b82 0x197625d85e28b37 0x7441ce46bb8086)))) (q (q (q (w 0x1b5c36d88d11096 0x1b3c1a6859b13a6 0x10c357808511ce 0x1704228879f093a) (w 0x3562012c0250e82 0x166c452802502fa 0x10a012c04311d2 0xd8c36a40858db2)) (q (w 0x214012439d9d52 0x284c63a811a804b 0x127636b80428237 0x22622cdc9e30a15) (w 0x12643a045c19602 0x11aa364c0250936 0x1b563388bc90196 0x28142a4890f05b1))) (q (q (w 0x1c2c4738ac10e9e 0x1e6e44888e90abe 0x10c36c84f91419 0x1b544eb44f98d92) (w 0xd340b046d59dc6 0x1af45a886cf06b6 0x1b5450988d103fa 0x91416782cd1172)) (q (w 0x1bf437c86710cd6 0x10c36b86db004a 0x58627c86530d92 0x3aa4367811b0e0d) (w 0x10c33882cf03fa 0x5842e58a131ebe 0x46e27c80250d92 0x77c18f870109f9))))) (q (q (q (q (w 0x7f41df86cb0d9e 0x191c32286ff0dee 0x284c7af87910236 0x1b6401281610b96) (w 0x9627c86c90086 0xbb434a411b91ca 0x94c3f241618982 0x6240b044f984b2)) (q (w 0xb2c6db81fc82c3 0x284c0218669058e 0x20342f441898e82 0xaac04481ff08b2) (w 0x384c22c4695855a 0x208442787c70bd2 0x104c2ec8e37103a 0x1b2412786948d93))) (q (q (w 0x356234ac4130bb2 0x9c41bf46c9830e 0x61c46846d584ee 0x1e460f385ce8e03) (w 0x3f5c2a4479f8b2e 0x1d5c5028b711122 0x12ec6fe87df0fae 0x22942f1817b0e16)) (q (w 0x1f5e3a080430f3e 0x26fc285841508b1 0x1d4c1e583c30fb2 0x1c2c0e687e70ea2) (w 0x165c45247e38122 0x1f8c0e881d50b9e 0x10c3eb887708fa 0x22923ebc8ef0e82)))) (q (q (q (w 0x275c2e781e51b0a 0x24407b88ed1e52 0x23bc3a0870b08fa 0x22441b0876311e2) (w 0x1f5c09c88bd0256 0x275a07bca0d0086 0x1f9679b87e39682 0x4ac44880f710ee)) (q (w 0x3de3a080430fae 0x4ac3cd8e9111a1 0x275c5a088910e7e 0x5ec27f853d0abe) (w 0x10c3a0879f114a 0x9435d8e308f37 0x2dc43a78a050a7a 0x5ec3cd8f371122))) (q (q (w 0x10c385879f114a 0x1c2c6c246bb8e82 0x1e6e35d887711de 0x6043f8857d0a91) (w 0x11642068ad10f5a 0x14041e58a05137e 0x7343f3874f0ea6 0x2244095852d0a46)) (q (w 0x7443cd88a503ca 0x10c372870b0b9e 0x11f407b87411852 0x1aec43b809111de) (w 0x33742808d7a881b 0x22940ea817b0e6e 0x244206855f0b2e 0x1c2c07b86bb10ee)))))) (q (q (q (q (q (w 0x3de47787410086 0x275c2c785910811 0x14f43a080250086 0x102650680f711ce) (w 0x7243a989bf1b11 0x145c28981230782 0x11bc07b88e70e16 0x10242e781d10b96)) (q (w 0x1d8a206c17b0e82 0xf045df851b02c6 0x368443b81eb0e6e 0x239c29e88ef0086) (w 0x173c2e58a0d01ee 0x5ec0d287410812 0x14f40128e308a03 0x8746f0800a8a47))) (q (q (w 0x27445e8bdf1172 0x7240e58c3f0246 0x224429187ed0eae 0x314426580d703d2) (w 0x103425885011bb2 0x94021870b02f6 0x172c50680f711ce 0x1d0420485cf03a2)) (q (w 0x1c2c2098b5a81ef 0x79c43b81d111de 0x10242e780f7114a 0x383c02186c90e82) (w 0x1bdc36540f78086 0x10366ef86ca8813 0x270478b4501967a 0x14b66e084da8a47)))) (q (q (q (w 0xf347dd457d8d5e 0x1fac42285e70a9a 0x207441086a5109e 0x23c42ec862914ea) (w 0xc2436d88d1093a 0xefc0fe88ed09ca 0x17ec30b86190c1a 0x1af407b80430dca)) (q (w 0x2d42272c4131426 0x2e1c2a646a5935e 0x24c43e46bb8bce 0x20443e388551a6e) (w 0x24e2ec83c90bce 0x1c2c2af8d911359 0x148c0e885b50dca 0x1b2602180f71426))) (q (q (w 0x26fc37bc41308b1 0x23a466e87378ea6 0x10c29181d10e16 0x3dc2e5846f0122) (w 0x24436486d91426 0x7a40f28877114a 0x284c02180f70a46 0x22e404e86c88e83)) (q (w 0x7ac5df83ff1bfe 0x163c2cb89d70b22 0x284c29180250b06 0x1b263a0804301ee) (w 0x11bc0e887371329 0x172c29186db11a2 0x10c07b8a130d92 0x12a443b80911c1e))))) (q (q (q (q (w 0x3dc50986c90b96 0x79445246c98086 0x73466e812b1122 0x1cdc0e88a130e16) (w 0x148c237808511d2 0x239c02180f71426 0x364447446c98d92 0x172c2af85830b2e)) (q (w 0x148c0e8870b0d92 0x1b2602180f71426 0xb342e586fd0ce1 0x24445c88770952) (w 0x10c50986c9013a 0x6fc28746c981ee 0x1f0c50287d90a9a 0x104c1e488550f82))) (q (q (w 0x12ec2ec86ba8e6f 0x234424e818711e2 0x17ec1e484130db6 0x10c571867311da) (w 0x1cda35dc6c901ee 0x1f8412688ed0cba 0x21dc16686bb08de 0x23a404e80911172)) (q (w 0x197636480f70086 0x13242fd869511e1 0x93428086cb11da 0x10c23787e10d5e) (w 0x3dc16686c9004a 0x191425884e48a03 0x19c46ef86310c8e 0x940218ae30ce6)))) (q (q (q (w 0xb3428086c901ee 0x27404888b910ee 0x197407b88e911ce 0x17ec334869489cb) (w 0x1abc12686cb1102 0x22e4048887d135e 0x172c23784a91bce 0x10c27287a71376)) (q (w 0x10c36c86c901ee 0x1406381867489cb 0x22f232ec6191911 0x25742728695980e) (w 0x117235dc6c901ee 0x1aec3a989bf1abe 0x1aee04284e50792 0x186435385df1665))) (q (q (w 0x239c35d88ec8e07 0x10c07b86c90e06 0x734507845c8d77 0x23a445e81290826) (w 0xd945df88910782 0x1aec55f86d30d5e 0x257404284e50e16 0x1b2407b86190d4e)) (q (w 0x357c22c46bb8086 0x3dc32e868c8e6f 0x74429186bb0d92 0x197607b80430d76) (w 0x74407b85230085 0x191c167866c8d77 0x10c1ce874183fa 0x350432e86c901ee))))))) (q (q (q (q (q (q (w 0x36ea1cec6bb0d1a 0x1d8e3238dcf0d5e 0x185c3b18f6b03f9 0x35045ea868d073a) (w 0x1b2407b80430d76 0x17645ba439d8cba 0x265447886310e9e 0x234436b87070826)) (q (w 0x7f475486db074a 0x18343b188ed074b 0x1b2407b80430c2e 0x23a41ce865d09ca) (w 0x124c3a046bb810a 0x1b2407b80430d76 0xe5c45c46bb8cba 0x19b446882b30312))) (q (q (w 0x7f432386db0cd6 0x1b2407b80430926 0x1aec04288e90cba 0x377c6df88e68313) (w 0x15f447884130bb2 0x10c3238dcf0dae 0x21447484e5004a 0x183447686170bf6)) (q (w 0xe9436480f70312 0x10c0c4860d11da 0x197427286c901ee 0x62604288e9073a) (w 0x18a43178bd909f1 0x176440d83cd02c2 0x23c43a78c9f16ba 0x104c24e8a67030e)))) (q (q (q (w 0x1b9438586db11a2 0xe7427286530086 0x23b40c4808511d2 0x58636480f70c1a) (w 0xe5e474817b1149 0x12ec1d2cbbf11cd 0x23a45ae83c10a9a 0x1b240b086a711e2)) (q (w 0x72c3a78a050086 0x13940428189072e 0x1abc209870b073a 0x23a436480430d96) (w 0x1b220b0c161010a 0xe5c64f41898d96 0x1c2c0c486171776 0x139436480f70086))) (q (q (w 0x157c04288e9073a 0x1be40b0418982c2 0x2ba20b0c0430312 0x239c46985d90976) (w 0xd345c686db0b62 0x22e4369816306c2 0x165c16782c703d6 0x36cc280835d0abe)) (q (w 0xeec30b84a31382 0x1e9c1ce84e5004a 0x3dc02186c902c2 0x1abc6d940258826) (w 0x36b4539902a8313 0x7ac1b08cd51172 0xa0413d86cb0d9e 0x1c2c37d83a71e96))))) (q (q (q (q (w 0x1b243d3839d010a 0x12a42e780430db6 0x206c3e4875701ee 0x172c23784590f82) (w 0xe5e272841302c2 0xe5c0c4c1890e0d 0x3dc32381610d92 0x10c01289d70086)) (q (w 0x26ec364402582c2 0xe5e02180f702c2 0x7f4249c31d1415 0x12766d986af0e0e) (w 0x12743318db503f9 0x58401289bb0b96 0x10c07b86c90cba 0x127612686a4804b))) (q (q (w 0x1ac42e5849312dd 0x58436486b102ce 0x146a0b3c04301ee 0x235c4838e871422) (w 0x1b6c04986cf02c6 0x23042fd866903d6 0x1abc2cf887d1b9e 0x36cc23784a90946)) (q (w 0x127448b83970b96 0x148c0b381fd0c8e 0xe740b087a7004a 0x3dc36480850cba) (w 0x9608d80430e16 0x2394530835d03f9 0x2cf412687030d62 0x216204866a8087)))) (q (q (q (w 0x21430c864703f9 0x21430c81fc8127 0x46e04781ca81ef 0x213c2f383c10645) (w 0x23b447885d910ce 0x2142fd80250062 0x3dc36b82c7059e 0x23420b0c0930ce2)) (q (w 0x27ac45d4167932e 0x232a1cbc99711b6 0x17ac2f382090bb2 0x23b2204c973073b) (w 0x22423583c1073a 0x21a442789d9072e 0x27f445c86db10ce 0xacc04285fb004a))) (q (q (w 0x3dc36b8671058e 0x77c3bf43978126 0x25ec1638cd90db2 0x1b6c183439d8ce2) (w 0x5840038397073a 0x21404980f70dae 0x3de25d85488127 0x40aa0b0c08912b5)) (q (w 0x165428e83979dba 0xe7601280890146 0x165428e8409072d 0x213c399839d03da) (w 0x132c005886712aa 0x2a0427e88b90782 0x1bf45c780e516be 0x7ec2fd80250db2)))))) (q (q (q (q (q (w 0x19946a7831d063e 0x1b6c30b8645077e 0x1b3c1ad8619044e 0x24c7b58e3f0d62) (w 0x172447440e5810a 0x2eec39f802511a2 0x25ec07287070abe 0xc7436c8f6b03be)) (q (w 0x185c04986b10d9e 0x21636b86db010a 0x143a049c02512b5 0x10c04240e58976) (w 0x77e0128b66810b 0x11bc01289e511d5 0xc424d84971a82 0x384446b4397810a))) (q (q (w 0x1cf41b3439d9dce 0x1b5c6c38cd51172 0xe8413d82810d96 0x30d432986bd03fa) (w 0x1b6418e834d157e 0x3c444b786cf092e 0x1cf447543678abe 0x257436c81fd074e)) (q (w 0x1b3c18e849706ce 0xe5c2af8f1112de 0x2792021c0850086 0x1451d4085804a) (w 0xe5e294896486cf 0x19f41d0c36d10cd 0x124e02188e48813 0x198424ec9b7105d)))) (q (q (q (w 0x2ce41fe85f08947 0x14bc095850a89cb 0x147601288648a03 0x1c4c482457d940a) (w 0x172601289548b63 0x256a322c025130d 0x1f74287465d83b2 0x1aee7e886f08d4b)) (q (w 0x1722364c0251835 0x141c22e46f98fba 0x1472283c7c7039e 0x1c2e50286fb8062) (w 0x3e023a0cd1110c9 0x15ac2b4854d1f96 0x2b341e583c3140a 0x12ec209885310ca))) (q (q (w 0x1e6e04e81ce8eff 0x15340e784550a1d 0x1e7e4df886888ab 0x3823d3c49b0ce1) (w 0x21a23e0c0a5006e 0x27044c0479d8f3a 0x1f262b285c28f87 0x7243ebc7330b91)) (q (w 0x1fc62098a028fcf 0x38a406c6110ce5 0x2b22407c07b0942 0xc747134811804a) (w 0x1b2c29b86d2903b 0x207e4be88688a6f 0x1aee31987130d75 0x208615689630555))))) (q (q (q (q (w 0x20d62f4896d10d1 0x337a41dc02513d5 0x25fc234846b083a 0x20fe0838304907b) (w 0x171a420c4870b89 0x944db484588f2 0x21be10f8f4e9097 0xabc33984610be9)) (q (w 0x22660f287c28beb 0x1e72460cc8d08d5 0x3f140e5479d8826 0x234e012870e9197) (w 0x1532486ca1f1c61 0x258e25d890f8826 0x173a4b7c8c3117e 0x95468649738e5a))) (q (q (w 0x1eaa4bdc29d053e 0x8bc07684e700a2 0x443f58e9d194a 0x2bf44aa87330396) (w 0x279456483f702f2 0x26b659788ec930f 0x13c00882531495 0x1ccc57e81cb06fe)) (q (w 0xebc43289cb12aa 0x147c29287b4809f 0x27163cf88549377 0x11ce23b84730f69) (w 0x11de38a857713c9 0x25524e7c02512c9 0x219a4efc3c91e1a 0x1a4c58749e1804a)))) (q (q (q (w 0x279e78485ca93c7 0x28624f4c5d91835 0xc442c49eb9a42 0x207e40f862e93db) (w 0x27f657d8f7f0a19 0x23a2401c0251005 0x22f2501c8f1192e 0x61c46e4a098272)) (q (w 0x217c3874a0d9232 0x283e012881e90bf 0x28ba508c02514ed 0x2c5a509c1f70c8e) (w 0xb2c66b4a1585d2 0x28be36c8426943f 0x2652520c0251311 0x18cc3b94a439f8a))) (q (q (w 0xebc09489588ee7 0x29be0f18dae94af 0x5ba539c08f134d 0x6b2062c171018a) (w 0x27422e4a75831e 0x4e42248c0694f3 0x1b4c1228de08893 0x38a2549c33f0676)) (q (w 0x1d4c41886611ea2 0x23bc6cf85fb039a 0x48c78e8f7d0566 0xc401280ab0112) (w 0x3e8a3a9c0a11a82 0x2a6e369861f0776 0x36941554aa18676 0x2a4c3a98aa11553)))))))) (q (q (q (q (q (q (w 0x98c19f833b05ea 0xbd43868aa88ea7 0x3d546ed8e6e9527 0x98c19d8a930d9e) (w 0x2840558753067e 0x10262ec84088ea7 0xac2550c4791625 0x321c2854aa9870e)) (q (w 0x16ce01285b295c3 0x240447e8aab11ed 0x944ef4ae991f2 0x2c562ec89209603) (w 0x219c1b68a3b15d1 0x942ef85f90b66 0x48c16e8b178062 0xac0a58e6b067e))) (q (q (w 0x50c34682ff0dc2 0x22e2594c33b203e 0x39ac19f8b291552 0x1e42594d01f0676) (w 0xf2407247919972 0x1e44223808281cb 0x74439f811d0ba6 0x2a6c58b81f70c3a)) (q (w 0x17e41c48de91172 0xb7436986e11552 0xcfc09182f505fa 0xac0a581431cd6) (w 0x177c80f833b1652 0x31444d1411d85fe 0x21b643688e68f23 0x1cfa08ec6db0239)))) (q (q (q (w 0x22e458b81d11302 0x1b4c30b86e11552 0xcfc09182ff05ba 0xac0a581431cd6) (w 0x2ca408e901f0676 0x26061318a92823b 0x17540ba84a91de1 0x17560e8873f17aa)) (q (w 0x2f544ad808f10ed 0x9416786690b96 0x34c448d4a938062 0x5ec69888b29553) (w 0x5ec48b48b39552 0x2bf452788b3115e 0x22ce01880250df6 0x3d545138a930baa))) (q (q (w 0x48c16e86cf0d22 0x1b4c30c81fd000a 0xbd436d8f7d1172 0x47419d898105fe) (w 0x39ba2eac6e1067e 0x1b3c4c0cf551472 0xe246f485d500ee 0x1b6c369861903fa)) (q (w 0x47419d82f505fe 0x1dc4c045d5867e 0xc44aa4077873e 0x289e7868981804a) (w 0x28e633f84bb1551 0x2a4e08e82631bad 0x47454986db0ea5 0x2aa627984e09527))))) (q (q (q (q (w 0x2a6a549ca931171 0x1d4c50c82a9048a 0x175419f833b0da6 0x173a3a9c11d04c6) (w 0x74436d86cf1eaa 0x12ec4744b178676 0x1b3c52786910cfe 0x239c47886e10df6)) (q (w 0xb7458b868d028e 0x260233fc33b05fe 0x48c7808b178e66 0x19fc54988e5076a) (w 0x2ca655486ce9527 0x2f546a081931e71 0x3646a04b3383a2 0x19844994b5783a2))) (q (q (w 0x17ac2f382950bb2 0xa547d38998852b 0x256c417884f11d6 0xa561e089b710ce) (w 0x5825adc5df1a09 0xc4012867f0246 0x2d9e2e581ec96bb 0x126414a85c511d5)) (q (w 0x51c2898b6708de 0x1b4c2fd812309fe 0xc40128981137a 0x78c45942959652) (w 0x30c434884fb02ea 0x24e414a814f0d9e 0x220a14ac0050246 0x256c0478889164e)))) (q (q (q (w 0x20bc37082951d5a 0x91430e824b136e 0x48c17e82dd1536 0x17ec012867f023a) (w 0xc445c833b0da6 0x1b6c3a98a9305fe 0x21f214acb5d0baa 0x143c04788850976)) (q (w 0x26044ad87dd10f6 0x239a2eac031004a 0x1dc79b8a331406 0x107c1df86cf09ee) (w 0x1754039806d0816 0x53c1c383890782 0x2d6c37085f903fa 0x2d7414a86150c26))) (q (q (w 0xcfc09182fd0bbe 0x19fc549811d000a 0xbd419d82ff0da6 0x1ce36d87531172) (w 0x25741a48e791e3d 0xbd417f81fd06be 0x3de445b407780e6 0x15943f8411d91c6)) (q (w 0x196431988f4852b 0x35346c842ff804a 0x3a3a19dc8e50062 0x2da46dd45d58aca) (w 0x1d4e774835c8cff 0x3b7a3f8c47d08b5 0x3f22355c35b0d56 0x4b428643b38766)))))) (q (q (w 0x2216002871690f7 0x1c5e0338a190e2d 0x22260fe82131e45 0x10ee236843b08d5) (w 0x2a422d8c5b111fd 0x29ca459c2252012 0x2e5c3cc48b782f2 0x2a423548e395fa)) (q (w 0x280e039834892bb 0x23a2539c49910ed 0x23b447388f11556 0x23b420488f09523) (w 0x149c4a84409804a 0x12a3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,427444833521986852773855329796914216648718),(1,220453289410566),(7,1188999232510689289),(15,126455515504777),(18,129),(23,8523328107792261324935),(24,63),(25,123153691680859),(26,1008923428546789520),(29,7416311777694326096007),(32,596751179678757247349001887889),(33,1139547611097325646),(39,316930786121301579682527002642),(57,1121499123834839191),(59,9298280512273448853676),(64,9150620989088540393569),(66,436899746759032864),(67,40047192331988312521137636160897663115),(73,34087008124942),(79,74961887142613322904313953),(98,6789090952341408063631),(103,71334740848004539675189385),(114,103367400792108542871592982),(115,97318524297328),(120,6899911046515867697290),(123,12765664863547799822362),(129,34759827421229969580310534),(141,10551816859179431444497),(142,708177871660764664016010477582),(143,64078972100324597892792456),(144,329429556983314167756427346892381201023123),(158,74962256289190918019350625),(168,117659959230615),(169,13577312604388663763017),(172,1072082975572384044922160947214),(173,1040455772025577647),(174,842269349196734603),(176,644085119619170326),(179,1360189345268883470),(196,76473745654671270326534332),(197,4888602985113667842125120987603083),(198,27202970889757340920266758),(206,119857237680263),(207,119859250954395),(208,11437801014920722300950),(213,121508719665298),(224,8043712753078981705863),(225,9187564043226247192749),(226,138546586230899),(227,38689869393186286123597850),(228,1288063580436119574),(229,1288063580436119566),(230,1288063580436086798),(231,1288063580033433614),(239,3383355),(246,554660008236408864685138469000),(249,72846045714492562034884760),(250,222104838832168),(258,13208413748962376736809),(268,72846303851798961763590289),(279,1558296054712582203),(285,102266997956777),(287,74962330121229603585056975),(294,1139547611097522389),(323,5111711970866114490478215791067284),(330,4722929486155488026641),(362,62871558931738411075223692),(363,131953275027600),(364,1532018),(377,1990746),(379,968375087236817043),(383,1657463208921595984),(401,7674777888649368436870),(413,7600761170493847232544),(416,13355960679953819361322),(419,13356424607341898162218),(425,136351656902713),(426,1085487920612253835),(430,1121528813870252205),(435,981898531508961415),(437,136351858475160),(438,3449203),(444,916185041101049062167285293083),(445,1414163272303001642),(446,1414163272303001626),(447,1414163272302936090),(448,1414162721943142426),(459,38689205287875585450967065),(462,86446239720617420114886678),(464,24898437182),(466,1089990970819788886),(469,11585118260682304167978),(470,94909975115756512467681327),(473,576490990618198030),(475,220457719136328),(490,15053002578592818323462),(499,1040455773166362759),(500,8523413693231168536710),(515,1049431081818857606),(516,1089997561445990450),(518,9187577553474702426318),(522,27506272503543844001349638),(530,66499000698578074529357971),(540,12323208724203830894666),(541,113813212414094),(548,3210102802481504583694),(549,995390085313699978),(554,57496048109911269118111202802864963606),(555,1504246261309063238),(556,1504246261309063182),(557,1504246261309030414),(558,1504245711217672206),(559,66499000698579723998519450),(561,93469629595694),(569,1837530776011939919),(571,4612122911575868964893),(578,34457559077345613054541847),(580,29017319088589939268976656),(585,139104932995150),(590,24764219454),(593,4722875446807511941168),(597,12987016787981905813536),(599,72543814313632103021019278),(619,7637740269920173834383),(620,120408805597319),(626,8560329705974331482318),(636,307042983687456031870715838470),(640,1540297598853333017),(643,8701861847966236941350090089644046),(644,1540279456911474758),(645,1540279456911474710),(646,1540279456911376406),(647,1540278906820018198),(650,968389382095683719),(652,118207566995527),(654,3407934),(657,139104395993248),(662,73148498570860252624437448),(665,1837521980254421017),(667,1121523862779265176),(669,36271058496239748084465688),(672,38689205305893832251146265),(674,111829881506892948152139803),(675,1558296054712647754),(676,1558296054712647706),(677,1558296054712582170),(678,1558295504352788506),(679,995415928602190022),(681,133055739748507),(696,1837521980522823709),(698,37782289526197034418413582),(702,2842686),(704,9298244507668504617179),(707,139103053766856),(709,936859236700323945),(712,1094496220117393614),(714,123155504037921),(717,1292581477406097430),(718,7637789816663504404615),(719,139104932921557),(720,1504246261309063185),(721,12987070831177098764368),(722,12987052816778924777545),(723,136901614207129),(724,7261726632733180496448369571192930),(725,38688983890908008111407121),(726,73448995856134408210202671),(727,10551929466763308433433),(728,1135039061318180942),(729,43433863675926),(735,12987084341976316444752),(736,304918258425795593078563127396766375477265),(737,12987084341976316444704),(738,12987084341976316379168),(739,12987084341976047943712),(740,3506238),(746,316950432567998533234546139168),(753,2072690),(758,626467483646515412481471013068),(762,596757225156504630374375481510),(772,36271648864101102147436584),(785,9150666051479267508390),(786,1085481319381712967),(798,13577366650333038387277),(799,133605092925590),(802,279253966913945622),(805,9298240007363049431182),(807,131957301805227),(810,12766061192959392145434),(814,4722645719791914065934),(819,15906513073),(823,8966131047950527881366),(828,940873120095320660024565923891),(831,9187573055923462447249),(833,23287824446),(835,134704335896755),(836,3394610781114415497275),(838,15033630753),(839,96768768434215),(842,1288129554824822798),(847,7859263322892843270280),(848,36272091640008665385730100),(849,96768432914478),(850,1932092074401251350),(851,139104933011688),(853,9187573055923462529205),(854,9335146994218279608473),(861,563013732679532604),(863,5030636814205906635218876694396975),(868,522480785270915134),(870,12765664862997775466522),(874,1414190210337841178),(891,1504252308690165774),(892,2809918),(893,416),(896,12482994203),(897,1139547611097522345),(898,134706416558269),(900,10200817681),(901,347),(902,1085468127255675049),(903,28992077886),(907,529900905477604360850783690886),(910,213856219643910),(911,8486466158039661658246),(912,216055242899462),(913,139104932921565),(914,213308745809960),(915,222652312666118),(916,224851335921670),(917,224853617901608),(918,123709890977992),(919,3449143),(920,1121530463741853896),(921,3514655),(922,3547451),(923,1504322127678529550),(925,3350797),(926,119857237205085),(927,10470228001),(928,4722888963653842223154),(929,3514641),(930,3547409),(931,544750442739634438176733528204),(932,1878051077896093722),(933,932341891634348167),(934,3383583),(937,9187573055923462873261),(938,4427475311459307946008),(939,3547423),(940,5821333837407952465225613327065102),(941,218256548134952),(942,220455571390504),(943,9187564032779745624237),(944,3187043),(945,76473745654651475627057297),(946,3186983),(948,162179173138438),(949,3350823),(950,3186987),(951,17531121683048928624328710),(953,1630414673927872554),(954,38689426536200734379425806),(956,3547439),(957,1918682085339255078928),(959,38690238431650551744290878),(960,17531416866987303042629638),(962,168780672630856),(964,4908912644208484424444254643159087),(965,1139525068826968235),(966,10588710351726105116694),(967,3547447),(968,76473745650164372164190415),(970,1049465170840576134),(971,15435980899),(972,576493741612089370),(973,10551893428620440584214),(974,4722852921662482399274),(975,22482518078),(976,14020088512500852293692),(979,1085497266461343889),(980,3187015),(981,3099395317538511470598),(982,218258695880776),(983,3318099),(984,222656742391880),(985,1288077325875019802),(986,224306009833544),(987,3394610777814538125334),(988,59485062437019035034756677438475403335),(991,3023183),(992,62870636662092568835793031),(993,132506251952285),(994,4722776354421503148046),(995,3514703),(996,106390195055573522862243872),(997,27506272503542194532073478),(998,3187027),(1000,64685206127272410331078795),(1002,1292583126337929242),(1003,2351166),(1004,3449175),(1005,1914093070531223622),(1006,3514711),(1008,132505379938449),(1009,1139534415615172753),(1010,139103321661585),(1011,34087008157718),(1013,3514715),(1016,12322933991431280402446),(1018,4612122917624927993888),(1020,8302021239699354034383),(1021,138548934877277),(1022,37782916796570231252451357),(1023,1396163716999209010),(1025,48384350666807),(1028,136905573769387),(1029,1135044010866090099),(1030,1085494517749383337),(1031,72845344589573134576918664),(1032,436899747295903776),(1036,56825306493165181198278796),(1037,3416427),(1038,136904768463029),(1039,576514633339748394),(1040,8486322025807343861928),(1044,200666509836360),(1045,37480832969660159670714408),(1046,4612122917624391122976),(1048,3481969),(1049,38688983890914605919617038),(1050,4722834913862317752358),(1052,8929264587446643253417),(1053,463901001410535438),(1054,8523382166934332252302),(1055,1089987120515678387),(1056,106390195001530327400448017),(1058,106390195001530327132397600),(1059,1022601344229814078840305811543),(1061,3383358),(1062,8043708236831950323793),(1063,3449191),(1064,309521584070549424160954171448),(1065,316940156329556390618482655294),(1066,12322888962033217830991),(1068,4612231017210392854588),(1069,576493741612023834),(1070,96768433111086),(1071,4722645736286467702806),(1072,563012082808258622),(1073,968388282986643591),(1074,27918336062),(1075,28186771518),(1076,28455206974),(1077,316947410474810426097557692478),(1078,12618554848791562485782),(1079,1040445325121503367),(1080,9663946777),(1084,708167596529302821601418797088),(1085,12617969311017995788313),(1090,1035945575932190859),(1092,6863013053119621095596),(1094,117659959230487),(1098,4612194975768923201595),(1100,132506251927705),(1102,1117015863091470423),(1112,9298239962829606887517),(1113,8486439136440018600103),(1115,153522398298325593218313592849),(1120,7674777888649905578151),(1125,576494839311581198),(1129,3539006),(1130,8265105217604838694970),(1137,455617247535913049483471224858),(1158,12766236889977425944602),(1159,1558295504352829466),(1160,1117015867252736089),(1180,76171514204273412019036360),(1182,95667176218673),(1183,100949475365906288218857546),(1184,113813011112078),(1185,1612398074985767010),(1186,1360149213027319825),(1187,138554371612844),(1188,26599578080276727759773710),(1189,9298280541963484094633),(1190,1008908577555570715),(1191,76171514199764864320585902),(1192,113643491678320666228826199),(1193,2892063),(1194,28723642430),(1195,132505983885488),(1196,4722776344524556075030),(1197,576494839311548430),(1198,936862535235526801),(1199,4722911475605067776056),(1200,76171477306276165937881288),(1201,12765664862997775507482),(1202,4722803380417380991008),(1203,1085463728873414795),(1204,3099395317540793450536),(1205,4722911482202137542712),(1206,3481959),(1207,856720401243530424248489656346),(1208,8486326530506415587462),(1209,123709756604576),(1210,4464634545523806371902),(1211,106390785351392678063595552),(1212,9150666051479267770566),(1213,747788326140383911643862843406),(1214,3481963),(1215,116562259992721),(1216,428),(1217,111526358554691710335696904),(1218,91277699689437103546294314),(1219,316941969902793776349130784797),(1220,4722645732437975711782),(1221,69520134529876093897367686),(1222,114363102224523),(1223,118211594559689),(1224,11142617080943813640206),(1225,118210990121095),(1226,1288079525166710798),(1227,1360119526280519694),(1228,8043712770668483002454),(1229,1013423728900579470),(1230,76171477306276165937889480),(1231,1085481323408703627),(1232,14020088512500382261301),(1233,123709286916303),(1234,1121514516997619865),(1235,18740121303150102703194126),(1236,1288082823433101326),(1237,88521223381088),(1238,13208904651218371756102),(1239,132506252378321),(1240,29017651170518961222123548),(1241,1044962122311065775),(1242,8338468814851498491950),(1243,27717009470),(1244,132506252337312),(1245,1837521980254511180),(1246,3514721),(1247,3481935),(1248,132506252288160),(1249,37782510941179011878092822),(1250,38689426666822717974110270),(1251,120407060603014),(1252,138544975421531),(1253,3416379),(1254,102814874558598),(1255,436897547735777312),(1256,1013431426891784399),(1257,139103322103968),(1258,1414199006430904349),(1259,139103322218696),(1260,3481903),(1261,11437814525719537303574),(1262,1085491219147604166),(1263,38689426653311919024750614),(1264,3440702),(1265,38690238458685345057439806),(1266,4722803382616404246560),(1267,8486515702034012422344),(1268,4722888963655251673150),(1269,8523413676186657964167),(1270,563016481593065532),(1271,1040432131183337622),(1272,9150593984536427307062),(1273,2892119),(1274,3416445),(1275,1121496924475826326),(1276,213310893555784),(1277,55616380669045303061651592),(1278,846816881224395287228716867654),(1279,1085485721589465289),(1280,3383631),(1281,9187320823005027131558),(1282,3416411),(1283,4219253764885110406635521900691482),(1284,12214525975),(1285,1139547611097473208),(1286,1080983769819512859),(1287,53881036324906),(1288,32989308665903),(1289,9335169526511208628397),(1290,4722884429266077171738),(1291,1044962120432017583),(1292,1040432130981970062),(1293,64987437370481044064665735),(1294,8929260079443331440723),(1295,1085494515534741673),(1296,12550070355),(1297,1425471),(1298,13208413754460270542886),(1299,48384350666774),(1300,842269899086766219),(1301,932347939015483531),(1302,118211795673235),(1303,139101912785034),(1304,842274297670213779),(1305,1135030266030686301),(1306,1080987070167130256),(1307,1040445877024571527),(1308,916148777126570985413392654386),(1309,981898531508961418),(1310,6494024117452704669832),(1311,136351858475181),(1312,279249568330498086),(1313,4722776344524556075022),(1314,7674750867052342616200),(1315,599232500292500697545736077446),(1316,17833685210871661313736710),(1317,1918659564040838266886),(1318,1918673076490464280582),(1319,3416435),(1320,65894095012852750739628170),(1321,11142112676136213594126),(1322,1085484072322023622),(1323,4722776342875020197913),(1324,8929174493463661822102),(1325,13651153631026661179442),(1326,102266461053066),(1327,837765749099577482),(1328,132505379938511),(1329,13208332681418425950255),(1330,109412398870099158672826415),(1331,10552519480646496944142),(1332,3984830019282997207066),(1333,103915594293390),(1334,96218677321870),(1335,7416298266895443984529),(1336,1103514963975757970),(1337,123709085573136),(1338,56826413324833400558870668),(1339,576493741612089391),(1340,1504245711217672239),(1341,2454453841690544221455374980022290),(1342,13208990287230585815110),(1343,9298276038911934242894),(1344,132506252443855),(1345,1711436585461579836),(1346,9150670557827942711496),(1347,1135039612819210412),(1348,1135039062525976672),(1349,8302003221998886633617),(1350,118211393167510),(1351,123709756670152),(1352,13651680612113360535602),(1354,91268995047467),(1355,85770296074299),(1356,1657393389933035568),(1358,8855419053355559501905),(1359,1040449725315760270),(1360,4612194978516896825392),(1361,114363102093451),(1362,569514684466392652439331405958),(1363,15101173920),(1364,1103514964244193426),(1365,13651108585133172252722),(1366,1080963428250878096),(1367,133605092679827),(1368,136351858401432),(1369,12482633771),(1370,121510196502728),(1371,1135044011537268948),(1372,12987016787981636993041),(1373,932353984919879819),(1374,3023201),(1375,16712106153),(1376,10551929457416452915225),(1377,828762948898070675),(1378,36573880323514957748928556),(1379,4612231017210124419128),(1380,4722803382616941117472),(1381,4722780864068645797914),(1382,4722780864068645937214),(1383,4612122917624525439038),(1384,27506161805062804009533446),(1385,127007620407462),(1386,1121528813467541680),(1387,1080987619922919581),(1388,138554371711148),(1389,73752592532275843088703636),(1390,1630371792168960074),(1391,109412682498185),(1392,35063091916325800731099158),(1393,1121528813870252208),(1394,1288079525166710806),(1395,1135039612819579088),(1396,916148777569752264777151397938),(1397,73448995856160252103032966),(1398,8523206506205483950226),(1399,316941969755170284161741307926),(1400,1288061931168702486),(1401,13356005721448121065551),(1402,1040449725517127830),(1403,12765709902292852490266),(1404,1558296054712647739),(1405,12618090910408166268998),(1406,576494839311581206),(1407,4722722301327215607825),(1408,3800425643785434152982),(1409,13577312604388730871887),(1410,61057026490673648194666635),(1411,1085494518957400233),(1412,12987052816778052313120),(1413,1035925232752582790),(1414,599232500034115663481835536518),(1415,4722929496601989447742),(1416,100616656593031),(1417,563012081197498416),(1418,1035951067315855456),(1419,287),(1420,14430126215),(1421,1080961228623446157),(1422,114363102478471),(1423,932356186828890247),(1424,1035946125889749192),(1425,8486466158589753508040),(1426,8486331036855090659496),(1428,9187568539678109270162),(1429,9298276025712023183453),(1430,15906644173),(1431,13208413754460270772294),(1432,824256049930616982),(1433,8265132239754171080737),(1434,1040455771153162409),(1435,1121523315976364201),(1436,8560329705974331457736),(1437,1040455772629491847),(1438,136905574195431),(1439,1414180314733232175),(1440,123708548259985),(1441,1080992019110232231),(1442,8117409665079062012051),(1443,8486488679886492393677),(1444,891425031574052344718489616454),(1445,4462635249165255837419295248351370),(1446,9003002017000365203609),(1447,127008023134415),(1448,1121528814205984976),(1449,10551893428619433951249),(1450,118211795427475),(1451,8264934056631018258465),(1452,10551947485560401297437),(1453,1089998117846769830),(1455,981899081869263046),(1456,1135039612819472588),(1457,224855966539786),(1458,123623216985053249566523402),(1460,1121529914053157077),(1461,1558314196654481437),(1462,1013430326641533073),(1463,127558852591655),(1465,9298280541962813178057),(1467,851277648030400656),(1468,74960116115567355374223382),(1469,1414228695392411695),(1472,856689267197407851383156326406),(1473,36574249208860685067567129),(1476,34760454700609265621196879),(1477,1032480683002443316611716440146),(1478,64985297241889629805297678),(1481,14429577351),(1482,792729753094414482),(1484,837769589873303595),(1486,111610229284998),(1487,37783396502006285545832488),(1488,8929260029963160502310),(1489,13577366650333038387279),(1490,30830486416546749686562822),(1491,75264524642109967228846280),(1492,14429634643),(1493,16711065657),(1494,13208386727914704134223),(1495,1558314196654506013),(1496,3039579),(1497,544757697290793403921059741836),(1498,827042477460455760500823244872),(1499,25390357139784014084825098),(1500,179771359182854),(1501,139103053611165),(1502,14020088512500852465756),(1503,1089990971021230278),(1504,1085494518957547718),(1505,1085494518957662409),(1506,1842015679511912458),(1507,1121523315976626377),(1508,132506990485703),(1509,132506990485680),(1510,127008022667399),(1511,1504253408134668358),(1512,123624987840968476690931730),(1513,130305953980587),(1514,15033663521),(1515,14429634631),(1516,199018182058061),(1517,6936839127603273488371326264623110),(1518,127008761258150),(1519,127008022642823),(1520,968358042658750598),(1521,118207768879242),(1522,1085491220020101280),(1523,1085481871217631337),(1525,1089990971021205705),(1526,1089998118048161993),(1527,1135039612752502985),(1528,14429085719),(1529,118209782161479),(1531,121510733349021),(1532,297137346941367964621597106216),(1533,75264524642109965081100456),(1534,8929061901822569136274),(1535,127008023060630),(1536,1540294300318351379),(1537,1121528814004502732),(1538,1121523315976560841),(1539,1288077325875019790),(1541,9298280542513911357661),(1542,1135044011537342665),(1544,1139547610493149365),(1545,59485386977857125768675234441385836614),(1546,1135044011537080521),(1547,17531343052985563827470346),(1548,1085463728604979342),(1549,4722888963654916128830),(1550,7932820613957418115208),(1551,911193692718559914615343013959),(1552,842273746773524627),(1553,1612416766616059942),(1554,136905506611381),(1555,1135041812513849533),(1557,136904701305001),(1558,6752269527285920612497),(1559,15101173963),(1560,76171514204273412018962632),(1561,104581381483505866693640283),(1563,139100905865373),(1564,132506990280785),(1565,9187523510829667696793),(1566,8892393620597372199057),(1568,2974049),(1569,136905573720217),(1570,1035946125621264467),(1571,53199119357155448965939336),(1572,1044962122311327951),(1573,1612351895497400390),(1574,856730677555863171585989828686),(1575,136903493353653),(1576,1139547611030405333),(1577,932325396946477190),(1578,921139219441970303187357958226),(1579,1139547611365736648),(1580,127008023118031),(1581,69521130735134064464044180),(1582,846849518089030855946956030024),(1583,1089990971021189321),(1584,8486322008206566809616),(1586,64383048328715367900954771),(1587,833266547921584281),(1588,113808983597131),(1589,1950108670390173718),(1590,1135039612819472587),(1592,9298280541962209190092),(1593,133604354646154),(1595,10551947485560669921312),(1596,133606837706953),(1597,62476312257366017395436919340032163912),(1599,7261726632732959085979889155498082),(1600,1630356946144419851),(1601,1040455772629557383),(1602,1040449725315375251),(1605,136904701190297),(1606,100067437764751),(1607,130306356682952),(1608,8486430115493780512810),(1609,12322934001327489499150),(1610,111225898316026437949849648),(1611,34760011924705551143452694),(1612,1135039612752101545),(1613,995415928132460742),(1614,1040428282691068039),(1617,205060126621702),(1619,116008611299462),(1621,118211392749703),(1623,65894168840374084862853258),(1624,114852675792881974466011165),(1625,14094090326),(1626,224854087524358),(1627,222657211752454),(1628,123709890822301),(1629,123709018407069),(1630,13429788193594314203180),(1631,1121523314097250473),(1632,1504252308622983182),(1633,842269349062525062),(1634,1085463729074946190),(1635,932356186829086859),(1636,8486322025257252274310),(1637,896312544523829383),(1638,1044962122311000233),(1639,1013430876330262673),(1640,1121528814205788361),(1641,8117414157133615882380),(1642,8597218666330316988586),(1643,1040428282691272873),(1645,544755278406032920444406988938),(1646,10551947471814962421774),(1647,1040448076048335047),(1648,7933036814230610911367),(1649,127008761233447),(1650,1085481323207401670),(1651,136904768422005),(1652,1103514961828012178),(1653,118210788909194),(1655,9335169526511208620205),(1656,70428415436174596618125454),(1657,96218677100583),(1659,14020102025498824507437),(1661,1040432681274695830),(1663,8486497687635838484680),(1664,8523413684433464967302),(1665,8892339564757392293904),(1666,1040455773166624934),(1667,8855473083357954695207),(1668,69823804979453883109982342),(1669,31131758528153741401669642),(1671,111829918476942290041921591),(1673,1085495067438088337),(1674,11437499272096421175334),(1675,127008023109782),(1676,936862535705018507),(1677,8855486620552029077654),(1679,599232499111764944048062873743),(1680,127008760782983),(1681,1135039611141693582),(1682,1121528813870399654),(1683,1013431426086076573),(1684,123708950970525),(1686,121510666264714),(1687,1049465171377447046),(1689,1121528814205796553),(1690,113259361722383),(1691,12322888959833724805134),(1692,111225898279992691517685777),(1693,130304208887976),(1694,138554573062273),(1695,1540279456911474743),(1696,15033565217),(1697,62266542601580736218923030),(1698,1008892084880891931),(1699,13577366650333306880080),(1700,576949579437753854169768378502),(1701,113257281757265),(1702,13824811023),(1703,12483739711),(1704,56826413423925238221193362),(1706,842272098110234792),(1707,9187559539076595622088),(1708,2072634),(1710,113811198722191),(1711,14630379595),(1712,74962293182675219765354664),(1713,1990714),(1714,100616522227758),(1715,117655865139289),(1716,136351858450599),(1719,101716571013289),(1720,127008760971335),(1722,995415378779332754),(1724,1080977166776803345),(1725,1292583676697788442),(1726,4722776344522744111118),(1727,1121498024323154088),(1731,8265123232005697019962),(1732,1504252308690165830),(1733,133605092409491),(1734,103916399558813),(1735,968374537145409671),(1736,47151501575751101332062222),(1737,56826413423925238221193367),(1738,1035927977571672118),(1739,7261672156419722481872720093634607),(1740,9298172442926029996188),(1741,1040455770549117063),(1742,96217066512527),(1743,127558852501670),(1744,123709286916241),(1745,96768768532615),(1747,132503232192687),(1749,13577348635934797389872),(1752,1121528814205984944),(1753,132506252443860),(1756,1558296054712623130),(1757,1121528812594897041),(1758,1103505618394939548),(1761,1630362445313171503),(1762,1121523315976298665),(1763,1121524415823773900),(1764,981896331680506002),(1765,1013423729169260689),(1766,569519219266552935536223912070),(1767,9335151509361906786461),(1768,4722884453456339779622),(1769,1117024664621293736),(1770,136901480063142),(1772,1080981022584717456),(1774,7932924208295196278922),(1775,1049465171444646094),(1776,96768768655499),(1777,599232499111769452597506064552),(1781,1139543210835968173),(1782,128104850071694),(1783,23575750664013640577925126),(1784,981898531710288010),(1785,73146875099735434166681735),(1786,8855364996965891448886),(1787,927841582420713487),(1788,1396163716999208998),(1789,614088687900872197106937569428),(1790,12618090910408166268950),(1792,1612351895497400358),(1793,128106460790951),(1794,8486497689285240144072),(1795,7600761199081552486428),(1796,1067455378080784550),(1797,130305752514731),(1798,76171477306276163790143656),(1799,2072666),(1800,86445058993852979754565654),(1802,1288061932712206361),(1803,8523413690482456576143),(1804,233104854622267),(1805,1630441611157323818),(1806,569518312424582741825109966982),(1808,1040432130981437511),(1809,2103172047373022330904),(1810,8855450582408893153424),(1814,124806852157619),(1815,1062225701984066208323351543830),(1816,1558365331662716954),(1817,1099002567986659442),(1818,9298122849998177460310),(1819,1630356947285434410),(1820,1794172),(1821,7708172342585058572317944185184282),(1822,981870491076845706),(1823,128103306305670),(1824,62871780364736984255660168),(1825,38690238179429178918953002),(1827,842273747646120104),(1828,1135041812513841332),(1829,8929151952371149840465),(1830,945838393240854617),(1831,9150404784419448447030),(1832,38689205305889983759122461),(1833,13872496542763753201720),(1834,1841985993033531402),(1835,1085463728873414798),(1836,6899906541816393212058),(1839,6899911046515666509959),(1842,13577366650331360264209),(1843,103367622207080622914215958),(1846,136903225057464),(1848,6899906541816393212043),(1850,124524082295749764014538784),(1851,1040432681274720431),(1852,8523238036351483216022),(1853,8080516174183870578843),(1854,11437499272096421175318),(1855,136901614297260),(1856,9298262528113656627335),(1857,10551893428619433918481),(1858,828762948898177171),(1859,119857236893723),(1860,4722884453456608215082),(1861,1008926177123631179),(1862,102266795712559),(1863,316941969902793790093227679776),(1865,14430126103),(1866,7600842255076402921494),(1867,1085468127255666827),(1868,12323393359143632035854),(1869,963872585039691799),(1870,38689205305888334693007386),(1871,12322888959833657655343),(1872,1414163272303001647),(1873,4722884429816101527578),(1874,968358042658816138),(1875,1121498024188764299),(1877,41875225666782005104206695762565955729),(1878,131951059410991),(1879,13356005721448120803375),(1880,569508639874179046496250413171),(1881,6936696433977169379421),(1882,123155772473377),(1883,1824026575072108616),(1884,1837537373954220104),(1885,1040432681274515591),(1886,6863017558368784269427),(1887,222109000056931),(1888,10847144907794660253719),(1889,74962256293718159898493070),(1890,1842038771873669164),(1891,4722929496602324992062),(1892,833266548458487961),(1893,114363102445583),(1894,1040445877024596103),(1895,233653469462570),(1896,106390084321065885076029457),(1897,932341891634380939),(1898,8523413693231168536719),(1899,30830781564451929039388678),(1900,5111781311527983705351631355232316),(1901,213858971246598),(1904,76171514199765414411894955),(1905,123708950970513),(1906,123705796829329),(1908,9187573055923462873297),(1909,792729753094307879),(1910,123709286514833),(1911,213858702778378),(1913,708167595791243862386629935126),(1914,10551929455767185498137),(1915,123709823811791),(1916,12765583798204147130397),(1917,921139219441970303187357696050),(1918,162181455118376),(1919,38689795628726339617931296),(1921,136905372786805),(1922,1585329197751664657),(1923,891425031574052344718489354278),(1925,2176950012070290743302),(1929,222654258888719),(1930,1085491220019675281),(1932,623994625698017236170212327529),(1933,72845455256526777952116878),(1934,1040432681274704047),(1935,623997044361407791257462661287),(1938,139104932528309),(1939,936862535235256395),(1941,9298280542513911357651),(1942,1010267275345448851108805279782),(1943,103916131229862),(1944,10551947481162623344672),(1945,123708950945937),(1946,8929061902373466005673),(1947,123709823328401),(1948,66496823744058005491163275),(1949,9298140851200600817696),(1950,10551929466763845304337),(1951,1085494517682217105),(1952,96768164479022),(1953,932356183070220359),(1954,932341341543014539),(1955,139103322202320),(1957,1121528813870096557),(1959,932341341542989959),(1961,936862535235281035),(1963,118211393020039),(1964,83569393999959),(1965,1504246261309030447),(1966,106390194929469433955590176),(1967,1121528812259319953),(1968,842269349196734606),(1970,1711489362825191484),(1971,824254950418817166),(1972,136903493329049),(1974,8855378505021028368525),(1976,12323460989012868259920),(1977,9298140877039728304144),(1979,8043708259925653831707),(1980,10551816865776501235726),(1981,1085497268139008167),(1982,136905372786872),(1983,981902378725490711),(1985,1841985993033465862),(1986,10469777441),(1987,8929061901823307538601),(1988,76472675437228434505547921),(1989,6493974569610130817105),(1990,72845418363038630533013646),(1991,623976789503702350425024282656),(1992,837769592356388891),(1993,66498483964537087903039633),(1994,39216688545572550453213186462837874828),(1995,126458200178759),(1996,66196547657538609962229900),(1997,55617266144289887205113992),(1998,74962293182698311858643142),(1999,1094492919233421465),(2000,62871780292669494613074056),(2002,136905506594969),(2004,1121498023584923801),(2005,940910601038889697840082829372),(2006,117657945956491),(2007,7859141725703172726934),(2008,28110587807869520008265734),(2009,111829881506892948957519927),(2010,8523382168583599734931),(2011,71636972158769917806723212),(2012,1135039612819316912),(2014,23690477630),(2016,127008760193063),(2017,4464548965584940433470),(2019,1121528813870047385),(2021,190221619183627),(2022,98967926169768),(2023,13208386727914703872047),(2025,1950106471165780006),(2026,576493191252271130),(2028,1292580925569687590),(2029,10201341985),(2032,9298275991627162722397),(2033,9298122867041077305433),(2035,1135039061318017102),(2036,8929075414271926919334),(2040,1135026965348057115),(2044,118209782145162),(2045,8117553796212875042955),(2046,9039994594235728453839),(2047,1103514962096447634),(2049,981886983817609243),(2050,3874072990348069928984),(2055,1040455771018895529),(2056,7859263336086982803592),(2057,986402131471908998),(2058,7895909108658951888924),(2059,435805674616520401644369838214),(2061,100949475365900790123339790),(2062,8486484144393913065499),(2063,842273747645841542),(2064,74962256293718160435437736),(2065,72846267097939996992471174),(2066,14428987415),(2067,15052930516600733884422),(2069,5801308944722312811832458984415264),(2071,9150593984536695742522),(2072,9150566911255912357917),(2074,837765747488931879),(2075,968376736571383955),(2080,120410953146515),(2081,100949475365906288218857486),(2085,11142761196131822420006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0a549c5270b85 0x18643394a039406 0x85c1af8a028c33 0xc8e7a983229537) (w 0x21da593c2171165 0x1a320eac8a503aa 0x74c77a4b5d82ae 0x2b0e1ac8ac283a7)) (q (w 0x261210cc2d10431 0x1c6c42049858762 0x1f2638a87c89083 0x21125b3c3af1ef1) (w 0x1c6404f48458e36 0x1c6638d8e74813f 0x3b8a4a5c6db1295 0xed44d34b7183d2))) (q (q (w 0x2dd61da8ef2934f 0x25625bec0311741 0x4042124959875e 0x2dfe1dd8cfe884b) (w 0x145a040c0250101 0x18438b4b85820e 0xc8e00283228e2f 0x15025c3c3af1d1d)) (q (w 0x16c47d541db83b6 0x16c63898ec68a83 0x412a389c3b52055 0xeec0204b8f8062) (w 0x27f627f89fc8083 0x3a52204c0310811 0x78c0c54b918062 0x1d661d787588317)))) (q (q (q (w 0x36425bcc02516f1 0xc42d64b978062 0x61d780008b5b 0x27a4c3c3af130d) (w 0x945be409f8d7a 0x1dd61d8877496fb 0x278a5c2c0ff1709 0x1438b47118e22)) (q (w 0x278e1ad8f248e2f 0x10238dc71b1dfd 0x945c84041894e 0x62e0ca818a9723) (w 0x2de25cdc0251921 0x942d64b798062 0x60c380008b5b 0x36c4571867f128d))) (q (q (w 0x251e14486508cff 0x2e864a08c8f08d1 0x33da342c6850a25 0x1df41614be98726) (w 0x2dac48e42c38eb6 0x3aca5b5c93b116a 0x2fd62a6854702ee 0x40523fec6330ff9)) (q (w 0x30264b28fe308ee 0x24844928b151069 0x293c51c8a1c906b 0x1cdc43c4a1d8e82) (w 0x1cde39987c71a6a 0x14a47f18565112d 0x21e627f85c70b8a 0x23ac472873d172d))))) (q (q (q (q (w 0x6c439f4a3991d2 0x4a44614b9783a2 0x30cc48f4c0f912e 0x67c02d81b69853) (w 0xa1c0d8405b8346 0x88c11c8c98833f 0x18447bd85f28447 0x33341228cd6850f)) (q (w 0x30d60c3890e9867 0x299e53390030395 0x2e5a11cc2391661 0x68a598c1d100b6) (w 0x240584b9780c2 0x104c48f4c3f800e 0x23ec544879c98c7 0x16c2637cd3d122a))) (q (q (w 0x2b944744c758aca 0xc44aa873311a2 0x7440d98bd498fb 0x32260c3885a990f) (w 0x2342635cc6b1045 0x23a447288770b56 0x323e01885ab804a 0x3ef2648c5651209)) (q (w 0x5040844c9f804a 0x1645cb81b49943 0x16e02d81b0994b 0x23a2648cc9111f1) (w 0xf2428449c99392 0x135e26b82b09953 0x2852656c4971319 0x4e44634cd9804a)))) (q (q (q (w 0x33d66a588ee99db 0x350230cc2cb0c31 0x11d475c4cf7858a 0x7f267cc5c30b8e) (w 0x26c267ec2c50592 0x42c53a49b1886e 0x33fe4d281ea94eb 0x2b9a37cc6f91bf9)) (q (w 0x38ea686c66b0dfa 0x21946448857140a 0x187a644c187136e 0x323a688c4030cd2) (w 0x122c06b8d1d83a2 0x21a44df8f708917 0x122a695c8e70062 0x172c2e786d90db6))) (q (q (w 0x100c62b8dd28917 0x22340d04d3183ee 0x48c70841a186a6 0x7440d081e502e2) (w 0x7947bf839c9a7b 0x1d5c3c781a11a7a 0x11401283690e1e 0x17cc5a783e503fe)) (q (w 0x1b6c0fb81fb12f2 0xeec0e885df0db2 0x34c42cf84fb09e6 0xc436b87070916) (w 0x172c2e780d71bb2 0x33220d0c281050a 0x316c533808906ce 0xd9e01881d103ca)))))) (q (q (q (q (q (w 0x23a44788e6711e5 0x239c1b3888d1122 0x2c642308cc886cf 0x1d5c3ec83670a26) (w 0x941b4870f10ce 0x1b6c13c81f703f6 0x13ec27983bb0db2 0x1c1c2458d310b3e)) (q (w 0x35c6ec80310dae 0xa0414285cb0b9e 0x173c06b82d70342 0x268c64741a18b96) (w 0x74436c86db0342 0x6862e585cf01ae 0xefc4d18beb1a55 0x23ca1b3c02508de))) (q (q (w 0x9447788ed192a 0xc4434883110cf 0xb5c4d983670b3e 0x122c69881a1004a) (w 0x177c36c87070566 0x173c06b846f0dae 0x68614082850b96 0x22e40e887371301)) (q (w 0x1b6c0d082c7092e 0x173c06b846f0db2 0x9456641a18b96 0x164c2c78dc685af) (w 0x2d7c7bb43678342 0x9401881c70db6 0x160c2c985970abe 0xb14511448b8342)))) (q (q (q (w 0xacc4328d391102 0x2814418892b004a 0x104c5c485470fd2 0x185c68885fb0916) (w 0x157c1b389d707fe 0x122e25d81a103ee 0x23e20e3c025038d 0x25b42f383c916be)) (q (w 0x164c2fd802510d2 0x7dc4eb83ff1a22 0x122c1b389170bb2 0x235a2cfc1a10b06) (w 0x122c2cf83af0db6 0x237a245c1a10b06 0x167e36b83af0db6 0x10e239bc02510d1))) (q (q (w 0x26fc42a8e4b058a 0x24cc22884130e6e 0x10e60d085831236 0x164c21c8b5f1201) (w 0x1b5c49681a10b06 0x185c688848b0b3e 0x7dc1b389d707fe 0x275c1ff83a50342)) (q (w 0x6842c186d70b1e 0x16aa1b3c1a10e46 0xf5c2e981d10db6 0x146c4eb87e507fa) (w 0x160c5588a3f028e 0x1afa1d2c3670342 0xb1445c8de30676 0x157c0fb82b31a3a))))) (q (q (q (q (w 0x317c36d83a50b2e 0x2fb45f585d303a2 0x6841b3858313ae 0x2cba0d0c6d703f6) (w 0x351a19dc3c90bb2 0xc7c0b643a58c66 0x3a1c801443982e6 0x163e6bd81c88917)) (q (w 0x167e01286831219 0x21ca283c7330a0d 0x4e439988bf16a6 0x216a2d5cafd12aa) (w 0x194227468384aa 0x1c8e7c888c28d7f 0x16be47285af1121 0x104c434897d0c51))) (q (q (w 0x22823f4c02511d2 0x1d2242accdd180e 0x104c37d89810a0e 0x245a3a4c09d0062) (w 0x237e48e89070676 0x3aea3dcc7b90bcd 0x3ab4732490186c2 0x261a486c8ef10ee)) (q (w 0x164248dc567004a 0x159c426492d8dba 0x213656489651c0e 0x18a2499c6771819) (w 0x17a2216c42d086a 0x2b8a21ac237045a 0x35024c3cdb1088a 0x1982511c1d117ca)))) (q (q (q (w 0xfee1fc83fb1306 0x260e18080fd13dd 0x236a38ac715161d 0x149c4b24a3f8bb2) (w 0x2e2612a898494cf 0x182a5f2c03111a5 0x1f1c22e460b902e 0x3036012879e902f)) (q (w 0x19725a0cb410e59 0x125c7564c5b804a 0x92c2034c958932 0x21dc44c87088497) (w 0x34460188084880f 0x299a68ec5651f85 0x1b5c4e44a67804a 0x31042e349c98dba))) (q (q (w 0x23ac346862f0a52 0x11bc24c840b04aa 0x11b44688a5f1172 0x175c01286df1d9a) (w 0xbc44880a70bf2 0xe5a317c3e50442 0x38e21cbc02516ba 0xbc47685d915ba)) (q (w 0x21a44be83971122 0x102c0128031084e 0x126447888ef11d6 0x11b4235846f0936) (w 0xbe00580a70876 0xd2c16e86e11521 0xac4328a4f17fa 0xc401783e5005a))))))) (q (q (q (q (q (q (w 0xbe473800b004a 0x297c45c85ad05e5 0x11ac015834b0dbe 0xbce05388eb0932) (w 0x28dc179821b164d 0xbce05388eb0932 0x23cc1b086a90da1 0x27242df4a378a4e)) (q (w 0x2244588861f146e 0x26dc3fb862f072e 0x11bc2da80250062 0x2c24d897f092a) (w 0x2c741de8c72872f 0x239c01782f3072e 0x16b445c462f8016 0xefc20e8a5f11d2))) (q (q (w 0xb4015834b0c5e 0xe5c58e846b07b6 0x239c01786df05e6 0x250a017c00b014e) (w 0x3ab454c42f38bf6 0x27244f2439791de 0xe5c24b88eb1a82 0x26dc41786d711ea)) (q (w 0xe5e2378031004a 0xd8436786b31bc5 0x149c44888f31622 0x23ac6a089650a52) (w 0x94018849714c2 0x1c244ad43db88de 0x16b601281230286 0x29dc7ea83911e15)))) (q (q (q (w 0xd2c36b82dd11ea 0xae42d682b517fa 0x2764006808f132e 0xc401288d110d2) (w 0x3ab41cb83da8b5b 0x88410b89891166 0xa3c12a85ad03fe 0x234443b80250062)) (q (w 0x85c2ce88b8842f 0xbc37082178016 0x4c40e7422191ce 0x23c7e5878101de) (w 0x23a425d8c1b061a 0x23b42ec82211522 0x1ccc3f58a4f1906 0x23c42ef898110ca))) (q (q (w 0xcac01888b90dbe 0x21dc005800d004a 0x239c017821706e2 0x143c1e0846c81df) (w 0x10643ee878101d6 0x23b474489550816 0xc447885df1906 0x3447380250656)) (q (w 0x1b7c18688e906e2 0x86c7a7824f015a 0x320c1d08a908443 0xc411086df0bbe) (w 0x27a44764221804a 0xc447885df1906 0x23c425d8221004a 0x1b8447388e90dbe))))) (q (q (q (q (w 0x2c017821701de 0x2874432402f91ce 0x85e047888281df 0x8864aa89651c5d) (w 0x245449285c11211 0x1b7c2ef439790fe 0x14003802e8743 0x35c06981ac87b7)) (q (w 0x110c21e8b1c81a7 0x17060038df28b5b 0x3e6a317cf5707b5 0x45c0b6470986b2) (w 0x21fe03c80db12fe 0x21fc484cc2d03f9 0x29c01b8bd50e12 0x21fe0a181d11a82))) (q (q (w 0x1672492ca611f39 0x21fc346459d800a 0x250e27484c490ff 0x262e00280ab1315) (w 0x86c12e82c70555 0x74454585d29393 0x51c4f2cbd503aa 0x7442e949e98e7e)) (q (w 0x75424c8bd5143b 0x26340364a3797aa 0x28c551841f00ea 0x29de0fc8aac80eb) (w 0x2a2e690821f1d85 0x2ab62f982490c45 0x3afa588c1430b81 0x9544cb89851e26)))) (q (q (q (w 0x3c4c3ba85da930b 0xaec39281f50ec2 0x9547578985056e 0x104c0be86cc930b) (w 0x223e44b889b111e 0xefc1fe86851785 0x2da459e86a716c2 0x2302342c60d130e)) (q (w 0xf846248d050cd2 0x226e21d83be8d4f 0x2b92460c98f1641 0xf8444d49878252) (w 0x27ba44dcb4f0992 0x3a3445c498f8d16 0x1efe3df8d38964f 0x294668283e114a1))) (q (q (w 0x7340e4808d1db5 0x79c772408d875e 0x3ae4584841a96c3 0x31063de85650ae6) (w 0x25ca39cc7210e71 0x280c18349739382 0x1b3c1128b850636 0x1ed2112cf7d164a)) (q (w 0x2b244b2856108ea 0x25544de8f5d0a66 0x2bf4076854c860f 0x25964aa87eb0302) (w 0x184410a82cb0be9 0x27061508a868beb 0xca243dc52f10f5 0x9442d4ac986c6)))))) (q (q (q (q (q (w 0x12f4098845490b7 0x11e4282845a88ab 0xc544f74afd8e36 0x11b40358a3a964b) (w 0x1c7c0358df09893 0x3e0c2994c7387da 0x34ae3068ee08a67 0x86e10d821d013d)) (q (w 0x19cc1578e0308d5 0x183423085f09a63 0x30346c44d3d95c6 0x351e2c285ce981b) (w 0x257a6a5c1d90399 0x356e0188d53804a 0x2baa3cfc79f0fe1 0x3c741558d9b0492))) (q (q (w 0x21444744d6b843a 0x56c230867090a3 0x35b678e821d155a 0x21a44df8c3908b5) (w 0x945568d6d11ca 0x56c1e0821d0062 0x22e478e85df0112 0x11748208d5e9873)) (q (w 0xf0410e88e507d2 0x352a6b6c8b902b6 0x341443b88e70256 0x1d5c4df8d6d0152) (w 0xd84448870f10d2 0x87401880251872 0x3c742ef8d210112 0x3484704800b1172)))) (q (q (q (w 0x177c10e82a300c6 0x8746ea4c399172 0x7647414d4b9172 0x51c3ab88911adb) (w 0x11a447283e90e1e 0x188c166866910ee 0x1ac5fe81231a96 0x297c7e680050012)) (q (w 0x9441c8c39055e 0x177c4d9821d0062 0x23d25fec3871172 0x1b6c370852f10a2) (w 0xd6447388f31122 0x98c6aa8ddd06b6 0x4fc5584851869a 0x35b2558c2690016))) (q (q (w 0x2244472870f0eae 0x18c1ac887708d2 0x1ac7e682cd0cd2 0x945568ab11bc2) (w 0x214409189b30062 0x27bc73b802b166a 0x177c0ad83c117fa 0x214645c821d11e2)) (q (w 0x256e4ad80a910e1 0x37840448ddd07d2 0xd6c4488fcd055e 0x874018802506c2) (w 0x56c4f7802b0246 0x177c5fe8e77166a 0x1652428c8511172 0x2bfc0a389e9080e))))) (q (q (q (q (w 0x9405588e507d2 0x48c4f58a190062 0x30cc31182cd10ee 0x87442882ab0bbe) (w 0x14bc4a445959172 0x52409f88e71122 0xb3443b85950016 0xf0401888f30c46)) (q (w 0x30cc10e82ab02b6 0x286404485df13d6 0x22422cac8b910a2 0x52409f83e912b6) (w 0x22410e8031004a 0x1efc3f849498246 0x28447288770f7f 0x26d44a4800b0156))) (q (q (w 0x9419585950d7a 0xf044d985fb0bc2 0x2242ef89eb02b6 0x214415582b31432) (w 0x19722cac8b9043a 0x239468288e70256 0x21dc1b088910f7e 0x369c16288ef155a)) (q (w 0x33ec4f7831503fa 0x30cc04482b30b2a 0xf044288a190556 0x177c4d9815b0bf6) (w 0x22e410e8031004a 0x4fc62d88908b2b 0x2c18089ef0246 0x22e42ca80ad0156)))) (q (q (q (w 0x3884286465d8062 0x32942ba88a48f7f 0x1b7449688f511d2 0x22447d681d90dae) (w 0x7f4797831f06b2 0x2c46f082c70dbe 0x239443b8031187e 0x1a2c6b548518046)) (q (w 0x21444f783151b4e 0x165443b865d0492 0x28e2124c8b9043a 0x1b7427e8ca51b66) (w 0x3eb40ec8511125a 0xc7c1ac89ef1122 0x7f417c8f2f0642 0x3a5c6f082c70dbe))) (q (q (w 0x92450b80270162 0x22e410e8595187e 0x369a013c8770cba 0x76673b8f1d05f2) (w 0x9e2ca88b9004e 0x2c6d1898f1b35 0x165445c821d1bc2 0x17ec24e8d388493)) (q (w 0x21dc4778031004a 0x285c1e0879e893b 0xc401282b3093a 0x239401388ef1172) (w 0x30fc12488770cba 0x403a013c8770cba 0x1a2c73b42498d16 0x165416d900f0482)))))))) (q (q (q (q (q (q (q (w 0x9c1578a1904f2 0x53a24ec8b9043a 0x1ac0048005153e 0x20043ab81cc89fb) (w 0x11ec29c81e10b8e 0x173a0f0c031004a 0x207a32ec92d0e8e 0xfa42eb86dd1abe)) (q (w 0x23940f088eb0cba 0x14033805d09fa 0x93c43b8031004a 0x1aac479831f1e5e) (w 0x48c0ec83591122 0xb2c0fe82f913de 0xabc50c8279093a 0x22e42ca821d004e))) (q (q (w 0x78636f8a5e83b3 0x22e410e802703b2 0x24447240278b2a 0x78604481e083b3) (w 0x2baa24ec24118cd 0x53c24e8e770492 0x2400282af04f2 0x286410e859503c2)) (q (w 0x53e45c80270112 0x16544f7823915d5 0x22e410e82af1432 0x16540f08005029e) (w 0x22e410e80270112 0x285c1f081d8829f 0x87404482af048a 0x377427e81d883c3)))) (q (q (q (w 0x7f417c8f9f13de 0xabc13c814f03c2 0x21dc01380891432 0x9e2ca88b9043a) (w 0x23945988c6b1c6d 0x1b7454f892d11d2 0x234450c824f00d6 0x5247fc86df0142)) (q (w 0x12744f781231e5e 0x87455685d7063e 0x165417c8e7706b6 0xb3416282c903fa) (w 0x1efa0a7c0271172 0x14bc4aa895f0fba 0x2244479814f11ce 0x48c1a6849d06b6))) (q (q (w 0x7f417c89ef1cee 0xc401282c50592 0x53e01385951172 0x1cfa0ecc6df1561) (w 0x1d5c0e681d1035a 0x23d4319862b1046 0x9f46d886d711de 0xd6c73f8d3b04f6)) (q (w 0x93c78e803103b2 0x4fc09189830112 0xfa42eb89ef01ea 0x165400583011bba) (w 0xabc05482ab1bc2 0x9c0a78c9d043a 0x1b7c11d40279172 0x16540a78f1d004e))))) (q (q (q (q (w 0x14bc51340279172 0xb9425c8680829f 0x2094413871d0f5a 0x8d432b86431056) (w 0xfd4028801504ea 0x1de4700829f1312 0x293c434896d0e1e 0x176440f843110ca)) (q (w 0x786018897483b3 0x216211cc6dd11e1 0x1a4c35d423b872a 0x92624b8c58848b) (w 0x173a13ac3ff1a19 0x176457942798b2e 0x24474c8e8284f7 0xaae2be8db884fb))) (q (q (w 0x115a172c5371139 0x143c29285bd082a 0x1f743e383c913be 0x158c4fc42f992aa) (w 0x95472144158ac2 0xb7c1738984893b 0x12743bc897d05d2 0x22fa16fc70f10d2)) (q (w 0x17b2173c8730122 0x14bc48e44b98b06 0x143428784bb112e 0x22ec12a88b689fb) (w 0x2c9c45c88a110e6 0x17b609488908afb 0x190e044846b1a69 0x11a232ec6870a2d)))) (q (q (q (w 0xffc4924687892e 0xdea35dc6210776 0x24480d46d79492 0x9401881608dbb) (w 0xcdc3c788d282c3 0x2b343738c1a8dbf 0xc4434897d0c52 0x23c2387c0250826)) (q (w 0x112c5a247479b16 0x63c1cd8111035a 0x112e0e881d503f6 0x1e7e47a824511dd) (w 0x3cda25cc5930971 0x22941ca88ef1eca 0x1f9447a89b710ae 0xc45ea873f03aa))) (q (q (w 0x15b46444593804a 0xc42c9897311d2 0x1f9447a839503a2 0x22945ea873f03aa) (w 0x215c33c4593804a 0x944db87991596 0x1eb62c98d628cf3 0x1efe012809d1195)) (q (w 0x128a2c9c59311a1 0x1a4c60d44a3804a 0x1152400c0250976 0x26b447744558302) (w 0x208e0508b04903f 0x20962118bf71ff5 0x2854174829710bd 0x23c21d8c0250762)))))) (q (q (q (q (q (w 0x19dc35a44d389a6 0x1ade33b86b68d6b 0x177a35cc6770d71 0x1a2c47845df8cee) (w 0xc1633b83048d17 0x171a270c67709c1 0x942e145c7804a 0x1b1601286c48b87)) (q (w 0x1b02363c0250d8d 0x9436146c1804a 0x132626488f08d87 0x23c2266c4cd11e1) (w 0x19dc26d44d189a2 0x137e33b84de89b7 0x197a271c67709c5 0x9432c465f804a))) (q (q (w 0x1bbe01286ee8cb3 0x196a37ac0250de9 0x94378465b804a 0x171601285c48de3) (w 0x1bca2dfc0250b7d 0x19dc37146f3804a 0x1aa635488f08dc7 0x1982180c30111e1)) (q (w 0x19dc5384661804a 0x214633b8ab6904f 0x2efa42fc02515dd 0x2da447848658cee) (w 0x214e012885290d3 0x23c245bc02512d5 0x19dc60546ad8d5a 0x252633b8bec9197)))) (q (q (q (w 0x2faa4aac6771829 0x19dc62f495b8cee 0x21ae012886a92bf 0x30c24b5cc7911e1) (w 0x19dc61349738cee 0x260e0128c7a92eb 0x1c124c2c6771a3d 0x19dc2a947058cee)) (q (w 0x1f1601287c48aa7 0x3a024c4c0251ba1 0x19dc3c4498f8cee 0x26b60128b0e8f13) (w 0x20ca3ccc0250f31 0x9471d4833804a 0x26de33b8f1e936b 0x39424efc0251c85))) (q (q (w 0x9474449e9804a 0x28560128b8693d7 0x76a50bc0251d39 0x9475141db804a) (w 0x8fe33b823e9473 0x3fa2524c6771db1 0x19dc7fe4a718cee 0x2ac60128cb0955b)) (q (w 0x2e2a55bc0251a85 0x19dc79a4acd804a 0x2bbe33b8b7c95d7 0x2c3209ec0250279) (w 0x944ac4aff8cee 0x296633b8a5892b3 0x291a337c66f11e1 0x19dc41c4a478cee))))) (q (q (q (q (w 0x16462c888f09073 0x2b2a3bac0250ee9 0x19dc49c4acb804a 0x29fe33b8a7e9273) (w 0x3d72582c6771e55 0x19dc7c34b0d804a 0x14b633b852c961f 0x33a2090c6770241)) (q (w 0x19dc7244b278cee 0x13e012804e9663 0x1dfa52bc02514ad 0x946be477f804a) (w 0x1e76012879c966b 0x2a4a4e2c0251389 0x941d94a93804a 0x175601285d48767))) (q (q (w 0x23c243cc02510f1 0x19fc47846ab8d56 0x2a4633b8a908cff 0x238a594c6771651) (w 0x19dc57448e3804a 0x102633b840895d3 0x30223a9c75311e1 0x19dc41a4b45804a)) (q (w 0x943a04835804a 0x2d6e33b8b5a8e83 0x2fa2554c6771551 0x30944784b69804a) (w 0xa56012829496fb 0x16aa426c0251099 0x19dc2cf45ab804a 0x24b649688f08b3f)))) (q (q (q (w 0x290a5c3c0251fa9 0x9463e4a43804a 0x2efe0128cf89717 0xfea557caaf11e1) (w 0x9434143fb804a 0xe5e33b83968d07 0x3be33b802501dd 0x1702183c025060d)) (q (w 0x19dc58845c18cee 0x223e33b888e9623 0x23c25f4cee911e1 0x19dc112489b9136) (w 0x18fe31f88f0844b 0x20fa5f5c6771ffd 0x1a14478483f8cee 0x9433b82208d0b))) (q (q (w 0x259601289648443 0x7622cac6770b29 0x9417c41d9804a 0x1276012849c85f3) (w 0x23c2012c02505bd 0x1eb447842df9f4a 0x1eb649e89908cef 0x1972478cb411e6d)) (q (w 0xd8436789a5028e 0x24f671284e08cbb 0x23b24c8d031124d 0x2144944347868e) (w 0xc42b682aa934b 0xe544da837e8557 0x3b3a1bfc17d0ada 0x23f44dac7370bb2))))))) (q (q (q (q (q (q (w 0x149c48e4b418062 0x1e5c3154bed922a 0x18c4018873712fa 0x14b45904bfd849e) (w 0x19946ea90209813 0x26cc41c82af1a76 0x99403185df043a 0x1de44694c0b84fe)) (q (w 0x306e08881b4982b 0x309669282a11a55 0x23ca4e0c9c10be5 0xdb445e82e914b6) (w 0x23d46a788d113c2 0x157460584b1184a 0x2f4c3718ad90c9a 0x9940338bfd0bbe))) (q (q (w 0x1e744724bd384fe 0x23441d788e91817 0x2f4c36c824f0c62 0x2f4e08c81b4875f) (w 0x309e0918c871721 0x13842e58c318a2e 0x177c11183e90dc2 0x19c004800517fa)) (q (w 0x2b64131838500ba 0x19343288445077a 0x88e13f83af0db6 0x19442228ad90b95) (w 0x30e613f83af0db6 0x19c1ac8c271cf1 0x2b64131838500ba 0x177c1118b071a76)))) (q (q (q (w 0xebc36d864d17fa 0xe5a613cc3904fe 0xc464388b9109a 0x2ce4488866501ba) (w 0x30c42ef8b07008e 0xd6c11243978dc2 0xe5a112cb07174e 0x1740338c39184e)) (q (w 0x111456c838500c6 0x2437083bd09c2 0x88c5838d3b044a 0x1b6c32686510772) (w 0x141d7826304fe 0x190a112c5df17fa 0x2a1c06e829f0bde 0x290446982b30ef2))) (q (q (w 0x1b6c45c803103fe 0x45418f80470686 0x2c1c69d8225036a 0x19341dc84450446) (w 0xe1c1318ad90ca2 0x18c1d786db070a 0x93c002806700ba 0x88e5fe85df04fe)) (q (w 0x1c543888b6b14fd 0x1fac5198e8b1852 0x25f431685cb0b92 0x1b8412786310e6e) (w 0x2c60d8c25088a 0x184469d86651b36 0x2ff42ef82671382 0x2b64328844d0c9a))))) (q (q (q (q (w 0x9a41c583850db6 0x88e018827f0446 0x239a112c28f004d 0x8e447443978a36) (w 0x302a111c223075f 0x88c12786310062 0x26643ed87368447 0x22ba308c3c10062)) (q (w 0x1d5c4b68c4b19ba 0x145a321c8d30e6e 0x190c0da80fb01ea 0xfb427f86111446) (w 0x11341dc8ad90062 0x2241de8a550782 0xe2c58e800b0152 0x9a41c282d90dc2))) (q (q (w 0x11a41518a870bf6 0x12344c68267087e 0xee613f82230ca2 0x22a409189ef10a9) (w 0x2312308ccdd039a 0x48c29389ef0b96 0x12ec2878afb0892 0x38d42b686ee8893)) (q (w 0x1f6422488a91226 0x18443a7875113ea 0x27bc7bf444985b2 0x172c51946118246) (w 0x7343a789f50dde 0x112448f86930c22 0x23cc69d8c1b0896 0xee45288c251932)))) (q (q (q (w 0xb641c283870bbe 0xa8c005838b0dc2 0x99c1e080890152 0x29542348b1d04d2) (w 0x123421f844d131a 0x18c456c8651077a 0x99e111803104fe 0x149c54989f315f5)) (q (w 0x23cc45288eb0ace 0x2f4c75a88e90926 0x114454f8aed11ce 0x1bf437f86d90bc6) (w 0x32b402e80670012 0x11b41e0849b1742 0x199c6f08e0b00c6 0x9941348223131a))) (q (q (w 0xee613f82670db6 0x236a224c989115d 0xee4577444b9312 0x199c1e08de103fe) (w 0x382c031898d08da 0x1b6c2f1826904ca 0x996111827f04ce 0x193c32684450f15)) (q (w 0x88e13f822304ca 0xb8c75083130e81 0x6ca132c8d30e6a 0x22d20d1ccd30346) (w 0x73a133c9271df2 0x17f4700427f8f1a 0xe5e1e083968773 0x111646d8fcf1175)))))) (q (q (q (q (q (w 0x113645e82e90811 0x20422b3cfcf1179 0x23b2308c8d91b0e 0xba45c345678ace) (w 0x26f42d28b808c87 0x8ea326c5c90fd6 0x26c4378423b8aee 0x1b32327c6930f42)) (q (w 0x13ec35b466580a2 0x1bbe14083a88ccf 0x9f237fc1770fcd 0x34a238ac74d1402) (w 0x10fc233474d83ca 0x344c3d38e030ca2 0x10fe05482af0936 0x11ec33a82cf10ed))) (q (q (w 0x194630b808508de 0x22da253c4a71879 0x191417488e111aa 0x128416786708ceb) (w 0x1adc1df8dcf1d6a 0x1d023a8c64703f6 0x2354281878b85d2 0x239c47988b70cea)) (q (w 0x19d60e885230062 0x17ec6a9852711d5 0xb3c01888e70cda 0x373c75a88f30c8e) (w 0x1a440e885230c8e 0xb3c6a046758cea 0x191c29186751796 0x19d62f186db03a2)))) (q (q (q (w 0x74429183a717a9 0x1e860e885228f1b 0x2eec3edcbc910c9 0x199c0db484d8b32) (w 0xa0c75a884d0e0e 0x178c0e881fb059e 0x334c02d46678c8e 0x2ab401a8bd500f2)) (q (w 0xd60e8870709f6 0x1d4401a859917a9 0x1b6c6f58bcb1426 0x1e8432385e30cce) (w 0x1b6433a878d006b 0x104c2ed8a0e8ccf 0x93c58087610df2 0x149c14688e50e4a))) (q (q (w 0x1e9c09c8351069e 0x23cc4748079059e 0x191c1358bd51a82 0x1b6401a88e70062) (w 0x744291866711d6 0x185c25340358f1a 0x2f546a086470ec6 0x62201ac7a1006a)) (q (w 0x6261d386470b2e 0x236a146c95b1811 0x3bc17488d7138a 0x11bc228828d11ce) (w 0x36c41638bfa81df 0x343c22244a783ee 0x17ec47388b91b2e 0x213c1b68c09058e))))) (q (q (q (q (w 0x278469986710cd6 0x124c22884a701de 0x1c1c34886af0bbe 0x178c018832b0db6) (w 0x3be36c83a70c8e 0x124c323865111d5 0x62401880351776 0x2f02077c0ef0abe)) (q (w 0x177c5dd81899792 0x48c4ac46518c8e 0x199e28b88e911a2 0x1b6c25d878b11a1) (w 0x194438386910062 0x1b644748647074e 0x19d433388e68ceb 0x13cc36d80350db2))) (q (q (w 0x1c1c07781fb0d6e 0x194632383a70ca2 0x23b2333c4bb0e81 0x234c3bc88d11712) (w 0x33bc50988b90566 0x3bc36d80310ca2 0x1946047883a81df 0x178a33ac87711da)) (q (w 0x404428b40ef81de 0x1ade01886448d5f 0x92c357475185d2 0x235430846af97be) (w 0x1cf4408461191c2 0x140c133891c8e7b 0x184473e873d0a4e 0x14743c78a0511d6)))) (q (q (q (w 0x99e473803111a6 0x1c4c281ce870c85 0xd436c88d30eae 0x178c36d803101de) (w 0x4e43f346119172 0x1cf674387138062 0x2c091868f04fd 0x23945aa86af0122)) (q (w 0x19b46cd8249135e 0x6843088a130ce2 0x21dc743873d11ce 0xd436c864703d2) (w 0xda42ef803101de 0x234417481f703f6 0x6862f1832b0db6 0x22e472b8aed055d))) (q (q (w 0x3343f087bf16aa 0x1e9c509867111ca 0x7ec0f78e87059e 0x1b6436d88d10c8e) (w 0x68401880ef006a 0x299c4c888b4819b 0xb1c338846f010a 0x33447385031172)) (q (w 0x191c46881a111d6 0xc407780350db2 0x190a066c5e30db6 0x23a445288d102fa) (w 0x222a0bec2c71172 0x3f0419a41a1911e 0x23940d0812d09fa 0x5f45098671092e))))))))) (q (q (q (q (q (q (q (q (w 0x99c3c787d9140a 0x239c46989e10a3a 0x3bc01a86d90c8e 0x178c2ef86db0062) (w 0x4b619580cd06a6 0x234c3c78e7d11a1 0x303447441a18062 0x9260ff85f90782)) (q (w 0x345446b8bd71819 0x177c0d081230492 0x234c3c7832b06a6 0x7ca0d0c46f0062) (w 0x19c40d088e5092e 0x1b64323817d1426 0x3342f186db01de 0x27a447540cd825a))) (q (q (w 0x1b6447488a50a46 0x356406680ef006a 0xb1c28188b8806b 0x4b612f8ed2819b) (w 0x334338846f0069 0x3bc36c86471ab2 0x25f41a340358bc6 0x124c01884510e6e)) (q (w 0x1b640fb8821049e 0x178c2ef8035094e 0x3f3a066c6470656 0x190c4f0901d109e) (w 0x19b42fd80cd1172 0x129c01880ef0db2 0x191c2f185df006a 0x82452040cd8656)))) (q (q (q (w 0x22e43218255203a 0x1b6406682b3058e 0xd4253803101de 0xcac32385e30bbe) (w 0x208201ac6db11a2 0x1bd2066c1f704ba 0x11fc2df40ef8c82 0xccc760833082fb)) (q (w 0x1e246b38d528343 0xd341ac88b90a26 0xacc16685fb11e6 0x2f2c3358d331bf6) (w 0x2eec3f081891792 0x1b6c01881f909c2 0x178c2ef86fd0db2 0x2f5434681150b32))) (q (q (w 0x159a0f9cd4103a2 0x395c4f088b9109e 0x249416680b283ef 0x19ac69985fb03ee) (w 0x9a40c48bc91796 0x245618bbb0fc2 0x1a342cc81f3000e 0x1bf46a085df17aa)) (q (w 0x7ec36d85e30db2 0x1e407140b38062 0x186c33941f3859e 0x2cc0f981fd05a2) (w 0x1a345dd87e1007e 0x2f542cc81d11a82 0x7de011800a8167 0x1a32124c3b10765))))) (q (q (q (q (w 0x5dc0d642678b2e 0x1f8c133873e84d3 0x75c48a426783aa 0x9cc14d427f9156) (w 0x28441bb830f0732 0x5fc10387270f4a 0x191419b81830376 0x1e3c3bc82e90492)) (q (w 0x6e45c341bb91a6 0x2f520ddc2e90376 0x17dc476426784ce 0x17ec3d687f10bca) (w 0x172425187790f8e 0x194c756803111a6 0xcce43b847d1172 0x31721acc59b0399))) (q (q (w 0xda620a87a90976 0x1fc2251c71d0829 0x37b40fe44a78782 0x148e0188c6e8a07) (w 0x136a2cdcf8f1189 0xc840fe45e589e2 0xb2c1638f7d167a 0x184638185368643)) (q (w 0x172230dcb2b124d 0xef435a46418d4a 0x22942b688588c8f 0x23ca335c8f511d2) (w 0x24cc5d3468f8f3e 0x1abe54b88f48d4b 0x1d0235ac56d01ed 0x12ec51c81c70dd6)))) (q (q (q (w 0x27d428e46eb85d2 0x18cc4da451d9506 0x1cf60a585c08dfb 0x351a328c2bd0ca1) (w 0x314c6a0476183ce 0xb6437084e28ec7 0x1b3c19e8b5a8f13 0x25fc233478b8e62)) (q (w 0x314c23644678146 0x5823c6cf570202 0x51c09189a30d1a 0xc4049416188ca) (w 0x2243d0c1230f3f 0x7440d781d48f4b 0x18402c87a50f5b 0x58427884f50f1a))) (q (q (w 0x5867ab81010016 0x11b23c6c08f0125 0x61c3ea416182c2 0xc43c688768f4b) (w 0x1f8e43888908fab 0x1f5609181470faa 0x21365ad8ad31135 0x268a3d2c7a515c9)) (q (w 0x2fd40da81f109ea 0x15342a3848b0abe 0xe34474870b0962 0x1f8c5c5470b871e) (w 0x39c45408a4890ab 0x1b440fe82db0102 0x21945548a6b09e2 0x215416c838d0db6)))))) (q (q (q (q (q (w 0x3d14678805f0e16 0xac419f833d08d6 0x1ac0348a19055a 0x4047ab800b0846) (w 0x51c01887d51172 0x2e7409181610816 0x1ae0b08f570202 0x234219fcf57194d)) (q (w 0x23aa385c8e90f4a 0x13cc39887d58102 0x25fc24d8495109a 0xcf47ab846b0932) (w 0xcfe19f806b0146 0x283417fc5fb05fd 0x4f40398c510da2 0x20bc1b68681162a))) (q (q (w 0xb7442589e10fce 0x48c018884d0686 0x13242378f570962 0x17f441a484d89e6) (w 0x20449389231242 0x20d60ff8b430da2 0x213441a878b047d 0x177c2798f570062)) (q (w 0x126c24a868d0992 0x51c235849912fe 0x108c03580a3067e 0x122c3f3406b82c2) (w 0xcfe765809282c3 0x4047ab806b0015 0x1ac080802e80d7 0x351c3b1846c8f17)))) (q (q (q (w 0x7440028423146e 0x1c455d81ae906b 0x74400287631a82 0x1643d6484d8cee) (w 0x1a40d747ad80c2 0x173c426485580be 0x137427184f503a2 0x2362271c8351aea)) (q (w 0x21523d2c9150f4a 0x102c385483583ca 0x1e2427184b10246 0x2136080806b0f16) (w 0x331c45c87d716e9 0x1bfc0d747d78062 0x1f5c01881e300e2 0x13d43c4884d02c2))) (q (q (w 0x48c0188d7509ba 0x1ac3c58fad09c6 0x22423646ff8202 0x1e2609180310126) (w 0x1e2c37f842309c6 0x1902035c06b0202 0xf0425884e38062 0x1ac288812311ce)) (q (w 0x1bfe0f18f3880d7 0x125c2378c9510cd 0x1e2e018884b105e 0x8c015855708d9) (w 0x1f5e035810102aa 0x21364398fcf1101 0x21664758a6711e5 0x11b2357c6af11a1))))) (q (q (q (q (w 0x8c0158005084e 0x13741de806b02aa 0x27e23ebc1010fae 0x15942b988d7011a) (w 0x13b47b987331fe2 0x2142e487e7139e 0x236752868c810b 0x1444236810103ed)) (q (w 0x339c44341f78fae 0x17641dc85fb0d92 0x27844278651109a 0x7740e646518412) (w 0x85e4418923042e 0x1e3c10489db0ca1 0x7743c6465191a6 0x22f23c6c8811242))) (q (q (w 0x1ccc10b878d0ca2 0x331c45c8d090b92 0x29540fb800508ce 0x1ac25881230062) (w 0x134c2ef84c70a22 0x28ea0fbc5570fae 0x1444080800b0046 0x11b210bc7d703ee)) (q (w 0x312476946518816 0x177c68486a70156 0x102c6a0870a8f1b 0x1e34114898b198e) (w 0xef45af8ceb0936 0x3424114478d90ca 0x7f475386ce8453 0x262c10a815d047e)))) (q (q (q (w 0x5820aec0290452 0x1a437f815d17aa 0x1e3451a80a308da 0x33ac014814d16be) (w 0x1ac25881230062 0xef42ef81011552 0x144443284f109ea 0x2f52014c1f70fae)) (q (w 0xac2034c1d110aa 0xe720aec0ab1892 0x11b20b0cb750dfe 0x8a60d7885500b2) (w 0x73c2a483b11b0d 0x22f4114848b04fe 0x586018816103a2 0x1fac0b080611575))) (q (q (w 0x57445c85c90e66 0x48c0188005029a 0x13c427a81010962 0xa40fb851110ca) (w 0x2a0aec06b0fae 0x4040ae8427163e 0x7dc2888865077a 0x109c3c4415d8fae)) (q (w 0x1f5c2888865077a 0x1f5c080808d03ee 0x28cc2a388e8811b 0x102c36d85c90fd6) (w 0x24c044846d0062 0x1bfc43b41618062 0x24c0bb808f02c2 0x53445c8b330fce))))))) (q (q (q (q (q (q (w 0x57404680051316 0x13d427880291a0a 0x48c01888650bbe 0x144403581010962) (w 0xb64014c7d703ee 0x48c018833e811b 0xfbc2f1808482bb 0x10ec20583bf0f4a)) (q (w 0x2245ba88b9198e 0xc42e480930e66 0x1324237897f0962 0x7dc091808d02ba) (w 0x2163eb85110052 0x107c02f82d5077d 0x35044bf80a308ce 0x140a6808503a2))) (q (q (w 0x1324288806b0202 0xa610b87d70052 0x11aa02fc1011ab9 0x23651d80858ff2) (w 0xa43eb851100be 0x5345b880ae80bf 0x40402f808d0046 0xa43eb851100d6)) (q (w 0x177c684878a8047 0x144d184c91172 0x1ac01185110646 0xc8a02fc7d70052) (w 0x2363eb80230a22 0x13c459481630b9d 0x2344d184c70992 0x53401487d700be)))) (q (q (q (w 0x4040358023000a 0x75441a846c80bf 0x262c385408d8f5a 0x173c0b186cf047e) (w 0x13d427985df011a 0x268c24b8ab50992 0x11ac20584910932 0x17c0558cc7010a)) (q (w 0xa40118005029a 0x48c03587d70a22 0x8e2011c1010962 0x53c479402989be) (w 0xa426e405f9122 0x23443fe88f480d7 0x21645288eb11de 0x3b42046ccc91171))) (q (q (w 0x4062438a99157a 0x16420a7c5dd1c65 0xa444a2415d89c2 0x16340ae41619a0e) (w 0x4540d64163877a 0xd6c72f8a0283ef 0x69c037421783f6 0x1d0c39980bf0396)) (q (w 0x18d43da873b0b92 0xfec276865f0c6e 0x1ce4007406f857a 0x72c060801701d2) (w 0x1d140ac829d039a 0x1bc41b87790eae 0x327c15e8ab90b8a 0x1ddc3a180be801f))))) (q (q (q (q (w 0x95c4d389450096 0xed4007404b857a 0x345a007c0890096 0x1ffa025cb4f0046) (w 0x6440d8406f86ea 0xc439b40bf97ee 0xaba0acc9bf0183 0x12e42e541a78596)) (q (w 0x85c54d81fc8453 0x25c0c281ca842f 0xaf60928e5484ff 0x72404981811789) (w 0x1a34183827f057a 0x234c3ab88eb1122 0x2eac32242d58062 0x8540d343078e82))) (q (q (w 0xc43cb8a0e834f 0xcfe3f086708647 0x1a021dac59f11cd 0xb6a1fdc5e70a32) (w 0x131c1df441f8502 0x12462658c6488cf 0x142a233c4670a2d 0x1a4c63a44b99f62)) (q (w 0x137647988e911ea 0xf041f0880311cd 0x14660a48fb48a23 0x16362a5846f1e4d) (w 0x167e18583130ccd 0x1340c080151749 0x24c3f386410a4a 0x1b02049c4bb0df2)))) (q (q (q (w 0x177630185e707e6 0x15340268bcf0f55 0x148456888330a8e 0x180e01884bb0a56) (w 0x171a320c0311095 0xc44e746458a52 0x1c2e77784148ccf 0x2044399847504fe)) (q (w 0x172601885c9139e 0x16dc20a83f31819 0x3a1475e45b78062 0x1ce60188ace8e6f) (w 0x5ba0acc1591eb5 0x42c0f28c1d048e 0x1cee4a98a92848f 0x11da3a1c07b1031))) (q (q (w 0x30544cb44778062 0x4f23a2c0311172 0x20423bbc9ef13ee 0xc40e347898062) (w 0x11420285d2838f 0x336a123cc1d048e 0xc43f341138226 0x4fc18089f6880b)) (q (w 0x1e360a085168f17 0xa6a14ec0310539 0xc414c429b8062 0xa7e018829e8533) (w 0x7320e4c0310391 0xc40e541cd8062 0x73e01881ce8397 0xcc219ac0310669)))))) (q (q (q (q (q (w 0xc419b43318062 0x1e960188ac0866f 0x1fd23d6c031158d 0xc442f47d78062) (w 0x1fd601888528fcf 0xb5a3fcc03113c1 0xc45b242d78062 0x20460188b528ffb)) (q (w 0x1f1241ac03110d5 0xc443047c58062 0x212e0188988906f 0x26b2364c0310d91) (w 0xc4419484d8062 0x214e0188b129067 0x290242fc03113d5 0xc450b48618062))) (q (q (w 0x76e01881da90d7 0x1c6a2d8c0310b61 0xc479d471b8062 0x220e0188aca90e3) (w 0x3a0a1cec0310739 0xc47e148878062 0x226e018897a911f 0x2c02388c0310e21)) (q (w 0xc43bf48a98062 0x22ae0188b348eff 0x1e72457c031141d 0xc42ea479d8062) (w 0x15d601885748bab 0x238a08ec0310239 0xc45a248b58062 0x1d060188740916f)))) (q (q (q (w 0x1fa22d5c0310b55 0xc42c747e98062 0x234e0188a428b1f 0x46a283c0310a0d) (w 0xc468e411b8062 0x886018822091ab 0x19e246bc03112c9 0xc417c46798062)) (q (w 0x96018802485f3 0x762471c0311541 0xc43df41d98062 0x24460188c0c8f7f) (w 0x2bf2400c0311001 0xc453349238062 0x9f6018827c924b 0x91222ac03108a9))) (q (q (w 0xc433542458062 0x112601884488cd7 0x8ea42cc03110b1 0xc438a423b8062) (w 0x1bf601886fc8e2b 0x20b237cc0310df1 0xc43cd482d8062 0x1936018864c8f37)) (q (w 0x26d228ec0310a39 0xc452949538062 0x112e018844a92cb 0x99236fc0310dbd) (w 0xc434742658062 0x68601881a08d1f 0x6ea4bdc0311349 0xc437541bb8062))))) (q (q (q (q (w 0xd6601883588dd7 0xc1a13fc03104fd 0xc41da43078062 0x166e018859a876b) (w 0x167a26ec03109b9 0xc4049459f8062 0x24e0bb84048063 0x1e420aec15d1ae9)) (q (w 0x75c48d4791892e 0x229458b8b669237 0x19a4234498991a2 0x87405589b31bc2) (w 0x1fec5828ffa9323 0x23ac42c8d111196 0x2a7c23788e71a82 0x8e4211868708d2))) (q (q (w 0x2684711499986aa 0x1b0436186310a5e 0x11842fd86930ce2 0x17e42f988f311ce) (w 0xae40ff8d3d1a0a 0xa6c4b282b3056a 0x8e419589990112 0x2f943bc88b904aa)) (q (w 0x264432088571092 0x8e42ef88f50846 0x1b841aa887711a2 0xae63b181cc856b) (w 0x2604399808913ba 0x118413a83ec9323 0x48c011855d1322 0x221438f80ab1d62)))) (q (q (q (w 0x108c004800509fe 0x101c0ea42758472 0x48c4c244079a82 0x26043998407039a) (w 0x8e400480890156 0x23624c8c2b506aa 0x34424ccc4051a8a 0x48c4cc89a58ff6)) (q (w 0x209475a84c70a2e 0x11a42378a61098e 0x239c4ff83550d0e 0x264421182b504ea) (w 0x7fc57742758dc2 0xac44c8c3c1056b 0x8e42118cc71432 0x23424d3c06100ce))) (q (q (w 0x1abc4d388b90d06 0x2244c449a782ee 0x11bc4294989946e 0x26b675688f508d2) (w 0x2cdc12f82db1bc1 0x26c650c821d1d86 0x1b4a4d9cb0f05b5 0x5e442d49b586b6)) (q (w 0x7fc224844b138b 0x93c12f89b31bc2 0x2c6c76944498782 0x26c4224806d14da) (w 0x8e42ef8423198e 0x22e44d688ee8893 0x1abc13a84230892 0x23aa224c9a71312)))))))) (q (q (q (q (q (q (q (w 0x11a42378499134a 0x26242248a370846 0x108c002871e8893 0x25cc09e88ea9313) (w 0x8744c484c71dee 0x20945fb802314b2 0x108c00280ab1282 0x269622482750472)) (q (w 0x269e41283d70a25 0x144d3802315fd 0x1d3415c49a78472 0x26143998fad0246) (w 0x269c4c489810112 0xae611c8009000a 0x30142328dd30be1 0x28c44d45f187b2))) (q (q (w 0x26b445c489b8112 0x2d8437f889c930b 0x17bc28486cb130a 0x7fc44d846d0782) (w 0x137c4138a5909ea 0x20945fb84b10046 0x2f943ee87790be2 0x177c41c88ef1302)) (q (w 0x8e4211800911ce 0x269415c88b9032a 0xae402582750892 0x1b643708449134a) (w 0x234451c88bc84eb 0x140338cc88573 0x9d40558423153e 0x23cc4f6897a8893)))) (q (q (q (w 0x1574357855f1016 0x19a46a084c7104a 0x11bc4a0835514c2 0x1b644c5823908d2) (w 0x108c54f82750892 0x24e443344df8156 0x1b64234846f1282 0x190441782b30846)) (q (w 0x25cc43345f18156 0x20bc2f8855d098e 0x11bc4a084df0c82 0x1b6454f823908d2) (w 0xacc05584230892 0x268c263855c89bf 0x2ac23489410e5a 0xad46f045f18846))) (q (q (w 0x112411c85f109be 0x108c54f8cc70782 0x4e427142b58156 0x5dc35782b88893) (w 0x8e436c819b032a 0x1ac2ae44df84ea 0x11a40048a35095e 0xad421180ab00d7)) (q (w 0x380c54345f189be 0x37e445e489d9bc2 0x4e44f8497b8f1e 0x239c3ef85090a1e) (w 0xd340b883528fbf 0x8c58287df12f6 0x7fc41281190962 0x19a44e085f3010e))))) (q (q (q (q (w 0x331c1e081fd113a 0x177c36c827511ce 0x1142348a610472 0x250415a871f034e) (w 0x137c1aa8687000a 0x4b2043c0ab0846 0x1b2043c087058e 0x3db20d3c25f0506)) (q (w 0x2ac0d3806d14da 0x6b439f808480db 0x20243678439063e 0x35c06a86b302aa) (w 0x140c16d8dcb12fe 0xa842f98ec30c2a 0x240d3806d00ba 0x1438f846908de))) (q (q (w 0x9d415a86e10db2 0x137c21182390bbe 0x2f52036c0870156 0x3560e890171f32) (w 0x1bfc44682e5144d 0x2144738bf70232 0x25046e5897f01aa 0x1b64234846f0782)) (q (w 0x9d470180870dc2 0x37845768215198e 0x1415a871f0012 0x137c03682ad00ba) (w 0x22f202ec0ab0846 0x1574258806d8892 0x21c02e85f10e5a 0xf0415a88e709be)))) (q (q (q (w 0x108c0558cc71282 0xf04036405d84ea 0x12c426388e708da 0x108c13a857f0aba) (w 0x1b44d1846880db 0x108c035406d8846 0x22f2035c06d09fe 0x1ac4738a9f0cea)) (q (w 0x22e475682750846 0x34444cc406b80ba 0x2cf442c40858246 0x21423388e71312) (w 0x35042af8bf709ee 0x1234237894100da 0x1ac2348a610dc2 0x2c1442c40858846))) (q (q (w 0x157426388e71312 0x298436c8239010a 0x3504035846908de 0x2362035c06d0846) (w 0x2a2449488ad1562 0x2145ea8d10810b 0x11a4237864110ae 0x1b64412855f0e5a)) (q (w 0xd5421186e10aba 0x21e2a8808580d6 0x143c44686ff17a9 0x25fc27a84c711ce) (w 0x21c23684690782 0x9d421189810fba 0x21e04284b100d6 0x22c47f082ff1875)))))) (q (q (q (q (q (w 0x20bc2ef8d11124a 0x4e446240d58c82 0x143c44686ff01aa 0x131c3ee88e71312) (w 0x11bc4bf898109ea 0x1b6423684690782 0x1ac1aa82750846 0x154404284b100ba)) (q (w 0x25040368085010e 0x2092035c2390846 0x1d8a014c0090052 0x1b60358009000a) (w 0x1b4042c1d11a8d 0x1b603580a303aa 0x1de4043cead02cd 0x17445c849717ca))) (q (q (w 0x1b8403580a30112 0x343404340d58b96 0x326c5f283ff0ef2 0x22402e88b90dc2) (w 0x3544e8872d0146 0x106c316408780d6 0xa4400b87290f7a 0x1e7c0e580e912ca)) (q (w 0x213c4c08733088a 0x59c37d881b0ff2 0x318206acbe50ef2 0x35e051889b02c2) (w 0x18c42fd842b01a9 0x27fc3388673077e 0x59c15980d714c2 0x177c6848be50ef2)))) (q (q (q (w 0x14f422884c70dc2 0x22e413a8049000a 0x1b4035808900ba 0x73206ac4230472) (w 0x260439985170246 0x1b4035808901aa 0x466230902281ab 0x202c08e87110759)) (q (w 0x1b42ae88250abe 0x1cd44c087330db2 0x1194331863119ca 0x108c00282b30232) (w 0x1de4044816701ae 0x1b8406a823917ca 0x9d402e88b900d6 0x249458a867a82ab))) (q (q (w 0x6d41d6811d0d26 0x209c2a884f50d96 0x198c4a381550962 0x21c03680590012) (w 0x1cd44c087330db2 0x29544cf87f906da 0x35c08c846508de 0x2f943bc81670566)) (q (w 0x22413a88e70472 0x354370805d1172 0x466211800500d6 0x19b408ec5fb0acd) (w 0x59c15980d70232 0x2f943fc8779109e 0x1ac044805d1172 0x35e13a82390dc2))))) (q (q (q (q (w 0x26043998c070af9 0x13d45bb81b48233 0x1745fb88250052 0x35403580590146) (w 0xa1c33882b30232 0x1b8403680a30112 0x11841ec80d511ce 0x1402e80d71a02)) (q (w 0x1ac11c85df04ea 0x2324243800e8053 0x1ccc60388c510e6 0x28c04488b91302) (w 0x18b46208710801f 0x23145cc88cd0ffa 0x26f43998c07119e 0x18c437d881b1302))) (q (q (w 0x35c007894f0052 0x1b6437082390bbe 0x22402e88b90092 0x239c043806d00d6) (w 0x2202007c27501aa 0x1ccc08d8c611096 0x3ad41e082391302 0x108c1aa846d0d0e)) (q (w 0x1840ca817704ea 0xa602e88b9001e 0x22bc3de86350835 0x2e6445d87291b86) (w 0x4e40988d951192 0x22f202cc6fb1036 0x409c425406b84ea 0x111410487290bfe)))) (q (q (q (w 0x1b632188dd11b6 0x4402c806b025e 0x1014399884f0396 0x114411c89810ff2) (w 0x22e40bb80490a7a 0x3c0cd802900ba 0x65433b405984ea 0x166007805900d7)) (q (w 0xcda043c885001d 0x82403680d585d6 0x9241d988db0132 0x1fe44278be50f1e) (w 0x4bc09a806c81af 0x213c04384ff01ae 0xa445e80590ff2 0x22e413a804908a2))) (q (q (w 0x3c0cd817700ba 0x75c24c88d88053 0xec404788a310ea 0x11a40cd81770766) (w 0x4e402e88b9032a 0xa454f88e7117a 0x9d400780610846 0x164035800e80b3)) (q (w 0x233c1ca885a80b3 0x22e45cc88a11176 0x5dc02e86d90e26 0x239c02c819b032a) (w 0x1842118029153e 0x3802007c275001e 0x1b4c39b85fb03fe 0x1665eb8a248053))))))) (q (q (q (q (w 0x38dc31482710edd 0x25b4060405d8826 0x2f3c4dd40619c02 0x1ae099850517a2) (w 0x1b610e80a91831 0x23b447786dd10ed 0x2960528c18810f 0x221c4528b6110ed)) (q (w 0x1f8c772873e81af 0x105c640411983a2 0x33f408a88188237 0xe4c36a86f48267) (w 0x1e41d381b682ab 0x5d20b3c59902c3 0x1c400541a786ca 0x3f6c0e880df0f82))) (q (q (w 0x16d46a08d9d1f0a 0x75e2da8d410fc2 0x17e404481ff053d 0x9260ad88b908da) (w 0x1e7212fc123066d 0x7fc42542718c66 0xf2440b898084eb 0xab65928cfa850f)) (q (w 0x26f413f8b090e15 0x120c20a42b58e66 0x11642178d1085b7 0xb964c087c708e2) (w 0xf5217fc2d11019 0x1c9a1aac127057a 0xf3422e4125824a 0x1c0447443958136)))) (q (w 0x541f984a2874f 0x6042a1845708b2 0x159438843ad84fe 0x172429889f88763) (w 0x2604399827f1dde 0x7ab 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6369424365788502287473449510494222),(1,220453289410566),(7,14698537099),(15,126455515504777),(17,14161666199),(18,563012079788154927),(19,15503646766),(20,886440330623620845860467662951),(23,963884131992879242),(24,284757040223115861970487869462),(25,123153691680859),(26,139104395567159),(29,7416311777694326096007),(32,8892249488366194991249),(33,1139547611097325646),(37,15503909071),(39,18136064244229308351201298),(44,108206793631067478386597926),(45,544759510679549847462585991314),(46,7342474940275581871033313390575622),(47,1116976276310638614),(48,63228898762790),(52,8265132248550264102945),(53,6774564996098088503714114320130071),(54,8892371088853662294161),(55,93694961028354603122876443),(57,1121499123834839191),(58,936862535705043083),(59,9298280512273448853676),(64,1117019163707097185),(66,123709756252193),(67,12323506031602050981967),(70,8486322022506594091054),(73,10402136086),(79,1035928528602734689),(82,1085463728604979335),(89,1139543211910078497),(95,66196068168295132548989075),(96,424),(98,6789090952341408063631),(102,8486344547104082747565),(103,71334740848004539675189385),(105,63173310847859545213141137),(106,11437499269896189689875),(107,10552550963510878896150),(114,103367400792108542871592982),(115,97318524297328),(119,14020088496555383291949),(120,6899911046515867697290),(123,12765664863547799822362),(128,37783101264017014923722769),(129,34759827421229969580310534),(137,4462657536921223530864991035064458),(140,15100739617),(141,1630356946479964171),(142,13208918221945268232239),(143,64078972100324597892792456),(144,296761785104262134830914751935056557793395),(146,1823971594523983878),(150,932341891634405515),(153,465518956195888506315555872908),(158,9150666050926625734753),(167,1099004767009914994),(168,117659959230615),(169,13577312604388663763017),(170,114859537981668596111482906),(172,43985767284783),(173,1040455772025577647),(174,8154442781860782784658),(176,76472675437228434505498769),(177,66801084584032741841150098),(179,76472417182811402571776145),(190,12987016787981905887309),(196,1085497268072366281),(197,72845861093901949281116299),(198,27202970889757340920266758),(206,119857237680263),(207,623988277582909994478114914452),(208,767611684168065468537604784168),(209,544759510679549847462585925770),(211,9187239745015581409416),(213,121508719665298),(221,37480943424933075351773212),(224,8043712753078981705863),(225,9187564043226247192749),(226,138546586230899),(227,517964540790104090),(228,157232310468630),(229,157232310468622),(230,157232310435854),(231,157231907782670),(233,1288077326143430681),(234,10470162465),(235,72845602843998412109258785),(236,307043890381942346629874270246),(237,53332421566489),(239,3383355),(240,544999334170386520),(246,554660008236408864685138469000),(249,72845455256526777952116872),(250,222104838832168),(251,56826191963904516446953612),(258,13208413748962376736809),(267,1121499123834781831),(268,8892371075658583056529),(269,824254950284402785),(272,554663031952743786333545431062),(273,1941675),(274,15503646895),(276,1139537714418942159),(279,1558296054712582203),(284,1794162),(285,4612231017210728374301),(287,74962256293718162583183475),(290,563016481593237564),(291,4564074523401344310263866176176262),(292,747785607533313108377456795690),(293,128102769434758),(294,1139547611097522389),(303,1396198901304148006),(306,517959041084203055),(307,139103053250593),(308,6936696433976766726171),(312,563012081935835178),(314,91816939282502),(316,139103321718941),(317,109412398879118454166347855),(318,100955858443749603603120145),(319,1288079526508888075),(323,463918595677175822),(326,69521278376647797054750835),(330,563003285842812945),(332,1360113478899417126),(333,1360113478899417102),(334,1360113478899384334),(335,1360112928808026126),(341,562999986502213658),(342,1040432131384664214),(346,8701453330775956303823364344250391),(348,837769593967050778),(350,224851805790218),(353,4132304886632550826000),(362,123155503603791),(363,50583642456143),(364,1532018),(365,14315182361289060737105),(367,136901345615986),(370,436892599731879950),(371,927841588460568591),(377,1612416773058781282),(379,968375087236817043),(380,255044967901613269402349912070),(383,1085494517749325969),(384,100617327632498),(386,819754100241612915),(387,9186996507748172447766),(400,1121528813869998255),(401,126451555319850),(408,1396146674501828646),(409,59848248285538505636569102),(410,1396146674501730326),(411,1396146124410372118),(413,108203325485551235315195983),(415,1085497266796888209),(416,13355960679953819361322),(419,13356478657140603379754),(425,136351656902713),(426,30830781564451929509257226),(428,3247018815222586720270),(430,1121528813870252205),(435,1139547610023338157),(436,56826829549478661405584010258208637000),(437,136351858475160),(438,3449203),(444,916185041101049062167285293083),(445,1414163272303001642),(446,1414163272303001626),(447,114860719424487787185266717),(448,1414162721943142426),(458,1504258905692782599),(459,10067034183),(462,10552519497145680920598),(464,1859771),(466,1657393389933232208),(467,14631256091),(469,11585118260682304167978),(470,55501069833355360575853292907055546395),(471,933978),(472,4612231017211466883163),(473,30238314774542),(474,981902380336308250),(475,220457719136328),(476,13208413755560453529638),(490,2454411749915450809180565459435543),(493,117661637206151),(499,1040455773166362759),(500,8523413693231168536710),(509,7505377983404543734616880419979314),(514,2147696662),(515,16174415905),(516,126451622764594),(518,9187577553474702426318),(522,1747449987975569480),(527,1080967826297389200),(530,8117553794013985955987),(534,199018181959757),(538,1612345298024603689),(540,815239503753166984),(541,113813212414094),(543,623994625218235238373639159953),(548,47834259308599),(549,8486340006663701348390),(550,1035927977638912059),(554,104584702257691367991533587),(556,1504246261309063182),(557,1504246261309030414),(559,66499000698579723998519450),(561,93469629595694),(569,1837530776011939919),(571,563003285104230429),(578,34457559077345613054541847),(580,29017319088589939268976656),(581,119859250954267),(584,64987621918987124745617555),(585,139104932995150),(590,562982392705728559),(595,12323321319691535917070),(597,12987016787981905813536),(599,72543814313632103021019278),(604,56826383301802037027020098710056026118),(612,118211795902578),(614,120410819158130),(616,117112149532786),(617,120410953375858),(619,932341341542989970),(620,120408805597319),(621,981902380739747955),(622,9298276025711687770209),(624,981901281160478835),(625,47834259308566),(626,8560329705974331482318),(636,307042983687456031870715838470),(638,846825948315481241548315213846),(640,1540297598853333017),(643,129660504260980009196535822),(644,1540279456911474758),(645,1540279456911474710),(646,1540279456911376406),(647,1540278906820018198),(648,1040445326731444279),(650,968389382095683719),(652,8523382168583600005267),(654,68727060791356),(657,76171182081803195714895914),(662,69521278363136448215449715),(665,29319734988387194905903110),(667,1121523862779265176),(669,36271058496239748084465688),(672,114857251103380087652335676),(674,111829881506892948152139803),(675,1558296054712647754),(676,1558296054712647706),(677,1558296054712582170),(678,1558295504352788506),(679,995415928602190022),(681,121510196109427),(691,13208904684753610670127),(696,1837521980522823709),(698,4612095889426335637518),(704,9298244507668504617179),(707,139103053766856),(709,936859236700323945),(710,856717076402198422209696505882),(711,3394610782210772647958),(712,995415378846400626),(713,12483526689),(714,127005874872366),(717,76170591596771825752129568),(718,932347389729431687),(719,517963990765641781),(720,1504246261309063185),(721,12987070831177098764368),(722,12987052816778924777545),(723,136901614207129),(724,7261726632733180496448369571192930),(725,7600878292671192629274),(726,121509928083591),(727,10552465435253824413728),(728,68727262290012),(729,43433863675926),(731,14315110301495865319503),(735,1585320401323098192),(736,6863013050369096867955),(737,1585320401323098144),(738,1585320401323032608),(739,1585320401054597152),(740,29319808829436374234169367),(746,4612122917624860860448),(750,113652235457531251960594505),(751,1859699),(753,2072690),(754,995415378779332723),(758,10200997911),(762,8892371099300633370793),(769,471006293541859169428238257925715126272006),(772,36271648864101102147436584),(773,15053083657681976754216),(776,76473745654669071705620632),(780,1121528812326477993),(781,9298276029017134923869),(785,9150666051479267508390),(786,1085481319381712967),(791,13893034119),(798,13577366650333038387277),(799,118211795402866),(800,413),(802,12986944724889504055321),(803,1135043461982560371),(805,9298240007363049431182),(806,299616249703458678612812840966),(807,63140865400600210088290008187105935388),(808,113812742193227),(810,12766061192959392145434),(812,1657386792527921232),(813,1657386792527921200),(814,1121514517198987417),(815,1657386792527724592),(816,1657386792259289136),(818,104576326557677773400432651),(819,53332220182560),(821,9298140883638408863804),(823,8302003222002040750194),(827,10469916705),(828,37783175028475312430604314),(831,76171514199764860964839538),(833,32989308641306),(834,9187564043225575850098),(835,1085491219147604110),(836,3394610781114415497275),(837,15235178610),(838,15033630753),(839,1135043461646278716),(842,1288129554824822798),(847,7859263322892843270280),(848,36272091640008665385730100),(849,96768432914478),(850,623997044324473768516387455091),(851,72846304045475188767637681),(852,136905641074802),(853,9187564043223428407410),(854,9335020892325443477618),(855,138550948626493),(858,104576695600647841765367834),(859,30790016974870),(860,1135041810500321395),(861,74962293196215708481609896),(863,71334740861516985543000203),(864,1693419988130267224),(865,1693419988130267192),(866,1693419988130136120),(867,1693419987324829752),(868,63779392733266),(870,12765664862997775466522),(874,1414190210337841178),(875,6368825186185023938097789209231366),(879,30239925518358),(881,138553096355955),(885,37783175023969513712836634),(887,1135011022429913265),(888,1711436585663037500),(889,1711436585662906428),(890,1711436585126035516),(891,1504252308690165774),(892,517963990832963606),(893,416),(894,563013182924054570),(895,66496713050082214595928203),(897,1139547611097522345),(898,134705007009907),(900,55315034689386229911437448),(902,1085468127255675049),(903,4612203986266712850511),(904,563016481593196636),(905,47832447057946),(906,15237978922789741264913),(907,7896138809287613046923),(908,15200626076826045120544),(909,508960090113040416),(910,213856219643910),(911,8486466158039661658246),(912,216055242899462),(913,981886985562406939),(914,213308745809960),(915,222652312666118),(916,224851335921670),(917,224853617901608),(918,123709890977992),(919,3449143),(920,1121530463741853896),(921,3514655),(922,3547451),(923,6863017558367844589683),(924,563003285842837578),(925,10588976087196683132960),(926,7932937721842857205875),(927,10470228001),(928,63779392602162),(929,61964384938171274156474513),(930,95661471432718),(931,118207567519858),(932,409875400148508698),(933,932341891634348167),(934,123708950945945),(936,517946396499173398),(937,9187564043226246914162),(938,4427475311459307946008),(939,3547423),(940,710612040699212945765632958478),(941,218256548134952),(942,220455571390504),(943,9187564032779745624237),(944,123709756252305),(945,8265073670418691309601),(946,3186983),(948,162179173138438),(949,3350823),(950,3186987),(951,17531121683048928624328710),(953,1630414673927872554),(954,463901001343385614),(955,594266533781059005534419599457),(956,3547439),(957,1918682085339255078928),(959,563013181447528527),(960,17531416866987303042629638),(962,168780672630856),(964,53332488683552),(965,1121496922798055538),(966,118211594100883),(967,3547447),(968,9335174024063186772175),(970,1049465170840576134),(971,15435980899),(972,32989308665882),(973,1288072927291588630),(975,2147663886),(976,10133700622),(978,1288077324331466777),(979,1085497266461343889),(980,3187015),(981,3099395317538511470598),(982,563016481593032760),(983,3318099),(984,222656742391880),(985,1288077325875019802),(986,224306009833544),(987,3394610777814538125334),(988,7261360160768925175141195976376392),(991,43433863675930),(993,132506251952285),(994,50033148420110),(995,3514703),(996,12987070831177367224352),(997,27506272503542194532073478),(998,3187027),(1000,64685206127272410331078795),(1002,1117019166458962054),(1003,563003285842886688),(1004,3449175),(1005,72846488476887129179889779),(1006,3514711),(1008,132505379938449),(1009,10201727009),(1010,139103321661585),(1011,3579064711049474424854),(1012,119854015987791),(1013,3514715),(1016,12322933991431280402446),(1018,3357699279667998572614),(1020,420),(1021,138548934877277),(1022,15090724729618744590346),(1023,1396163716999209010),(1024,4612231017210795745367),(1025,48384350666807),(1029,1135044010866090099),(1031,72845344589573134576918664),(1032,1288072926284955665),(1037,3416427),(1038,136904768463029),(1039,13208949747138566045766),(1040,8486322025807343861928),(1041,61057211016662830317445259),(1044,200666509836360),(1045,37480832969660159670714408),(1046,563003285842821152),(1048,3481969),(1049,409871001766641678),(1050,4243215057748501389391),(1051,68727060889680),(1052,8523413677836462268531),(1053,463901001410535438),(1054,8523382166934332252302),(1055,950359589014364275),(1056,12987016787981905428497),(1058,12987016787981637378080),(1059,1022601344229814078840305811543),(1061,63228831383590),(1062,68727262249052),(1063,3449191),(1064,1135044010866016371),(1065,68727060693040),(1066,8117481711128026448011),(1068,1117015858729320480),(1069,32989308600346),(1070,96768433111086),(1071,63228831416362),(1072,26391433527334),(1073,968388282986643591),(1074,981902930495455347),(1075,13577920662914648899632),(1076,1121528813870293106),(1077,436899196801646618),(1078,12618554848791562485782),(1079,1040445325121503367),(1080,1135026959375073312),(1084,871585958027008451779867836448),(1085,12618117929805699014681),(1087,1008920128266493985),(1089,50583642456090),(1092,6863013053119621095596),(1094,117659959230487),(1095,544988887400505424),(1098,4612194975768923201595),(1100,132506251927705),(1108,463919145969901590),(1109,50029926785038),(1111,6577274922),(1113,8486439136440018600103),(1114,6789226010846232313882),(1115,76170222544830296958304288),(1120,1035946125889773774),(1125,9298280541963484373107),(1129,50031738748942),(1130,4612231007314721300560),(1131,50032745381907),(1135,7261716725888061932480330596040783),(1137,563012082338488368),(1144,123709756219537),(1152,1121523313090437255),(1156,55314997849942927288221841),(1158,13577884581334025363503),(1159,1558295504352829466),(1160,50033148420166),(1165,53332421337117),(1169,826978101976098343806891646990),(1170,544988887064903712),(1174,121510464962674),(1177,1135044011469906035),(1180,76171514195260714602004595),(1182,594279228978066643760893263987),(1183,100949475365906288218857546),(1185,12470512455318239862802),(1186,1360149213027319825),(1188,1040451375120064627),(1189,1121528813870080169),(1190,1008908577555570715),(1191,76171514199764864320585902),(1192,113643491678320666228826199),(1193,63229167198250),(1194,1135044009322422387),(1195,132505983885488),(1196,50031738748950),(1197,981902930294153331),(1198,936862535235526801),(1199,981902930159935603),(1200,76171477306276165937881288),(1201,12765664862997775507482),(1202,1360119526213337102),(1203,1085463728873414795),(1204,3099395317540793450536),(1205,132505044328562),(1206,3481959),(1207,856720401243530424248489656346),(1208,8486326530506415587462),(1209,76171514195260713998024819),(1210,1135041810500395123),(1211,106390785351392678063595552),(1212,9150666051479267770566),(1214,3481963),(1215,116562259992721),(1216,428),(1217,7626493056676983223126425174900808),(1219,10551947470167238508569),(1221,8486434621845811880075),(1222,114363102224523),(1223,9298262513267900473459),(1224,126457193226355),(1225,118210990121095),(1226,1288079525166710798),(1227,1360119526280519694),(1229,1013423728900579470),(1230,76171477306276165937889480),(1232,14020088512500382261301),(1233,123709286916303),(1236,1288082823433101326),(1237,88521223381088),(1239,132506252378321),(1242,136904768413877),(1243,623997044287575753677247668339),(1244,132506252337312),(1245,1837521980254511180),(1246,3514721),(1247,3481935),(1249,37782510941179011878092822),(1250,32989308600349),(1251,120407060603014),(1252,8892172917275381571719),(1253,3416379),(1254,102814874558598),(1257,139103322103968),(1258,1414199006430904349),(1259,139103322218696),(1260,3481903),(1263,4611951761045328355370),(1265,139104932520117),(1266,118207970197537),(1267,8486515702034012422344),(1270,563016481593065532),(1272,9150593984536427307062),(1274,3416445),(1275,1121496924475826326),(1276,213310893555784),(1277,55616380669045303061651592),(1278,103371201177185291808202822),(1281,1121499123901980838),(1282,3416411),(1283,4219253764885110406635521900691482),(1284,12214525975),(1285,1139547611097473208),(1288,32989308665903),(1290,3579082731498989117472),(1292,1040432130981970062),(1293,64987437370481044064665735),(1294,15101198369),(1295,1085494515534741673),(1296,12550070355),(1298,13208413754460270542886),(1299,48384350666774),(1300,842269899086766219),(1301,932347939015483531),(1302,118211795673235),(1303,139101912785034),(1304,842274297670213779),(1305,1135030266030686301),(1307,13892812833),(1308,517946946456313882),(1309,981898531508961418),(1310,6494024117452704669832),(1311,1035930176594927674),(1314,7674750867052342616200),(1315,569518312461471699435135221875),(1317,1918659564040838266886),(1318,1918673076490464280582),(1319,3416435),(1323,409860005374984217),(1324,7785363769252576936051),(1325,13651153631026661179442),(1326,102266461053066),(1327,837765749099577482),(1328,132505379938511),(1329,13208332681418425950255),(1330,109412398870099158672826415),(1332,3984830019282997207066),(1333,103915594293390),(1334,96218677321870),(1335,7416298266895443984529),(1336,6973707030560253460595),(1337,123709085573136),(1338,56826413324833400894414988),(1339,131953543487632),(1340,1504245711217672239),(1341,2454453841690544221455374980022290),(1342,13208990287230585815110),(1343,9298276019114752237646),(1344,132506252443855),(1346,9150670557827942711496),(1347,1135039612819210412),(1349,9150666051479267565703),(1350,118211393167510),(1351,123709756670152),(1352,13651626562320493076530),(1353,12987052816778924843040),(1354,91268995047467),(1356,1657393389933035568),(1358,8855419053355559501905),(1361,114363102093451),(1362,569514684466392652439331405958),(1363,15101173920),(1364,1103501769634365555),(1365,13651108585133172252722),(1367,118209782112370),(1368,14020088505352482938909),(1369,12482633771),(1370,121510196502728),(1371,7600896313664087523350),(1375,16712106153),(1377,100617461899411),(1378,36573880323514957748928556),(1380,75264635128894884081246356),(1382,126035128903324303719358546),(1386,1121528813467541680),(1387,1080987619922919581),(1389,73752592532275843088703636),(1390,1630371792168960074),(1391,109412682498185),(1392,35063091916325800731099158),(1393,1121528813870252208),(1395,1135039612819579088),(1396,916145150349553544317935140914),(1397,6863017558368448749683),(1399,126451555287078),(1400,1288061931168702486),(1401,13356005721448121065551),(1402,1040449725517127830),(1403,12765709902292852490266),(1404,1558296054712647739),(1405,12618090910408166268998),(1409,13577312604388730871887),(1411,1085494518957400233),(1412,12987052816778052313120),(1413,1035925232752582790),(1414,12986944727088460570656),(1416,6863013050369298194547),(1418,1035951067315855456),(1420,14430126215),(1424,1035946125889749192),(1425,8486466158589753508040),(1427,1103481976277581939),(1428,9187460449436949430387),(1430,15906644173),(1431,13208413754460270772294),(1432,1135041810433212531),(1433,8265132239754171080737),(1437,1040455772629491847),(1438,136905574195431),(1439,1414180314733232175),(1440,8486430078658799058986),(1443,8486488679886492393677),(1444,891425031574052344718489616454),(1445,4462635249165255837419295248351370),(1446,9003002017000365203609),(1448,1121528814205984976),(1450,118211795427475),(1451,8264934056631018258465),(1452,10551947485560401297437),(1454,15032655897),(1455,981899081869263046),(1456,15100780689),(1457,224855966539786),(1459,1288061931168702478),(1460,1711436585662636077),(1462,1013430326641533073),(1463,127558852591655),(1464,123708950913169),(1465,9298280541962813178057),(1468,1116992773346967574),(1469,1414228695392411695),(1470,136901480063090),(1471,1035949424760234190),(1473,36574249208860685067567129),(1474,14429872275),(1475,32438948847642),(1476,11142297323721472737327),(1478,64985297241889629805297678),(1479,1360200340318011430),(1480,113261374865430),(1481,14429577351),(1482,792729753094414482),(1483,981886983751221391),(1485,1035941176207073322),(1487,37783396502006285545832488),(1489,13577366650333038387279),(1491,75264524642109967228846280),(1492,14429634643),(1494,13208386727914704134223),(1495,1558314196654506013),(1496,3039579),(1497,544757697290793403921059741836),(1498,827042477460455760500823244872),(1499,25390357139784014084825098),(1500,179771359182854),(1501,139103053611165),(1502,14020088512500852465756),(1503,123323420671523352985853984),(1505,1085494518957662409),(1507,1121523315976626377),(1510,127008022667399),(1511,1504253408134668358),(1514,15033663521),(1516,199018182058061),(1517,6936839127603273488371326264623110),(1518,127008761258150),(1520,968358042658750598),(1521,118207768879242),(1522,432),(1523,1085481871217631337),(1524,9187564043226247209074),(1525,1103484175300837491),(1526,9150593986729276547159),(1527,1135039612752502985),(1528,14429085719),(1529,118209782161479),(1531,121510733349021),(1532,297137346941367964621597106216),(1533,75264524642109965081100456),(1535,127008023060630),(1536,1540294300318351379),(1537,1121528814004502732),(1538,1121523315976560841),(1539,1288077325875019790),(1540,69521278376647796853375091),(1543,981884784526180375),(1544,1139547610493149365),(1545,59485386977857125768675234441385836614),(1547,17531343052985563827470346),(1549,66497856869814173953056908),(1550,7932820613957418115208),(1551,911193692718559914615343013959),(1552,842273746773524627),(1553,1612416766616059942),(1554,76171514199764864320528555),(1557,136904701305001),(1558,6752269527285920612497),(1559,15101173963),(1561,1040455770481967273),(1562,1558295504352829499),(1563,139100905865373),(1567,113259563843727),(1569,136905573720217),(1570,1035946125621264467),(1571,53199119357155448965939336),(1572,981898531509198990),(1574,856730677555863171585989828686),(1575,136903493353653),(1576,1139547611030405333),(1578,921139219441970303187357958226),(1579,1139547611365736648),(1585,1135026961186938955),(1588,113808983597131),(1590,1135039612819472587),(1592,9298280541962209190092),(1593,569518312424582741827056156806),(1595,10551947485560669921312),(1599,7261726632732959085979889155498082),(1601,1040455772629557383),(1602,1040449725315375251),(1603,8265132240304329556001),(1605,136904701190297),(1606,100067437764751),(1607,981897980947857440),(1608,9298140911124588765262),(1609,12322934001327489499150),(1611,34760011924705551143452694),(1612,1135039612752101545),(1616,64987511238522682488291475),(1617,205060126621702),(1620,12618036865563303231567),(1621,118211392749703),(1623,65894168840374084862853258),(1625,14094090326),(1626,224854087524358),(1627,222657211752454),(1628,123709890822301),(1629,123709018407069),(1630,13429788193594314203180),(1631,1121523314097250473),(1632,1504252308622983182),(1633,842269349062525062),(1634,1085463729074946190),(1636,8486322025257252274310),(1637,896312544523829383),(1638,1044962122311000233),(1639,1013430876330262673),(1640,1121528814205788361),(1642,8597218666330316988586),(1643,1040428282691272873),(1644,517946396431958042),(1647,1040448076048335047),(1648,7933036814230610911367),(1649,127008761233447),(1651,136904768422005),(1653,118210788909194),(1654,1035927976699158551),(1657,96218677100583),(1658,131955220553809),(1659,1008903635055517729),(1661,1040432681274695830),(1662,98967926202513),(1663,75263565195218960382132368),(1664,8523413684433464967302),(1665,8892339564757392293904),(1666,1040455773166624934),(1669,31131758528153741401669642),(1670,132506722214096),(1672,53332488618016),(1673,1085495067438088337),(1674,11437499272096421175334),(1675,127008023109782),(1676,936862535705018507),(1677,8855486620552029077654),(1680,127008760782983),(1681,1135039611141693582),(1682,1121528813870399654),(1683,1013431426086076573),(1684,123708950970525),(1686,121510666264714),(1687,1049465171377447046),(1688,72845455409661261185933454),(1690,113259361722383),(1691,12322888959833724805134),(1693,130304208887976),(1694,75264524642109966758838415),(1695,1540279456911474743),(1696,15033565217),(1699,123709756276893),(1700,576949579437753854169768378502),(1702,13824811023),(1704,56826413423925238221193362),(1707,9187559539076595622088),(1709,66527433523256),(1710,113811198722191),(1712,74962293182675219765354664),(1714,100616522227758),(1716,136351858450599),(1719,101716571013289),(1720,127008760971335),(1724,1080977166776803345),(1727,1121498024323154088),(1734,103916399558813),(1735,968374537145409671),(1737,56826413423925238221193367),(1738,1035927977571672118),(1740,9298172442926029996188),(1741,1040455770549117063),(1743,127558852501670),(1744,123709286916241),(1747,132503232192687),(1749,13577348635934797389872),(1752,1121528814205984944),(1753,132506252443860),(1756,1558296054712623130),(1757,1121528812594897041),(1758,1103505618394939548),(1761,1630362445313171503),(1762,1121523315976298665),(1764,981896331680506002),(1766,569519219266552935536223912070),(1770,136901480063142),(1772,1080981022584717456),(1774,7932924208295196278922),(1775,1049465171444646094),(1783,23575750664013640577925126),(1784,981898531710288010),(1786,8855364996965891448886),(1787,927841582420713487),(1788,1396163716999208998),(1792,1612351895497400358),(1794,8486497689285240144072),(1797,130305752514731),(1798,76171477306276163790143656),(1799,2072666),(1802,1288061932712206361),(1803,8523413690482456576143),(1804,233104854622267),(1805,1630441611157323818),(1806,569518312424582741825109966982),(1809,2103172047373022330904),(1814,124806852157619),(1816,1558365331662716954),(1820,1794172),(1822,981870491076845706),(1823,128103306305670),(1824,62871780364736984255660168),(1827,842273747646120104),(1830,945838393240854617),(1831,9150404784419448447030),(1833,13872496542763753201720),(1835,1085463728873414798),(1836,6899906541816393212058),(1846,136903225057464),(1851,1040432681274720431),(1853,8080516174183870578843),(1854,11437499272096421175318),(1861,1008926177123631179),(1865,14430126103),(1867,1085468127255666827),(1869,963872585039691799),(1871,12322888959833657655343),(1877,41875225666782005104206695762565955729),(1878,131951059410991),(1879,13356005721448120803375),(1883,1824026575072108616),(1884,1837537373954220104),(1886,6863017558368784269427),(1890,1842038771873669164),(1892,833266548458487961),(1893,114363102445583),(1894,1040445877024596103),(1896,106390084321065885076029457),(1897,932341891634380939),(1898,8523413693231168536719),(1899,30830781564451929039388678),(1901,213858971246598),(1906,123705796829329),(1909,792729753094307879),(1910,123709286514833),(1911,213858702778378),(1915,123709823811791),(1917,921139219441970303187357696050),(1918,162181455118376),(1921,136905372786805),(1922,1585329197751664657),(1923,891425031574052344718489354278),(1925,2176950012070290743302),(1929,222654258888719),(1930,1085491220019675281),(1932,623994625698017236170212327529),(1933,72845455256526777952116878),(1934,1040432681274704047),(1942,1010267275345448851108805279782),(1943,103916131229862),(1944,10551947481162623344672),(1945,123708950945937),(1947,123709823328401),(1950,10551929466763845304337),(1951,1085494517682217105),(1952,96768164479022),(1953,932356183070220359),(1955,139103322202320),(1957,1121528813870096557),(1963,118211393020039),(1964,83569393999959),(1967,1121528812259319953),(1968,842269349196734606),(1971,824254950418817166),(1972,136903493329049),(1982,136905372786872),(1983,981902378725490711),(1988,76472675437228434505547921),(1989,6493974569610130817105),(1990,72845418363038630533013646),(1993,66498483964537087903039633),(1994,39216688545572550453213186462837874828),(1995,126458200178759),(1996,66196547657538609962229900),(1998,74962293182698311858643142),(2000,62871780292669494613074056),(2004,1121498023584923801),(2006,117657945956491),(2007,7859141725703172726934),(2008,28110587807869520008265734),(2009,111829881506892948957519927),(2011,71636972158769917806723212),(2012,1135039612819316912),(2016,127008760193063),(2019,1121528813870047385),(2021,190221619183627),(2022,98967926169768),(2025,1950106471165780006),(2028,1292580925569687590),(2029,10201341985),(2033,9298122867041077305433),(2035,1135039061318017102),(2040,1135026965348057115),(2050,3874072990348069928984),(2055,1040455771018895529),(2057,986402131471908998),(2063,842273747645841542),(2064,74962256293718160435437736),(2066,14428987415),(2071,9150593984536695742522),(2074,837765747488931879),(2075,968376736571383955),(2080,120410953146515),(2081,100949475365906288218857486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28e2211c7bf1171 0xdc21c442b871e 0x27b44794445828a 0x75e16681d688af) (w 0x586085816103f9 0x47e08f869f0a2d 0x82402c81230669 0x11760ff833680b3)) (q (w 0xefa01dc1450075 0x2ec452d446787ba 0x111c06c44a38a92 0x297c45c40e181c2) (w 0x7f41ef8a4489bf 0xf7e03d8079077e 0x286a281cb9301b5 0x264c65c450583a2))) (q (q (w 0x7442828d410b9a 0x32e401c85028a0b 0x141434687e30b9a 0x174c346403983a2) (w 0x6a401d450383a2 0xf7a01dc5cd1972 0x11140b9816d022e 0x51401d8d41006e)) (q (w 0xe60e880390a06 0x7540a28037023d 0x1c0e880390e7e 0xee08c868c8073) (w 0x76010801d0a35 0xabc15882411f99 0x32e40ae85148353 0x45c4d185cf0b0a)))) (q (q (q (w 0x5140b68039000e 0x47c00e81d10232 0x1c0e88119028a 0xb640d1411f803a) (w 0x14643855909c2 0xa042238b19000e 0x11140b9824103fa 0x2e4c4c983bf01c2)) (q (w 0x740a2816d022e 0x350401c8bd50d1a 0xefc0b1811f03a2 0x25fc00389931632) (w 0x7440a2816d022e 0x35045ea868d003a 0x91200ec039023e 0x1c40ca81b3071e))) (q (q (w 0xe66a08bd503a2 0x38626a81910ab9 0x17ec0b48f8b106d 0xe447988510d9e) (w 0xea4144833f11de 0x6cc08a89750dde 0x1c40ca86ff1f32 0x74411c80e10016)) (q (w 0x35045ea868d003a 0xf742fb40e18dca 0x323441d88ed0c1e 0x38c45c80890566) (w 0x7443f081d701b6 0x2f5400e800b00e2 0xcac6a0868d007e 0x19841e0858a823f))))) (q (q (q (q (w 0x38c04482b308b6 0x2dbc476414581b6 0x2f943bc883b053a 0x146c148825e82bb) (w 0x35340ae416393be 0x5765f2878f02c6 0x28f41bd838f0265 0x57445c8823049e)) (q (w 0x11e40a2840307fa 0x1f1c39a811f11de 0x77c4c08be5105e 0x23440e882e911d6) (w 0x2f5400e800b00e2 0x23946a0868d007e 0x51c2a88516823f 0x2fdc2c4811f117a))) (q (q (w 0x384007892d0d1a 0x2f5400e800b032a 0x42c5378bf6823f 0x1a34070811f0282) (w 0x38671c8d4117aa 0x1bfc0d981150ddd 0xff42a7811f80e2 0xefc01f80db01b2)) (q (w 0x1c403284211f32 0x35045ea868d03a2 0xfc60e40658dca 0xc5c0cf40d997ee) (w 0x135465080d90362 0x744032800b0216 0x35045ea868d003a 0x38471c89c70dca)))) (q (q (q (w 0x214032c01d17aa 0x1cfc47881d4810b 0x11a2032c065010a 0x256c65c408592fe) (w 0x36669485cf0b22 0x12b2070cb610e7d 0x13242894133954e 0x57615488b8828b)) (q (w 0x11bc0b1c3c11221 0x5a603288e511d2 0xe9c4c087eb1c61 0x5a428984b100ca) (w 0x6562fe883682d3 0xc240cfc22d0ea9 0xb7418186b7066e 0x65447986a9029e))) (q (q (w 0x272c4fa878f02aa 0x159445e86fb17ca 0x2d5447a8123028e 0x11bc35684c90c7e) (w 0x55c47488d117aa 0xe9c47588ed12fe 0x1a3402588ef00ca 0x6560b48d410936)) (q (w 0x19e41c7893900b5 0x31445aa88f50aca 0x45c47488d103a2 0xe9c4758bd50d1a) (w 0x137447541b180ca 0x6dc0688c1c8367 0xe3c0d98bbb00b6 0x6540d8813d0572)))))) (q (q (q (q (q (w 0x74447583a711de 0x125424d8065003a 0x12c5ea897f022e 0x3460b4868d1a82) (w 0x53a0cac6910e61 0x1d340ea414f8d52 0x34424c81b18fc6 0x8c28940d182d2)) (q (w 0x6ce54683d702d3 0x7542e681d79972 0x164a12fc1d11a82 0x7442e681b31972) (w 0x2a445c41b381a2 0x2a147058e568523 0x263452e42a98152 0x97c05482af0562))) (q (q (w 0x23bc51281ff01a2 0x11a423583c10552 0x97c3fc884f0152 0xaa647688f301a2) (w 0x22f2181cb8512e1 0x19cc477830300b2 0xf4063834d0c42 0x5040858c1d02de)) (q (w 0x2f5400e81d10ec6 0x1fe44278be50f1e 0x22e447688f304be 0x82468a874680b3) (w 0xc0c0b788bd069a 0x740e881410216 0x2dec4b840c79172 0xacc5c488bd028e)))) (q (q (q (w 0x31c005807101be 0x1e3c15488b900b2 0x1bec5f289cb0ef2 0x34412f801d03a2) (w 0x19447488d117aa 0x2a02cc1b311da 0x16401f8fa1183a 0x740e881b317aa)) (q (w 0x1a3202cc0d104be 0x34412f805901c2 0x31e0688a1c80b3 0x38654283bb0fb5) (w 0xac428d80a117c1 0xee459781ff0782 0x18c445c80e111de 0xd04314824f04aa))) (q (q (w 0x350400e85d90826 0x1bec40d88f311d2 0x239447687f9109e 0x34403280c711a2) (w 0x1d1a070c03b00b2 0x3e2408f41b38282 0x10e41208b9703fa 0x10040b980e301b6)) (q (w 0x3440e8851b07d6 0x2c03880650b22 0x7402c803b0366 0x97e6a080e10cee) (w 0x33f4044883b1171 0x57c07180db0566 0x243a154c071022a 0x26043f588e90962))))) (q (q (q (q (w 0x2e5c06d803f1642 0x22f415481af02ee 0x2c038825f028e 0x7446a088e511da) (w 0x164433b80d1003a 0xec07081b300ca 0x3842c885cd00b2 0x34403281d100b2)) (q (w 0x23bc34885b080b3 0x2eec7c688f50e62 0x3e8401e803f03fa 0x2f5434681d10146) (w 0x2a070c55f1a82 0x164416f80e10366 0x7442e9868d003a 0x5bc6dd8fa884bf))) (q (q (w 0xac60a0810b16aa 0x38403a8f6918e1 0x24e47af82b10016 0x2f5400e895f1776) (w 0x7442e9868d1a82 0x1d4445e40e184be 0x1b4c0918147069a 0x219460e8795148e)) (q (w 0x3847028b7f007e 0x35045ea801d04be 0x3860e885d30d1a 0xd345948ddf0da5) (w 0x48c0a388bd0ea2 0x14b212fc01d148e 0x42c5aa851714de 0x35045ea825f0282)))) (q (q (q (w 0x4147c9425f8d1a 0x42c5aa8517077e 0xf0453e42b18282 0xc0e28b851b1552) (w 0x16c1928c370ddd 0xc0c0b2815f0d9e 0xf42ec87f9109e 0x1d8c0388fa101be)) (q (w 0x97c4af82b10016 0x23b46a08bd5003a 0x174c46880e10d1a 0x194068805903a2) (w 0x45c06783be82cb 0x7f40db8dc9050a 0xf401f86ef023e 0x1d8c0388fa101be))) (q (q (w 0x2f5434681d10016 0x2e5c06f40cf9a82 0x1c402d86ff0dde 0x51c15488bc84bf) (w 0x2e5c08f430383a2 0xfac20080e301b6 0x1c412f83030a36 0xb7c0d9800b019e)) (q (w 0x7407081650bc6 0x23446a08bd500ca 0x3442e9868d11da 0xb5a02cc05903a2) (w 0x23a40a085170962 0x16402588e500ca 0x74453782b10abe 0x3502067c10b0282))))))) (q (q (q (q (q (q (w 0x740e880cf048e 0x33e0a089e50282 0x73a070c9671171 0x26c39984b11d26) (w 0x23cc32689811106 0x2254477411f91d6 0x23d41d3811f1196 0x157c2c889491776)) (q (w 0x19447488d117aa 0x16402580c711ca 0x12c40b18512823f 0xe9c47288e91106) (w 0x31c4758cf500ca 0x22e20b1c0590096 0x6ec06f816599fa 0x6dc2b28b97022a))) (q (q (w 0xae41c78163190e 0x3440e888eb074e 0x69403288e911a2 0x74067800b00e2) (w 0x31c08f8d4117aa 0x30dc12f4163917a 0x45c0b7805b063a 0x51c616851709c2)) (q (w 0x2f54068806503a2 0x33c063800b1a82 0x58c0d9c11f003a 0x19c45cb8fb682c7) (w 0x10aa0dbc2cf1e36 0x6ee0d7805b02ee 0x6ec08a82ff03f9 0x3440e88163036e)))) (q (q (q (w 0x33c005807111a2 0x31c6a08bd5003a 0x22f402c8065023e 0x2b6c0a241638366) (w 0x6ce16688b8828b 0x113c318864b14d2 0xc740b78145077e 0x30dc0fe8413064a)) (q (w 0x37c01e803f0502 0x5dc5cb838f01b6 0x7440d7806900b6 0x19447488d101a2) (w 0x1c402c804b11ca 0x2f5400e80cf0016 0x58c08f80c71a82 0x33f4044874480d3))) (q (q (w 0x57c07180db0566 0x1c446880d103a2 0x350400e80cf0016 0x31c5ea8069022a) (w 0x38c1208172828b 0x1afc06f40e3807a 0x30dc0fe86ef0512 0x146c1ee83bf01c6)) (q (w 0x16406881d1028a 0x74067800b00e2 0x45c08a811f1a82 0x1660638bd500d2) (w 0x7f41df82851f29 0x36c06f803d007e 0x45c02c8c87172e 0x1c408f8069022a))))) (q (q (q (q (w 0x31c5ea8d410016 0x344032801d03a2 0xb6401dc03b019e 0x4541cd81ac807f) (w 0x51c270851680b3 0x6b408b8d510dc2 0x29d4005819304c2 0x7440fd8079073e)) (q (w 0x2f54346803b003a 0x30b2032c03f1a82 0x1646a88069828e 0x203a03cc1d10076) (w 0x2afc47940c785a2 0x31c477803f048a 0x1940fe868d007a 0x1ae40e88bd51a82))) (q (q (w 0x31e01f88f5077a 0x1c1435c81171665 0x33e5ea83a30d1a 0x2ccc0d3855f08ad) (w 0x3504346803d03a2 0x38c15488ec81a3 0xefc45e83fd07ba 0x23d403480d1022e)) (q (w 0x1e41c783a3018e 0xfc004806503fa 0x2f540c980591a82 0x38e0e8803b0d1a) (w 0xe44f6803311d1 0x1b4201cc8ef007e 0xe447983650c3a 0x6ac1df80e30082)))) (q (q (q (w 0x31c06780d1022e 0x1e41c783a311ea 0x7f4004803f1a82 0x1a345ea819300b2) (w 0xe603281d10076 0x82447686e11291 0x74403488bd10c2 0xfc6a0868d0076)) (q (w 0x10642988f4807f 0xefc2218c870746 0x5d44778117007e 0xacc168824108de) (w 0x18c51e88b901b6 0xf401c824f04c6 0x7440c9805903fa 0x35045ea868d0076))) (q (q (w 0xf40b6403980ca 0x504085805903fa 0x74401c800b031e 0x2f54346803b003a) (w 0x124201cc0651a82 0xf41df81fd05f6 0x63c0a0810b14de 0x1c403d800b183a)) (q (w 0x2f546a080650072 0xec00e81d10d1a 0x740ab8118803b 0xf65b0801c8073) (w 0xaaa01fca1d0039 0x239439688e902f6 0x23d401f8499094a 0x224401e87e5114a)))))) (q (q (q (q (q (w 0x224479b801d0072 0x36201cc01d0072 0xe40ea85d30dc2 0x760e8803b003a) (w 0x7d42dd82730de9 0x2e7c3d886590cb6 0x196201cc69d0c7a 0xe4241888f0dce)) (q (w 0x21241a8834f0d82 0x19046ad89f5105e 0x32ba01cc5270df6 0xee0028ecd07ca) (w 0x220a01ec10b02e9 0xf5201fc40517e2 0x19043fb8959161a 0xe4c07783b680c7))) (q (q (w 0x1961ab87550f26 0x19418783110de5 0x1a6428f8ae080cb 0x1ea41e94069896a) (w 0x26c65a407993f2 0x22481a8336818f 0x33e5f2879f0f1e 0x34600980151095)) (q (w 0x14e0298055115d 0xcda06cc139066d 0xb1c45c40db85d2 0x3be12e88b881c7) (w 0x22e208cc9c91171 0x71c474411f997e 0x2a2c45c4141874e 0x51e02981ca828b)))) (q (q (q (w 0x5402684330971 0x1e7c3c487dd07e2 0x24544c08a27080a 0x37ba0afc6f90442) (w 0xfc41b44163802a 0x1e2433387dd15f6 0x21a46dd416d9302 0x5d666288b882e7)) (q (w 0xa1a0d3c6191171 0x40c04b81cb00aa 0x26fc5e784751952 0x199c09b87570fb2) (w 0x2f943fc80c10f12 0x83a0d5c3c91152 0x253448a41b78ed2 0x25c0c183b28377))) (q (q (w 0xd4410787670e42 0x1e3c1748e7d066e 0x5ec2c741d597ca 0x9063ec886c8443) (w 0x36a122c8392041 0x3cf444040db8272 0x2d8c4dd4247918e 0x9760b6803110d6)) (q (w 0x260412e87eb1f95 0x33616380cc84bf 0x98648b8ced0061 0x9ce47e871b1255) (w 0x34da140c6910d91 0x2f3c6008417176e 0x12ac1e4893f08f2 0xaa638c8102850b))))) (q (q (q (q (w 0xcca163c4830ccd 0x1f1c4778877094e 0x3ab414e81ff1302 0xb465f287791172) (w 0x234a16fc77f1185 0x22ec391825d0cca 0xc0e4c087eb118a 0x4e43d980310375)) (q (w 0x239c4c087330606 0x40608088728607 0x33ea18bc7b312dd 0x1cec63b43338352) (w 0x17f401c433f8aca 0xd8478e403991de 0xd967ec8c0686af 0xda64748f3111c9))) (q (q (w 0xcca1d1c6171971 0x152a156c21d055a 0x108a199cd1108a6 0x22415643a9844a) (w 0x1ccc20281cb0246 0xa3c2ca43b79302 0x172477785b687a7 0x2604399827f119a)) (q (w 0x2c241ea88bc87af 0x26f4586833307ae 0x10144c087330396 0x1bec50283a711d6) (w 0xad446743d387a6 0x1014199861b0aca 0x23ac4c087330396 0xf4e1e988e8856b)))) (q (q (q (w 0xf5646884bb1869 0xf4c00e88e711d2 0x1efa1e9c6fb140a 0xf4e1e988b9074e) (w 0xf4c00e83d511cd 0xf4e47486fb140a 0x27e420988d70e39 0xf564c0873304fe)) (q (w 0xb5a1ebc3d30bc5 0x238454985a514f6 0x3fc458685650f92 0x6ee0dd81870302) (w 0xf4c0dd83b70569 0x26044de86fb140a 0x6ec3df42b587ae 0x26044de82b51172))) (q (q (w 0x23520ddc3d307ae 0xecc4758af708a6 0x28140c388bd0272 0x7447388f30df6) (w 0x22e215ac28f004e 0x178c47a82b50e92 0x7447388d1030e 0x6ee47483d30376)) (q (w 0x22f464787e50bd9 0x48c04488b9055a 0x11444ac88d30f7e 0xad646881870376) (w 0x12a435789ab0ba5 0x22f464782b90bda 0x48c04488b9055a 0xad44ac88d30f7e)))))))) (q (q (q (q (q (q (q (w 0x16d422888d1030e 0x12a42e942b58376 0xf5e0e8840707a7 0x131215ac1bb056a) (w 0x13a400187cf1412 0x104c61a8db911ae 0x22404d88b9055a 0x25644698f310246)) (q (w 0x1ccc13f88d1030e 0xad437d8981140a 0xe47481bb07ae 0x2a0481741bb91ca) (w 0x122c0c38afb1776 0x239c4c083b70fba 0x56c5ee8d050782 0x340c234415b843a))) (q (q (w 0x239c366840b04ba 0x22404a808f1a2e 0x25644698a050246 0x23440c385e10df6) (w 0x6ec0ad88b90006 0x102c343415b8bbe 0x234c50280890d9a 0x61c02588e70df6)) (q (w 0x56e0dd815b11a2 0xad62f0804b0605 0x239415a84970451 0x56e371800302b6) (w 0x1e0a114ca0708d5 0x178a178c2f11e26 0x12c0dd430382b6 0xf7e3ac899487bb)))) (q (q (q (w 0x2dc41f2c12b1121 0x21dc2ea88eb12b2 0x22e41ef808f11ea 0x23441ee88e7044a) (w 0xc0c0dd832b0bc2 0xcfc475415b82b6 0x89645e88f511e6 0xcfe1bf8cbb1149)) (q (w 0x1d3c4e58a0513ea 0x2fbc45e88f518ee 0x56c4738303044a 0x1f9a112c3dd11a2) (w 0x23cc47581390a4e 0x8942378497117a 0xf7447388d1030e 0x25920adc15b0376))) (q (q (w 0x17e423581ff0112 0x56e0ad88e88377 0xe3c38480c30345 0x28c341813f02c2) (w 0x23ac29382290ec6 0x274c79f868d0166 0x22e424d8ecd03a2 0x7447384bb00da)) (q (w 0x40120b0c8f311a2 0x1cd436286c102aa 0x1fb4424885705c6 0x149c07b88470946) (w 0x12ec5ae88eb0aca 0x556349801d11ce 0x1744448855f1705 0x58447a81551132))))) (q (q (q (q (w 0x7441d388d111e6 0x126c474801d11ce 0x239451b832b080e 0x23aa0aac15b0006) (w 0x102c02f8af71132 0x6f423584690782 0x1cd43f580010112 0x23d45f289810ef2)) (q (w 0x5541d388d10bc6 0xcac51b806d1172 0x23a400e88e70bc2 0x56c47284070936) (w 0x3c6c21f405f8006 0x174a036c0a9059a 0x126c03641558936 0x144476583b280db))) (q (q (w 0x23cc0c388eb0a4e 0x22f409c815511a2 0x23a4472849b00be 0x74400e88e7080e) (w 0x1c92001c00302b6 0x14d42e4405f9dde 0x13d402d406380c6 0x145c4a482b109c2)) (q (w 0x974473415583c6 0x22e409180951a2e 0x17844698959076e 0x239a0adc18708a2) (w 0x22402584690caa 0x61c4c088d30fd6 0x54290807882c3 0x138c37c81cf07e6)))) (q (q (q (w 0x10bc5f287570f36 0x12ec4c087eb0a9a 0xc6402d4079838e 0x1cdc1a18ebd14e2) (w 0x73e0ff873680b7 0x25243578cb902a9 0x224447388eb0fca 0x261c09c8063071e)) (q (w 0x1d5c09188bd0572 0x2f944ac83a9191e 0x23441d388e911ca 0x56c22882b480c7) (w 0x55646888e911d6 0x23c539415b80c6 0x23442ca88d302c2 0x4e402588e682c3))) (q (q (w 0x89645e895903c7 0x23a4031815b02c2 0xe9c1da406391a2 0xf20adc063003a) (w 0x42c0b387091d92 0x11943b1897f0192 0x2bec47a83c108da 0x23ac43f85270aca)) (q (w 0x239c0e888f31a82 0x224420585cf003a 0x48c095855f0d9a 0x1e40a087dd0fd6) (w 0xe9c2f085951302 0x74473859303a2 0x23cc0ad88e900c6 0x23ac29386f8807b)))))) (q (q (q (q (q (w 0x23d203cc01d11ce 0x4e403c89d30dd6 0x239c0ad803d117a 0x23cc03181d1003a) (w 0xf647483a711a2 0x250a031c3a70751 0x1ca47188db90fa6 0x26c04b812f0272)) (q (w 0x260446989590fd6 0xf44728063117a 0x18e46883a711d2 0x23ac42c82db1429) (w 0x1f9475788f480f3 0x1c7440285db00f2 0x4c443b88911e26 0x23c04c80950256))) (q (q (w 0x1bec46989591036 0x1784013804b11ce 0x23bc46888e9007a 0x18c11280630006) (w 0x7da031c8e911a2 0x19c0388fad1e5e 0x297c50c82ad19fa 0x19e054821d055e)) (q (w 0x2bca03cc597199d 0x178c40388f50bb6 0x141c04d80970e52 0x206c22a8e310826) (w 0x1bec3ab87dd0fd6 0x17844728be51302 0x23bc1d388e9007a 0x18c00e88e70006)))) (q (q (q (w 0x142c25e82f08193 0x2e1c34181bd0616 0x178419580270002 0x1cd43bc801d11ce) (w 0x56e4c087dd17ca 0x16fc08b855f10a9 0x10ec237897f084e 0x1444044846b08da)) (q (w 0x56c45e81390766 0x1a346a088eb0a4e 0x1fdc474867703a2 0x59e00e88e70c82) (w 0x14bc43b8b711121 0x9c0ad8001011e 0x1cd43bc85e10656 0x600e88e717ca))) (q (q (w 0x274c05c80b70081 0x2242020c1d110ee 0x266c5b883c110f6 0x4e41d980890082) (w 0x1f740b38001117a 0x23cc47780c91302 0x239c47483a711a2 0xc01e8063003a)) (q (w 0x11c42b985c48003 0x1d5c3e3827c8007 0x101a01ecbe51302 0x2020c1d11e2a) (w 0x1da410840638db2 0xf200bc22b002e 0x307c5e7403d88f6 0x5c4b240b7886e))))) (q (q (q (q (w 0x16cc0c1817f132e 0xcac2ca83a91a9a 0x2f943bc88e50bc2 0x229411d88f4802f) (w 0x239c5e18bf70b0e 0x2e6468855f1526 0x2c243da8531177d 0x8c40d040c98006)) (q (w 0x1dac76286c31a2a 0x1a4c5b4849d0192 0x18c47a40c985d2 0x1cbc00b88bd0192) (w 0x1fdc42488570ff2 0x234447988e50c82 0x7f2064c8eb0bc2 0x50c0108c470e12))) (q (q (w 0x7fc2fc83e91daa 0x35344cb89650566 0x23442ef8595160e 0x38e2010cbe50ef2) (w 0x12fc1e581d5093a 0xba409c8d3f1006 0x7447389810fba 0x8441328efc82b7)) (q (w 0x105c1e183cb0206 0x56415d82b7081e 0x33d44cb8c9312ca 0x16540108d4d11de) (w 0x3504293815b117a 0x74473868d17aa 0x1f1c3bc80c903a2 0x23ac472898117ca)))) (q (q (q (w 0x42f088d111e6 0x3c28c800a8043 0x3c6436040c99906 0x23d43fd86930322) (w 0xf0428484b10db2 0x11bc3c480b90376 0x1de43fb88490fba 0x19044c089250a4e)) (q (w 0x32400588e717ca 0x3c2ef85951906 0x144476540b991a2 0x21642938c0708de) (w 0x2f943ab804b11ce 0x22f447588f30042 0x23cc00080210172 0xe3c34140b991d6))) (q (q (w 0x143405f81b902b7 0x1f740dd83c107b2 0x16545f289810ef2 0x7447381d10bbe) (w 0x1b424e88b882cf 0x22f436c82e911ea 0x3b34005810b02ce 0x2f546a085270936)) (q (w 0x74400e88e70d1a 0x4010800f0172 0x2e647588f311a2 0x40c04a81830395) (w 0xf042868509026e 0x11bc241847f0376 0x23cc475852710b2 0x6862ca89810fba))))))) (q (q (q (q (q (q (w 0x25e45fb84cf08bd 0x6440b3849512fe 0x6843468bd50216 0x177c11f800f005e) (w 0x21dc5f287570ef2 0x1fdc47985271e0a 0x59e47588ef0c82 0x22f42888ce301b5)) (q (w 0x2f94293878f02ce 0x23ac05c823f11ce 0x177c01088d111e6 0x8600082390002) (w 0x101205cc1350399 0x1ca2063c79f018e 0x59e0638135025e 0x73455b8b611a69))) (q (q (w 0x23420d0c9810e66 0x6e60008239002e 0x188a0ddc5810081 0x23444b281ff1072) (w 0x2f9445c87791a9a 0x177c36c81bb048a 0x8e40dc80210002 0x1cb454041b98002)) (q (w 0x6e4010800117de 0x12645b641d580c6 0x954357894510ee 0x2f943bc88d10d1e) (w 0x75412288ef1172 0x177c000802100c6 0x6e600082390372 0x22640eac5ed16f1)))) (q (q (q (w 0x1b6447a89d5114a 0x2344010800105d2 0x6e45f28735117a 0x22440f4887683ef) (w 0x8460bc8e151022 0x7de00081f70471 0x197c21785a10581 0x1fcc239877d0af2)) (q (w 0x8961a88ec50eb6 0x39f43ff81231965 0x13a425882250453 0x275452d83910726) (w 0x1a3c0128633177a 0x14f417486d911ea 0x234401085b50002 0x20bc45e88e511e6))) (q (q (w 0x26043e3864110ae 0x1cd43fc836d0e5e 0x7dc47781b917ca 0x20f20fbc0010472) (w 0x2bc445242258152 0x239c09c80ce8457 0x23d424e88b90096 0x7dc00782e900c6)) (q (w 0x6e445e88d10002 0xeca031c0010472 0x83c316801306ee 0x1c942bc8765085e) (w 0xd4427487f301b6 0x1d044be8ec50e5e 0xe4c3fc86b70b62 0x9470c86330722))))) (q (q (q (q (w 0x1a3c17481a50d26 0x23cc2c988f511de 0x178436c81bb11a2 0x842da80010a7a) (w 0x22f400e88e70272 0x1f8a010c1b900c6 0x18e0e8874d199e 0x1c941d983cb1db5)) (q (w 0x8d415f80910fe2 0x368441b8a9910ee 0x26fc418813908de 0x8411c40919c32) (w 0x170445c40018002 0x18a446b84f88043 0x25644698011115e 0x6e6314822f086e))) (q (q (w 0x37ba0ddceeb1171 0x11b4024840b11ae 0x224228828f1476 0x94c31d862a8093) (w 0x83e0a98eb883ef 0x8ee21686350cb1 0x9bc202805f1c45 0x18a44a9805706ee)) (q (w 0xc3c3fc884f086a 0x91636c83a680bf 0x49212ec8d10daa 0x9bc20281f5024e) (w 0x254c02f805706ee 0x1fe442784350c52 0x8bc707405f861e 0x9dc41584370862)))) (q (q (q (w 0x1fac47a830f00be 0x10d437d881b1302 0x13a092c7f9109e 0x10143cc80eb05c6) (w 0x10d40928245009f 0x23d447688d10f2e 0x43fc884f0ca6 0x181472686c6824b)) (q (w 0x12c4076872703ea 0x1a0409180110d2e 0xdcc20281cb0812 0x254c02b837704de) (w 0x212447688d10c52 0xdb44c087330c82 0x1e5c37d881b0ff2 0x32f4298882884cb))) (q (q (w 0x34443c4842d07ee 0x1b2429f81b8855b 0x1c1c36c869111d2 0x18c413b82ad0abe) (w 0x194c468838f04ca 0x206c4c087eb11ea 0x1702132c7970df6 0xae4202809f0246)) (q (w 0x23446e188b9048a 0xabe3cb86fb1036 0x13e2158c24511e9 0x1e640e5801105da) (w 0x2f64158840510b6 0x994157825d055a 0x1ccc32988f311a2 0x206c5f287351302)))))) (q (q (q (q (q (w 0x43cb81250df6 0x1fa4472412591ea 0x72c04486870db2 0x18a44a9840b06ee) (w 0x206c4c0873311da 0x23d212ec7970df6 0x1a1c1a342659c1e 0x14f40dc840b0c4e)) (q (w 0x9140e5808904ca 0x1ccc32988d104ba 0x1bec40d89810fd6 0x23ac47a80010f2e) (w 0x33cc0304125824a 0x22e412780890c0a 0x1a0c42d81cb009e 0x26043998125048a))) (q (q (w 0x447688f311a2 0x1944191404f91ea 0x13a41ea41258112 0x239471883c51b72) (w 0x1bec40d823b0fd6 0x17a400d8641105e 0x1fe442788ed0bfa 0x23a43cb82451302)) (q (w 0x6c54a81248037 0x9140e580890782 0x17a40ff89810e66 0x1e5c3fc884f0bfa) (w 0x207c36c88d111da 0x23bc3fc884f0f2e 0x447988f5009e 0x22f45f985ea8037)))) (q (q (q (w 0x22440fa8ec5045a 0x14e44738eb71d72 0x1b0c36085270a6a 0x15cc2b78393158a) (w 0x234438886f11342 0x190442b88490d26 0x27b2027c7f9109e 0x4960c183751f62)) (q (w 0x170c360856f1589 0x49420281231c9a 0x13c04f8639001a 0x2da442487f711da) (w 0xb8c32088570d26 0x193a027c4b111a2 0x5e41ba89ed09d2 0x1b943714125830e))) (q (q (w 0x395c6b08e0c8373 0x22e443b8f67059a 0x2244728d4d1022 0x1b940dc85a90396) (w 0x4940e5808911d6 0x21242ee844d009e 0x1b2447687f9109e 0x215c34984090f2e)) (q (w 0x2344479801b0c82 0x13e00089810e66 0x1a3c729863300bd 0x206c3cb804f11de) (w 0x234432086fb1092 0x1a4c372800111da 0x229200dc8f30036 0x11aa027c8911132))))) (q (q (q (q (w 0x52c04f405f94c2 0x52e2ce88b8824b 0x72a0dcc01b0471 0x2584343425d8e66) (w 0xfa156c4971a46 0xb343d3403f8aca 0x1be03787b2855f 0x234c4c087eb0665)) (q (w 0x31a43db42b191ca 0x220a15ac5651386 0x175429a8531090a 0x256447a88710aca) (w 0x6c2f188e910d6 0xade46883a711e6 0x4ac15ccf371121 0x157c39487d3098a))) (q (q (w 0x36e404b80ed09d2 0xe9c4728c8f1c62 0x23a44ac88d30022 0xafe4c087eb11a2) (w 0x2a160c5e30559 0x109c4738aaf19c2 0x1ec03887a5117a 0x2dc406f88910bda)) (q (w 0xacc05d887703ce 0x20dc4528dab08de 0x178c47a837f0c66 0xafc16088ef0bfa) (w 0x1fac39a82b711d6 0x22441788570e66 0x234c320898117ca 0x6c47483a712b2)))) (q (q (q (w 0x447688f311a2 0x4dc301401b8372 0x20d41e4845501ca 0x1fac3ee87c70e66) (w 0x14ac3e540bb9302 0x6f404d80971152 0x74473854d050e 0xf246dc8413179e)) (q (w 0x196206fc01d11ce 0x37a0dcc6350866 0x37e4c087eb0f8e 0x79e475887f0101) (w 0x19ca143c58d111d 0x23bc45c849b01ce 0x2f6c2fd85fd012a 0xa1c2b285631306))) (q (q (w 0xf041e383cf0966 0xecc4018d3f0112 0x79c45e81390482 0x1f743f580df11ca) (w 0x19044c087f91092 0x447688e9074e 0x23cc47585271a82 0x39e00d801d11ce)) (q (w 0xdc0f987091211 0x34dc040846f19ea 0x1f1c09181bd117a 0x7444c088a91006) (w 0x149c6a0868d11da 0x239447388f311d6 0x42c9801d1f2e 0x2a452f41f38036))))))))) (q (q (q (q (q (q (q (q (w 0x36c0ff82091172 0x239c6a088ed11a2 0x79c45e800f003a 0x2592120c0010036) (w 0x11ac45c80890412 0x5f2143c49b12ba 0x78427589830372 0xa1c47780390bfa)) (q (w 0xf041e38d3f0482 0x21243ee872f0ef2 0x2f9440187f7105e 0x234432089810ff2) (w 0x23ac2938d4111da 0x39c00e88e711e6 0x6c0f981e7117a 0xe9c06f40398002))) (q (q (w 0x239447688f311d2 0x207a06fc0010036 0x213c11c80e78f2e 0x37c2c280410ff2) (w 0x4479801d1f2e 0x10601c801b0b26 0xe9431980bd0cb5 0x74443b89d311ea)) (q (w 0x12cc2088488817b 0x32e4441854b07de 0x26043f585b50abe 0x1e447a83a500c6) (w 0x23bc2fe80bd016a 0xe9c320882f07ae 0x7447381d111d2 0x23b400d859311e6)))) (q (q (q (w 0x10422880390002 0x1e42c2806280f3 0x6c2c980390082 0xb346088bfa8037) (w 0xd7457182ff03fa 0x9343f040398c1a 0x26c05c40398072 0x1e61ad82f68083)) (q (w 0x186405ccdbb03f9 0x37e1118670817b 0x5f659e8b310a2d 0x2c820dcc5fb00c1) (w 0xb340f641e1898e 0xd7c57541e78fc2 0x1f1c491879e83db 0x177c01c41f39302))) (q (q (w 0x14ec15e80c68073 0x906166867e818f 0x2a720dbc22d036d 0x119a126c5c70f92) (w 0xa1e28b851b098e 0x39f40bf81b7066d 0x11040da41b785d2 0xaf635486ce856f)) (q (w 0xb062368ccb1991 0x3b418986011495 0xdf4340867d07f6 0x1cd43fc836d109e) (w 0x130a166c12317ca 0xb6e340867d09d6 0xbde48b803f1261 0x176413782590599))))) (q (q (q (q (w 0x4d451c82e919b2 0x14c43dc4259880a 0xb1e29a82c6859b 0x2a624d80a91a61) (w 0x3ac18582f10395 0x2e1c34184050e66 0xfd42b842f19302 0x6342258e011082)) (q (w 0xbac0ff8def0e52 0x14f400780cf14be 0x1fe442786410fee 0x22451f8053051e) (w 0x114446d879f01a2 0x4bc5dc83d085ff 0x2932181c139026a 0x264187c2eb05c2))) (q (q (w 0x1fe4397879f066e 0x72c02a8c928667 0x7645314055812e 0xdce26a878c83b3) (w 0x2ed20ecc1d91b85 0x2ac21bac5b70f52 0x172a1bbc6330aee 0xdf624b8a8f16e6)) (q (w 0x22e21d2c74d1149 0x2b445c42138426 0x87e10f88b8815b 0x22e2057c28f015d) (w 0xa3c16942cb8596 0x98e13188b885a7 0x22e210ec21d1171 0xa9445c42a7854e)))) (q (q (q (w 0x2ae05588b8854b 0x22e2151c2a31171 0x85445c40a18142 0xb2616488b8842b) (w 0x22e2162c2c51171 0x28ac45c42a18542 0xede3e888b88753 0x22e21e1ca6b1171)) (q (w 0xa3c4b843c794da 0xf561478d008797 0x22e21ecccd71171 0x2e5445c43dd9b4e) (w 0x10066b788b887df 0x22e2201cd8f1171 0x395c45c44179aba 0x108e72088b88843))) (q (q (w 0x2fea215cd491171 0x39ec45c442d851e 0x10c67b388b8885f 0x22e2219c28f1721) (w 0x1c3445c443b9ec2 0x110e26c88b8887f 0x22e2222ce971171 0xa3c585418b8316)) (q (w 0x7e147801e888f 0x22e2225c28f129d 0xf9c45c44559b8a 0x115e6ee88b887cf) (w 0x22e222dccd51171 0x3c445c445f954a 0x119e41088b881e3 0x22e2238ca1f1171)))))) (q (q (q (q (q (w 0x333445c448390de 0x122638b88b8890b 0x22e2245ced31171 0x39dc45c44919112) (w 0x127614788b2892b 0x22e2251ca291171 0x30cc45c44a589ae 0x12b62fa88b8894f)) (q (w 0x22e225acd9b1171 0x262c45c44b99622 0x13263a588b8898b 0x22e210dc21b1171) (w 0xc8445c44cf9986 0x135659d88b88643 0x22e2066c0cd1171 0x309445c412d825a))) (q (q (w 0x13663bb88b889af 0x22e2147c28f05a1 0x33c45c41a98352 0xb4667b88b8819f) (w 0x22e2052c0a51171 0xbfc45c435786ae 0x79e0f388b885ff 0x22e2054c0a91171)) (q (w 0x7b445c40bd817a 0x12602488b883db 0x22e2160c2c11171 0x1cf445c42418482) (w 0x1b603688b889bb 0x22e2112c2251171 0x19c45c42af855e 0x13a600e88e680cf)))) (q (q (q (w 0x1b3a183c4bb060d 0x1eaa27ac61318ae 0x99c2e744f98a56 0xefa133c1d104f2) (w 0x9f213cc95f18a2 0x4c785450388fa 0x141660380db0f66 0x17ac3a085fb19cd)) (q (w 0x146c28b83c10962 0x2f943c783370246 0x21da283c7f9109e 0x24e2281cb610a06) (w 0x142e2e985cf12aa 0x145c39884f312e5 0x74469380628a1b 0x33d441688e880c7))) (q (q (w 0x3438f451591ea 0x12f420580511bde 0xe9c57c822f0766 0x7447585650272) (w 0x11444c087eb09d2 0xa4405a88e911a2 0x26c17c422f9a82 0x23ac47790430272)) (q (w 0x14664c087c709d2 0x148647483a7007d 0x14ae15e8c030da5 0x14da054c1b30151) (w 0xefa1d1c1eb0746 0x1920f0c93303c2 0x1a42dc8525045a 0x4e440180db0ffe))))) (q (q (q (q (w 0x1a340ab84e911d6 0x2f943c7864110ae 0x1594158406585d2 0x23ac47483a711ea) (w 0x23a4293816c80d3 0x1b4a0b6c8f311d6 0x3da40fe42b189ea 0x145447544f5912e)) (q (w 0x23ac2b281408a2b 0x3df46458fa88a5b 0x7f41b185368a5f 0x1d5c02a81668a73) (w 0x14ee4c087c717ca 0x28da29fc0630b25 0xa4443b454980c6 0x23a44e182b5090e))) (q (q (w 0xad647588f511de 0x236409c82ff0f65 0x239c5f2875711ba 0x1d5c12287b285ff) (w 0xf8c0b4454b97ca 0x14f470741699956 0x224409480ce8a7b 0x2344174800b06e6)) (q (w 0xbfc0b4c00f02d2 0x1a6c116872485ff 0x1ecc06d87ff1db6 0x23d43cb844d03ee) (w 0x2f943c787570656 0x8b617486fb1036 0x14f4116813b019d 0x5a447382ff05d2)))) (q (q (q (w 0x83c25540cf801e 0x23bc47286330a76 0x1fdc47688eb11ea 0x14f409dc641105e) (w 0x2a42067c0cf11a2 0x23b447783a704b2 0x33c17487f906da 0x67c3ff40cf91a2)) (q (w 0x13a45f2878f01b6 0x1a4c0fb869b05d2 0x176433e86fb1036 0x38e417487f906da) (w 0x17640ab8fb311d2 0x13a447688d10d1a 0x33e3fc836d019e 0x24a0abc5d91255))) (q (q (w 0x1d342c2855d0bda 0x1a0420588a50962 0x23bc3cb8add13aa 0xdb45f2873511ea) (w 0x33c37d881b0ff2 0x24e36c88d105d2 0x1ed423985ff106d 0x46c34c840f02ce)) (q (w 0x23943cb844d15ba 0xcac47688f511de 0x1b6446886fb1036 0x257c39840938126) (w 0x19f4555869111ce 0x23b447487970036 0xba404987f906da 0xf144b4416991a2))))))) (q (q (q (q (q (q (w 0x23cc59782050d2e 0x18d425884eb081a 0x2a4434086910c6e 0x23943cb844d0fd2) (w 0x213c19588ed11de 0x24c3fc836d05d2 0x23a2049c16911a2 0x23d447788e504f6)) (q (w 0xba4548416991da 0x1fe41b686d911a2 0x83e049819f803a 0x12fc118820d1495) (w 0x1a0434d884b0bce 0x11347cb81f70236 0x23b447a88e50f2e 0x1bec40d884f0656))) (q (q (w 0x46e3fc836d05d2 0x13a410788d10a92 0x24e0678093003a 0x159c5c486571b85) (w 0xcac47688ef0f2e 0x213c5f2877911a2 0x24c37d881b0ff2 0x6da067c0010127)) (q (w 0x301c3d981830026 0x239c009c0db0272 0x1d5c2f0804b036f 0x383a106cbe50f1e) (w 0x383a107c3f31222 0x8b62f08bb50826 0x1ac118c3071c1d 0x83c4fc87a9045a)))) (q (q (q (w 0x211425584ed016e 0x23ac10688e519ea 0x190441787f705d2 0x1ae47789810f8e) (w 0x173c28182111149 0x2f943ab8bc713ae 0x83447289810f8e 0x33c0db88ef00d6)) (q (w 0x234404985e10bbe 0x1ae5f2878f0eae 0xba427481390461 0x24c468806b0002) (w 0x59c1fc8eb88003 0x2c0c42284ab00aa 0x1fdc475804b11ca 0x2f943ab8641105e))) (q (q (w 0x1ae47789810f8e 0x1ac025850311c9 0x275400988a511ce 0x178447a88ef0c66) (w 0x1e3c3ab80010126 0x26043e38be50e6a 0x192009c8d105d2 0x36c35e81ff1ae2)) (q (w 0x1e3c27485df0036 0x24c47a806597ca 0x1ae00988d10002 0x11bc27285fb106d) (w 0x23bc2c980630ba6 0x1ac00e81d111ea 0x4c00080930bbe 0x9459f82648003))))) (q (q (q (q (w 0x1cd446888ef05d2 0x178c000c00117ca 0x1ae6ab85ce8027 0xad2049c2390a41) (w 0x24c47381390472 0x23d400088d10276 0xad205bc01311d6 0x2dc00988d103c6)) (q (w 0x1ed205bc0010472 0xc29d856f07f2 0x239438d84ab1746 0x23d447788d1016e) (w 0x190441787f711d6 0xe4c3bd40b78026 0x214c28e86010722 0x33e2de85b9106e))) (q (q (w 0x200c7cb8239045d 0x234400081dd019e 0x13a447588f511de 0x23b400980b7003a) (w 0x16242668b4c819f 0x144206dc2250d52 0xe4423686a10a4a 0x16c4259840b0822)) (q (w 0x159457c8af70a3a 0xa4406d88e9074e 0x13a400d86bd0002 0xddc45289810fd6) (w 0x23d4468864110ae 0x3f6c06788ef0026 0x36e05b8d4111d6 0x14741c883930c11)))) (q (q (q (w 0x4ee27485b90a4a 0x200c2df857317f1 0x2e8c2d182350276 0x36c4728cf511c6) (w 0x23bc00d86bd11a2 0x1fdc27488eb11ea 0x4c05b8641105e 0x23d401280cf0bc2)) (q (w 0x9600988d111de 0x4452837f075d 0x190442b88f511a2 0x26043f58be50e6a) (w 0x1d346a38c8e816f 0x16d405b8b611356 0xeba05bc0250026 0x2244468800114ae))) (q (q (w 0x29941d740b7816e 0x36e7368132819f 0x173c1c8855f0de9 0x3b943198dd90122) (w 0x74447a88e50ba6 0x27d42a488ef09d2 0x234400086770df6 0x600980b7004a)) (q (w 0x762009c7030859 0x23b43cb82550412 0x1fe437d881b109e 0x7f43588b3c804b) (w 0xcac2ef8013090a 0x400d860d006a 0x1a045d488e68027 0x1fe41b687970a96)))))) (q (q (q (q (q (w 0x1e3c73e812305d2 0xdea048c8d117ca 0x1d74129895304ee 0xc4477d84351086) (w 0x1cd420488ed0f2e 0x1fe41b6884f17ca 0x1b9446882e90122 0x2462f1801b0d7a)) (q (w 0x244306852f0c21 0x6c00080350656 0x178c00985e3033e 0x23cc0e284088027) (w 0x4c46882e9006b 0x1d5c04581468123 0xba4114408b97ca 0x10140bf84c2816f))) (q (q (w 0x7d40948a570f5e 0x2dc21a87550a0a 0x1a6c0fb86810962 0x23b43cb88f50d32) (w 0x2f943c787570812 0x1af437d881b109e 0x2de3fc836d05d2 0x246009809111a2)) (q (w 0x9450886e91b85 0x1bec40d84090f2e 0x1b408d402585d2 0x41958bd51a82) (w 0x244274801d03a2 0x234401288d10026 0x103408d88e6804b 0x246195844d0d22)))) (q (q (q (w 0x12c40488549016d 0x1e5c1748681006a 0x1fe41b6802511a2 0x38c3af40258026) (w 0x69c06f84668123 0xf046118c6c816f 0x17e530805f08d2 0x24c47385d5075d)) (q (w 0x4c01288eb11ea 0x25ac19f409391a2 0x215c24b837d11d2 0x1fac5f287350c82) (w 0x23d400088d11302 0x46e012801b0026 0x9408d8239057d 0x2d1c63840938126))) (q (q (w 0x1a241d7411b94c2 0x3e5c45485b90b7a 0x3504054813911ca 0x23b4274801d0656) (w 0x4468809311d6 0xd3415e4133804a 0xcac5cd8df900be 0x1fe44278be50f1e)) (q (w 0x1dd4044820909d2 0x6c099825511da 0x4c012800111a2 0x1f0c33b405f8126) (w 0x24c0e880250002 0xd347be402580be 0x34940ff8d1500bf 0x2f943c780938bbe))))) (q (q (q (q (w 0x18c478186f08267 0xc8432088571b62 0x6cc647413b91ea 0x4cc02586850472) (w 0x4012801b11a2 0x239c02f806e8267 0x9400d813b0266 0x23445f2878f0eae)) (q (w 0x9202fc0130002 0x4c47a88d100ca 0x9046a0406580be 0x4c000805f00ca) (w 0x2a1a02fc01b004a 0x24c3a980658642 0x9400d860d00be 0x44688be50f1e))) (q (q (w 0x26ec274405f8026 0x1b5c3768d110b7e 0x14410082070e56 0xacc47589970532) (w 0x2d446d8846f17d2 0x370c45786310c72 0x175c2ef83ab03ee 0x206c02f844b04aa)) (q (w 0x1bec3fb87790e6a 0x234447a864117ca 0x9400980010656 0x107423440018036) (w 0x9600088bc8027 0xe9c01f85d511cd 0x17e46888f511d2 0x15847e58ca318a9)))) (q (q (q (w 0xdb450a84bb0262 0x108a037c9590ff2 0x2ecc0f8897f058a 0x2eec1de807f15be) (w 0x257c13c851b0cba 0x229403783c311ce 0x246c09180110112 0x1e5c0fe895911a6)) (q (w 0x7b435e88d111d6 0x1b6470789e30dca 0x6c4c087eb004a 0x1fac1bc86cc80df) (w 0x206c3fc836d1302 0x2a03fc4bb0df6 0x94317800f2082 0x2b72049c06f0dc6))) (q (q (w 0x23bc099c8f50f2e 0x102c37d881b0277 0x94037862f0e3e 0x15cc42041478126) (w 0x23d409988770836 0x19043fb87fd0f7a 0x60c46986fb1036 0x23bc5f287570396)) (q (w 0x51c044829111d6 0x2344228809311ce 0x17c475406f80de 0x24e096849080bf) (w 0x178c0a3c23900bd 0x9c012406f80de 0x7f2037c06f02cf 0x404c3518ac305a2)))))))) (q (q (q (q (q (w 0x1fc42f88e9049e 0xa442ec871f0816 0x746a0868d11da 0x28ea03fc4e910fe) (w 0xb4409686a318e6 0x1fc11c8b7d03fa 0x6c6a082910862 0x22f443f88d1003a)) (q (w 0x2f52096c00100de 0x740e88d4100ce 0x4b4033c001117a 0x28b44b9406f80de) (w 0xd9c049412d92be 0x7f42348c2f145e 0x5fe03789e30f22 0x13ec19c833d0211))) (q (q (w 0x255430f87310da6 0x155c2aa85cb1dee 0x2c820871f0ab6 0x5fc371800f09be) (w 0x5fe03781ed0296 0x22ac45185970b95 0x1bc70788d30f22 0x9400d817f0112)) (q (w 0x1e7c1b083e4833f 0x1fe442788ed0052 0x1b8c20b904111ce 0x6c0bf8089033e) (w 0x19bc2e5417f804a 0x22443d288e703ae 0xdfc09188a50e9a 0xe9c47a88e912b2)))) (q (q (q (w 0x6de70e8a3a833f 0x1cd43f58857033d 0x260432088d10eae 0x1bc11c85e317ca) (w 0x2abc005417f82fe 0x1bc2a4817e833f 0x313c1df406f82ce 0x28b41df417f9266)) (q (w 0x43c0b841c59266 0x4fc36986b90496 0x43e1b08c431586 0x1bc0ebc4510085) (w 0x22dc47541d98036 0x126c08781f10226 0x15542ad846b08de 0x31c40e2871f07da))) (q (q (w 0x1b8c007800b1a46 0x52c037801b03b2 0x123400941dd804a 0x1bc0ec86e303ba) (w 0x6445fb81128027 0x3a6c3cf41138776 0x4ac5b3888a83bb 0x7744c0879f0e66)) (q (w 0x7140f888e70226 0x44e0078c71021e 0x46c048807903f9 0x105c08983bd091a) (w 0x52c00980890522 0x6c0ec86e303da 0x1b8c1be802500de 0x4e037801b03b2))))) (q (q (q (w 0x11140fe80e30125 0x67c0db409380de 0x46e268814e8227 0x298404881a703f9) (w 0x46e5be83010236 0x2df40498113082e 0x4c00d862f0472 0x94013802500de)) (q (w 0x44e2ef8d248027 0x7b4468854900fd 0x400988bd0036 0x1fc10e811280ff) (w 0x445e806f0036 0x19c08d800a80ff 0x18bc5be80930a92 0x4c45e807f0036))) (q (w 0x274a009c00100de 0xd84158406783a2 0x940b088e880df 0xb7409183ca80ff) (w 0x272c1228381080a 0x2acc37e86fb11ea 0x23bc00988d111da 0x49c0250c5e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,12987070831176561827872),(7,14698537099),(9,13893058606),(11,8523323604190083112992),(13,2031802),(14,1761313),(15,126455045496879),(16,6863013036624194723886),(17,14161666199),(18,1523894),(19,15503646766),(20,886440330623620845860467662951),(23,963884131992879242),(24,284757040223115861970487869462),(25,123153691680859),(26,1135043460975190066),(28,9335174030110902853747),(29,8523377660581765038215),(30,968327251500466193),(31,7932662954980949622810),(32,1288072927828508679),(33,1139547611097325646),(36,4422077860617513885383044423081990),(37,15503909071),(39,132506250870808),(41,6576889867),(42,100955857984391787460165643),(44,56523960509000859153277068),(45,4462669910882335757217635052527731),(46,7342474940275581871033313390575622),(47,1135030266030932000),(48,63228898762790),(49,123708950945825),(50,76171514199765414411862062),(51,139103322103841),(52,76170591758964640832774176),(53,75264487744117670359400608),(54,623994625218235229576337956910),(55,9335174024611533086873),(57,1121499123834839191),(58,936862535705043083),(59,9298280512273448853676),(60,1121514516997644435),(63,69823768099476534840942624),(64,1117019163707097185),(66,954876934013198478),(67,12323506031602050981967),(69,53878217383947),(70,8486322022506594091054),(72,9187564032779745599534),(73,8855473097106816655392),(79,1035928528602734689),(80,79724190720046),(82,1085458779393286190),(84,1085481321864765486),(85,113809051181102),(86,113809051148334),(87,648596970684858415),(89,1139543211910078497),(91,75264524637596469849096238),(92,9187564032777866510481),(93,4464630036425815547983),(94,75264524556531676421955630),(95,66196068168295132548989075),(96,424),(98,6789090952341408063631),(99,556721892507939505766287307786881849360394),(100,8523413695980551921847),(102,8892366574258851520558),(103,109412398874614852928102447),(104,63228830932999),(105,63173310847859545213141137),(106,11437499269896189689875),(107,10552550963510878896150),(108,1396163716932059174),(109,616566683415272453403711897744),(111,132505111232683),(112,1085460978416574510),(113,132503030833198),(114,103367400792108542871592982),(115,13208949747138566185030),(119,102815948431406),(120,6899911046514189877294),(123,12765664863547799822362),(128,3691755112379019470694586008338464),(129,34759827421229969580310534),(135,623997042184300131759737061491),(140,8892172917275247042606),(142,13208918221945268232239),(143,1121523314097201198),(144,296761785104262134830914751935056557793395),(146,8486470648441726771297),(150,41875732781496899397764662262511067251),(153,13356577742923368374346),(157,13356577748428644048970),(158,9150666050926625734753),(160,981886981066424407),(162,9150666051479267237934),(163,1135030263882858528),(168,117659959230615),(169,13577312604388663763017),(170,69823731205988387421839392),(171,1080990362124550243),(172,43985767284783),(173,103907808632858),(174,792727004046802990),(175,554663031952743786334015193110),(177,23576673127319215200657418),(178,98967925956654),(179,15503671342),(180,109417084915127458962456691),(182,614085967374745421759193399328),(185,9187564043222757023858),(186,1085462629361762350),(190,623997044324473762466791342195),(191,76171514199750018095030387),(196,1085497268072366281),(197,72845861012834956428271662),(198,27202970889757340920266758),(202,1121528264047263861),(206,119857237680263),(208,8301962676950272311318),(209,544759510679549847462585925770),(211,1121528812326428718),(212,833264898251276334),(213,34760417780097321146114080),(216,123708950839329),(217,132503030603822),(219,69521278372141444151459974),(220,128100822999078),(221,792727002435403815),(224,8043712753078981705863),(225,9187564043226247192749),(226,623997044324401698825640763507),(227,517964540790104090),(228,157232310468630),(229,157232310468622),(230,157232310435854),(231,6863017558366569259047),(233,1288077326143430681),(234,1116992773347008562),(235,139104932995279),(237,53332421566489),(239,3383355),(240,5111783787106052186673450977951859),(241,127007484993559),(243,4888615375696329325408216954241070),(246,9187316318854703898670),(249,4169401057656271273998),(250,222104838832168),(258,13208413748962376736809),(265,100616656707630),(266,127004935774254),(267,1121499123834781831),(268,8892371075658583056529),(269,824250549150687278),(270,127005875298350),(271,127004801294382),(272,3394610782210772672534),(273,1941675),(277,1288115259294613526),(284,1794162),(285,13578434003444725203021),(287,74962256293718162583183475),(290,16980066331),(291,708171222421128775677394935840),(292,747785607533313108377456795690),(294,871582331249792817666055667744),(302,235847391854606),(303,2332729673507765141264438736977946),(304,4665494005707380626330798604795936),(305,102815813951534),(307,16980385825),(308,6936696433976766726171),(312,563012081935835178),(313,72544035606949261717733408),(314,91816939282502),(317,109412398879118454166347855),(318,100955858443749603603120145),(319,1288079526508888075),(320,134697892724818),(322,3925396716716939097658544245693005465043664928),(323,1040451924875903126),(326,69521278376647797054750835),(327,1080943080708104206),(328,113809185431598),(330,563003285842812945),(332,1360113478899417126),(333,1360113478899417102),(334,1360113478899384334),(335,1360112928808026126),(336,97318256042030),(337,97318255845422),(338,97317987409966),(339,94019452526638),(340,560804450630298467830773527373399300587526),(341,562999986502213658),(342,76171477306276167078764686),(343,1085497266461089838),(347,66498484158208914511577236),(348,123709823262744),(350,136903493353586),(351,8302016731150245838880),(352,69520872489714884996612142),(353,4132304886632550826000),(355,544997683828957216),(356,97318121644078),(357,132503030800430),(358,487304456113845770582258270127587676749896),(360,1008903634920259617),(361,797231703320035375),(362,123155503603791),(363,50583642456143),(364,1532018),(365,916177787546131378791088799762),(367,65893172346853301477302326),(370,436892599731879950),(371,927841588460568591),(376,4206123390873760956442),(377,1612416773058781282),(379,623991301078208245865556213786),(380,255044967901613269402349912070),(385,2878016373708214689802),(386,819754100241612915),(391,34758646685478119228637190),(395,7018421890460007251477009539530778),(401,126451555319850),(408,1396146674501828646),(409,284742833499844784083408519190),(410,1396146674501730326),(411,1396146124410372118),(413,108203325485551235315195983),(416,13355960679953819361322),(419,13356478657140603379754),(425,136351656902713),(426,30830781564451929509257226),(427,9187518980838405644334),(428,3247018815222586720270),(430,1121528813870252205),(434,3209985700643714891790),(436,10552519508134287761440),(437,136351858475160),(438,3449203),(441,120410952900755),(442,454634191830944060772313414954363262681160),(443,14020088508101597552669),(458,1504258905692782599),(459,10067034183),(462,10552519497145680920598),(464,1859771),(465,5050916746418433122806339611066512),(466,123708950913052),(467,14631256091),(468,932347939015188526),(470,55501069833355360575853292907055546395),(471,933978),(472,4612231017211466883163),(473,30238314774542),(474,981902380336308250),(475,64685206127272410330783790),(476,13208413755560453529638),(481,103915459821614),(483,93469830922286),(485,8486326530504804843567),(489,132506251952273),(490,8523413684433464639535),(491,16175079457),(492,1040428282355720238),(493,117661637206151),(494,132503232192558),(495,282281159923040039204076912654),(499,1040455773166034990),(500,8523413693231168536710),(503,792727003308638254),(509,7505377983404543734616880419979314),(512,101716235460654),(513,968374537145081902),(514,2147696662),(515,16174415905),(516,126451622764594),(522,1747449987975569480),(527,1080967826297389200),(528,1085460978416599086),(530,8117553794013985955987),(533,576949579437753851419110195246),(535,8080516174183534911534),(537,113252852039702),(540,815239503753166984),(541,842268247806033966),(543,1085468126920122414),(545,120408805269550),(547,1035925232282550319),(548,47834259308599),(549,76171514199764864320585775),(554,1121523315976249390),(555,7932924208294592069678),(556,1504246261309063182),(557,8597218666330316947502),(558,1396207697397170198),(559,569514684466392648589430013998),(561,93469629595694),(568,1085494515199189038),(571,563003285104230429),(577,1040445324785672238),(580,7896138809286270738478),(581,932341891298582574),(585,139104932995150),(586,1040432681274720302),(590,8486439136439615938607),(593,842269897073451054),(594,932338592495321134),(595,1040455770146414638),(597,12987016787981905813536),(598,8892371099300633321518),(599,72543814313632103021019278),(602,1040455770548789294),(604,6863013038273462165550),(610,8486434621845811585070),(612,932341891030114350),(615,842267148361449518),(617,120410953375858),(618,1040455772629164078),(619,76171514199764864320495662),(620,594266533780959924692275961902),(621,981902380739747955),(622,7932937721840172687406),(624,981901281160478835),(625,47834259308566),(628,704545),(634,75263676010788093394894872),(636,299608391316660265001536274438),(638,846825948315481241548315213846),(640,1540297598853333017),(641,827030392740739663027036086304),(643,616559126115843452928707149862),(644,1540279456911474758),(645,76171514195260714870112371),(646,623997044287575770721087045747),(647,1540278906820018198),(650,9298240000220116664352),(652,72543813782143567061770273),(654,68727060791356),(657,76171182081803195714895914),(661,1121528812058116210),(662,67707889516573629033963607),(663,1121528813869957273),(665,29319734988387194905903110),(667,1121523862779265176),(668,9187523485537947451560),(671,123708951183393),(672,114857251103380087652335676),(674,111829881506892948152139803),(675,1558296054712647754),(676,15101190177),(678,1558295504352788506),(681,121510196109427),(691,13208904684753610670127),(698,4612095889426335637518),(717,76170591596771825752129568),(719,517963990765641781),(723,136901614207129),(725,7600878292671192629274),(726,121509928083591),(727,10552465435253824413728),(729,43433863675926),(731,14315110301495865319503),(750,113652235457531251960594505),(751,1859699),(753,2072690),(754,995415378779332723),(758,10200997911),(773,15053083657681976754216),(785,9150666051479267508390),(786,1085481319381712967),(791,13893034119),(800,413),(802,12986944724889504055321),(803,1135043461982560371),(808,113812742193227),(813,1657386792527921200),(814,1121514517198987417),(815,1657386792527724592),(819,53332220182560),(821,9298140883638408863804),(827,10469916705),(833,32989308641306),(835,1085491219147604110),(837,15235178610),(838,15033630753),(839,1135043461646278716),(842,1288129554824822798),(849,96768432914478),(850,623997044324473768516387455091),(851,72846304045475188767637681),(853,9187564043223428407410),(855,138550948626493),(858,104576695600647841765367834),(861,74962293196215708481609896),(865,1693419988130267192),(868,63779392733266),(870,12765664862997775466522),(879,30239925518358),(888,1711436585663037500),(891,1504252308690165774),(893,416),(894,563013182924054570),(903,4612203986266712850511),(904,563016481593196636),(905,47832447057946),(906,15237978922789741264913),(909,508960090113040416),(910,213856219643910),(911,8486466158039661658246),(915,222652312666118),(916,224851335921670),(918,123709890977992),(919,3449143),(920,1121530463741853896),(921,3514655),(923,6863017558367844589683),(924,563003285842837578),(927,10470228001),(928,63779392602162),(929,61964384938171274156474513),(934,123708950945945),(939,3547423),(941,218256548134952),(944,123709756252305),(945,8265073670418691309601),(950,3186987),(951,17531121683048928624328710),(953,1630414673927872554),(954,463901001343385614),(956,3547439),(959,563013181447528527),(960,17531416866987303042629638),(962,168780672630856),(964,53332488683552),(965,1121496922798055538),(967,3547447),(971,15435980899),(975,2147663886),(976,10133700622),(978,1288077324331466777),(982,563016481593032760),(985,1288077325875019802),(986,224306009833544),(988,7261360160768925175141195976376392),(991,43433863675930),(993,132506251952285),(994,50033148420110),(995,3514703),(998,3187027),(1002,1117019166458962054),(1003,563003285842886688),(1006,3514711),(1009,10201727009),(1013,3514715),(1018,3357699279667998572614),(1020,420),(1022,15090724729618744590346),(1024,4612231017210795745367),(1029,1135044010866090099),(1032,1288072926284955665),(1037,3416427),(1038,136904768463029),(1039,13208949747138566045766),(1046,563003285842821152),(1049,409871001766641678),(1053,463901001410535438),(1055,950359589014364275),(1056,12987016787981905428497),(1061,63228831383590),(1062,68727262249052),(1063,3449191),(1064,1135044010866016371),(1068,1117015858729320480),(1070,96768433111086),(1071,63228831416362),(1072,26391433527334),(1073,968388282986643591),(1074,981902930495455347),(1075,13577920662914648899632),(1077,436899196801646618),(1080,1135026959375073312),(1084,871585958027008451779867836448),(1087,1008920128266493985),(1089,50583642456090),(1094,117659959230487),(1100,132506251927705),(1108,463919145969901590),(1109,50029926785038),(1111,6577274922),(1114,6789226010846232313882),(1120,1035946125889773774),(1125,9298280541963484373107),(1131,50032745381907),(1135,7261716725888061932480330596040783),(1137,563012082338488368),(1144,123709756219537),(1152,1121523313090437255),(1158,13577884581334025363503),(1160,50033148420166),(1170,544988887064903712),(1177,1135044011469906035),(1180,76171514195260714602004595),(1182,594279228978066643760893263987),(1183,100949475365906288218857546),(1186,1360149213027319825),(1189,1121528813870080169),(1192,113643491678320666228826199),(1193,63229167198250),(1194,1135044009322422387),(1195,132505983885488),(1197,981902930294153331),(1199,981902930159935603),(1201,12765664862997775507482),(1202,1360119526213337102),(1204,3099395317540793450536),(1206,3481959),(1209,76171514195260713998024819),(1211,106390785351392678063595552),(1214,3481963),(1215,116562259992721),(1216,428),(1223,9298262513267900473459),(1224,126457193226355),(1227,1360119526280519694),(1229,1013423728900579470),(1230,76171477306276165937889480),(1233,123709286916303),(1236,1288082823433101326),(1239,132506252378321),(1242,136904768413877),(1243,623997044287575753677247668339),(1244,132506252337312),(1245,1837521980254511180),(1246,3514721),(1247,3481935),(1250,32989308600349),(1253,3416379),(1254,102814874558598),(1257,139103322103968),(1260,3481903),(1267,8486515702034012422344),(1270,563016481593065532),(1272,9150593984536427307062),(1274,3416445),(1275,1121496924475826326),(1276,213310893555784),(1277,55616380669045303061651592),(1278,103371201177185291808202822),(1281,1121499123901980838),(1282,3416411),(1285,1139547611097473208),(1296,12550070355),(1302,118211795673235),(1304,842274297670213779),(1305,1135030266030686301),(1307,13892812833),(1309,981898531508961418),(1317,1918659564040838266886),(1318,1918673076490464280582),(1319,3416435),(1324,7785363769252576936051),(1325,13651153631026661179442),(1328,132505379938511),(1329,13208332681418425950255),(1336,6973707030560253460595),(1338,56826413324833400894414988),(1339,131953543487632),(1340,1504245711217672239),(1343,9298276019114752237646),(1344,132506252443855),(1346,9150670557827942711496),(1347,1135039612819210412),(1351,123709756670152),(1356,1657393389933035568),(1361,114363102093451),(1364,1103501769634365555),(1365,13651108585133172252722),(1369,12482633771),(1370,121510196502728),(1375,16712106153),(1380,75264635128894884081246356),(1382,126035128903324303719358546),(1386,1121528813467541680),(1387,1080987619922919581),(1390,1630371792168960074),(1393,1121528813870252208),(1395,1135039612819579088),(1396,916145150349553544317935140914),(1399,126451555287078),(1401,13356005721448121065551),(1402,1040449725517127830),(1403,12765709902292852490266),(1412,12987052816778052313120),(1414,12986944727088460570656),(1418,1035951067315855456),(1424,1035946125889749192),(1425,8486466158589753508040),(1427,1103481976277581939),(1428,9187460449436949430387),(1430,15906644173),(1432,1135041810433212531),(1439,1414180314733232175),(1440,8486430078658799058986),(1444,891425031574052344718489616454),(1445,4462635249165255837419295248351370),(1450,118211795427475),(1451,8264934056631018258465),(1452,10551947485560401297437),(1455,981899081869263046),(1456,15100780689),(1459,1288061931168702478),(1470,136901480063090),(1474,14429872275),(1475,32438948847642),(1478,64985297241889629805297678),(1479,1360200340318011430),(1481,14429577351),(1491,75264524642109967228846280),(1494,13208386727914704134223),(1495,1558314196654506013),(1501,139103053611165),(1502,14020088512500852465756),(1503,123323420671523352985853984),(1510,127008022667399),(1514,15033663521),(1516,199018182058061),(1518,127008761258150),(1521,118207768879242),(1522,432),(1523,1085481871217631337),(1525,1103484175300837491),(1526,9150593986729276547159),(1531,121510733349021),(1535,127008023060630),(1536,1540294300318351379),(1538,1121523315976560841),(1539,1288077325875019790),(1540,69521278376647796853375091),(1543,981884784526180375),(1545,59485386977857125768675234441385836614),(1547,17531343052985563827470346),(1549,66497856869814173953056908),(1552,842273746773524627),(1557,136904701305001),(1567,113259563843727),(1569,136905573720217),(1570,1035946125621264467),(1572,981898531509198990),(1574,856730677555863171585989828686),(1576,1139547611030405333),(1585,1135026961186938955),(1590,1135039612819472587),(1599,7261726632732959085979889155498082),(1602,1040449725315375251),(1607,981897980947857440),(1608,9298140911124588765262),(1611,34760011924705551143452694),(1612,1135039612752101545),(1616,64987511238522682488291475),(1621,118211392749703),(1626,224854087524358),(1627,222657211752454),(1628,123709890822301),(1629,123709018407069),(1632,1504252308622983182),(1640,1121528814205788361),(1647,1040448076048335047),(1653,118210788909194),(1658,131955220553809),(1663,75263565195218960382132368),(1666,1040455773166624934),(1669,31131758528153741401669642),(1670,132506722214096),(1672,53332488618016),(1673,1085495067438088337),(1675,127008023109782),(1676,936862535705018507),(1677,8855486620552029077654),(1680,127008760782983),(1681,1135039611141693582),(1682,1121528813870399654),(1686,121510666264714),(1687,1049465171377447046),(1690,113259361722383),(1691,12322888959833724805134),(1693,130304208887976),(1694,75264524642109966758838415),(1696,15033565217),(1702,13824811023),(1704,56826413423925238221193362),(1714,100616522227758),(1716,136351858450599),(1724,1080977166776803345),(1727,1121498024323154088),(1734,103916399558813),(1737,56826413423925238221193367),(1738,1035927977571672118),(1740,9298172442926029996188),(1743,127558852501670),(1753,132506252443860),(1757,1121528812594897041),(1758,1103505618394939548),(1761,1630362445313171503),(1766,569519219266552935536223912070),(1770,136901480063142),(1775,1049465171444646094),(1783,23575750664013640577925126),(1784,981898531710288010),(1786,8855364996965891448886),(1787,927841582420713487),(1788,1396163716999208998),(1803,8523413690482456576143),(1805,1630441611157323818),(1814,124806852157619),(1822,981870491076845706),(1823,128103306305670),(1827,842273747646120104),(1831,9150404784419448447030),(1836,6899906541816393212058),(1861,1008926177123631179),(1865,14430126103),(1871,12322888959833657655343),(1877,41875225666782005104206695762565955729),(1884,1837537373954220104),(1886,6863017558368784269427),(1894,1040445877024596103),(1896,106390084321065885076029457),(1899,30830781564451929039388678),(1901,213858971246598),(1906,123705796829329),(1910,123709286514833),(1911,213858702778378),(1915,123709823811791),(1922,1585329197751664657),(1923,891425031574052344718489354278),(1929,222654258888719),(1942,1010267275345448851108805279782),(1945,123708950945937),(1947,123709823328401),(1952,96768164479022),(1953,932356183070220359),(1955,139103322202320),(1957,1121528813870096557),(1963,118211393020039),(1964,83569393999959),(1967,1121528812259319953),(1972,136903493329049),(1982,136905372786872),(1983,981902378725490711),(1995,126458200178759),(1998,74962293182698311858643142),(2007,7859141725703172726934),(2008,28110587807869520008265734),(2012,1135039612819316912),(2016,127008760193063),(2019,1121528813870047385),(2021,190221619183627),(2025,1950106471165780006),(2033,9298122867041077305433),(2035,1135039061318017102),(2055,1040455771018895529),(2063,842273747645841542),(2066,14428987415),(2075,968376736571383955),(2080,120410953146515),(2081,100949475365906288218857486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2523580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x446883a705e1 0x7d2089c2390026 0x259414c8f130576 0x24c089411b9a16) (w 0x14244fb8f588297 0xf042588023020e 0x2fdc0c882490aba 0xddc31688a50816)) (q (w 0x1b6401788f50c66 0x3014064800f11ce 0x52c01285df02aa 0x23ac55988ef11a2) (w 0x1f7437d89f51036 0x4c5f287791302 0xc2011c1130036 0x1d466f402f837e))) (q (q (w 0x1fa064c97f08d6 0x1fe01180930db2 0x3ccc35789c51149 0x2344559894510ee) (w 0x24e0098be50ef2 0x1fe01188ef00fe 0x1fc2f1809311dd 0x80c14f40238046)) (q (w 0x46c3d180950eb6 0x1a0c17682e30732 0x2f943bc8245170e 0x9544a986370dca) (w 0x28dc0d288ed0026 0x1fe01188ef11a2 0x1d40c3815b0345 0x2eec247807b11d2)))) (q (q (q (w 0x1fc602806f0db2 0x28dc0e880130036 0x23446a0868d004a 0x23ba037c0230bbe) (w 0x4c46882550dfa 0x30c042407591ea 0x6447d789fb035e 0x2fdc005813f0216)) (q (w 0x35040e8862f001e 0x23a203fc68d06c2 0x23d4042c4e90a5a 0x23ba049c02300de) (w 0x3014049807f0ee6 0x1bc47a807511da 0x6c2ef86fb1036 0x4c12a8025146e))) (q (q (w 0x46a037c02311a2 0x159420c8883097a 0xe4c47788eb15ee 0x61c59f86830616) (w 0x178c47a823911d2 0x2f944e58a050ef2 0x95427488ed0df6 0x1a343c5800a80eb)) (q (w 0x9400d862f0046 0x28c15e80c880ff 0x1a341b08d4100fe 0x1d4012801b0046) (w 0x8c00988d100de 0x8e0118a3700c6 0x10e228801b0086 0x123405781c50e3d))))) (q (q (q (q (w 0xa6a037c62f0936 0x31fc33880890566 0x254c205863100de 0x23b43cb83230016) (w 0x2f943bc800f0c5e 0x234412a87f9109e 0x4c00d8023004a 0x3e021805f0086)) (q (w 0x23c1598d1310ed 0x4c559896510c2 0x34940ff8be50ef2 0x6c30688d10bbe) (w 0x3e0898023001e 0x24ca021cc6d08d1 0x125c2288a8f0926 0x1be06582d280bf))) (q (q (w 0x102c0e580890d0d 0x4c5598323074e 0x3c02f89810e66 0x173a03ac01b0046) (w 0x177c807868700de 0x2b8c0eb8c6d15ce 0x9403a860d0386 0x3c24b801b0026)) (q (w 0x2c8a007c1130046 0x217c318840b19a2 0x2df405c406f92a6 0x23b412a806f057a) (w 0x126c3468361003a 0xd847be8d411ebe 0x4c012868d11a2 0x14fc007801b0046)))) (q (q (q (w 0x48c1cb400f801e 0x2394219815903e6 0x2faa009c00f1a9a 0xd8462184d90052) (w 0x4401085331122 0x91420281cb0246 0x23b43fc884f0036 0x31c75c4011804e)) (q (w 0x23d43198153050a 0x2f6427680550022 0x1ccc3e387dd1036 0x1fdc41786fb1a22) (w 0x1e5c0ef89810cce 0x2394477802711da 0x6c35e800f19ea 0x23bc4758cf50026))) (q (q (w 0x4600788d1004a 0x4600885e3028e 0x4e467882d1185 0xfac1fe8f4710a1) (w 0x145c68d851b098e 0x2394281822a8043 0x3044df800f11a2 0x840918be50eae)) (q (w 0x3c01281ed09ba 0x2962010c01b0022 0x9428b851b1322 0x24f46ef88508047) (w 0x441ce8b6115ae 0x165c1ce4029801e 0x314427088c10b96 0x8c09181490052)))))) (q (q (q (q (q (w 0x3c0128be50eae 0x8601080110036 0x22440e987611149 0x2344472808711e2) (w 0x3044df88e7001e 0x440108be50eae 0x1e942af82b88047 0x239c00883a70282)) (q (w 0x8c0108be50eae 0x23bc011800f191e 0xafa011c2390043 0x840088023001e) (w 0x34d414788e48043 0x445b0800f0042 0x35345b388a48047 0x8c014c00f11a2))) (q (q (w 0x8601089810e66 0x1ccc007836911a1 0x9c01040239302 0x2d841474021804a) (w 0x444728d4d0052 0x3c01089810e66 0x1cb424f85ca8023 0x1092010cbff050e)) (q (w 0x1cb40a685cb093e 0x23a2010c8f10042 0x44688d4d07be 0x103c0814025801e) (w 0x8e404d809709d2 0x22a427188e90a4a 0x24fc0de809b05f2 0x26fc1e488eb2086)))) (q (q (q (w 0x23b400788e50182 0x35941a4402989d2 0xa400840758286 0x3cdc27b8eec8053) (w 0x1fe772873f1886 0x22f400d81d10052 0x36a014c0010022 0x35043f185d306c2)) (q (w 0x22f400d81d1001e 0x7f2043c0010022 0xfa416882c91c5a 0x8741ab849500ea) (w 0x23bc014801d001e 0x22f43468361010e 0x1d600d80010022 0xb740388269170d))) (q (q (w 0xd0c39b81150016 0x2e3c0ff8a711d7a 0xa40e8890104aa 0xd844688bd5010e) (w 0x1d400088bd0d1a 0x23bc00780c113b2 0xfa2049c01b0022 0x3c00e83430d16)) (q (w 0xa4049890106c2 0x22f4346808711de 0xa6008801b0002 0x2e3c3b8881b019d) (w 0x234412a802903fe 0x23d403a800f11ca 0x1fc47780930bc6 0x22f400d81d1010e))))) (q (q (q (q (w 0x292008c0010022 0x1f8a014c09f0436 0x744008868d07a6 0x7fc6ea8ebc80eb) (w 0x25b436985fb0bd6 0x8e4034407f8182 0x19747cb807f0bc6 0x234445e88ed06c2)) (q (w 0x22d2034c00f0002 0xd840bc8a0b0d5e 0x446888bd114a 0x6c03480111132) (w 0x11c05081e680d3 0x24cc43b800b077a 0x23ac01e904103c2 0x8e40f686d90886))) (q (q (w 0x239403482d511d2 0x445e8011001e 0x14a40d540478036 0x23a411c804711ce) (w 0x224447588e505aa 0x11e476800f00d2 0x161413e846f0b95 0x23945b08c8f10ee)) (q (w 0x3044df8be50eae 0x2b544f3407f801e 0x204443b81b30952 0x4403f88a502f2) (w 0x1d5c47288d1008e 0x1fe00d800f17ca 0x239c09581d301ad 0x11c5f2875700fe)))) (q (q (q (w 0x1a444888e511a2 0x185c4054047801e 0x13bc3cb867a80ff 0x2efc2bd84751f62) (w 0x8e43f786670f12 0x3b6c65a8a4f0a66 0x49c0c18179074e 0xb5437d82e5137a)) (q (w 0x23444c084330f7e 0x3c6a688eb11ca 0x21e02380691122 0x36cc4f3858300fd) (w 0x4400784c7135e 0x8e011804680ff 0x145c011807f09a5 0x11c00d81a10246))) (q (q (w 0x16ba011c087001e 0x239c4c08733001e 0x8e03480470046 0x3c00080171179) (w 0x9200bc02311a2 0x5c0b382390bc2 0x9d402d40178046 0x74400880b30db2)) (q (w 0x8e5ea8001117a 0x62c57781cf0015 0x2f5425c8407010a 0x23941e4802311ea) (w 0x23b42748011001e 0xf4c00088bd06c2 0x101c00d81d100ea 0x179a011c011002e))))))) (q (q (q (q (q (q (w 0x17646e182b317ce 0x11bc4688011132e 0x1f1c47683c91a6e 0x25b437d881b1302) (w 0x13a45f287790182 0x8c00b88e5013a 0x3f1c3464023801e 0x8c0008017117a)) (q (w 0x173a012c01b0022 0x74401c80251196 0x44011801b002e 0x9620380108047) (w 0xeba01ccb7d0179 0x26fc01c8e9f0826 0x239427488ed0182 0x14ac25082bd001e))) (q (q (w 0x19dc3e1868d06c2 0x8c00088bd03a2 0x6c00b80250022 0x5cc10c81fc801f) (w 0x1f0c346800f0d56 0x22f401280230cee 0x400d801703a2 0x11ec49240018022)) (q (w 0x461b88000801f 0x199a00bc6e10001 0x11942378859059a 0x17f420583c10476) (w 0x1e5c191881f058e 0x23cc47788eb11da 0x25f44b68641105e 0x24ea00dc4510182)))) (q (q (q (w 0x8e49a892f0dfa 0x2012c2f50001 0xe6c000403985f6 0x16e1c48000808f) (w 0x2034c19b0001 0x65c00040758332 0x2160c9800080ff 0x2043c38b0001)) (q (w 0x1b6c0004093831e 0x2861c68000812f 0x96a051c01105dd 0xb6400040a58022) (w 0x2ce1c28000815f 0x205cc0ef0001 0xe1c00040bd84c6 0x31e17e80008187))) (q (q (w 0x2065c3830001 0x28c400040cf873e 0x36e1d4800081af 0x1dba077ca210001) (w 0x308400041038022 0x42e6c98000820f 0x2089cd510001 0x391c00041159b3e)) (q (w 0x49e72c80008237 0x209fc011182d 0x10bc00041418742 0x51e008818c8287) (w 0x20a5c43b0001 0x40dc000414d9b1a 0x5564e68000829f 0x2078c0f10001))))) (q (q (q (q (w 0x1dc000415b9296 0x586501800080ef 0x2039c0730001 0x131400041678946) (w 0x5e6008878082e7 0x208cc1190001 0x3340004183899e 0x61e80f8000819b)) (q (w 0x1720c5c2170001 0x16400040118022 0x653a800080b3 0x197a02ec3c703f9) (w 0x20bc31b826d19ea 0x3654340418d8c82 0x3ae09780eb01da 0x6ea076c18d0205))) (q (q (w 0x4e460383370112 0x72a0c6c78f0eae 0x84c0b0418f8112 0x393c33d419186be) (w 0x24ba0c9cd95119e 0x70426441978bb2 0xb46754199815a 0x233a0cdcb931e82)) (q (w 0x5a20cfc8c70dfa 0xec20d0c0c112fa 0x23a409d88f50c4e 0x304479897d0036) (w 0x23b434989508037 0x6c27488ef11ea 0x23ac32088f31092 0x6e00b80970342)))) (q (q (q (w 0x4a0d1c29108d1 0x93c29140139bea 0x6e00d80ae834b 0x24ac48c834111fd) (w 0x6ee04b81a0835f 0x10143f586cd1efd 0x24620dec8e71302 0xacc27184bb0552)) (q (w 0x28ec00681990782 0x2240268525036e 0x190409c8c0702be 0x3c12026cbe50eae) (w 0x37bc394886b1376 0x3dfc09881371192 0x7243d981cb00a2 0x2f943ab88e7037a))) (q (q (w 0x12aa098c6410fee 0x1d5c23c871b075a 0x1f1c32087f717ca 0x11dc0a3415f9302) (w 0x21f40748135090e 0x22414881cb0f3e 0x93c02b840b0582 0x247c2ec86fd15ba)) (q (w 0x1d5c4618919122e 0x15e060897d17ca 0x227c0058b5512e5 0x14741378102828f) (w 0x32ac0a385650dfa 0x1e7c4d48123026a 0x6140c08be50eae 0x37bc2a188408207)))))) (q (q (q (q (q (w 0x1fdc2ec80d1115e 0xf8c046824f0c82 0x114408180891476 0x6140c0895f02e6) (w 0x654426410380ae 0x65649886330aca 0x102c23781a310e5 0x233c56e882d1da2)) (q (w 0x1fdc0ca81031b2a 0x15c060897d0c82 0x204c5a4410392be 0x68e7778303032b) (w 0x28ec38e83c10329 0x68c3cf808901a2 0x24dc41687d707ee 0x40c49588c902ae))) (q (q (w 0x114435e8181030a 0x15c060896d02e6 0x32ac09481468207 0x72401f8123119e) (w 0x1d5c0b9895f0206 0x1e12081c05717ca 0x147c18680a30822 0x2aac56e867b0a4a)) (q (w 0x23246ca88cf0b36 0x98425d804d0302 0x15c08188e70262 0x3044be817308a2) (w 0x6c00b87f906da 0x4200dc0af012e 0x154020804d91ae 0x24c44828c630bb2)))) (q (q (q (w 0x2f943ab8937123e 0x3044be89810f8e 0x27e43b680a480af 0x238c2b7815304da) (w 0x12ac02a86fd0c66 0x23e448c89170006 0x20bc3fb8be50eae 0x28e4c087c70c82)) (q (w 0x6ba052cfe71681 0x1ee2081c0a508f2 0xc4c34c813f0c02 0x150442685d904de) (w 0x57c23f88fd1fce 0x3044b6864110ae 0x4c60c28565105a 0x55c47f80410021))) (q (q (w 0xfc0c081850262 0x25f45f2875709fe 0x114c0b141478182 0x6040c285470a1e) (w 0xc5c25d8139180e 0xfdc081814711ce 0x28c41685651af2 0x1fac4be8057049a)) (q (w 0x4c3ab87f70fba 0x2f9432089810182 0x5c04b801b015e 0xac21c81648037) (w 0x6dc51d8199006e 0x146447281730522 0x23b4474868d1a82 0x6c0e8801d117a))))) (q (q (q (q (w 0x25a200dc8eb002e 0x14d4298863b0c72 0x21c44a9820505c2 0x23b43cb803511ea) (w 0x4fa015c0c112da 0xb841d8808b0c76 0x23d443b802b040a 0x25b44768797006a)) (q (w 0x23cc05488e90182 0x33422d8a868057 0x25c015801a806f 0xae05788bd002e) (w 0x22451d82f30085 0xfdc0d1846f0f3e 0x21dc438808b105a 0x23a4476879711ea))) (q (q (w 0x3044b684510ca6 0x1af400b80a902e6 0x22f400d80970056 0x2a46a088eb015e) (w 0x1304008401b8036 0x1e5c13f80410e1e 0x2f943ab88f511ca 0x132015c0c112fa)) (q (w 0x25f44988c630bb2 0x2f943ab827f0182 0x23a401580ae8083 0x6c00b8097117a) (w 0x1f7407280ae80af 0x23a447289810272 0x15c27488bd11da 0x20200dc0170036)))) (q (q (q (w 0x15e00d88eb0c5e 0x49420182dd07f5 0x245c46f85d90bfa 0x3044b688f9123a) (w 0x4f447787f906da 0x15446b80ec8103 0x1d5c47284130682 0x25f44c087c717ca)) (q (w 0x4f400688ef0182 0x11e429383748117 0x23f413984130956 0x1f1c3fb82c70116) (w 0x22e32088ef1302 0x65c20980550099 0x2f943ab808b1206 0x3044be89810f8e))) (q (q (w 0x20409e800d11de 0x239419d88f2809b 0x23bc02684e911da 0x241a026c0c112da) (w 0x3e47c887d001e 0x1ed420a84b705ad 0x2c2446b87290e3a 0x23942098b0d04fe)) (q (w 0x1fdc5f28757001e 0xb2c08d400f8c82 0x46400284030336 0xa4006800f000b) (w 0x24c005400d813e 0xa46a0800c801f 0x6c00b804d11e6 0xf34419400d80ae)))))))) (q (q (q (q (q (q (q (w 0x235c13f80110136 0x3a2c47d80bb09d2 0x248448a8927162a 0x3043ab897d001a) (w 0x2bc00b805717ca 0xf040688048801b 0x7fc091884b0f3e 0x46c1ad8161068a)) (q (w 0x2d4148814b03fa 0x25dc47a40298322 0x25c01486410fee 0x284215881c8053) (w 0x6dc08d80bd0912 0x644148814b03fa 0x5dc05040498c5e 0x23a2026c24f071e))) (q (q (w 0xa647688ef0052 0x350202ac2910295 0x1a8a02bc01d0092 0x6cc14882af0446) (w 0x28b404881fc8103 0x242045c19100f2 0x3462048c3bd091a 0x7f41ad817f091a)) (q (w 0x2ac04b819102ea 0x7f205dc1830137 0x64405c82a71baa 0x10c179846a81cb) (w 0x18bc05d800a81db 0x71404881fc8177 0x25c0c880bb00f2 0x2ee2ec80ec8123)))) (q (q (q (w 0x2a048c0910051 0x43c05c80e30916 0x2984322887909ea 0x25c317819108de) (w 0x27dc44b40ed8102 0x1e7c0c381230256 0x3b405d80890156 0x1fdc04b862f120e)) (q (w 0x3b6060896d0c82 0x244c62184bb0501 0x40e333882d1fc6 0x7fc15281b91f71) (w 0x48c0bb834b0142 0x2f943ab879f0396 0x2ac0c3810f8112 0x11bc03780bb049e))) (q (q (w 0x18bc2ec80ed0206 0x3044b68029012e 0x6fc3fe406f8122 0xc40e389bb1f96) (w 0x1f5c41684810976 0x24c4440890b0aca 0x1d5c3f5806f122e 0x25c2288be51302)) (q (w 0x15c04880290102 0x23ac00b801b001a 0x2e40c581828053 0x1be051891e80af) (w 0x29401f81530261 0x20bc27f89051fce 0xf3402040918c82 0x24423c8af31222))))) (q (q (q (q (w 0x1bc060897d0bb2 0x23f40af82f68083 0x3da020c06f0082 0x29416e8541009a) (w 0x13647b8ae91922 0x16dc46b80150e39 0x244413f84ab0dee 0x13423c871b0826)) (q (w 0x215c3e387eb06da 0x10403787570fee 0x2f9432089810ff2 0xa400b88ef012e) (w 0x1f44ab844e8083 0x7140fe84a10c92 0x59c214800b00f2 0x23e401e887d0366))) (q (q (w 0xf600280970322 0x49c087833d0351 0x2c8402b80731652 0x5ec453808b0a36) (w 0x20b401f846f02ee 0x24cc1f588fd120a 0x1601e8005012e 0x104c2ec83950021)) (q (w 0x24c462287388023 0x9fc20988d70022 0x2f943ab803d000a 0x3044be89810f8e) (w 0x6aa002c0971266 0x176400183c91826 0x23e448b891f120e 0x3044b686410fee)))) (q (q (q (w 0x1b243488c428007 0x17640ed84bb1126 0x242a01ec8fd11ee 0x235c00889310efe) (w 0xc01e827f0826 0x1d5c3e3897d000a 0x1af45f289810182 0x5c02080970ca6)) (q (w 0xe014801b001a 0xf2425d84130fe9 0x13a447688e911ca 0x25f413f8010800b) (w 0x235c06087330f8e 0x245474588fb1302 0xa400280031242 0x303a001c0af002e))) (q (q (w 0x260439981cd1156 0x3bdc55a8468800b 0x247a006c4cb1346 0x39a00dc9170dfa) (w 0x3044b68c490782 0x17b2011c24f0046 0x2240e688ab074a 0x2604399819f0046)) (q (w 0x93c00188ef0036 0x13f2011c017012e 0x37a014c8e7111a 0x8c24b82ad0546) (w 0x2282011c0970006 0x93c1a3403d8bda 0x8c060897d007f 0x6c48c4023802e)))))) (q (q (q (q (q (w 0x734002803c8037 0xd2002c9810e66 0xe3c01ac0a105ba 0x8c04b803d8d1e) (w 0x1aec5738a808083 0xac474404d892e 0xdc165804d117a 0xc0118041012e)) (q (w 0x1a544734023802e 0x2ba015c9810e66 0x67c46440238046 0x13605688628083) (w 0x8a037c1051551 0xb42314073810e 0xb60b9808d1476 0xb4044825d1301))) (q (q (w 0x5c039802302ee 0x25c00b81a100fb 0x89c44c819c8117 0x1a8c17382cb0bda) (w 0x72c044842108c6 0x1ccc0bb8003080a 0x5c03e808b1302 0x2172011c02300e6)) (q (w 0x22f2039c243047a 0x239c0bb807d8f66 0x2604399807c8117 0x8c057407d91ce) (w 0x143c1e08a3a8047 0x23b437e88f4811b 0x7444dc824f11de 0x246001802300ce)))) (q (q (q (w 0x24401682910361 0x2bc0018023002e 0x8c1eb80170376 0x572011c0af0006) (w 0x1e7c04482e708ba 0x232048cbe50f1e 0x12ec01581390112 0x26043ee801b0082)) (q (w 0x7aa020c8e702e6 0x60c65084991696 0x263c1de84f30b96 0x25cc49c86b309f6) (w 0x1044af850b0e62 0x93c05c80c30166 0x8c00b809702e6 0x48c28640418006))) (q (q (w 0x224015879f12be 0x8c04b8041005a 0x13cc398402b802e 0x1064ad88c1051a) (w 0xeec40583ff10c9 0x10602089e70b96 0xac04b881b02d1 0x144a015c0170df6)) (q (w 0x1bc2e5802d08c2 0x257c3988939010e 0x1be4c087330116 0x25c037804100f9) (w 0x8c001802b02ee 0x34650402b802e 0x7f40c180c3021a 0xc740b840418546))))) (q (q (q (q (w 0x2e140fe80fb0142 0x1e8428b84f109c2 0xc020802d0112 0x154c71e8516805b) (w 0x32ec02280b7005a 0x172c2e9804d0746 0x5cc066801712be 0xc24b81a70152)) (q (w 0x109a016c02b0046 0x2a046e68b230b5a 0x25c00b84971266 0xc01181730083) (w 0x66a016c02d0056 0x19a422d845f017a 0x12a427986cb157e 0x24cc4f38b211812))) (q (q (w 0x7f47b48536809b 0x33401b82cb0cd2 0xde00189af007e 0x31342fd8bad048d) (w 0x2dc65d880b0366 0x206c49980370b96 0x3044b689810e66 0x13447386fb140a)) (q (w 0x8c00b802b012e 0x8e057802d0006 0x5a2015c0030a92 0xf5c060897d04ce) (w 0xc01180170056 0xaac47a4023815e 0xae47288e9114a 0x2bc016c38f0d1d)))) (q (q (q (w 0x340888108806f 0x257c10982a706de 0x2bc22b814f0292 0x60c05e80030e9a) (w 0x41a01fc0230c5e 0x22415381cd0246 0x30c0c1803f036e 0x26043998017017a)) (q (w 0xdc01a80230c5e 0x7f201ac0af012e 0x341098109063e 0x37c40918457029e) (w 0x5ec0448405036e 0x30c0c1801b1156 0xc12780b9017a 0x25c45280170c5e))) (q (q (w 0x3601180af006a 0x25c057802d0141 0x25c006803c8037 0x4b40db400d815e) (w 0x18bc05e818301ca 0xb60118097015e 0x144c19e84610351 0x172c36986b30a2e)) (q (w 0x24e430f89731552 0x2bc096895f0e62 0x48201ac0970322 0x2c1ad8d9900d6) (w 0x48c4fb80f103d6 0x18bc0db8089039a 0x2bc4c08733012e 0x12401680a1029a))))))) (q (q (q (q (q (q (w 0x64400b8003006a 0x36a01bc023001a 0x6440508037083e 0xc01a8049005a) (w 0xde011800d002e 0x31c2528339136d 0x3404b802d006e 0x152400b8023015e)) (q (w 0xa9c156400d8006 0x61c0018457012e 0xb6011862f017a 0x6dc69782a30ce5) (w 0x8c31780bd005a 0xb600184971f3a 0x1aec01bcd0d1501 0x8c00b802d087e))) (q (q (w 0x6da016c003092e 0x60c07281fd00f2 0x64431780b9017a 0x61c67f403d8046) (w 0x257c04d85d31976 0xf404084970c5e 0x8c057800300be 0x2bc0208002807b)) (q (w 0x2ac69183b6807f 0xb404b803d007e 0x8c001800d092e 0x25c0d080ae801b) (w 0x42016c00d002e 0x23a4209827f11ae 0x1f1c39988ed11ca 0x46060897d1302)))) (q (q (q (w 0x2bc1eb800d002e 0x26ba006c003005a 0x3d433883290d66 0xd6c0b083450542) (w 0x7f411180c30166 0x64400180b900ae 0x21c006402d8046 0x2a8c2378866807b)) (q (w 0x18bc1f782b30016 0x145c0db403f8046 0x3f408281cb0112 0x340bb803f0012) (w 0x190441789810e66 0xf4011862f002e 0x12240078a36807b 0x34317803d003a))) (q (q (w 0x25c00b81690046 0x3e05780c112fa 0x72c04482ad0021 0x2bc4c08733012e) (w 0xf5c0068177002e 0x6da007c003001e 0x5c01a8489031e 0x340bb80030c5e)) (q (w 0x8c4c08733001e 0x4400b81688023 0x4604b80c112fa 0xd603a80690015) (w 0x742a480170769 0x340bb80030022 0x5d46bf4011815e 0x72c0918089068a))))) (q (q (q (q (w 0x5dc4c08733080a 0xf5c016805b0322 0xc006800f0022 0x12ec22440038046) (w 0x239c4fe8bed13e2 0x17e2006c9810fba 0x341e08c49054e 0xc00b85df047e)) (q (w 0x22f45ac88e8801b 0xcd2008c8a5001f 0x22341a980291f82 0x1e3c00888bd0e9a) (w 0x26045f287330fba 0x177c001823f11ce 0x342a4800d002e 0x9c4474400d815e))) (q (q (w 0x5c008c8e511ea 0x93c47780970047 0x6e00d800d801a 0x23a2014c16b0fc5) (w 0x4e436f402d82f6 0x22f42ef823f11ce 0xc253862303fe 0x177c006801b05ba)) (q (w 0x48c0f4816e807b 0x22f4198833706a6 0x24449e8e92807f 0xc6428a803f14ee) (w 0x2f943c782dd060a 0xc3118d6903fe 0x22f201fcb850bbe 0x7fc01f88e701b2)))) (q (q (q (w 0xb7400180970c46 0x3400b85df0036 0xfe01e8be50f1e 0xc1423182c9187d) (w 0xfc0fc821507b2 0x3400d8003007a 0x188c0ff80d8807b 0xc2ef8be50f1e)) (q (w 0x22f4274801b05ba 0x3fc014403f807a 0x1cc18282c901f2 0xfc0fc83d90802) (w 0x6c001803d03a2 0x3122006c0af001a 0x6e1f08d05054e 0xa67a085ef1891))) (q (q (w 0x19c401482a71c2d 0x223201ec0b9150e 0x23a464b81230872 0x36cc47381ef1466) (w 0x11041de843d1836 0x19a4234840b084e 0xa8462481150782 0x6c022803d0546)) (q (w 0x5c11180b30312 0x7f405480bd012e 0x13540c180b9095a 0xf6001800d0bbe) (w 0x22fa01fc2cb1931 0x20a020c8cf05be 0xdac60d83290c8e 0x4445b088991972)))))) (q (q (q (q (q (w 0x1ce42588ca0808b 0x23a4472841305aa 0x44402288f511d6 0x25c01f81fd017a) (w 0x2cc00b80b9007a 0x60c00682230312 0xfe2ef800307ce 0xb6452802d0055)) (q (w 0xf404b8017007e 0x23a43bf88e4807f 0x126473804591ea 0xf404b8017007e) (w 0x1dfc474403d8186 0xe3c0a6866a807f 0x136001847111e6 0x23a4077856d0441))) (q (q (w 0x4e400b88f5114a 0x5c0264057917a 0xf400680970142 0x16e0258002809b) (w 0x17e41f810b0a2d 0x23a4472829511d5 0x1ae07088f510ee 0x1ac44c81d51179)) (q (w 0x25c02f80390016 0x16c1f380cb05ba 0x134001803d002e 0x16c016800d0bbe) (w 0xd6202fc017012e 0x23ac07781390a4e 0xd92035c8e7117a 0x1ac44c88bd06a6)))) (q (q (q (w 0x5d442e808903fe 0xc23881fd07ba 0x296a035c8f311ce 0x1e1c52788f501de) (w 0x7fc45e8139066e 0xb740358039094a 0x239c02b88f311ce 0x5c02f88e7008a)) (q (w 0xf40068097009a 0x239400b803e807b 0x2f546a088f500da 0xf40e884e907ae) (w 0x36057800d012e 0x1b641da403d810e 0x2a01fc01d02ee 0x13604980850906))) (q (q (w 0x230c319856d0e21 0x229438988c9119e 0x8fc473804d012e 0x340bb800311e6) (w 0x13600b85df007a 0x239c1f381550055 0x340bb8003062e 0x1fac39980170bbe)) (q (w 0x13604b804d1302 0x321402bc05711cd 0xc24183ef02aa 0x17e006803d012e) (w 0x17c353815500ad 0x1340068483012e 0x17e2ef8003007a 0x2c1f385ab11cd))))) (q (q (q (q (w 0x1d403481430366 0xf4026800d02ee 0x13602f85df0006 0x21400583e70769) (w 0x13404b802b0126 0x5dc00185df00be 0x55451b402b801a 0xf400680030906)) (q (w 0xd4474404d8056 0x55445288f50d6a 0x1fac01f84e902ee 0x1342ef81451302) (w 0xd6015800d0006 0x2f540d9809307dd 0xac01a83d7080e 0x9c057803d001a))) (q (q (w 0x14e4369400d8006 0x5c05c84550052 0xa62ef8003001a 0xca408486b309b5) (w 0x169c086802b8072 0x2243cf8123111a 0x2cc00b801b0052 0xc2ef845503fa)) (q (w 0x12200dc00d0172 0xa600b80970a36 0xa401ac5ef0da5 0x122014c003001a) (w 0x6c00b809710ca 0x177c22a81fd0d66 0xd400680b90006 0xe401480f50652)))) (q (q (q (w 0x177c22a81fd0166 0x6c00680b90006 0x2f947e980408053 0x33ac2f78536806b) (w 0xd342d3803511ce 0x25c05e81ff0052 0xc2ef8455002e 0xa600d800d0172)) (q (w 0x26a46078cc11125 0x1e7c39987c70026 0x4e5b08981034a 0x31401ac005012e) (w 0x11540fe86cf064e 0x3400b80b90bbe 0xd201ec0890006 0x5c05e803d17c6))) (q (q (w 0x4c00240358112 0x22405880350b4e 0x17e47a083e90782 0x2f400b801b0052) (w 0x342ef8183012e 0x29da002c0b90006 0x54435983bf0e86 0x44401c802b0652)) (q (w 0x179415b84268027 0x544069810908d2 0x44400985a714ee 0x15c05980170072) (w 0x7f40c18097017a 0xa845ee80b908aa 0xa8c006804b0bbe 0x23ba002c003000a))))))))) (q (q (q (q (q (q (q (w 0x25c00280170022 0x18cc32d4005849e 0x138c25d891f1232 0x190441780410272) (w 0x239c15985fb0782 0x12d42f985f9002e 0x25c10f84d507ce 0x2b22008c5df0006)) (q (w 0x11c05f8eab0d66 0x2f543468d410222 0x3404b8549180a 0x4e0e880390006) (w 0x60c00288ef0046 0x7f412780970022 0xc00685df08aa 0x2a002c0870172))) (q (q (w 0x44c0fe83c30156 0xc0028141094e 0x2c9c18a86ce8023 0x504253814d0142) (w 0x25c025801100ae 0x460028003001a 0x284085883f15e9 0xf8408f81fd019e)) (q (w 0x2f940c688bc8037 0x233c08088c48047 0x1e7c09c8f7f1192 0x6d469684af0112) (w 0x25c01182b30506 0x53405082dd00aa 0x8e47385df094e 0xa0c42e81ff0dbd)))) (q (q (q (w 0x22f465c888d036a 0xb7407c80230e9a 0x30140fe814d0142 0x3400d85df094e) (w 0x2400b80050006 0x16c02b401b8022 0x1b3a00dc01b012e 0xe4050831d064a)) (q (w 0x1400680110036 0x6e06c80408023 0xfa40ff8be50f1e 0xb7441f851711ce) (w 0x7f406780a10216 0xc04b85df094e 0x8e0088017000a 0x5c014c0970059))) (q (q (w 0x32011c0230022 0x28418d83150d9e 0xa40028023008e 0x1f2008c0170022) (w 0x440bb80030096 0x25c0aa802c8047 0x4600880170046 0x87c23181411a41)) (q (w 0x154148805c8047 0xa42a48d408053 0x28416e801a8053 0x2f943c781ff029a) (w 0xa41f4802d09d2 0x25c2ef84a7002e 0x140118011003a 0x258c474401b8006))))) (q (q (q (q (w 0x26043f58155189a 0x6c0bb80170052 0x44274801d012e 0x6e00180050046) (w 0x1a346a0807100b1 0x4c2a48a370016 0x25c00b804503a2 0x8c008801b09d2)) (q (w 0x4e2ef8003000a 0x1cfc1b18dbd0d9d 0x4c00b815517aa 0x8c00881d10036) (w 0x2bc001800d000a 0x42c07e83ee800b 0x255469e8ba702fa 0xd747a580e302ea))) (q (q (w 0x177c26b815b03fa 0x460018097015e 0x183400881fb00c9 0xc0068097000a) (w 0x2f52001c003004e 0xb6a002c1d1035a 0x1ca413d82e10fa6 0x4d409c8303149a)) (q (w 0x180412b833301d6 0x82437e884b0bfe 0x23b447a85670f2e 0x206c45e80c112da) (w 0x25c47786fb149e 0xf3c187400d8006 0x1bf44258601066e 0x23b447a85670412)))) (q (q (q (w 0x13a400180118272 0x1cbc060896d117a 0x3447780970ff2 0xb841a783308027) (w 0x1c9c10281f48037 0x4d412b82510bb2 0x25b43cf877501d6 0x82400d836d0182)) (q (w 0x3cb200ec7f90e5e 0x4d411a82570e52 0x1e7c41d877501d6 0x8242f487f906da) (w 0x130a011c0c112da 0x204c40a87cd196e 0x1d0427383f90c0e 0xcb419787ad0d86))) (q (q (w 0x1a4c32088490402 0x8d43614027826a 0xa7414f8a4d06a2 0x2bba00dc0270036) (w 0x23c6a688770c4a 0x82400e80278112 0x7600188ed11e6 0x34431d80511495)) (q (w 0xa63ba8953115e 0x27b437884371f61 0xae07981790616 0xac10580191095) (w 0x1ccc3cf81cb00a6 0xdb433e88571302 0x3044b685dd0ff2 0x27b2015c6411092)))))) (q (q (q (q (q (w 0x1ca4462830b1d72 0x2546fb82ad02f2 0x3cc01580890132 0x2334727867d0bba) (w 0x231c0c988cf1b2a 0x21244b6836d003a 0xc32080c10ff2 0x239a01ac0970026)) (q (w 0xcdc1a681390a0e 0x1fe439782090662 0x8dc6fc40398006 0x17a478383f507a2) (w 0x220201ec20914c6 0x27404788fd1ebe 0x8e2ec8022807f 0x20543dd85d90079))) (q (q (w 0xe41758f130e52 0x3044b686bd0ca6 0x27404c87f90e5e 0xa201cc003012a) (w 0xe40114029949a 0xe600186bd0ca6 0x145c598811d0d95 0x1e7c603812311ce)) (q (w 0x3044b689810e66 0xdcc213403d8006 0x1c0048e3f07da 0x34ec145811301ba) (w 0x10c33883bd0512 0xb3c6dd846908d6 0x22040fe8d230936 0x274047803f11fa)))) (q (q (q (w 0xc01c803d0112 0x1e0098035012e 0xfd411a87290c15 0x212c030829d0032) (w 0x6624d80ba8013 0xb0a003c0071179 0x20ec3ba823304da 0xd63298407016a)) (q (w 0xcd419b82e1004e 0x13a445e81390412 0x23b400187f90e5e 0x352003c0070026) (w 0x6443b4013825e 0x23c00cc0891a9a 0x25b43298023004f 0x3400e86bd0182))) (q (q (w 0x22f404b800311da 0x2d400c883a801b 0x3044b6840711da 0x6600688bd0006) (w 0x23d401a80150051 0x4c119879715de 0x13a447682091bf2 0x6400187f90e5e)) (q (w 0x3445e80070612 0x25b40084007812e 0x13a43fc872f0182 0x23bc001800d117a) (w 0x2392008c097000e 0x1ecc09188e71a2e 0x2f943ab809d080a 0x23ac01088e88027))))) (q (q (q (q (w 0x56453c84790826 0x24345e6851b0782 0x26043e388ef1122 0x2ffc0018641105e) (w 0x1ccc60388e711ea 0x1e7c09181291302 0x3534472800d012e 0xfc476b40158006)) (q (w 0x247c53c845904fe 0x1f1c2f0801718c6 0x4d40978003180e 0x664c087330f3e) (w 0x1e3c47986930035 0x2f943bc86411092 0x178400c8135025e 0xc0e5844b0ca6))) (q (q (w 0x26043998c070f3e 0x6c48140198bbe 0x4d400c890514fe 0x1e7c60381cb025e) (w 0x1de44c087330bc2 0x19044248be50f1e 0xc2ef844b0ca6 0x25c00680151a9a)) (q (w 0x78c3cf40158006 0x22945b088ea8033 0x21dc474800f0062 0xc4c08733011e) (w 0x239c0df801708a2 0xc00c804b0026 0x22f400680150bc2 0x16cc8128158801b)))) (q (q (q (w 0x23bc47288eb08f2 0x23ac0f988e6801f 0x4e47788e51a9a 0x4a00ac01711d1) (w 0x52007c003001e 0x2745b088a50aea 0x11f438a40138006 0x4c4868877105e)) (q (w 0x4e001809711ea 0x11409588f11121 0x4c473879f051e 0xc04e800f012e) (w 0xac364400f91ca 0x3e00788ee8027 0x26d4369833d02f9 0x25c3068d250d4a))) (q (q (w 0x56007800d0bbe 0x7f40ff835f02c1 0x14c1e58009004a 0x1efc3bc812301d2) (w 0x23b43cb8be50b66 0x6604e818b0d7a 0xd2c34d82dd0811 0x3a400481ff1a16)) (q (w 0x1efc3bc812300a6 0x641358be50b66 0x1af4476879711ea 0x23940018653013a) (w 0x3c0068015012e 0x104c2b28b8c802b 0x48c00b88f511d2 0x11200cc09d0b66))))))) (q (q (q (q (q (q (w 0x23ac00c88e7002e 0xd5200cc003012e 0x1f1c53c889107e2 0x104c3e281851132) (w 0xb421989810f7e 0x25c2f088e9008a 0x6400b8003013a 0x23d2007c8e5001e)) (q (w 0x1e5c0094019812e 0x23b447980190d26 0xc006832b1a9a 0x26ea007c015001e) (w 0x23ac438882d08fe 0x61445287fd0e9a 0x23d400b88e91156 0x22444c087330396))) (q (q (w 0x12c473879f0256 0x23ac017825e8027 0x23a45d788a516c2 0x1fac228801701de) (w 0x23c43b85e11302 0x5602588e70006 0x23a2009c8f50026 0xf2c00b82dd0a8a)) (q (w 0x1ccc3cf81cb0246 0x6e3fc836d1302 0xa4c5778f431531 0x1bf400d8089052e) (w 0x4ec47687970816 0x18bc00188ef0026 0x1bec40d8641105e 0x3f1c448401391ea)))) (q (q (q (w 0x54473879f0256 0x342a00ac8f50096 0x1dc204826b0d36 0x6141e5800905ba) (w 0x1e7c0e5812301d2 0x1de44c087330d7a 0x9c47688f517ca 0x5c474801511da)) (q (w 0x18bc00180130ca6 0x3400787f9109e 0x167c0bc4009812e 0x274c47a868f14b6) (w 0x61444888a503ca 0x4dc09588ab0976 0x23cc47388e902da 0x1ccc0e580e908a2))) (q (q (w 0x1fe41b6879f1302 0x1b32009c32b002e 0xf0420584e3037e 0x12ec24c899b08d2) (w 0x239c474816d10ee 0x2244c087eb08a2 0x8fc009808f002e 0x3c00185e10bbe)) (q (w 0x6a009c009001a 0x25c0998e1b052e 0x23b447787970772 0x206c3fc884f11e6) (w 0x2400980030df6 0x34007862f001a 0x2ebc280804e8027 0x5c0b688e90976))))) (q (q (q (q (w 0x114447988f511ce 0x1fac3ee80970bc2 0x4c004804b1302 0x2cb45424015801e) (w 0x1f5424b895f133a 0x4c00b8f57012e 0x340078009002a 0x761ed87d48037)) (q (w 0x125c7ce8d2f006d 0x6c1ed8017003a 0x3c0068013002a 0xd840b040098012) (w 0x25c3bf88f4801b 0x5c27488e911ca 0x224328400f8012 0x26043f583b30a9a))) (q (q (w 0xf54053803a8027 0x4e427183c10bbe 0x12ec6a0800f117a 0x24274800311d2) (w 0x45c0024015802e 0x2c0648071010a 0xd8406b814d0ec6 0x3c00a887f1856)) (q (w 0x243468bd51a82 0x23d40198bbc800b 0x23bc3208857012e 0x5c474800511e6) (w 0x5ec2b68882800b 0x23a447a88a50976 0x3c033801709d2 0x18c007401b8012)))) (q (q (q (w 0x16002801b0012 0x4e27183c10025 0x111c3b1807116ad 0x5dc009401d803e) (w 0x3c45e80110272 0x5c47484bb000a 0x2a008c00909d2 0xd8400680d7003a)) (q (w 0x3c001801110fe 0x1a345ea8d41000a 0x2544475400b8012 0x23cc04b88f50d26) (w 0x212447688ef0016 0x2427480050c82 0x14031801a800b 0x14ba002c009001e))) (q (q (w 0x13e2005c49b06ba 0x138c6008509026e 0x2008c9810fba 0x2d7c0a6876300f6) (w 0x15ac00883c108d6 0x1fac7e58acd0ad2 0x2f540e889810df6 0x13a425d8ecd0d1a)) (q (w 0x86404b88f50d26 0x23cc00b88e9002a 0x3c203849b0016 0x6004868d000a) (w 0x1fc47484bb0025 0x22f4003813902ee 0x45ea800f09d2 0x32003c0050012)))))) (q (w 0x2e24d8f5f093a 0x23a458a88010031 0x2c479809f002e 0x1a34000800710fe) (w 0x101c00784e90006 0x7444dc8009000a 0x2bc00780050012 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h79 h95 h96 h97 h108 h117 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u53 := (R (R (R Z4074 u32 32) u96 96) u117 117)
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R u1 Z9 1),(R u1 Z9 1)⟩,Z922,(R u98 Z1829 98),Z2654⟩,⟨⟨(R Z294 u66 66),Z3912,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1113 82),Z2026,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4111,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1277,Z2172,(R u125 Z3213 125)⟩,⟨(R u15 Z631 15),(R Z1473 u61 61),Z2357,Z3559⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3808,(R u65 Z118 65),(R u65 Z118 65)⟩,Z963,Z1887,(R Z2697 u114 114)⟩,⟨⟨Z329,Z3944,Z329,Z329⟩,Z1156,Z2053,(R Z2989 u50 50)⟩,⟨⟨(R Z511 u66 66),Z4135,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u82 Z1329 82),Z2226,Z3319⟩,⟨(R Z668 u79 79),Z1535,(R u63 Z2385 63),Z3596⟩⟩,⟨⟨⟨Z186,Z3840,Z186,Z186⟩,(R u82 Z1007 82),(R u98 Z1938 98),Z2773⟩,⟨⟨Z378,Z4039,Z378,Z378⟩,(R Z1203 u32 32),Z2083,(R Z3092 u59 59)⟩,⟨Z542,(R Z1388 u95 95),Z2283,Z3392⟩,⟨(R u15 Z736 15),Z1746,Z2457,Z3682⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3880,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1057,Z1991,(R Z2884 u55 55)⟩,⟨⟨Z404,Z4063,Z404,Z404⟩,Z1239,(R Z2115 u97 97),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z594,Z1430,Z2330,Z3495⟩,⟨Z795,Z1789,Z2594,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,Z935,(R Z1850 u108 108),(R Z2671 u50 50)⟩,⟨⟨Z300,Z3917,Z300,Z300⟩,(R u82 Z1120 82),Z2033,(R u125 Z2955 125)⟩,⟨⟨Z455,Z4115,Z455,Z455⟩,Z1288,(R Z2191 u59 59),(R u63 Z3235 63)⟩,⟨Z637,(R u125 Z1492 125),Z2362,Z3575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z969 u81 81),(R (R Z1904 u97 97) u117 117),(R (R (R u53 Z2721 53) u55 55) u61 61)⟩,⟨⟨Z336,Z3950,Z336,Z336⟩,(R Z1176 u95 95),Z2057,Z2994⟩,⟨⟨(R u15 Z518 15),Z4140,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1337,Z2230,Z3327⟩,⟨Z715,(R Z1548 u96 96),(R u63 Z2394 63),Z3620⟩⟩,⟨⟨⟨Z194,Z3858,Z194,Z194⟩,(R u82 Z1011 82),(R u98 Z1948 98),Z2795⟩,⟨⟨Z386,Z4046,Z386,Z386⟩,Z1214,Z2093,Z3112⟩,⟨Z554,(R (R Z1392 u95 95) u123 123),(R Z2299 u61 61),Z3439⟩,⟨(R u15 Z747 15),Z1763,Z2476,Z3688⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3884,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1074 u81 81) u117 117),(R (R Z2008 u111 111) u119 119),Z2904⟩,⟨⟨(R u1 Z417 1),(R (R Z4069 u32 32) u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1248,(R u34 Z2122 34),Z3195⟩,⟨Z605,(R Z1442 u96 96),Z2335,Z3505⟩,⟨Z821,(R Z1794 u97 97),(R (R Z2616 u55 55) u59 59),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3791,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z941 u17 17),(R u53 Z1860 53),Z2680⟩,⟨⟨(R u15 Z309 15),(R (R Z3925 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1130,Z2042,Z2965⟩,⟨⟨Z491,Z4122,Z491,Z491⟩,(R u18 Z1303 18),Z2211,(R u63 Z3265 63)⟩,⟨Z651,Z1507,Z2368,Z3582⟩⟩,⟨⟨⟨Z146,Z3829,Z146,Z146⟩,(R u18 Z974 18),(R u34 Z1911 34),Z2753⟩,⟨⟨(R Z348 u79 79),Z3957,(R Z348 u79 79),(R Z348 u79 79)⟩,(R (R Z1181 u95 95) u119 119),Z2064,Z3004⟩,⟨⟨(R u15 Z525 15),Z4157,(R u15 Z525 15),(R u15 Z525 15)⟩,(R Z1363 u59 59),Z2235,Z3335⟩,⟨Z720,(R u63 Z1571 63),(R u63 (R u15 Z2401 15) 63),Z3637⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3863,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u53 Z1027 53),Z1958,(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z392,(R (R Z4050 u32 32) u96 96),Z392,Z392⟩,Z1227,Z2100,(R (R Z3121 u108 108) u123 123)⟩,⟨(R Z561 u79 79),Z1403,(R u125 Z2308 125),Z3463⟩,⟨Z777,(R Z1768 u33 33),(R (R Z2485 u111 111) u128 128),Z3704⟩⟩,⟨⟨⟨Z275,Z3896,Z275,Z275⟩,(R u18 Z1083 18),Z2013,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),(R (R Z4076 u32 32) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1259 u17 17),(R u98 Z2148 98),(R Z3199 u61 61)⟩,⟨(R Z615 u108 108),Z1447,Z2342,Z3538⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z1800 34),(R (R Z2641 u119 119) u123 123),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3801,(R u1 Z103 1),(R u1 Z103 1)⟩,Z952,(R u53 Z1872 53),Z2691⟩,⟨⟨(R u15 Z317 15),Z3931,(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1151 u55 55),Z2046,Z2971⟩,⟨⟨Z504,Z4129,Z504,Z504⟩,(R u82 Z1322 82),(R (R Z2220 u108 108) u123 123),(R u63 Z3270 63)⟩,⟨Z663,(R Z1526 u32 32),Z2374,Z3591⟩⟩,⟨⟨⟨Z174,Z3833,Z174,Z174⟩,(R u82 Z997 82),(R u34 Z1924 34),(R u53 Z2761 53)⟩,⟨⟨Z362,(R (R Z4019 u32 32) u96 96),Z362,Z362⟩,Z1188,Z2074,(R Z3016 u114 114)⟩,⟨⟨(R u15 Z531 15),Z4166,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1369,Z2242,Z3352⟩,⟨(R u15 Z725 15),(R u98 Z1735 98),Z2448,Z3644⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u53 Z1043 53),(R Z1982 u55 55),(R Z2880 u55 55)⟩,⟨⟨Z400,Z4056,Z400,Z400⟩,(R Z1233 u96 96),Z2109,(R u127 (R u125 Z3153 125) 127)⟩,⟨Z574,Z1423,(R u125 Z2321 125),Z3488⟩,⟨(R u15 Z782 15),Z1778,(R u53 Z2499 53),Z3719⟩⟩,⟨⟨⟨Z287,Z3906,Z287,Z287⟩,(R u82 Z1103 82),Z2019,Z2922⟩,⟨⟨(R u65 Z440 65),Z4104,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1265,(R u98 Z2161 98),(R u125 Z3209 125)⟩,⟨(R u15 Z621 15),Z1464,Z2351,Z3543⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),(R (R Z2646 u119 119) u123 123),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3765,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z924,(R u98 Z1837 98),Z2655⟩,⟨⟨(R Z296 u66 66),Z3914,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1114 82),Z2028,(R u125 Z2944 125)⟩,⟨⟨(R u65 Z449 65),Z4112,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1282 u81 81),Z2174,Z3220⟩,⟨(R u15 Z632 15),(R u125 Z1480 125),Z2358,Z3560⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3809,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z964 u81 81),Z1893,(R Z2699 u114 114)⟩,⟨⟨Z330,Z3945,Z330,Z330⟩,Z1158,Z2054,(R Z2990 u50 50)⟩,⟨⟨Z512,Z4137,Z512,Z512⟩,(R u82 Z1331 82),Z2227,Z3321⟩,⟨(R Z670 u79 79),Z1536,(R u63 Z2388 63),Z3601⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3847,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1008 82),(R u98 Z1942 98),(R Z2779 u50 50)⟩,⟨⟨Z380,Z4040,Z380,Z380⟩,(R Z1208 u32 32),(R Z2086 u33 33),(R Z3093 u59 59)⟩,⟨Z546,(R (R Z1389 u95 95) u123 123),Z2285,Z3397⟩,⟨(R u15 Z738 15),Z1751,Z2458,Z3683⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1063,Z1997,Z2897⟩,⟨⟨Z405,Z4064,Z405,Z405⟩,Z1242,(R Z2116 u97 97),(R u125 (R Z3175 u117 117) 125)⟩,⟨Z597,Z1436,Z2331,Z3496⟩,⟨Z814,Z1790,Z2598,Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3786,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z936,Z1852,(R Z2673 u50 50)⟩,⟨⟨(R u15 Z302 15),Z3918,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u82 Z1121 82),Z2039,(R u125 Z2956 125)⟩,⟨⟨Z486,Z4118,Z486,Z486⟩,(R u18 Z1293 18),(R Z2193 u59 59),(R u63 Z3236 63)⟩,⟨Z638,(R u125 Z1493 125),Z2363,Z3577⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z971 18),Z1905,(R (R (R u53 Z2722 53) u55 55) u61 61)⟩,⟨⟨Z342,Z3951,Z342,Z342⟩,(R (R Z1177 u95 95) u119 119),Z2059,Z2995⟩,⟨⟨(R u15 Z519 15),Z4154,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1341,Z2231,Z3328⟩,⟨Z716,(R u63 Z1566 63),(R u63 Z2396 63),Z3632⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3859,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1012 82),(R u98 Z1949 98),(R (R Z2800 u114 114) u117 117)⟩,⟨⟨Z387,Z4047,Z387,Z387⟩,Z1215,Z2094,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z558,(R (R Z1393 u95 95) u123 123),(R Z2300 u61 61),Z3445⟩,⟨(R u15 Z748 15),Z1764,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3691⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3885,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1076,(R (R Z2009 u111 111) u119 119),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),(R (R Z4070 u32 32) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1251,(R u34 Z2125 34),Z3196⟩,⟨Z612,(R Z1443 u96 96),Z2337,Z3506⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1795 u97 97),(R (R Z2619 u55 55) u59 59),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3793,(R u1 Z100 1),(R u1 Z100 1)⟩,Z948,(R u53 Z1866 53),Z2681⟩,⟨⟨Z310,Z3928,Z310,Z310⟩,Z1132,Z2043,Z2966⟩,⟨⟨Z492,Z4123,Z492,Z492⟩,(R u18 Z1306 18),(R (R (R Z2217 u108 108) u111 111) u123 123),(R u63 Z3266 63)⟩,⟨Z652,Z1509,Z2369,Z3585⟩⟩,⟨⟨⟨Z159,Z3830,Z159,Z159⟩,(R u18 Z981 18),(R u34 Z1916 34),(R u53 Z2755 53)⟩,⟨⟨(R Z352 u79 79),Z3958,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1182,Z2065,Z3007⟩,⟨⟨Z528,Z4162,Z528,Z528⟩,(R Z1364 u59 59),Z2236,Z3337⟩,⟨Z721,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z2402 15) 63),Z3639⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3866,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u53 Z1032 53),Z1962,Z2859⟩,⟨⟨Z395,Z4053,Z395,Z395⟩,(R Z1229 u96 96),Z2102,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R Z563 u79 79),Z1404,Z2309,Z3464⟩,⟨(R u15 Z778 15),(R Z1769 u33 33),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3706⟩⟩,⟨⟨⟨Z276,Z3901,Z276,Z276⟩,(R u18 Z1087 18),Z2014,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),(R (R Z4077 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1260 u17 17),(R u98 Z2151 98),(R Z3200 u61 61)⟩,⟨(R Z616 u108 108),Z1452,Z2343,Z3539⟩,⟨(R Z829 u96 96),(R u34 Z1801 34),(R (R Z2642 u119 119) u123 123),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3803,(R u1 Z104 1),(R u1 Z104 1)⟩,Z960,(R Z1874 u33 33),Z2692⟩,⟨⟨(R u15 Z318 15),Z3937,(R u15 Z318 15),(R u15 Z318 15)⟩,(R Z1153 u55 55),Z2047,Z2972⟩,⟨⟨(R Z506 u66 66),Z4130,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u82 Z1323 82),(R (R (R Z2221 u108 108) u111 111) u123 123),(R u63 Z3272 63)⟩,⟨Z664,Z1532,Z2375,Z3593⟩⟩,⟨⟨⟨Z176,Z3835,Z176,Z176⟩,(R u82 Z998 82),(R u98 Z1932 98),(R u53 Z2762 53)⟩,⟨⟨Z363,Z4034,Z363,Z363⟩,Z1189,Z2076,(R Z3017 u114 114)⟩,⟨⟨Z532,Z4167,Z532,Z532⟩,Z1370,Z2247,Z3380⟩,⟨(R u15 Z726 15),(R u98 Z1736 98),Z2450,Z3651⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3875,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1044 u17 17),(R Z1983 u55 55),(R Z2881 u55 55)⟩,⟨⟨Z401,Z4059,Z401,Z401⟩,(R Z1234 u96 96),(R Z2111 u97 97),(R u127 (R u125 Z3154 125) 127)⟩,⟨Z588,Z1424,(R u125 Z2322 125),Z3489⟩,⟨(R u15 Z784 15),Z1779,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3721⟩⟩,⟨⟨⟨Z288,Z3907,Z288,Z288⟩,(R u82 Z1107 82),Z2020,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4105,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1267,(R u98 Z2163 98),(R u125 Z3210 125)⟩,⟨(R u15 Z622 15),(R Z1469 u61 61),Z2354,Z3546⟩,⟨(R u82 Z910 82),(R u34 Z1814 34),Z2647,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,Z926,(R u98 Z1838 98),Z2656⟩,⟨⟨(R Z298 u66 66),Z3915,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),Z2029,Z2946⟩,⟨⟨(R u65 Z450 65),Z4113,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1285 u81 81),Z2179,Z3222⟩,⟨(R u15 Z633 15),(R u125 Z1482 125),Z2359,Z3561⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z966 u81 81),(R (R Z1901 u97 97) u117 117),(R u53 Z2706 53)⟩,⟨⟨Z332,(R (R Z3946 u32 32) u96 96),Z332,Z332⟩,Z1161,Z2055,(R Z2991 u50 50)⟩,⟨⟨(R u15 Z513 15),Z4138,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u82 Z1332 82),Z2228,Z3323⟩,⟨Z671,Z1545,(R u63 Z2390 63),Z3603⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3848,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),(R u98 Z1943 98),Z2793⟩,⟨⟨Z384,Z4041,Z384,Z384⟩,Z1211,(R Z2088 u33 33),(R Z3094 u59 59)⟩,⟨Z547,(R (R Z1390 u95 95) u123 123),Z2294,Z3399⟩,⟨(R u15 Z741 15),Z1752,Z2459,Z3684⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3882,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1071 u81 81) u117 117),(R (R Z2005 u111 111) u119 119),Z2898⟩,⟨⟨Z406,(R (R Z4067 u32 32) u96 96),Z406,Z406⟩,Z1245,Z2117,Z3177⟩,⟨Z599,Z1440,Z2332,Z3498⟩,⟨Z816,Z1791,Z2604,Z3735⟩⟩⟩,⟨⟨⟨⟨Z88,Z3787,Z88,Z88⟩,Z937,Z1854,Z2678⟩,⟨⟨(R u15 Z305 15),Z3923,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1126,Z2040,(R u125 Z2957 125)⟩,⟨⟨Z488,Z4120,Z488,Z488⟩,(R u18 Z1297 18),(R Z2195 u59 59),(R u63 Z3246 63)⟩,⟨Z643,(R Z1494 u95 95),Z2364,Z3578⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z972 18),(R u34 Z1906 34),(R (R (R u53 Z2724 53) u55 55) u61 61)⟩,⟨⟨Z345,Z3952,Z345,Z345⟩,(R (R Z1179 u95 95) u119 119),Z2060,Z2997⟩,⟨⟨Z522,Z4155,Z522,Z522⟩,Z1349,Z2232,Z3331⟩,⟨Z718,(R u63 Z1568 63),(R u63 (R u15 Z2398 15) 63),Z3633⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3860,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1021,(R u98 Z1950 98),(R (R Z2801 u114 114) u117 117)⟩,⟨⟨Z388,Z4048,Z388,Z388⟩,Z1218,Z2096,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z559 u79 79),Z1394,(R Z2302 u61 61),Z3460⟩,⟨(R u15 Z749 15),Z1765,(R (R Z2483 u108 108) u111 111),Z3697⟩⟩,⟨⟨⟨Z244,Z3886,Z244,Z244⟩,(R u18 Z1077 18),(R (R Z2010 u111 111) u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),(R (R Z4073 u32 32) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1254,(R u34 Z2128 34),Z3197⟩,⟨(R Z613 u108 108),(R Z1445 u96 96),Z2339,Z3517⟩,⟨(R (R Z826 u79 79) u96 96),(R Z1796 u97 97),(R (R Z2620 u55 55) u59 59),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3799,(R u1 Z101 1),(R u1 Z101 1)⟩,Z950,Z1867,Z2682⟩,⟨⟨(R u15 Z314 15),Z3929,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1135,Z2044,Z2968⟩,⟨⟨Z497,Z4124,Z497,Z497⟩,(R u82 Z1316 82),(R (R Z2218 u108 108) u111 111),(R u63 Z3267 63)⟩,⟨Z653,Z1510,Z2370,Z3586⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3831,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z983 18),(R u34 Z1917 34),(R u53 Z2756 53)⟩,⟨⟨Z353,Z3959,Z353,Z353⟩,Z1185,Z2067,(R Z3012 u114 114)⟩,⟨⟨(R u15 Z529 15),Z4163,(R u15 Z529 15),(R u15 Z529 15)⟩,(R Z1366 u59 59),Z2240,Z3339⟩,⟨Z722,(R u63 (R u15 Z1573 15) 63),Z2435,Z3641⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3868,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u53 Z1038 53),Z1971,Z2870⟩,⟨⟨Z398,Z4054,Z398,Z398⟩,(R Z1230 u96 96),Z2103,(R (R Z3123 u108 108) u128 128)⟩,⟨(R Z564 u79 79),(R Z1415 u32 32),(R u125 Z2310 125),Z3465⟩,⟨(R u15 Z779 15),(R Z1770 u33 33),(R (R Z2487 u108 108) u128 128),Z3716⟩⟩,⟨⟨⟨Z277,Z3902,Z277,Z277⟩,(R u18 Z1089 18),Z2016,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z434 65),(R (R Z4078 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1262,(R u98 Z2152 98),(R Z3201 u61 61)⟩,⟨(R Z617 u108 108),Z1453,Z2344,Z3540⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1802 34),(R Z2643 u119 119),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3805,(R u65 Z116 65),(R u65 Z116 65)⟩,Z961,Z1880,Z2693⟩,⟨⟨(R u15 Z320 15),Z3938,(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1154 u55 55),Z2051,Z2977⟩,⟨⟨(R Z509 u66 66),Z4131,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1325 82),(R (R Z2222 u111 111) u123 123),Z3317⟩,⟨(R Z666 u79 79),Z1533,Z2376,Z3594⟩⟩,⟨⟨⟨Z184,Z3837,Z184,Z184⟩,(R u82 Z999 82),(R u98 Z1936 98),Z2767⟩,⟨⟨Z373,(R (R Z4035 u32 32) u96 96),Z373,Z373⟩,Z1192,Z2077,Z3071⟩,⟨Z536,Z1375,Z2276,Z3382⟩,⟨(R u15 Z729 15),(R u98 Z1739 98),Z2453,Z3670⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3876,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1051,(R Z1984 u55 55),(R Z2882 u55 55)⟩,⟨⟨Z402,Z4061,Z402,Z402⟩,Z1235,(R Z2112 u97 97),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z590,Z1428,(R Z2324 u111 111),Z3491⟩,⟨(R u15 Z786 15),Z1780,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3722⟩⟩,⟨⟨⟨Z289,Z3908,Z289,Z289⟩,(R u82 Z1108 82),Z2021,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4108,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1273,(R Z2166 u108 108),(R u125 Z3211 125)⟩,⟨Z628,(R Z1470 u61 61),Z2355,Z3547⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1826 98),Z2652,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,(R u98 Z1841 98),(R Z2670 u50 50)⟩,⟨⟨(R Z299 u66 66),Z3916,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1119 82),Z2031,Z2948⟩,⟨⟨(R u65 Z452 65),Z4114,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1286 u81 81),Z2185,(R Z3229 u128 128)⟩,⟨(R u15 Z634 15),(R u125 Z1491 125),Z2361,Z3574⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z967 u81 81),(R (R Z1903 u97 97) u117 117),(R u53 Z2710 53)⟩,⟨⟨Z333,Z3949,Z333,Z333⟩,Z1167,Z2056,Z2992⟩,⟨⟨(R u15 Z517 15),Z4139,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u82 Z1334 82),Z2229,Z3325⟩,⟨Z680,Z1546,(R u63 (R u15 Z2392 15) 63),Z3613⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3854,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),(R u98 Z1944 98),Z2794⟩,⟨⟨Z385,Z4044,Z385,Z385⟩,Z1212,Z2091,(R Z3096 u59 59)⟩,⟨Z548,(R Z1391 u123 123),(R Z2297 u61 61),Z3427⟩,⟨(R u15 Z746 15),Z1754,Z2460,Z3686⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3883,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1072 u81 81) u117 117),(R Z2006 u111 111),Z2901⟩,⟨⟨(R u1 Z414 1),(R (R Z4068 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1247,(R u34 Z2119 34),Z3194⟩,⟨Z603,(R Z1441 u96 96),Z2333,Z3500⟩,⟨Z818,Z1792,(R (R Z2615 u55 55) u59 59),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3789,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z940 u17 17),(R u53 Z1855 53),Z2679⟩,⟨⟨(R u15 Z308 15),Z3924,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1129,Z2041,(R Z2962 u123 123)⟩,⟨⟨Z489,Z4121,Z489,Z489⟩,(R u18 Z1299 18),(R Z2196 u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z650,Z1500,Z2367,Z3579⟩⟩,⟨⟨⟨Z139,Z3826,Z139,Z139⟩,(R u18 Z973 18),(R u34 Z1910 34),(R (R (R u53 Z2726 53) u55 55) u61 61)⟩,⟨⟨(R Z347 u79 79),Z3955,(R Z347 u79 79),(R Z347 u79 79)⟩,(R (R Z1180 u95 95) u119 119),Z2063,Z3003⟩,⟨⟨(R u15 Z524 15),Z4156,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1355,Z2233,Z3333⟩,⟨Z719,(R u63 (R u15 Z1569 15) 63),(R u63 Z2399 63),Z3635⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3861,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1023,Z1955,(R (R Z2802 u114 114) u117 117)⟩,⟨⟨Z391,Z4049,Z391,Z391⟩,Z1224,Z2097,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨(R Z560 u79 79),Z1398,Z2307,Z3462⟩,⟨(R u15 Z750 15),Z1766,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3703⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3895,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1081 18),Z2011,(R Z2908 u119 119)⟩,⟨⟨(R u1 Z423 1),(R (R Z4075 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1256 u17 17),(R u34 Z2134 34),(R Z3198 u61 61)⟩,⟨(R Z614 u108 108),(R Z1446 u96 96),Z2341,Z3524⟩,⟨(R (R Z827 u79 79) u96 96),Z1799,Z2630,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3800,(R u1 Z102 1),(R u1 Z102 1)⟩,Z951,(R u53 Z1868 53),Z2690⟩,⟨⟨(R u15 Z315 15),Z3930,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1141,Z2045,Z2969⟩,⟨⟨Z498,Z4127,Z498,Z498⟩,(R u82 Z1319 82),(R (R (R Z2219 u108 108) u111 111) u123 123),(R u63 Z3269 63)⟩,⟨Z654,Z1520,Z2371,Z3589⟩⟩,⟨⟨⟨Z172,Z3832,Z172,Z172⟩,(R u18 Z985 18),(R u34 Z1922 34),(R u53 Z2757 53)⟩,⟨⟨Z361,Z3960,Z361,Z361⟩,Z1186,Z2070,(R Z3015 u114 114)⟩,⟨⟨(R u15 Z530 15),Z4164,(R u15 Z530 15),(R u15 Z530 15)⟩,(R Z1367 u59 59),Z2241,Z3341⟩,⟨Z723,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2446,Z3642⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3873,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u53 Z1039 53),(R Z1979 u55 55),Z2872⟩,⟨⟨Z399,Z4055,Z399,Z399⟩,(R Z1232 u96 96),Z2106,(R u127 (R u125 Z3151 125) 127)⟩,⟨Z565,(R Z1420 u32 32),(R u125 Z2319 125),Z3467⟩,⟨(R u15 Z781 15),Z1777,Z2488,Z3718⟩⟩,⟨⟨⟨Z281,(R (R Z3903 u32 32) u96 96),Z281,Z281⟩,(R u18 Z1094 18),Z2017,Z2912⟩,⟨⟨(R u65 Z437 65),Z4103,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1264,(R u98 Z2160 98),(R u125 Z3208 125)⟩,⟨Z618,Z1455,Z2345,Z3542⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),(R (R Z2645 u119 119) u123 123),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3806,(R u65 Z117 65),(R u65 Z117 65)⟩,Z962,Z1882,(R Z2696 u114 114)⟩,⟨⟨Z323,Z3939,Z323,Z323⟩,(R Z1155 u55 55),Z2052,Z2978⟩,⟨⟨(R Z510 u66 66),Z4132,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1328 82),Z2224,Z3318⟩,⟨(R Z667 u79 79),Z1534,Z2380,Z3595⟩⟩,⟨⟨⟨Z185,Z3839,Z185,Z185⟩,(R u82 Z1000 82),(R u98 Z1937 98),Z2768⟩,⟨⟨Z377,Z4038,Z377,Z377⟩,Z1198,Z2080,Z3086⟩,⟨Z541,Z1381,Z2281,Z3385⟩,⟨(R u15 Z735 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2456,Z3680⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1052,Z1985,(R Z2883 u55 55)⟩,⟨⟨Z403,Z4062,Z403,Z403⟩,Z1236,(R Z2114 u97 97),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z593,Z1429,Z2329,Z3493⟩,⟨Z792,Z1781,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3724⟩⟩,⟨⟨⟨Z293,Z3909,Z293,Z293⟩,(R u82 Z1109 82),Z2025,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4110,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1274,Z2170,(R u125 Z3212 125)⟩,⟨(R u15 Z630 15),(R Z1471 u61 61),Z2356,Z3553⟩,⟨Z917,(R u98 Z1828 98),Z2653,Z3763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
