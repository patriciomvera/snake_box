import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2512245 : Store4 := (node (node (node (node (node (lf 90119) (lf 48934106587159) (lf 90119) (lf 90119)) (node (lf 86441664369572614550765582) (lf 58830516477995) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11879702673) (lf 3359035) (lf 11879702673) (lf 11879702673)) (node (lf 1630279) (lf 3539325) (lf 1630279) (lf 1630279))) (node (node (lf 43433863553039) (lf 729113) (lf 43433863553039) (lf 43433863553039)) (node (lf 2214797329) (lf 25233784888) (lf 2214797329) (lf 2214797329)) (node (lf 12349530262) (lf 3342661) (lf 12349530262) (lf 12349530262)) (node (lf 50033081278475) (lf 86871887822876) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 5570453523) (lf 761933) (lf 5570453523) (lf 5570453523)) (node (lf 3825606697) (lf 3449251) (lf 3825606697) (lf 3825606697)) (node (lf 11584834534455803985946) (lf 3375457) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 44535523106831) (lf 1785946) (lf 44535523106831) (lf 44535523106831))) (node (node (lf 50029859659795) (lf 7181492323) (lf 50029859659795) (lf 50029859659795)) (node (lf 26941189349391) (lf 3309863) (lf 26941189349391) (lf 26941189349391)) (node (lf 516143) (lf 3244397) (lf 516143) (lf 516143)) (node (lf 12396576851988690042896) (lf 128656685744206) (lf 12396576851988690042896) (lf 12396576851988690042896)))) (node (node (node (lf 4764852231) (lf 12617996333166656798742) (lf 4764852231) (lf 4764852231)) (node (lf 88521357582479) (lf 1933547) (lf 88521357582479) (lf 88521357582479)) (node (lf 3959840787) (lf 3350935) (lf 3959840787) (lf 3959840787)) (node (lf 117661570236615) (lf 3441023) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 43433863667727) (lf 12765570287955624935450) (lf 43433863667727) (lf 43433863667727)) (node (lf 88521357631641) (lf 25502122044) (lf 88521357631641) (lf 88521357631641)) (node (lf 3825655833) (lf 3260753) (lf 3825655833) (lf 3825655833)) (node (lf 128656686547147) (lf 1294366) (lf 128656686547147) (lf 128656686547147))) (node (node (lf 30238650327047) (lf 778331) (lf 30238650327047) (lf 30238650327047)) (node (lf 58827831894059) (lf 3383707) (lf 58827831894059) (lf 58827831894059)) (node (lf 1548349) (lf 3514795) (lf 1548349) (lf 1548349)) (node (lf 12322848423038629232654) (lf 102266795671606) (lf 12322848423038629232654) (lf 12322848423038629232654))) (node (node (lf 102815008792731) (lf 56631493189671) (lf 102815008792731) (lf 102815008792731)) (node (lf 11142112670088899641358) (lf 3408175) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 4228243487) (lf 3359091) (lf 4228243487) (lf 4228243487)) (node (lf 1728595) (lf 128658296356966) (lf 1728595) (lf 1728595)))) (node (node (node (lf 1812062219) (lf 972895731106496662) (lf 1812062219) (lf 1812062219)) (node (lf 87971601760398) (lf 7315742765) (lf 87971601760398) (lf 87971601760398)) (node (lf 3825639445) (lf 3473729) (lf 3825639445) (lf 3825639445)) (node (lf 7047094345) (lf 86871082516496) (lf 7047094345) (lf 7047094345))) (node (node (lf 113811198828687) (lf 120960977617098) (lf 113811198828687) (lf 113811198828687)) (node (lf 56628003282983) (lf 3187075) (lf 56628003282983) (lf 56628003282983)) (node (lf 466969) (lf 3424599) (lf 466969) (lf 466969)) (node (lf 6241787981) (lf 119857371365406) (lf 6241787981) (lf 6241787981))) (node (node (lf 118208171548823) (lf 6376087631) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288703019) (lf 3522847) (lf 3288703019) (lf 3288703019)) (node (lf 499771) (lf 3342691) (lf 499771) (lf 499771)) (node (lf 114363102445710) (lf 128655075131446) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 51131384569877) (lf 15571148998) (lf 51131384569877) (lf 51131384569877)) (node (lf 1433742) (lf 3162419) (lf 1433742) (lf 1433742)) (node (lf 1441185969645944864) (lf 3375481) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 120410953392339))) (node (node (node (lf 13691388045) (lf 729175) (lf 13691388045) (lf 13691388045)) (node (lf 270367) (lf 24831082546) (lf 270367) (lf 270367)) (node (lf 11437260579666835947542) (lf 3178821) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 13490512009) (lf 113259361976336) (lf 13490512009) (lf 13490512009))) (node (node (lf 3422740499) (lf 1810525) (lf 3422740499) (lf 3422740499)) (node (lf 10847144907794660253702) (lf 3293443) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 33539064422427) (lf 3391835) (lf 33539064422427) (lf 33539064422427)) (node (lf 15906480331) (lf 1490998) (lf 15906480331) (lf 15906480331))) (node (node (lf 1253401) (lf 6241853473) (lf 1253401) (lf 1253401)) (node (lf 7315267629) (lf 3309861) (lf 7315267629) (lf 7315267629)) (node (lf 499741) (lf 3309929) (lf 499741) (lf 499741)) (node (lf 5436465225) (lf 126456320278586) (lf 5436465225) (lf 5436465225))) (node (node (lf 1302559) (lf 7047274537) (lf 1302559) (lf 1302559)) (node (lf 3288719377) (lf 3359031) (lf 3288719377) (lf 3288719377)) (node (lf 1679561) (lf 3219847) (lf 1679561) (lf 1679561)) (lf 6241820755)))) (node (node (node (node (lf 141838208024582) (lf 12617996333166656897094) (lf 141838208024582) (lf 141838208024582)) (node (lf 86441664369572064459407374) (lf 1630362445917470794) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 3691421747) (lf 3391803) (lf 3691421747) (lf 3691421747)) (node (lf 56630687948871) (lf 3359103) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 25840603750411) (lf 1794139) (lf 25840603750411) (lf 25840603750411)) (node (lf 2214797329) (lf 25233653816) (lf 2214797329) (lf 2214797329)) (node (lf 12349530262) (lf 3244363) (lf 12349530262) (lf 12349530262)) (node (lf 12175328519691929477130) (lf 1277980) (lf 12175328519691929477130) (lf 12175328519691929477130))) (node (node (lf 1237015) (lf 761885) (lf 1237015) (lf 1237015)) (node (lf 7046832169) (lf 3482023) (lf 7046832169) (lf 7046832169)) (node (lf 1540283) (lf 3408225) (lf 1540283) (lf 1540283)) (node (lf 43435743043599) (lf 1884262) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 32437673615371) (lf 194620672491619) (lf 32437673615371) (lf 32437673615371)) (node (lf 26941189316623) (lf 3162411) (lf 26941189316623) (lf 26941189316623)) (node (lf 516127) (lf 3309933) (lf 516127) (lf 516127)) (node (lf 14027448525) (lf 119861129461846) (lf 14027448525) (lf 14027448525)))) (node (node (node (lf 2617434119) (lf 12617996332616565440534) (lf 2617434119) (lf 2617434119)) (node (lf 87421577519247) (lf 1925322) (lf 87421577519247) (lf 87421577519247)) (node (lf 11289668611578937106450) (lf 3375425) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 5436416071) (lf 3473791) (lf 5436416071) (lf 5436416071))) (node (node (lf 96217938927759) (lf 12765570287405265141786) (lf 96217938927759) (lf 96217938927759)) (node (lf 88521357631633) (lf 778303) (lf 88521357631633) (lf 88521357631633)) (node (lf 466999) (lf 3277139) (lf 466999) (lf 466999)) (node (lf 128657491853515) (lf 100066161770526) (lf 128657491853515) (lf 128657491853515))) (node (node (lf 47830836371463) (lf 778327) (lf 47830836371463) (lf 47830836371463)) (node (lf 58827026554891) (lf 3522841) (lf 58827026554891) (lf 58827026554891)) (node (lf 4094124085) (lf 3539297) (lf 4094124085) (lf 4094124085)) (node (lf 113813078204559) (lf 113261912113206) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 120407194837147) (lf 1612345848116297798) (lf 120407194837147) (lf 120407194837147)) (node (lf 11142112669538808283150) (lf 3457327) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 4094107697) (lf 3391859) (lf 4094107697) (lf 4094107697)) (lf 6107619411))) (node (node (node (lf 5033287691) (lf 118761685827734) (lf 5033287691) (lf 5033287691)) (node (lf 87421510402190) (lf 1639370194860736556) (lf 87421510402190) (lf 87421510402190)) (node (lf 1499191) (lf 3506497) (lf 1499191) (lf 1499191)) (node (lf 7047159881) (lf 1179664) (lf 7047159881) (lf 7047159881))) (node (node (lf 1187857) (lf 120960977617050) (lf 1187857) (lf 1187857)) (node (lf 56628540153895) (lf 3195139) (lf 56628540153895) (lf 56628540153895)) (node (lf 12416630936) (lf 3490135) (lf 12416630936) (lf 12416630936)) (node (lf 7315529805) (lf 126454441230366) (lf 7315529805) (lf 7315529805))) (node (node (lf 118209782161559) (lf 6376087583) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009387) (lf 3178789) (lf 4094009387) (lf 4094009387)) (node (lf 4094124077) (lf 3424615) (lf 4094124077) (lf 4094124077)) (node (lf 113813011087502) (lf 113262180548666) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 85837127663781805736280084) (lf 1900775) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1450033) (lf 3277107) (lf 1450033) (lf 1450033)) (node (lf 1441185969377509408) (lf 3424633) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 14363033811))) (node (node (node (lf 1171471) (lf 5973401625) (lf 1171471) (lf 1171471)) (node (lf 2214830105) (lf 24830951474) (lf 2214830105) (lf 2214830105)) (node (lf 11437260579666835849238) (lf 3195205) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1663051) (lf 1245208) (lf 1663051) (lf 1663051))) (node (node (lf 5570224147) (lf 6241869901) (lf 5570224147) (lf 5570224147)) (node (lf 10847144912192706764806) (lf 3326211) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 32439015923739) (lf 3440987) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832771277) (lf 1523770) (lf 14832771277) (lf 14832771277))) (node (node (lf 84628054252200188107210772) (lf 1585318752055656480) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 7315365933) (lf 3326245) (lf 7315365933) (lf 7315365933)) (node (lf 1548444) (lf 3342697) (lf 1548444) (lf 1548444)) (node (lf 5436465169) (lf 128655343566906) (lf 5436465169) (lf 5436465169))) (node (node (lf 17044242358287) (lf 1621353597059530792) (lf 17044242358287) (lf 17044242358287)) (node (lf 3288702993) (lf 3408183) (lf 3288702993) (lf 3288702993)) (node (lf 1745097) (lf 3375485) (lf 1745097) (lf 1745097)) (lf 5973385237)))) (node (node (node (node (lf 1543626759) (lf 103366625961301253300994070) (lf 1543626759) (lf 1543626759)) (node (lf 88521357615255) (lf 1630362445917470762) (lf 88521357615255) (lf 88521357615255)) (node (lf 3959873587) (lf 3473723) (lf 3959873587) (lf 3959873587)) (node (lf 127008023060679) (lf 3383707) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 43432789794827) (lf 12765570287955625001034) (lf 43432789794827) (lf 43432789794827)) (node (lf 270361) (lf 25502253148) (lf 270361) (lf 270361)) (node (lf 1499286) (lf 3293515) (lf 1499286) (lf 1499286)) (node (lf 129207314800843) (lf 102265050841116) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 30238650327059) (lf 121510733455517) (lf 30238650327059) (lf 30238650327059)) (node (lf 7046897705) (lf 3514795) (lf 7046897705) (lf 7046897705)) (node (lf 12617998490) (lf 3440993) (lf 12617998490) (lf 12617998490)) (node (lf 12322848423588720623630) (lf 1917034) (lf 12322848423588720623630) (lf 12322848423588720623630))) (node (node (lf 50029859659787) (lf 1892455) (lf 50029859659787) (lf 50029859659787)) (node (lf 11142112670088899674150) (lf 3309867) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 4228341791) (lf 3285391) (lf 4228341791) (lf 4228341791)) (node (lf 14027448521) (lf 126458467762266) (lf 14027448521) (lf 14027448521)))) (node (node (node (lf 4764917767) (lf 118211661586583) (lf 4764917767) (lf 4764917767)) (node (lf 87971601793174) (lf 1941613) (lf 87971601793174) (lf 87971601793174)) (node (lf 4094074931) (lf 3408193) (lf 4094074931) (lf 4094074931)) (node (lf 5973286983) (lf 3506559) (lf 5973286983) (lf 5973286983))) (node (node (lf 113810124972175) (lf 121510733439179) (lf 113810124972175) (lf 113810124972175)) (node (lf 88521357598865) (lf 25636356158) (lf 88521357598865) (lf 88521357598865)) (node (lf 466997) (lf 3293523) (lf 466997) (lf 466997)) (node (lf 5436448843) (lf 102265185058846) (lf 5436448843) (lf 5436448843))) (node (node (lf 47832447049751) (lf 778319) (lf 47832447049751) (lf 47832447049751)) (node (lf 10994520702001000833034) (lf 3490077) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 4094124077) (lf 3228003) (lf 4094124077) (lf 4094124077)) (node (lf 114363102478534) (lf 119858981978166) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 120409073885339) (lf 1612345848116297766) (lf 120409073885339) (lf 120409073885339)) (node (lf 1441967) (lf 3522863) (lf 1441967) (lf 1441967)) (node (lf 1441185969646010416) (lf 3424627) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 50033618214931))) (node (node (node (lf 2885902347) (lf 118211594469526) (lf 2885902347) (lf 2885902347)) (node (lf 1318945) (lf 1908913) (lf 1318945) (lf 1318945)) (node (lf 31339772698647) (lf 3522881) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027399367) (lf 100065222246416) (lf 14027399367) (lf 14027399367))) (node (node (lf 7674638256168252850312) (lf 120960977551514) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 56628540203047) (lf 3227907) (lf 56628540203047) (lf 56628540203047)) (node (lf 1515672) (lf 3539287) (lf 1515672) (lf 1515672)) (node (lf 5436448781) (lf 128653464518686) (lf 5436448781) (lf 5436448781))) (node (node (lf 118209782210711) (lf 6376054863) (lf 118209782210711) (lf 118209782210711)) (node (lf 7315234859) (lf 3195173) (lf 7315234859) (lf 7315234859)) (node (lf 499765) (lf 3457383) (lf 499765) (lf 499765)) (node (lf 1712209) (lf 117660227125306) (lf 1712209) (lf 1712209))) (node (node (lf 85837127663781805736280076) (lf 1892550) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3288719405) (lf 3309875) (lf 3288719405) (lf 3288719405)) (node (lf 696397) (lf 3449251) (lf 696397) (lf 696397)) (lf 14631469267))) (node (node (node (lf 25840603766799) (lf 729173) (lf 25840603766799) (lf 25840603766799)) (node (lf 2214830097) (lf 203416228479026) (lf 2214830097) (lf 2214830097)) (node (lf 11437260579116744491030) (lf 3260741) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 50033081294923) (lf 100065759117336) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 3422773267) (lf 761947) (lf 3422773267) (lf 3422773267)) (node (lf 3288670247) (lf 3350935) (lf 3288670247) (lf 3288670247)) (node (lf 11584834534455804051498) (lf 3490139) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1695823) (lf 1687630) (lf 1695823) (lf 1695823))) (node (node (lf 1269787) (lf 1585318752055590944) (lf 1269787) (lf 1269787)) (node (lf 1433647) (lf 3162407) (lf 1433647) (lf 1433647)) (node (lf 516155) (lf 3391851) (lf 516155) (lf 516155)) (node (lf 5436448785) (lf 119860592590926) (lf 5436448785) (lf 5436448785))) (node (node (lf 86441664369572614550798358) (lf 15638257865) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 3288670225) (lf 3424567) (lf 3288670225) (lf 3288670225)) (node (lf 1745101) (lf 3391869) (lf 1745101) (lf 1745101)) (lf 14832804051)))) (node (node (node (node (lf 2617368583) (lf 12617996333166656897046) (lf 2617368583) (lf 2617368583)) (node (lf 88521357615247) (lf 1630361895557480490) (lf 88521357615247) (lf 88521357615247)) (node (lf 3691405331) (lf 3522875) (lf 3691405331) (lf 3691405331)) (node (lf 127008023109831) (lf 3408255) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 25840603750407) (lf 12765570287955625000986) (lf 25840603750407) (lf 25840603750407)) (node (lf 270353) (lf 25502253116) (lf 270353) (lf 270353)) (node (lf 1515577) (lf 3490127) (lf 1515577) (lf 1515577)) (node (lf 119860593524939) (lf 119857237147676) (lf 119860593524939) (lf 119860593524939))) (node (node (lf 47830836371475) (lf 121510733389981) (lf 47830836371475) (lf 47830836371475)) (node (lf 58827026571307) (lf 3547567) (lf 58827026571307) (lf 58827026571307)) (node (lf 1532058) (lf 3490145) (lf 1532058) (lf 1532058)) (node (lf 12322848423588720590862) (lf 102266258800686) (lf 12322848423588720590862) (lf 12322848423588720590862))) (node (node (lf 50031738740763) (lf 57731273482279) (lf 50031738740763) (lf 50031738740763)) (node (lf 11142112670088899674126) (lf 3326251) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 4228309039) (lf 3482023) (lf 4228309039) (lf 4228309039)) (node (lf 14027448465) (lf 128657491050586) (lf 14027448465) (lf 14027448465)))) (node (node (node (lf 13423018121) (lf 118761685926086) (lf 13423018121) (lf 13423018121)) (node (lf 87971601793166) (lf 7315742797) (lf 87971601793166) (lf 87971601793166)) (node (lf 4094107701) (lf 3440961) (lf 4094107701) (lf 4094107701)) (node (lf 5973352521) (lf 3539327) (lf 5973352521) (lf 5973352521))) (node (node (lf 113811198713999) (lf 120410684874907) (lf 113811198713999) (lf 113811198713999)) (node (lf 160532187676712) (lf 3162371) (lf 160532187676712) (lf 160532187676712)) (node (lf 466985) (lf 3359063) (lf 466985) (lf 466985)) (node (lf 6241755211) (lf 113260301500446) (lf 6241755211) (lf 6241755211))) (node (node (lf 100615985504407) (lf 778271) (lf 100615985504407) (lf 100615985504407)) (node (lf 10994736881380184383498) (lf 3490079) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 4094124061) (lf 3309923) (lf 4094124061) (lf 4094124061)) (node (lf 114363102478478) (lf 126456051843126) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 120409073901723) (lf 1612345298024710182) (lf 120409073901723) (lf 120409073901723)) (node (lf 11812593806) (lf 3211569) (lf 11812593806) (lf 11812593806)) (node (lf 1441185969646010400) (lf 3252619) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 12470404365078758055954))) (node (node (node (lf 5033385995) (lf 1777753) (lf 5033385995) (lf 5033385995)) (node (lf 2214846481) (lf 24831082578) (lf 2214846481) (lf 2214846481)) (node (lf 11437260579666835947558) (lf 3547567) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 15638012103) (lf 102264245534736) (lf 15638012103) (lf 15638012103))) (node (node (lf 1812127763) (lf 120410617757850) (lf 1812127763) (lf 1812127763)) (node (lf 56628003266567) (lf 3260675) (lf 56628003266567) (lf 56628003266567)) (node (lf 1531963) (lf 3359067) (lf 1531963) (lf 1531963)) (node (lf 7315628109) (lf 1425454) (lf 7315628109) (lf 7315628109))) (node (node (lf 117659959230615) (lf 6375989279) (lf 117659959230615) (lf 117659959230615)) (node (lf 3288702989) (lf 3227941) (lf 3288702989) (lf 3288702989)) (node (lf 499757) (lf 3211625) (lf 499757) (lf 499757)) (node (lf 5436465229) (lf 119859250413626) (lf 5436465229) (lf 5436465229))) (node (node (lf 8117288054694580748428) (lf 7047274569) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 3288719401) (lf 3326259) (lf 3288719401) (lf 3288719401)) (node (lf 178126521466952) (lf 3187075) (lf 178126521466952) (lf 178126521466952)) (lf 14631485651))) (node (node (node (lf 43432789811215) (lf 729161) (lf 43432789811215) (lf 43432789811215)) (node (lf 270365) (lf 25233784920) (lf 270365) (lf 270365)) (node (lf 1507511) (lf 3293509) (lf 1507511) (lf 1507511)) (node (lf 58829979639883) (lf 102264782405656) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 5570256915) (lf 761941) (lf 5570256915) (lf 5570256915)) (node (lf 3825541159) (lf 3416479) (lf 3825541159) (lf 3825541159)) (node (lf 11584834534455804051482) (lf 3318163) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 44535523139599) (lf 1753174) (lf 44535523139599) (lf 44535523139599))) (node (node (lf 32437673615379) (lf 1585318751787155488) (lf 32437673615379) (lf 32437673615379)) (node (lf 26941189349415) (lf 3211559) (lf 26941189349415) (lf 26941189349415)) (node (lf 516151) (lf 3457387) (lf 516151) (lf 516151)) (node (lf 5436416017) (lf 126457662455886) (lf 5436416017) (lf 5436416017))) (node (node (lf 86441664369572614550798350) (lf 1925227) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11215841098488869093392) (lf 3522871) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14228750536) (lf 3416479) (lf 14228750536) (lf 14228750536)) (lf 14295916693)))))
set_option maxRecDepth 65536 in
private def p2512245 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc521f5c3850615 0xdd41b94315858e 0xab21f6c30f06e7 0xe0a164c2c90706) (w 0xab41a083ef870a 0xc021f9c25f07e3 0xb0c1aa4301870a 0xdc21fac26f06ab)) (q (w 0xb1c16843ef87de 0xfe61c682ac87ef 0xb4415682c7071d 0xfee033807e85a3) (w 0xf1a1fec0c901cd 0xbc21e3c16102ba 0x15404942f186ee 0x1006095811687ff))) (q (q (w 0xc2a0b6c15102d9 0xbac07443018602 0xdfc1a144038586 0x5740b8434386fa) (w 0xd1e1a48346880b 0xbf2193c349064d 0xdfc18642c18582 0xe1419b42fd86fa)) (q (w 0xc0a203c341066f 0xaf4190430386fe 0xab2204c2db02ee 0xb0c17543898712) (w 0xc4620183108587 0x144125c24b077d 0xbe61c282f88807 0xc2a205c3ed0545)))) (q (q (q (w 0x103608d82f985f2 0xcba198c3750661 0xd9c1c5440f870a 0x3a4175c2ad05d6) (w 0xbb616382ec8823 0xdf208ec1050239 0xb14167441386fe 0xb3e1f5832e858b)) (q (w 0xaf605782bd05b5 0x4460bb81110642 0xb6e15f836b0535 0xf02197c3f104b9) (w 0x1bc1e044158492 0x10660af83b8882f 0xce220dc105027d 0xfac1c1433986fe))) (q (q (w 0xed21c1c2ad02e2 0x93c1d443eb84c2 0xe361a4838c883b 0x5ca168c2d10101) (w 0xc440b9441f81f2 0x8da188c2ab01f2 0xdb2210c19b03d2 0xe141b4436d86ea)) (q (w 0x144054808c86d3 0xafc1be82a8870b 0xaa417e816e857f 0xc4605a831085fb) (w 0xbee1b5837f05f5 0xb4c211c377055d 0x32c212c0af0006 0xdfc1b54427818e))))) (q (q (q (q (w 0x10a606480ea86d7 0xabe15882af0005 0x5fa158c1050231 0x2d407541e583ca) (w 0xb1e16383068857 0x10aa183c0b504dd 0xd9c1af442b8556 0xd761bf835c86bf)) (q (w 0x4f21b3c24d0779 0xc41db442d858e 0x10c60d28236885f 0xc621a9c37506a5) (w 0xc660bb80030846 0xa8a1bac409015d 0x96a1f7c2ad07de 0xce41c343f187e2))) (q (q (w 0x92411e82ad044a 0x6a60d482308813 0x5ba118c15902dd 0x664007440b8816) (w 0x66611e8228801f 0x96a211c3870559 0x23a203c227080e 0x76412f443380d6)) (q (w 0xab41c68332886b 0x10de12183f0871b 0xe1a21cc23d07e1 0xa94156837d06fe) (w 0xc86190817686fb 0xcca1a1c3430549 0xb1c1c743338692 0xbfe18b82fe86ff)))) (q (q (q (w 0xe1e1568119071e 0xd161a28331040d 0xcf218fc31f02ed 0xdfc156433d8692) (w 0xfb40b7437f827e 0x83e0c3820e87db 0x5b20ccc2490331 0x57c200416d82ba)) (q (w 0x10e612484388803 0xa203c249080d 0xaec00142b98572 0xace15980028577) (w 0xa15ac2b50005 0xb4c0574003856e 0xb4e16a80ae856f 0x2ba16ac2d7015d))) (q (q (w 0xc6c0bb40af85b2 0x5de18e817685af 0xab216cc38f0559 0xd2416642ad8716) (w 0xb2e18b82ca859b 0xb8a16ec37705b9 0xde415942e386ee 0xb4e1bc82d28567)) (q (w 0xd3216bc37905ad 0xdbc15a431786de 0xb561b782d4856b 0xa18dc3650651) (w 0xd940bb400386ca 0xc7619f832482ef 0xae2192c33f0659 0xcfc18f42b9867e)))))) (q (q (q (q (q (w 0xb9e18482e6863f 0xaea17bc30905ed 0x9e41ba42bb8612 0xb24185430984ee) (w 0xcb60ab82bc8653 0x1f219fc32902e5 0x5ba1a4c3f9058a 0xca40b7434d862a)) (q (w 0xafe15f842286cb 0xd8a1b7c0430425 0xd8e06d8293063e 0xdde169835704f5) (w 0x8d21bcc413054d 0x5441c1438b80ba 0x316062827a871f 0xa4a21dc0a502dd))) (q (q (w 0x9f4138443d86c2 0x3141514185830a 0xb5c1ab80c5853e 0xa5c02081ee84e3) (w 0x65c139427d8532 0xd1412d419784ea 0xd16185817285af 0x80a1abc151054d)) (q (w 0x7cc0d442038306 0x91c122817e8353 0x91e0a8816e848b 0xa5a21fc1510809) (w 0x110e1c4844186da 0x232101c1eb0405 0xe34101444580ba 0x5fe0dd817e8407)))) (q (q (q (w 0xbba0ddc2390715 0x9d207fc0ff05a6 0x2cc13642d3830e 0x78c0f240b384f2) (w 0x9b6179810a83cb 0x9c614f819104e1 0x242177c2c70281 0x7ec088438b805a)) (q (w 0x1cc06080d7036a 0xca4202407380ea 0x8bc0e94075829e 0x44611083f081af) (w 0x6d6096815502dd 0x7ee07a80f7056d 0xe3603080650571 0x101607a80f7015d))) (q (q (w 0x742077c10101dd 0x6e40d344478062 0x1da224c28b0512 0x7f40bf40198032) (w 0x1de0ca8237046a 0x5ba0bfc291054d 0x53c0948195881a 0x34c212440d8556)) (q (w 0x113602a81248897 0x652227c055077d 0x3c20cac2ab0256 0x10741b380318062) (w 0x114e082811688a3 0x115620e80550495 0xe4c18882d30785 0xb400d842f0496))))) (q (q (q (q (w 0x2940948311883a 0x4a61b384550772 0x107409484030735 0x29c09583108253) (w 0xee420e802d0726 0x4a6094812506ce 0xc4609480910839 0x1de0e98077039d)) (q (w 0xe8c1dd809b0819 0x2d4047843300de 0xee413a84038786 0x10340c38402881b) (w 0xee4028839b0086 0x92c1b383b700aa 0x1054228841d0622 0x69414540558252))) (q (q (w 0x984188c3c50253 0x4fc182835504de 0x2d408282ab029e 0x35e06b8214827f) (w 0x6040c3813f0785 0xeec09283b901ae 0x1bc03583b70746 0x2c421240d780ba)) (q (w 0x35c20a40b1816e 0x10742288055010a 0x35e17680e4810b 0x5440ca80b5076d) (w 0xb4c1e181470776 0xffc1dc80930086 0x114402a8095010a 0xa72042c367083a)))) (q (q (q (w 0xd741b582870842 0x324130842b05d2 0xf0c1dd8311020a 0x10bc1dc82d3028e) (w 0x224043801b024a 0x1074042836700aa 0x7f40f94055882a 0x92a042c237046a)) (q (w 0x6e4145405580aa 0xa41c840878512 0x741cc40218042 0x71a010c021075e) (w 0xa416840938306 0x54421682d881cb 0x53e0378146827f 0xea20cac219080d))) (q (q (w 0x65c0c441b982c6 0x6560f58194832f 0x106210ac161076d 0x13c1dc424b824a) (w 0x57c0dc824b04df 0xaae0ae83ba8497 0x4ca015c02b0725 0xe9a099c44d0496)) (q (w 0xf3a125c23d0486 0x8f41d842e984c2 0xc460d281ce860b 0xd9e13083f50559) (w 0xe4604c80a70721 0xfea1d3c0290795 0x944101425384a6 0x9460ae838e8407))))))) (q (q (q (q (q (q (w 0x94a09fc15d027d 0x69403b416582ca 0x65611e819484a7 0xa1a0cbc19704e9) (w 0x4441cf438f833e 0x2741c9411180aa 0x574229409d8746 0x35e06b82d8873f)) (q (w 0x4721bfc15d06fd 0x5a41d4411d8582 0xcfe095833e87eb 0xa9a1fdc309053d) (w 0x8fc18f43ff81b2 0xfee1ff83fa8807 0xc82196c1550659 0x10d2203c241047e))) (q (q (w 0x904201440d843e 0x105602a82c88807 0xa1205cc00b0171 0xde4186428586be) (w 0x1066036814686f3 0x10f220ec063055d 0xbbc16c42d585aa 0x93c04c836485df)) (q (w 0xd9602482ae849f 0xdfa20dc15d0835 0x17c20e437f820a 0xd960228364883b) (w 0x10861a782630531 0x10ae01380230571 0xb22216c4030809 0x10ac202443382ba)))) (q (q (q (w 0x10f607e8172886b 0xafa228c23d0551 0xe9c1d54453847a 0x4ac098839c874f) (w 0xe7605a84108263 0xbbc16280e102c9 0x19c0a883f904a2 0x5cc093812282cb)) (q (w 0xf8c02683cc8247 0x1046196840687c7 0x3aa22ac0670791 0x58c0b242eb85d6) (w 0x115e09583ca82cb 0x11661e980290759 0x26e1cd809b0745 0xf720c3c1870425))) (q (q (w 0x1f4014845900ce 0xe6a03ec3f50102 0x13c1cd421380a2 0x5060ae814087eb) (w 0xff209ec15d0279 0x95404943fd82ba 0x936126840c8127 0xe7212ac161083d)) (q (w 0x57c19f439d82ce 0x39612b80e4867f 0x1d212bc15d05dd 0x574158407582ba) (w 0x93e0b1824e8563 0x392124c24908a5 0x76c0e240e582d2 0xbbe10c83d482d3))))) (q (q (q (q (w 0xdba001c00304d9 0x29c015426d8302 0xdbe052839a8057 0x254027802b0121) (w 0xf5602981248123 0xefa048c09106dd 0x13c1d4405380a6 0x107e03483a2881b)) (q (w 0x8d40f4823905ad 0x10340464237846e 0xb5e052839b0752 0x492229c0950132) (w 0x14c1cd4459889e 0x1036206839a80a7 0x4d222dc3d50735 0x16622d811f00b2))) (q (q (w 0x116e04f80990741 0xeca22ec099075d 0x1641df445f8132 0x118e04c83a888c3) (w 0xca60b0832904a9 0xfea21ec12f0879 0x8fc0a88251036a 0xb241bd83710616)) (q (w 0x5741f983f10362 0xaf41ff838287f7 0xa7c0c88407065a 0xdc41bd812d025e) (w 0xb241f883f307de 0x11820c8c1470556 0x6460c882c98432 0x1741e08195077d)))) (q (q (q (w 0xafa02cc19100b2 0xea40ac824302c6 0x656036806f0746 0x6541dd83fb0785) (w 0x544093824e87f7 0x14c1dd83a90242 0xfec10c822108b2 0x14e0c88059032a)) (q (w 0x16604a807905ad 0x107a090c45300a5 0xe2c1de4191813e 0x2941018393081a) (w 0xb241e183c1014e 0x11640298079012a 0x4840298191078e 0xe8a053c05308c6))) (q (q (w 0x118c02c806b013e 0xe3a02cc053014e 0xbc077406b84c2 0x14c0488462805f) (w 0x13c09a405380b2 0x9f202cc11f024a 0x40c200409184c6 0x29e0ae8246813f)) (q (w 0xafa077c0990761 0x2d4175410380aa 0x4b415b412180aa 0x5760348384826b) (w 0x6560b980f301d9 0x202101c31706c1 0x15412f408180aa 0x91e02a825a8443)))))) (q (q (q (q (q (w 0x20a03fc05500fd 0x154114408380aa 0x89e02a82268453 0x972112c0550449) (w 0x154104425b80aa 0x82e02a820a8413 0x8aa103c055040d 0x154102422b80aa)) (q (w 0x71602a81c4840b 0x7220e3c055038d 0x15416841c980aa 0x97e02a83f084bb) (w 0xe1a13ec05507dd 0x15416c42bf80aa 0xb4602a83888593 0xfe216bc0550845))) (q (q (w 0x15415642d980aa 0xbae02a8348855b 0x94218bc0550865 0x1541f9425180aa) (w 0x4fe02a813e8693 0x110a1b0c05506cd 0x15403a436780aa 0xcbe02a832e80eb)) (q (w 0xcfa1bec05506f9 0x1541c1433f80aa 0x35e02a80d68707 0x95a1c2c0550739) (w 0x1540b2425780aa 0xdfe02a837e82cb 0x1f20b4c05502d1 0x15421b407d80aa)))) (q (q (q (w 0x14e02a8052870f 0x8da194c0550651 0xccc104405580aa 0x8de00f80808413) (w 0x96a0e3c26d038d 0xc6211dc1d70476 0x112a136c1f9007e 0xdc00a800b017e)) (q (w 0x20403f80e901ce 0x5c408783f705da 0x48a05fc31502e6 0xfdc164410f862a) (w 0xc660f5822a8247 0x35606d80d50281 0xd1206dc1eb0415 0x7ac1134141882a))) (q (q (w 0x2860508328844f 0x82a16dc2db05ad 0x70e11580830386 0x91a1a2c34d0591) (w 0xd7c156434d847a 0xdde06183768713 0xcba1c5c02d03a1 0x67c115438f847a)) (q (w 0xf1e121832e873b 0xb5a104c20905b1 0xccc16c42d78372 0xa1e1c4828687df) (w 0xe2615381b705a9 0xac615882f9014d 0x6ea17cc0290391 0x60c06d41bb8336))))) (q (q (q (q (w 0xfc60b082d881b7 0xef410a80310751 0x85403c81b8842b 0xfce10c8246842b) (w 0x2fa03ec07900f9 0x58408740bf82c6 0x4860b38120821f 0x82a0b0c1630205)) (q (w 0x4ac1d541638302 0xfe607a837682cf 0xf4a0a9c15302fd 0x5fe1d783dd00ce) (w 0xcba1cec0670739 0xf2204bc09703b6 0x4ac05343fb8256 0x5440ac83a487ff))) (q (q (w 0x8840ec8406874b 0x63c03941d9848e 0x40608080ec80e7 0xa0a206c4550799) (w 0xf62141c1ad0366 0xf42211c3db04c2 0x8641a442e985d2 0xb9617280ce8867)) (q (w 0x2fa091c12300fd 0x7616480f9003a 0x972105c3ef0415 0xa5413943ef8036) (w 0x84c051839284e7 0x84e220833a8147 0x184175803b0455 0x1ca14ac2d9067a)))) (q (q (q (w 0xe1c1e38345059a 0x70a039c24305b2 0xd120e1c1ed008e 0x90e19681ed8256) (w 0x100c18f821d04bd 0x3ec0ef81dd015e 0x105418581b5087a 0x20e033808281f7)) (q (w 0x8da0efc127023d 0x4f20e3c01f038e 0x37e082839f01be 0x48a041c0290105) (w 0x5941e941238052 0xb5209ec12307ba 0x7ac1b3416581b2 0x1940d0822a846f))) (q (q (w 0x18603081c28343 0x51c0a1806902b5 0x70e0af81ec82b7 0xafa08ec11d05a1) (w 0x98414241ed820a 0xfb41504285855a 0x2e408b42bf8256 0xd6406240b98232)) (q (w 0x45e11f8270818b 0x952062c4030189 0x10c0874119859e 0xf140cf83bc821f) (w 0x67e02e84170632 0xa4a138c12b02dd 0xa82101c2630406 0x86c02a427984f2)))))))) (q (q (q (q (q (q (q (w 0xee41cd844f014a 0x6c021812104de 0xb4c0424055885e 0xf1406480550786) (w 0x10bc0a383bb0252 0xcc40b14055845a 0xeda042c2d103a6 0x79c0e8416381e2)) (q (w 0x97400e801b0726 0x3c20e8c1bd042a 0x8b60de821507de 0x10c11681d1076d) (w 0x7461d480990752 0x82a116c20d03ed 0x7a41df81bd042a 0x10c0e8820d0302))) (q (q (w 0x5f40fe801883a3 0xa4e22781d084df 0x1c401a80ab0745 0x95402d80f30726) (w 0xd0412381730876 0xcd420783150596 0x60400781cb040a 0xedc02781e90086)) (q (w 0x86c0de82150062 0xfd40ef80a50526 0x2841c9400f83a2 0xc41db800f0716) (w 0x3e0e883f503be 0x6041c981190409 0x3c0e781cd005a 0xc41db81e90086)))) (q (q (q (w 0x77c05282930436 0x952007c1d107ea 0x8841c9834b062a 0x77c00781d503ce) (w 0xfd41db821b014a 0x3e14981d10062 0x7c40d5403580ae 0xe4a027c1e503c6)) (q (w 0x111c1c583b70652 0x74401a820d009e 0x7da01ac00f0262 0x10241e0404f834a) (w 0x6f410a8035034a 0x13a01ac19b03d2 0x13e0e8803500a2 0x74401a805103ed))) (q (q (w 0xff407c839280af 0x53c00d802d0776 0x16e01883b7011e 0x2b41c980f900e9) (w 0xedc0a7805b0776 0xf1416482ed045e 0xd402b804f0062 0x1c60de821503a2)) (q (w 0x1c41d180a900b5 0x8bc1e282c905da 0x85401a804f00ae 0x1dc01ac1d1037a) (w 0xd40e8823500aa 0x22c01a81d2809f 0xefa027c04f03a2 0x13c0c0820d0416))))) (q (q (q (q (w 0x7a402181bd042a 0xcba02ac22d009f 0x2240ea80190496 0x74c0e6802d0116) (w 0x7d40be81ff03fa 0x85401a804f00aa 0x9ba00cc1d1037a 0x28c04e81f303fe)) (q (w 0x2540e8802d0116 0x4741dd402d8032 0x26a01ac1bd042a 0x23c0fb806900a2) (w 0x10c0168035029e 0x641dc80b5012a 0x74401883b7001e 0x7dc1178084801f))) (q (q (w 0x6f410a802d011e 0x6404a81e90086 0x3c1e182d3077e 0x4540a0400f83a2) (w 0x83c00781868033 0x94032807e801f 0xb61368206804b 0xc611e83430699)) (q (w 0x9dc135818d053d 0x7ac1308212806b 0x6f420b83c5033e 0x112410a81b90556) (w 0x6e4155806f037a 0x65c1e1404f842a 0x47c0998215037a 0x4cc1df804f0372)))) (q (q (q (w 0xaaa027c11f0372 0x57c1dc804f028e 0x15619980da809f 0xb2202bc04f05b1) (w 0x13c1a4405b809e 0x1d61ad827a80e3 0x13c10481c10691 0x10a421a80d680ef)) (q (w 0x21602782ad0586 0x97a044c04f0829 0x13c074408b809e 0x27602780e6811f) (w 0x5ca050c04f01d5 0x13c0b840a3809e 0x2060278080814b 0x46a03fc04f00fd))) (q (q (w 0x13c0b740a9809e 0x2b6027825c8157 0x9f206bc04f0461 0x13c21c40db809e) (w 0x3a602782d081cf 0xbaa075c04f0559 0x13c17e4115809e 0x46e02781b48233)) (q (w 0xd8208ec04f0815 0x13c1b34131809e 0x53e027832e8267 0x40a088c04f0221) (w 0x13c1c14103809e 0x5be027824882bf 0x5020b8c04f0329 0x13c1be4141809e)))))) (q (q (q (q (q (w 0x5f6027843c82e7 0x8220c0c04f050d 0x13c16d4187809e 0x6560278344831b) (w 0x25a00ec04f0039 0x13c0394097809e 0x65e027829480e7 0x20a09ec04f0279)) (q (w 0x13c07d4083809e 0x48e027812281f7 0x10ca0cfc04f046d 0x13c0e341a5809e) (w 0x18602780608357 0xafa0dac04f0485 0x13c13841b9809e 0x71e02781ec8383))) (q (q (w 0xa120e6c04f071d 0x13c21441d1809e 0x2e602780b883a7 0x9200cc04f0031) (w 0x6442314025809e 0x29409c809c809f 0xc54176807f013b 0x2961f8805b058a)) (q (w 0xf6a079c0f302bd 0xada09cc3d107fe 0x57c0a08157025e 0x646044830b0236) (w 0x57a0eac0990759 0x702039c15900e6 0xa820acc41b0602 0x6bc0a741e386ee)))) (q (q (q (w 0x15c19381d7038a 0x71611e8172835f 0x52c0a680bd01fd 0x5360e0833f0802) (w 0xdba007c217001d 0x5441bf41e580a2 0x11141dd844d0772 0xeda0f2c1e5012a)) (q (w 0x794231402f805e 0x144027808c83cb 0x79423180950136 0x13c0ae836e809f) (w 0x68a027c1e508c6 0x4c2028c2b50646 0x602003c0070012 0x2b2046c015002e))) (q (q (w 0x5c41db407780ee 0x440d8802c812b 0x22c199818b0012 0x15c0c38115015a) (w 0xae4170400980e2 0xf5c17780e68023 0x26e10c834c805b 0x8a20aec11b03f5)) (q (w 0x3c20b8c14f037e 0xb1403f80f18036 0xf54088418780ae 0x61c033802d047a) (w 0xf5c0ef80a6805b 0xb602d8315005a 0x934088c15703c5 0xfec0e0811b0282))))) (q (q (q (q (w 0x15c1a38067081a 0x2241b8805b062a 0x1fc11e81708317 0x9940c58057058a) (w 0xb403c82d70672 0x62e10b81aa82e3 0x53415183e303b6 0xf340958105038e)) (q (w 0xb14016817107ae 0xbfc18a8057064e 0x374044837100b6 0x67c06a8202805b) (w 0xe74115819d06ae 0x3bc0ea81eb00ce 0x994016804f077e 0xb5c20983390606))) (q (q (w 0x874190402d80f2 0x3dc073816f065a 0xd1c11d824d017e 0xb41db802900ae) (w 0x98c0cf406780b6 0x68402582bb06a2 0x7ac0308083073a 0x19c02783bf03aa)) (q (w 0x1e416b833904ca 0xedc02b8333058a 0x6e405d4061805a 0x7ec16f827b0296) (w 0xaec15782b306b6 0xbe2033c0f70016 0xc7415c81a3001a 0x20e050813b0842)))) (q (q (q (w 0x18c02f806703a6 0x6bc091807d013a 0x18407783d7049a 0xbb401683b70052) (w 0xb141938347062a 0xb5c02b805b06d6 0xb60de826500f2 0xeda030c15102b1)) (q (w 0x1e40bf8187027a 0x8741b1407d805a 0x714228818f0366 0xefa06ac1cd01ce) (w 0x26c11e808b001e 0x1f603e8057068e 0x22e1e983ff0795 0x47204dc3fb01b5))) (q (q (w 0xefc10c811f024e 0xf741eb815105a6 0xf8a06ec07d005a 0x544158811d001e) (w 0x4ac1eb802d07ba 0x3e03e80dd079a 0x3e007807908c5 0xb60918187076d)) (q (w 0x7c04b81bb02d1 0xc9c1e98397005a 0x3c4056401f80ae 0x20a03ec1250086) (w 0xc9c031805f00ce 0x16c17680ad00ae 0xe6412681af0246 0xedc01080a501f2))))))) (q (q (q (q (q (q (w 0xd041b5801f00fa 0x99403c808905ae 0x7e007827f0446 0x860eb824104b5) (w 0x46c05181110155 0x934132811f024e 0xd0402d831507a6 0x95a03ec08906e2)) (q (w 0xe24081408381c2 0x3dc07a81510236 0x16c1768315013a 0x94204ec08906f6) (w 0x28e013841d02ba 0x27602d8315013a 0x1fc0a8808304a1 0x1f408083b7013a))) (q (q (w 0x9fc00f805b07ee 0x87c07e8410803f 0x26c19f824f012e 0xe5c1e983fb0792) (w 0xc9c0c5407d803e 0x16c02b807107ee 0x108417d80b880e3 0x7c1dc408385c2)) (q (w 0x64c2018082812f 0x6e408e81190186 0x54404b81050256 0x9fc03e825104ca) (w 0x25e04e81228107 0x20c04b801d0731 0x44203ec27f00fa 0x6541b8821f02aa)))) (q (q (q (w 0xcfc1fd80890136 0x7c13280838792 0xd3c1958090813b 0x31420181770432) (w 0xaa4010824d047e 0xda42098373068e 0xc2c186830f0626 0xa9c18b837a8123)) (q (w 0x29c06080ff01b2 0x544048811b087e 0x25c13f822304ca 0x1f4019809d04fe) (w 0x9041364033801e 0x18c024829b043e 0xac41b4811d0232 0xc2c082815100c2))) (q (q (w 0xcc04583cb08ae 0x28200fc01f013a 0x4d2019c0bb002a 0x3dc07a80db083a) (w 0x1dc09180a50096 0x3a030c2190052 0x7e04c801f0252 0x1de11c83a50205)) (q (w 0x26a03ec34107e5 0x22403e409185de 0x1dc1228185077e 0x1de04c8239001e) (w 0x1f60bd81850351 0x174119820d0249 0x2ea04ec18704ea 0xff405e800b0022))))) (q (q (q (q (w 0x3940e9806300be 0x99404b802d0052 0x4602d82ed0226 0x1074042800b0159) (w 0x95c0fd81090146 0x544128811b027e 0xc2c00883e10192 0x2741db40118112)) (q (w 0x7c00780770022 0x440c482748023 0x5e403e40118776 0x1dc00f800f0022) (w 0x460ed8070801f 0x46c0a9812f01fd 0x17c033402d814e 0x3940e9812300c6))) (q (q (w 0x934008802d0052 0x2241bd83410616 0x20c128805b05da 0xc2c132808b0272) (w 0x4600f800f0112 0x1840d281db0059 0x944044837b0616 0xefc04581390122)) (q (w 0x3c044830b0022 0x762007c099003e 0x841268321043a 0x8640d881168023) (w 0xd0413281a507e6 0xb4c1df808906e2 0x6d2007c099001e 0x14c1e483fb04f2)))) (q (q (q (w 0xd041ec83d30022 0x7e007808906e2 0xa9c097824102c9 0x94408d82a90043) (w 0xc2c13f8151014e 0x7e00f808906f6 0xb6044837b01a9 0x9fc016812907ad)) (q (w 0x46c0108160805b 0xc2c0a88251014e 0xb4010c08906f6 0x78200fc01f04fe) (w 0x5cc0a7828f01f6 0xc6c20180110322 0xbcc17a82f705e2 0xc24141814e805b))) (q (q (w 0xa840ab8411043a 0x4ac0e080b30136 0x104016810b0226 0xd7408d80350532) (w 0xd1c1b8835306da 0x22407482d7062a 0x108c02d80570266 0xdd2016c3db07b2)) (q (w 0x54c17483cf006a 0x8fc095812d025e 0xdc41bd83530482 0x3a40b081950042) (w 0xb402981510112 0x3e03c800f003e 0xc2200fc3790155 0x10140c84021847e)))))) (q (q (q (q (q (w 0x46c011842b055e 0x142016c0890616 0x24c0e481ad002e 0x264007404b8096) (w 0x34415c82e4801f 0x1ec0908385002a 0xeda028c0450092 0xac1db405f81da)) (q (w 0x18602783be8057 0x36a031c21901b5 0x544081819504b2 0x3c0898167075a) (w 0xae015816280cf 0x5b2038c1510385 0xc5417f82c701be 0xeea03bc05b02a2))) (q (q (w 0x3c1d4407180e2 0x59c0318060801f 0x1c4015806680c7 0x19e19680748057) (w 0x1c402781130121 0xee4015812b00ee 0x13e01783908057 0x3e0158059001d)) (q (w 0x51c007402b826e 0x1b6036800e80b3 0x3a037c06f001d 0x50c007406980d2) (w 0x1d60a2800e80e3 0x42a03bc02b019d 0xac06640798056 0x1f620b800e80f7)))) (q (q (q (w 0x3a041c41f001d 0xac00140858832 0x3e0ad800e8007 0xa72015c02b00a1) (w 0x11401c803b05d2 0x22e174829680a3 0x1c402f814901e5 0x1c4042845a80e3)) (q (w 0xf3403583ca80e3 0xcfc1d5406b879e 0x20400d8162810b 0xa8412080208103) (w 0x5542098373054a 0x7c186830f02ae 0xf341f2812b012a 0x8440e58162803f))) (q (q (w 0x10c0cd822503d2 0xefc1fb83370102 0x85c10c838106f6 0x7c11e8031054a) (w 0x1c4144828b051a 0x59c18a8094803f 0xa2414682a50702 0x13c038801f060a)) (q (w 0x25200fc0710892 0x8602d83150256 0xc5408d817d0579 0xa4410f821d0642) (w 0x39c0e681dd00b6 0xf441e68395038a 0x1c400f802f0042 0xcb2017c02f0722))))) (q (q (q (q (w 0x70413080110166 0xf341ee83e507ce 0x2241a0805b062a 0x1ea018c0eb06aa) (w 0x440b780d305ce 0xf441e5806b004a 0x16c1fb80310042 0x3ac1af80890682)) (q (w 0x4405981b48043 0xeac1d983af07d6 0xd5404483410042 0x7c017807101d6) (w 0x15c0268054803f 0x117c077845d0752 0xbc00f80610772 0x3e007805300e2))) (q (q (w 0x17403e824b044d 0x35c1d0401f80d2 0x1408a402182ce 0x1602b82c500fe) (w 0x3e007827300bd 0xb14056802b00fd 0x114016402b80ae 0x4ac0548027005f)) (q (w 0xb0405a827f0056 0x2a2018c00f01d2 0x27c19f81fb06ca 0xa407482c108ae) (w 0x64c03340438046 0xf0a022c0db0542 0x1140e040318062 0x116095830b06e2)))) (q (q (q (w 0x59c0ca814900e9 0x10c422b40318062 0x5c15083cd05f2 0x2c41338269071a) (w 0x5403b4017816e 0xa640f480170142 0xb8c1788079031a 0xdc07a840503f6)) (q (w 0x9fc056807f017e 0x15c19382c500b6 0x3ac161808906e2 0x65a00bc0e906da) (w 0x79c1e681cf0336 0x9c1d3802d04a6 0xe5408d80170036 0xeac044801d0616))) (q (q (w 0x5e0078031079e 0x98415c80b3015d 0x14402480cb018e 0xd5405681210056) (w 0x2d404f836d01d6 0xb2018c0e90582 0x3a41b6804980a2 0x4ac0548031004e)) (q (w 0xc605a80e90582 0xcfc022c0f70089 0xc600780890062 0x1c14880130849) (w 0x1e09081d10302 0x109c00681670151 0xa6404f8107000e 0xfac05a80b3060e))))))))) (q (q (q (q (q (w 0xd5401883b3076a 0x3a41b682c101d6 0x9b2009c00f000f 0x43408182a7036e) (w 0x4c2018c0410006 0x23401880b7001a 0x15c16280ad00fe 0x3a41b6829906f6)) (q (w 0xdc40758355006a 0x101c08140318112 0x8c00182bb021a 0xd40208031004e) (w 0x22c17483d10532 0xdb400983cf0756 0x3ac074837106aa 0xe00780170112))) (q (q (w 0x13405a812b0151 0x3a416080610772 0x18c001845f001e 0x1401740038006) (w 0x3c1e1802b022a 0x4e13f800300ba 0x66c1d883050451 0xc02e828b0252)) (q (w 0x69c0368020802f 0xc2c00180870516 0xfc419e80170112 0x662009c013001e) (w 0xc440e783cd0336 0xcf40f3807f0036 0xfc41e58395058a 0x4c1d58123003a)))) (q (q (q (w 0x4e001805d001e 0x1fa003c00f000e 0xeac08a80050092 0x3a41fb836d000e) (w 0xc009805d00b6 0x38c19f4003801e 0x6404740078086 0x16c04482ed008a)) (q (w 0xc132800f015a 0x22402280848027 0x9940078013002f 0x1c00740138006) (w 0x99400780170026 0x109c05040078006 0xefc10c80088027 0x1c16983bf009a))) (q (q (w 0x99400780170006 0x392001c3b90006 0x4ca003c05b021e 0x2ec00940098062) (w 0x4e07b81fb05ba 0x7ec15c82dd0065 0x40a00bc0f7080a 0xfe4150816b085a)) (q (w 0xdc402b8347049a 0x16c18a811b0112 0x28414082988033 0x34005807905f2) (w 0x360fd801305e2 0xc1328019000d 0x1dc0504007801e 0xb8c000800b0027))))) (q (q (q (q (w 0x3d401b81fb002e 0x15c193800c8003 0x16c17680e906da 0x1c1de400b8052) (w 0xe401d829a800f 0x9c074802d06da 0xfc01e829a801b 0x4540568027005a)) (q (w 0x63200bc0e906da 0xb200cc0390076 0x46c000401b804e 0x61768315017e) (w 0x7601b81830095 0x5d40fc82d502e5 0xbc403c829b03de 0x3dc20281fb064a))) (q (q (w 0xc5408d80bf01ea 0xc9c089801d0043 0xa4074836d00ae 0x394091803700b6) (w 0x2c41718012803b 0xbb405f80f503f6 0x46c00e80250027 0x39409180370002)) (q (w 0x15c16281130052 0x9fc007805b062a 0x804133829e8003 0x28403c829b0532) (w 0x19400a82f10042 0x1fc05f801303f6 0xdc41768057058a 0x46c074836d0112)))) (q (q (q (w 0x5c00c805b062a 0x5c00c801b0027 0x44c13f800107be 0x2c05f4001801e) (w 0xdc02d802907d2 0x22005c0e50246 0x2c004c01304c2 0x16c18a80290236)) (q (w 0x2400680168017 0x1c000800b07be 0x60018113001e 0x3dc003c2bd0021) (w 0x4bc003400981ea 0x240af814102ae 0x16c1a383150236 0x400783af00ae))) (q (q (w 0x1fc023802c8003 0xefc02e8115000a 0x15c162800f00b2 0xc029800105a6) (w 0x7a000c4630752 0x1840378057067a 0x17403980828007 0x162002c00100b2)) (w 0x280010006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2512245 : (runProg 5 (evenMask 217) (s2512245,get4 s2512245 0) p2512245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h32 h55 h56 h57 h59 h61 h67 h69 h73 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z830 81)
  have u83 := (R u82 (R u81 (R u65 Z859 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z862 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z864 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z866 65) 81) 82)
  have u84 := (R u82 (R u81 Z901 81) 82)
  have u86 := (R u82 (R u81 Z902 81) 82)
  have u90 := (R u82 (R u81 Z903 81) 82)
  have u33 := (R u81 Z3991 81)
  have u50 := (R u81 Z4003 81)
  have u114 := (R u81 Z4004 81)
  have u120 := (R u81 (R Z4010 u56 56) 81)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u48 := (R (R u81 Z4000 81) u112 112)
  have u60 := (R (R u81 Z4014 81) u124 124)
  have u62 := (R (R u81 Z4016 81) u126 126)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s2512245 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z2174,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z749,Z2719,Z749,Z749⟩,⟨(R u120 Z1218 120),Z3589,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1746,Z3879,Z1746,Z1746⟩⟩,⟨⟨Z310,(R u60 (R u48 Z2242 48) 60),Z310,Z310⟩,⟨(R u32 Z794 32),(R (R u60 (R (R Z3093 u58 58) u59 59) 60) u64 64),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R (R (R Z1391 u83 83) u89 89) u123 123),Z3641,(R (R (R Z1391 u83 83) u89 89) u123 123),(R (R (R Z1391 u83 83) u89 89) u123 123)⟩,⟨Z1867,Z3940,Z1867,Z1867⟩⟩,⟨⟨(R u1 Z426 1),(R u62 (R u48 Z2343 48) 62),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u18 Z981 18),Z3333,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1471 u61 61),Z3758,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z1965,(R u81 Z3998 81),Z1965,Z1965⟩⟩,⟨⟨Z631,(R u57 Z2499 57),Z631,Z631⟩,⟨Z1132,Z3505,Z1132,Z1132⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3813,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R Z2034 u56 56),Z4109,(R Z2034 u56 56),(R Z2034 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z2195 u59 59),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z755,(R (R (R (R Z2748 u85 85) u113 113) u119 119) u125 125),Z755,Z755⟩,⟨(R u57 Z1254 57),Z3613,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z1794 u67 67) u97 97),Z3883,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩⟩,⟨⟨Z320,(R Z2300 u61 61),Z320,Z320⟩,⟨Z804,(R (R u62 (R (R Z3200 u58 58) u61 61) 62) u64 64),Z804,Z804⟩,⟨(R u32 Z1400 32),Z3692,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z1901 u69 69) u97 97),(R u81 Z3962 81),(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩⟩,⟨⟨Z529,(R u63 (R u48 Z2385 48) 63),Z529,Z529⟩,⟨Z1038,Z3341,Z1038,Z1038⟩,⟨Z1500,Z3763,Z1500,Z1500⟩,⟨(R Z1984 u55 55),Z4034,(R Z1984 u55 55),(R Z1984 u55 55)⟩⟩,⟨⟨Z647,Z2610,Z647,Z647⟩,⟨(R Z1154 u55 55),Z3538,(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R u63 Z1573 63),Z3833,(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨Z2064,Z4153,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z2220 u123 123),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z775 u95 95) u111 111),(R u62 Z2762 62),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z1302 18),Z3617,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u34 Z1811 34),Z3897,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨Z346,(R (R Z2323 u111 111) u125 125),Z346,Z346⟩,⟨Z924,Z3318,Z924,Z924⟩,⟨(R u60 (R u32 Z1413 32) 60),Z3719,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u34 Z1916 34),Z3971,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨Z545,(R u63 Z2396 63),Z545,Z545⟩,⟨(R u18 Z1077 18),Z3467,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z3774,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R (R Z2009 u111 111) u119 119),Z4045,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨Z690,(R (R (R Z2641 u113 113) u119 119) u123 123),Z690,Z690⟩,⟨(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119),Z3553,(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119),(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119)⟩,⟨(R (R u32 Z1630 32) u64 64),Z3858,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2091⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R u60 (R u48 Z2229 48) 60),(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R (R (R u57 Z2934 57) u58 58) u59 59) u61 61),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1364 u59 59),Z3632,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u98 Z1829 98),Z3906,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨(R u1 Z420 1),Z2329,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z940 u17 17),Z3325,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1455,Z3735,Z1455,Z1455⟩,⟨(R u98 Z1937 98),(R u81 Z3984 81),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z565,(R u48 Z2448 48),Z565,Z565⟩,⟨(R u18 Z1089 18),Z3495,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z3799,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u48 Z2016 48),Z4059,(R u48 Z2016 48),(R u48 Z2016 48)⟩⟩,⟨⟨Z724,(R u60 Z2656 60),Z724,Z724⟩,⟨(R u32 Z1190 32),Z3572,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u98 Z1735 98),Z3868,(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R u34 Z2122 34)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z2191 u59 59),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z750,(R (R Z2721 u55 55) u61 61),Z750,Z750⟩,⟨(R u57 Z1239 57),Z3591,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1763,Z3880,Z1763,Z1763⟩⟩,⟨⟨Z314,Z2276,Z314,Z314⟩,⟨(R u48 Z795 48),(R (R u60 (R (R Z3094 u58 58) u59 59) 60) u64 64),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R (R (R Z1392 u83 83) u95 95) u123 123),Z3665,(R (R (R Z1392 u83 83) u95 95) u123 123),(R (R (R Z1392 u83 83) u95 95) u123 123)⟩,⟨(R Z1877 u33 33),(R u81 Z3942 81),(R Z1877 u33 33),(R Z1877 u33 33)⟩⟩,⟨⟨Z512,(R u62 (R u48 Z2345 48) 62),Z512,Z512⟩,⟨(R u18 Z983 18),Z3335,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),Z3759,(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125)⟩,⟨Z1971,(R u81 Z4006 81),Z1971,Z1971⟩⟩,⟨⟨Z632,(R (R (R Z2511 u17 17) u33 33) u50 50),Z632,Z632⟩,⟨Z1135,Z3517,Z1135,Z1135⟩,⟨(R u63 (R u32 Z1563 32) 63),Z3816,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R u120 Z2040 120),Z4114,(R u120 Z2040 120),(R u120 Z2040 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z2196 u59 59),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z761,(R (R (R (R Z2752 u85 85) u113 113) u119 119) u125 125),Z761,Z761⟩,⟨(R Z1256 u17 17),Z3614,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u34 Z1800 34),Z3884,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩,⟨⟨Z334,(R Z2302 u61 61),Z334,Z334⟩,⟨Z805,(R u63 Z3246 63),Z805,Z805⟩,⟨(R u60 (R u32 Z1401 32) 60),Z3703,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R (R Z1903 u69 69) u97 97),Z3964,(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩⟩,⟨⟨Z530,(R u63 (R u48 Z2388 48) 63),Z530,Z530⟩,⟨Z1039,Z3439,Z1039,Z1039⟩,⟨(R u32 Z1501 32),Z3764,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z1997,Z4038,Z1997,Z1997⟩⟩,⟨⟨Z648,(R (R Z2615 u55 55) u59 59),Z648,Z648⟩,⟨(R Z1155 u55 55),Z3540,(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨(R u32 Z1617 32),Z3835,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u57 Z2076 57)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z2221 u111 111) u123 123),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2776 u50 50) u56 56),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1341,Z3618,Z1341,Z1341⟩,⟨(R u34 Z1813 34),(R u81 Z3899 81),(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨Z353,(R (R Z2325 u111 111) u125 125),Z353,Z353⟩,⟨Z926,Z3319,Z926,Z926⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z3722,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u34 Z1917 34),Z3975,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩,⟨⟨Z548,(R u63 Z2398 63),Z548,Z548⟩,⟨(R u18 Z1081 18),Z3488,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u62 Z1509 62),Z3787,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2010 u111 111) u119 119),Z4053,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨Z694,(R (R (R (R Z2642 u83 83) u113 113) u119 119) u123 123),Z694,Z694⟩,⟨Z1182,Z3559,Z1182,Z1182⟩,⟨(R (R u32 Z1631 32) u64 64),Z3860,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R (R (R Z2114 u73 73) u97 97) u121 121)⟩⟩,⟨⟨⟨Z300,(R u48 Z2230 48),Z300,Z300⟩,⟨(R u48 Z790 48),(R (R (R (R u57 Z2935 57) u58 58) u59 59) u61 61),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R Z1366 u59 59),Z3633,(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z1852,(R u81 Z3921 81),Z1852,Z1852⟩⟩,⟨⟨(R u1 Z421 1),(R u48 Z2331 48),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z941 u17 17),Z3327,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1464,Z3737,Z1464,Z1464⟩,⟨(R u98 Z1942 98),(R u81 Z3986 81),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨Z588,(R (R u48 Z2458 48) u64 64),Z588,Z588⟩,⟨(R u18 Z1094 18),Z3496,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R (R (R Z1552 u86 86) u90 90) u96 96) u126 126),Z3800,(R (R (R (R Z1552 u86 86) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u86 86) u90 90) u96 96) u126 126)⟩,⟨(R u48 Z2020 48),Z4060,(R u48 Z2020 48),(R u48 Z2020 48)⟩⟩,⟨⟨Z735,(R (R Z2670 u50 50) u56 56),Z735,Z735⟩,⟨(R u32 Z1196 32),Z3574,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u98 Z1736 98),Z3873,(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R u34 Z2132 34)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z2192,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z751,(R (R Z2722 u55 55) u61 61),Z751,Z751⟩,⟨(R u57 Z1248 57),Z3594,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1780,Z3881,Z1780,Z1780⟩⟩,⟨⟨Z315,(R Z2297 u61 61),Z315,Z315⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R u62 (R (R Z3198 u58 58) u61 61) 62) u64 64),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123),Z3668,(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123),(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123)⟩,⟨Z1892,Z3945,Z1892,Z1892⟩⟩,⟨⟨Z524,Z2362,Z524,Z524⟩,⟨(R u18 Z985 18),Z3337,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R (R Z1497 u85 85) u95 95) u125 125),Z3760,(R (R (R Z1497 u85 85) u95 95) u125 125),(R (R (R Z1497 u85 85) u95 95) u125 125)⟩,⟨(R Z1982 u55 55),(R u81 Z4008 81),(R Z1982 u55 55),(R Z1982 u55 55)⟩⟩,⟨⟨Z633,Z2594,Z633,Z633⟩,⟨(R Z1151 u55 55),Z3524,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u63 Z1569 63),Z3823,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u120 Z2043 120),Z4127,(R u120 Z2043 120),(R u120 Z2043 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2211,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z773 u95 95) u111 111),Z2753,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z1293 18),Z3615,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u34 Z1801 34),Z3885,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨Z335,Z2307,Z335,Z335⟩,⟨Z808,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z808,Z808⟩,⟨(R u60 (R u32 Z1407 32) 60),Z3704,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u34 Z1906 34),Z3965,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨Z531,(R u63 (R u48 Z2390 48) 63),Z531,Z531⟩,⟨(R Z1044 u17 17),Z3456,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u32 Z1502 32),Z3769,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2005 u111 111) u119 119),Z4040,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨Z654,(R (R Z2616 u55 55) u59 59),Z654,Z654⟩,⟨(R (R (R (R Z1177 u83 83) u85 85) u95 95) u119 119),Z3543,(R (R (R (R Z1177 u83 83) u85 85) u95 95) u119 119),(R (R (R (R Z1177 u83 83) u85 85) u95 95) u119 119)⟩,⟨(R (R u32 Z1628 32) u64 64),Z3837,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,Z2077⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z2222 u111 111) u123 123),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z777,(R u128 (R u120 Z2903 120) 128),Z777,Z777⟩,⟨Z1349,Z3619,Z1349,Z1349⟩,⟨(R u98 Z1826 98),Z3901,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z404,(R (R Z2326 u111 111) u125 125),Z404,Z404⟩,⟨Z935,Z3321,Z935,Z935⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z3724,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u34 Z1918 34),Z3976,(R u34 Z1918 34),(R u34 Z1918 34)⟩⟩,⟨⟨Z557,(R u63 Z2399 63),Z557,Z557⟩,⟨(R u18 Z1083 18),Z3489,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z3789,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2011,Z4054,Z2011,Z2011⟩⟩,⟨⟨Z695,(R (R (R (R Z2646 u83 83) u113 113) u119 119) u123 123),Z695,Z695⟩,⟨(R u32 Z1184 32),Z3560,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u34 Z1723 34),Z3861,(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R (R (R Z2115 u73 73) u97 97) u121 121)⟩⟩,⟨⟨⟨Z308,(R u60 (R u48 Z2235 48) 60),Z308,Z308⟩,⟨(R u48 Z792 48),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R Z1367 u59 59),Z3637,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z1854,Z3923,Z1854,Z1854⟩⟩,⟨⟨(R u1 Z423 1),(R u62 (R u48 Z2332 48) 62),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u18 Z971 18),Z3328,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R Z1469 u61 61),Z3739,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z1958,(R u81 Z3994 81),Z1958,Z1958⟩⟩,⟨⟨Z618,(R (R u48 Z2459 48) u64 64),Z618,Z618⟩,⟨Z1129,Z3498,Z1129,Z1129⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3803,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u48 Z2026 48),Z4104,(R u48 Z2026 48),(R u48 Z2026 48)⟩⟩,⟨⟨Z747,(R u120 Z2679 120),Z747,Z747⟩,⟨(R u32 Z1199 32),Z3575,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u98 Z1739 98),Z3874,(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R u98 Z2148 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z2193 u59 59),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z752,(R (R Z2726 u55 55) u61 61),Z752,Z752⟩,⟨(R u57 Z1251 57),Z3596,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1789,Z3882,Z1789,Z1789⟩⟩,⟨⟨Z317,(R Z2299 u61 61),Z317,Z317⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R u62 (R (R Z3199 u58 58) u61 61) 62) u64 64),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1394,Z3686,Z1394,Z1394⟩,⟨(R (R Z1900 u69 69) u97 97),Z3951,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩⟩,⟨⟨Z525,Z2364,Z525,Z525⟩,⟨Z1027,Z3339,Z1027,Z1027⟩,⟨(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),Z3762,(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R Z1983 u55 55),Z4018,(R Z1983 u55 55),(R Z1983 u55 55)⟩⟩,⟨⟨Z634,Z2598,Z634,Z634⟩,⟨(R Z1153 u55 55),Z3525,(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R u63 Z1571 63),Z3830,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u120 Z2047 120),Z4128,(R u120 Z2047 120),(R u120 Z2047 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),(R (R Z2217 u111 111) u123 123),(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,⟨(R (R Z774 u95 95) u111 111),(R u62 Z2761 62),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z1299 18),Z3616,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u34 Z1810 34),Z3886,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨Z336,Z2320,Z336,Z336⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3317,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z3716,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u34 Z1910 34),Z3969,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨Z544,(R u63 (R u48 Z2392 48) 63),Z544,Z544⟩,⟨(R Z1048 u17 17),Z3465,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u32 Z1503 32),Z3773,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2008 u111 111) u119 119),Z4044,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨Z660,(R (R Z2620 u55 55) u59 59),Z660,Z660⟩,⟨(R (R (R Z1179 u85 85) u95 95) u119 119),Z3546,(R (R (R Z1179 u85 85) u95 95) u119 119),(R (R (R Z1179 u85 85) u95 95) u119 119)⟩,⟨(R (R u32 Z1629 32) u64 64),Z3854,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R Z2086 u33 33)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z2223,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u48 Z786 48),(R (R (R (R u57 Z2933 57) u58 58) u59 59) u61 61),(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R Z1363 u59 59),Z3620,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u98 Z1828 98),Z3902,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z2328 u111 111) u125 125),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z936,Z3323,Z936,Z936⟩,⟨Z1447,Z3733,Z1447,Z1447⟩,⟨(R u34 Z1922 34),(R u81 Z3982 81),(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u63 Z2402 63),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u18 Z1088 18),Z3491,(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z3794,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u48 Z2013 48),Z4055,(R u48 Z2013 48),(R u48 Z2013 48)⟩⟩,⟨⟨Z719,(R u60 Z2655 60),Z719,Z719⟩,⟨(R u32 Z1187 32),Z3561,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3866,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R (R (R Z2116 u73 73) u97 97) u121 121)⟩⟩,⟨⟨⟨Z309,(R u60 (R u48 Z2240 48) 60),Z309,Z309⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R u60 (R (R Z3092 u58 58) u59 59) 60) u64 64),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123),Z3639,(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123),(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123)⟩,⟨Z1866,Z3924,Z1866,Z1866⟩⟩,⟨⟨(R u1 Z424 1),(R u62 (R u48 Z2341 48) 62),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u18 Z972 18),Z3331,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1470 u61 61),Z3756,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z1962,(R u81 Z3996 81),Z1962,Z1962⟩⟩,⟨⟨Z630,(R (R u48 Z2460 48) u64 64),Z630,Z630⟩,⟨Z1130,Z3500,Z1130,Z1130⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3806,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u48 Z2029 48),Z4108,(R u48 Z2029 48),(R u48 Z2029 48)⟩⟩,⟨⟨Z748,Z2700,Z748,Z748⟩,⟨(R Z1205 u56 56),Z3579,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3875,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,(R u98 Z2152 98)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2512245 ok2512245)
