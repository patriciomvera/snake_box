import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126458199326806) (lf 155655) (lf 155655)) (lf 97318524510375) (lf 66526963769431) (lf 3482023)) (node (lf 44531361898509) (lf 31339772715033) (lf 12986944727638820388896) (lf 3457359)) (node (lf 84628054144109948558278664) (lf 127007486173319) (lf 59930565173323) (lf 3539325)) (node (lf 319523) (lf 1712209) (lf 8389599349) (lf 12886237248))) (node (node (node (lf 11208302727) (lf 15436914790) (lf 11208302727) (lf 11208302727)) (lf 62125695639569) (lf 136903762043081) (lf 3490077)) (node (lf 5570256915) (lf 68723839311925) (lf 128658163130530) (lf 3318163)) (node (lf 50029859659787) (lf 15638077641) (lf 62129722712109) (lf 131951059927056)) (node (lf 1026919682631073954) (lf 123709085573265) (lf 16577781975) (lf 11677679662))) (node (node (lf 10403045515) (lf 8855234388183685070992) (lf 1558295504352788506) (lf 3244331)) (node (lf 954848893111279762) (lf 4362477601) (lf 128108608413863) (lf 3359083)) (node (lf 2080595991) (lf 113263389532298) (lf 9298226494919463764140) (lf 95667980976156)) (node (lf 3825606697) (lf 1744981) (lf 136905708339416) (lf 15369420854))) (node (node (lf 25840603766799) (lf 134152566751380) (lf 139103322218653) (lf 3309887)) (node (lf 118209782161559) (lf 1876181) (lf 66528037642281) (lf 3473779)) (node (lf 35736342732825) (lf 8707854109071898132620) (lf 1657386792527724592) (lf 13825064990)) (node (lf 8633859947400709554314) (lf 1761367) (lf 139105000063196) (lf 136352327729216)))) (node (node (node (node (lf 1335431) (lf 1876058) (lf 1335431) (lf 1335431)) (lf 131403519221927) (lf 66526963769429) (lf 3424519)) (node (lf 82208726765350394861289480) (lf 66524816023593) (lf 123710025179297) (lf 3359063)) (node (lf 88520954929301) (lf 1035945575462789254) (lf 1630361895557480490) (lf 9663922192)) (node (lf 1368227) (lf 53331750412305) (lf 68727597867093) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 16913309820) (lf 11208417415) (lf 11208417415)) (lf 132503030849709) (lf 136903762026649) (lf 3440927)) (node (lf 10403111059) (lf 11658630518499183001628) (lf 1876195) (lf 3473761)) (node (lf 10537361547) (lf 1663051) (lf 68727060930605) (lf 10200793112)) (node (lf 100617059377319) (lf 132506252353681) (lf 2039929) (lf 126455514972206))) (node (node (lf 13624369291) (lf 12282405043) (lf 68725987057755) (lf 3408175)) (node (lf 47830433718291) (lf 12953452704) (lf 9076870068535266394278) (lf 3506539)) (node (lf 1318945) (lf 5167996941) (lf 16175194319) (lf 10469720092)) (node (lf 15637749927) (lf 6241853525) (lf 2056427) (lf 136351656640566))) (node (node (lf 43433863667727) (lf 3825655831) (lf 1135030266232471708) (lf 3195205)) (node (lf 963853893275631750) (lf 56630687899719) (lf 132506789404873) (lf 3408249)) (node (lf 35736342700049) (lf 12322785372643846045710) (lf 132507057856689) (lf 827422)) (node (lf 7315234859) (lf 1540279456911376406) (lf 2023663) (lf 13825163342)))) (node (node (node (node (lf 89070240874630) (lf 16643981402) (lf 89070240874630) (lf 89070240874630)) (lf 1071953480082866342) (lf 53332287234073) (lf 3490065)) (node (lf 82209907429036952849055752) (lf 12013887643) (lf 1013431976714764496) (lf 3490135)) (node (lf 972865490711134356) (lf 5973352521) (lf 9224444023324234498250) (lf 105562780467216)) (node (lf 10773348927599370633250) (lf 62128917192777) (lf 139104664330421) (lf 16107462768))) (node (node (node (lf 40133852274697) (lf 138553901154406) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783057) (lf 9150593986187843240136) (lf 3195173)) (node (lf 14161240211) (lf 450607) (lf 1892455) (lf 3342691)) (node (lf 85837127663781805736280084) (lf 50033081278475) (lf 139104127639757) (lf 105563317338136)) (node (lf 100617059360903) (lf 50033618231379) (lf 1693419988130267192) (lf 138550143057966))) (node (node (lf 24740957921293) (lf 819754100241744018) (lf 68725987057749) (lf 3162419)) (node (lf 30238247673863) (lf 680003) (lf 9076870067985174806694) (lf 3441009)) (node (lf 53328528793629) (lf 7315496973) (lf 16040943791) (lf 131951865233436)) (node (lf 10994466657705893576714) (lf 14832804051) (lf 1711436585663037532) (lf 117660629778496))) (node (node (lf 113811198713999) (lf 135801968418983) (lf 14967038159) (lf 3211591)) (node (lf 1253401) (lf 56630687883271) (lf 136905372803241) (lf 3187075)) (node (lf 106113677893785) (lf 114912858300615) (lf 1085498367919587504) (lf 16107044894)) (node (lf 11879686315) (lf 122609976533143) (lf 3162371) (lf 126457662455886)))) (node (node (node (node (lf 4765048839) (lf 128657893703776) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 136903762043093) (lf 3490073)) (node (lf 7674638256168252850312) (lf 16778674346) (lf 1859683) (lf 3440987)) (node (lf 17044376608787) (lf 14564270279) (lf 9224435015574619766954) (lf 123154966773776)) (node (lf 1482921) (lf 132505178595533) (lf 1135041811574325428) (lf 105564793733166))) (node (node (node (lf 5033385995) (lf 136355548954736) (lf 5033385995) (lf 5033385995)) (lf 132504104607917) (lf 50033349713947) (lf 3326245)) (node (lf 29139004497941) (lf 1581121) (lf 1612345848116068390) (lf 3457383)) (node (lf 121506572230797) (lf 129206509478091) (lf 132507057627309) (lf 128653061865496)) (node (lf 8486285992611741450374) (lf 50033618214931) (lf 136905641238745) (lf 117659958689846))) (node (node (lf 918828892453732493) (lf 93091568025198314593337364) (lf 68725718491165) (lf 3244349)) (node (lf 47832447049751) (lf 1679561) (lf 62129454243881) (lf 3539313)) (node (lf 35736342749201) (lf 15906480331) (lf 8855513644349823500462) (lf 11677319198)) (node (lf 11745452171) (lf 14564368533) (lf 139104664527069) (lf 15369502784))) (node (node (lf 927820697673220230) (lf 135252212596886) (lf 1585320401323098192) (lf 3457357)) (node (lf 48929945329673) (lf 113812943986823) (lf 8855486620552901755048) (lf 3416479)) (node (lf 123708011454617) (lf 8781587041621250719886) (lf 203417436569650) (lf 11678277678)) (node (lf 15906218125) (lf 9076798002144061472918) (lf 3293443) (lf 138552290541646))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131955757547606) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524510351) (lf 53332287348761) (lf 3547567)) (node (lf 26939175837705) (lf 66524279136281) (lf 123710025212121) (lf 3490127)) (node (lf 84628054252200188107210772) (lf 127008023044231) (lf 1630362445917470794) (lf 3383707)) (node (lf 352291) (lf 44535523155985) (lf 8121131093) (lf 13825761358))) (node (node (node (lf 10134610055) (lf 15705350250) (lf 10134610055) (lf 10134610055)) (lf 62126769446929) (lf 136903762043033) (lf 3522845)) (node (lf 5570453523) (lf 68723839311901) (lf 827491) (lf 3375457)) (node (lf 10404098780955983101962) (lf 15638143177) (lf 68726792478797) (lf 136349106503696)) (node (lf 1368103) (lf 132505178595473) (lf 16577781943) (lf 123156980039726))) (node (node (lf 11476787339) (lf 8855301943827363070096) (lf 1810525) (lf 3309867)) (node (lf 954862087250813074) (lf 12953452704) (lf 135805190037671) (lf 3391851)) (node (lf 2080595983) (lf 128656552321162) (lf 9298240007367613317292) (lf 100066027552796)) (node (lf 7046832169) (lf 5973385299) (lf 136905574121688) (lf 126456051843126))) (node (node (lf 43432789811215) (lf 1499191) (lf 139103053717661) (lf 3350935)) (node (lf 118209782145171) (lf 125358554317000) (lf 62129453998121) (lf 3506547)) (node (lf 53328528777241) (lf 1695823) (lf 1657386792259289136) (lf 14362001438)) (node (lf 3288703019) (lf 48934106587207) (lf 2056439) (lf 138551351017536)))) (node (node (node (node (lf 1204363) (lf 15435874394) (lf 1204363) (lf 1204363)) (lf 96218744414351) (lf 53332287332377) (lf 3211535)) (node (lf 82209907356971112272592904) (lf 66524816023577) (lf 123709890961569) (lf 3408215)) (node (lf 119307280507029) (lf 5436416071) (lf 131407546245291) (lf 10939924496)) (node (lf 1400995) (lf 62127843434513) (lf 139104933028053) (lf 15436374118))) (node (node (node (lf 13355901063) (lf 128658296356966) (lf 13355901063) (lf 13355901063)) (lf 106114751783081) (lf 136904298930377) (lf 3473695)) (node (lf 12013723795) (lf 532535) (lf 1908965) (lf 3490145)) (node (lf 85772310036618) (lf 50033081294923) (lf 139104396091627) (lf 10939990040)) (node (lf 96218610196615) (lf 8855378520966094717072) (lf 66528306077785) (lf 128654538260526))) (node (node (lf 13624500363) (lf 100617462112403) (lf 53332555816989) (lf 3440943)) (node (lf 17044108140551) (lf 12953452704) (lf 8781695141208057757862) (lf 3285391)) (node (lf 18144022470681) (lf 6241787981) (lf 16175194287) (lf 123155772080156)) (node (lf 15637815465) (lf 7852466261) (lf 2072701) (lf 138550679928886))) (node (node (lf 81605370723245044522893318) (lf 3691405351) (lf 1135030266232406172) (lf 3227973)) (node (lf 963870386017198226) (lf 56630687948871) (lf 136904835915977) (lf 3424633)) (node (lf 53328528744465) (lf 1504246261309063182) (lf 132507057660081) (lf 1875998)) (node (lf 4094042157) (lf 1540278906820018198) (lf 2023647) (lf 123159127523406)))) (node (node (node (node (lf 1105927) (lf 16912449626) (lf 1105927) (lf 1105927)) (lf 1071953480082866318) (lf 66526963769369) (lf 3522833)) (node (lf 114910844559497) (lf 16845791403) (lf 1013431976714764448) (lf 3539287)) (node (lf 972865490711134344) (lf 7047094345) (lf 9224444023324234498218) (lf 113259361976336)) (node (lf 1417379) (lf 62127843385361) (lf 1135043461982748884) (lf 16644333688))) (node (node (node (lf 900812294115631238) (lf 131957099724906) (lf 900812294115631238) (lf 900812294115631238)) (lf 132504104607919) (lf 9150593986187708924056) (lf 3227941)) (node (lf 7748434236364146507923) (lf 450591) (lf 57731273482311) (lf 3359079)) (node (lf 85837127663781805736280076) (lf 58829979607051) (lf 139104127639725) (lf 117657945423896)) (node (lf 127005875364007) (lf 6107603027) (lf 1693419988130136120) (lf 105565330604086))) (node (node (lf 42333143965709) (lf 1482805) (lf 53332555767837) (lf 3277107)) (node (lf 47832447000599) (lf 811075) (lf 1908841) (lf 3457393)) (node (lf 18144022437905) (lf 100344827939109294114947084) (lf 16040911055) (lf 138548935098396)) (node (lf 11745468587) (lf 16443416787) (lf 1711436585663037500) (lf 12885639232))) (node (node (lf 113811198697611) (lf 135801968320663) (lf 123160269340878) (lf 3342663)) (node (lf 13745439023113) (lf 98530627489893313900199942) (lf 132506789159081) (lf 3219847)) (node (lf 106113677893777) (lf 131405666967751) (lf 1085498367919390896) (lf 16643981342)) (node (lf 15906218155) (lf 9076798002144061571270) (lf 3187075) (lf 128656685744206)))) (node (node (node (node (lf 79187223900077411688054791) (lf 131956428636256) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 62126769446959) (lf 123709622509769) (lf 3522841)) (node (lf 1204243) (lf 16778674330) (lf 7181492323) (lf 3473755)) (node (lf 50029859676187) (lf 15638012103) (lf 9224444022773874507946) (lf 15369109520)) (node (lf 1482925) (lf 123709085573321) (lf 16712130791) (lf 11677491246))) (node (node (node (lf 5033517067) (lf 138554572243056) (lf 5033517067) (lf 5033517067)) (lf 106114751733905) (lf 1558296054712647754) (lf 3211559)) (node (lf 46731190542357) (lf 4362575921) (lf 1612345298024710182) (lf 3506535)) (node (lf 990879889489084556) (lf 113813212455051) (lf 139104127393965) (lf 136349643374616)) (node (lf 8486322021408760414342) (lf 6107586579) (lf 1121531563521933528) (lf 12214550582))) (node (node (lf 1171471) (lf 12148170901) (lf 139103322218709) (lf 3277117)) (node (lf 84022336846697872777953286) (lf 1745097) (lf 66527500755017) (lf 3359091)) (node (lf 53328528793617) (lf 14832771277) (lf 1974385) (lf 12214255646)) (node (lf 15772016811) (lf 16443482325) (lf 1139548161054703836) (lf 126456722931776))) (node (node (lf 927837190414786698) (lf 135252212498582) (lf 1585320401323098144) (lf 3359055)) (node (lf 48932092846101) (lf 127008023060679) (lf 9150634525732254580904) (lf 3441021)) (node (lf 123708011454609) (lf 8781650092566125297806) (lf 203417436438578) (lf 12214255651)) (node (lf 1062946280693907596) (lf 9076798001593970114710) (lf 3326211) (lf 14362034262))))) (node (node (node (node (node (lf 1138823) (lf 136353804124246) (lf 1138823) (lf 1138823)) (lf 131403519221931) (lf 66526426882121) (lf 3383707)) (node (lf 44531361882121) (lf 66524816023605) (lf 123710025212113) (lf 3539279)) (node (lf 84628054252200188107210760) (lf 963883583378350214) (lf 1630362445917470762) (lf 83572547584016)) (node (lf 417827) (lf 44535523123217) (lf 8121131061) (lf 14362632278))) (node (node (node (lf 11208351879) (lf 16108003440) (lf 11208351879) (lf 11208351879)) (lf 106114751783085) (lf 136904298930389) (lf 3359007)) (node (lf 10403094675) (lf 68723570810909) (lf 860261) (lf 3408225)) (node (lf 10404368998033136959498) (lf 15638012041) (lf 68726792478765) (lf 138548129792016)) (node (lf 30239321546759) (lf 132506252353741) (lf 16577650871) (lf 11677769774))) (node (node (lf 13624270987) (lf 1466419) (lf 53332555817045) (lf 3326251)) (node (lf 954862087519248530) (lf 1581232) (lf 127008828350631) (lf 3441003)) (node (lf 2080563215) (lf 1679437) (lf 16175194347) (lf 105563585773596)) (node (lf 7046897705) (lf 7852433491) (lf 16980599019) (lf 128655075131446))) (node (node (lf 43433863553039) (lf 3825655859) (lf 139103053652125) (lf 3547567)) (node (lf 118209782145159) (lf 1630279) (lf 108807751456828358694338600) (lf 3252619)) (node (lf 53328528777233) (lf 44535523139655) (lf 132507192107217) (lf 737310)) (node (lf 4094009387) (lf 1540279456911474758) (lf 2056431) (lf 16107044931)))) (node (node (node (node (lf 1335435) (lf 15704342618) (lf 1335435) (lf 1335435)) (lf 131403384971431) (lf 66526426865689) (lf 3375377)) (node (lf 82209907429036952849072140) (lf 66524279021593) (lf 123709890896033) (lf 3424599)) (node (lf 119307817394327) (lf 7047028807) (lf 130307900334283) (lf 95667175669776)) (node (lf 1466531) (lf 62128917192781) (lf 139104933028021) (lf 15704809578))) (node (node (node (lf 13356032135) (lf 131956831289446) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 136904298930329) (lf 3522847)) (node (lf 14161207443) (lf 532527) (lf 1941733) (lf 3514795)) (node (lf 1286173) (lf 58829979623499) (lf 132507057873101) (lf 95667712540696)) (node (lf 100616656707719) (lf 8855446076609772716176) (lf 66528306077753) (lf 131953073193006))) (node (node (lf 7453250302387237781643) (lf 12148170899) (lf 68725718605901) (lf 3506479)) (node (lf 30238650343447) (lf 581699) (lf 9076843046387410583718) (lf 3375473)) (node (lf 18144022470673) (lf 5436448781) (lf 16040943847) (lf 15369207836)) (node (lf 1044931881915957384) (lf 102762974726248130400632852) (lf 68727329366109) (lf 12885450816))) (node (node (lf 96216999387275) (lf 3691405335) (lf 15101321431) (lf 3293509)) (node (lf 963870386017198214) (lf 47834057990151) (lf 136904835915945) (lf 3449251)) (node (lf 53330676293657) (lf 1504246261309030414) (lf 132506789224625) (lf 15435874334)) (node (lf 7315234829) (lf 122610110881943) (lf 1958111) (lf 13825253454)))) (node (node (node (node (lf 4764852231) (lf 15369764960) (lf 4764852231) (lf 4764852231)) (lf 1071953480082833550) (lf 66526426767385) (lf 3211543)) (node (lf 114910844690577) (lf 16845791387) (lf 1013431976714698912) (lf 3359067)) (node (lf 972865490711117960) (lf 7047159881) (lf 8781713157805590528170) (lf 117657408552976)) (node (lf 1482915) (lf 62128917192721) (lf 1135043461982748852) (lf 16912769148))) (node (node (node (lf 1138699) (lf 136355146301546) (lf 1138699) (lf 1138699)) (lf 132503030849681) (lf 51133398278219) (lf 3260709)) (node (lf 1220629) (lf 385055) (lf 1612345848116297798) (lf 3408231)) (node (lf 85837127663781805736230924) (lf 99739700883462732043010058) (lf 139104396091597) (lf 123155503644696)) (node (lf 127005338427527) (lf 5704933395) (lf 1693419987324829752) (lf 12214362166))) (node (node (lf 86321394720907) (lf 4094107701) (lf 68725987057693) (lf 3522869)) (node (lf 47830836371475) (lf 630857) (lf 66528037642343) (lf 3482023)) (node (lf 35736342749209) (lf 14027432139) (lf 16040911023) (lf 286750)) (node (lf 11611234443) (lf 14832836821) (lf 1711436585662906428) (lf 123158187999296))) (node (node (lf 113811198697607) (lf 100617260679318) (lf 1843297) (lf 3162443)) (node (lf 48929945346069) (lf 98531217785703672605851654) (lf 136904835670185) (lf 3375485)) (node (lf 123708011454621) (lf 8781650092566125297862) (lf 1085498367650955440) (lf 16912449566)) (node (lf 11879686285) (lf 8191327264458147414166) (lf 3195139) (lf 131955220676686)))) (node (node (node (node (lf 9597689991) (lf 136354475212896) (lf 9597689991) (lf 9597689991)) (lf 62125695688721) (lf 136904298930391) (lf 3244315)) (node (lf 3422724115) (lf 16778608794) (lf 106993846205060452603936802) (lf 3490139)) (node (lf 50029725442067) (lf 13490512009) (lf 1941613) (lf 126453501706256)) (node (lf 1876141) (lf 132505178595529) (lf 16712130775) (lf 113261375242286))) (node (node (node (lf 10403029131) (lf 138555109113976) (lf 10403029131) (lf 10403029131)) (lf 132504104607913) (lf 1558296054712647706) (lf 3162411)) (node (lf 86321931657363) (lf 4362575905) (lf 128108608643239) (lf 3539303)) (node (lf 990878240020267148) (lf 129206509461643) (lf 9298240007368016167084) (lf 10469228572)) (node (lf 1384489) (lf 14228807826) (lf 136905708437736) (lf 123157516910646))) (node (node (lf 17043571204103) (lf 16443154611) (lf 123709890928797) (lf 3211583)) (node (lf 100615582834835) (lf 1745101) (lf 66527500754985) (lf 3391859)) (node (lf 53330676293663) (lf 15906513101) (lf 1657386792527921232) (lf 12885426206)) (node (lf 129204361715851) (lf 14832803989) (lf 139105000128748) (lf 128655746220096))) (node (node (lf 927837190414786694) (lf 1107986125593821334) (lf 1585320401323032608) (lf 3408207)) (node (lf 48932092846089) (lf 127008023109831) (lf 9150666052578913616040) (lf 3473789)) (node (lf 1008894837687255184) (lf 8781650092566125265038) (lf 203416228479026) (lf 12215148598)) (node (lf 1433647) (lf 1777753) (lf 3350935) (lf 123159664394326))))) (node (node (node (node (node (lf 1204359) (lf 15033172058) (lf 1204359) (lf 1204359)) (lf 97318524477583) (lf 66526426882073) (lf 3408135)) (node (lf 44533509398541) (lf 66524279119897) (lf 123710025212065) (lf 3391829)) (node (lf 84628054252200188107194376) (lf 1035941177416278150) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 811043) (lf 62128917192783) (lf 8389566549) (lf 1335386))) (node (node (node (lf 13355835527) (lf 16644874360) (lf 13355835527) (lf 13355835527)) (lf 97318524526737) (lf 123709622493337) (lf 3408159)) (node (lf 12013707411) (lf 68723570745373) (lf 958565) (lf 3440993)) (node (lf 10537361555) (lf 8560262142083443769480) (lf 68727060930637) (lf 85772107743256)) (node (lf 88858040197222780681601030) (lf 132506252353737) (lf 1117028512710705334) (lf 15369355310))) (node (node (lf 11476885643) (lf 11289650596080848748562) (lf 53332555817037) (lf 3522861)) (node (lf 1237015) (lf 1581216) (lf 9076870068535266394310) (lf 3457387)) (node (lf 10551681742394114621454) (lf 6241755211) (lf 16175194343) (lf 113260167282716)) (node (lf 11879653543) (lf 5704933397) (lf 2072827) (lf 131953610063926))) (node (node (lf 43432789794827) (lf 3825655847) (lf 1008927826794610844) (lf 3178821)) (node (lf 819738705199775878) (lf 47834058006599) (lf 136905372803303) (lf 3375481)) (node (lf 53330676293661) (lf 1504246261309063238) (lf 132507192074449) (lf 15033171998)) (node (lf 3020251149) (lf 1540279456911474710) (lf 2056415) (lf 117661569302606)))) (node (node (node (node (lf 1335443) (lf 16107044954) (lf 1335443) (lf 1335443)) (lf 792729753094504590) (lf 66526963769417) (lf 3457297)) (node (lf 82209907429036952849072136) (lf 94298575369917379513745432) (lf 123709622460577) (lf 3473751)) (node (lf 119307817394325) (lf 4899528713) (lf 130307900137643) (lf 100065222246416)) (node (lf 1859747) (lf 62127843418129) (lf 136905641074869) (lf 16107044899))) (node (node (node (lf 13745036271623) (lf 136354877866086) (lf 13745036271623) (lf 13745036271623)) (lf 132503030849705) (lf 136903761928345) (lf 3178789)) (node (lf 12013756563) (lf 532511) (lf 2007269) (lf 3539297)) (node (lf 15944730714125) (lf 58829979639883) (lf 132507057873069) (lf 100065759117336)) (node (lf 127005875314855) (lf 1728595) (lf 1693419988130267224) (lf 136351119769646))) (node (node (lf 15944059559947) (lf 12282388627) (lf 68725718605853) (lf 3522863)) (node (lf 47830836387863) (lf 614467) (lf 9076870068535266164902) (lf 3408241)) (node (lf 35736342749213) (lf 7315628109) (lf 16040943823) (lf 126454307012636)) (node (lf 1400875) (lf 14564368595) (lf 68727329366077) (lf 113262583201856))) (node (node (lf 96216999387271) (lf 100617327796375) (lf 15101321423) (lf 3342661)) (node (lf 963870385950048390) (lf 56630151012359) (lf 136905372803273) (lf 3473785)) (node (lf 53330676293649) (lf 1504245711217672206) (lf 1085498367919587536) (lf 15704342558)) (node (lf 90673421238059478307651596) (lf 119311441649815) (lf 137455464202462) (lf 15369617486)))) (node (node (node (node (lf 4764917767) (lf 126458870415456) (lf 4764917767) (lf 4764917767)) (lf 1071952929991475342) (lf 123709622509781) (lf 3375385)) (node (lf 7674638247921714299016) (lf 11946770586) (lf 1013431976446263456) (lf 3391835)) (node (lf 1269787) (lf 14027399367) (lf 9224444023324234301610) (lf 9664413712)) (node (lf 1417385) (lf 123709085573325) (lf 1117027413064843444) (lf 100067235512366))) (node (node (node (lf 1812045835) (lf 138554169589866) (lf 1812045835) (lf 1812045835)) (lf 106114751766673) (lf 51133398212635) (lf 3309861)) (node (lf 15944596496403) (lf 1432179869500162078) (lf 1612345848116297766) (lf 3424615)) (node (lf 121506840682651) (lf 99740291179273090748661770) (lf 139104396091565) (lf 126454038577176)) (node (lf 127005875298439) (lf 6107619411) (lf 136905775456473) (lf 113261912113206))) (node (node (lf 918828892453707914) (lf 7852236853) (lf 68725718556701) (lf 3211577)) (node (lf 47830836371463) (lf 11953940565911115726914) (lf 62129454243913) (lf 3506545)) (node (lf 53328528793625) (lf 14832738507) (lf 16040714415) (lf 1335326)) (node (lf 15772000427) (lf 16443449557) (lf 1711436585126035516) (lf 12885729344))) (node (node (lf 783705509597364358) (lf 135252212596902) (lf 53332287299617) (lf 3342667)) (node (lf 31337759301641) (lf 118211393167559) (lf 9150666052579048063144) (lf 3391869)) (node (lf 106113677861009) (lf 8191291231262545068174) (lf 203417436569682) (lf 11677319203)) (node (lf 15906250925) (lf 9076798002144061571222) (lf 3260675) (lf 136353267253326)))) (node (node (node (node (lf 10134560903) (lf 138553498501216) (lf 10134560903) (lf 10134560903)) (lf 62125695672337) (lf 123709622509721) (lf 3277083)) (node (lf 1812127763) (lf 137450900242586) (lf 126459139874978) (lf 3539291)) (node (lf 50029725442059) (lf 14564335817) (lf 68727060930667) (lf 128652524994576)) (node (lf 1876149) (lf 132506252353743) (lf 16712130743) (lf 117659421818926))) (node (node (lf 11476770955) (lf 132504104607889) (lf 1558296054712582170) (lf 3195179)) (node (lf 117110136348821) (lf 4362543153) (lf 131407277777063) (lf 3342697)) (node (lf 2214846487) (lf 128656686547147) (lf 8855504637150434525356) (lf 10940022812)) (node (lf 3825541159) (lf 14363025554) (lf 136905708437720) (lf 12214640694))) (node (node (lf 43431850270727) (lf 16443154581) (lf 139103322218701) (lf 3244351)) (node (lf 100615582834823) (lf 1876173) (lf 66528037642313) (lf 3424627)) (node (lf 18143888220177) (lf 15906611405) (lf 1657386792527921200) (lf 548894)) (node (lf 15771984011) (lf 16443416725) (lf 139105000128732) (lf 131954281152576))) (node (node (lf 26939175854093) (lf 31339772813337) (lf 1585320401054597152) (lf 3440975)) (node (lf 84626873552489231146975240) (lf 118211393151111) (lf 1925227) (lf 3506557)) (node (lf 1008911880453062800) (lf 8781650092016033906830) (lf 2007157) (lf 12885426211)) (node (lf 11142049619144025096206) (lf 48934106603545) (lf 3416479) (lf 15369683030))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fe10e82230f31 0x20fc386821b0e21 0x210618f82e28437 0xdea421c38106f5) (w 0x158a422c37f062e 0x1c0c35948478436 0x189638186249093 0x1da425c2af0ee5)) (q (w 0x1804377484d8086 0x1baa427c6b90b62 0x1bb436848518dda 0x21562b188538dd6) (w 0x215e15682ab0f2d 0x1bac42cc6ed0d4d 0x21762d9847f10b7 0x1a8a42fc4d50b5d))) (q (q (w 0x212437346258c4a 0x218626a885f096a 0x12ec35cc6010d71 0x213e42784b690c7) (w 0xdf2432c1c909f9 0xd5442048678046 0x1c0c366484186fa 0x18b6301862c90d3)) (q (w 0x85a308c6ad0c21 0x215442f486b83b6 0x21b626a8223072a 0x21be06f81b104f5) (w 0xdf2438c2e506fd 0xacc3ae487385ca 0x21041bf47b38f66 0x211e26a88469083)))) (q (q (q (w 0x5660ae81590e31 0x1fee3fd82fd1015 0x1aca328c6f10ca1 0x12e42ae86b390d2) (w 0x132243ac51f09aa 0x1be435248778366 0x16842f748798dee 0x21f63c2801090f7)) (q (w 0x1aaa43fc6050de9 0x1b5434048818d5a 0x1a0e35686828d03 0x18960a3862508f9) (w 0x1a8c34ac7030d29 0x1e1e3c380109107 0x42442c6950de9 0x1e0400848878f2a))) (q (q (w 0x1e263c480108f03 0x18e416b85fd0cdd 0x222e17e83749113 0x223622f845b05c5) (w 0x1e62447c1f70591 0xb8a448c7cf0aae 0x169413c4893872e 0x225e376868c912b)) (q (w 0x226e1f488998c52 0x1b9c344c7030d11 0x1df63be8010913b 0x19fa301c6030c9d) (w 0x193e1b683e9112e 0x1ef43dc84010f91 0x228634486a2913f 0x68237bc6f90ded))))) (q (q (q (q (w 0x20a43ca87b1044a 0x226e44d81469147 0x228e451822b0f61 0x1e163ff87850341) (w 0x1e5641487950341 0x17f60c885fd0c71 0x18e60ec8073042d 0x1a2c2ff86dd0af5)) (q (w 0x1ffe02082168bff 0x1d6a452c5c70bdd 0x11b42f742ab8556 0xb140f88298914f) (w 0xa6c02382989153 0x22b62e3829c9157 0x22be3d181d90f11 0x22c60c4818d04f9))) (q (q (w 0x145a459c1db0421 0xb1245ac5c903b6 0x21fc33d48b78466 0x22ee23785ee9173) (w 0x1a8c45ec7030cf5 0x1a5a460c36d117f 0x231634588c38df2 0x1d92463c6810c55)) (q (w 0x1ae434748c9876e 0x23360bc82c69197 0xdf41ba804500ed 0x6cc2aa84ce919f) (w 0x234e0d9821691a3 0xdf41bd83090096 0x4246ac0730aae 0x1ec246bc5570c72)))) (q (q (q (w 0x1d6246cc7410546 0x1e6246dc75d055a 0x236e46d82af056a 0x158a46ec4d50971) (w 0x1ffc14e48df8d66 0x1ffe2f685e703b2 0x423bcc7790021 0x42458c5a51162)) (q (w 0x126c3b747838f06 0x31612d80c491c3 0x238e03981d90425 0x13ea0dcc1890371) (w 0x23962b985710642 0x239e0d4822b0429 0x16f2474c2490531 0x9e2475c4ab095e))) (q (q (w 0x23be06e88ed849e 0x23c618f83230ae9 0xc7c479c3550759 0x1b4a47ac37d06fe) (w 0x1b4e2b186018c02 0x23de02485170941 0x23e63cf84010f5d 0x1d2c40f844f100d)) (q (w 0x12b41ae8542900f 0x23f638186c091f7 0x214c2da48ff8dce 0x1b7e37686de9203) (w 0x1b02481c3550685 0x1c0c36d46c190d2 0x157436085048e07 0x241e2c085d4920b)))))) (q (q (q (q (q (w 0x1b6a484c7030d99 0x1b04283487f90fe 0x12b42a046c18ac2 0x243637885f09217) (w 0x243e0c880030c5e 0x1dca488c5830b65 0x1be436e49138b02 0x15e438186e6922b)) (q (w 0x181436d8578922f 0x1b7437c86b49233 0x246e2be84bb0dbb 0x247641785a11009) (w 0x24742cd859d1001 0x244e48987749003 0x17c62f985f10005 0xb122f9c3170611))) (q (q (w 0x1b3a48ec1e103e2 0xac1be491f8dee 0xdfc2f9837a9243 0xe761ce82e28be7) (w 0x248e0c784a9093d 0x146a492c4550ba1 0x146a493c0470092 0x15e2494c043008a)) (q (w 0x21a433d492b8afe 0x21a601682148cf7 0x1ee2496c3db08cd 0x127a497c59f0b3a) (w 0x168c24f49318b36 0x1b1e36a86c69267 0x165a49ac1c70425 0x1be4361493784ba)))) (q (q (q (w 0x24e62b5853e8d87 0x1782400c49b1001 0x1bc433a493b87b6 0x19d616b83350cce) (w 0x124249ec5810ff1 0x134c265493f873e 0x250628f85d68997 0xb8a4a1c5e10fc5)) (q (w 0xfec1fb82f7082e 0x251e18c8306928b 0xfe24a4c3fb07ee 0xfe220dc41b05ee) (w 0xf3c1e8849106e2 0xdc620d894505c6 0x1ada20dc51f0ac1 0xbf41bf46b78dda))) (q (q (w 0x154c445494b8aa6 0x15cc0e584fa9117 0x1241a1494d8ade 0x25462a485ee929f) (w 0xb8a4a9c2ff07f5 0x91413e49558856 0x181436d857692af 0x14642a689228c0b)) (q (w 0x25662df87e08db7 0x256e269857f0b75 0x17024aec3d10779 0x77410b495f8396) (w 0xe6e1cd889283bb 0x1442447c88f11f5 0x1cac00848938b92 0x125c1b983f28e57))))) (q (q (q (q (w 0x243433349618bd2 0xbc333c2d70006 0x41405d80b70062 0xb8a0afc15f0206) (w 0xf3c1de43a7874e 0x258e1fd83f9121b 0x6424b2c5e50539 0xc6418248899112)) (q (w 0x11a416e846a92cf 0x11ae1ca847e88d3 0x1ec24b4c6ad0dad 0x1be4313496b8bbe) (w 0x127e2d0849e92db 0xc5e1908317099d 0x1ee22a0c35f0a81 0x147c281496f876e))) (q (q (w 0xfa4450847e92e3 0x25d60b882c692e7 0x199a34bc96d0d2d 0x16f21d8c3b90762) (w 0x10944aa43b98b36 0xe961d283a692ab 0xe9e197811b087d 0x10fa4b6c25d0531)) (q (w 0x24d410b49778892 0x9446749358aae 0x1041bd497986fa 0x220c23d497b8092) (w 0x198c33b497d887a 0xcde00183370bf6 0x1572355c9690d55 0x11ea4b4c4d70722)))) (q (q (q (w 0x1572346c68d10b2 0x104c23d4859870e 0x26060e381b892ff 0x9ea4c1c44912d5) (w 0x110c4c14985835a 0x19be33782d69307 0x12d24c3c2b30f2d 0x1a424c4c55d0d66)) (q (w 0x46c3ac46918d5a 0xfcc01583f69317 0x263e1c08374931b 0x26461bd802706e9) (w 0x254c17f802306fd 0x1bac376869892a7 0x263418383f28dd7 0xb941fe83f29327))) (q (q (w 0xdd44c88308932b 0x11c41848378932f 0x10742df49998bda 0x267620e84909337) (w 0x9dc13c80290371 0x2686441847c933f 0x268e1af835d0921 0xb8c4aa83d30b7d)) (q (w 0x269e26a84b4934b 0x26a6353889707cd 0x13222b5c56b0595 0xb5a4d5c4ed035e) (w 0x247c2e8466b8cd6 0xc124d7c55d135b 0x26c626384c9005a 0x2196263886509a1))))))) (q (q (q (q (q (q (w 0x13e24d9c4d30ab9 0x15fc2ea49b58392 0xfec0708432936f 0xe54386443387e6) (w 0x19b633682d69373 0x16ba4ddc28b0e59 0x10744c949bd90b6 0xdac45f847c937f)) (q (w 0x11fa4e0c063117f 0x1ab434e48c19182 0x270e0bc88da8d3b 0x144c288804b0681) (w 0x1ea44d387ac938b 0x261e4c38758938f 0x17ac24a83d5092d 0x272e17583669393))) (q (q (w 0xfca49fc46f127d 0x5ec46d49cd85fa 0x27460d184b6939f 0x9da4e9c89d07c9) (w 0x1c324eac2790052 0xe8442349d780c6 0x29c06249d98702 0x3162578592814f)) (q (w 0x16622c9c4af0b2d 0x63c2504597895e 0x9460c682508943 0x6ea0f0c18b03c1) (w 0x12bc2ca41bb8312 0x14fe256853e8b2b 0x13e227bc4ab09ed 0x12ac27e44f98956)))) (q (q (q (w 0x150e256854289fb 0x13ea29ec4ad0a79 0x168c46844fb8956 0x222e238888a8b33) (w 0x24ca468c18f1261 0x12bc49b4931831e 0x127e0c7849e9267 0x267249bc2b911b5)) (q (w 0xb3c19a499d88da 0x139625284e4866b 0x69a0c2c185048d 0x60c0e841818302) (w 0x74616682f4834f 0x1272123c2cd05e5 0x155c4714187830e 0xbd6256893885e7))) (q (q (w 0x26aa24ec0df1309 0x62c48e48e38b3e 0xcde1678336923b 0x23da46bc75711ad) (w 0xb441d848f7831e 0x17e62fc80028763 0xa2fdc5fb0005 0x17dc00145f58bea)) (q (w 0x17de304801a8007 0x64200dc6070035 0x18c40c846078c5e 0x18be31981908c13) (w 0x642318c6350321 0x191c0f741918c6e 0x96632a825883df 0xada319c65f056d))))) (q (q (q (q (w 0x198415b46358cba 0xb5e33482d6856f 0xf321a9c67906a5 0x17da1e6c6f90d0e) (w 0x1b5430745f78dda 0xd4e36a83528c1f 0x188230cc6ad0c31 0x199430946218d5a)) (q (w 0x186e332861a8c27 0x7ba311c6650c45 0x199412c41ef8cca 0x18de378863c84b3) (w 0x17d231ec6f30c7d 0x1bcc30445f58de6 0xb5e37982d68c13 0x19aa317c6e50c5d))) (q (q (w 0x1b2c001463f8dca 0x18c636586308007 0x19b22fcc6a10bf1 0x198c32246478d42) (w 0x17ee33185fa8c8b 0x420c4c1890021 0x63c0084195832a 0x62e0c58010831f)) (q (w 0x420c6c18d0021 0x1d5c00841938326 0x19763c580108cab 0x4232fc7910021) (w 0x1e4c00846618e7e 0x19963c680108cc7 0x682008c70b0021 0x340d040098012)))) (q (q (q (w 0x3e00781a0801b 0x61e25182d3030d 0x24ca0d0c4a90941 0xd7417a42d387a6) (w 0x128600288d485eb 0x2512334c04711ed 0x11bc1b8466b88da 0x19b6172837486e3)) (q (w 0x1cb233cc9d310bd 0x272a343c4071386 0x230c33e46a1865e 0xe7c350879c8d5b) (w 0x5d43a046a18702 0x240c646cb889e 0xc4444446d5801a 0x136c26e88888623))) (q (q (w 0x1b9602381e089bb 0xa6c376c0470255 0x1bce095829a8de3 0x1be62d9889d07cd) (w 0x17ba385c5530bdd 0x27343ce473f8a8e 0x15d40fb890a8eaf 0x1b2c41f478b8ade)) (q (w 0x1b3437a85610ba2 0xe8410d85608d97 0x221421f421b8702 0x1e4617288648f1b) (w 0x10fc220844d0761 0x1e4e10c82c8889b 0x12541c0821b0ac2 0x19c0a1844c8437)))))) (q (q (q (q (q (w 0xd9c1b582ed05ce 0xea44eb836a80cf 0x113c1d3444d8702 0x235648f85d2907f) (w 0x243bc48f78ac2 0x1de2499c00d001e 0x9da49cc0e301ca 0xc0c1fd4945838e)) (q (w 0xb2c04981148607 0xfac136857a8127 0x1cb208ac6890e06 0xbac33c84070126) (w 0x24e3d6879d0756 0x147c2bb887f0ba1 0x24a33cc5810936 0x1eac2f787a90a9e))) (q (q (w 0x1ea42c083b70cf2 0x25842f740938f5a 0x110c049879f1326 0x1ec41e883dd07aa) (w 0x1e9c17187a108b6 0x16c2049c48d090a 0x18044288563057e 0x23642ea86fd0df6)) (q (w 0x117422180930f32 0xb8c22d87b10b02 0x1eb426a83810f4e 0x1e4c2b140938f52) (w 0x10fa1eec69b0c02 0x144419487a11316 0x1d0444783dd0bd2 0x1eac246892308ba)))) (q (q (q (w 0x110c1c089af0a3e 0xb8c22d87b10f5a 0x1bdc2ea43dd8f4e 0x1e644ec88d90d9e) (w 0x1eac1ee851d138a 0x24c2f489af0a3e 0x117422187ad09aa 0xb8c22d87b10b02)) (q (w 0xe0449187a90f4e 0xf7636f867e8127 0x1eac24d86a10aee 0x1e7c1db85ef0a8a) (w 0x1e4e1cf87a91326 0x21fe02f82ef06d9 0x2712447c5a5130d 0x17a41cf89230ad6))) (q (q (w 0x1a84356843a8ad7 0xe7c3ce832f076e 0x15e41ee836a92c3 0x223e447879e87bb) (w 0x1e4c2b587ab12c2 0x16041e883d50886 0x1234242845b0f62 0x1e843d780930f52)) (q (w 0x1eaa2b5c7a705c6 0x17bc3cf85450d42 0x1a861cf87a91326 0xcac08e84050ccd) (w 0x10ec21e83e50662 0x16943cf83b705d6 0x1a5443f88570d42 0x175437a88bd0d12))))) (q (q (q (q (w 0x1c342b5879911b2 0x24c1cf83a90f3a 0x1e6c3d28381090a 0xf5422183c10eee) (w 0x1e8422e874107a2 0x116c3d887af0b02 0x24e3d487a705c6 0x101c21e86eb10bd)) (q (w 0x1bdc35a43a9876e 0x147c4e385d1080b 0x153c3d5856b8936 0x264c1f982e50bde) (w 0x1cb408d83a90f3e 0xf5422181790eb2 0x1e8422e874107a2 0xb8c22d87b10b02))) (q (q (w 0x1bae3d687a90f4e 0x21444e189bb0b61 0x1e6446c85d50df6 0x110c24b86eb0f27) (w 0x1ec42c0845d07aa 0x13543d382e308b6 0x1742375c7a90f5a 0x1a544e286f50a3a)) (q (w 0x46c33c843d0f56 0x11bc3cf8759076e 0x110c37585ed08da 0x16043d0845d0e82) (w 0x1e9c171845b0f62 0x1bae3d487ad1246 0x1cb408d83a9111d 0x1d043c981790eb2)))) (q (q (q (w 0x272426a87b10b02 0x117422187ad0dd6 0x1e9c171845b0f42 0x221421e43a98f52) (w 0xedc08d85d10dd7 0x25343cf87590a3a 0x16043d385ed08da 0x23141f347938f5e)) (q (w 0x101c06788c5887a 0x25444c948d9876e 0x1cb408d88d90f3e 0x125c1e881790eb2) (w 0x1ec422e87410f26 0xea422187a108b6 0x1e9c17183d50f5e 0x24dc3cc49518126))) (q (q (w 0x223a4a8c951130b 0x1d64396811b11b2 0x262c21e488f82f2 0x26ae3cf898b876e) (w 0x1e644d585a510ad 0x174437a8695111e 0x25442f4894d0a3a 0xf542218793092e)) (q (w 0x16043d0845d0e82 0x1e9c171845b0f62 0x24e3d780930752 0xcbc2e888850875) (w 0x154c3d5879d0a3e 0xd9a1d4c5ef0a9a 0x147c19785d11172 0x215e2a685ee8f27)))))))) (q (q (q (q (q (q (q (w 0x1e7417287930f56 0xedc3cf89cd07e6 0x1ec4221888f8752 0x168c4c348b98702) (w 0x1eb424288b912a3 0x1ebc3d885810126 0xf5422d83d10f42 0x1e7a242c7a705c6)) (q (w 0x1c341db838b0eae 0x26140bd83a9111e 0x110c3d88581092e 0x1eaa1d4c7ad0f5e) (w 0x126428e851f138a 0x1b7c37a85770ba2 0x46c21e86990d2a 0x11bc3cf8759076e))) (q (q (w 0x25441d485ed08da 0xf441ea8443090a 0x16043d0845d0e82 0xb8c22d87b10f5e) (w 0xea63d680930f4e 0x174424c851d1389 0x1a5436f86f50aee 0x1be2242c43d0d32)) (q (w 0xb1c46d46f981a6 0x254439f84870eaf 0x261a049c0930752 0x16744cd43a98b3e) (w 0x10ec34e86ba8e7f 0x223e19782eb096a 0xf6c45cc3d50b7d 0xea404987a705c6)))) (q (q (q (w 0x17243d540938126 0x26bc4a8c51f0753 0x1eb42c087a909aa 0x6843c887929357) (w 0x1ebc2c087a70f56 0x1a544c547918f5a 0x1eac28f85d10dea 0x1eb43d785810b92)) (q (w 0x1e742e487908f27 0x26ac3c9879f139a 0x178c2f384430702 0xea23c9c7af0bca) (w 0x16042b5498b8cf2 0xea42b5c7a90f5a 0xedc3cf83f305ca 0x178c2f387a91316))) (q (q (w 0x1a1c1f2498b8f5a 0x174417286f50d12 0x1eac0d0851f10ca 0x178c3d383b70b92) (w 0x1eb43d785810bca 0x5ec1c5870c9357 0x24dc2e487990f22 0x1e463d685e50bc6)) (q (w 0x1e724ddc9510ba1 0x26ac3cf89cd0f22 0x179c3c984971316 0xf5422187af0bc6) (w 0x1e8422e874107a2 0xb8c22d87b10126 0x1bec2e847918f4e 0x15dc4a686df0a3a))))) (q (q (q (q (w 0x17243d5849b12c2 0x16042f287a7076e 0x13ea3c9c7a90f5e 0x25343c58541032e) (w 0x1e7c4c9839f0b92 0xf441ea84430f26 0x17942f185e70f42 0xb8c22d87b10126)) (q (w 0xada2a0c7910f4e 0x99415185230c8e 0x16c42ea85d105ce 0x1bd41b3844d0af6) (w 0x1a5434086df10a2 0x134c21d869b0d32 0xe7c3ce89b1065e 0xedc3cd87a50702))) (q (q (w 0xade22185810f3e 0x10ec2bb85010ba1 0x1a5438182e78dee 0x14062c086e70dd2) (w 0x134c28086870b5d 0x68415b84970f16 0x1e7c1db85c90f56 0x1d041ea84430782)) (q (w 0x178c2f387a108ba 0x1ebc2c080930bca 0x1e9c171845b0f62 0x1d6215bc5410f22) (w 0xd9c33e88c3107e 0xdba1e0c32f0702 0x1a6c03185018d02 0x1d640bd883f0e1a)))) (q (q (q (w 0x125c19789370f32 0xb942e487ab0782 0xadc4e683f30f3a 0x1d041e883d50a82) (w 0x178c2f387a108ba 0xb8c22d87b10126 0x178c1ed85bf0f4e 0x1e9c17183d50126)) (q (w 0x157433d83668127 0xf060ba88da856f 0x17ba1e8c11b11b1 0x273c1d543d58a9e) (w 0x124424983d508b7 0x22640a3445d8126 0x33c031849787ce 0x5ec396870d080e))) (q (q (w 0x1d0408d88db1386 0x1d643ab81490782 0x1ebc22e846f0f3a 0x116c248445d876e) (w 0x1506049846d0926 0x11743cf846d07aa 0x1a1e270888888bb 0x158c3c5c2190589)) (q (w 0xf9c34787918c02 0x1cb42038759019e 0x24023c9c3b71386 0x1e4c3cc88470516) (w 0xe842a987a909aa 0x1cb43d6840708b6 0x19e21d0c3811386 0x5d43a0896b089e)))))) (q (q (q (q (q (w 0xebc1e989370f32 0x154c1b987a907e6 0x17bc1d0879f0a82 0x24c3d382e30922) (w 0x230c22043a18f5a 0x1d04345811b08b7 0xcbc067817507ce 0x1d6446d83b7080e)) (q (w 0x11b4237879f0f3a 0x1d5c4e1872d0742 0xe8622e87ab0f5e 0x1e7c26a879311b5) (w 0x261c2d185a50f52 0x17ac24884930702 0x1eb43d780930742 0x117601281888743))) (q (q (w 0x25aa2a0c2830df1 0x1d6408d88d9089e 0x1cb43ab83c10e82 0x105c21383d70f3e) (w 0x24c3d382e30742 0x24542bb43a18f5e 0x1be622783d08cf3 0x236c0ba87410eb2)) (q (w 0x125a3c9c9c30e5a 0x1c3406780630236 0x5d40bd87410eb2 0x1cb420388db0292) (w 0x24fc3ce84979386 0x11343ac4799876e 0x16042bb86e10d02 0xebc1e985db0f62)))) (q (q (q (w 0x1ea44c9832f0936 0x15142a385650f56 0x1e744c385a50bde 0x1e7c2368491127e) (w 0x24c3d382e30f32 0x140c363868e8acb 0xcbc175849b07ca 0x1e4c4b545db876e)) (q (w 0x105c3cf83d70126 0x1d5c3d382e30aca 0x1de21d0c7af0742 0x23fc4b84565808a) (w 0x1e662c0849b10be 0x211e17580631135 0x1ec21d0c3a10f41 0xedc24b48998b8e))) (q (q (w 0xda419783a8892f 0x46c0a3862b0d02 0x1c343a0875900c6 0x31c0a4817b02ea) (w 0xfcc1fb82e5130a 0x179c3ce84970f3e 0x1e4c44c43698bc6 0x1ec4227856a8753)) (q (w 0x1d042e485c70f56 0xfcc17289cd02ea 0x1e7c4c285e70bc6 0x124c1b4893f0752) (w 0xda62f384910702 0xcbc41f86ad0899 0x17242e387ab0f62 0xeac226c7410eb2))))) (q (q (q (q (w 0x1244249817b02ea 0x1e7404983a10bce 0x1bac4dd449791b6 0x46c44c8581089e) (w 0x1eb40ba87410eb2 0xebc24b893f11b6 0x179c24987af06d2 0xda63d083a10126)) (q (w 0xcbc34088c300cd 0x1eac3d8868f0d16 0x33c2e485c707ce 0xff43bb87a50eb2) (w 0x12541c084270e5a 0xedc04983a10bce 0xb8c1b484170f3e 0x86a033c79d0f4e))) (q (q (w 0x1eac347851f0c02 0x1d6406785c907ce 0x12541cf87ad076e 0x149c444421b8bce) (w 0xff410d44958a52 0x105c3cf84270e5a 0x19c3d382e306d2 0xe8444c80930742)) (q (w 0x86e122857880cf 0x1e82033c0670f41 0x105c3cf80670752 0x1ebc3d382e306d2) (w 0x15fc24240678742 0x1d042df844f0236 0x17b43ac88db02ea 0xda63d089870b3e)))) (q (q (q (w 0x12442f785450755 0xda41db879e8743 0x109404983a108da 0x167c4e787a705c6) (w 0x1e840338757130e 0xe8623783d486d3 0xda43d8858b0b7d 0x1e9c17184250742)) (q (w 0xda603389870b3e 0x1e7c33e83b70cf1 0x15fc1e989bf0d42 0x159c3d485bb0936) (w 0x12442f783ab0a8e 0xea63d382e3084a 0x20fc1eac697028d 0x5d43a0811b082f))) (q (q (w 0x1d6446d80cf00c6 0x1e741d4846d0f3e 0x1cb44c3859f0292 0xea64e7870d1386) (w 0x1e7c36583b70c09 0x16fc1f9849b0afe 0xdcc28f87a9134a 0x17bc3d683810aa6)) (q (w 0xea4237893f0922 0x1e9c17184250126 0x1c3403389870b3e 0x1eac3d08757139e) (w 0x162c2ef436986d2 0x24c1b487b106e7 0xda603387a705c6 0xeac46d81750899))))))) (q (q (q (q (q (q (w 0x124c248879d139e 0xb8c21283690bce 0xea603380930f4e 0xeae269857f135d) (w 0x1d042e085bf089e 0x1ec428f88db02ea 0x178c2e485c70f56 0xea449f87ad0702)) (q (w 0xda42f384910926 0x1e9c17184250126 0xbac25a406780ce 0x19e03387a08127) (w 0xda608d844f0879 0x24ca1d4c6df0d31 0x119417144278f4e 0x7042d8444d88c6))) (q (q (w 0x1742231c4e10ac6 0x2b41de44858a3e 0x131a249c3f907e6 0xbec2a385a109d2) (w 0x13a62e485ee892f 0x140a181c0e50605 0x1afa1a3c34f068e 0x21e423d434f8bfa)) (q (w 0x12122b3c5d50a4f 0xc6c26444858b02 0x26a423d456b89a2 0x1a5e094829c8c0b) (w 0xbac1f246a183be 0x224c0eb85428d7f 0x75c14e46cb8a36 0x168417d84928eaf)))) (q (q (q (w 0x231c1b542fb85b6 0x224e22a847c8f27 0x175a42bc59b10ad 0xff423f487990f2) (w 0x226e1fe85be9133 0x231e210841905c5 0x10a6217842905c5 0x178246cc5970b7d)) (q (w 0x16342ef48ff8a66 0xa7405782509203 0x18dc0d349338532 0x248c28c46378c0e) (w 0x24de127827c8a33 0x256c2ae493f81c6 0x1bdc35486010ba2 0x92414d495b8d4a))) (q (q (w 0x166c27685c092c3 0xb6c16e806692d7 0xd541ab899c930b 0x13e40cc85969317) (w 0xde01b8666934b 0x22540d78249084d 0x77c0eb893904f6 0x26ae2e285ee9353)) (q (w 0x220c21f49b18a9a 0xedc35f488388f6 0x26fe355847c8d7f 0x19b24e3c5370bb9) (w 0x1a541f2843b0652 0x72c27c466d8d12 0x14b629682e29393 0x131a4e5c57f0b79))))) (q (q (q (q (w 0x265a4e9c55305fa 0x26aa4cbc3750632 0xb540e849ab8a9e 0x27c2fd83370ce6) (w 0x10ec21e80170072 0xfe20e8c3e707ca 0x144216ac2ff10ce 0x139c0dc42ff9246)) (q (w 0x16c438433789e2 0xdcc171467387d6 0xe540b2847c86e7 0xb542b2837c90cf) (w 0xa6a16ac2fd1116 0x1aac2b045658156 0xfe24ebc47d10e3 0x273417e82d5015a))) (q (q (w 0x7461db81d0815b 0xb5616d82f70925 0xbfa17bc04306f5 0x11ea17fc3290962) (w 0xb5c33849d990b6 0x19c616d846685af 0x1b9c336c3b70cd9 0x74417f843a93b7)) (q (w 0x1a5434484ff076e 0x277617284b485ff 0xdd24efc173058d 0xe641ce49e18636) (w 0xb6416e8430873b 0x194e32981848863 0xbfe23d82ff0d45 0x278e2ae86ab08fd)))) (q (q (q (w 0x1e824f2c30106fd 0xc8c43249e78892 0x26f423f49e9898e 0x27ae1c884df137b) (w 0x15ea4f6c6910dc5 0xd7417149ef8afe 0x27ce16e853e93e3 0x11ac4fac6ab0ac5)) (q (w 0xedc1f349f7872a 0x27ee1db83e493f3 0x15024fec4d50ac5 0xb524ffc581076e) (w 0x16342df42d58b3a 0x19e633c868a9403 0x175a501c1f70bb9 0x11ec35286f712a2))) (q (q (w 0x25461fe87ad0892 0x8642af85cf1375 0x1bdc4a88a05858a 0x11ec35486a50c02) (w 0xff43d687a10892 0x1aa24a8c14909a6 0xe1c3c8c47f0f22 0x52426983fd0f5a)) (q (w 0x115443c847a940f 0x28260e582c490f3 0x1e72505c55309f2 0x25442f78a0b140e) (w 0xc8c3d187b1058e 0x5243c845b78b6e 0x1e742698387058e 0x12c40e8479187fa)))))) (q (q (q (q (q (w 0x72c2af84f90a3e 0x1eb43bb879b0432 0x1a5430082c509a6 0x11ec35186a90d12) (w 0x11c43cf87a11306 0xb1c0a4879106c6 0x1eb42dc85b70bce 0xc8c1fe87a30f62)) (q (w 0xc8c50484fc83a3 0xca428c41d183a2 0x7c42e4836b10ae 0x1c34120875900c6) (w 0x15fc4dd451982e6 0xf322dbc3b910ae 0x94c24a83b30176 0x1cb42de85970afe))) (q (q (w 0x1e7c211859d0832 0x1ddc3cd87a50d7e 0x135c3d083fd0f62 0x1bdc2db87a909b2) (w 0x11543d8851f0f56 0xf5c2cb43cd8f62 0x167c2dbc5bd0833 0x6643c8c2b30f2e)) (q (w 0xf343a085190eb2 0x1a8c34488bd0d4a 0x147c3d5851d0ac6 0x11fc35486010ac2) (w 0x8641fe82c70292 0x1eb43d88387058a 0x66c3c843cd8f3a 0xb140b982410eb2)))) (q (q (q (w 0x167c2f74519858e 0x1d6415985c90f2e 0x13642fe47918a9e 0xe441dc866f0f52) (w 0xa9c2bf8587071a 0x175c2e88561054a 0x1e443d5851f0abe 0x1aa435286010dee)) (q (w 0x14643a0845508f6 0x1eb43bb879b0f4a 0xb1410c83fd0f62 0x1eaa28cc2c70292) (w 0x18042b0851f0f22 0x1c341ca846b0d52 0x1ec43d685190476 0x524162821907fa))) (q (q (w 0x21c42354519858e 0x14641e64587872a 0x159a1e6c1d10f46 0x2a4074451988aa) (w 0x9dc13c83ed0052 0x5dc3ac82b30f2e 0x66c12e82410536 0x165c2f585e70332)) (q (w 0x16f41eb82c5058e 0x7460e883cd0bd6 0x13842c482a71111 0x17442eb838d0722) (w 0x180437b85610abe 0x94c23d86a90d4a 0x8dc3a0842708aa 0x161c386823b02e6))))) (q (q (q (q (w 0x8643bb879b0f4a 0xaa42ea438d8292 0x18c424a865b08a2 0x21442d98463050e) (w 0x1a9435386010dee 0x1cb41ca846b0d52 0x4b40b981710e1a 0xae43bb879b0f4a)) (q (w 0x5242c089eb0a52 0xed41328184850f 0x19440c385770af2 0x12542fe86070d62) (w 0x16cc15284e1030b 0x21442ea85af10be 0x1a9435387030dee 0x1d0422a847b0d46))) (q (q (w 0x1e942c089eb050e 0x147c0a487770f36 0x71c12041878a52 0xb1c0c3838c850f) (w 0x1e8c1fe87ad058a 0x7463d881d10f5e 0xa9427084df0309 0x16cc2d7885f054e)) (q (w 0x16042ea84850ba2 0x1a9437b86a30e06 0x17420c2c6a710a2 0x1e820c3c581030e) (w 0x17bc238879f05fe 0x28143d5879d0a9e 0x175428e851f070e 0x134c2bf855f0ac6)))) (q (q (q (w 0x1e6c2cf85c10b7e 0x1bdc35486010eee 0x8640a4847b0d4a 0xbfc0c387ae85ff) (w 0x1bdc3ac82b30f2e 0xb140a4847b0d4a 0x1e8c0e882c70f5a 0x100c3cf41878f62)) (q (w 0x5dc2f7872d08e2 0x1eac3ce870d0a9e 0x147c1c38395140a 0x1bdc2af85630baa) (w 0xbfe35486a50c02 0x3940dc85530159 0x1e7c13c827708e2 0x1cb421384030492))) (q (q (w 0x1e743868177046e 0x11f41c08387072a 0x134c0e5857f05fe 0x1e5c2cf85c10b7e) (w 0x8640a487590566 0x125415285d4815b 0x158c2b084e10b56 0x1aa435286010dee)) (q (w 0x1d04386839508fa 0x104c396897502ee 0x2b43d78409081e 0x1e6c3d282c50432) (w 0x1eb40c381490eee 0x1ec43d181d1058e 0x61e2cf85c0815b 0x1e8c3d889e70159))))))))) (q (q (q (q (q (q (q (q (w 0x7460ec829c815b 0xa7a17fc41f07f1 0x1354369438d83b6 0x11243dd43918d52) (w 0xf3620187b8876b 0x1df2204c5810f91 0x103e3e0800f001a 0x25f220fc5810aed)) (q (w 0x2420744518896 0x118e0378214881f 0xa7224ac2350425 0x146a26fc5c903b6) (w 0x8a410945679246 0x175e039837e8b13 0x6ee49a81bb042d 0xb22318c5c70bc1))) (q (q (w 0xd641a046518292 0x23c232dc51b0a26 0x103a358c5e9046a 0x8ec165440f8f82) (w 0x100c49787c88da7 0x2bc14c47918826 0x25dc3dd40af853a 0x254634a8329022e)) (q (w 0x1a8c1dac3b508f9 0x94108495192a2 0x86410e87970426 0x1a8c34489f89307) (w 0x1f1c1c5870e9377 0x27ae381857c93cf 0x16fa502c1650e79 0x15da4d2c5c1134a)))) (q (q (q (w 0x282e25d8a078dba 0x15e2506c51d0ac1 0x2ac0c64a0f8dba 0x240e481837c9423) (w 0x9ea509c54b0425 0x62410b4a158366 0x12c0dd4a178316 0x155c1be837b05fa)) (q (w 0x286e17e84d09433 0x120620d86ab0901 0x177c2ee835f08cd 0x287e2a784e8943b) (w 0x134c2bf88d50abd 0x209a46ac5c10b7e 0xb5c1234a2191d6 0x274c4104247859a))) (q (q (w 0x682166c4a90956 0xcec1bd42d7867a 0x288e11c82c48677 0x12ec28486c30d69) (w 0xfdc0138946944b 0xe042b0402787f6 0x14b6478852c928f 0xc22478c1a312ad)) (q (w 0x14448749578636 0x2dc0984a27809e 0x17141d04a29823a 0x28b624d85789457) (w 0x28be28983590a35 0x1a603280690e11 0x1a43b080610e25 0x1a61c5856280c3))))) (q (q (q (q (w 0x1d6a4f1c38713c5 0x1c42158c2b50562 0x28c63ea875d02b6 0x14be2a2852f0a25) (w 0x772519c38706d5 0x268421f41dd8aa2 0x17e432149a18896 0x110c31845f9834e)) (q (w 0x8ac11280088c87 0x8ac11286d4946b 0x28e63b5800e946f 0x28ee00680090f0d) (w 0x1ab621f86ad06d5 0x240c581890421 0x1dac0064a3d801a 0x1dac0044a3f8caa))) (q (q (w 0xacc51cca39147e 0x10044be440f881e 0x844020845c947f 0xcbc4d0445d8426) (w 0x261e15889869343 0x1172128c251052d 0x3c51e4a41815e 0x2906520829c947b)) (q (w 0x28f63b58a3d03a6 0xaae3d982af0555 0xcbc20d867b06d5 0xf6c2c947b38716) (w 0x29162f08a438bba 0x244c4274a478eea 0x213e3b985c911c2 0x1e36197878d1281)))) (q (q (q (w 0x16c2524c9230a25 0x23844898917922e 0x1e02525c773048a 0x7640048a4d801e) (w 0x2622527c7d903a6 0x345264a5185d6 0x1172526c7d90012 0x842529c54b0452)) (q (w 0xd744854a558a96 0x1f4a52bc5710aea 0x1f4a52cc7df0f66 0xea421f4a5b865e) (w 0xedc5054a5d8af2 0x27642d94a0b85d6 0x297e152888893b3 0x22fa530c4010fa1))) (q (q (w 0xc1245fc389065e 0xca41ee4a638ad6 0xf7628985170932 0x29963ed82eb0fa1) (w 0x14cc2e28a4311fd 0x290e42484b691ff 0x28fa533c6cd0936 0x24ec2c94a3f876e)) (q (w 0x29a622588be9277 0x133c266854d0341 0xc1c16d83bc94d7 0x24ec2ca4a6d87f2) (w 0xe241ca87f48b2b 0x112422587529277 0x26fe4df85628ea7 0x161a013c303004d)))))) (q (q (q (q (q (w 0x24345364303843a 0x104c1c488c094db 0x26861c389a09183 0x9f2280c5010d35) (w 0x11fa537c5a50362 0x172432d4a718712 0x15342674a738aa2 0x1d2422a881294eb)) (q (w 0x1b7c2bd47498ea6 0x178c4b147538d32 0x258e2e481e09027 0x193a4ffc40713fd) (w 0x196175838b00ca 0x1f0a327c68d13f1 0x140421f468d8936 0x29e61db845094ef))) (q (q (w 0x1b5c1b6830d0ac5 0x23c3068611117a 0x14fa306c38b0062 0x93414b4a7b86be) (w 0x80c112822b001e 0x5960b28a6894fb 0x29a63be82b30ca9 0x21aa539c1db14e5)) (q (w 0x76c28d486b8aa2 0xcbc1c586c094ff 0x2a0628e88b48d83 0x1ef2403c749100d) (w 0x1dc2541c7670566 0x1dba3e3c7c70566 0x29ec2ef4a819502 0xb1c1554a7b8bba)))) (q (q (q (w 0x1d842378990950b 0x1d9a543c3810716 0x161a544c76308da 0x39a545c41302d6) (w 0x118a4c6c3f7131a 0x7640c58a390356 0x1b40c441ab83a6 0x6ac109821100de)) (q (w 0x118e22787648357 0x2a0620d8a810ac1 0x2a3601180290429 0x9ec13b8a110bda) (w 0x8a451c4a8f8bd6 0x22342334a91845e 0x2a4e1ed844d06b6 0x65c0cd85c91479))) (q (q (w 0x26d251ec1f70aa2 0x2a562de85bf0646 0xf5c16d89b50b81 0xc4254bca950b2e) (w 0x7ac0e082550696 0x157c2e985d10aba 0xc4622487648383 0xd2e3b1840110b9)) (q (w 0x9744b6820104ed 0xae415588db1522 0xa6a42ec5eb0bce 0x9744b68a99808e) (w 0x7dc1084a9b8bce 0x11f254ec5ed03e6 0x8643284a9f870e 0x18044408561153e))))) (q (q (q (q (w 0x19461c386fd0dfe 0xbfa550c4d50abd 0x14ac2f042ff88da 0x177454985e08a57) (w 0x2a8e1db87629527 0x2a962e3858d0bb9 0x1d8a553c3a50921 0x22dc4c34aa987e6)) (q (w 0xcbc3b24aab8492 0x2abe470876c955b 0x2842558c32f087d 0x9dc13d807300ea) (w 0x2ace2f285e3042a 0x4562e881150de9 0x2626470851f1311 0xdca503ca070969))) (q (q (w 0x101c2a04373911a 0x17bc2aa89868a83 0xddc2f68378956b 0x10042e0877286ef) (w 0xfc02b437987fa 0xc7404c809702e6 0x72c51c405785b2 0x154c27c4099846e)) (q (w 0x23e43d1431d8a92 0x1ebc203879e8a93 0x1e5c396859f0b4a 0x1004203873491f3) (w 0x1cec201881c956f 0x104c399473b956e 0x15b450947fd8ffa 0x1102509c32109f2)))) (q (q (q (w 0x1ff44024ab7876e 0x22c443e473b8e76 0x22c62aa88d28ffb 0x3a2469c0e30ca9) (w 0xc6c4c94ab98362 0x1ae425b499387e6 0x101425b4abb8dc2 0x2af611282c4880b)) (q (w 0x8c43848395137d 0x22dc16287710432 0x2afe0218210937f 0xdea560c3d30779) (w 0x29843f04ac38736 0x1d8a530c59f0b4a 0x167c2d287730802 0x1cf41ca8892958b))) (q (q (w 0x5240bb81710e12 0x28660398a189127 0x28e255fcabf0429 0x14b2563c23d0472) (w 0x170452b85bd07ae 0x27e446584b68a5b 0x9e413b80c70346 0x2b261fe85e309a6)) (q (w 0xaac56485c911c1 0x27e44f6857c9593 0x72410a49ed876e 0x284c1be4acb8396) (w 0xd0c4224acd92ae 0xacc3b74acf85b2 0xfcc18d85c095a3 0xbac4b94ad38b3a))))))) (q (q (q (q (q (q (w 0xff42e0873a95ab 0x12ec46583ea95af 0x2842465c49b076e 0x2b6614d829d03b2) (w 0x564384816f0ecd 0x5be26a87c282b3 0x234256dc57f04c1 0x12a449848d18952)) (q (w 0x127e254849e9263 0x257217ac1f705e9 0x12ac4da495d8162 0x274e2d089d2936b) (w 0x24023abc5c90ead 0x154445a49018b8e 0x252e238894a916b 0x1b4a518c1591461))) (q (q (w 0x11c44e646d382ee 0x1a862e486a0939b 0x16fa36ac00f0da9 0x17142954add8b3e) (w 0x286e2a98a1a8a57 0x19a2537c0e514dd 0x11c44a946698952 0xb5623882d492a7)) (q (w 0x23fa409c5e71025 0x108456948ff8336 0x6ee2ab81ba95a7 0x1b2a50cc0051431) (w 0x60c2fc46cb8b92 0x2a564758a948bf3 0x10ca013c023004d 0x129426e44338b4a)))) (q (q (q (w 0x26a62d189a889bb 0x1f2566c5571599 0x3b203dc07b000a 0x273203ec0eb000e) (w 0x168450d40eb8b42 0xb5621082d481db 0x9a4e6c4711431 0x76c4d440278b4a)) (q (w 0x286649a8acc9353 0x248a0f9c1f30a7d 0x7dc16244c38986 0x17c176836c9437) (w 0x8c411989e680bf 0x279e440847a85db 0x28fa485c2d91215 0x12b44e24acd8892))) (q (q (w 0x12b42b842df85be 0x242c27d44ab8956 0x242e37b894089f7 0x27162cf81b31529) (w 0x13f256fc59f04f6 0x1d9227ec4c90ad6 0xe1c56a456b9546 0x1d9c0bd870895c3)) (q (w 0xa3a571c3870716 0x20f2147c6090cae 0x4d232bc83109aa 0x242572c1070106) (w 0x18ec0c04091944e 0xd3e1a784e48303 0x106c36786f70909 0x18ee513813489cb))))) (q (q (q (q (w 0x1faa441c44b1105 0x19523f5c7190716 0x1d92573c07500e6 0x1d44904ae993f2) (w 0x13543b949218aae 0x2bb63448ae895d7 0x167c2de825d04f1 0x28562d18a1495df)) (q (w 0x134c26a85bd0ee5 0x2ba6574876295e3 0x28bc2a14af3883a 0x3c50b45438a26) (w 0x8941158a35001a 0x34007865c942f 0x28be1158225146a 0x24006800f0cc5))) (q (q (w 0x298c2684af5904e 0x2bde28f858694c7 0x142257cc32f0881 0x76c5204afb865e) (w 0x22fc3844afd8b92 0xbcc45fc06d0ec2 0x1c0954aff80b6 0x2c0e054812a9603)) (q (w 0x1e4e0a3832f0f25 0x177a582c11b0f8a 0x2b344434b078b8e 0x2c2e11e82c49613) (w 0x167c4758aab0daa 0x2c3645b89871446 0x109a2dbc5b7030d 0xa6a563cac7056a)))) (q (q (q (w 0x2c054829712c6 0x6841f684e892c7 0x258c07483ef098e 0x6e42a382c7021a) (w 0xcdc0c382c5047a 0x2c3413c82770052 0x22dc4c3859f1446 0x2c3e15a8654961b)) (q (w 0x172447481df1352 0x1b9414d49a9930e 0x5f2372c19b11d2 0x3144c283db027a) (w 0x2fc0be425f84be 0xb9446040bf930a 0xef41e084330f46 0x97c13080bf0182))) (q (q (w 0x1c343d7879d00c6 0x5244c382b50e5a 0x10341468888817f 0x134c2d785b104bf) (w 0x148c1c083850ade 0x141c1b5851d0a4a 0x193436188510d06 0xcbc0ff86490c96)) (q (w 0x1dcc3b280611226 0x1dd4394876f0e12 0x1d543b487590ec2 0xfc4a580bf0ebe) (w 0x73c426804b008e 0x125c2a381a304a6 0x66c4b180e90342 0x9dc13c80290372)))))) (q (q (q (q (q (w 0x97a05fc199130e 0x17442d785b103d2 0x214437a84d303fe 0x1a541c184c70c06) (w 0xb94185869f0d32 0x113c53b843f0d5a 0x1cf40308913065e 0x1dbc38487730eca)) (q (w 0x1d643b087750e52 0x6843af87550ed2 0x304062826083ff 0x5f40ff82b5130a) (w 0x10402481291296 0x94c05f8297022e 0x6640dc85470346 0xa40cd896301d2))) (q (q (w 0x2fe4c3827904ee 0x2fa062cb0f0ef1 0x26a437285e70b8e 0x8641638b0d01d2) (w 0x6640dc82c5047e 0x258c13b8029018a 0x66c555898704f2 0x46c51f40bf916e)) (q (w 0x1e843a087a30f3e 0x18120ffc2b50f5e 0x1d9c3b183b70802 0x201c0ff87730eca) (w 0x4241308a9b114a 0x2fc4e180e102e2 0xa40dc8547018a 0x9e413b80c712c6)))) (q (q (q (w 0x2aac0cd8199161a 0x22dc4c382c70292 0x2a40dc8274817f 0x2b343b14007800e) (w 0x1dd43b987650ece 0x1e7c56687b08213 0xad43d787a10f46 0xf0409b852b0212)) (q (w 0x45c02380070256 0x1694474829b0dca 0x52405f85e30b46 0x261c0cc8aab058e) (w 0x225205fcb0d116e 0x8f456341ff81c2 0x2fe05f88b70472 0x291211cc2b51471))) (q (q (w 0x8e4213423d8b8e 0x2fe05f82c48473 0x152211fc3b70aed 0x1ec212fc8f91386) (w 0x1d9a185c775056a 0x101c20087291386 0x14dc2ca89c68707 0xcbc03186ac870b)) (q (w 0x105434344278716 0x174a20ac5b30b62 0x101628f849b080a 0xdb2219c6f90f41) (w 0x148e20d84978cf6 0x14de41385811051 0x3c3318581110d 0x151e29b8009001a))))) (q (q (q (q (w 0x24006800f031d 0x92436a418f8952 0x165600781888adf 0xf4c2cb4603801a) (w 0x192e2c0883a8c93 0x193608d838b0f25 0x1c02343c78b0f65 0x1444a081330c46)) (q (w 0x80416246f9854e 0xb12460c8e9110f 0x2b443e248f98456 0x1dd44ff87729353) (w 0x271e15987650e52 0x13542bc89090abd 0x79431b49ff8936 0x13840c1803b0c6f))) (q (q (w 0x25c428285d3094a 0x180436386f50abe 0x16042bc86e10e06 0x196415444a58a3e) (w 0xacc3a142a98c5e 0xc4423e46598e7a 0xe542b086d71102 0x2fc3e381490e12)) (q (w 0xaac0ba8a8302e6 0x22041da4a77950a 0x1c3c1ca85610dae 0x5d45418a770566) (w 0x14a4153865902e6 0x1f1c542814903d6 0xed20f5c2ab017e 0xed61ca8a850292)))) (q (q (q (w 0x174411082570551 0x22d212bc51f0836 0x29a44a88983141a 0x154435080af053a) (w 0x112412b87c503b6 0x1dec0a489870f76 0x1aa430083950f7e 0x1c3c1da86a50dee)) (q (w 0x2a140ba8a8302e6 0x2fc3e381eb0cb2 0x95a154c2ab0572 0x17243e287bb0892) (w 0xaa41ca87bf0ef6 0x1aa435286010dee 0x1f1c15c870f076a 0x2a0c0b981eb017e))) (q (q (w 0x2a14155865902ea 0x1d94194843e8553 0xa7410c81171502 0x17240ed855115fa) (w 0x180437b82570ede 0x1a8c35486a50d2a 0x52415c898708fa 0xe543b4875503d6)) (q (w 0x5cc15482b30e12 0x2a1432c81751506 0xc4415580bf0f8e 0x5d454182a90566) (w 0x95e54282ab0cb2 0xaa63b282b30f75 0xed603a886906fd 0x1d841eec38b07b9)))))))) (q (q (q (q (q (q (q (w 0xf743db45298e12 0xf7629482b30e1e 0x95c294c44f0551 0x2fc1ee87c690d3) (w 0xf764c385510556 0x102620482b31225 0x1d82176c2ed0f6d 0x261c17682b315c6)) (q (w 0xaac05f87c7150a 0x10262e5840885db 0xaac12688f9081d 0x2940954951930e) (w 0xa6414d826103b2 0x1d541d88762814b 0x157c08d811f0626 0x1b3421f843b0ac2))) (q (q (w 0x141c36488fd0d3a 0x26a400983451316 0x7640ed818b0686 0x2fc3e38987039e) (w 0x260e15483290556 0xa74506c0490255 0x86405289511306 0x95c096840f058a)) (q (w 0x173c2bf84a710d2 0x129e155898711f2 0x173e14e80af1419 0x129c204495183a6) (w 0x261c12b812d12a2 0x141c36386fd0ba2 0x73c0ed89a90a3e 0x2fc3e389870b9e)))) (q (q (q (w 0xaac4348257025a 0x262c3b144a78652 0x174408d88c90812 0x1a7437a843f0876) (w 0x141c1a186c911fa 0x95c4c381cf03b2 0x147c154832910d2 0x1f1c25385c91352)) (q (w 0x15aa4a8c2ab017e 0x260e21f843b0236 0x1d6c3b180d313f1 0x33c4fc4a0d8e52) (w 0x2834159872f0f72 0xaa44c18699112e 0xecc14184149557 0x128c394875b0ee6))) (q (q (w 0x25c408d82d10306 0x214421f843b0a0e 0x1bd437d869511fa 0x2aac4c584090ba2) (w 0xd541ab849107fa 0x95c15281eb068a 0x179c194817910d2 0x17244d4851f0552)) (q (w 0x2fc3e38a85094e 0x10242e842d18556 0x1a541fe86f50b7e 0x9741b889831556) (w 0x39c1288297033e 0xd0c002800b0092 0x147c4a882d1067e 0x178c2e489a90552))))) (q (q (q (q (w 0x2fc3e38329094e 0xaac0bc886904ae 0x251c1bd40e7950a 0x94617980730432) (w 0xb463db82b30ec1 0xcfe15989c70ec5 0x1cbc3e483d10f71 0xd0e154833f0eb6)) (q (w 0x51c146805d121d 0xcb419980c7082a 0xeec21f83b30cd6 0x1f043db87c9075e) (w 0x1dec3df870f0e5e 0xda408d83a70f6a 0x1a54380862d0566 0x174437d88510dea))) (q (q (w 0xcb41a9428d8a3e 0x103420a838f00a6 0x1d6c3b982830b66 0x1d543b487290e12) (w 0x5ec05f87c70ebe 0xd4e54282ab02f2 0xb943e1849b134d 0x1f241cb83751116)) (q (w 0xacc1d3828d0f6e 0x2124428834306a6 0x1bd437e86fb0d2a 0x5242e584090ba2) (w 0x21a412b82a503d6 0x179c073817902f6 0x147c15485e50bc6 0x1f1c54285c91352)))) (q (q (q (w 0x103a146c2ab017e 0x269414b858f03a6 0xfdc0758a110152 0xda41d78953131a) (w 0x15fc2e886f50d2a 0x39c0bc85cb1336 0x147c2f285e30bce 0xb5420e898711f2)) (q (w 0xacc387842705a2 0xaa412b811b02f6 0x21a454285c91352 0xa3415580bf0f8e) (w 0x1cc4a581ba8687 0x261c1a1800503b2 0x1c3c21382d101ce 0x95c08d817b0566))) (q (q (w 0x2a142e489a90552 0xaac05f87c710d2 0x225c33981468687 0x10f434f86990c5a) (w 0xd0c3dc80cf076e 0x1c3c397842705a2 0x1f1c0a482b30236 0x5ec4348257017e)) (q (w 0x179c07382ab02f2 0x2a142e489a90bca 0x26cc2dd43438552 0x454347857f0c02) (w 0xb941c0848f07d6 0xb1208ac37f06f6 0x230c21e811714fa 0xd5606983eb0d16)))))) (q (q (q (q (q (w 0x2af42df858f081d 0xb941ba848f0736 0x34c08a8ae706aa 0x179c07388691192) (w 0x147c15485e50bc6 0x2fc3e385c91352 0x1dac4c3828d11f2 0xaac54281790e52)) (q (w 0x2a0208ac3430eb6 0x17941a183810f16 0xaac05f87c701ce 0xf6c4d24355930e) (w 0x18041aa888b133a 0x172c2bf85d10dfa 0x147c2f180e710d2 0x2fc3e385c91352))) (q (q (w 0x1d8c16a841d0556 0x1cfc1468343022a 0xd0c14681150ec6 0x18044d985c0822b) (w 0x260c555869b07fa 0xaac0bc80bf0f8e 0xd5615485e3150a 0x10744cd83ab0b81)) (q (w 0x1d841c5832f06aa 0xa341a18709022a 0x17244d482a90a3e 0x95c05f87c70bc6) (w 0xaac542817b10d2 0x157417682c4822b 0xaac05f87c709a6 0x174437e86010b82)))) (q (q (q (w 0x17bc2a889a90a3e 0x2fc3e3846d083a 0xaac4c3811510d2 0xacc387428d8afe) (w 0x1f1c5428ae30716 0x26a21a1c2ab017e 0xd5628e851f116a 0x28dc244896d0b7d)) (q (w 0x12b44688a410bde 0x22d414c80af0a36 0x13e21b8c1db0aa2 0x16f4244842b156a) (w 0x23e405f8a850b7e 0x28321d5c2ab130e 0x5e41fe82a9074e 0x24a1d3ca850556))) (q (q (w 0xf463b1876d11c2 0x24bc3e1849b0125 0x170c26983d10566 0x15fc1d5859b074e) (w 0x1a5442486f70ba2 0x158436686cf0d12 0x21a412b82c50432 0x26a405f87c706aa)) (q (w 0x261c073811506e2 0xaac542817b0686 0x103c0e989328127 0x107414685be874f) (w 0x24e16880930b3a 0x2782146c3a7130d 0x265a1d3c4f90642 0x2b0a1d5c46f091e))))) (q (q (q (q (w 0x170c4b6858f0406 0x67c16283a70756 0x17bc2ce859b051a 0x23e4049855708de) (w 0xaac05f8a85130e 0xed2049c11501ce 0x169a1d3c5e90bd6 0xacc3e143ab8126)) (q (w 0x14141a9849b076b 0x29a405781cf0552 0x9442b08219074e 0x1bec47e860110a2) (w 0x17444d486f50dfa 0xeac24f84090d96 0x7ac2e58381072e 0x4544348257054a))) (q (q (w 0x2fc3e380e706aa 0x17ac04989870556 0xed43b643978bd2 0xeae10182c4874f) (w 0xdec0398a69015e 0x39c08a83971322 0x17a42f589870556 0xd4c4b78368872f)) (q (w 0x7ac2e582a9067e 0x2a140bc8257054a 0x214437a86950dfa 0x24c20485d10df6) (w 0x2fc3e380e706aa 0x7ae43489870556 0x17a42f5807513c9 0x76c0f589a886a7)))) (q (q (q (w 0x9441a98a69015e 0x10242e886fd0c02 0x45443483970b42 0x2fc3e380e706aa) (w 0x17ac04989870556 0x1e2c2b041eb8bd2 0xd4e2e886fd0c02 0x1f1c073835510d2)) (q (w 0xb441a18987017e 0xaac542817b03d6 0x22ea0f5c0930812 0x24c20443978aae) (w 0xe5c168834306a6 0x39c08a835503d6 0x1f1c542898702f6 0x24e43482ab017e))) (q (q (w 0x76c073c5511481 0xb1415541158b92 0x224c1ca887083d7 0x864118817d0e12) (w 0x1f1c542898703d6 0x95c09682ab017e 0x275a1a9c0931506 0x8c43878355872a)) (q (w 0xd4c15982c50432 0x2fc3e380931506 0x261c1558a850292 0x173c45a409390d2) (w 0x147c4d485c903b6 0x95c09680930a3a 0xaac05f87c7130e 0x95e0da89228127))))))) (q (q (q (q (q (w 0x2bc5348075042e 0x22d419e8353930e 0x172428e81db0a26 0x1f1c28f89a90aa2) (w 0xed64c382ab017e 0xf742e686ad0551 0x248c0da821700b6 0x12411882ed14d2)) (q (w 0xa745208245022e 0xed41688299015e 0x154445a85130652 0x147c4d485c903b6) (w 0x2fc3e389870a3a 0x226446a41b58556 0x146c1b888d11506 0x17240498a850292))) (q (q (w 0x1b5c44089870aa2 0x2fc3e381b50ac2 0x95c0c443718556 0x16c10b85430092) (w 0x22f41b8832906d6 0x23dc2b084090d9a 0x172c10c822505da 0x24c15580bf0f8e)) (q (w 0xb444c38551036a 0x95e2e4829d015e 0xd0e1a1817b1505 0x1f1c542836b1466) (w 0xd0a1b8c2ab017e 0x2fc3e38a85070e 0x39c4c343438556 0xdda073c2570b92)))) (q (q (q (w 0x248c10b88fb098a 0xd4c19e80730cd2 0x17241128543053a 0xaac05f89870aa2) (w 0x17242a880e71482 0x26a2073c9870b96 0x191433742578936 0x10f40f383c7034e)) (q (w 0xec16781330262 0x1e4446a87c883cf 0x1cbc2c3841307fa 0x29dc54182b30e1e) (w 0x1f1c0a4817102ea 0x8640da8093017e 0xaac54289870462 0x274c26c83a6859f))) (q (q (w 0x1be43dc866f0bfa 0xda408d83b70766 0x2a140a481a10552 0xacc3df877b0f6a) (w 0x26a44a086f50d2a 0xaac05f87c70126 0x157c189838f09a6 0x250437e86010ac2)) (q (w 0x86407389a90126 0x8ac112840f04a6 0xb3c32c82310e1e 0x2fc3e381b503d6) (w 0x14a415982ab130e 0xed60f582cf0cb2 0xb3c1e3c5290cb1 0xb453443dd83d6))))) (q (q (q (q (w 0x25ec204c21706fa 0x155c057829d15ce 0x2b9c204440d930e 0xe9a204c9870aae) (w 0x222c282841591c2 0x232419481e70ec6 0x524158843d087e 0xaa43b489a9150a)) (q (w 0x16f44e6833e83cf 0xa5c126825d0812 0x10342f181e7022e 0x134c541817908de) (w 0xe041898395071e 0x23f430085610abe 0x1bd437e86230d2a 0x1c241ee89410e02))) (q (q (w 0xb3c32c83b50eb6 0x8c4112822b081e 0x261c2e581eb0432 0xaac05f87c7150a) (w 0x39c4d481b50126 0x540f185f883d7 0xdc41b385070ac2 0x47445e88fd0c02)) (q (w 0x1e3437a86fd023e 0x1f1c158844f1282 0x6d404982ab017e 0x7ac168832f0686) (w 0x250208fc0e71352 0x5d454184490ca2 0x2a14154811f0cb2 0x24c15580bf0f8e)))) (q (q (w 0xb4407389a9036a 0x2e451340e783d6 0x47e0998131016e 0x78e09280030c3d) (w 0x21ea0f5c75f01cd 0x1ed4073424d8aaa 0xf32073c1eb0566 0x5dc1bd872f08e2)) (q (w 0xe542ab870f00e2 0x11ec19482d10702 0x22042838a9f08fa 0x250437a86ff11fa) (w 0x2fc3e38a850292 0x73c0da80930556 0x261c07381db1352 0x3d7))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(3,69519986937908557700620435),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,125730867955240634914242567),(19,67103316034432798030946439),(27,16617053857906804222867419894030376966),(43,4219238909606520932819894937985166),(47,12322816898391328563207),(48,113259361722383),(50,279805581965369832402776670225),(51,1013422079767593006),(52,13577312602188029493265),(61,113261375783055),(62,117659959230615),(72,203543699298603833271004418297796624095009789439967238),(73,12214837309),(76,8597052032044659515422),(82,9224471014681603334300),(83,116560246309013),(86,9298240000218438680622),(87,16778608787),(95,1974465),(98,95667310641286),(115,12215206013),(117,1040450275608510671),(118,1040455773166624934),(132,76171477229706164366983194),(138,15772025007),(143,25942769225118331704186684376394212782683042488326),(172,123154966519841),(175,3122240455364105195389349438561857214248787978),(178,32342344752912628822712334),(183,8486321995566612815926),(192,14462490573459618586630),(194,58654720914825514701912814031623962653),(195,136904768684215),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124806650757288),(200,14905419600110310195234),(201,95117554827398),(202,99515601338502),(208,1917155),(211,1342097980676988938),(213,71937727887666722817318942),(218,12214837357),(220,1035923583082487942),(221,69520872399639044158505094),(224,34714767393885933500583382057903757640672481845282),(232,137450698784907),(238,1058442130840731787),(240,1053937981860438154),(241,222849155601905810708910653446),(243,2219312477056127043977733739789805533528155010401965416474),(245,819723858168479798),(247,130870204740245898366631948),(249,1080994218401956011),(255,118209782366361),(269,203421664575586),(284,98967724851368),(286,139104865845428),(287,1666395640378908759),(291,247614002861602096447494873094),(294,1126026915335561391),(296,7464516060705535407505216732274796),(299,128655075106915),(300,130870499888155476302905364),(303,614092918550899998101013446702),(323,8855234388183685062800),(326,137451168759976),(327,2028399433919380983149711151349784),(340,1491034),(341,1573046),(344,1490991),(347,34156139369251542462447686),(358,1108011416844623974),(359,100067437682813),(360,13825917006),(361,136355885244595),(362,136903627759817),(363,124808462950539),(367,9224444022774076031182),(371,8458680984928513353349666960007250),(374,113261912924241),(377,113811266068619),(378,130307833077937),(379,71939277558301698439864459),(381,1040453574210543817),(383,9076811512392046551190),(385,34156139337730740969537553),(389,16912859260),(392,68725987057694),(395,9076870067984033980582),(398,1076488417939357864),(410,12175256455500821782538),(411,9187564044322335940742),(413,71939277558301698640953483),(417,12214476879),(419,1630361895557636173),(421,529874911100267618438054412318),(423,2434149150677748454006948261855266),(425,75566645398524336247488650),(426,34156139337732940059901969),(436,12765709898993713274909),(441,76473782584183816717959368),(443,936862535504150670),(444,9076842972710936698910),(449,6420192083717357494302),(450,9335178537559492296877),(454,1126029111405699226),(456,13023946313723175108656),(459,1126035161874030767),(461,1026944424327389391),(462,1085492868750647503),(464,1126035162545266895),(466,1085492869623087313),(467,15436529766),(468,3039579),(469,106114617532559),(472,2028466291749516060052333485178886),(476,136905574121703),(480,123706736386205),(483,100066028134493),(488,108207494967681376225714206),(490,12802184519386679918606),(494,12214837341),(514,309520072839559995970852192294),(519,100067639132328),(522,1053968768856514590),(523,20771357877295865858465194881132445710),(524,138554908549300),(525,13577366650333239574576),(527,1666400589724794962),(532,1121521666105114777),(536,1117015867454570701),(537,430840917067679197122745573401),(550,1139536064882999453),(552,29319808829438021958082586),(557,1878051077896093722),(558,8781442908838840983698),(561,68725718106141),(564,138553499295900),(565,12987016787981636993041),(576,2535581007247682056356713288040480),(578,14020088512500718198876),(585,9076798002144061587654),(586,8892402596457995182222),(587,1661872248266997774),(590,1107986124989735047),(592,549710062648836114465542234251),(594,2535600816102068313746334168776750),(597,132507124932784),(609,16577749159),(613,8781690634857772007529),(622,2454431560583041301546289728946210),(623,15772016794),(626,37783396483988587360682032),(628,135255904051422),(635,1117024664621465768),(636,1080992019110232232),(637,623996741945458426917663637672),(638,614092617278964055144869986470),(640,1562792506373488654),(652,37783211944479808718897181),(657,309519165923712745178407501838),(659,1715924790516842528),(660,100063947497501),(661,139104396075228),(662,41875732796355505153162021678630699180),(663,9224457533572756381866),(667,138555109974133),(670,1135039063399415980),(671,1080994218401956012),(672,4464634531228745654297),(673,623997346519066714172260974762),(675,9298276004824792498293),(676,9150593984535890436142),(690,137449289474195),(691,9224444022774142943402),(693,14361976862),(695,1026921332368310440),(707,34156139337730741036646417),(708,8892402596458196713614),(713,136355885252788),(714,68915413320611904489603206),(715,138554908508340),(716,1044962120432017583),(731,9298280544712330240180),(743,137452577964188),(747,71939277553795349765021835),(749,32644945196747556865630287),(760,14351864145614343323654),(761,589328980125787104889837568134),(762,14499438098204019736582),(763,127242025229758921382625287),(764,19948973322278186973741062),(765,15089733908562725388294),(766,15089887040847405711394),(767,188574029463602),(768,3481969),(769,8412526040113757872262),(770,29319845722928921511723030),(771,14315123789751604543522),(772,14499591230488700059682),(774,279798327856874156190974746638),(775,3481873),(776,3514641),(777,3547409),(780,3514649),(781,3547417),(784,3514653),(785,3547421),(786,240188175866838093827227697166),(790,3547423),(791,14647165183078376472610),(792,16980476124),(793,1783460640435060766),(794,1765446241925578782),(795,247606445894493750965576155146),(796,1071970522513064075),(797,212523165492169373320940722182550256189169956884193286),(798,3219755),(799,14647165200672710262850),(801,16980475997),(803,14942313105852063088706),(804,138554908500148),(805,1135039055613829232),(806,18777515883618492049109484290443452430),(807,29319845736440270485192726),(809,1801469541252227090),(810,80273610948638),(811,9298276032309361516649),(812,12215091228),(813,75566645434563580237529226),(814,1035908187906162790),(815,1080944184179867760),(816,702641815480746012),(817,1116972981198831736),(818,1053922586415644778),(819,2028448957264014187361744988487686),(820,9224444023323697045643),(822,8377224492869897492543355642118231),(823,15052993570294320398402),(824,1008927826257715356),(826,2028463814962558657141726528421898),(828,188574029594706),(829,3023183),(832,3481935),(833,3514703),(835,477882638265465839124339630094),(836,3383639),(838,1035927977034801206),(840,3514711),(842,3383643),(843,137450363265163),(846,3514715),(848,15771869323),(853,3023201),(854,27808651518889292021841934),(856,9113777059233216716945),(857,3023207),(859,3449191),(860,3481959),(863,12618036867212637823055),(864,279807093823638639888784769041),(865,3416427),(867,3481963),(873,106114214731921),(874,1026919683100868776),(877,9224448526923861672106),(878,3039591),(879,3449203),(882,9224425979785042608302),(885,1715922041670615066),(886,94018714427538),(888,1125997774854389906),(889,1125997773847675018),(891,3416445),(892,2535581007247497377216003957800977),(897,3383667),(901,1126035162276806863),(917,684627416971264024),(925,1117015867252736089),(932,138548934877277),(937,190773052719154),(939,15772000410),(956,783706608773414958),(958,819735405792378934),(960,864771402066083904),(961,927821796849270862),(962,963869287847886934),(963,80273610948698),(964,1008886590141939808),(965,1581105),(969,2170443156859309796560849382588430),(970,1135006073687965820),(972,37783396483988588098945098),(985,309519165923762284772831928334),(995,16107618416),(1013,8265069165717538734161),(1021,932354531118497878),(1022,6752183951195412414550),(1023,122607291908235),(1024,1112455085839638614),(1027,138553498763357),(1033,1130521717258764434),(1055,104576695564619044209549341),(1056,589328375662890811123247399054),(1057,8781650092016033448017),(1058,8781650092016033931406),(1059,2089306092920087586909012038434833),(1060,3383655),(1061,16643981377),(1062,783720353071489158),(1063,623997649045065968079662792734),(1064,3449209),(1065,3088753),(1066,1697919188905623600),(1067,1126036811812757726),(1068,13577312604388730871887),(1069,3088737),(1070,9039990086235301879838),(1071,13872496542763753201752),(1072,36574286196931022469922886),(1073,1914086473058533414),(1074,5030646720749273539747878333382854),(1075,12987016787981905403921),(1077,129204361674894),(1078,299616552525258935523852427281),(1079,1107986125392388231),(1081,8781650092566124806215),(1082,309521583996834513706021339174),(1083,74357719601440902302064815),(1084,37782916796574629366071325),(1086,963850593868234838),(1087,12322888955985366491143),(1088,3514721),(1089,29319808829433623911571482),(1090,3121499),(1091,106114617532583),(1092,2028448957264014187371642338213922),(1093,1040449725382910154),(1094,1139536065151606984),(1095,2170475350252355925755882562535503),(1096,1076465869292830766),(1097,871568124268244830591187165214),(1098,118209782366358),(1099,3449175),(1101,136905708437593),(1102,3088727),(1103,9150593984536427307062),(1104,2892119),(1105,9298028306845622304814),(1106,139104731644126),(1107,1126035162746593495),(1108,137451906941101),(1109,16778674315),(1110,16979935386),(1111,8264911540831501680686),(1112,1040432130981970062),(1113,1071985915743035558),(1114,129758144315567),(1115,16174817455),(1116,1121531563521843413),(1118,3383631),(1119,280421750105989841923995411066925250494478),(1120,9224241332200320393383),(1121,3416411),(1122,27808651554922487624187926),(1123,1121521666105204940),(1124,5839151134),(1125,32342566113845914135478294),(1126,15101075609),(1127,589326561757607511420547760262),(1129,7932924193449306013726),(1130,616568496471582128519611121712),(1131,7637740267719808303134),(1132,9298280544711256735924),(1133,1573038),(1134,13208413754460270542886),(1135,1616854395612954672),(1136,128649773473822),(1137,9187550532427431993513),(1138,614091106047893552814687125672),(1139,8781519474430888452238),(1140,137451235877034),(1141,16712122597),(1142,135252212367507),(1143,135252212392083),(1144,1107986123713830951),(1145,8855446076609705607312),(1146,4868367632043137972941084997845134),(1147,37783212016548399215509552),(1148,12953444521),(1150,3383659),(1151,139104865837229),(1152,139104932823221),(1153,589330189051575192122328989834),(1154,34156139382775536759210026),(1155,1711436585998450748),(1156,3039601),(1157,15385147569556775731260),(1158,14564352146),(1160,1693419986251063352),(1161,138555109056542),(1162,3416435),(1163,4464634540575668240434),(1164,227056936566834),(1165,3800470677032324710438),(1166,1053948427355119754),(1167,3121521),(1168,8191291231260732743815),(1169,1884387),(1170,14020088509751603503133),(1171,9224444022773874122891),(1172,9224444022773874024587),(1173,203426093613106),(1174,1103505068840812700),(1176,16577749175),(1177,137451168759978),(1178,932341341543014542),(1179,1107986124788383891),(1180,7932924206094562181166),(1181,1080977166776803345),(1182,1135020363916157006),(1183,1108003718115410067),(1184,14020088508102268911676),(1185,9224435007326000218176),(1186,1107986125593911465),(1188,609136020754357694537386868870),(1189,1040449725315760270),(1190,614091106047893552814687387848),(1191,128656552321179),(1194,1121521666642092236),(1195,1049465171377447046),(1196,9076897081334319480896),(1197,7160307158585511241781899315347536),(1198,14832787611),(1199,1121531561642434729),(1200,137451235877018),(1201,801736402727526547),(1202,16040411290),(1203,977398780709625990),(1204,13577312604388663763017),(1205,136904701575337),(1206,137455396626602),(1208,13356005721448725102666),(1209,29319698144468883111936022),(1210,12953297049),(1211,12765709902292852490266),(1212,589326561757607511420547948688),(1213,8781650092566124912779),(1214,29319845736440270149648410),(1215,12987052816778924392473),(1216,1035925232752582790),(1218,123709353738286),(1219,1491118),(1220,4746393366420414700048421076123678),(1223,8781650092016033906769),(1225,609136927743901839185151672526),(1226,9076798001593969221703),(1228,569519823360496332880223518854),(1229,1121531563521876183),(1231,9076834012796655354024),(1232,279806791223248854756226211866),(1233,1067476821644869837),(1234,623997044508981743849286828232),(1235,13208413754460270772294),(1236,15704965226),(1237,1139545961427353807),(1238,1661896989761962076),(1239,37783212016548400826384464),(1240,1139545961427427550),(1242,1080992019110232231),(1243,1711502556964552764),(1244,6420115518126182506542),(1245,1589820702147141654),(1246,36574286156395326617550880),(1247,58337127625259349757394974),(1248,240188175867049786649616834577),(1249,123706736386201),(1250,9187577558970112794791),(1252,1080992019110232241),(1253,136905708339317),(1255,123706736386193),(1256,1612380482799722594),(1257,1044962122311327951),(1258,135252212596871),(1260,36574286124867380446691360),(1261,7647057747138437357281254595821655),(1262,1612398074985767010),(1263,12953297041),(1265,34156139369260888915304480),(1267,1932097572630626336),(1268,5030646720749273539747878333522118),(1269,227055728476210),(1270,3615971714397513334806),(1271,203426093482034),(1272,1067478470241165512),(1273,1080994218402029740),(1274,1589832797848731696),(1275,34155991763778151360233489),(1276,1540281106246066198),(1277,1540281106246066246),(1278,13577348635934461657136),(1279,299616552525281459020553928752),(1280,1139547611432943797),(1281,1139548161054220461),(1282,702614870398582801),(1283,4280113056093288677446),(1284,15637946537),(1285,35062649239506227334602790),(1287,197370122616882),(1288,98416425255046),(1289,70428415436174596618125454),(1290,127005875363990),(1291,71939498851661743459262606),(1292,4726370957172189611122971573862534),(1293,15906381997),(1294,9335178535359328452764),(1295,135255702618319),(1296,16510656632),(1297,16174817453),(1298,32342566145363964701524006),(1299,16616688715103144019930474951534026758),(1300,703177750965524787600633831443),(1301,1139545961427378383),(1302,1666395640982986802),(1303,69521647212432485109850214),(1304,123158188392481),(1306,8412584591307564245127),(1307,68915892971992665942253714),(1308,98967590600734),(1309,8412526040113757700186),(1310,1067482316048539678),(1311,36573585126074031523758106),(1312,1126030760538923178),(1313,1860043827621675046),(1314,1139548161323139252),(1315,9224489059316816379934),(1316,9224444023324234530986),(1317,623996741834530193568877183006),(1318,864790096045736000),(1319,7084360468456138932288),(1320,279807093713012229090033926223),(1321,8892118868581959295122),(1322,1085464278964977830),(1323,76171219038350535755694252),(1324,4868253711634366309781395281682446),(1325,864749957629435968),(1326,35062464745043891602210842),(1327,170157800514327138535910292742315400511517),(1328,9113556364152797864000),(1329,609138438938087858917432672390),(1330,8486466149785069477952),(1331,1661887093351964710),(1333,1108013067185733798),(1334,4990042282019698238153872857251974),(1335,968374537145409671),(1336,12986944725439192760337),(1337,1058470171071864970),(1338,9076856557736384053414),(1340,29319808829440770737152026),(1341,9335178535360402374828),(1343,9224444022773874507951),(1345,15033876576),(1346,1491104),(1347,589327468230286987599257255953),(1348,122601989652510),(1349,36574175493945280184918033),(1350,1071953480082710663),(1351,8228072112375037477002),(1352,1085466478122491934),(1353,9335178530961550352584),(1354,9187586568372216447143),(1355,623997044508981743850091872423),(1356,137450900250763),(1357,134705141162123),(1358,1067475718978773158),(1359,12987016787981905813536),(1360,13577348635934797389872),(1361,117653851758622),(1362,139104932954293),(1363,72846193360510996046348500),(1364,74357129233561402806550558),(1366,58829174300702),(1367,128658296299550),(1368,12765628834750780792858),(1369,9261197870742187139238),(1371,1558295504688332826),(1372,64684283645935392755212434),(1373,1670892643272114214),(1374,12953444525),(1375,1071953480082833547),(1376,16443400338),(1378,1112489719784742942),(1380,5091461756166186329134164888707102),(1381,1071984816164249742),(1383,71939720343209862184943754),(1385,1121518367436062921),(1386,255044967790932805512935505942),(1387,9076843042538314203225),(1388,1125996124446056582),(1389,99517748904053),(1390,136905573990583),(1391,9187577558970112794774),(1392,279805582297415733729370046486),(1393,7121168354119737008158),(1394,3167086949730206889318536343312767618132377617),(1395,932341339932188702),(1396,1540348726210707478),(1397,1116954837042126878),(1398,1860035030454353942),(1399,1121523862846480534),(1400,9076897024703632039966),(1401,103372345069028720869883926),(1402,1116991675178483832),(1403,309519165923789311318398599185),(1404,12765628834200420999194),(1405,13355924648408021327914),(1406,130857655730351),(1407,29246565683041653602098444601454231582),(1408,85772309971079),(1409,85772310077578),(1410,318534537220799876854692193471059435110414),(1411,16980541660),(1412,41873643440738937462622829682213781530),(1413,16174817449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ac189c4490551 0xcfe0ba83c683d7 0xaac54281eb1506 0x19bc06585fa86cf) (w 0x13c05b80bb028e 0x188c09981310102 0xe4c4a087010c5a 0xcfc54240b7871e)) (q (w 0xcfe08d82a88197 0x1f1c0a48367016e 0x76c4d48093017e 0x1ed43ad898701ce) (w 0x5d432c87bf0ef6 0x5e4397817b0e1e 0x2a1415581eb1506 0x4cc03f8146816f))) (q (q (w 0x5243dc80cf067e 0x1c3c0ba86590eb6 0xaac0bc872f02f6 0x126c1d3433f950a) (w 0x261c19f846d049a 0xbf43dc433f9352 0xda426382d1076e 0x95c15487c3065e)) (q (w 0x134c19f85e30bca 0x141c2b0855d0932 0x1a5447e86010a0a 0x1bd437e862d0c46) (w 0x2fc3e389410e02 0x26a40e781b50126 0x1d6c4c380e703b6 0x7ac54181750cb2)))) (q (q (q (w 0x14a405b8a850556 0x7ac54181750cb2 0x47a05bca850556 0x5e432c872901a2) (w 0xaac23e8a8302ea 0x1d543af8a850292 0x2a0a0f5c2b30ed2 0x19640ba82578626)) (q (w 0x158411081eb0a52 0x1bfc31186011102 0x1f1c54287010dfa 0x6d404982ab017e) (w 0xf744a041eb816e 0x24c15580bf0f8e 0x261c07381db1352 0x196429481e68627))) (q (q (w 0xe3c1688a8302ea 0xe0457183950726 0x7ac311869511fa 0x2a1418987010dea) (w 0x24c15580bf0f8e 0x261c07381db036a 0x4c20f3c0b70566 0x250407a87010c46)) (q (w 0x1964394845510f2 0x5ec0b981771506 0x2a140a481e70e12 0x24c15580bf0f8e) (w 0x39c0ed89a9036a 0x79e05b82b3130e 0x4d423e834d006d 0x1c0437f86231102))))) (q (q (q (q (w 0x2504208840b01ea 0x1ca422a887901a2 0x5cc0bb8a830cb2 0x1f1c542814902f6) (w 0x6d404982ab017e 0x261c07381db1352 0xacc3b487550ebe 0xde0f3809f016e)) (q (w 0x1d8c1c0888b0829 0x19bc1e5825883d7 0x157411083150c0e 0x4d402881eb0ac2) (w 0x1f1c542814901ea 0x1d543af82ab017e 0x106a07ac6230ed2 0x2b9409a8107010a))) (q (q (w 0x19bc1c9808a820f 0x41c09780bb01e6 0xcb403582d101ea 0x17d40f1860b065e) (w 0x34c06885fb0be2 0x1f1c54281490562 0x1d7c04982ab017e 0x9a413687690eaa)) (q (w 0x2dc1598709013e 0x1c04311861b0c26 0xca428286fd0c02 0x1bd447e85070072) (w 0x6d40e780370626 0x261c07381db1352 0x224c541403783ce 0x2fc3e38a8502f2)))) (q (q (q (w 0x3ce05b82b30556 0x187c21b80370245 0x1ca4068800303c6 0x2204283803901e6) (w 0xc4c37a86ff11fa 0x73c0da81e7013e 0x261c07381db1352 0x2dc15987550ebe)) (q (w 0x107410f88d4806f 0xa043b988010c0e 0x57c3b1827f0506 0x24c05f87c707ce) (w 0x39c0ed89a9036a 0x1da43aa875f130e 0x1c243488619006e 0x3c40be80b70566))) (q (q (w 0x27e1558a85025a 0x9fc14080fb0c75 0x289c10f81ee81a3 0x20c2b040f58c0e) (w 0x186407f8135010a 0x88407a40838c42 0x4bc05c80f90112 0x10e404f80d10106)) (q (w 0xdc3b48a850292 0x180438086210c22 0x17c438485050dfa 0x141c197806b065a) (w 0x24c4a086f511fa 0x73c15580bf0f8e 0x39c0ed89a9036a 0x1d7c2fa860b130e)))))) (q (q (q (q (q (w 0x2dc15982b10eaa 0x19bc271855e80d7 0x4c408f80bb0442 0x2a140a4832d00d6) (w 0x1bf430086210ed2 0x250437a88fd0a0e 0xaac05f87c70126 0x76c4d481b5039e)) (q (w 0x17ec384898701ce 0x2dc159875f0eaa 0xcd41a1841a80d7 0x4cc08f80530442) (w 0x17ec33b806b03c6 0x1d543af8a850292 0x1bf430086210ed2 0x250437a88fd0a0e))) (q (q (w 0xaac05f87c70126 0x76c4d481b5039e 0xacc384898701ce 0x28a4154406b816e) (w 0x24c310814900d6 0x13c099406b950a 0x99c0af404f8072 0x191c18683150036)) (q (w 0x21c03f81910aba 0x1bf430086f70442 0x6a042c053005e 0xdd42fe82e5034a) (w 0xb44337855708de 0xe0457183930102 0x2ec05c80850836 0x4cc09886f900a6)))) (q (q (q (w 0xdc3b487550ebe 0x1bf430086f70c32 0x4b4078817d0652 0x141c027806b005e) (w 0x1f1c4a086f511fa 0x6d40e782ab017e 0x261c07381db1352 0x2a140a480930c42)) (q (w 0x6e05b82b30e12 0xe4c0f583ff0cdd 0x1d7c15580bf0f8e 0x12cc2fb40818ed2) (w 0x157403f8315069e 0xcbc16880810ac2 0x18bc2fe861d024a 0x9fc14182670502))) (q (q (w 0x14402980830202 0xaac05f87c7025e 0xacc3b487551352 0x188402783290c32) (w 0xbc0008a850292 0x1db44a5876280a7 0x135c186805b07d2 0xe4c2ae808b062a)) (q (w 0xcbc19682d10c8e 0x18bc0c8861d024a 0x2a140a48221043e 0x1d7c15580bf0f8e) (w 0x1a4430887690eaa 0x11bc1bd407f8652 0x16c16885570103 0x106c044838115c6))))) (q (q (q (q (w 0x4d405d80b900fe 0x4017801b00a6 0x1c240be804f00d6 0x2dc1598a850292) (w 0x188430880f1006e 0x141437e86010df6 0x1bd447e85070652 0x2fc3e380931282)) (q (w 0x26a40da81cf0556 0x4b44c380e703b6 0x1c4238837a8003 0xe0416887630aae) (w 0x11ec23e8a9f0806 0x5244c3817b1506 0xaac05f87c7150a 0x2a0c1ca847c8037))) (q (q (w 0x1c24000865902ea 0x23f428383290036 0x2a140a489410dea 0x24c15580bf0f8e) (w 0x76c4d481cf036a 0x2dc159898701ce 0xaac16782c48003 0x196429480008037)) (q (w 0x14a44a040018036 0x6c32c80010dfe 0x24c15580bf0f8e 0x261c07381db1352) (w 0x1bdc06589408003 0x76c4d480010d4a 0x1f1c049898701ce 0x250412b82ab017e)))) (q (q (q (w 0x1f1c00086a50dee 0x26a404982ab017e 0x64c380e703b6 0x196435284551215) (w 0x5e40b880f31506 0x2dc15980010e52 0x24c07381db1352 0x261c54280bf0f8e)) (q (w 0x18bc31940018556 0x15742b081c3043a 0x15bc372401b872a 0x8c411d82371472) (w 0x1c240bb82c6806f 0xa94153875d0036 0x180437b89410546 0x413186a90d4a))) (q (q (w 0x6e28f87690eaa 0x1d7201bc76b006d 0x13e0a48167058e 0x224c163405388fa) (w 0x6ac1138a3880d7 0x9ec12481a900ff 0xde43b1408384f2 0x8642af80e109a6)) (q (w 0x20c06f865505e6 0x155c4a086fd0c02 0x1ac3ae88db0546 0x13c23d8ac511de) (w 0x1c2402983870ec2 0x428f801b10ce 0x14e0ef82988037 0x286c2b7406b8b92))))))) (q (q (q (q (q (q (w 0x248c46b88db12d6 0x146c3b9806b04de 0x77c19e84010a2e 0x37c07086550ec6) (w 0x23bc1fe85c90ed6 0x1ae2a78001158a 0x75c062833d0a35 0x15bc0d981b7097a)) (q (w 0xde43b981c9152e 0x13a423887630802 0x2b142e4876b0b96 0x9ec00082490a9e) (w 0x2b14477806b04f2 0x6cc524406b8002 0x248a042c8db147a 0x17242b78543035e))) (q (q (w 0x1243348510810f 0x1724162875703ee 0x1dac2e58087010a 0x2160ef80010b92) (w 0x6e4043c1c70589 0x2142a8854d11b6 0x2262ad876f000a 0x1dcc44982190721)) (q (w 0x1db454b8113058a 0x6c40db802111b6 0x172c13780890caa 0x23bc1fe855b0ed6) (w 0x41248729158a 0xbac34883ea8043 0x215c2bd876d0dc6 0x15fc3b28473076e)))) (q (q (q (w 0x1d8c3b085c90b7e 0x3843b184010ee6 0x914010827b018e 0xe1c0008ac507fa) (w 0x6c3b7806b0ec2 0x863b387290ab6 0x9e406f80530ca9 0x456288ef0042)) (q (w 0x1ca400d876f0b92 0x185406d40218ece 0xe408e80170bea 0x114430283e50876) (w 0x11ec35186950d12 0x1d543af8263076e 0x439481ff0ec6 0xe62cf8912802f))) (q (q (w 0x5e02780170ec9 0x37c13d81b7152d 0x153404240538b3e 0x9243b585cb152e) (w 0x2ba2035c0010b3e 0x1ac13d80c701c2 0x1dcc2cf80530caa 0x11ec35181850d12)) (q (w 0x5c124824f009e 0x156c00d876f0042 0x1d7c3b580010b96 0x1ca43b387690eaa) (w 0x108c45a83d0802f 0x6cc3b0804509a6 0xbcc10985710b7e 0x924548891314aa))))) (q (q (q (q (w 0x2fc46d81d90a96 0x172c00080390afe 0x8646486048037 0x7fc13c8763018e) (w 0x147401c88490036 0x11ec43c85190d46 0xa8c0b380010b96 0xbca00dc0bf0eba)) (q (w 0xe043b084a110ba 0x220425c847d05d6 0x175437a86ff1092 0x134c27785bf0afe) (w 0x10041bc876d0ee6 0x9dc3b181a30366 0x2fc46d875d03fe 0x14e0008ac507fa))) (q (q (w 0x44401982db014d 0x9bc0d4817f0226 0x9245488a550356 0x76400d83fd00a6) (w 0x4b400080050016 0x1d74151876702ce 0x6e05f88db0a96 0xce477886f0ca9)) (q (w 0x172c56280390a31 0x6c01940858002 0x236c0b382a3010a 0x5c3b880bf0eba) (w 0x5e39487670002 0x1dcc37b89b70b7d 0x1d8c54f84010d4a 0x9ec46b80e10ec2)))) (q (q (q (w 0x2b141fe800b000a 0x9bc14b40858002 0x1354202876e8113 0x2a5c3b989130d42) (w 0x1db404482790492 0x1dc404281a30366 0x764094876b0b96 0x1d92042c001158a)) (q (w 0x84c350876f15fe 0x152c02982491522 0x14e00081d9010a 0x2160ec8aff0425) (w 0x22e02d8073117d 0x2a5c47084a50ee5 0x22c10b88b10eda 0x1d940428a910ee2))) (q (q (w 0x9243b782a10576 0x1a843ae85e5048a 0x14c4ba829d052e 0x2b14094876b0b96) (w 0x14e0ec81fd0002 0x22e4a0891f0835 0xa72049c54b0929 0x29e3b7809f8b92)) (q (w 0x1b404987710116 0x1d7451882c1057a 0x14c0a48477058e 0x4a4394876703b2) (w 0x236a029c0170e7a 0x1ca4029808b92ea 0x248a029c0170e7a 0x120405340b79162)))))) (q (q (q (q (q (w 0x1c2451883950446 0x236c0ec875d0ece 0x22410b40a78ee2 0x178c2f280830113) (w 0x4a4005806d053a 0x92414b40b983b2 0x1dbc04287648177 0x152c548829d0b92)) (q (w 0x2ec3b38a31014e 0x409488db03b2 0x14c4ba88db0172 0x5c39e87290002) (w 0x6c4037821680a7 0x21614e81270caa 0x195406f81b104e9 0x15ba053c1270522))) (q (q (w 0x1bc13a8215045a 0xa6a05cc0df0362 0x2e432a80cb849e 0x1dac04281d3014e) (w 0x21601985e90bc6 0x23e43718a3113cd 0x9d4122856f0af2 0x32c32a80df0362)) (q (w 0x76c0e980a711c2 0x1d9c56285e30ed6 0x21401985a30eda 0x1dc4436875c814f) (w 0x8441248a91146e 0x195406f81b104ea 0x1db456285e90ed6 0xcc2cf87730b46)))) (q (q (q (w 0x93c093829e8197 0x21438480a70196 0x172c01985e30072 0x1cf439487670002) (w 0x1cf40458053002e 0x145a00bc729002e 0x25dc19480538db6 0x172414e81170eca)) (q (w 0x106c2b0876f0a3a 0x1a8c35486950c02 0x8741ca816b08fa 0x236c05f87710eb2) (w 0x8dc11d856e810b 0x5cc053c2c30117 0x236c3b580850e12 0x61423d40cb8002))) (q (q (w 0x1dac04582c481a3 0x5f416340db8002 0x1d9c06580db01cf 0x32e46d801701e2) (w 0x1c2206dc12b052d 0x32c06d808513be 0x32e46d80170ece 0xa5c04580850e11)) (q (w 0x236c3b580010252 0xa740248052810b 0x15843b7851d0b92 0xe5435486010836) (w 0x4045870910ce 0x86405f87710ed6 0x39e07880e681b7 0x6e44a589a10ec1))))) (q (q (q (q (w 0x8ec13c827701d2 0x17243b2876f01ce 0x45c02480410bc6 0x406d82970532) (w 0x236c05f877101e2 0x21439e8163000a 0x21600b87670196 0x214065c2c511b5)) (q (w 0x178c0548278810b 0x36e12780af052e 0x100c01040e78002 0x39c04240218ec6) (w 0x39e13c8000810b 0x39c2cf85a50211 0x49c054873d02c6 0x1d9c2e5829b022e))) (q (q (w 0x39e000824f002e 0x2c07385c91239 0x1212073c08511b6 0x2a7a079c4130a4e) (w 0x1d84463838712b6 0x2544a5846906c2 0x12c021803f02e6 0x78429e80e90482)) (q (w 0x7c401481c70372 0xb14163827904ee 0x42e580f30ee6 0x5c07887670ed6) (w 0x21414985e301ce 0x1dc42e4876f0a3e 0xb1a07ac8db017e 0x236c07a80f98292)))) (q (q (q (w 0x3ee07c88da81eb 0x1b9445480871471 0x3d446d800104ee 0xc0c1fe818681ff) (w 0x1dcc2b787090396 0xb1407981f1006e 0x1dbc28f876b0002 0x1dca080c0bf0ee2)) (q (w 0x40407f859f01e6 0x1dc43ac80010ede 0x3d407d88db017e 0x3ce3b38017010a) (w 0x1dcc23d885b10bd 0x167c56280390eda 0x3d600085cb0b46 0x6dc53a802b04f5))) (q (q (w 0x217c2d7876d09a6 0x4062b7827881ff 0x82083c029035a 0x41c13d80c701ca) (w 0x3cc0ef81d70caa 0x3ec07a876b0002 0x1dc400b808501ce 0x863b388db017e)) (q (w 0x1952042c6ab0835 0x28544588023008a 0x28f445a85131246 0x39e2a881db0b92) (w 0x140a079c641034d 0x9da07ac8fd155a 0x68207dc76b0ade 0xb9419484d1116a)))))))) (q (q (q (q (q (q (q (w 0x7dc02d836d06d6 0x15540e98211042e 0x1454556876e8227 0x7dc030836b0652) (w 0x66c162809903e2 0x2b8c163411d86c6 0x1fa08fc0bf0ee2 0x16f4124824f09da)) (q (w 0x6cc2aa859b04ee 0xee203fc38b0e12 0x236c03f877109ce 0x19ec089407f823e) (w 0x8642cf807f00d2 0x155410882270e12 0xa5a03fc1d30366 0x93c49b81138152))) (q (q (w 0x74c2ab821715ce 0x4963d987648247 0x1e4097c02304f5 0x4943ba41318082) (w 0xa742e485c70ede 0x1c2410b805b0262 0x4c60e981230ec2 0x42c06081730481)) (q (w 0xb1c162896307b2 0x30605f8a3904c2 0x2a43b3841d01d1 0x52408682970b0e) (w 0xb1c10c81f10e12 0x3040cd82c50132 0x2b741fe877104f2 0x2a540db85bd0392)))) (q (q (q (w 0x47c08e4099817e 0x123c24488cf0ec2 0x161c3668767117a 0x8dc0a4855f0e12) (w 0x15bc16282c70432 0x13040e481b70132 0x1dc43b58a95097e 0x134c56e83fd017e)) (q (w 0x2bca04cc7590b7a 0x161c36687670d12 0xff4063851f0abe 0x842e685868183) (w 0x172442b84890ece 0xff40a480c10ede 0x42e2e385dc8183 0xc8c27c80c10eea))) (q (q (w 0x134c3b8857f0b7e 0x1d8c4f687648183 0x153428983ed0932 0x4761fe80c710ae) (w 0x8941e084630e79 0x4cc2aa88da8267 0x1bdc24485d10bde 0x157c2c386cf0ece)) (q (w 0x13e408e876f0a3e 0xc8c1fe84d30ab6 0x5240fb81cb0432 0x2a4446d411d83e2) (w 0xfbc0744133817e 0x684268802b026b 0x43408e85e50b92 0x1fc0918760823b))))) (q (q (q (q (w 0x474384407f8b3e 0x1fc46d808b058e 0x1dd4099877109f2 0x72c07d81f70216) (w 0x93c12482450ed6 0x16fc19184d304f6 0x304384411d8b3e 0x86408e81f70116)) (q (w 0xb1413b827b058e 0x167c0cb876b11b6 0x47602086548183 0x16fa091c0230152) (w 0x30403f84f90646 0x167c0cb877109a6 0x306556897080ff 0x1d9c215845f06e5))) (q (q (w 0xff4371888108f2 0x110c2bf81870af2 0x13542f085dd0ee6 0x106c2b1877509a6) (w 0x1dbc24d87710ed6 0x244c03f85bc82bf 0x1c0c2bc857f0bba 0x126c1c5815f0d9a)) (q (w 0x1dbc3b68761048a 0x15442aa85570532 0x7dc10c85e50bd2 0x1c240cd81330ee2) (w 0x74c11282ab044e 0x23f447080c082c7 0x66c09987710eea 0x15fc08540c18ede)))) (q (q (q (w 0x171c14c82450af2 0x236c0e988e10182 0x144a060c1f70e06 0x74c49180c10b92) (w 0x3060fb84b111b6 0x236c060820902c5 0xbac01387628183 0x16c020836d0caa)) (q (w 0x2bac25b402786c6 0x9c10781a3152a 0x15e42be857f075e 0xa7405788e1048a) (w 0x17942f485510532 0x9e258855b0bda 0x16c3b78aad06d5 0x304013821315fa))) (q (q (w 0xe2c45e88490e06 0x9e46d81d30556 0x15fc08585bd1225 0x57c36687030af2) (w 0x1c0c49540c18556 0x15841af86cd0bbe 0x30428e853d0a7e 0x92451c838b0396)) (q (w 0x1db43b088e1048a 0x155c3b8829902c6 0x154410282090aaa 0xaac2f285e90a96) (w 0x15e2060c21911b6 0x9dc3b6824511c2 0x15fc2c9859f11c6 0x14fc16e835f0bbe)))))) (q (q (q (q (q (w 0x57e0cb81990342 0xb9419485990acd 0x21ac02d836d06d6 0x22f4381815f03b6) (w 0x8641c585610d9a 0xaac0d481cb0182 0x147446d822f0ee2 0x21ac0578ae682ff)) (q (w 0xe5c3b3418583b6 0x164c2b0859f072a 0xd7c37085df0c02 0x61429f815f05ba) (w 0x30410c817f0ec2 0xaac0d481970332 0x147446d822f0ee2 0x9ec011865482bf))) (q (q (w 0xa7405789310082 0x14f40ed854310d6 0x6a40cb80c102be 0x30646d822f0556) (w 0x16c42bb83c30381 0x1b7c36686f50b5e 0x141436288fd10a2 0x1d543af88e109aa)) (q (w 0x57e3b7851f0ed2 0x9dc0558a8d0ca9 0x57c3b9417f84f6 0xe63ba859f0072) (w 0x101c2098a890bdd 0x11ec3b341858e52 0xb4c4ae85de8323 0x1c0c464857a834b)))) (q (q (q (w 0x1cf422a87668357 0x27e20dac173139e 0x29bc46941c3880e 0x79e2e38a7a83c7) (w 0x171c52289f30b25 0x9ac52141eb83ce 0x23842d889170dce 0x15fc3e3875b09aa)) (q (w 0x1dd455e88b703ce 0x7be15589870002 0x1d8c2a083b70551 0x7bc3b684fd0b42) (w 0x8043b9875b0506 0x79c0d0857f040a 0xb141158abd116e 0x76c15580010eea))) (q (q (w 0x168427e421f930e 0x5240f7834b0eda 0x15fc10282010ee6 0x8ac55e81e70342) (w 0x5e4541839503b6 0x1c24542821f0e52 0x43ba82c50462 0xaac4c388b70f8e)) (q (w 0x26f417284ca83df 0x16843b1840112e6 0x8043b9814909fa 0x79c0d0857f040a) (w 0xe540ed822b157a 0x87c39481791506 0xb141188709150a 0x22dc3e380010eea))))) (q (q (q (q (w 0x7bc13482ab130e 0x24242bc42218eb6 0xe9c26a88e10ac6 0xe540f782650442) (w 0x87c39481791506 0x2a140ed81e70afe 0x86445b87c70eb6 0xb141188709157a)) (q (w 0x261c15580010eea 0x11bc12841ef8ee6 0x219c1768a8306a6 0x1b8c30088810ac2) (w 0x261c45b87c70dc2 0x2a8a10fc2190556 0x223424382a905f6 0x15f4491876b0916))) (q (q (w 0x14742218659043e 0x91411887090216 0x4dc2e7851b0932 0x154414e85df150a) (w 0xa6445b896d03ce 0x8ac55e840f0b8e 0x261c0008775058a 0x16ac4df42218556)) (q (w 0x15e41108a830b0e 0x173c28d8499043e 0x110c09b85510cb2 0x177c0f382450a3a) (w 0x25b414e82990216 0x22dc3e3877303de 0x8642e38a850292 0x1c241158abd081e)))) (q (q (q (w 0x43ba82c50462 0x2a0a0f7c9870556 0x110c0ed822106aa 0x2a9448081e70a3a) (w 0x103c38481ef0b1a 0x2af410c82310456 0x1f1c0a48775058a 0x261c5428001116e)) (q (w 0x162c45c41ef8556 0xb941f18aa8843f 0x220425a843d08f6 0x1b8437186b90d3a) (w 0x219a110c8e10af2 0x8dc384839513ea 0x15bc3b882c50432 0x22c44b584e711b6))) (q (q (w 0x7bc0c384d30ed6 0x26641b287608447 0x88425a847d087e 0x1b8c35c88810d3a) (w 0x1db447085790dc2 0x167c0c384d30446 0x886027824503de 0x1c0c4458aaf0af1)) (q (w 0xcbc35187630ec2 0x1144441847b076e 0x14c3b7822107fa 0x1402085dd0afe) (w 0x4ac1af835b009e 0xb8c39e85cf0eca 0xa64122876b089a 0x257422180af022e))))))) (q (q (q (q (q (q (w 0x167c10f85c7053a 0x238448c422183de 0x173c23d80530d46 0xa64122812d009e) (w 0x5b44be412d8886 0x1d9416383b70eba 0x1764096873d026e 0x16f43b187290afe)) (q (w 0xff41918421085e 0xa7408b81ef0b3e 0x4b611084430b8e 0x89c0d881630261) (w 0xb1c0fd88db0432 0x4a409b81390caa 0x1dc42b7846703de 0x16fc27784f50bb2))) (q (q (w 0x1dac3b6812d030e 0x171c14e8299015e 0x11d40f7859f043e 0x5f2096c22105b2) (w 0xb1c16281370116 0xc64217859911b6 0x88409684eb0b82 0x7bc2cf876b08ea)) (q (w 0x4b62e3829d0532 0x1dbc470832f14b9 0x1db41bb80530ec2 0x13ac18d857f0bb2) (w 0x1040c385bf0642 0x1d942e7812b0856 0x4b43b3888d08c2 0x7bc2cf876b0886)))) (q (q (q (w 0xa7408b8299048a 0x236a096c5c7015e 0x17b40fb82c51482 0xc8427a84910ade) (w 0x4c62e385e10532 0x4ac0e587ff0195 0x14ec29a856f136a 0xa6409882e31346)) (q (w 0x162c2f080af053a 0x4e60c385c70bbe 0x11742ab88590ec1 0xb1437088db0c02) (w 0x1dc447081cb0af2 0x14ec29a85310ade 0x147412281ef0ed6 0x180442c41fb89a6))) (q (q (w 0x11742ab86e10ec2 0xb1447088db0af2 0x1dc42b781f70a66 0x7ec17184ef09ea) (w 0x61c26981390ece 0x9140f7829d0ed6 0x162c2bf80af0532 0x4b42f0851d0bbe)) (q (w 0x1d9209cc76d0b8e 0x45c210876314f2 0x13c1fe85c7053a 0x114c33a41fb8e7a) (w 0x11ec01d83870896 0x25a4281850508fe 0x1b8c30086c71102 0x1dbc47085790dc2))))) (q (q (q (q (w 0xd1429a85310ee2 0x1dac02781fb05c6 0xa6412287690ebe 0x14742ef858b0afe) (w 0x1db42e3812d0bc2 0x7ee09c83fd0e7a 0x1043b0830906ed 0x1d9409585db000a)) (q (w 0x14c41ae87630ede 0x255420e842b06b2 0x4e41fe81fb0ece 0x1474057829d0ed6) (w 0x1db42e3812d0bc2 0x1d8417583ea8273 0x1d8c1bb8691076e 0x8c072802b0dc6))) (q (q (w 0x238413d8579018e 0x14ec298835d020e 0x7ee0f7876b06b2 0x1702012c025025d) (w 0xdda097c321063e 0x9c384422185f2 0x7e436682c5012e 0x15bc3b3885903ee)) (q (w 0x13d419281310ee2 0x14740c384d309de 0x7ec171812f004a 0x1d9414e81290caa) (w 0x17842bf876d0272 0x2bc3b58299048a 0x171c09685df0b16 0x1afa013c1ef0b3e)))) (q (q (q (w 0x231c3b183b70bfe 0x7ec3b5802707fa 0x2bc14e81290caa 0x15fc3b681390eca) (w 0x91409685e10bbe 0x7bc2cf85c70532 0xedc3a98440804f 0xb5411087630652)) (q (w 0x9409780270ec2 0x1d9432a81fb05c6 0x1dac3b681390252 0xa6412281ef0b3e) (w 0x1784057829d022e 0x4b42ef858b0afe 0xc5c4f840278b8e 0x6dc012830106ee))) (q (q (w 0x112c39e81290caa 0x1a74220843d0652 0x1d941db857b0dc6 0x11bc23887670ec6) (w 0x7bc3b585530bde 0xc0c3844097822e 0xb143b881490116 0x236c3ac80bf058e)) (q (w 0x255418c87670b32 0xb8c27585c107fa 0x4c60f7859f0ed6 0x133401583ef0609) (w 0x13b44b581af04f6 0x14ec298856f0342 0x9c04b813105b2 0x17842bf858b0a3a)))))) (q (q (q (q (q (w 0x2bc122812d0bbe 0x167c3b58299053a 0x3a2013c5c703de 0x8204bc41d085a) (w 0x1062096c7670622 0x10b42de80e915de 0x165a098c59f083a 0x9c20c41398492)) (q (w 0x7ee420876083f3 0x220c074832f07de 0x1cf400b804f01e2 0x45c09480410892) (w 0x172414b876f0eca 0x7e44b68a9b0bca 0x16f41eb813904f2 0xff43ba859f0ed6))) (q (q (w 0x9c09887670caa 0x6c410b401783de 0x66c0838276809f 0x16f41eb84190272) (w 0x7bc2cf876b002e 0x2fc46d4017804e 0x6c40db8a950263 0x282451c41f98b3e)) (q (w 0x92446d80bf00fe 0x167c2dc81f904ee 0x4cc4e4422183de 0x92411088b1041e) (w 0x167c01281f904ee 0x5c19185b903de 0x8865488a5483f3 0xe2c2ae80f50d99)))) (q (q (q (w 0x1dbc47087090a3e 0x844107855100da 0x134c3b684f90396 0x28e207ac7710646) (w 0x88403f80f509da 0x9c3ba88d70ec2 0x7e432a80170b72 0x7bc2cf82770492)) (q (w 0x1fc04b812c80ff 0x1dd40f7859f04f6 0x1dba03fc1f9004e 0x26413c851f00d6) (w 0x107421684bd01d2 0xcdc09681b90ee2 0x1dd40f7859f11b6 0x7e432a85b9004e))) (q (q (w 0x1ae00b807f0392 0x10941d285390ae5 0x564538409992aa 0x1aec44080990ece) (w 0xbcc4708761096e 0x15bc3848a9101ce 0x1dac13c80830492 0x152c1fe81ef0b3e)) (q (w 0xa5a041c0bf0eba 0x2ea04cca3914a6 0x2ea07ac1ef08ba 0x13a447040bb8252) (w 0x3a442483ed096e 0x115423d801b0d46 0x8d40ac80bb0e7a 0x167c3b3809901ea))))) (q (q (q (q (w 0x152c1fe80270eea 0x20c13780bf0eba 0x16e44e281b30eda 0x19540d181c900d6) (w 0x7bc00b84d303f2 0x1db4041809700fe 0x72403589c50366 0x7e432a807f0346)) (q (w 0x7bc00b84d30b72 0x110c4478760802f 0x2a9c250876f0eca 0x172446483a511c2) (w 0x1dac4b6858f1536 0x13bc269859f0b7e 0x5c0c384e70eda 0x88200dc76303de))) (q (q (w 0x28e4529829704de 0x25ec183406b83de 0x6c14b83a50926 0x1dac124858f1536) (w 0x13bc2cf85bf0a96 0x7bc00b818709ce 0x283c25b401b8caa 0x20e12288e100ff)) (q (w 0x1ac07381a304f2 0x134c00d8a390442 0x1db42cf85bf0afe 0x7bc00b818709ce) (w 0x39c0d180828037 0x7bc51c82210132 0x12401e836080d7 0xb8c2b6856908d2)))) (q (q (q (w 0x163c07a80bb052e 0x195400d806b0492 0x134c2a580270ed6 0x167c2df857f09de) (w 0x5c0c384e70eda 0x94027401b83de 0x167c2a5801b007b 0x58c10b401b83de)) (q (w 0x940d8820f01f6 0x165a035c1ef0b3e 0x16fc27c896d05b6 0x167c2f28555030e) (w 0x1eca041c02703de 0x2afc3b087090432 0x6cc02d8ae700da 0x1d9416d84f91162))) (q (q (w 0x1dc401387750b2e 0x6c041806b0caa 0x39c3b7819b002e 0x5c2cf85c103de) (w 0x5c2cf85bf03de 0x2b740f7409983de 0x1d8c505876081eb 0x4bc18d8ad306ea)) (q (w 0xef40c387650092 0x172414b89a511c2 0x15fc4b6858f1536 0x68c0d9876d01ea) (w 0x26451c80fb0ade 0x6c03586550106 0x9c0f7859f0ed6 0x257c108401b802e))))))))) (q (q (q (q (q (q (q (w 0x7bc0d4859f002e 0x1ae41e8406b8036 0xf4c2bc89930dc2 0x134c2bf859711c2) (w 0x61c2df876d0ec2 0x17b42aa85570aa2 0x6a413b824500d6 0x7bc2cf801b0332)) (q (w 0x61a00dc017004e 0x6c46d806b9412 0x4b2041c01703de 0xac1f880e9119a) (w 0x6c46d80270eea 0x1d9455b87628133 0x1b8c19480e50d3a 0x19a42bc85170caa))) (q (q (w 0x26426884990342 0x15fc2f3829d022e 0xb140fb824504f6 0x4e416d84f901f6) (w 0x9c56e859f04ee 0x2fc00b81ef030e 0x266041801b11b6 0x1cf42af844f1359)) (q (w 0x1dbc3b2813d0a3e 0x2642f784e9052a 0xf6c1ef821903ea 0x9dc07d8139058a) (w 0x1dc401387750b3e 0x134c56e857f017e 0x7bc00d88db030e 0x1d8a04cc083002e)))) (q (q (q (w 0x9bc1fa86cd0356 0xf4c260855f048a 0x165c54b8219052e 0x167c3b5819b058a) (w 0x15fc05f8771004e 0x236c0c384d315ba 0x3d600b81ef0036 0x1dac07a856f052d)) (q (w 0x174207ac08303de 0x4a437b873d089e 0xa42af86550d9e 0xa5416282790432) (w 0x1dbc3b2851f01ea 0x1dd42cf85ef09d2 0x15fc05f8771004e 0x236c0c384d315ba))) (q (q (w 0x26400b81ef0036 0x1d84030868681eb 0x4b43b7846f0eca 0x1c2454b84bd0a26) (w 0x28e4162823703ee 0x26407a85e711d2 0x9c3ba859f0ed6 0x5c0f781870eb2)) (q (w 0x6c46d80bf0ee2 0x4943b740998106 0xc742a6876100c2 0x4e438482db09f2) (w 0xb1445482370432 0x2642f288e91472 0x2b740c387710106 0x6c46d8759017e))))) (q (q (q (q (w 0x9c3ba81ef002e 0x16fc56485bc802f 0x236c0d9876d0eca 0x6e0f7859f04ee) (w 0x5c127811304f1 0x70a00bc1ef0b3e 0x1d8c47088c90cf2 0x31c07189130eda)) (q (w 0x9e43b287290366 0x17242e388ef04ee 0x7bc12787730bc6 0x113c3758906804f) (w 0x26606d81ee8107 0x146a07ac0230239 0x154449440fb8aa2 0x9432a411390d6))) (q (q (w 0x49628f89fe823b 0x24540ff856b0aed 0x12dc14586b50e52 0x178c13b81a3109e) (w 0x171c3ba858103de 0x5662e488e10ee6 0x149431f80f30a11 0x241c2e98347086a)) (q (w 0xecc2c086c30dee 0x16cc4ca84ba81e7 0xa2c07986e90d6a 0x23243b181ff0e52) (w 0x179c3b4875f075e 0x9dc0d187650ede 0x1dd42c081ef0bc6 0x172447082ad0b8e)))) (q (q (q (w 0x924011827481e7 0x7bc0d88221042e 0x58e05f88db0a96 0x45c15180830ec9) (w 0x92405d82970e7a 0x1d740f780170ee6 0x2640b18655017e 0xb9440987628107)) (q (w 0xa5c25d82eb04de 0x117452081a30ec2 0x7bc548822105e6 0x195405f88db0a96) (w 0x3ca0d5c09902c6 0x171c3ba80830546 0x92405d82990e7a 0x2fc3ae84db03de))) (q (q (w 0x1dc40b18655006a 0x26400b877309aa 0x6ac1228a0e8107 0x117457e88e1052e) (w 0x152c04180f39522 0x13543b880bf11b6 0x20e04c80170ee6 0x236c2a5809901e5)) (q (w 0x56414c40f3817e 0x2fc3ae80f30492 0x3ce041801703de 0x7940d3863d0c69) (w 0x10140af81fd006a 0x1dd40d181b90caa 0x56413b81070ede 0xa642f185c90b8e)))))) (q (q (q (q (q (w 0x1dac0cc819b0492 0x26400b877304c6 0x1dc404184b103de 0x1b342af410781e6) (w 0x12dc16288490432 0x1dd43ae81a30a3e 0x56413b876f11c2 0xa642f185c90b8e)) (q (w 0x1d720acc1ef002e 0x27fc10c82bf058a 0x1dbc52587750a3e 0x5c3b985c90b8e) (w 0x3cc3b88159048a 0xf240e041638106 0x29120d3c51f090a 0xb140d5c1eb03ee))) (q (q (w 0x1bd442f81a70eea 0x1b8438186010dce 0x1dbc4708579122e 0x1dcc3b487550ebe) (w 0x5641228107002e 0x58c04180f30ee2 0x184571808e834f 0x61407e854f0ec2)) (q (w 0x169413d80e10e52 0x217c2d883830ec6 0x1b64368861310a2 0x14740a481c70abe) (w 0xb1c2b787090eb2 0x8640458a37148a 0x1dcc3b582c511fe 0x41c0f78099002e)))) (q (q (q (w 0x20c079877102b2 0x7063ae81a702c6 0x1841728ae306d9 0x17b42a783f30ec2) (w 0x144a0e4c1ef0b4a 0x1d8a0f2c54303ee 0x79416383830392 0x1dac0458a370eb2)) (q (w 0x26400b877303de 0xebc16283fd0ee2 0x1c0c428857b10be 0x1dcc36686d1117a) (w 0x41c2588923002e 0x3cc3b88159048a 0x1d740d381630106 0xe2c3b041078382))) (q (q (w 0x7942b187090a9e 0x41c16282190116 0x1dac3ae81a70382 0x5640f784b11246) (w 0x58c04180f30ee2 0x8b40608708820f 0x15442b7851308ba 0x2640f7876b01ce)) (q (w 0x602060c8db053a 0x269c29080190c12 0xa2435c89ff096e 0x245c37082bf050a) (w 0x3043b788e10af2 0x58c08382b9055a 0x3cc3b88159048a 0x1d5425889230106))))) (q (q (q (q (w 0x5c3b982630ed2 0x3d450a401983de 0x20e04c81ef1162 0x39e0f780410239) (w 0x16bc10c8ae310a9 0x101c16282c70ec2 0x134439484d30aa6 0xac06f8763099a)) (q (w 0x1dcc0db827b01ca 0x643b685a3002e 0x147c52340f383de 0x274c3b041078a3a) (w 0xedc19784d30ec6 0x180421e843f0abe 0x121437a86fd0d2a 0x8640d58775089e))) (q (q (w 0x1cf43b281070196 0x236c07986550252 0xa7412481170106 0x26400b87730532) (w 0x6843b780190eda 0x19b208ec55b03de 0x1d844e987630706 0x158426983810716)) (q (w 0x1bd437e86010abe 0x1cf4384844f090a 0x86409683c1139e 0x1dcc46d82c5058e) (w 0x68400c876d002e 0x147c3b285e50bce 0x1dbc08e85c70eea 0x8440e584fc825b)))) (q (q (q (w 0x179409681b310ee 0x168c00b855b023a 0x7bc0d080190eda 0x8841248276823b) (w 0x168c05f88db0366 0x12432a412d83de 0x153404c851b01e6 0x172414e808311b6)) (q (w 0x1db40968771023a 0x61407f40f38032 0x3fe2e481ef01be 0xe543b0846f0ecd) (w 0x22c38485610716 0x32c0f7876b0432 0x168c33485ef0a3a 0xa7404188db0a9a))) (q (q (w 0x12642bc86e10c02 0xa6412281ef01e6 0x4b43b8811d0b92 0x9ea065c0190eda) (w 0x32c32a81b701fe 0x12642bc87030dce 0x153414c824501e6 0x4b43b8811d0b92)) (q (w 0x1dcc00c876d0b46 0x660f78099002e 0x1d943b38a3f0ec5 0x9ec53a848707e2) (w 0x146c49889230bde 0x110c0a481170ee6 0x15fc2ef81370b9e 0x6448985c7053a))))))) (q (q (q (q (q (q (w 0x2222065c01703de 0xdac0288349061e 0x22f4046808f06da 0x157c36c86cd0c26) (w 0x1d840308af115c6 0x17a42a6854f0eda 0x6f40e381cb0196 0x147409b856f0e7a)) (q (w 0x1d6438488ff0292 0x6ac163810b0bbe 0xb1410c8a370116 0x1da43aa875f0ed6) (w 0x160c2c2857f0132 0xa64124829d0ee6 0x5c00c89130b8e 0x223a028c55b03de))) (q (q (w 0x25243b18765076e 0x83c22181b104de 0x6ac2ef81a50ec2 0x17b42f4855701ce) (w 0x156c124857f0132 0x23843b7877309aa 0x1db414c89230182 0xa7402888db0106)) (q (w 0x7bc00c89130b8e 0x6ac22e40cb802e 0x20c49180c10196 0x2642ad805111b6) (w 0x171c14c8249053a 0x7bc00b80191226 0x236c2a5845c80a3 0x1443b880bf0266)))) (q (q (q (w 0x171c14c829d0492 0x5c04c80191226 0x2a432a401783de 0xa4413b82790052) (w 0x6600b81ef008e 0x17a400c85e50535 0x7c4045828680a3 0x83446d80bf058a)) (q (w 0x1d8c20380648107 0x1d8424e80e50e52 0x15342a786550eda 0x20c13d80c703be) (w 0x7c412087710bd2 0x92451b8759017e 0xb140458709049e 0x7bc3b58051002e))) (q (q (w 0xb9457185228133 0x154c266876100c2 0x1dd4489815f0eda 0xb1c04185e9039e) (w 0x72c3ac82190ee2 0x93c1248a370482 0x1dac04580bf03e2 0x6843b78017058a)) (q (w 0x7bc02887730132 0x9243b9809903d6 0xb140f880bf03de 0x4f2030c01700a2) (w 0x1074463817d08ca 0x434002803f01d2 0x1db403287608133 0x39442b854f0ec6))))) (q (q (q (q (w 0x30c04c865503c2 0xff41eb810d0832 0x72c03085c10b7a 0x22c12087590e12) (w 0xb1c3b881f1146e 0x17942f680bf058a 0x31c12782490032 0x5c028808304f6)) (q (w 0x1862f481ef0ed6 0x1aec34888c907d5 0x73417584d3096a 0x39400f88e10ec6) (w 0x2b642b7876d0ec2 0x76c10285550aae 0x31c03088db03a6 0x64028808304f6))) (q (q (w 0x7bc3b585e50bd2 0x2b2c2b74051802e 0x1860d8802504ee 0x23842bf8abb0aed) (w 0x1d8c3b6801b1192 0x78c0d181b3004e 0x93c13b82790536 0x1dac26980610caa)) (q (w 0x7640e9805103de 0x6400b88db03b6 0xb9417581fa8037 0x17042de88cb07ae) (w 0x179c01387630eca 0x78c0d1820b018e 0x93c13b82790536 0x76402881ef0ed6)))) (q (q (q (w 0x6400b81db0ede 0x120c1fe8190804f 0x17842f785c10886 0x141428e851f0eea) (w 0x1b8437186c71102 0x1860288017039e 0x1dbc03089cb0af1 0x1863b8801703b6)) (q (w 0x135414581ab1495 0x1c240b480610ee6 0x15bc099822d0ee2 0x85412282490526) (w 0x19540d8802504ee 0x21dc3b688e1004e 0x1dac01987290036 0x74c3ae805103de))) (q (q (w 0x236c0ed81a103b2 0x7ac01c401b802e 0x76c0e981cf0ee2 0x168c3b6859f002e) (w 0x740e6402783de 0x19540138133042a 0x924127856f04e2 0x74c02881ef0ed6)) (q (w 0x9d200ec01703b2 0x6a410a80338246 0x1440f78a390266 0xca030c01703a6) (w 0xce00b81ef0416 0xbac194837f0ec1 0x1a2447e83e90a12 0x20e0288017039e)))))) (q (q (q (q (w 0x40c2d980b515b5 0x5a404186170dce 0x1ca4384828b080e 0x31c01580df046a) (w 0x7bc0d88275042a 0x76c3b7875d00a2 0x1d8204cc01711b6 0x15d45058591073a)) (q (w 0x68c100857f14ae 0x49c13a8765014a 0x18404c86550152 0x74c02881ef0ed6) (w 0xcc00b81db03b2 0x1d92030c8db0536 0x12dc35a8915047e 0x20c37340b58346))) (q (q (w 0x1ca414584070b66 0x90c32a80b90056 0x9d410a80c70152 0x6640f3857f016a) (w 0x1dc4013803909aa 0x7414d803300c2 0x1d7402881cf0ed6 0x17ac3b781d903a6)) (q (w 0x1d8c2cf87730bc6 0x168c3b688e10b4a 0x236c0ed81ef0036 0x15fc05a401d802e) (w 0x2a40938275014a 0x13dc51c80990caa 0x7bc14d80331596 0x236c0ec81d300a2)))) (q (q (q (w 0x134c3b9876d002e 0xe0428e894c8067 0x1a0c361836d0a0a 0xf4417586bb0d6a) (w 0x13cc03a805b0ec2 0x15bc01386551596 0x134c0198249049e 0x1db43b188e1003a)) (q (w 0x178c2d1859f0b4a 0x7bc3b5801b0bd6 0x7640e98051039e 0x5c46d81db0ede) (w 0x1a240e187648037 0x295a019c6e7003b 0x38c44a406189f6 0x2960d982768133))) (q (w 0x168c05ac0070255 0x17240b9829b0032 0x8040e381e10482 0x7bc16282c703e2) (w 0x6600d80bf002e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491069),(1,14794586003383372562438),(3,69519986937908557700620435),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,1392670),(12,97867743182878),(13,1572894),(14,15237555588269770743830),(16,1008901982431969310),(18,135252212310151),(19,1112521061436874782),(25,13909390014962683027478),(27,75566497671436164765196318),(28,623996439603093309257895198750),(30,9076870041593472958599),(39,8781474434036232470663),(40,1957918),(41,1126029664986939562),(43,4219238909606520932819894937985166),(47,12322816898391328563207),(48,41875712501565594377366083961204605096),(50,279805581965369832402776670225),(51,1013422079767593006),(52,13577312602188029493265),(53,1121515067424563369),(61,113261375783055),(62,117659959230615),(63,4280113056093288415270),(64,8781663603365007409294),(65,562183360246542081893721869434493394468886),(66,13023964328121953026096),(67,12953395367),(68,71937838563624817205108878),(69,8412584592956965920913),(72,203543699298603833271004418297796624095009789439967238),(73,1085463728873414798),(75,9187491977930661314694),(76,118209782366355),(79,15771975834),(82,1108012514208530607),(83,8412584592956965781649),(86,9298240000218438680622),(87,16778608787),(90,569507732995346904683549778058),(91,1022417732472488078),(93,824258249020907659),(95,1974465),(98,95667310641286),(104,170161290326065381124606530676063484510237),(109,12282314899),(117,1040450275608510671),(118,1040455773166624934),(122,698140965169389598),(124,1581089),(125,9224430507025579237546),(127,62478705863984033000671355911208312862),(128,9076825005596997910678),(131,75567014121684946006138910),(132,76171477229706164366983194),(133,16980541676),(137,9224430507023767224459),(138,15772025007),(143,106108308545566),(146,309521584107542001946609467440),(151,136905708150985),(152,1974446),(154,8006783227888810475654),(156,1135041810500346035),(178,32342344752912628822712334),(183,8486321995566612815926),(191,609138437166975226416785866782),(194,75566940595938870837321758),(195,136904768684215),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124806650757288),(201,95117554827398),(202,99515601338502),(208,1917155),(210,9335178537557479022747),(213,76473782579686814764138673),(218,58337090988502771592568862),(220,1035923583082487942),(221,69520872399639044158505094),(225,12618117932005862875158),(232,137450698784907),(238,1058442130840731787),(240,1053937981860438154),(242,623997346519066714172261015722),(243,1139544862251368620),(245,9335169525961721282732),(247,1490974),(249,1080994218401956011),(255,118209782366361),(269,203421664575586),(271,1139547611432984789),(284,98967724851368),(286,139104865845428),(291,247614002861602096447494873094),(294,1126026915335561391),(303,614092918550899998101013446702),(323,8855234388183685062800),(326,137451168759976),(327,2028399433919380983149711151349784),(340,1491034),(341,1573046),(347,34156139369251542462447686),(358,1108011416844623974),(360,13825917006),(362,136903627759817),(363,124808462950539),(367,9224444022774076031182),(371,8458680984928513353349666960007250),(377,113811266068619),(378,130307833077937),(379,71939277558301698439864459),(381,1040453574210543817),(383,9076811512392046551190),(389,16912859260),(398,1076488417939357864),(413,71939277558301698640953483),(417,12214476879),(436,12765709898993713274909),(443,936862535504150670),(449,6420192083717357494302),(450,9335178537559492296877),(454,1126029111405699226),(459,1126035161874030767),(461,1026944424327389391),(464,1126035162545266895),(467,15436529766),(468,3039579),(469,106114617532559),(472,2028466291749516060052333485178886),(480,123706736386205),(490,12802184519386679918606),(523,20771357877295865858465194881132445710),(524,138554908549300),(525,13577366650333239574576),(527,1666400589724794962),(532,1121521666105114777),(536,1117015867454570701),(537,430840917067679197122745573401),(552,29319808829438021958082586),(557,1878051077896093722),(558,8781442908838840983698),(565,12987016787981636993041),(587,1661872248266997774),(590,1107986124989735047),(597,132507124932784),(609,16577749159),(622,2454431560583041301546289728946210),(623,15772016794),(626,37783396483988587360682032),(628,135255904051422),(636,1080992019110232232),(638,614092617278964055144869986470),(640,1562792506373488654),(661,139104396075228),(662,41875732796355505153162021678630699180),(663,9224457533572756381866),(667,138555109974133),(675,9298276004824792498293),(676,9150593984535890436142),(690,137449289474195),(695,1026921332368310440),(707,34156139337730741036646417),(708,8892402596458196713614),(713,136355885252788),(714,68915413320611904489603206),(716,1044962120432017583),(731,9298280544712330240180),(743,137452577964188),(747,71939277553795349765021835),(749,32644945196747556865630287),(761,589328980125787104889837568134),(764,19948973322278186973741062),(765,15089733908562725388294),(768,3481969),(769,8412526040113757872262),(774,279798327856874156190974746638),(775,3481873),(777,3547409),(781,3547417),(786,240188175866838093827227697166),(790,3547423),(792,16980476124),(795,247606445894493750965576155146),(796,1071970522513064075),(801,16980475997),(804,138554908500148),(805,1135039055613829232),(806,18777515883618492049109484290443452430),(807,29319845736440270485192726),(809,1801469541252227090),(810,80273610948638),(811,9298276032309361516649),(812,12215091228),(813,75566645434563580237529226),(814,1035908187906162790),(815,1080944184179867760),(816,702641815480746012),(817,1116972981198831736),(818,1053922586415644778),(819,2028448957264014187361744988487686),(823,15052993570294320398402),(824,1008927826257715356),(832,3481935),(836,3383639),(838,1035927977034801206),(840,3514711),(842,3383643),(843,137450363265163),(846,3514715),(848,15771869323),(854,27808651518889292021841934),(856,9113777059233216716945),(857,3023207),(859,3449191),(860,3481959),(864,279807093823638639888784769041),(867,3481963),(873,106114214731921),(874,1026919683100868776),(878,3039591),(879,3449203),(882,9224425979785042608302),(886,94018714427538),(888,1125997774854389906),(889,1125997773847675018),(891,3416445),(897,3383667),(901,1126035162276806863),(917,684627416971264024),(925,1117015867252736089),(932,138548934877277),(939,15772000410),(956,783706608773414958),(958,819735405792378934),(960,864771402066083904),(961,927821796849270862),(962,963869287847886934),(963,80273610948698),(964,1008886590141939808),(965,1581105),(969,2170443156859309796560849382588430),(970,1135006073687965820),(972,37783396483988588098945098),(985,309519165923762284772831928334),(995,16107618416),(1013,8265069165717538734161),(1021,932354531118497878),(1022,6752183951195412414550),(1023,122607291908235),(1027,138553498763357),(1055,104576695564619044209549341),(1057,8781650092016033448017),(1058,8781650092016033931406),(1059,2089306092920087586909012038434833),(1060,3383655),(1061,16643981377),(1062,783720353071489158),(1064,3449209),(1065,3088753),(1067,1126036811812757726),(1071,13872496542763753201752),(1072,36574286196931022469922886),(1073,1914086473058533414),(1074,5030646720749273539747878333382854),(1075,12987016787981905403921),(1077,129204361674894),(1079,1107986125392388231),(1081,8781650092566124806215),(1082,309521583996834513706021339174),(1083,74357719601440902302064815),(1086,963850593868234838),(1087,12322888955985366491143),(1088,3514721),(1089,29319808829433623911571482),(1090,3121499),(1091,106114617532583),(1094,1139536065151606984),(1096,1076465869292830766),(1099,3449175),(1101,136905708437593),(1102,3088727),(1103,9150593984536427307062),(1104,2892119),(1105,9298028306845622304814),(1106,139104731644126),(1107,1126035162746593495),(1108,137451906941101),(1109,16778674315),(1110,16979935386),(1111,8264911540831501680686),(1112,1040432130981970062),(1113,1071985915743035558),(1114,129758144315567),(1115,16174817455),(1118,3383631),(1120,9224241332200320393383),(1121,3416411),(1122,27808651554922487624187926),(1123,1121521666105204940),(1126,15101075609),(1132,9298280544711256735924),(1133,1573038),(1134,13208413754460270542886),(1135,1616854395612954672),(1136,128649773473822),(1138,614091106047893552814687125672),(1139,8781519474430888452238),(1140,137451235877034),(1141,16712122597),(1142,135252212367507),(1143,135252212392083),(1144,1107986123713830951),(1145,8855446076609705607312),(1146,4868367632043137972941084997845134),(1147,37783212016548399215509552),(1148,12953444521),(1150,3383659),(1151,139104865837229),(1153,589330189051575192122328989834),(1154,34156139382775536759210026),(1155,1711436585998450748),(1158,14564352146),(1160,1693419986251063352),(1161,138555109056542),(1162,3416435),(1165,3800470677032324710438),(1166,1053948427355119754),(1168,8191291231260732743815),(1169,1884387),(1170,14020088509751603503133),(1171,9224444022773874122891),(1172,9224444022773874024587),(1174,1103505068840812700),(1176,16577749175),(1177,137451168759978),(1178,932341341543014542),(1180,7932924206094562181166),(1181,1080977166776803345),(1182,1135020363916157006),(1183,1108003718115410067),(1185,9224435007326000218176),(1186,1107986125593911465),(1188,609136020754357694537386868870),(1189,1040449725315760270),(1191,128656552321179),(1195,1049465171377447046),(1196,9076897081334319480896),(1200,137451235877018),(1201,801736402727526547),(1202,16040411290),(1203,977398780709625990),(1205,136904701575337),(1206,137455396626602),(1208,13356005721448725102666),(1210,12953297049),(1212,589326561757607511420547948688),(1213,8781650092566124912779),(1214,29319845736440270149648410),(1215,12987052816778924392473),(1216,1035925232752582790),(1218,123709353738286),(1219,1491118),(1220,4746393366420414700048421076123678),(1223,8781650092016033906769),(1228,569519823360496332880223518854),(1229,1121531563521876183),(1231,9076834012796655354024),(1234,623997044508981743849286828232),(1235,13208413754460270772294),(1236,15704965226),(1237,1139545961427353807),(1239,37783212016548400826384464),(1240,1139545961427427550),(1244,6420115518126182506542),(1245,1589820702147141654),(1246,36574286156395326617550880),(1248,240188175867049786649616834577),(1249,123706736386201),(1250,9187577558970112794791),(1255,123706736386193),(1256,1612380482799722594),(1258,135252212596871),(1260,36574286124867380446691360),(1261,7647057747138437357281254595821655),(1262,1612398074985767010),(1263,12953297041),(1265,34156139369260888915304480),(1268,5030646720749273539747878333522118),(1269,227055728476210),(1270,3615971714397513334806),(1271,203426093482034),(1274,1589832797848731696),(1275,34155991763778151360233489),(1276,1540281106246066198),(1277,1540281106246066246),(1278,13577348635934461657136),(1279,299616552525281459020553928752),(1280,1139547611432943797),(1281,1139548161054220461),(1282,702614870398582801),(1283,4280113056093288677446),(1288,98416425255046),(1289,70428415436174596618125454),(1290,127005875363990),(1291,71939498851661743459262606),(1292,4726370957172189611122971573862534),(1293,15906381997),(1294,9335178535359328452764),(1295,135255702618319),(1296,16510656632),(1297,16174817453),(1298,32342566145363964701524006),(1299,16616688715103144019930474951534026758),(1301,1139545961427378383),(1302,1666395640982986802),(1303,69521647212432485109850214),(1304,123158188392481),(1306,8412584591307564245127),(1307,68915892971992665942253714),(1309,8412526040113757700186),(1311,36573585126074031523758106),(1312,1126030760538923178),(1313,1860043827621675046),(1314,1139548161323139252),(1318,864790096045736000),(1319,7084360468456138932288),(1320,279807093713012229090033926223),(1321,8892118868581959295122),(1324,4868253711634366309781395281682446),(1325,864749957629435968),(1327,170157800514327138535910292742315400511517),(1328,9113556364152797864000),(1329,609138438938087858917432672390),(1330,8486466149785069477952),(1331,1661887093351964710),(1333,1108013067185733798),(1334,4990042282019698238153872857251974),(1335,968374537145409671),(1337,1058470171071864970),(1340,29319808829440770737152026),(1341,9335178535360402374828),(1343,9224444022773874507951),(1345,15033876576),(1346,1491104),(1347,589327468230286987599257255953),(1349,36574175493945280184918033),(1350,1071953480082710663),(1351,8228072112375037477002),(1353,9335178530961550352584),(1354,9187586568372216447143),(1355,623997044508981743850091872423),(1356,137450900250763),(1357,134705141162123),(1358,1067475718978773158),(1359,12987016787981905813536),(1360,13577348635934797389872),(1362,139104932954293),(1366,58829174300702),(1367,128658296299550),(1368,12765628834750780792858),(1369,9261197870742187139238),(1372,64684283645935392755212434),(1374,12953444525),(1375,1071953480082833547),(1376,16443400338),(1381,1071984816164249742),(1383,71939720343209862184943754),(1385,1121518367436062921),(1386,255044967790932805512935505942),(1387,9076843042538314203225),(1388,1125996124446056582),(1390,136905573990583),(1391,9187577558970112794774),(1392,279805582297415733729370046486),(1393,7121168354119737008158),(1398,1860035030454353942),(1402,1116991675178483832),(1403,309519165923789311318398599185),(1404,12765628834200420999194),(1405,13355924648408021327914),(1408,85772309971079),(1409,85772310077578),(1410,318534537220799876854692193471059435110414),(1411,16980541660),(1412,41873643440738937462622829682213781530),(1413,16174817449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac52281750211 0x1943b0837f0a1e 0x8ec3ac81e10e12 0x14400b81990456) (w 0x31c2f580bf0ee2 0xb142d1876d1152 0xb1c0a480f5022e 0x1ca4203802b0036)) (q (w 0xa6c054865501be 0x16943b182750bc6 0x6413b859f0ee6 0x6d401040b983de) (w 0x76c010c241139e 0x5c0e787750072 0x1db400d80bf0ee2 0x2b52060c1ef0b46))) (q (q (w 0x1d9c1be876115c6 0x14412089cf012a 0x52400d80bf0ee2 0x15fc373885e8197) (w 0x1dbc0f388e10106 0x2e406080cb03b6 0xac06f8729080e 0xb1c05480f50caa)) (q (w 0x1dcc3b1829b058a 0x169406388a90eda 0x17ac2f185a30b3e 0x7bc00c827704ea) (w 0x6c05f8771002e 0x74c3ab891c8033 0xa4400d876b0ade 0x20e0f78019002e)))) (q (q (q (w 0x1dac51b802702fd 0x92400d80bf00a2 0x93c32a8083035a 0x6a013c1ef0032) (w 0xcc07f40b9858a 0x1ca40cb81e11226 0x1d8c24e80170b52 0x2fc3b8802701ca)) (q (w 0x9ec06380510036 0x93c32a8083035a 0x2a2a019c1ef0032 0x28ac52287670a3a) (w 0x61403287610066 0x92405f87710b52 0x9c0f087590526 0x1c2410c8197002e))) (q (q (w 0x1ca43b5801b0116 0x3943b180c7093a 0x9ec01584cf0eda 0x93c32a81ad00a2) (w 0x2e40e581ef0032 0x2bb435140338106 0x524244876708d6 0x61c16384e907fa)) (q (w 0x3943b180330ee6 0x1dc4028827b018e 0x93c32a81ad017e 0x65c00b802703c2) (w 0x22c38480830396 0x1dac00c801b0172 0x227442f403383de 0x29143b289130386))))) (q (q (q (q (w 0x78414982490a1e 0x270c3948083032e 0x52426a89f70ece 0x1c2405f87710432) (w 0x1db43b580b90116 0x6416383830b46 0x16943b1801b002e 0x7bc019859f0ee6)) (q (w 0x743664065804e 0x1444543851d0aba 0x1954149805100ca 0x20c0cb81e1049e) (w 0x1d9c4e187291262 0x168c3b684d513ee 0x1dcc2d287630706 0x22c38481490b3e))) (q (q (w 0x2e410c81ef0ed6 0xcc16380bf0ee2 0x9c00d80170032 0x161407b8090803b) (w 0x184c42885af0b6a 0x1962b186d90da2 0x1d9442f844f13b5 0x1d8452287751226)) (q (w 0xe04543838b0a1e 0x1ca400e80c900ca 0x1d9c1e089c30e7a 0x5241c184d513ee) (w 0xb1c3b687730ec6 0x17ac2d1859f0b4a 0x86404587090066 0x6f401381e10172)))) (q (q (q (w 0x19540098083032e 0x64124824f0526 0x1da43aa875f0ed6 0x1dc4028801703de) (w 0x1d9a009c01b017e 0xe2c1ca87610102 0x6c05f877100a2 0x5c00980430096)) (q (w 0xdc02b40198702 0xdec1bb85e71332 0x1400d805103de 0x10c02581d503be) (w 0x1c241c080170026 0x6bc2b7401d8032 0x9e2d1827904f6 0x3a2019c11f0035))) (q (q (w 0x9c02bc2c702ee 0x1c240198761003a 0x6c0f7876b0032 0x4c0ea800b000a) (w 0xdc1624019802e 0x1dac01385f30bce 0x1400d805103de 0x10c02581d503be)) (q (w 0x6c02b80170026 0xde009800b000a 0x27e40638027155d 0x1b3434488fd0a0a) (w 0x73c0f7851f0836 0x640ef876f03aa 0xf8401b8709043a 0x2fc3b881d90eb2)))))) (q (q (q (q (q (w 0x4c3b587650036 0x9240f54057802e 0x7bc02b87750536 0x16a402381d503be) (w 0x6c05f80170026 0x9dc14382c480af 0xdc02b85e30526 0x75400d80bf03de)) (q (w 0xf8400b801303b2 0x71c0bb8240806f 0x9dc16282c701d2 0x15e2f1829304f2) (w 0x19600b8a990025 0x168c0f580390ed9 0x6c05f8771039e 0x92400981d503be))) (q (q (w 0x298a01cc01703de 0x23845284081835e 0x1d84040876d09aa 0x1dac2b7801900a2) (w 0x1dc412481070342 0x19401c81df0ede 0x7640ea83e100ae 0x2fc00980050016)) (q (w 0x16a40f780170036 0xdc1c182c68033 0x4c0ec801b0032 0x13544c44019802e) (w 0x1db400e877505ca 0x11c44a588a506fe 0x6c05f877100a2 0x77c3b780430096)))) (q (q (q (w 0x1d8c2d280170026 0x6a00ec1ef0032 0x23844824037810e 0x2fc3b881cf09aa) (w 0x4c0ef876f0036 0x743b08033002e 0x134c55682b68073 0x1db426884c905ca)) (q (w 0x15bc08380370072 0x1443b582490526 0x75400d80bf0ee2 0x1d8c2d285a90ede) (w 0x1d8401981ef0032 0x4c0ef81a1003a 0x843ba401d802e 0x171c01b82c5058e))) (q (q (w 0x169400e806504ee 0x2fc0f780190ec6 0x4c0ea81d90036 0x71c0104019802e) (w 0x1dd413b82c5058e 0x76405f85c70526 0x167c00b801303aa 0x6c00c877303de)) (q (w 0x4341f680e8803b 0x72c0e3818704f6 0xa6c16282c70ade 0x742f780218b3e) (w 0x11c00c87730b3e 0x4c002800b03aa 0x7bc00b80510036 0x171c14d40138ed6))))) (q (q (q (q (w 0x340048664802f 0x2ba00cc823001e 0x240c5401b83a6 0x243c1401d801e) (w 0xce3f7800f001a 0xa6201bc24b04ed 0x33439940398b8e 0x33c3dc404381b2)) (q (w 0x1c62021c0430e5e 0x42028c15302ae 0x17ac0524057801a 0x2a6c4b1818880cb) (w 0x9dc13c80290336 0x4a040c25d0bd6 0xad40094083855e 0x15bc46082768123))) (q (q (w 0xb1455e822b0066 0x2962f585e70fde 0x2e60bd82310591 0xb443e780a50f39) (w 0x2a72052c0830122 0x76414c40c18366 0x32e093829a8193 0x16fa066c44908f9)) (q (w 0x152c2f740d9885a 0x3ce0ba82c681cf 0x1d8a066c3950199 0x7dc28b40f58086) (w 0x2a3450840f783e2 0x6cc50a8277157e 0x2a5412e8a9681ff 0x42655f8a8e820f)))) (q (q (q (w 0x3da08ec0dd10f9 0x14b42b8411f808a 0x4b60d881088247 0x21ba099c1d90d2d) (w 0x1cc49a41598bd6 0x16fc36f89ee82bf 0x25f421e83fd0d32 0x58e2f5811b076e)) (q (w 0x1c820b4c075042d 0x5fe49d8713070e 0x40f782b30f95 0xb140f8829c8303) (w 0x64654d800c830b 0x20e20c2c5e70309 0x11f423d83950802 0x6b62f388aa834f))) (q (q (w 0x6d60e982270425 0xf8402180d30e51 0x6de2f589d481a7 0x42a00ec00d0039) (w 0x4aa0e0c4af095a 0x62a0e4c00f001a 0x7360db8299035a 0x29120f1ca430d45)) (q (w 0x145a0f7c10b04ba 0x17b42f381df067a 0x7e60c4827683eb 0x24ca0fdc009001a) (w 0x27d454f420d8bce 0x112438b421d870e 0x7414f42218e4a 0x72414f42238daa))))))) (q (q (q (q (q (q (w 0xa7211ac5e7003a 0x179c4b0423f83aa 0x9460028b008497 0x8d212bc56f002d) (w 0x179c11f42358daa 0x240078056847f 0x17ac36a81fa80af 0x7e60c681f883f7)) (q (w 0x732065c24f0195 0x4e42df41cd8bce 0x17b42f3865a84b3 0x7be2f381ee84c3) (w 0x9963f9851f0fe9 0x34004800f0cc1 0x24007865e84cf 0x11143374269801a))) (q (q (w 0x1124406426b888e 0x126c48d426d906e 0x5443a2427f85d6 0x48419984408503) (w 0xa0e44285d08243 0x72142c1290f01 0x56c383428783e2 0x66c53d428982a2)) (q (w 0x7ee00781fa8517 0xa460cc819b0481 0xa261448a050e11 0x2b2149c0bf0159) (w 0x5943d042958122 0x1eac3a0870d00c6 0x4c04887a30f3a 0x236c4ba82c702ee)))) (q (q (q (w 0x179c16f823482cb 0x3da0c7c18f0bda 0x9240c781d70b9e 0x17b42f3847303fe) (w 0x261c0b28975058a 0x21c13d416591b6 0x59423985eb01c2 0x24b20b2c8db130e)) (q (w 0x3dc2f085dd0672 0xb140bb824103ee 0x3de2f685e7058e 0xe40d5824502c5) (w 0x2443ac87410f42 0x3dc0f882910292 0x9040fb85e10886 0xb1c0bb8131058a))) (q (q (w 0x179c46d816512ea 0x4c6048879e81ef 0x3de0b2847101ee 0x91453c81630a91) (w 0x23bc0e6811b0896 0x2443ac87410f42 0x1b4c14484710bd6 0x236c4c3897501ee)) (q (w 0x594238813102ca 0x3dc04887a281ef 0x4c60e585b681ef 0x3dc0b1c0910525) (w 0x55c39840f791b6 0x5b4394416582ba 0x3c51d416d82ba 0x5de4128268801f))))) (q (q (q (q (w 0xe2007c809001d 0x7042b78235803a 0x15e38d805684d3 0x4c2144ca790e89) (w 0x9c08341318332 0x56c0b587288543 0x1c240ab870482d7 0x29e43f4415782d6)) (q (w 0x1b520b5c7e70e8e 0x21cc1f442a39442 0x168c2a684e8854b 0xac6045899e855b) (w 0x252215bc5a30e15 0xaee13d83fb005a 0x219215ec3ef0999 0xbf416689e905f6))) (q (q (w 0x92437242bf8962 0xb6c19188d88583 0x267c12485b709f2 0x151c42f88208587) (w 0x9240bb8af50ade 0x3400485948593 0xb365018a7a8013 0x21e13b8087133d)) (q (w 0x15ba158c23b0561 0xb1413c827b038e 0x77c05a42cf8382 0x7dc12040b58536) (w 0xb4e14882c485a3 0x28b216ec02d0371 0x132216fc8330c96 0xbb62d181af0396)))) (q (q (q (w 0x792133c74d04cd 0x1bb217cc2c503ae 0x15bc01c829b000e 0x1e0e085c71446) (w 0x167c0c3810d059d 0xdf40bf42fb858e 0x151427442fd8702 0xc0e1ab894e8603)) (q (w 0x9da052c46f0149 0x98c06943058b3e 0x8fe094823e81a7 0x21da183c821145d) (w 0x1724089430d8aaa 0x64625781908227 0x4b20b4c55702d1 0x2ac4b1412d8bda))) (q (q (w 0x3fe2aa80fe8157 0x2392084c5ed0211 0x66c1c2430f8956 0x60e0c186368623) (w 0x2a5a15dc5a50575 0x171c0d5431391d6 0x41e47581068357 0xafa091c4ab0245)) (q (w 0x179c01042bf88e2 0xc362d1830c8043 0x4c207fc5a301fd 0x168415f41318b3e) (w 0x860c28020857f 0x144c14c84ad0da9 0x7c44b2431591d2 0x147c4924317858a)))))) (q (q (q (q (q (w 0x5dc3ca854704ce 0x24f442f43198032 0x20b218dc7f50fe2 0xa7a16fc83905be) (w 0x2a2c32f431f831a 0xc8639580110cc6 0x1c5438b8a3f0e45 0x8d636a8234864b)) (q (w 0xdfa199c4d513ed 0x78219ac37d11e6 0x147c40c41e183e2 0x230c48a82e6866f) (w 0x16bc259857685cf 0x1a24381885113f6 0xce61db86f50df6 0x1ea219ec6011541))) (q (q (w 0x3a44ff802b099a 0x9ec4e1824f048a 0x1eac2c0851f04ee 0x72c3d680ad0f5e) (w 0x86411588a3038e 0x1e8219fc1a10332 0xb120e1c6890386 0x217a19fc091067e)) (q (w 0x97c1a2caa110a6 0x1eac3d485810a3e 0x8ac45187ad0f5e 0x168c16281990432) (w 0xcfe0488263067e 0x33c42f81c30dcd 0x1cb43d48759080e 0x1e7c2c089c3055a)))) (q (q (q (w 0x228c3d680ad0f5e 0xcfc0cc80910456 0x6a42a888b28387 0x70e0e182c4867f) (w 0xce21a3c24f0319 0x151c00783190802 0xc1e11283070f0a 0x9d42f180dd0de5)) (q (w 0xc1c40a431984ee 0xc1e112856f0492 0xc6610081d90631 0x18c3f3840102d5) (w 0x5ae192817f0c4a 0x206c40c87eb09c9 0x17cc063816b103e 0x94402482790082))) (q (q (w 0x178c2f281170256 0xc6406d8299052e 0x201c1188219060e 0xe54042416b8026) (w 0x20e441a8723034e 0x5ac40e8805107a 0x5f410c8231100e 0xcd2042c2310292)) (q (w 0xac0b5c31b159e 0xc940a380e900c6 0x31c14d81170152 0x80c13b82750bc6) (w 0x1cec10081d9040a 0x2ae413c41a78026 0x36c14c85e304ee 0x214416481a7060f))))) (q (q (q (q (w 0x11ec35786a70c5a 0x49441041a78e76 0x15bc29b8829104a 0x18c0b54125848a) (w 0x1a9c3168851028e 0xac17e847f0d5e 0xa6c08b80a901d2 0x9dc13a85e3018e)) (q (w 0x8040ec82050406 0x9b41108125060e 0x4c39d8219034e 0x147c2c0834482d7) (w 0x207c40d8819102e 0x5ae10c873b02d6 0x20e441a8af70e45 0x1cec0b5881d107a))) (q (q (w 0x894118808502e2 0x70c16281490432 0x208a042c091015a 0x13f2092c56f024a) (w 0x5ae2d181b30aaa 0x2b40e181a1010a 0x76c18a40858122 0x8940d3c5510b92)) (q (w 0x70c4918221858a 0xab40428091015a 0x86419e4085810a 0x101c42f82c50dde) (w 0x1ea439685810a3e 0x1ebc3d587b10f3e 0x2a413a426d8f5a 0xa6c10081d90256)))) (q (q (q (w 0x36c07442c98532 0x9dc13c81b10402 0x194a17ec2c90bc6 0x49417e40038006) (w 0x9b41628abd0432 0x5e40ba81c30122 0x15bc17e4307810a 0xc1c41382c5157a)) (q (w 0x5d40e1809104da 0x1e72136c08502f2 0xbe408b854f108e 0x1cb412080cf0eae) (w 0x17243cf870d0f52 0x8843cf872d080e 0x8843d78013058a 0x524048892304da))) (q (q (w 0x2140bd81790386 0x1ec421987408443 0x1e7c39687af0eb2 0x88415681a102d6) (w 0x244042817502f2 0xc3a042c0bf0386 0x214163406180c2 0xec12a8182810b)) (q (w 0x14142e985b1037e 0x1bdc42884b70a06 0x1b3c368884911fa 0x126c2c0855f0d9a) (w 0x1ea43d584d50a3e 0x1eb43d287af0f62 0xee16282190122 0x23c2d880fd0b5d)))))))) (q (q (q (q (q (q (q (w 0x1b64368861310a2 0x1e2c07ec38b00d2 0x5240bd870d00c6 0x3f20c1c58109aa) (w 0x60c16341bf80c6 0x1ec43d680ad0eb2 0x1ebc39687a90f3a 0x169401d8a1f0122)) (q (w 0x4a40fc4183810a 0x26413b8201052e 0xa8a0e1c5a514de 0x5f40e18249024a) (w 0x169410c822b0462 0x2bd20e1cabd058a 0x8144748299024a 0x88611582190bca))) (q (q (w 0x21212ac0630f65 0x13920e1c1830386 0x21d43fd874f089e 0x237c46e426d85ca) (w 0xb94136882b09aa 0x9b61bd837f0702 0xbe626a8a671541 0x1fc438e82551015)) (q (w 0x6fa17cc51f05f2 0x1fcc38f858109aa 0x9b417c882b0e72 0x158c42187f8837f) (w 0x12dc42486cd00d2 0x20c432b87250936 0xa034c1bf106e 0x51c16f80a300ba)))) (q (q (q (w 0x1ad4316891505ce 0x20ec3f2878f0d7a 0x18c20b405d9066 0x12ec172837f0fea) (w 0x126c129844f00ba 0x1d443908177101e 0x20ec3258833105a 0x4ac01a804900d2)) (q (w 0x81c1008297022e 0x26413b80c70346 0xf84131812504f2 0x17610c80130b4a) (w 0xb9420d86b30975 0x1a61bd837f0702 0x12403482550fed 0x68c1038201052e))) (q (q (w 0x29bc04c82770cc6 0x1c8c408849b0ade 0x20f441c882f106a 0x8ac110805d104e) (w 0x4c04285a50432 0x5ec0a48183157a 0x289a02ec1c302ea 0x51c046887f0232)) (q (w 0x16143168613117a 0x158c07e86d90d9a 0x1e4a051c0630716 0x17416241198236) (w 0x1544274405d858e 0x16940c1805d024b 0x126c03f405d810a 0x151c2b7882109aa))))) (q (q (q (q (w 0x6a457a801902ee 0x924122803b157a 0x1694070827b0346 0xee042805d03fe) (w 0x6e401682ff0529 0x1694070827b038e 0xb2c0bc8294805b 0x17401d8125005a)) (q (w 0x205a016c0850b4a 0x5d439b871d1516 0x13201dc17102e6 0x154c15f405d8652) (w 0x11641538a5e80ff 0x183427288f708ae 0x13841c585810a3e 0x18c162821901fa))) (q (q (w 0x160439687590e1a 0x1e6c3ce89c302f6 0x2b43a087a50eee 0x1fc0a480910f56) (w 0x21401682ad0342 0x2443d6407f8616 0xbb407f407f80fe 0x68403f816b0aaa)) (q (w 0x1fe163802d055a 0x1fc16381750529 0x3f611580fe80ff 0x5ac0b9c2ad0341) (w 0x1fe03f802d01fa 0x1fe03f80910f5d 0x3f40d9817309f9 0x1fc2aa80850b4a)))) (q (q (q (w 0xb12016c0bf005a 0x171c03fc2c10356 0x152457087a2810b 0x6f405140fd8f3e) (w 0x1d04396870d0482 0x3f40ba817902f6 0x1e7416780c70026 0x1e940a485e91356)) (q (w 0x1eb426a879b0eee 0x23fc16282190f5e 0x3f60168091010a 0x8ec04580b50629) (w 0x1e8c4fb870d13be 0x13540a489230b8e 0x23fc3d787ad0f52 0x46c46240b58432))) (q (q (w 0x177c3d08443076e 0x1cb41698593019e 0x5ec4c287410026 0x97c05a817502f2) (w 0x21416280fd114a 0x98c048879f0f52 0x2d601681c10b8e 0x5f435083210f11)) (q (w 0x1c3426a80a281fb 0x1cb43ce87590e82 0x1e943bb879b0f52 0x6f404887ad0f5e) (w 0x147407e824102ea 0x38c15882d3047a 0xb3c06380e101ca 0x23fc0a481c10432)))))) (q (q (q (q (q (w 0x169445280850a9e 0xb1c162802d016a 0x14ac09b8006810b 0x15bc16380170582) (w 0x7042e3831104d2 0x1e01680851616 0x171c0d5820511d1 0x1fd42ed880e810b)) (q (w 0x1fda051c8031066 0x20d440887230d82 0x20b2051c0a3068a 0x2484051882f0076) (w 0x4dc2f0851d05ea 0x864074873b02fa 0x171c166857f0462 0x1004199403b8152))) (q (q (w 0x197c32e86630022 0xec06f887d115e 0x8c410c814903fa 0x2a447481d9039e) (w 0x5c2e388c104ea 0x8ac112856f0356 0x4601681c1000e 0x15bc00881750591)) (q (w 0x7042e382250456 0x46162802d000e 0x23fc0d3822b067d 0x229404282c48077) (w 0x216491803b0b4a 0xec0428011058d 0x22dc01680071246 0x25144cf4007800e)))) (q (q (q (w 0x15f447884ba8023 0xfdc1fc83af05ca 0x26c403f403b8b4a 0x1c01685c70b46) (w 0x1fc2aa88a480ff 0x2fc01680070b46 0x1fe1278098800f 0x11aa042c45501a1)) (q (w 0x2a456c409982b6 0x80414c40a381d2 0x2a3405140b584ee 0x3f62b780b481a3) (w 0x236a0b9c1a9157d 0x5b43ae4183800e 0x2143a2416582ca 0x1f5c3bf87df0fc6))) (q (q (w 0x1c415240858f9a 0xe5437387110d12 0x22444de885f0702 0x2b8426a85810f9e) (w 0x1f6c3ef87e3019e 0x7f415787d10e62 0x11d439d80070026 0x5b600381650306)) (q (w 0x26f4448898f0f9d 0xb940b281a793c6 0x1e6424d88610652 0x104c26a851f0b02) (w 0x1f6c3ef87e30fba 0x49400982af0e62 0x1694003818303fa 0xb940d3416d82da))))) (q (q (q (q (w 0x126c28f88610652 0x1f7426a85810f32 0x20c0d3c7db0fc6 0x1f7a0d5c12503fa) (w 0x6ae0d581bd8106 0x27c0f2812708b9 0xabc04281a703b6 0x236c0fe89230026)) (q (w 0x6f40d585e30bd2 0x172042c00711b6 0x4a4036879900aa 0x1e043ee874503b2) (w 0xabc0a887db0fc6 0x23bc09280131462 0x27e43e9405588ea 0x1b9c34485a50fa2))) (q (q (w 0x1f8c26a85810b5e 0x4c157813f0fb6 0x236c0de808500aa 0x281a02ac16d000e) (w 0x160424d82e5075e 0x3841fc83f709aa 0x1f443ed87e30fba 0x1760928013055e)) (q (w 0x6f402e808314c1 0x1541fe840111b6 0x1ff202ac16d000e 0x171c56c405d81c2) (w 0x21244e88216810b 0x126c19786a31122 0x220c22587dd12fe 0x1243a287d301f6)))) (q (q (q (w 0x21408b81290082 0x13540fe85c703b2 0x28440548016810b 0x2772042c0850f02) (w 0x126c35183fb1092 0x1f744bf87d1075e 0x3ec2258a7908a2 0x4a402487450fa6)) (q (w 0x171c0ec88ad022e 0x23b43c0413f89aa 0x5943988085027e 0x112c3274085800e) (w 0x17cc02488ac827f 0x2b840b6c7cf00e6 0x1f6c0ec8013019e 0xa243e941a78fa2))) (q (q (w 0x6ae00b8117024e 0x1f440d38781049e 0x59404285e90b4a 0x21600387db0e62) (w 0x2b840ec889102d9 0x38406e87d10f02 0x5b63ed81fd018e 0x1f7423d849b03c5)) (q (w 0x1d143e980fb0896 0x68c45681290092 0x1c420d3c1d90b8e 0x85c10c806d13ee) (w 0x69c13d85e9157e 0x6ac3e841a783b2 0x69c3c0824f00fe 0x1e020b6c7db02da))))))) (q (q (q (q (q (q (w 0x32e2e381330196 0x1f6c26a816d0109 0x6944564085800e 0x9ec12481a9149e) (w 0x1cc407083f704f2 0x10042098a610fa2 0x4a099c5c707fa 0x1d14099808502a2)) (q (w 0x21649180070196 0x104c3e881ff0e61 0x20c04241338802 0x1c0de80550306) (w 0x22b40ea825680ab 0x1d140938284810b 0x62a0b6c75d02a2 0x69614e829b049e))) (q (q (w 0x1d7208ec0e10239 0x16941fb41a78502 0x2a408e872a8357 0x6f62ab837e823b) (w 0xa7a02ec05d0e55 0x7e20dfc1db049e 0x57439e41c38b4a 0x19520b3c1a702ce)) (q (w 0x69e3c0815d82ba 0x1f743e98af90f9d 0x5b4093815c83ab 0x212c3f0415d82ce) (w 0xa7202ac055000e 0x29e20b6c5c903be 0x1f443a284010236 0x79600381e3855e)))) (q (q (q (w 0x11ec2fd82e904d5 0x27e406b80d513f6 0x1dfc3ed87d10802 0x220434887cd0fae) (w 0x1f8c371841e81ab 0x32c06a83b70936 0xabc3ed87d10fba 0x35601a800711b6)) (q (w 0x3446d822f0425 0x24a429780bb095a 0x15142e481df0a26 0x15400381e501aa) (w 0x1f4a06ac9230026 0x1c06a80d7855e 0xe6402c40d58026 0xdec02680930452))) (q (q (w 0xcbc3e7807305e6 0x1360ec854b0652 0x1b7c01d80e10e61 0x1a641fe84130d72) (w 0x13421f88830d36 0x1f7424d844b0236 0x5b415787db0e8a 0x4c02a80070306)) (q (w 0x12c17b403b81aa 0x1c0c10d82968097 0x136224847b0d46 0x1b8417281a310c5) (w 0x3842bc83f904f6 0x104c0998731048a 0x1f8c2c0804d07fa 0x1f6c3ee80cb0936))))) (q (q (q (q (w 0x24a026c5a5055e 0x1c026405980da 0x60c0ec80d50026 0x169402a83010076) (w 0x1c06b403b81aa 0xee01d804d8026 0x160423d82e70d49 0x1f743f18133076e)) (q (w 0x1fc0e140938fa2 0x93c224809281ab 0x1c04187810fc6 0x32c0f180128127) (w 0xec04980070106 0x24e01d80d50306 0x17240df81db063d 0xec0c180930197))) (q (q (w 0x29b44a4403b809a 0x24e1178172809b 0x152c11781a90421 0x5b60e881a481af) (w 0x1f3a0b9c25d0bbd 0x78c3e941a594ca 0x13720dfc0830026 0x16bc15383b3065a)) (q (w 0x241c4be843f04a6 0x1f7452687450b02 0x1dfc3ed87d30fc6 0x1bdc35186950f9a) (w 0x11ec35388510d4a 0x294c00982af0e92 0x2c02381290126 0x152c01d8117000e)))) (q (q (q (w 0x21f20e1c0550306 0x6fa0e8c7871612 0x74608b81d1024e 0xec00381c301aa) (w 0x38415787308387 0x6fc2d283f70026 0xff401d80070252 0x6aa0f1c1c30826)) (q (w 0x1c0f181d1023a 0x104c20083fd0076 0x20c099411d8386 0x11c0498a530ade) (w 0xefc1de805d05c2 0x1004209811d0162 0x152c01d80070386 0x352023c0550306))) (q (q (w 0x1c0e885c9124e 0x1542a285c9124e 0x11e01d8923008e 0x6fc46d85a501cd) (w 0x24e2e3812900bb 0x1c04980830f01 0x24e023803b00aa 0x49c00385c700b9)) (q (w 0x11c01d80550126 0x12402085f28077 0x59c094815c808f 0x28c40ec805880bb) (w 0xb8a049c475000e 0x23bc3588431079e 0x20c08887d900fe 0x52412780b301ba)))))) (q (q (q (q (q (w 0x2f406e84751462 0x24c0b38165034e 0x1c02a803b0306 0xee01d800700ba) (w 0x1a02ac0d301e9 0x1443b3405d8bce 0x1d72028c1570e6a 0x24e3a287310296)) (q (w 0x2ac2058c1550e4d 0x2c2059c51f0506 0xcdc40d40b1829e 0x34e1978970817b) (w 0x1f543a5814f0ecd 0xb6433840d582ce 0x1ca40b0873c81cf 0x1742049c0930162))) (q (q (w 0xe244e040b184ca 0x4a4093878281eb 0x3611f800c8223 0x199a07ac15b01e9) (w 0x1bc401c411d865a 0x29bc071818a824f 0x9ea099c5a504fa 0x32080c1010352)) (q (w 0x8c10b414b8176 0x53e127826f031a 0x1d6a027c023009d 0x16fa021c04300aa) (w 0x88a02ac5eb0912 0x171c49941578392 0x25ac4b384cc82b7 0x152c2c4415d89da)))) (q (q (q (w 0x59e0c3800682c3 0xf6412d810f0185 0xa6c01f813d0276 0xfe094800b053a) (w 0x752061c5cf00a5 0xd8c0a081450a02 0xdbc0a181d4821f 0x1a3c34586811186)) (q (w 0x43e1b1810f07d6 0xbac27f832f0eba 0xbc04e811c8277 0x142409089110062) (w 0x230c37381050206 0x1a2c344861b0d8e 0x27e44f686930d1e 0xc60a980cf076e))) (q (q (w 0x62204ec5a5127d 0xaac46d81b100fe 0x146c06089228207 0x1f740ed88b50202) (w 0x179c3ec8329065e 0x6c40b440c18bda 0x74c11f801b0326 0x17ac13d401b8bce)) (q (w 0x1f6400d8100820b 0x4762f582ab11b6 0xa6446d81d90205 0x236c3ec81a90ade) (w 0x1e0209ec5e70556 0x40410b80230ffe 0x17b42f588db0fb2 0x50e155813d013a))))) (q (q (q (q (w 0x7640c580e504f5 0x236c09e809d0286 0x250a09ec5eb0556 0x30407a84430892) (w 0x1e0403780e50e22 0x27454e87ff042e 0x17ac2f382ab0eba 0x74c23887cf0bda)) (q (w 0x6d2037c8db027a 0x112c07a871100da 0x304081823f0e8a 0x17ac15588db0eba) (w 0x4f423887cf0bda 0x3240c9409d80de 0x6c404e80e304de 0xaac46d813d00de))) (q (q (w 0x2c0c14f406f8bce 0x179c0e9801b0192 0x624054824a8037 0x9bc00d8a4d0362) (w 0x1f543e9806f08e6 0x27615588db0352 0x4fc1fe840112b1 0x6440a5874501aa)) (q (w 0x9bc00d809d03b2 0x1f442f587d9018e 0x1f543e9806f08e6 0x6e15588db0352) (w 0xedc351849b13d5 0x7d412288670fba 0x7dc06487df0e22 0xbcc0808161036a)))) (q (q (q (w 0x236c3ec81d900e6 0x17b42f585e70556 0x1d14225806f0fa2 0x23b40c4409d823a) (w 0x6cc3ed801b013a 0x17ac15588db0362 0x1f543e9806f08e6 0x5a4039818c8037)) (q (w 0xf9c4508098813b 0xedc20187df0e22 0x293c398822f045a 0x9240a781590212) (w 0xaac46d875d1422 0x31c03787d10bda 0x4143e985eb04ee 0x11cc00d86390556))) (q (q (w 0x17b446d87d300de 0x2a414f401b8faa 0x1664532406f849e 0x1a041b6409985ca) (w 0x1bc13c40d58d1e 0x116c33e40e3849e 0x694060836f076e 0x1ffc06481b304de)) (q (w 0x17ac2f382ab11b6 0x11b43e8846f014a 0x1d1408d801b0fa6 0x1e040ec814b0183) (w 0x1d743ec88ef02b2 0x1f4c2f582ab11b6 0x9e40db80a28193 0x179c15588db0492))))))))) (q (q (q (q (q (q (q (q (w 0x40600d846d0bd6 0x38e2f585e701c5 0x1d743ec800d0181 0xf43c0400d8fa6) (w 0x40452780e3001a 0x17ac15588db0192 0x734155400d8bda 0x3061db813a807b)) (q (w 0x1bc0ed80c98fba 0x19413c87db007a 0x18c38881b50ade 0x1d743ec800d00b6) (w 0x17ac2f382ab11b6 0x11b43e880a50bda 0xfaa006c01b0fa6 0xedc1c5806301aa))) (q (q (w 0x31c04c87df0e22 0x9ec0e5822f045a 0x1f4c00681a90212 0x6c23680a50fa2) (w 0xaac46d875d0bd6 0x1f7c1c58710801b 0x76c19f80d7045a 0xdbc1b6832f0fba)) (q (w 0x29ca00dc2ab11b6 0x9ec0ea89310226 0x225c1f580c70282 0x6c33e867f1186) (w 0x236c0d483b70eba 0x3fa00dc3630556 0xf653280990396 0x21ac3ee832f021d)))) (q (q (q (w 0x1d7401e801b00b6 0x236c0d487d1076e 0x240c0de401b8556 0x342032c2e5007b) (w 0x2acc127827501ba 0xf403a82030f02 0x244448800d03b2 0x236c0d4801b0f9e)) (q (w 0x36c3c040998556 0x236c0d4816902be 0x1f3c04c80d18556 0x15da04cc2e50036) (w 0x1ae448a84b50b5a 0x1a3c34584070062 0x3743f083eb0e62 0x9d424d859f018e))) (q (q (w 0x3fc12787db04ee 0x1d410187110f02 0x1f343bf87d700e2 0x73c15583b70eba) (w 0x236c0ed87dd03b2 0x15f436e89a68063 0x9d42cf82450fc2 0x1f7c015849b04f6)) (q (w 0xc3411783090fb6 0x2b2c10a8acf007a 0x1f740d080990062 0x224406881d903b6) (w 0x2441db801b0f9e 0xaac46d81a9001a 0x168c268401b8fa2 0x6e00d87d28063))))) (q (q (q (q (w 0xe2c17284970ac1 0x22d438885990a3a 0x1b410c81cb1246 0xcfc494805b008a) (w 0x6a42e4855110d6 0x35c3ef815f0f9e 0x11615588db03b2 0xbc05083c50ccd)) (q (w 0x15f42bc856106a2 0x1b340a3808d011e 0x22f43168613122a 0xbe0a986850cfa) (w 0x18340178a5b06d5 0xe2c0a9849b005f 0xbb402d87110fb6 0x84410b8219045a))) (q (q (w 0x1d743e6877f0fae 0x57c3e780350352 0x236c0ec80d70fbe 0x54c01740718556) (w 0x8b438880630716 0x1f343bf87d70432 0x57c3e780350eba 0xaac0ec80d70fbe)) (q (w 0x236c2aa87db0936 0x83c020816c805f 0x68403885e5005e 0x1cc40ec80450fba) (w 0x31c07280e10f02 0x1fc13b827b048a 0x236c0d4801b0b4a 0x5b4155401b8556)))) (q (q (q (w 0x1932017c8db000a 0x89c3ef871100c6 0x9bc2b7820f14a6 0x4a43a280930532) (w 0x1d743ec802f0082 0x236c0ec800b0556 0xaac07087d3018e 0x22c43ed40458036)) (q (w 0xedc017813b0082 0xaac02287d10fa6 0x17e2017c8db03b2 0x15f417781e90776) (w 0x1b7c25d8afb0a06 0x1a6c34c86b90d8e 0x1d143ed81a3107e 0x10409488b1042e))) (q (q (w 0xaac048875d0f9a 0xcbc46d81d9006a 0x76404482aa806b 0x5341ea404591b6) (w 0x1f7a038c11b107e 0x84410c82290f66 0x2ec526829704de 0x1b438880710e8a)) (q (w 0x1f4c01a804500b6 0xbc2f285c70fc6 0x76400d82ab0eba 0xa5a017c0c711b6) (w 0x18c03840358252 0x34c3ef80590e22 0x1f4c41f869b0d8e 0xd43a280390fc6)))))) (q (q (q (q (q (w 0x7643ae802f048a 0x1f8a017c0c711b6 0x214388822914b2 0x16c020806d0ade) (w 0x3fc45882770432 0x126c3ed85a30366 0x6c15587d9005e 0x85a017c8db03b2)) (q (w 0x9bc2b78211023e 0xd62a885c903b2 0xa7c02080b7124d 0x1f742e48551006a) (w 0x6c15587d9005e 0xa62017c8db03b2 0x1f4201ac2790bc6 0x1161d783b70576))) (q (q (w 0x1142be83a90881 0x3ec3ee849b065e 0x3408b80490fa6 0x285449187db06c6) (w 0x7640178035048a 0x140b682ab11b6 0x9fa02cc2ab11b6 0x1f740d187d1008a)) (q (w 0x172413d804d0fa6 0xd412280590bc6 0xaac0178a150fb6 0x2c0028363001a) (w 0x1f42017c8db03b2 0x248c03f8a730192 0x6c40d987810fb6 0xbc1b182ab11b6)))) (q (q (q (w 0x1fc0728780808b 0x1f6c2aa8030809b 0x21ac3ee81a10182 0xaac46d80230056) (w 0x30406587dc80b3 0x2a413b85a30fb6 0x1f4402c87811422 0xaac46d8045009a)) (q (w 0x3043e84059805e 0x9ec53987dd0b4a 0x28543ed80451246 0xd8c15588db00b2) (w 0x1f52017c7d3005e 0x90c0a9839f08fe 0x1f7a022c3810e22 0x1b3402283a313fa))) (q (q (w 0x1b2447e84071102 0x126c2cf85090fc2 0x15bc19487db04ee 0xc41c087310432) (w 0x2a340e781d3037a 0x1d4015892101be 0x1d743ec81b102d2 0x22443e7801b001a)) (q (w 0x1343e88091005e 0x236c15581a10fba 0xdc2f1816c808b 0x236c52782ab0402) (w 0x16a403040598036 0x255c105803c80b7 0x1f842cf812304ee 0x1f3c00d800d00b6))))) (q (q (q (q (w 0x74c048802f1122 0xf615588db01fe 0xfac2be82f10005 0x1a743e983b70242) (w 0x1b1436488970dbe 0xf43ef851f0a0a 0x16407f87db0936 0x1dfc0e78a4f04a6)) (q (w 0x1d7415982ab0f9a 0x1e0404d87dd0fa2 0x236c00d80170fc6 0x5e44d88c48007) (w 0x2844054800301b5 0x13406380450f02 0x13c3c040038556 0xc2e481db00de))) (q (q (w 0xbc44882ab11b6 0x12414b40038122 0x1f8c0d187df00d2 0x1f8201ec7db0936) (w 0xfbc3ea81870076 0x25ec0de8a13073e 0xf40028049008e 0x6c01c84e90fba)) (q (w 0xaac458826f04e6 0x1cc1798219042e 0x224400188db03b2 0x3401787cf0122) (w 0x1cc10b826f052e 0xaac46d800303b2 0x24401788910f9e 0x1f842c089fe8007)))) (q (q (q (w 0x1f743f181070a3e 0x17bc50f87df0b8e 0x9142b7827102c2 0x6c00687d9006a) (w 0xaac0018a150fb6 0x1cc10b82f30432 0x224446d81d90f9e 0x62201ac091005e)) (q (w 0x9ec13c81b1049e 0x63413881688077 0xbc3e78299049e 0xc01a803b0bc6) (w 0x289201ec2ab11b6 0x82c2f9832900ca 0x126c13a81a30362 0x76c0e987dd0ade))) (q (q (w 0xec2d2803d039e 0xc50a87db006a 0x6c01787cf1122 0xaac46d80910fb2) (w 0x94414e4003801a 0x6e0d08030801b 0xe32017c5c910ad 0x6bc0ae40318b92)) (q (w 0x153c18140358b3e 0x123401dc37d06ee 0x1161ab8340807b 0x1360b281550fa9) (w 0xb2a001c0830005 0x285c10a404f82f6 0x8ec02740598bda 0x121c50d85e0809f))))))) (q (q (q (q (q (q (w 0xda02dc5e7058e 0x15bc0ab81271182 0x17ac2f3805b0382 0x24ca01bc0f311f2) (w 0x179c2ef81db12da 0x1840218b0480c3 0x5d40bc80630e86 0xd0c1548149090e)) (q (w 0x2e401b8a850e1e 0x29400982b308da 0x23e407e82c4806f 0x18655e85eb0bce) (w 0xde01b81811052 0x9042c981cb030d 0x12240bd85df05a6 0x179c16282c7090e))) (q (q (w 0x1ec44c28987017e 0x1ec402d8091006e 0xec201bc091006e 0x230c340836900be) (w 0x189c315832b0662 0x18c0a386ad0c1a 0x1c3408d844f0716 0xf040bd80cf0e82)) (q (w 0xb1c39682190292 0x29400988cd058a 0x11b43cf87a1006e 0x1ddc3d280bf0f5a) (w 0x2afc03c405b8122 0x13c09688e70352 0x423785ed0456 0x182027c05b006e)))) (q (q (q (w 0x14dc059405f833e 0x113c00c88eb0236 0x3c0c7815704ce 0x13c079805f02ee) (w 0x172c000805b157a 0x4c05280bf006e 0x623785eb0bce 0x2902007c32f01e9)) (q (w 0x3da00cc1d3044a 0x162c1cd403782f2 0x72027c4910bbe 0x74c53d825d11f2) (w 0x66c2c68a7a803b 0x171c4b6810a80b7 0xc40148a1080cb 0x26ec23f403190d6))) (q (q (w 0x122c19340698806 0x1aa2036c48d111a 0x1c6046847f0c1e 0xa642b78abd0005) (w 0x1e62e381a9104a 0x80403fc2c50005 0x221c06d407980f2 0x167c08382788107)) (q (w 0x1e40018061000e 0xa03cc8250366 0x2261248085946e 0x1a046c0070005) (w 0x23e182827d0bd6 0x924049ca370589 0x2094001808f049e 0x214107407980f2))))) (q (q (q (q (w 0xa7414c88250082 0x83c51a8002811f 0x9bc0478a110046 0x209403782990492) (w 0xb4001406f80f2 0xb603785e70b8e 0x4cc06e85e30145 0x8c508865f04ee)) (q (w 0x1be03c81d90416 0x222046c5eb0119 0x8540468277049e 0x1be016806f104a) (w 0x6c432f80830005 0x1be01681d900de 0xb4037820500fd 0x197c0418276805b))) (q (q (w 0xb42cf80791422 0x9dc47c856e80df 0x209455e806f0052 0xc016859f00f2) (w 0x1794042821080df 0x7640058825011e 0x167c13b824900de 0xb942eb400b805a)) (q (w 0x1adc41f84bb0fea 0x1fe31386291186 0x175c42283ef1349 0x51c03187f5008e) (w 0x203c390849b00fe 0x20cc08b80490292 0x17943a882070462 0xb140928297058e)))) (q (q (q (w 0x6442c7896d0176 0x2af44e2883b02ee 0x6a441680030072 0x2c0d1826f0366) (w 0x1bc00281d90ee2 0x1e4063802d0b3e 0x178c54a805c8017 0x1762cf8006808f)) (q (w 0xa72037c2b30025 0xaf401a4079923a 0x9c4b581cb035e 0x7840f88287000a) (w 0x2a42b240278b36 0x177c4b6820c806b 0x2162cf85b680ff 0x22620e80d901d1))) (q (q (w 0x23607488cd0529 0x22b432482c301d6 0x22c03b807b0082 0xb1455e8a2303e2) (w 0x93c56e806b0daa 0x167c47580230492 0xfbc00d82c280d7 0x3a4456875712ca)) (q (w 0xb1c03b810d0082 0x2af451181f10116 0x92412786d5058a 0x167c475802304de) (w 0x104456401b80d6 0xb14045884d00ee 0x1064044829480ef 0x167c475824900ee)))))) (q (q (q (q (q (w 0x93c011806b017e 0x96200dc01b11f2 0x21427c82db0646 0x29fa035c2490b3e) (w 0x16400140778aa2 0xd1c012826f0492 0x18c203dc59f11d6 0xb1c168817d026e)) (q (w 0x22605f8185058a 0x1d9a047c0010005 0x29c0b28735009a 0xb42026c14900a2) (w 0x26e403440518396 0xb143d087ad0116 0x1e7c46d80bf00d3 0x31c04887a30e5a))) (q (q (w 0x23c026807b01ca 0xd1c06f859f11d6 0xb14045808880f7 0x1cb4034879e8113) (w 0x13404980910f46 0x93c00180bf11d6 0x37c2cf80c70492 0x1b2034c34701ca)) (q (w 0x142c14385e10396 0x171c45288ad00f2 0x4e4227801680db 0xedc08d806d0616) (w 0x7c06387a10256 0x2614009807b0056 0x5d43a080e50f3e 0x23ac0498091058e)))) (q (q (q (w 0x9241a3859f00d2 0x5e00182c5049e 0x3a200fc0bf0005 0x23d2034c8c70852) (w 0xa036c37d091e 0x23ac124824f0126 0x261405640798b3e 0x4643a0407b8272)) (q (w 0x1c3409480630716 0x9c0458149115a 0x31c12482c5058e 0x1eb42cf88eb002e) (w 0x236c3ac879d003e 0x266a013c7ab0342 0x7c2cf80ad00f6 0x9c3d0407b91b6))) (q (q (w 0x5c00280e900f6 0x5f2013c079049e 0x9c35082ad0002 0x5c162808b058e) (w 0x1e446d859f11d6 0x14c02885c0804f 0x22b40be8049083a 0xb142e381df0d42)) (q (w 0x84094817c8093 0x1242ac88a5114e 0xb14163808b004e 0x1e446d807b0b8e) (w 0x5c002824f01d2 0x862cf88eb003e 0x72c10e82d10c85 0x22c08685c109a6))))) (q (q (q (q (w 0xb140a882c70432 0x1d043d6879d0eb2 0x25d404987a3015a 0x7c124824f119a) (w 0xc010859f11d6 0x9e232803e8043 0x8201fc1df0185 0x2b042df40218122)) (q (w 0x1fac40d4049921a 0xb5c4a5405182fe 0x72c035808d01da 0x7c0028085058a) (w 0x23ac00d80930042 0x92413780170b3e 0xc74452401b849e 0x43401b80e70b82))) (q (q (w 0x1a5c168817d0c62 0x171c2cf88eb050e 0x5f201bc2c7058a 0x61c17d8069004e) (w 0x1401b81970396 0xb142e3859f11d6 0xb544464027858e 0x25c466804f01d2)) (q (w 0xb14045802708de 0x93c049801b0b8e 0x7c00b80050492 0x5e2cf88eb0042) (w 0x249c04f401b8006 0x862f685e703be 0x9ea013c4f10109 0x167c36a80270542)))) (q (q (q (w 0x58a013c01b0492 0x65c0444037957a 0xdc55e80f7033a 0x1eb41a287a8806f) (w 0x2b5c53580910f5e 0x15fc50880e50056 0x193a027c0f70bd6 0x24e43d0879f0a92)) (q (w 0x177c22180910f46 0x7ac28e86a1009e 0x31c00b817d03de 0x8640e381cb0116) (w 0x13416382c5059e 0x1b5447c8b0b01ee 0x9242f585e70382 0x3344044017806e))) (q (q (w 0x13542b186d71102 0x15c0b583951042 0xb42548827102a 0x228c03082310456) (w 0xdc1248091015a 0x8641638149002e 0x8cc11c402d858a 0x924162802d1616)) (q (w 0x2884013402d806e 0xdc00b802d0b52 0x6a40fd40178bd6 0x2ac062402d80be) (w 0x9e42f388a9035a 0xb400b81b70bd6 0x17ac13b85e71152 0x2d41624037802e)))))))) (q (q (q (q (q (w 0x179c01b80910f4e 0xcea00bc0170bd6 0x1e9c4c280670736 0xcb426b8246806f) (w 0x12ec00a83b70766 0x51c21e843f096e 0x1bd431686951092 0x1d1c22780b10e02)) (q (w 0x1fa408b81110936 0x1fcc14b857f0292 0x4944608047058e 0x2af43f8802d0066) (w 0x1fd43fc81b30352 0xad43f687ef0f3a 0xc01c81a3017e 0x4d403640158026))) (q (q (w 0xb5450c402d821a 0x8c40168167134a 0x1c01481b3040e 0x2b44e78290805b) (w 0x27142c7802c8067 0xb1c16280070066 0x2fc47485e70bca 0xb613780030072)) (q (w 0x2b43bc8041006d 0x16dc18984eb0366 0xa642f385e5000e 0x5c2f740338072) (w 0xca01bc557072e 0x2fc15a80a9005a 0x9bc00a80130006 0x9bc14b80c70052)))) (q (q (q (w 0x73404a804a802b 0x2ac2a9824103f2 0x8044c081f10f3a 0x5416382c5038e) (w 0x2fc15a802904de 0x5a00ac0130006 0xce003802d814a 0xca023c003060a)) (q (w 0x11a025c0030036 0x17200ac04b002a 0xc00a80478bd6 0x49c018801c802b) (w 0x94403a802902d2 0x1f40778171000a 0x762e3803508e2 0x6f417a83030c61))) (q (q (w 0x65414d802b1242 0x85414581d904ba 0xd42ab886b042e 0x1cc3be402b8b8e) (w 0x285a011c0230063 0xae2ab82150056 0x3bc0ec85a10375 0x8c01580290efa)) (q (w 0x155c01a801d114a 0x1f043db8a850b8e 0xacc00a87970302 0x4c00180bf056a) (w 0x5cc09b85ce802b 0x762e38039115a 0x130c00e851b14f5 0x2bc5208a3704ba))))) (q (q (q (w 0x6405f88870072 0x8e00181810b8e 0x5a410b80af0061 0xbd454940298aae) (w 0x7ca015c84506f6 0xac181863106b2 0x85450b825d0536 0x155c00c81db14f6)) (q (w 0x8c01483ab0b8e 0x2a143e080bf114a 0x155c00181810b8e 0x8e15982b50f2e) (w 0x227c27e816f13ed 0x16c38781a10f92 0x16410c82310456 0x1ef42f587c1042a))) (q (q (w 0x1f1c0ed83ab110e 0x171c5428149017e 0x11c42ab80030302 0x28fc10f87c88053) (w 0x25b42218137143a 0x290451b8173022e 0xa401c88ad015e 0x11c43de87bb0f72)) (w 0x52401185eb014a 0x1edc54285c70aae 0xacc3cb81810f82 0x8e0098003056a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15101321409),(1,192),(3,136354341593271),(4,1026919682631073959),(5,131953677688944),(6,137450363256967),(7,32342344757422828875407377),(8,9076834012796655378606),(9,30),(10,1237070),(11,123160269168823),(12,1126030761679773869),(13,136901480046743),(14,1139522318303051937),(15,241),(16,129207784693899),(17,1491022),(18,135252212310151),(19,9298280534813437223084),(22,122608500006990),(23,136904970133726),(25,136352395354190),(27,9224480036175515934895),(29,67103537386355034053369998),(30,557140121215802970188746547342),(31,1126029664986562699),(33,117659959230487),(34,121509860958346),(35,16577470647),(36,136905708167314),(40,1080987069696835665),(41,1126029664986939562),(42,1121530462735163553),(45,9335178538109181444277),(48,1026943323540480175),(50,139104060088490),(53,76171514195260712051695784),(55,55),(56,240186966941090537341242687500),(59,1126029114627145903),(63,9335178523814187679914),(64,1103504516534673582),(65,869295345141866643),(67,9076834018294549069998),(69,8412584592956965920913),(71,1843423),(72,47),(75,9187491977930661314694),(78,62568515887658852229988495),(87,16778608787),(93,824258249020907659),(94,8855491120847081283680),(95,1974465),(109,12282314899),(115,123160135016604),(121,15101075613),(124,1581089),(133,16980541676),(138,15772025007),(140,2170443156859309796560849583915022),(146,135255702618287),(151,136905708150985),(152,1135044007577395369),(173,139100436201642),(192,2064566),(195,136904768684215),(196,91819019944070),(198,98416089710726),(208,1917155),(220,1035923583082487942),(224,2072805),(238,1058442130840731787),(243,1139544862251368620),(245,9335169525961721282732),(270,34155991763780352463994912),(282,1139536062131306664),(294,1126026915335561391),(296,10470252679),(304,8670987650768647307402),(323,1026919682966642856),(326,137451168759976),(327,2028399433919380983149711151349784),(329,1135030264353112110),(330,1135039062526664878),(337,9076608830615860871288),(340,1491034),(342,129208120230071),(347,1126026915335495863),(352,1126028561985478830),(353,623997044508981743847071924392),(359,9335160492920520671382),(360,8855504605810728960144),(361,1080970025589129360),(366,1035937327380496551),(386,136901480038566),(389,16912859260),(393,76171514222287810528182439),(395,131404592947354),(417,12214476879),(443,936862535504150670),(459,1126035161874030767),(461,1026944424327389391),(464,1126035162545266895),(467,15436529766),(609,16577749159),(623,15772016794),(638,614092617278964055144869986470),(695,1026921332368310440),(707,34156139337730741036646417),(731,9298280544712330240180),(769,8412526040113757872262),(792,16980476124),(812,12215091228),(838,1035927977034801206),(848,15771869323),(985,309519165923762284772831928334),(995,16107618416),(1013,8265069165717538734161),(1027,138553498763357),(1088,3514721),(1103,9150593984536427307062),(1106,139104731644126),(1107,1126035162746593495),(1110,16979935386),(1123,1121521666105204940),(1126,15101075609),(1141,16712122597),(1148,12953444521),(1150,3383659),(1169,1884387),(1177,137451168759978),(1206,137455396626602),(1212,589326561757607511420547948688),(1216,1035925232752582790),(1218,123709353738286),(1219,1491118),(1234,623997044508981743849286828232),(1236,15704965226),(1239,37783212016548400826384464),(1240,1139545961427427550),(1250,9187577558970112794791),(1255,123706736386193),(1260,36574286124867380446691360),(1280,1139547611432943797),(1290,127005875363990),(1296,16510656632),(1341,9335178535360402374828),(1345,15033876576),(1346,1491104),(1354,9187586568372216447143),(1362,139104932954293),(1374,12953444525),(1385,1121518367436062921),(1391,9187577558970112794774),(1405,13355924648408021327914),(1411,16980541660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872411 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x171c4528397002d 0x97418940298aae 0x2b7c50a827b04f2 0xa401b85e7000e) (w 0x6a42b74029808e 0xae13d8279157a 0x5405f80290fde 0xa60018023008e)) (q (w 0xc600180330045 0xb6011802d0005 0xec1ad812f0759 0x260416e8631004a) (w 0xc5c0e3808b03ee 0x229416282cf056e 0x9ec3d382930b8e 0x9401e403384f2))) (q (q (w 0xb0c4c082dd0c62 0x65c16382b7053a 0x13042db4025858a 0x17942e389790586) (w 0xb141688287004a 0xb3c0134025832e 0x26144e7839b004a 0x9e4124802d0066)) (q (w 0x1e9c01882c704f6 0x2fc15a80290f3a 0xc0118047002a 0x8dc16240158026) (w 0xab402380108047 0x9242e380170582 0x4c40354011858a 0x2692012c2c5010e)))) (q (q (q (w 0x25c02480e915a6 0x16342c7820101b6 0x6c40d98603058a 0x6c13b81a9138a) (w 0x23ac4668abd0056 0x6c13d40278b3e 0x56a00dc59f060a 0x7c3e340298336)) (q (w 0xc61a18014805b 0x52019c5c900ed 0x1a8401f40358f66 0xe62e3807e806f) (w 0x1a01dc017000d 0x8d2000c03b0002 0x2413b40078382 0x167c2d48a210546))) (q (q (w 0x9444c040098002 0x244386403b915a 0x6c0d982c702f6 0x75c130403d8002) (w 0x20425e80090042 0xbc2448055030e 0x6bc163801506c6 0x86000801b0366)) (q (w 0x1eac03180350f41 0x244009830b0f5a 0xf401082c50432 0x400d80150366) (w 0x9403080268043 0x42cf85a91442 0x2af401d40218042 0x71c2c68009050e))))) (q (q (q (q (w 0x2884162801b152a 0x84079859f0b52 0x12fc0c340258002 0x1784243848b114a) (w 0x71c0d9817b05a2 0x167c00d82c70b8e 0xb1401280210002 0x1d6400787a08043)) (q (w 0x2443d1870d0f56 0x26c42218023002a 0x4400481f70c62 0x5c2e385ef0412) (w 0x6c0e3859f0042 0x112007c001058a 0x3c2ac8053006e 0xa1c00481f70c62))) (q (q (w 0x71c2f782090022 0xb1400d85c7002e 0x16a4510801506c6 0x3e01080010b3e) (w 0xa52008c1990625 0x2011c00f0042 0x20c0c440258036 0x8e01180250362)) (q (w 0x6c00782d30625 0x26ba013c0010b3e 0x87440f87eb017a 0x201c086818709a6) (w 0xb1405d821902fa 0x2af409281a90012 0x9c0ec800b0056 0x8c00785a91442)))) (q (q (q (w 0x5c163801506c6 0x6c54a857f0042 0x6e2004c0010b3e 0x14007859f0022) (w 0x6000801b0046 0x2400082310589 0x6cc14a400181f2 0x840078001004a)) (q (w 0x160018001817e 0x2600180010301 0x261a005c09d042d 0xd8c00a400f8002) (w 0x5e34687c48023 0xcc499801d058d 0x24ca00dc00103b6 0x17244b6401d8b92))) (q (q (w 0x171400d402183b6 0x1c3c03187b68047 0xe8407383ac804b 0x81c26184c506ee) (w 0x248c0ed85510016 0x49404784728017 0x137c02081dd0986 0xae2c3870e804f)) (q (w 0x2c013800d0319 0xa6405780230a1a 0x14c426f81db026e 0x171c0858b0714f6) (w 0x2e11982c70462 0x1c42c381ed051d 0x1c3c01289d9038a 0x8743bd87bf0f92)))))) (q (q (q (q (w 0x54016806f1506 0x3600082b90026 0x34011c06f113d 0x524000817d01e2) (w 0x2a0a006c443026e 0x8c016806f0056 0x14400686310a3a 0x94c11882190002)) (q (w 0x16342bf82c70292 0x8cc2e3825d0536 0x3611580070016 0x196415480250231) (w 0x1bc4d480130062 0x5d40bc8043002a 0x5241188001001a 0x1c0058021058e))) (q (q (w 0x1e16280110456 0x400381d30051 0x231c5004007801e 0x43e4400b8b3a) (w 0x2a006c06f0006 0x16c55280070a62 0xa005c19f0b8e 0x23e41464007800e)) (q (w 0x602008c5c70006 0x41d34007800e 0xc00080068027 0x16002802c800f) (w 0x2400f800b0021 0x2e00089870002 0x73c36688fd15f5 0x79c10c896d0ac6)))) (q (q (q (w 0x5c55e82c503d6 0x4c00d84d51352 0x171c00f80151246 0xc403780050012) (w 0x3c00680010552 0x80427e400d8016 0x79c162819912da 0x2c00f81a103d6)) (q (w 0x342aa80190b42 0x2e00780090b8e 0x2204453847d1505 0x147422185610dae) (w 0x86400e80650072 0x1684005811503b6 0xc40068555049a 0x242e3800f000a))) (w 0x1c0008a850292 0x6 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h57 h59 h61 h79 h92 h93 h94 h95 h97 h109 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4118,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1156,Z2229,Z3335⟩,⟨Z357,Z1402,(R Z2461 u64 64),Z3684⟩,⟨Z587,Z1791,Z2706,Z3879⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,(R u57 Z2966 57),Z3988⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1201,Z2257,Z3456⟩,⟨(R u1 Z424 1),Z1513,(R (R Z2539 u97 97) u121 121),Z3756⟩,⟨Z633,(R u98 Z1837 98),Z2757,Z3914⟩,⟨(R u82 (R Z916 u66 66) 82),Z2046,(R u127 Z3061 127),(R Z4024 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),Z1231,(R (R Z2302 u47 47) u61 61),Z3521⟩,⟨(R Z507 u66 66),(R u31 Z1614 31),Z2630,Z3801⟩,⟨(R u31 Z736 31),(R (R Z1900 u97 97) u109 109),Z2804,Z3943⟩,⟨(R u18 Z981 18),Z2117,(R (R Z3122 u92 92) u128 128),Z4043⟩⟩,⟨⟨Z308,(R (R Z1337 u92 92) u94 94),Z2371,Z3611⟩,⟨Z548,(R u98 Z1742 98),Z2665,Z3839⟩,⟨Z789,Z1955,(R (R Z2883 u55 55) u64 64),(R Z3969 u79 79)⟩,⟨Z1072,Z2170,(R (R Z3227 u94 94) u128 128),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4126 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1162,Z2235,Z3343⟩,⟨Z374,Z1412,Z2468,Z3716⟩,⟨Z592,(R Z1796 u97 97),(R (R Z2726 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2020,Z2977,Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1212,Z2265,Z3463⟩,⟨(R u65 Z443 65),(R Z1521 u29 29),(R u98 (R u82 Z2577 82) 98),Z3761⟩,⟨(R u93 Z652 93),Z1852,Z2768,(R Z3919 u79 79)⟩,⟨Z948,Z2057,Z3071,Z4028⟩⟩,⟨⟨(R u65 Z238 65),(R u93 Z1262 93),Z2332,Z3538⟩,⟨Z516,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2642,Z3808⟩,⟨Z777,(R u34 Z1912 34),(R u127 Z2840 127),(R Z3951 u109 109)⟩,⟨(R u82 Z1000 82),(R u34 Z2128 34),(R u127 (R u93 Z3165 93) 127),Z4048⟩⟩,⟨⟨Z320,(R u31 Z1347 31),(R Z2378 u109 109),Z3633⟩,⟨(R Z560 u79 79),Z1754,Z2679,Z3859⟩,⟨Z794,(R Z1980 u47 47),Z2898,(R Z3973 u79 79)⟩,⟨(R u18 Z1083 18),(R (R Z2195 u47 47) u59 59),(R u127 Z3257 127),(R Z4104 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4131 u109 109),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1177 u95 95),Z2241,Z3397⟩,⟨Z379,(R u93 Z1490 93),(R Z2482 u128 128),Z3722⟩,⟨(R Z614 u92 92),(R u34 Z1810 34),Z2747,Z3903⟩,⟨(R u18 (R Z900 u2 2) 18),Z2028,Z3010,Z4010⟩⟩,⟨⟨⟨Z159,Z4157,Z159,Z159⟩,Z1216,Z2270,Z3489⟩,⟨(R u65 Z450 65),(R u63 (R u31 Z1571 31) 63),Z2594,Z3774⟩,⟨Z694,Z1867,Z2787,Z3925⟩,⟨Z960,Z2065,(R (R Z3093 u59 59) u64 64),Z4033⟩⟩,⟨⟨Z261,(R Z1285 u121 121),Z2341,Z3553⟩,⟨Z520,(R u34 (R u1 Z1668 1) 34),Z2646,Z3828⟩,⟨Z781,(R u34 Z1924 34),(R u127 Z2847 127),Z3957⟩,⟨(R Z1044 u29 29),(R u98 Z2148 98),(R (R Z3198 u61 61) u64 64),Z4068⟩⟩,⟨⟨Z336,Z1382,(R u127 Z2425 127),Z3644⟩,⟨Z565,Z1766,Z2691,Z3866⟩,⟨Z815,Z1985,(R Z2907 u128 128),(R Z3977 u79 79)⟩,⟨(R u82 Z1103 82),Z2214,Z3317,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4136,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,Z2252,Z3437⟩,⟨Z404,(R (R (R u93 Z1495 93) u94 94) u95 95),Z2488,Z3737⟩,⟨Z619,(R u98 Z1827 98),Z2751,Z3909⟩,⟨(R u82 Z907 82),Z2040,(R Z3016 u121 121),Z4019⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4163,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1223,Z2294,Z3496⟩,⟨Z471,Z1606,(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨Z706,Z1881,Z2795,Z3935⟩,⟨Z966,Z2077,Z3111,Z4039⟩⟩,⟨⟨(R Z299 u66 66),Z1311,Z2349,Z3601⟩,⟨Z531,(R u98 Z1735 98),Z2654,Z3832⟩,⟨Z785,(R u98 Z1937 98),Z2855,(R Z3963 u79 79)⟩,⟨(R u93 Z1063 93),(R u98 Z2158 98),Z3220,Z4072⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1390 u92 92) u95 95),(R (R Z2456 u47 47) u64 64),Z3675⟩,⟨Z580,Z1779,Z2696,Z3875⟩,⟨Z822,Z2007,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3982⟩,⟨(R u82 Z1121 82),Z2221,Z3325,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4120,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1158,Z2230,Z3339⟩,⟨Z365,Z1404,Z2462,Z3686⟩,⟨Z588,Z1792,(R (R Z2721 u55 55) u61 61),Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),Z2015,(R u57 Z2968 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4144,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1202,Z2259,Z3458⟩,⟨(R u1 Z426 1),Z1516,(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨(R Z639 u29 29),(R u98 Z1839 98),Z2761,Z3916⟩,⟨Z917,Z2047,(R u127 Z3062 127),Z4025⟩⟩,⟨⟨(R u65 Z232 65),Z1234,Z2329,Z3524⟩,⟨(R Z509 u66 66),(R (R (R Z1653 u92 92) u94 94) u95 95),Z2635,Z3803⟩,⟨(R u31 Z738 31),(R (R Z1903 u97 97) u109 109),Z2805,Z3944⟩,⟨(R u18 Z983 18),(R u34 Z2119 34),(R (R Z3123 u92 92) u128 128),Z4044⟩⟩,⟨⟨Z309,Z1341,Z2374,Z3613⟩,⟨Z554,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2666,Z3840⟩,⟨Z790,Z1958,(R (R Z2884 u55 55) u64 64),(R Z3970 u79 79)⟩,⟨(R u18 Z1077 18),Z2172,(R u127 Z3253 127),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4127 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1167,Z2236,Z3384⟩,⟨Z375,Z1413,Z2474,Z3718⟩,⟨Z595,(R u34 Z1800 34),Z2730,Z3899⟩,⟨(R u82 (R u65 Z862 65) 82),Z2021,Z3003,Z4006⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1213,Z2266,Z3464⟩,⟨(R u65 Z446 65),(R u63 (R u31 Z1560 31) 63),(R u98 (R u82 Z2583 82) 98),Z3762⟩,⟨(R (R Z666 u79 79) u109 109),Z1854,Z2781,Z3921⟩,⟨Z949,Z2060,Z3085,Z4029⟩⟩,⟨⟨(R u65 Z239 65),Z1264,Z2333,Z3539⟩,⟨Z517,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2643,Z3823⟩,⟨Z778,(R u34 Z1916 34),(R u127 Z2841 127),Z3952⟩,⟨(R u82 Z1009 82),(R u34 Z2131 34),Z3177,Z4049⟩⟩,⟨⟨Z326,(R u31 Z1352 31),(R Z2379 u109 109),Z3635⟩,⟨(R Z561 u79 79),Z1763,Z2681,Z3860⟩,⟨Z795,(R (R Z1982 u47 47) u55 55),Z2901,(R Z3974 u79 79)⟩,⟨(R u18 Z1087 18),(R (R Z2196 u47 47) u59 59),(R u127 Z3258 127),Z4105⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4132 u109 109),Z88,Z88⟩,(R Z1179 u95 95),Z2242,Z3399⟩,⟨Z398,(R u93 Z1491 93),(R Z2484 u128 128),Z3724⟩,⟨(R Z616 u92 92),(R u34 Z1811 34),Z2748,Z3906⟩,⟨(R u82 Z902 82),Z2030,(R Z3012 u121 121),Z4014⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4158,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1217,Z2275,Z3491⟩,⟨Z455,(R u63 (R u31 Z1572 31) 63),Z2597,Z3784⟩,⟨Z695,Z1872,Z2788,Z3929⟩,⟨Z961,(R u57 Z2070 57),(R (R Z3094 u59 59) u64 64),Z4035⟩⟩,⟨⟨Z262,Z1288,Z2342,Z3559⟩,⟨Z522,(R u34 (R u1 Z1669 1) 34),Z2647,Z3829⟩,⟨Z782,Z1929,(R u127 Z2849 127),Z3960⟩,⟨(R u93 Z1051 93),(R u98 Z2151 98),(R (R Z3199 u61 61) u64 64),(R Z4069 u109 109)⟩⟩,⟨⟨Z342,Z1387,(R (R Z2430 u79 79) u109 109),Z3651⟩,⟨Z567,Z1768,Z2692,Z3868⟩,⟨Z817,Z1990,(R Z2909 u128 128),(R Z3979 u79 79)⟩,⟨(R u82 Z1109 82),Z2217,Z3318,Z4109⟩⟩⟩,⟨⟨⟨⟨Z113,Z4137,Z113,Z113⟩,Z1191,Z2254,Z3439⟩,⟨Z406,(R (R (R u93 Z1496 93) u94 94) u95 95),(R u57 Z2499 57),Z3738⟩,⟨Z622,(R u98 Z1828 98),Z2752,Z3911⟩,⟨(R u82 Z910 82),Z2042,(R u127 Z3049 127),Z4020⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4164,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1225,(R (R Z2297 u47 47) u61 61),Z3500⟩,⟨Z472,(R u31 Z1608 31),(R (R Z2620 u55 55) u59 59),Z3791⟩,⟨(R Z721 u94 94),Z1882,Z2799,Z3938⟩,⟨Z967,(R u57 Z2083 57),(R Z3118 u128 128),(R Z4040 u109 109)⟩⟩,⟨⟨Z300,(R u82 Z1322 82),Z2367,Z3602⟩,⟨Z533,(R u98 Z1736 98),Z2655,Z3833⟩,⟨Z786,(R u98 Z1942 98),Z2859,(R Z3964 u79 79)⟩,⟨(R u93 Z1064 93),(R u98 Z2160 98),(R Z3224 u128 128),Z4073⟩⟩,⟨⟨(R Z350 u79 79),(R (R Z1392 u92 92) u95 95),(R (R Z2458 u47 47) u64 64),Z3680⟩,⟨Z581,Z1780,Z2697,Z3876⟩,⟨Z823,Z2008,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3983⟩,⟨(R Z1126 u94 94),Z2222,Z3327,(R Z4114 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4122,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1159,Z2231,Z3341⟩,⟨Z366,Z1407,Z2463,Z3688⟩,⟨Z590,(R Z1794 u97 97),(R (R Z2722 u55 55) u61 61),Z3895⟩,⟨(R u18 (R u1 Z838 1) 18),Z2018,(R u57 Z2969 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1210,Z2261,Z3460⟩,⟨(R u65 Z437 65),Z1519,(R u34 (R u18 Z2557 18) 34),Z3759⟩,⟨(R Z644 u29 29),(R u98 Z1841 98),Z2762,Z3917⟩,⟨Z925,Z2051,(R u127 Z3063 127),Z4026⟩⟩,⟨⟨(R u65 Z233 65),Z1235,Z2330,Z3525⟩,⟨(R Z510 u66 66),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2636,Z3805⟩,⟨(R u31 Z741 31),Z1905,(R u127 Z2834 127),Z3946⟩,⟨(R u18 Z985 18),(R u34 Z2125 34),(R u127 Z3152 127),Z4045⟩⟩,⟨⟨Z310,(R u31 Z1342 31),Z2375,Z3620⟩,⟨Z558,Z1746,Z2671,Z3854⟩,⟨Z792,Z1959,Z2888,(R (R Z3971 u79 79) u109 109)⟩,⟨(R u18 Z1081 18),(R (R Z2191 u47 47) u59 59),(R u127 Z3254 127),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4128 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1168,Z2239,Z3392⟩,⟨Z377,Z1414,Z2476,Z3719⟩,⟨Z598,(R u34 Z1802 34),Z2732,Z3900⟩,⟨(R u82 (R u65 Z864 65) 82),Z2025,Z3004,Z4008⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4154,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,Z2268,Z3467⟩,⟨(R u65 Z447 65),(R u63 (R u31 Z1562 31) 63),(R u98 (R u82 Z2586 82) 98),Z3763⟩,⟨Z671,Z1860,Z2782,Z3922⟩,⟨Z951,Z2063,Z3086,Z4030⟩⟩,⟨⟨Z244,(R u93 Z1267 93),Z2337,Z3542⟩,⟨Z518,(R u34 (R u1 Z1663 1) 34),Z2644,Z3826⟩,⟨Z779,(R u34 Z1918 34),(R u127 Z2843 127),Z3954⟩,⟨(R Z1021 u92 92),Z2140,Z3194,Z4065⟩⟩,⟨⟨Z329,(R u31 Z1353 31),(R u127 Z2414 127),Z3639⟩,⟨(R Z563 u79 79),Z1764,Z2682,Z3861⟩,⟨Z796,(R (R Z1983 u47 47) u55 55),Z2904,(R Z3975 u79 79)⟩,⟨(R u18 Z1095 18),Z2203,(R u127 Z3260 127),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4134,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1180 u95 95),Z2243,Z3424⟩,⟨Z399,(R u93 Z1492 93),(R Z2485 u128 128),Z3733⟩,⟨(R Z617 u92 92),(R u34 Z1813 34),Z2749,Z3907⟩,⟨(R u82 Z903 82),Z2031,(R Z3013 u121 121),Z4016⟩⟩,⟨⟨⟨Z194,Z4160,Z194,Z194⟩,Z1218,Z2281,Z3493⟩,⟨Z459,(R u63 (R u31 Z1573 31) 63),(R (R Z2615 u55 55) u59 59),Z3786⟩,⟨Z697,Z1874,Z2793,Z3931⟩,⟨Z962,(R u57 Z2074 57),(R (R Z3096 u59 59) u64 64),Z4036⟩⟩,⟨⟨Z275,(R u18 Z1299 18),Z2345,Z3570⟩,⟨Z525,(R u34 Z1719 34),Z2652,Z3830⟩,⟨Z783,(R u98 Z1932 98),(R u127 Z2850 127),(R Z3961 u79 79)⟩,⟨(R u93 Z1057 93),(R u98 Z2154 98),(R (R Z3200 u61 61) u64 64),Z4070⟩⟩,⟨⟨Z345,(R (R Z1388 u92 92) u95 95),Z2435,Z3661⟩,⟨Z569,Z1769,Z2693,Z3873⟩,⟨Z819,Z2005,(R Z2910 u128 128),(R Z3980 u79 79)⟩,⟨(R u82 Z1114 82),Z2218,Z3319,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4139,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1192,Z2255,Z3445⟩,⟨(R u1 Z414 1),(R (R (R u93 Z1497 93) u94 94) u95 95),Z2511,Z3739⟩,⟨Z625,(R u98 Z1829 98),Z2753,Z3912⟩,⟨(R u82 Z912 82),Z2043,(R u127 Z3050 127),Z4022⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4167,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1226,(R (R Z2299 u47 47) u61 61),Z3517⟩,⟨Z486,(R u31 Z1609 31),Z2624,Z3792⟩,⟨(R Z722 u94 94),Z1894,Z2801,(R Z3940 u79 79)⟩,⟨Z970,(R (R (R Z2115 u97 97) u109 109) u121 121),(R (R Z3119 u92 92) u128 128),Z4041⟩⟩,⟨⟨Z305,(R u82 Z1323 82),Z2368,Z3608⟩,⟨Z541,(R u98 Z1739 98),Z2656,Z3835⟩,⟨Z787,(R u98 Z1943 98),(R (R Z2880 u55 55) u64 64),(R Z3966 u79 79)⟩,⟨Z1065,(R u98 Z2161 98),(R (R Z3225 u94 94) u128 128),Z4074⟩⟩,⟨⟨(R Z351 u79 79),(R Z1393 u95 95),(R (R Z2459 u47 47) u64 64),Z3682⟩,⟨Z585,Z1789,Z2699,Z3877⟩,⟨(R Z825 u79 79),Z2009,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3984⟩,⟨Z1129,Z2223,Z3328,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4124 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1161,Z2233,Z3342⟩,⟨Z369,Z1410,Z2465,Z3708⟩,⟨Z591,(R Z1795 u97 97),(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),Z2019,(R u57 Z2971 57),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4150,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1211,Z2262,Z3462⟩,⟨(R u65 Z440 65),Z1520,(R u34 (R u18 Z2561 18) 34),Z3760⟩,⟨(R u93 Z650 93),Z1850,Z2767,Z3918⟩,⟨Z938,Z2054,(R Z3068 u121 121),Z4027⟩⟩,⟨⟨(R u65 Z237 65),(R Z1256 u29 29),Z2331,Z3534⟩,⟨Z512,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2641,Z3806⟩,⟨(R Z746 u47 47),(R u34 Z1910 34),(R u127 Z2837 127),Z3949⟩,⟨(R u82 Z997 82),(R u34 Z2126 34),(R u127 (R u93 Z3154 93) 127),Z4046⟩⟩,⟨⟨Z315,(R u31 Z1346 31),(R Z2377 u109 109),Z3632⟩,⟨(R Z559 u79 79),Z1751,Z2678,Z3858⟩,⟨Z793,(R (R Z1979 u47 47) u55 55),Z2891,(R Z3972 u79 79)⟩,⟨(R u18 Z1082 18),(R (R Z2193 u47 47) u59 59),(R u127 Z3255 127),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4129 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1176 u95 95),Z2240,Z3395⟩,⟨Z378,Z1415,Z2479,Z3721⟩,⟨Z604,(R u34 Z1803 34),Z2736,Z3901⟩,⟨(R u82 (R u65 Z866 65) 82),Z2027,Z3007,Z4009⟩⟩,⟨⟨⟨Z146,Z4156,Z146,Z146⟩,Z1215,Z2269,Z3488⟩,⟨(R u65 Z449 65),(R u63 (R u31 Z1563 31) 63),(R u98 (R u82 Z2587 82) 98),Z3764⟩,⟨Z676,Z1866,Z2783,Z3923⟩,⟨Z952,Z2064,(R (R Z3092 u59 59) u64 64),Z4032⟩⟩,⟨⟨Z249,(R u93 Z1273 93),Z2339,Z3543⟩,⟨Z519,(R u34 (R u1 Z1666 1) 34),Z2645,Z3827⟩,⟨Z780,(R u34 Z1922 34),(R u127 Z2846 127),Z3955⟩,⟨Z1023,(R u98 Z2145 98),Z3195,Z4067⟩⟩,⟨⟨Z332,Z1381,(R u127 Z2416 127),Z3641⟩,⟨(R Z564 u79 79),Z1765,Z2690,Z3862⟩,⟨Z797,(R (R Z1984 u47 47) u55 55),(R Z2906 u128 128),(R Z3976 u79 79)⟩,⟨Z1100,Z2205,(R (R u127 (R Z3263 u95 95) 127) u128 128),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4135,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1181 u95 95),Z2250,Z3432⟩,⟨Z402,(R (R (R u93 Z1494 93) u94 94) u95 95),(R Z2486 u128 128),Z3735⟩,⟨Z618,(R u98 Z1826 98),Z2750,(R Z3908 u109 109)⟩,⟨(R u82 Z906 82),Z2039,(R Z3015 u121 121),Z4017⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4161,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1222,Z2285,Z3495⟩,⟨Z460,(R u31 (R Z1574 u29 29) 31),(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨Z701,Z1875,Z2794,Z3934⟩,⟨Z963,(R u57 Z2076 57),Z3105,Z4038⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1306 18),Z2348,Z3582⟩,⟨Z530,(R u34 (R Z1729 u2 2) 34),Z2653,Z3831⟩,⟨Z784,(R u98 Z1936 98),(R u127 Z2852 127),(R Z3962 u79 79)⟩,⟨(R u93 Z1058 93),(R u98 Z2157 98),(R (R Z3201 u61 61) u64 64),Z4071⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1389 u92 92) u95 95),Z2453,Z3670⟩,⟨Z573,Z1777,Z2695,Z3874⟩,⟨Z820,Z2006,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3981⟩,⟨(R u82 Z1115 82),Z2219,Z3323,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4140,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1198,Z2256,Z3446⟩,⟨(R u1 Z417 1),(R (R u93 Z1499 93) u95 95),(R (R Z2538 u97 97) u121 121),Z3741⟩,⟨Z627,(R u98 Z1836 98),Z2755,Z3913⟩,⟨(R u82 Z914 82),Z2045,(R u127 Z3051 127),Z4023⟩⟩,⟨⟨(R u65 Z226 65),Z1228,(R (R Z2300 u47 47) u61 61),Z3519⟩,⟨Z504,(R u31 Z1611 31),Z2627,Z3800⟩,⟨(R u31 Z730 31),(R (R Z1899 u97 97) u109 109),Z2802,Z3942⟩,⟨(R u18 Z972 18),(R (R (R Z2116 u97 97) u109 109) u121 121),(R (R Z3120 u92 92) u128 128),Z4042⟩⟩,⟨⟨Z307,(R u82 Z1334 82),Z2369,Z3609⟩,⟨Z546,(R u98 Z1740 98),Z2664,Z3837⟩,⟨Z788,(R u98 Z1948 98),(R (R Z2881 u55 55) u64 64),(R Z3967 u79 79)⟩,⟨(R u93 Z1069 93),(R u98 Z2163 98),(R (R Z3226 u94 94) u128 128),Z4075⟩⟩,⟨⟨Z356,Z1397,(R (R Z2460 u47 47) u64 64),Z3683⟩,⟨Z586,Z1790,Z2700,Z3878⟩,⟨(R Z827 u79 79),Z2010,Z2965,Z3987⟩,⟨(R Z1152 u55 55),Z2227,Z3331,Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
