import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2577123 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 129205167055019) (lf 63228026216531) (lf 13087408144)) (node (lf 113809185431691) (lf 133602945179827) (lf 6510338079) (lf 12483584058)) (node (lf 87971199107208) (lf 68723570860077) (lf 139104127393965) (lf 12885639232)) (node (lf 106113677893785) (lf 14027399367) (lf 576529479968325724) (lf 133056611369066))) (node (node (lf 13355786375) (lf 15906349229) (lf 65426915254295) (lf 105563317338136)) (node (lf 6493974569610265067656) (lf 12685058197) (lf 123709823778976) (lf 16241680498)) (node (lf 102264984453258) (lf 106115557073053) (lf 1974385) (lf 15435874371)) (node (lf 811043) (lf 13758980237) (lf 70376932425822) (lf 811043))) (node (node (lf 1812062219) (lf 35737416622121) (lf 67626206978123) (lf 105563585773596)) (node (lf 12013756563) (lf 100617260679318) (lf 1892551) (lf 138550143057966)) (node (lf 8117414155484147122316) (lf 12953551008) (lf 4501537041969656250418) (lf 133054732320846)) (node (lf 30239724199943) (lf 13893198023) (lf 3309861) (lf 30239724199943))) (node (node (lf 95117487743115) (lf 106114751733905) (lf 68725987057693) (lf 12885426206)) (node (lf 47832447049751) (lf 549472143847800858) (lf 549498535348551722) (lf 12482797626)) (node (lf 35736342749209) (lf 1745097) (lf 7986798679) (lf 16912449626)) (node (lf 11879653543) (lf 132506252353743) (lf 3195235) (lf 11879653543)))) (node (node (node (lf 1597575) (lf 8633913990596238000266) (lf 1089988771796639938) (lf 123154966773776)) (node (lf 113811198697607) (lf 133603213631667) (lf 6376054863) (lf 13825761358)) (node (lf 50029859676187) (lf 95509714816837451367415836) (lf 1135039063399170220) (lf 128655746220096)) (node (lf 123708011454621) (lf 14027399305) (lf 563017030879117372) (lf 138554706460786))) (node (node (lf 11208417415) (lf 26391433527334) (lf 4353854988144777773078) (lf 10201284632)) (node (lf 7674638256168252850312) (lf 65424767508519) (lf 133606435250403) (lf 102266258800686)) (node (lf 121506840682651) (lf 139100905906333) (lf 70376328134704) (lf 16107044931)) (node (lf 1859747) (lf 15906611405) (lf 8657969249) (lf 1859747))) (node (node (lf 9597722763) (lf 62125695688721) (lf 4501428942933745877018) (lf 10469720092)) (node (lf 86321931657363) (lf 35737953558553) (lf 15503777959) (lf 13087719478)) (node (lf 144132232251097102) (lf 581699) (lf 133605831098546) (lf 14362124374)) (node (lf 88859811120682653817520134) (lf 53331750412365) (lf 3309875) (lf 88859811120682653817520134))) (node (node (lf 95118293082253) (lf 8855301943827497320616) (lf 123709890863261) (lf 14362001438)) (node (lf 118207768879239) (lf 102816351084699) (lf 15772442795) (lf 12482986042)) (node (lf 53330676293663) (lf 56630687948871) (lf 8389615731) (lf 131956428636256)) (node (lf 1450153) (lf 123709085556881) (lf 3252619) (lf 1450153)))) (node (node (node (lf 1335443) (lf 11879686315) (lf 14832804051) (lf 133050571571216)) (node (lf 927837190414786694) (lf 8929061901273753084066) (lf 4722803383716721393696) (lf 1335386)) (node (lf 32437673615371) (lf 139101174472891) (lf 1974447) (lf 13825065027)) (node (lf 123708011454609) (lf 99740291179273090748661770) (lf 139104127525053) (lf 123708011454609))) (node (node (lf 92919001325703) (lf 97318524510375) (lf 14430126230) (lf 131951596797976)) (node (lf 3422773267) (lf 65424633159703) (lf 893029) (lf 113261375242286)) (node (lf 121508719763613) (lf 1581121) (lf 132507057660081) (lf 16912449603)) (node (lf 1482915) (lf 1695823) (lf 3187075) (lf 1482915))) (node (node (lf 10403045515) (lf 97318524526737) (lf 53332555817045) (lf 131951865233436)) (node (lf 954862087250813074) (lf 1531963) (lf 1974473) (lf 123157516910646)) (node (lf 423355959239426062) (lf 1630403) (lf 16980533429) (lf 133055269191766)) (node (lf 127005875314855) (lf 62127843434513) (lf 3195205) (lf 127005875314855))) (node (node (lf 25840603766799) (lf 1466419) (lf 1135030266232471756) (lf 15435874334)) (node (lf 819738705199775878) (lf 103366643761306) (lf 62129722712109) (lf 128655343566906)) (node (lf 35736342732817) (lf 118211393167559) (lf 8255332459) (lf 16107044965)) (node (lf 58827831894059) (lf 132506252353681) (lf 83572547584016) (lf 58827831894059)))) (node (node (node (lf 2617368583) (lf 12685025453) (lf 14832803989) (lf 10939990040)) (node (lf 114910844559503) (lf 4094107701) (lf 15101296848) (lf 15704809578)) (node (lf 102814874558603) (lf 139100906021037) (lf 1892559) (lf 737347)) (node (lf 1008911880453030032) (lf 927853687049044106) (lf 1056863) (lf 1008911880453030032))) (node (node (lf 110512261243017) (lf 792729753094504590) (lf 53332287348761) (lf 10940022812)) (node (lf 12013707411) (lf 100617327796375) (lf 64878099054630) (lf 126455514972206)) (node (lf 6936696433977169445004) (lf 576496490189815840) (lf 67627683438643) (lf 123159127523406)) (node (lf 98967590600866) (lf 423382350740111374) (lf 3350935) (lf 98967590600866))) (node (node (lf 13624369291) (lf 132504104607919) (lf 68725987057749) (lf 1335326)) (node (lf 17044108140551) (lf 67623924883483) (lf 1925227) (lf 131953610063926)) (node (lf 18144022470673) (lf 11953940565911115726914) (lf 138554707181748) (lf 15435874394)) (node (lf 8486285992611741450374) (lf 123709085573325) (lf 3244363) (lf 8486285992611741450374))) (node (node (lf 25840603750407) (lf 63225610002451) (lf 1135028616360984732) (lf 16912449566)) (node (lf 720660063086346376) (lf 35738222026797) (lf 132507057873101) (lf 12885450816)) (node (lf 53328528744465) (lf 118211393151111) (lf 8255266875) (lf 131956831289446)) (node (lf 102815948431499) (lf 8855446076609906966672) (lf 95667175669776) (lf 102815948431499))))) (node (node (node (node (lf 1138823) (lf 129205167022219) (lf 133605092925651) (lf 113259361976336)) (node (lf 96216999387271) (lf 102816485367955) (lf 6376087639) (lf 12885426211)) (node (lf 87971199090824) (lf 68723570860061) (lf 1135039063399416012) (lf 123158187999296)) (node (lf 123705863938201) (lf 1646791) (lf 576529479968325692) (lf 138554169589866))) (node (node (lf 10134610055) (lf 15906218125) (lf 65426781003799) (lf 13087473688)) (node (lf 7674566190327676371080) (lf 1548469) (lf 1859683) (lf 16912449571)) (node (lf 1286173) (lf 139101174472877) (lf 70376328364112) (lf 15436636262)) (node (lf 1368227) (lf 14832771277) (lf 8658067569) (lf 1368227))) (node (node (lf 2885902347) (lf 62125695688745) (lf 51133398212635) (lf 13087506460)) (node (lf 14161240211) (lf 12282282134) (lf 1892519) (lf 102266795671606)) (node (lf 8117414157133615890572) (lf 106115489988768) (lf 16309313747) (lf 138552290541646)) (node (lf 56628540203047) (lf 13893165199) (lf 3326245) (lf 56628540203047))) (node (node (lf 112709673787531) (lf 132504104607913) (lf 139103322218709) (lf 548894)) (node (lf 100615582834835) (lf 549471593488007194) (lf 549498535348355114) (lf 13087752250)) (node (lf 53328528793625) (lf 1745101) (lf 7986798647) (lf 15033213024)) (node (lf 11342766217) (lf 123709085573265) (lf 3244397) (lf 11342766217)))) (node (node (node (lf 1204363) (lf 8633913991695749628042) (lf 963886882651390098) (lf 126453501706256)) (node (lf 783705509597364358) (lf 133602945163411) (lf 6376054815) (lf 14362001443)) (node (lf 50031738724379) (lf 106115557187765) (lf 1974507) (lf 131954281152576)) (node (lf 106113677861009) (lf 1646729) (lf 16980484317) (lf 106113677861009))) (node (node (lf 13355901063) (lf 26391433527310) (lf 4353854988144777674774) (lf 123155503644696)) (node (lf 7674638256168252833928) (lf 65424767508503) (lf 1053968771877191842) (lf 105564793733166)) (node (lf 103914386186389) (lf 9298023808194401697964) (lf 1974481) (lf 16107724912)) (node (lf 10773348927599370633250) (lf 14832738445) (lf 8657969217) (lf 10773348927599370633250))) (node (node (lf 10403029131) (lf 62126769446929) (lf 4501428942933745811482) (lf 123155772080156)) (node (lf 117108257235091) (lf 31339772715033) (lf 1974503) (lf 113261912113206)) (node (lf 3468132018089646800910) (lf 614467) (lf 2072819) (lf 126458199326806)) (node (lf 100617059377319) (lf 53331750412361) (lf 3277117) (lf 100617059377319))) (node (node (lf 112710479126669) (lf 8855234388183685070992) (lf 139103322218653) (lf 737310)) (node (lf 118209782161559) (lf 846779546229620890) (lf 1062978719843958954) (lf 123157785346106)) (node (lf 18143888220177) (lf 56630151012359) (lf 8389615723) (lf 133055940280416)) (node (lf 1384585) (lf 132505178579089) (lf 3342711) (lf 1384585)))) (node (node (node (lf 1597587) (lf 12684992683) (lf 1745107) (lf 138548129792016)) (node (lf 927837190347636870) (lf 8929043885775664726162) (lf 4722803383716721328160) (lf 15033720928)) (node (lf 50029859659787) (lf 103916399665309) (lf 1925351) (lf 13826023502)) (node (lf 864779649611399312) (lf 113813212455051) (lf 139104060407996) (lf 864779649611399312))) (node (node (lf 110511187370119) (lf 11879702695) (lf 14430027926) (lf 133051108442136)) (node (lf 5570256915) (lf 531455546046693398) (lf 1892455) (lf 117659421818926)) (node (lf 103914386137229) (lf 70922862567481) (lf 16174948529) (lf 16913031292)) (node (lf 1417385) (lf 44535523139599) (lf 3195139) (lf 1417385))) (node (node (lf 11476787339) (lf 106114751783081) (lf 68725987057755) (lf 133051376877596)) (node (lf 954862087519248530) (lf 33539064422427) (lf 1974441) (lf 12214640694)) (node (lf 423355409148067854) (lf 1663171) (lf 2072789) (lf 138552827412566)) (node (lf 100617059360903) (lf 62128917192781) (lf 3227973) (lf 100617059360903))) (node (node (lf 43432789811215) (lf 32439284441139) (lf 1008927826794610844) (lf 15704342558)) (node (lf 963853893275631750) (lf 102816283967642) (lf 68726792478765) (lf 131953878499386)) (node (lf 53328528777233) (lf 127008023060679) (lf 8255332443) (lf 16241279077)) (node (lf 58827026554891) (lf 8855446076609906966728) (lf 85771570872336) (lf 58827026554891)))) (node (node (node (lf 2617434119) (lf 11879686285) (lf 1745045) (lf 95667712540696)) (node (lf 97316510998665) (lf 12685058227) (lf 15101296800) (lf 16107044899)) (node (lf 85772310036618) (lf 139100906021021) (lf 1892527) (lf 1597530)) (node (lf 319523) (lf 1053954476615417994) (lf 1007735) (lf 319523))) (node (node (lf 900812294115631238) (lf 1450033) (lf 53332287332377) (lf 95667980976156)) (node (lf 10403111059) (lf 100617260679318) (lf 64878098825254) (lf 128654538260526)) (node (lf 8117288054694580748428) (lf 106115557105825) (lf 549504033443561554) (lf 126457662455886)) (node (lf 1368103) (lf 423381800648753166) (lf 3178789) (lf 1368103))) (node (node (lf 13624500363) (lf 106114751766673) (lf 53332555767837) (lf 11677319198)) (node (lf 30238650343447) (lf 270248416591036442) (lf 67627280851019) (lf 133053121708086)) (node (lf 35736342749213) (lf 1646787) (lf 7986896999) (lf 15704342618)) (node (lf 8486322021408760414342) (lf 114912858316945) (lf 3211609) (lf 8486322021408760414342))) (node (node (lf 43432789794823) (lf 92487031319405306755432466) (lf 6510338139) (lf 11678277678)) (node (lf 720660063086346376) (lf 35738222026781) (lf 139104127639757) (lf 13087801408)) (node (lf 53330676293657) (lf 127008023044231) (lf 8255135803) (lf 133056342933606)) (node (lf 129205167038635) (lf 8855446076609906933904) (lf 100065222246416) (lf 129205167038635))))) (node (node (node (node (lf 1204359) (lf 8633913991695816810658) (lf 118211795902611) (lf 117657408552976)) (node (lf 113809185431687) (lf 133603213615283) (lf 6376087631) (lf 12886237248)) (node (lf 1269787) (lf 68723839311917) (lf 1135039063399415980) (lf 12885729344)) (node (lf 106113677893777) (lf 13490512009) (lf 576529479968194620) (lf 133057014022256))) (node (node (lf 11208351879) (lf 8707709976289488486540) (lf 65426780905495) (lf 113259898847256)) (node (lf 7674638247921714299016) (lf 1482901) (lf 63229100089443) (lf 16912769148)) (node (lf 51131384569883) (lf 139101174472861) (lf 70376328364080) (lf 15704342595)) (node (lf 1400995) (lf 15906513101) (lf 8658067553) (lf 1400995))) (node (node (lf 5033385995) (lf 35737416622097) (lf 67626206978075) (lf 113260167282716)) (node (lf 14161436819) (lf 100617260679318) (lf 15503777959) (lf 105565330604086)) (node (lf 17044242358287) (lf 12953452704) (lf 16309313715) (lf 14362034262)) (node (lf 56628003266567) (lf 936862535504150670) (lf 3162407) (lf 56628003266567))) (node (node (lf 95118293049483) (lf 132503030800529) (lf 123709890928797) (lf 1597470)) (node (lf 118207768879251) (lf 103916399648939) (lf 549497984988561450) (lf 113262180548666)) (node (lf 35736342749201) (lf 116561924391106) (lf 7986667575) (lf 126458870415456)) (node (lf 1384615) (lf 132505178595473) (lf 3285391) (lf 1384615)))) (node (node (node (lf 1335435) (lf 4094009387) (lf 1089987672217763986) (lf 128652524994576)) (node (lf 927820697673220230) (lf 133603213598867) (lf 6375989279) (lf 14362632278)) (node (lf 32437673615379) (lf 106115557187757) (lf 1974503) (lf 133053792796736)) (node (lf 123705863905425) (lf 1663051) (lf 16980484285) (lf 123705863905425))) (node (node (lf 13356032135) (lf 26391433494542) (lf 118211661586583) (lf 126454038577176)) (node (lf 1812127763) (lf 65424633258023) (lf 1089997568896155810) (lf 11677491246)) (node (lf 121508719730843) (lf 9298010295745849426076) (lf 1974449) (lf 16241279043)) (node (lf 1384611) (lf 15906480269) (lf 8657838145) (lf 1384611))) (node (node (lf 11476770955) (lf 91882494649641645356941328) (lf 4501428942383386017818) (lf 126454307012636)) (node (lf 99516339658901) (lf 35737953542169) (lf 1892553) (lf 117659958689846)) (node (lf 423355959239458838) (lf 680003) (lf 1990869) (lf 128657222615126)) (node (lf 96218610196615) (lf 62128917192783) (lf 3350935) (lf 96218610196615))) (node (node (lf 918828892453707914) (lf 8855301943827497320592) (lf 139103053717661) (lf 15033171998)) (node (lf 118209782145171) (lf 103366643826858) (lf 1941613) (lf 12483076154)) (node (lf 35736342732825) (lf 56630687883271) (lf 8389615707) (lf 138553498501216)) (node (lf 1400875) (lf 132506252353737) (lf 3187075) (lf 1400875)))) (node (node (node (lf 873787397950750854) (lf 11611234445) (lf 14295916693) (lf 85772107743256)) (node (lf 1187857) (lf 8929061900174174208146) (lf 4722803383716452892704) (lf 15435874339)) (node (lf 50031738740763) (lf 139100906021045) (lf 1925327) (lf 14362001475)) (node (lf 1008894837687255184) (lf 129206375243915) (lf 1056891) (lf 1008894837687255184))) (node (node (lf 92919001391241) (lf 11879702671) (lf 118211594469526) (lf 138548666662936)) (node (lf 10134659219) (lf 531455546046595094) (lf 65427854876711) (lf 11677679662)) (node (lf 121506572181645) (lf 576496490458316832) (lf 1990771) (lf 117661569302606)) (node (lf 1482921) (lf 423382350740144198) (lf 3293443) (lf 1482921))) (node (node (lf 13624270987) (lf 97318524493969) (lf 53332555816989) (lf 138548935098396)) (node (lf 1237015) (lf 67624059232299) (lf 1646761) (lf 126456051843126)) (node (lf 1318945) (lf 1728707) (lf 2072757) (lf 15033172058)) (node (lf 127005875364007) (lf 62128917192777) (lf 3342661) (lf 127005875364007))) (node (node (lf 43433863553039) (lf 32439284424723) (lf 1135030266232471708) (lf 16107044894)) (node (lf 1253401) (lf 1548349) (lf 110016824881924623227781164) (lf 133053390143546)) (node (lf 53330676293661) (lf 118210990497927) (lf 8255332411) (lf 16912449637)) (node (lf 102816082665643) (lf 8265082710607389065360) (lf 9663922192) (lf 102816082665643)))) (node (node (node (lf 10134560903) (lf 15906250925) (lf 1761367) (lf 100065759117336)) (node (lf 114910844559501) (lf 12148170901) (lf 123709823778976) (lf 16107462768)) (node (lf 102265051635858) (lf 106115557138589) (lf 1695919) (lf 15033172035)) (node (lf 352291) (lf 14027432139) (lf 1007711) (lf 352291))) (node (node (lf 900812294652502150) (lf 35737416622125) (lf 53332287234073) (lf 100066027552796)) (node (lf 12013723795) (lf 12282380454) (lf 531481387455791142) (lf 131953073193006)) (node (lf 8117414157133615939732) (lf 106115489988768) (lf 549504033443561522) (lf 128656685744206)) (node (lf 30239724216359) (lf 14027448519) (lf 3227941) (lf 30239724216359))) (node (node (lf 7453250302387237781643) (lf 132504104607917) (lf 68725987057741) (lf 12214255646)) (node (lf 47830836387863) (lf 549472143847866410) (lf 59930564976683) (lf 138550679928886)) (node (lf 53328528793629) (lf 1745091) (lf 7986896983) (lf 16107044954)) (node (lf 1384489) (lf 123709085573321) (lf 3318163) (lf 1384489))) (node (node (lf 43433863667727) (lf 102816619602099) (lf 6510338135) (lf 12214255651)) (node (lf 87971199107220) (lf 68723839311931) (lf 139104127639725) (lf 113262583201856)) (node (lf 53330676293649) (lf 8486430125394151096454) (lf 2072701) (lf 138553901154406)) (node (lf 129204227498123) (lf 8855446076609772716176) (lf 102264245534736) (lf 129204227498123))))) (node (node (node (node (lf 1335431) (lf 8633859947400709554314) (lf 133605092909203) (lf 9664413712)) (node (lf 113811198697611) (lf 102816619585683) (lf 6376087583) (lf 1597603)) (node (lf 32437673631771) (lf 68723839311901) (lf 1080994218401956012) (lf 126456722931776)) (node (lf 123705863938193) (lf 1712329) (lf 4722929499900524331068) (lf 138554572243056))) (node (node (lf 13355835527) (lf 1433647) (lf 3468384250458863616022) (lf 117657945423896)) (node (lf 7674638256168252850316) (lf 1499191) (lf 106994141352965631956762658) (lf 100067235512366)) (node (lf 103914654638235) (lf 139100905971869) (lf 576522881958805552) (lf 15705071722)) (node (lf 1466531) (lf 14027432077) (lf 8658067521) (lf 1466531))) (node (node (lf 5033517067) (lf 62126769446959) (lf 4501428942933745877066) (lf 117658213859356)) (node (lf 7748434236364146507923) (lf 31339772813337) (lf 15504007335) (lf 12214362166)) (node (lf 52228882915351) (lf 1597507) (lf 16309182643) (lf 123159664394326)) (node (lf 56628540137479) (lf 1712209) (lf 3244337) (lf 56628540137479))) (node (node (lf 112710479093899) (lf 132504104607889) (lf 139103322218701) (lf 13825064990)) (node (lf 100615582834823) (lf 103916399648923) (lf 15906726059) (lf 117660227125306)) (node (lf 53328528793617) (lf 1630279) (lf 13798700558169410289718) (lf 128657893703776)) (node (lf 11879653513) (lf 132506252353741) (lf 3211639) (lf 11879653513)))) (node (node (node (lf 1597579) (lf 7315234859) (lf 6241820755) (lf 131951059927056)) (node (lf 927837190414786698) (lf 6863008549520194945170) (lf 1843297) (lf 737315)) (node (lf 50029859659795) (lf 106115557187741) (lf 1974479) (lf 138551351017536)) (node (lf 123708011454617) (lf 58829979639883) (lf 16980353213) (lf 123708011454617))) (node (node (lf 84122371432583) (lf 25841342136334) (lf 14430126278) (lf 128653061865496)) (node (lf 5570224147) (lf 65424633258007) (lf 827491) (lf 13087653934)) (node (lf 103914654638221) (lf 9298023808193998979228) (lf 16175177937) (lf 16241942642)) (node (lf 1417379) (lf 8707854109071898132620) (lf 3162371) (lf 1417379))) (node (node (lf 13624254603) (lf 106114751783085) (lf 1810525) (lf 128653330300956)) (node (lf 117108525703317) (lf 35737953443865) (lf 1892521) (lf 12214550582)) (node (lf 423355959239458830) (lf 811075) (lf 1990837) (lf 131955757547606)) (node (lf 100616656707719) (lf 53331750412305) (lf 3178821) (lf 100616656707719))) (node (node (lf 1171471) (lf 8855301943827497287824) (lf 139103053652125) (lf 827422)) (node (lf 118209782145159) (lf 103366643826842) (lf 68727060930667) (lf 126456320278586)) (node (lf 53328528777241) (lf 98531217785703672605851654) (lf 8389615675) (lf 15435874405)) (node (lf 58827026571307) (lf 123709085524113) (lf 3219847) (lf 58827026571307)))) (node (node (node (lf 1105927) (lf 15906218155) (lf 1810645) (lf 10200793112)) (node (lf 97316511015053) (lf 3825639475) (lf 123709890896033) (lf 15436374118)) (node (lf 102814874558611) (lf 103916399599773) (lf 1925295) (lf 14362894422)) (node (lf 1008911880453062808) (lf 1053955576194228418) (lf 1056887) (lf 1008911880453062808))) (node (node (lf 110511187435657) (lf 11745452199) (lf 53332287348821) (lf 10469228572)) (node (lf 10403094675) (lf 531454995955236886) (lf 64878099054662) (lf 123156980039726)) (node (lf 121508719730837) (lf 576496490458251296) (lf 65428660183123) (lf 13825163342)) (node (lf 1482925) (lf 423382350740144142) (lf 3326211) (lf 1482925))) (node (node (lf 11476885643) (lf 106114751783057) (lf 68725718605853) (lf 286750)) (node (lf 17044108140563) (lf 67623924949019) (lf 131956832010408) (lf 128655075131446)) (node (lf 18144022470681) (lf 1859779) (lf 1745077) (lf 827482)) (node (lf 127005875298439) (lf 62128917192721) (lf 3211591) (lf 127005875298439))) (node (node (lf 25840603750411) (lf 63225878470707) (lf 1135030266232406172) (lf 16241279006)) (node (lf 84122774184073) (lf 35738222026805) (lf 139104396091627) (lf 138550948364346)) (node (lf 35736342700049) (lf 127008023109831) (lf 8255266907) (lf 128658296356966)) (node (lf 96218878664843) (lf 8855378520966094717072) (lf 10939924496) (lf 96218878664843)))) (node (node (node (lf 11208302727) (lf 12684992653) (lf 65426915254355) (lf 102264782405656)) (node (lf 114910844559497) (lf 1482931) (lf 15101198496) (lf 16241279011)) (node (lf 102265051635850) (lf 139101174472885) (lf 1080992568866095278) (lf 15033983072)) (node (lf 417827) (lf 14832738507) (lf 974943) (lf 417827))) (node (node (lf 1138699) (lf 62125695688749) (lf 12691760790363645214744) (lf 102265050841116)) (node (lf 14161207443) (lf 12282380438) (lf 15504007335) (lf 133052584837166)) (node (lf 8117414157133615939724) (lf 12953551024) (lf 549504033443430450) (lf 131955220676686)) (node (lf 56628003282983) (lf 14027448463) (lf 3260709) (lf 56628003282983))) (node (node (lf 86321394720907) (lf 132503030833297) (lf 53332555702301) (lf 12482723870)) (node (lf 47832447000599) (lf 549472143847866394) (lf 549498535348551754) (lf 105565599039546)) (node (lf 18144022437905) (lf 1679561) (lf 7986896951) (lf 16241279066)) (node (lf 3825541159) (lf 114912858284177) (lf 3162467) (lf 3825541159))) (node (node (lf 96216999387275) (lf 100617462112403) (lf 6510338127) (lf 12215148598)) (node (lf 84122707067016) (lf 68723570860085) (lf 139104396091565) (lf 117660629778496)) (node (lf 88521223381137) (lf 8486466154191170060422) (lf 68727731888189) (lf 131957099724906)) (node (lf 102816082649227) (lf 1728595) (lf 105562780467216) (lf 102816082649227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e2e30482490d6d 0x1e36124824b0d55 0x1e342fc82470bfd 0xf3423f83b48f1b) (w 0x1e46038822a8f1f 0x5323c9c1c30979 0x4141774795822a 0x1e6608a86ea8f2f)) (q (w 0x1e6e0b484810929 0x16823cec24b0a51 0x12040a8479f8af6 0x6ec25c47a182d2) (w 0xf6c1ef83648f47 0x1e960e1822887bf 0xafa3d3c2470671 0x5e424a47a981aa))) (q (q (w 0x3a421947ab87ae 0x15dc2bc86e88f5b 0x1ec608a814e8f5f 0x9bc11247b382d2) (w 0x14c04380810092 0x19aa3dac00d0372 0x19b23dbc47b0902 0x1ede3db8755090e)) (q (w 0x197c3dcc1f10455 0x18223dec65b0f77 0x523dfc16902ca 0x8a23e0c1a7051a) (w 0xe0421947c3848e 0x1f1e26484328f8b 0x5423cbc2f50f2d 0x1f2e0b187c981b6)))) (q (q (q (w 0x1f36387830f0ded 0x1f34192831b0dbd 0x1f3e1f0849e8f9b 0x1f4638b868d0029) (w 0x127a3e9c2630689 0x16b433047d587da 0x120c33547d78cda 0x1ba42b686f68fb3)) (q (w 0x1f762d3876c8fb7 0x1f7e3aa85ad0e01 0x1a4638d86910029 0x1f8637481170232) (w 0x1f8e35287330029 0x1a1637d86850029 0x1a4e349871f0029 0x1a0637186810029))) (q (q (w 0xd041a282190659 0x118c1ee83648fcb 0x1f9e24d849f08ce 0x1fa6233846306c9) (w 0x1d123f5c2770cb9 0x4723f6c4850912 0xd9208ec11f0016 0x122c39a411f87b2)) (q (w 0x1b123f6c7ed0cce 0x19a23f7c6ff0aca 0x523f8c65d0aca 0x1b7233fc6c90cfe) (w 0x7940dc47f38aca 0x1fde12781b88feb 0x6e23fcc5690b09 0x173c1ac468d8d1a))))) (q (q (q (q (w 0x1a9635281b88ff7 0x16e60d585b90b85 0xbb22e1c2530fed 0x1fde186833f0422) (w 0x1fd60d1854f0fe9 0xb123fec05705d9 0x10d23ffc1a3034e 0x1c32400c35106aa)) (q (w 0xcfa401c6ff0aba 0xf9c24c480584b2 0x154c26887e906ca 0x1b0412c8786900f) (w 0x1d3c265874a9013 0xa8c0f481b89017 0x9741a1480d8432 0x18d42d18630901f))) (q (q (w 0x68c0d382bc9023 0xd041a2880d1027 0x34a40ac18f101b 0xa861508419026e) (w 0x1aca40bc1510cb5 0xdfa40cc65b0916 0xa6c15e437f86a2 0x1bc42bd875a9037)) (q (w 0x2d4150481d8f5e 0x75440d85c2903f 0x123432d45c39026 0x1f6433448138d62) (w 0x122c24387448fb3 0x10043ac47d98fb2 0xa2432f48218ef6 0x19e42b4856f0cee)))) (q (q (q (w 0xbf417d86549047 0x209e2b485a0904b 0x20a633d86af0029 0x1ffe40087ff0029) (w 0x1a2638986890029 0x20ae33b84a50ce5 0x34a416c4a50ecd 0x4243aa429d853a)) (q (w 0x1014218482f8c96 0x7660d181d89063 0x20ce2b0855b0ea1 0x1bbc33881070c99) (w 0xc2c13e82ec906b 0x1db422b8754906f 0xc1c19a48398c96 0xc0c0f882e09077))) (q (q (w 0x20fe17786ea907b 0x282420c27705bd 0x1fe2421c04d00a6 0x1d62422c461060e) (w 0x1602423c6cf0386 0x8ec115484989de 0x213612485269097 0x16ba427c1f1045d)) (q (w 0x42dd88518bda 0x7bc0f988538356 0x215611d822c83e7 0x23fcc3030ff1) (w 0x161a2d7c5b10b5e 0xb2415a45b189de 0x216625284e490af 0x98c42dc32d067d)))))) (q (q (q (q (q (w 0xad242ec1b3036a 0x70c117485f8386 0x218e227858090c3 0x12b2432c3030b09) (w 0x91c29344ad8352 0x21a61eb852890cf 0x8b2435c2490455 0x9dc159486d8386)) (q (w 0x14c6298850690df 0x183a438c3e10931 0x91c439c6bd048a 0x1e344394875844e) (w 0x1984243870090e7 0x21e61b8843290ef 0x190243dc4ef0a4d 0xb41e2487d8606))) (q (q (w 0xde421a487f804a 0x220e0f886de9103 0x9b2442c41106c9 0x8aa136c26f0366) (w 0x70c25c426f80ea 0x222613b853e910f 0x47a445c4ef0a45 0x186400a411f87ba)) (q (w 0xef421746198c46 0xd12447c49f111b 0x22460da81b704d6 0xd6400088510b9d) (w 0x214614d83408b9f 0x145c2554893851e 0x9d442948958a36 0x104424d427584e6)))) (q (q (q (w 0x6b400a48978862 0x22661f68364835b 0xb1244dc38706c9 0xe8c24d489d8512) (w 0x924116489f893e 0xbca451c6051143 0xc3417848a58512 0xd1410c8340914f)) (q (w 0x1ac424486b29153 0x180c12286b09157 0x161a439c8730a1e 0x16b438748ad88ae) (w 0xd8c23b48af8b4a 0xf5c24a447588ea 0x165421c849088ef 0x1c42fd48b18b3a))) (q (q (w 0xeac05248b38d4e 0x16740a643ab8746 0x3b40778014916b 0x122c06e814c916f) (w 0x22ee14485489173 0x64445ec3e90939 0x23062d285a0917f 0x100422448c388f6)) (q (w 0x41c45c48c58af6 0x20ee2d3883a918f 0x126424d818707ed 0x1682464c36306c2) (w 0xf341db48cb8b56 0x841c2803c919b 0x23460c08340919f 0x2262469c1150895))))) (q (q (q (q (w 0x424225489987ce 0x139246ac577071e 0xa8c17648d7871e 0x1cc0a748d9853e) (w 0x2376083814c91b7 0x237e2f881590c29 0x23862b684530895 0x148a471c3d50a45)) (q (w 0x4240a648e5879a 0x23a61e783b691cf 0x1cc0a848eb80e6 0x23be22a849091db) (w 0x2292478c0e10299 0x114c24848f38406 0x23de130834491eb 0x160247cc1e103b1))) (q (q (w 0x118424848fb88a6 0x23fe08288b891fb 0xd62480c30f11a1 0x15bc2d045d58baa) (w 0x241601780f89207 0x1682483c1550299 0xda41da49098ada 0x243608582de9217)) (q (w 0x42432d490f8606 0x10bc01584309223 0x24561e385229227 0x1aa248bc18f0681) (w 0x98c19f491985da 0x244c1be842e9237 0x247e2d18580923b 0x13e435e84ed0d82)))) (q (q (q (w 0x13ec36084530ada 0x13e6357854d06ca 0x1682490c3cd0a4d 0x126435b49238ac2) (w 0xd941d483a509f2 0x76227cc54d0d5e 0x249615e82bf0052 0x112227cc4f90d69)) (q (w 0xbf448c4927822a 0xbc4354491985ea 0x23962d488e49253 0x1262495c47b088d) (w 0x24be1d4892d874a 0x2fc15f493186ca 0x174e2e983589267 0x1122495c4531255))) (q (q (w 0x1abc48e4935820a 0x45417149378a2a 0x24ee3fa82bc9273 0x1b0249ec0db0299) (w 0x25062d1893f8a96 0x1acc2b689230d71 0x250449b85151156 0x22ae49f86b50d7a)) (q (w 0x17e249bc1e509ad 0xf1c1e8849d030e 0x251622986b49287 0x251e2b684870b41) (w 0x1cc1db49498cb6 0x25362d385a09297 0x22aa4a7c4530925 0x15ec46948ab8a16))))))) (q (q (q (q (q (q (w 0x25461b484b691a7 0x254e2bd810b0895 0x124a4aac16311e9 0xddc2174957889e) (w 0x22ae28988aa92b3 0x22aa4adc5a30b41 0x252435a495d8a86 0x24fc35c86b30ac2)) (q (w 0xe7c1ce84989293 0x257427c84eb12bf 0x22ac4a4840306ca 0x7f449d44f98d5e) (w 0x158c35382bf116e 0x7f635c86af0cf6 0x24fa33dc2c90671 0x12140fe85a10ada))) (q (q (w 0x151c28a86b10d6a 0x2504455894909f2 0x17e227cc50b0d7a 0xd5c25648b780e6) (w 0x2e605c829c895b 0xa5214ec1a90955 0xd542054295834e 0xa4e0d382928817)) (q (w 0x812206c3550819 0x6941044205834a 0x81e0d282068413 0x10221ccc3530731) (w 0x68c0ed440986aa 0xdf61a8837c83b7 0xa3a148c1a70521 0x694105428f834e)))) (q (q (q (w 0xe6e1a9839a8417 0x22521cbc353072d 0x16b43cd44ab8352 0xe461a583908f37) (w 0x13d213dc19f04f5 0x66c0e444b18962 0xdbe1a4836e8393 0x1f2a0d0c1a1094d)) (q (w 0x39441844a78902 0x1f2e0c7810289eb 0x21ca44ac4870f29 0x11ec47048738662) (w 0x1eae2d487aa91c3 0x11da449c1a71125 0x12043d944778b52 0x20f62b7883c8f67))) (q (q (w 0x2322461c56d1185 0x6740f948c988ca 0x10ae23e842a83e7 0x236a4a0c56d088d) (w 0x11ec47a48db891a 0x25762d388269293 0x205a4b0c5650b41 0x16d400048179032)) (q (w 0x16de2db80008b6b 0x6aa000c5b30001 0x16f40d545b38b76 0x16f62df81aa8b77) (w 0xd620d5c5c10355 0x179c2b343598ba2 0x159e2f585668b7f 0x17122e0c5ed0bbd))))) (q (q (q (q (w 0x17bc2f045c58bda 0x62f780008ba3 0x16ea1acc5ef06b1 0x17a42e945bb8bd2) (w 0x16f62f285bc8ba7 0x16da2dac5dd0b69 0x68c00a45b78b9a 0x6c60d880148347)) (q (w 0x520d4c1a90029 0x69c00a41a5834a 0x6be0d78014834f 0x522e6c6590029) (w 0x1a8400a45dd8d2e 0x178634e80148bbf 0x522f2c6390029 0x17dc00a45e78d32))) (q (q (w 0x1e00381b8802b 0x6e2006c00d0371 0x1a1c0dc40118022 0x12bc1a781a08373) (w 0x12be1ab829c8343 0x14c20d4c3570351 0x19942e64531874a 0x177639185dc8b9b)) (q (w 0x17822efc72f0bbd 0x190c2f245e18e56 0x179e39385e68bcb 0x23c200ac6010029) (w 0x11fc46645e98916 0x17b624388d28bd7 0x25222f7c157118d 0x120c46245f78b4a)))) (q (q (q (w 0x19662d289468c73 0x13e2343c39f0931 0xe3c48544f98a26 0x1a662bb85a08d2f) (w 0x1a76357854d06c9 0x1a860068007034d 0x1ad440cc4870cb5 0x23361c78446918b)) (q (w 0x234e1f383d90a3d 0x1aac478c52d067d 0x13bc17a83070d7a 0x11a431d85810b0a) (w 0x1aec35a8577089e 0x1a7427c854b0d82 0x121434b86b29217 0xf1c1ec86b1123a))) (q (q (w 0x1ad435c890b0932 0x13e434e86af0d76 0x251e02b82069217 0x46a488c9110c75) (w 0x2444224494980ae 0xbbc10982069223 0x11224b2c2f312c7 0x24423cbc5850f2e)) (q (w 0xffc35d86b50aee 0x1ad440c8469089e 0xb4e16984e29033 0x1262488c2fd066d) (w 0x13e434e881911a6 0x45416f48199216 0x113c46a865a91a7 0x1ac4485c4690c76)))))) (q (q (q (q (q (w 0x1cc40b49678a1e 0x17e432d861b01b6 0x127445f8155031e 0x143c358891d12ce) (w 0xa7435d88bb0d4e 0x1a741f384f90d5e 0x112c26e8588902f 0x42c181857705c2)) (q (w 0x1aec22784690c76 0x126435486c10b32 0x1af435583e7102e 0x152c36085a30b4e) (w 0x13762cc869d09f2 0x111a2c4c38f0899 0x1ac424c838f089e 0x1aec35a85770a1e))) (q (q (w 0x17221f3c3e707fe 0xf9c35e45c98b6a 0x13742a586c10b46 0x1a7427c88190b32) (w 0x4242f443e78d6a 0x205e209854889bb 0x1ac240cc3670769 0x37446e48bf8a32)) (q (w 0x22b618188ac92cf 0x23524b4c3210685 0x25b631d896b88ae 0x252a45bc8b7076d) (w 0x75c161494b87a2 0xfa40c3849c92df 0x250c45b897188d2 0x1af44b5863b08d2)))) (q (q (q (w 0x81a45bc6bb071e 0xc1c19b494380a6 0x1a7445b865a92e7 0x25b432d44f989f2) (w 0xf9c27c88be8d3b 0x44003882889f3 0x143427c48b7801a 0x22e21f3c93f07ce)) (q (w 0x186c31d84f98212 0x22fe0aa818f0312 0xafa49fc1611171 0xc442c9496d84e2) (w 0x25de070815092eb 0x20a24bcc56b0b41 0xaf24bdc0ed01de 0x258c452497d83c2))) (q (q (w 0xf9c35a49638512 0x22fc32d43e7918a 0x56446d48bf8d66 0x25061c7894092ff) (w 0x11224c0c4c1085d 0x15cc2d049838216 0x261e2768522930b 0xf9c4c2c9850d7d)) (q (w 0x262e0c3878c9313 0x53a4c6c0d50865 0x2646039898f8212 0x16824c9c5710b41) (w 0x4240a549958aea 0x265e1c783b48297 0x9aa3fcc4570ff1 0x26661a283410432))))) (q (q (q (q (w 0x266e12e830d0685 0x144c35c855b1311 0x267635a83e70d7e 0x1a724cfc0dd02a1) (w 0x1abc1b286b11192 0x14342ad86b89343 0x26841f386bf1312 0x26242a986c09313)) (q (w 0x262635d86af06ca 0x26224d0c55d0b41 0x16824c4c6b5133a 0x268e35c899d8ab6) (w 0x269635f85730a32 0x26264c483e70d6a 0x26224d3c0d50299 0x115c2244989918a))) (q (q (w 0x31449949a98212 0x137c10784b09357 0x11b42378364841f 0x11be1ff844688db) (w 0x10ba258c1eb0201 0x1e3c223836707fe 0x10bc05f840c8f1f 0x55424949ad8866)) (q (w 0x26c61ff8448935f 0x324d9c0eb0865 0xe8405149b5863a 0x26e605c80fe936f) (w 0xbc24ddc3cd0929 0xdec21949bd8622 0x26fe02c82f286f7 0x80c4e0c11905e1)))) (q (q (q (w 0x271608a865a9387 0xd04080881f0205 0xc340fd82f0903f 0xd841c089ac938f) (w 0xd841b989ac9393 0x273648486b49397 0x264632d89910bf1 0x34a4e7c2890579)) (q (w 0x2d60808103016a 0x124a4e8c38f076d 0x99c1a249d388c2 0x275e1e6849293ab) (w 0xdea1bac3750865 0x41c17049d981de 0x10cc26282c293b7 0xc642c949dd81d6))) (q (q (w 0x30414949df89fa 0x16344f0c2ed05e2 0x144c25644e789ce 0x156c28986b893c7) (w 0x279e4ce86be93cb 0x27944c2c9850d69 0xa8c2ac49e58d7e 0x13f4194859293d3)) (q (w 0x27b601a810093d7 0x27be1b083631311 0x27c626b81b50ab1 0x1af4445c3cd1115) (w 0x26142ad86b90996 0x1adc36086bb0d7e 0xca445b49f393ca 0xf344c349f5864e)))))))) (q (q (q (q (q (q (q (w 0x18ec4fa85930d7a 0x133c265844f08aa 0x1e3c35f855b0d72 0x1acc35c84cb0d7a) (w 0x15cc4c2855d0ab6 0x279435d838f0d7e 0x261e4f986b70d6a 0x164a40cc3c71031)) (q (w 0x245424c49f38a02 0x132c35e84ef1216 0x279435d84cd1312 0x268c36089870d6a) (w 0x242e35a86bf0ae6 0x1acc24c88191359 0x13343f489850aba 0x1aec1c786bf0d5e))) (q (q (w 0x261c4f786b513ca 0x1ad42b989a31216 0xe0c21748198d7e 0x111a455c8ab1217) (w 0x7f445249158b36 0x1ae42b186a70512 0x7f44e286a883fb 0x22ac1ff8449020a)) (q (w 0x144c36084530b36 0x158435941fd9032 0x7f628986b903fa 0x22ae14481fb05d9) (w 0x152c35b81fd0d69 0xffc48a41fd9032 0x196c08a88e0922b 0x114c48a88bb0d52)))) (q (q (q (w 0xa7435c85630d4e 0x1abc44586bd0996 0x1b0435d838f1032 0x1aa62a58818853b) (w 0x7f60fe86b7053a 0xbba14ec0e712dd 0x7f435a488b8512 0x7f636086b51212)) (q (w 0x7f248ac0690141 0x6244c541fd8d52 0x25be24c849f08f2 0x126424f818708f1) (w 0xd7c4b78528930b 0x7f44f783e7070e 0x26142fc496f9032 0xd7c4f7896f07a2))) (q (q (w 0x20640fe83e7070e 0x2616186833e92df 0x16824c3c2891249 0x134435e49898ac6) (w 0x7f440c83e712de 0x269435841fd8d52 0x132c0ec46a983fa 0x154c1b2481989a6)) (q (w 0x1aa635486b492df 0x262e1b083711359 0x22da065c0cb018d 0x11ca4d1c323063e) (w 0x6141a049a586c2 0x27961888340938b 0x27d620380ed0861 0x166c28a88490d75))))) (q (q (q (q (w 0x1ac436089cd0d7a 0x2736354854b03fa 0xbca4fbc29b051d 0x143c4e649f9851a) (w 0x22124e6c1fd0d62 0x15a44ce4885873e 0x1adc4a286c0933b 0x6842724945939a)) (q (w 0x1aa42a58944939b 0x10a62008428928b 0x27ee1b88407085d 0x10a24fec7c105dd) (w 0x4e2214c55d01ba 0x279c35c49ff863a 0x145435d856b0a32 0x279e36081fd0d62))) (q (q (w 0x14c19b85471231 0x17b449449198d56 0x24641e2838d00b6 0xdc443c842f12f6) (w 0x15842b186b30d4e 0x113c24f81550d6a 0x27bc08f83e70932 0x1e3432d85a10d5e)) (q (w 0x61c0c481290262 0xd7c24f849908f2 0x27bc08f89e707ce 0x146435c86af128a) (w 0x1aec2b5850f0d7a 0x1b040fe86b10a2a 0xcfa0fec6a90a96 0x1b04269852d1346)))) (q (q (q (w 0x16a42d286ab0d7a 0x236a296c6b70b5a 0x154c44c46a98212 0x62434e46b98d5e) (w 0x1aac28586bb093e 0x7f42d185a70d7a 0x1aac0c889908d3b 0x18ec24f81550b56)) (q (w 0x1a74360849908d6 0x1ad435881fd0a5a 0x246440386bc9233 0x14b434e86c10d5e) (w 0x1a7635a86b103fa 0x7f42d1852b0d79 0x18ec35485f89233 0x5540c481910cb6))) (q (q (w 0x1af42d586ab0936 0x1ac448c86c10d72 0x7f4296869d0d6a 0x1ac61c387e88c77) (w 0x246436086af0c76 0x14b60fe852d0d3a 0x16a431dc50f0d79 0x18ea34ec52d03fa)) (q (w 0x7f4360852d0b46 0x1aac2d5863a8d73 0x1ad44c588be8c77 0x1ae43f4852d0fce) (w 0x152c34e86b70d5e 0x1ae434e86b70932 0x7f60fe852d0c76 0x18ee1ec83dd12dd)))))) (q (q (q (q (q (w 0x1a7435b86b903fa 0x27a20fec6af0a5a 0xcfa296c341082e 0xf34294469d8476) (w 0xa405f81a28d5f 0x1b061bc84328d73 0x1b5a45fc56d0d9d 0x7fc17849198aee)) (q (w 0x25160f6822a9253 0x12524bdc0570349 0xcda23ec43908fa 0x15ac2d849918496) (w 0x268e1c786ce8b63 0x16ca4f3c247066d 0x16d24f7c23d0482 0xd92089c10f0226))) (q (q (w 0x1264500c46908ca 0x26562ad89949407 0x2816008800d0cfd 0x2812503c16502a1) (w 0x9144884a05800e 0x282e44a86c29413 0xd02506c3e30939 0x96c4b44a0f863a)) (q (w 0x284614682ee92d3 0x233a509c5ad0b41 0x233e05180a703ce 0x2856190831d1409) (w 0x285e09f80b70285 0x2866186830b1409 0x30617880c105d9 0x112a50dc5130dad)))) (q (q (q (w 0x121c0a74a1d871e 0xa243b54a1f8212 0x28862b785690dd6 0xf120b9c1730c6d) (w 0x8b2511c379010a 0xa7c1494a258376 0x289e0f884e48527 0x69a159c2c90565)) (q (w 0xa7c1474a29817a 0x167c159428f8a92 0x167e12589108567 0x18a2515c1d50585) (w 0x7c43b34a2d82f6 0x28c628a8766945f 0x214a517ca2f0dd5 0x17f20dfc1c5037e))) (q (q (w 0x91c33d41c58492 0x28ce0e184ba90a7 0x10ca51ac25d1309 0x1d41164a378706) (w 0x27a62c789e89473 0xcda51dc1f105b9 0x6ec1144a3d8b32 0x29060e18764947f)) (q (w 0x9ce13982ff05b9 0x127c521c465023d 0x291e08f849e948b 0x14f2524c245066d) (w 0xf443ce4a4b894a 0x168c481479d8b56 0x1d403e85f4949b 0x199c0388602949f))))) (q (q (q (q (w 0x204c0fe4a51949e 0x19b43e4862a9027 0xf442944a538da2 0x295e03e815094ab) (w 0x29043684a5981b6 0x296e2d589e69483 0x17fa52ec3070c95 0x297e381866102ce)) (q (w 0x1912530c0df056d 0x1b94531c667020e 0x19d4083865094cb 0x15943a24a678de6) (w 0x22e433c4a698d9e 0x1e1a535c7530c6a 0x168c2914a6d8b56 0x1bf403e866094df))) (q (q (w 0x3400385de94e3 0x94c127800694e7 0x94c1278a7294eb 0x94c12786a094ef) (w 0x826109820894f3 0x29ee00680070d01 0x29f600680070d21 0x44003800d0b99)) (q (w 0x29ee0088a7a94ff 0x1032540c4010a7d 0x443424a838822 0x1c02542c007001a) (w 0x100437f4a87871e 0xe3c4704a898e02 0x2a3618c89e09517 0x3ea547c4110815)))) (q (q (q (w 0x144410340338066 0x105c2c982170a0e 0xf5c39f4a9186c6 0x115432a4a93879e) (w 0x101c2184a9588a6 0x16261ff8588952f 0xd92162c1d30589 0x11843b04a99880a)) (q (w 0x12ba54aca950c92 0x11e254dc50b0a1a 0xd0254ec49b113e 0x2a8653f8a9f8616) (w 0x253a551c2530371 0x10e4215494f87ae 0xd7c1b084788857 0x20e654a8838954b))) (q (q (w 0x17d254acaa50935 0x128c2704aa78f56 0x2aa627786728947 0x2aae218891301e1) (w 0x734556c0830471 0xfbc1b241cd84aa 0x14bc1f943e987d2 0x11ca297c3a5070e)) (q (w 0x105c23683a30fd2 0x15641b08936955f 0xfe41af83fa9563 0xfee4bc867287f3) (w 0x17324bcc2310579 0x19aa042c081010a 0x1fa4559c6790ada 0x15142564ab58cca))))))) (q (q (q (q (q (q (w 0x151601b80fa895b 0x19aa55bc311067d 0x164a55cc6770ae6 0x15ec4c14aaf955e) (w 0x2aee44c84989307 0x29fa55ec9930ce5 0xe3c3354abf8aaa 0x2b0e209888c9583)) (q (w 0x1982562c89913e1 0x126c1fb819112ba 0x2b141b184170a16 0x156c2be8665070e) (w 0x19c433b86970ce6 0x247433483c70cce 0xe1c3328ac50826 0x13bc33985150afa))) (q (q (w 0x19d42d183c70a46 0x121428a866692bb 0x148c277867312ba 0x148e33a85a3078e) (w 0x154c33c83e10cd6 0x2576332811f0a9a 0x15342a985230cf1 0x121434b86728a47)) (q (w 0x12de2ad84b6958b 0x196a291c52b0a45 0x148c1f48a510a2e 0x12141e386650772) (w 0xdf2291c95d0cce 0x2b1e20689ad000a 0x2b12564c91d0826 0x2b2433483690a46)))) (q (q (q (w 0x19c41c383c70cca 0x19aa291c95d0cce 0x164090495d88a6 0x22bc3ee8702958b) (w 0x143c28c84d68fbb 0x2b261298344915f 0xa7c2a380c50529 0xe1c28884d69597)) (q (w 0xd841b183f6959b 0x2b461c78782959f 0x2b4e31284390e69 0xafa56ac29f0579) (w 0x2b662188ad79596 0x24723ffc7ff0fa1 0x1daa56dc42f0706 0xcfa56ec6330872))) (q (q (w 0x2b861278adf8646 0xa52434c8690be9 0x2b8e16182bd017a 0x29fa572c3890075) (w 0x29fa573c321063a 0x2942574c26304ba 0x19c2575c3e107e2 0x92c2934aed8a26)) (q (w 0x24f2578c5ab15df 0x7fc514493d82ae 0xd02579c2ef05e2 0x5f43364af5861e) (w 0x28123dfc7bf0bea 0x1b2a57bc26304ba 0x1b257cc6d9079a 0x59c0a7406d809e))))) (q (q (q (q (w 0x2bf62d4852895f7 0x2bfe12d82611409 0x9aa580c1071079 0xb7a581c89907d2) (w 0x2c1e1818b05820e 0x1b2a584c0cd0205 0xd5c2554b0b80fa 0x14c610e85308957)) (q (w 0x27a235cc3550d71 0x30c54149e9882e 0x297e3df8a5e8187 0x23da541c181141d) (w 0xd544424b0d8316 0x24462d38910910b 0x1a82587c5a310f5 0x15bc13946a18022))) (q (q (w 0x16c62d185b084e7 0x2352162c0ef0589 0x121434b48d5890a 0x26a624389a88d2f) (w 0x25aa487c56d121d 0x121c3d8496b890a 0x13e60ab84f88f63 0x25da588c7b703f9)) (q (w 0x16a44eb49778916 0x22b62b788ac93af 0x252a2cfc5ab0b3d 0x11ec249494b891a) (w 0x10a624384289627 0x267a0dfc19b037d 0x12342d0448b8916 0x2c562d18524933f)))) (q (q (q (w 0x23e04780030121 0x238a048c1b90d41 0x15b44d446a18b52 0x11fe23f89d691c7) (w 0x214a4d4c5a71411 0x121434c48538b56 0x274e2d289d293af 0x1e9a504c5a71205)) (q (w 0x15744c947a78b56 0x2c5e10b85069327 0x195258cc0590735 0xb0a58dc76d02ba) (w 0x82411c4b1d83a6 0x2c7e18f833e8413 0x2c863a183cf0c25 0x762591c3ff0861))) (q (q (w 0x10ca592c295000a 0x8c1614b2786fa 0x148e291866a9653 0x2cae00681b90345) (w 0x2cb633681910be9 0x1ce2597c3cd07a2 0x1732598c60907a2 0x199a044c089010e)) (q (w 0x2b9c1a04b338a3a 0x2cde05d811a966b 0xbba59cc38b0079 0x251c1774b3b8176) (w 0x2cf618581b7106e 0x1405d81d90575 0x2cfe27b89748577 0x164a5a0c0eb057d)))))) (q (q (q (q (q (w 0xf445874b4389fe 0x261c0f089ce968b 0x2d262778524968f 0x6a25a5c0050235) (w 0x2d36003800d0022 0x68a5a7c27d0121 0x6e40068b518022 0x8de11b883716a7)) (q (w 0x156241bc24f1309 0xf443a04b558826 0x25ac3bf4b578c22 0x1e1c3ae873f0ca2) (w 0x8c419f4b598cea 0x16f62de85ca96b7 0x46a2e5c253067d 0x2d7606082f100b2))) (q (q (w 0x16c25afc41713e1 0x118423f4b6188ae 0x2d9606c85b696c7 0xc34185826114fd) (w 0x16c25b3c341068a 0x11fc33a4b69860e 0xbc418b8b4e96d7 0x9f41754b6d85e6)) (q (w 0x278c2754b6f8626 0x96c1308b4e93c7 0x2dce14482ec96e3 0xa244e78029057d) (w 0x2dde5a782be96eb 0x17325bcc029039e 0x11ac08d4b7b8106 0x2ca60128b2896fb)))) (q (q (q (w 0x239633a88e50cd9 0x2dfe144827d0ab1 0x18da5b7c11916dd 0x2ec17948fd91fa) (w 0xbac05d82be9703 0x3ac30b42eb850e 0x2e161248a549707 0xafa5c3c2490be9)) (q (w 0xaec08d4b8981da 0xb0c0e88b4e9717 0xb9419f4b8d857e 0x2d9e0c58b66971f) (w 0xc3418581e514fd 0x133c3384b91857a 0x12625cac55b1727 0x29fc26789e90a46))) (q (q (w 0x2e44144830d0616 0x19e45ca88c08a47 0xc341858a7f0cee 0x19b418882891046) (w 0x148e5c885230f6e 0x19aa5c8c3690ccd 0x158c1fd4b959212 0x1974286850b0ce2)) (q (w 0x19b42d287b70a46 0x19da1fdc3110cf2 0x16945ca4827904e 0xc4433c866d0f6e) (w 0x19c4291865d0ac6 0x2e5628986728a47 0x118428985b10ce5 0x19b41fd86750a46))))) (q (q (q (q (w 0x19e4187863705ea 0x79c40f43fb8622 0x148e0c783450936 0x244a5cbc18f0689) (w 0xbba5ccc5590826 0x4430c4b9b862a 0x179a5cec007001a 0x2e7e008800d000e)) (q (w 0x3025d0c0730f61 0x1c0d24ba383ea 0x1c3444ba58022 0x1b2a5d3c011001a) (w 0x221a5d4c73b0386 0x1922443c4a50ac6 0x53c3d88bab820e 0x156c2528950975b))) (q (q (w 0x22dc51d8b9e92a3 0x9dc2ba85110a16 0x29cc1888a7b05ea 0xc7c19180110a96) (w 0xaf450248b791e2 0x4400381a3116e 0xc8c0dc800d0122 0x8b245bc8f1063e)) (q (w 0x7c42714baf80e2 0xe3c3aa4bb18af2 0x15e41704bb38e72 0x2ede2ba8840976b) (w 0xfae1c383eb06c9 0x2eaa45cc8b90c59 0x134c45b4bab822a 0x2ee63f4849a916f)))) (q (q (q (w 0xbb25ddc38f0bd9 0x14440fe4bbd8622 0x15d42b886f0977f 0x2f0e2b1877a9783) (w 0x2f1607080db0c4d 0x2f1e36181f10dad 0x3400880070d25 0x42c08a86369793)) (q (w 0x121424386669797 0x2f3e084863e979b 0x187c32f80dd0dcd 0x187406e86cc97a3) (w 0x58c3044bd3978a 0x3400a4bd582be 0x4400385dc97af 0x23140fe4bd9801a))) (q (q (w 0x2f7618f834097b7 0x21b2539c01114e5 0x1bbc32f8bdf80e2 0x1c450f4be18bfa) (w 0x1834038867297c7 0x1c43dc4be583e2 0x4540388afa97cf 0x18445f3867695f7)) (q (w 0x2fae24683ba97d3 0x8a25f6c2fd0b61 0x58419a4bef83da 0x1f439c4bf18592) (w 0x2fd603e822c97e7 0x2fde3258a1f0ea9 0x22225fcc07102a1 0x15943a848898802))))))))) (q (q (q (q (q (q (q (q (w 0xe3c3bb4bfb8abe 0x2ff61dc83b706d2 0x1e3643a878d0e15 0x29c05181e704d1) (w 0x21d612b834284d3 0x2ffe25584e9040d 0xee2600c25b0685 0x15ec2254c0386d2)) (q (w 0x301e5e9814c980b 0x3026111821d014d 0x302e08a8071029d 0x1752606c0710cd1) (w 0xb0a607c45d08b2 0x14d45714c1181ce 0x8ac00c81c89827 0x662d985c50452))) (q (q (w 0x15220e4c1150e89 0x16ba2e2c28b1266 0x169c19a41118222 0x41c32345af85fa) (w 0x305e3ec8a08982b 0xb7a469c8d30e89 0x127a0a3c86f028e 0x11941f44c1987c6)) (q (w 0x305a60dc49f0936 0x1bfc366874b0ac6 0x30760b2859e982f 0x307e3028c1b0c8d) (w 0x51a60bc51b182d 0x1b9a0a3c5a104ee 0x307c3a34c17982e 0x5540b4816502b6)))) (q (q (q (w 0x234c3344c1f8e2e 0x152440b840a9843 0x15242c4874c9847 0x147439a84ab0a2e) (w 0x1a322c4c1150ade 0x1f642c44c258642 0x189a2c4c6690e8a 0x6041a244a7894e)) (q (w 0x16262c486e6984f 0xd12614c2a30659 0x15bc6104c2b8312 0x94c127868c9843) (w 0x301c613cc271506 0x45461083030c8e 0x9dc33487450fb2 0x308637387510d9a))) (q (q (w 0xd02612c31d1849 0x16246104c2d8312 0x146439a4589982e 0x189c54186469843) (w 0x1814346815f02b2 0x30be1298257049e 0x30bc618c1550689 0x162660b86690b12)) (q (w 0xb7a4a7c5a3129d 0xc0c5b04c2f8606 0x30ce1f4849e96c3 0x1d1261ac56f160d) (w 0x12043ca4c37912a 0x309c5e98c368903 0x1e563348c170dce 0x15bc3ca8b070c8d))))) (q (q (q (q (w 0x19a42c482710dce 0xd0417a88d28f2b 0x15bc334879502aa 0x305c2c482710dce) (w 0x1e562bd87448b13 0x1624469c54b0ea5 0x305e08f8498960f 0x15d4613cbfb0b41)) (q (w 0x60c3f34c378ea2 0x30e638b87b70fda 0x1d3a61bcc370d99 0x1bfc61b85ab0a22) (w 0x16243a98c390dce 0x85c2c94c37960e 0x15d458286689877 0xbec366875104ee))) (q (q (w 0xbec5824c3d8dfe 0x19a437f8c370c8e 0x2c1c3a882770aea 0x21ba61bc6e70d9a) (w 0xb24583875117f6 0x1b9c61b862717a6 0x21be33486ff0d9a 0x2c1e2a983e90941)) (q (w 0x1cd23f6c7ed0b41 0x41c49e4c37879a 0x93c2aa868c927b 0x1edc3cf4c3f84a6) (w 0x1d1c45b874f0b52 0x1b9c43785890ea6 0x146c3a54c418e8a 0x31063668c410ac6)))) (q (q (q (w 0x2edc621c54b0ea1 0x1d4c17a86cd0dce 0x30ac32381070b12 0x1d4c61f86691882) (w 0x311643786e70b12 0x245c0aa87d9180d 0x19a40838c450686 0x30fc6208c2b0c8e)) (q (w 0x21bc37385890ea6 0x21be191868c8b13 0xb72603c2471221 0x30fe1148c2b855a) (w 0x202a620c07d0455 0xe3c5d84c45980e 0x158c6224bb189de 0x1bfc60f86cd1412))) (q (q (w 0x1b9c35987530cd2 0x30fa504c7d90b12 0x240c3734c3f8ade 0x8ba622c7530b4a) (w 0x30ae3a9856f1856 0xb72623c50f0e9d 0x311c11f824304ea 0x15bc34587490e2a)) (q (w 0x1e403e8c3f0e6a 0x16243598c2b00ee 0x1b3462286e70ea6 0x4360868110847f) (w 0xab40de85b305c6 0xab611781c10223 0x1acc34587490e2a 0xbfc18086cd0ade)))))) (q (q (q (q (q (w 0x30fe11d833c9857 0x1c540884c478452 0x1e42b7868b0e92 0x1c43028185188e) (w 0xc0417f86471856 0x311411f82f50606 0x1d4c2c486b30d9a 0x240a088ca090dce)) (q (w 0x1edc3a387530b4a 0x144c3a5423f8dce 0x1d3411f8c2b8ac6 0x1b34373811103e2) (w 0x1d1c3db85890d66 0x70c40541118cd2 0x1b342d085a3045e 0x1cd460c8604847f))) (q (q (w 0x62411f807d00e2 0x15bc17083030c8e 0xab211fc6690392 0x15bc170830105fe) (w 0xab403e8c20855b 0x1c5411f85630e96 0x724366868b0e92 0x1d3a11fc7d90cd2)) (q (w 0x15bc2d085a30a16 0x44411f81f10e9a 0x1acc37387531412 0x30ac36642ad8b12) (w 0x1a2c3ec82ac8d17 0x1acc11f81f10e9a 0x162450481110ea6 0x8fe2a581118dce)))) (q (q (q (w 0xab63db86cd184e 0x310a345c7470b5a 0x1b9c34587498aea 0x21ba345c6ff0222) (w 0x16a4156486f863e 0x1a2c08888b70e9e 0x1dc2da42ad8e8e 0x1d2415645b580f2)) (q (w 0x19a2156c1110dce 0x142c3a6468b97a6 0x1682171c2e303e2 0xacc2d047499872) (w 0x191c3a4862717a6 0x9dc334814705f6 0x72417141478d9a 0x19a40a385ab0e9e))) (q (q (w 0x191a0a3c6cd04ee 0x1fb43f38183187a 0xace3668bfb0e2e 0x7241598333176d) (w 0x2fec0a382c90c4e 0x1b9c334854b0ea2 0x4442c486b30d9a 0x1b32088c6ff055a)) (q (w 0x51e33481c91082 0x526038815f0291 0x1814159c1911831 0x189c5e987ed0292) (w 0x7240a382f5122e 0x2edc36641478cd2 0xd020a4c6690392 0xbd448b8bd3120e))))) (q (q (q (q (w 0x7240a385990292 0xbd45db41478cd2 0x1d445fd81468293 0x1b343738111047e) (w 0x1e5415685890d66 0x114c2c241118dce 0x1d120e4c56f028f 0xbf42b785ad028e)) (q (w 0x51e3a386e70ea6 0x8fe1ac85db087d 0x2252156cc070d65 0x1a405342e381aa) (w 0xd6641985a08667 0x2ac20a3c1470dfd 0x26543a8443f853e 0x176e0bf813e8b13))) (q (q (w 0x16263a5854b0b11 0x16223a4ca3f15c5 0x1e562d686e70a26 0x284a3f6c54b15c5) (w 0x1e54373874d0af2 0x1d1c0a386ff0f6e 0x21042a588329083 0x21060a3851b0e96)) (q (w 0x241e3a5854b06b1 0x1d22504c5890dcd 0x1d3c2a582470aaa 0x1acc0f88a090a1a) (w 0x1b9c3ca874d1082 0x1d1c2d687b70222 0x1ec20a3c1470dfe 0x1e5639a874980fa)))) (q (q (q (w 0x2b8a420c1cb15c5 0x2ed2504c22d0376 0x1d340f88669022a 0xbf4288850b0d66) (w 0x127c46483e89427 0x24441258605030e 0x1d3427788ad0c8e 0x169c38b851d0a2e)) (q (w 0x1d3c1568a130e9e 0x1d4c0a387451426 0xd620a3c6ff0dce 0x1d3c2a5874b0b56) (w 0x15ec156c5110a36 0x21643a843598e8a 0x1d342a5838f03e2 0x143428587350e96))) (q (q (w 0x1d142bd81470a1e 0xfbc3f448598dce 0x15ec28989069427 0x16ac2c449078b56) (w 0x310433445898e9e 0x7c42c485190e6a 0x21643a789070e9a 0x1bfc37383590d66)) (q (w 0x1e521acc745028e 0x91c3a786690a1e 0x15ec1ac82ad0d66 0x51c37f86e70e8a) (w 0xab60c6849a828f 0x19a20a3c7d9028d 0x226424f4359983e 0xd661ac86fe8b13))))))) (q (q (q (q (q (q (w 0x9846124147828e 0x21660a38341068a 0xd041a2826110dd 0x15b43ad486f828e) (w 0x15a43af49078ad6 0x9ee2e4827a947f 0x27022e4c07112ed 0x4645b649c183fe)) (q (w 0x308641c8490983f 0xbbc1798213065d 0x67c058827a984f 0x9ee122822a8163) (w 0x532578c4ef15e1 0x542615c4910842 0xc2261cc4950842 0x15b42c243098b7a))) (q (q (w 0x28fe2b68a3e8b7b 0x30f62b585690f01 0x1d82620c3070c89 0x1c02621c7890ae6) (w 0xf5c43d4c458ada 0x311e1c5803a90f7 0x2a4c30183cd0c1d 0x28fe51f8c429527)) (q (w 0x44a621c56b0ecd 0x15ac36e4c4980f2 0x313620b8b7e9897 0x1d72627c5a30ed1) (w 0x158436a4c5188ee 0x2c2c32e4c538aca 0x2f4c06f86169617 0xb3c0d54c55883a)))) (q (q (q (w 0x23d647a875e98af 0x2e9262cc0dd14ad 0x17fa5d2c1b9001a 0x18da2e4c6c50b92) (w 0x3408d48ef91de 0x15dc3c04c5b8022 0x30ac2d04c5d8ae6 0x317e2bb87669857)) (q (w 0x318639e85710e81 0x1252490c2471241 0x15dc39e4c639526 0x9141374c658e6e) (w 0x31a60d182bc98cf 0x19ca635c007001a 0x114c5894c6d93ae 0x2dc20d80d298df))) (q (q (w 0x184c2298606816f 0x31ce03e8a1e98e3 0x190263ac41b0171 0x257433c4c77943e) (w 0x1944084875c92bb 0x2445d282f298f3 0x117c22d85d498f7 0x117e4eb864e88b7)) (q (w 0x31f617880c10235 0x31fe08a857b1855 0x53a519c3691465 0x17a2640c07d020e) (w 0x268433b4c83820e 0x2d0e1948b42990b 0x1d82643c55d0ca5 0x7445714c898ade))))) (q (q (q (q (w 0x323603887b09917 0x1d0a647c81d0b41 0x1d243aa4c919222 0x29c43d887009927) (w 0x1b3a64ac6df0cc2 0x273a64bc74501c2 0x111445a4c9983a2 0xcce12f8332888b)) (q (w 0x308a222c4450921 0x42461548b58352 0x1d7a64dc75f0ca6 0x317662e875b0ae2) (w 0x4fa64ecb4f1249 0xc5a54c9f80d2 0x328601a80a09697 0x2e6e0068b4f1735))) (q (q (w 0x2f5e003801117ad 0x482651cc750205 0xcca652c003000a 0x454361433387ca) (w 0x329e51f85a087cb 0x285e1d78a171589 0x31a2635c09118d5 0x15ec6444c69834e)) (q (w 0xe4602283909913 0x2fd2154c2a917e9 0x17c0514ca98386 0x32b62bd87549957) (w 0x19da50bca17027d 0x38c2e64caf8ae2 0x31742d04cb181ce 0x2bb62b18aec9967)))) (q (q (q (w 0x241c3b085770f05 0x246648c86ce920f 0x32d63c3856d0eb9 0x32de18b831314fd) (w 0x32e639e84ef0e7d 0x1d4a65dc0cf0205 0x158c36647f38fe6 0x19ca629cc530e96)) (q (w 0x442f24cbd8aee 0x1dea65fc00d000e 0x3306419874b0aba 0x1782643cc870c8d) (w 0x330e00680070022 0x1902662c57b0cd5 0x13541b24cc78f9a 0x3116622870e9993))) (q (q (w 0x1902665c5730e01 0x16542a04ccd82ba 0x7c449c45418b2e 0x333e11d8bf49273) (w 0x235249cc2711271 0x8445d24cd188aa 0x442af85de99a7 0x33565028007001a)) (q (w 0x335e33b855f0cb9 0x33662af855b0da9 0x2f0e66c8bc30db5 0x1e0266dc15d0c7d) (w 0x33765e086f50af2 0x168266fca510459 0x15c43c14ce199ba 0x3396668863c99c7)))))) (q (q (q (q (q (w 0x339e3c188b70efd 0x308a674c38f1295 0x180a675c0910022 0x2eb2605c6671816) (w 0x19ac324807d02ba 0x197a676c6e90e6e 0x17ca677c6730af2 0x19d2678c15d02ce)) (q (w 0x255c4ba4b87970e 0x199c50f864492af 0x33d60488c2299e7 0x33b267bc56f0de1) (w 0x41c46d4ced943e 0x27c04d83ae99f3 0x15e42b586f699f7 0x16a42d2878699fb))) (q (q (w 0x2c6e58d867899ff 0x340637981f10efd 0x19e2681c9070b41 0x31aa682c6730ad6) (w 0x2d02635c1b90022 0x9aa4dcc0eb1372 0x2752683c1b5036e 0x5cc2fa4d098316)) (q (w 0xf34587417399e2 0x1b9403e865e9a17 0x343e03e86789a1b 0x1cd20e2c1c50de5) (w 0x156c3bb4d1196c6 0x1cfc12486029a27 0x345e11d87b89a2b 0x1ba268cc5750ced)))) (q (q (q (w 0x32243ed4d1b943e 0x2bb6576865c8fb7 0x18fa644cd1b0c7d 0x197a676cbad19da) (w 0x299c46d4cc5998a 0x1e2268dc60f0cea 0x1bd268ec5750ade 0x347668e86f70ad2)) (q (w 0x1d6268fc56d0c0d 0x347c3094d218ada 0x2fde5fb866c9a3f 0x19b2691c1590c95) (w 0x41c2f94d2597ea 0x349e53382490bfa 0x1d7260acc150dcd 0x1d52694c651143e))) (q (q (w 0x20f2695c6091742 0x19cc32f86371796 0x34be33c8d2d8cd6 0x19aa698caed0b41) (w 0x22fc36e4cbd997a 0x34ce1868c00917f 0x30ae63f8bcf1855 0x34d63ae84770c0d)) (q (w 0x34de0388159143d 0x1d143738afb0c09 0x15cc2bd86f49a73 0x5a40b186209a77) (w 0x1ba42ba875e9a7b 0x5ec30b4d3b9a76 0x158c3164d3f82d2 0x15cc3194d418c3a))))) (q (q (q (q (w 0x15ec3614d438c52 0x10e42224d458d9e 0x1842222c0dd0b42 0x10e42ae87850f56) (w 0x445a68cf48f57 0x29f60088a7c99eb 0x58c2f8825b1739 0x2cdc15f4d4782ce)) (q (w 0x58c0ae8614966f 0x185c0b786369a93 0x320430f416f9a92 0x122a640c6150c4a) (w 0x26ec3a74d4b80fa 0x1f467649bb8e6a 0x32be657867299db 0x19d250ec5771439))) (q (q (w 0x2ef26a6c5f508ee 0x1c42fe4d4f974a 0x99c6614d5182a2 0x6141a24d5384b6) (w 0x1d726abc2611aab 0x31cc3a14d5988fe 0x5e430b4c738caa 0x58c2f8417982ce)) (q (w 0x1d626adc1790bea 0x1df26aec7450ac2 0x181a6afc7530ac2 0x22846b0c73700ea) (w 0x2b8a6b1c75d0c0e 0x32e42c34d659036 0x11fc3854d678e86 0x35ae3a486fc9ad3)))) (q (q (q (w 0x4e409f841901a1 0x24942a780908833 0xafc0eb80f29adb 0x30026b7c925057a) (w 0xc745394d71830a 0x33de67e8cf69ae7 0x1cda6bac0710915 0x58c4aa8c5998b2)) (q (w 0xc8418e8a7c92ab 0x61423b8c709aef 0x20e43ae8d770682 0x1bca23bc48f08a6) (w 0x12426bcc75d18fe 0x58c4aa850f08ee 0x1bdc44a876088ef 0x3740b184771af7))) (q (q (w 0x35f644a873688ef 0x355c42d4d7f8dca 0x31c26c1c2611b03 0x12442be845318a2) (w 0x143c6c1843902c6 0x11dc0da81b312aa 0x27124aac4390afa 0x239c6438c51864a)) (q (w 0x22dc2a5875f0f56 0x157406e841d02c6 0x11de21c84770f57 0x35ee06e81631af5) (w 0x152c0da8c8b1981 0x10744aa84771af6 0x35bc2a7801088ef 0x1e224aac2890fee)))))))) (q (q (q (q (q (q (q (w 0x3d4113895511ea 0x157421c841d02c6 0x258a3d5c7ab08ee 0x2ec4fc88bb09d2) (w 0xafc079800b1356 0x3302274c28916ea 0x11dc3d584e9099e 0x11de20e80f5044e)) (q (w 0x31623d5ca571afd 0x58c23b88f5888a 0x258c28a8c8e92c7 0x10744aa896388ee) (w 0x1e224aac22701ea 0x329a61ecc3d19c6 0xbba4aac47712aa 0xc440b1828911fe))) (q (q (w 0x23d60b188f491ff 0x23fc47a85151965 0x23d623b896312aa 0x23fe67e8cf70f05) (w 0x107407a822709d1 0x13a623b8ca712c6 0x98413184451a69 0x23d44b184e9156e)) (q (w 0x11160b1843908ee 0x30d419f83210c8d 0x1a343a986e704ba 0xaf4263854888ef) (w 0x53403e8a6489d3 0xf5c58748f582a2 0xf5c1248b0e92ab 0x21660c2885892c7)))) (q (q (q (w 0xd0419f82610329 0x29960d981b5065a 0x1e563a287950dcd 0x2494565890b09ad) (w 0x144c285822718b3 0x323e229847e9917 0xc8419f821b0281 0x111464587949967)) (q (w 0x2b2c4924c8b82c6 0x130c15e4ce38a1a 0x338c28f8acb19ef 0x33f61be842e99c7) (w 0x242c286843101de 0x34d44c0851e9a6b 0xe7c02e498199c6 0x89c645898099c7))) (q (q (w 0x26060b184450f2a 0x1a72645c3211ae1 0x29440ca822d0642 0x1eaa69ac2271332) (w 0x35c60b18d6f81aa 0x35be0e88d6f0585 0x33f249dc1b31275 0x3bc49d8acb1216)) (q (w 0x33f40f282c299fb 0x35545324cfd9ade 0x33f44c04d6f84c2 0x1e5622281630f2a) (w 0xafa4c0c1631129 0x1d344c080d51272 0x1f6c3a286e70a2a 0x1bdc08a87609273))))) (q (q (q (q (w 0x2b2c48588ae99fb 0x35ee1138519124a 0x24e26c1c48114f5 0x24e63ca84451af6) (w 0x6141a0831d1655 0x26043734b2b9916 0x360c53e49818e8a 0x4bc093805c9af7)) (q (w 0xd140d683c10786 0x10bc0f48351067e 0x1454102893b1596 0x3b407782270366) (w 0x181c08a85fc840b 0xf060a8814d00e2 0x111406a82051301 0x3d449c8a650f2a))) (q (q (w 0x6cc3fa4205891e 0x81649c82050586 0x24921e1c1e5130d 0xafa3cac28919ee) (w 0x79415e49398512 0x81414487951277 0x12043a24205844e 0x323c2f047958dce)) (q (w 0x26063f186910d12 0x9ac0ca831d067d 0x35fa532c1b71332 0x33b60b18ced02c6) (w 0x2cac69a8a651af5 0x123c11384cb19da 0x14640dd816301ea 0x11140b187951712)))) (q (q (q (w 0x1e561138925057a 0x1e52532c83d0c89 0x1e5606a82bd0052 0x1e5405e829f0529) (w 0xc844da4795840a 0x1d041e78610936b 0xa5414d88f0879f 0x33b61138819000a)) (q (w 0x33b467bc4c3087d 0x1cda676c2bf0586 0x1e0a605c6e51816 0x33b269ac6f703e2) (w 0x2b8a3cac2050f2a 0x8143ca81b503ca 0x327651a8c9c8f2b 0x33b611387950a1a))) (q (q (w 0x261259ec27d1679 0x30826bdcb4f16e2 0x3b46bd82bd1656 0x123c63189bb01de) (w 0x318e26182c29377 0x33b463185191375 0x26ee0b184450f2a 0x15626bdcd7b0579)) (q (w 0x249413e84d706c2 0x33b44dd82271aff 0x1de24ddc795040a 0x36163c28d838ab6) (w 0x361e39d855b0e81 0x7a419f830f1841 0x58c3ca89bb091e 0x1d14647874e9377)))))) (q (q (q (q (q (w 0x26b2569c75315a6 0xaf42ab8c21898a 0x5026c4cb4f001a 0x105c20d81950232) (w 0x15641a0825b0436 0x36240db830d130a 0x2b4c4ec80ed1302 0x58c07a8c63091e)) (q (w 0x11144dd8795040a 0x104c4d6444599da 0x26ee1bb84329303 0x33b46bf85190889) (w 0x11163ca8205044e 0x1df2569cd130f01 0x28fc2c287890ab6 0xc3c41c8a3f0b42))) (q (q (w 0x123c0f4833f05ea 0x8143ca8445099e 0x111603e884e840b 0x2d423cac0d511e9) (w 0x23d600681b9000e 0x8125a8c8b70409 0x15ec39b4ced8a96 0x78419f4d898dca)) (q (w 0x35c26c5c2bd124a 0xcfa631cc630a32 0x1414a4d179a2e 0x2b8c0f281d9124a) (w 0x81411382958aaa 0x1682631cc6319da 0x4a44ba4d719982 0x654108821d16da)))) (q (q (q (w 0x130c15e8d7b169e 0xc4419f8341099e 0x271a6c6c48f1af7 0x2d3c0ca89df0252) (w 0xd040f4892516e2 0x2d3a4e3c311067e 0x2adc15f82c303c2 0x36344e3851e9b1f)) (q (w 0x2d4407a848f044e 0x35c26c6c20518c6 0x7a426b8c5d1316 0x145428c8311067e) (w 0x36346318b5119da 0x25742484205840a 0x355c5734b51840a 0x35bc5734c638682))) (q (q (w 0x81407a848f0682 0x5540b781790bea 0x2d4610280f516a2 0x132c4928acb1239) (w 0x2dac676c4d309a2 0x19945a884390cd2 0x2dae1028667044e 0x14a26b8c18518c5)) (q (w 0x118431b8d71170e 0x19d41e6867916d6 0x2d4421c866919da 0x81433382270cca) (w 0x5e46b885f496a3 0x3d45a8817982de 0x2dae2878b51840a 0x23f2676c2051a99))))) (q (q (q (q (w 0x2dac33c8ced1ae2 0x2e1c43448fd840a 0x8145a8850f0cea 0x21a46b78c5890d3) (w 0x10e4334850f0a32 0x123c113817911fa 0x21a65a8820501ea 0x23ba47ecaa70ce9)) (q (w 0x5e433588fd18a2 0x3d44348205116e 0x154c6108ae282f3 0x5e421c86690aaa) (w 0x5e643482050a96 0x152c477c9950ced 0x81432f81790ce2 0x2ec4bd417990d2))) (q (q (w 0xfec17782ed057e 0x21a6332828916ea 0x19dc2b4895d0b01 0x132c33a84ef0cf2) (w 0x21a433c85130ce6 0x23f6247820502f2 0x209e2478869104d 0x209a4bdc4d31939)) (q (w 0x19dc47e86710ab6 0x19e40bc848f10d2 0x5e46bd8827840a 0x2af247ec48f01ea) (w 0x23f4338855b138e 0x123c11388690cee 0x209c0bc820501ea 0x2a0c1908c6a81eb)))) (q (q (q (w 0x1c412487b882f3 0x2e7418e816e840b 0x5e42a7832c904f 0xd041a28219104e) (w 0x18a2413c4cf02aa 0x87413548fd95f6 0x6044da833c938f 0x2af6196833c954f)) (q (w 0x23f62f888fd0c3d 0x2e7257dc55d1935 0x18546458185141e 0x258c58085f116a3) (w 0x187c31a86310c5e 0x30860bc88d096d7 0x316668382a3067d 0xd141a082191851))) (q (q (w 0x181a64dc18b1853 0x35e43b0875b12c6 0x23fc24788391856 0x14342678b6b1842) (w 0x209e07a88270a26 0x1814615c9630ea5 0x12cc413880b0e9a 0x14342678b6b13ba)) (q (w 0xcb2413c0f50a26 0x62c1a2834104b6 0x2dac610854f104e 0x3d4289850d099e) (w 0x31642618ae2904f 0x326c413850d044e 0x3d42678b6b1842 0x1d3a413c5130a1a))))))) (q (q (q (q (q (q (w 0x2dae3a686051856 0xd1247ec0f511f9 0x6046108c2b83d2 0xe2c3ca80fe9937) (w 0x5cc49284d718ea 0x89c28585151936 0x216a3cac82711fa 0x1e5442dc1b303d2)) (q (w 0x1e5647e854f1936 0x316463acab115c5 0x209c113850b0f2a 0x9c461a8b508f2b) (w 0x187c31a8d6f124a 0xa6c4924b51891e 0x98412d8179065a 0x2d440c583450682))) (q (q (w 0x209c07a82270f2a 0x1e56075843082f3 0xb0c62cc02d03b1 0x78c4dc4ced8866) (w 0x3ac21882c30806 0x6cc1308abc9373 0x2c945714abd836a 0x2d4447e4b25924a)) (q (w 0x23f641380f5044e 0x1df43bb89630c15 0x248c5b54b518ef2 0x7845a882c301d6) (w 0x23fc1a28b5184c6 0x30826a6cc210302 0x604610c34504c2 0x35c614080909adf)))) (q (q (q (w 0x35326b6c2271ad9 0x23f40bc88271ade 0x1df461a864c9a9b 0x2b2c3ca4d6f8dde) (w 0x11dc5b54795924a 0x5e447f87951246 0x9c46b7828111fa 0x209c6a68227124a)) (q (w 0x23fc5a8833e8503 0x11de0da81b3065a 0x23f441381790502 0x8646b642819a9a) (w 0x2af40c58341068a 0x353447e82810316 0xa7c5924281904e 0x89c23b8b51924a))) (q (q (w 0xa0447e8179104e 0x214459241799a9a 0x5e40c58abd124a 0x89c47e82811a9a) (w 0x25542fa4179904e 0x8ec57482610cea 0x2a0c468834515ce 0x19e407a86170302)) (q (w 0xa060bc85130ce6 0x30141c785190ccd 0x144c339866b1796 0x19e4140863708c2) (w 0x19a2140c1790cbe 0x185a23bc9dd1342 0x209e0bc80f51936 0x19a23cac9b90f29))))) (q (q (q (q (w 0x19c42b787951246 0x185c11388270cbe 0x5e4140867901ea 0x197c140867111de) (w 0xa0645b817982f2 0x28222b7c54b02f1 0x17c4683856f00e2 0x89c19f8c510476)) (q (w 0xc9446882810c2e 0x3202140c0f502f2 0xa0430b8d490a32 0x3d4319855b0c5a) (w 0x18cc2ba85a10ade 0x1e5607a861f0ade 0xc7c413c261197d 0x33c41a083451152))) (q (q (w 0x1d7a428c15502ba 0x23be57d855d08aa 0x23bc69c818b10dd 0x30e2437ccdd190e) (w 0x1e143a0807d079a 0x144c43748ef8aba 0x2254324486f93ba 0x144c67048fd91ba)) (q (w 0x1e542b7886f0ade 0x15bc14a81790502 0x5e4428822702f2 0x152c64242818502) (w 0x33bc3ca89dd0cd2 0xa0614081790a26 0x5e4140856f0529 0x21ec2f84179844e)))) (q (q (q (w 0xd0419f81850476 0x18bc2868631061e 0x3d431a81790a26 0x185423085808503) (w 0x143431884ef0502 0x18d4289862f0ad6 0x1fdc3fa428181ea 0x15be14489cf052b)) (q (w 0x18b42b7899d0c65 0x5e407a86350502 0x13a400686b88503 0xafc28987f7167a) (w 0x13a64e781d10512 0x23bc3a98d110e9d 0x27740bc8901190e 0x144c61e85a10a32))) (q (q (w 0x5e414084e90996 0xf0c4e7456f844e 0xf0e0bc856f044e 0xb0c0758cc1194d) (w 0x25ec6bf81b51562 0xa041e18179044e 0x2bd46a442818ade 0x7a465f43c382aa)) (q (w 0xd041a2830b061a 0x5540ae83c31202 0x209a140c1790502 0xd041a2830b061a) (w 0x1fdc5d243c39202 0xc441448b730aa2 0x25d409489bc8adf 0x22dc13589c70422)))))) (q (q (q (q (q (w 0xc441a08195156e 0x2adc247822703d2 0x255a3cac1790502 0x143428c89c71526) (w 0xd040aa8ab7044e 0x1fd60bc82810622 0x2ef417782bb1291 0xaee1888a35169e)) (q (w 0x24413c387155d 0x269c16181d910fe 0x4145ae89e30a3e 0x9ac4e38211137a) (w 0x89c2b787f50576 0xc441a08155156e 0x5e414087951202 0xa040bc8ab703d2))) (q (q (w 0x80c2898b8a8adf 0x2e745de82ef167a 0x62c12d826116e2 0x2adc1a0856f18a2) (w 0x5e418880f5044e 0x277433842818502 0x32142d086690ab6 0x21a433b86790ad2)) (q (w 0x123c0bc80f50c2e 0x98c15d456f8502 0x19a215dcab70a1a 0x15c423b47958aba) (w 0x21a433b85130ce6 0x5e407a8617091e 0x15c433944778502 0x8445ae85a113c6)))) (q (q (q (w 0xc4433b8a7f138e 0x19c42ad81e91a0e 0x2adc48082bb08ee 0x21a433b8b670ade) (w 0x3d40bc82810c2e 0x1d3a07ac48f044e 0x1d720bcc6310872 0x15843a742818b62)) (q (w 0x158432342bb8ef2 0xe9460444398c9a 0x260a23bc5050a06 0xc84407456f87fe) (w 0x203e1cf8b188feb 0x2da428c1eb1671 0x89c3c640b7854a 0x21a61538c548f1b))) (q (q (w 0x51a437c2611aa5 0x1224601485990b2 0x21ee24289968913 0x2cea477c57711ad) (w 0x11ec4a74923817a 0x253e6a38d3c9293 0x22224abc5791475 0x5fc60d48898ae6)) (q (w 0x26760b28a48932f 0x2e1a4d0c16517f1 0x62c1e149a79a4e 0x120e2418bfc8787) (w 0x239a0cfc19f04e9 0x123452b427588f6 0x239e2b4895a88f7 0x2222242c4851439))))) (q (q (q (q (w 0x16ac49048898aca 0x256e2b08a329243 0x287a13ac15d04e9 0x16940e449b982ba) (w 0x261410888a68393 0x28ce0488d4e943b 0xcfa51dc4a50bb9 0x2abe18f8a499a0e)) (q (w 0x17f4372807511d1 0x2af6108820691d3 0x8b2574c4ef0ecd 0x19c257dc7690f16) (w 0x9245a24b199722 0x1d1c245862a9673 0x2d9e03a84889677 0x2dae334855d0ced))) (q (q (w 0x7c468082490c19 0x278c28a83989717 0x2fe608586549723 0x194a5fec15f0be5) (w 0x19dc308875f1a6e 0x237e46f86169807 0x302633a81570ca1 0x30e6186830b14e5)) (q (w 0xcf262ac15711b9 0x55c5fe4c81863a 0x7a46354bfd91be 0x1d62642c2190616) (w 0xf44244436986d2 0x25e64bc82ec990f 0x7f264dc51703f9 0x1cc2454ca78a36)))) (q (q (q (w 0x1824691866c99bb 0x2b94081417382e6 0x145c47f4ae5893e 0x19344b3867099c3) (w 0x259e3a586ef0c5a 0x18c2677c51d0dc9 0x15a43c34c099812 0x55c3254cf18f0a)) (q (w 0x348e1b3898c9a23 0x346a693c31d1859 0x210268dc1550322 0x93c19f4841836a) (w 0x2f8c3744d378642 0x194a69cc63f0bfa 0xfa26a3c63302ae 0x11ea44bc801112e))) (q (q (w 0x2c043c04d4981aa 0x46a580c6530dea 0x1ef43394d4d8312 0x353e1de84988f7b) (w 0x24926a9c7e90b25 0x15ec3ac497d92fa 0x5ac2fa4d6d8dde 0x5ae5fe88df0c6e)) (q (w 0x1daa46fcd190cbd 0x1d9a5fec6eb0aea 0x19aa68cc6eb0af2 0x346a6b7cbcb1756) (w 0x354432f4d1b8312 0x19c446e864c9aa3 0x34e669c865e9af3 0x19b2137c26f0c11)))))))))) (q (q (q (q (q (q (w 0x2e1c1154c939926 0xc8c6004d7b94a2 0xd0c29885929803 0x36362358325093a) (w 0xcf26c8c2871711 0x2ec5794d9384c2 0x1982579c0f30026 0x65a69ecd3d1a7e)) (q (w 0x365605480a500be 0x365e054812f0149 0x19d22edc05f0bb5 0xa1c15f4d9982d2) (w 0xbc418c8b9a9b37 0x316c0e589ce9b3b 0x2dcc17983150632 0x2e6a6cfc28903fe))) (q (q (w 0xbca5cdcd9d03f2 0xa1c0d24d9d928a 0x1cda6d0c2f105de 0x20726d1c7410ae6) (w 0x14546c44da58a2a 0x1a042bd86909b13 0x3240bf80f89b4f 0x36ae2bd87009b53)) (q (w 0x3172666cccd0cc1 0x4646cf8dad8a2e 0x36ae6d586de9b5f 0x33340ba81690c6d) (w 0x33360b485cc82eb 0x36c637e81690ccd 0x36ce38381690ce1 0x1a126dac31b1b41)))) (q (q (q (w 0x5a46d54ccd999a 0xdc0514dab998a 0x36e620d81409b6f 0x10c42068361164d) (w 0x36ee2858c5c964f 0x1a02494c9291b41 0x199a6d0c5e70af2 0xb7a6dec673090a)) (q (w 0x167c2fa496d92da 0x123439b4dbf8cea 0xde4246cbcd0cd6 0xde63ec80ef0866) (w 0x363251ec8251479 0x121c33c4bcd8312 0x14542464d8d8ec2 0x173424386909b83))) (q (q (w 0x371655289369b87 0x326e3c189057a 0x61c136822509aa 0x221428184790262) (w 0x257e4af805b009e 0x280c28184d50f69 0x2040c984690262 0x127c6e3895f078a)) (q (w 0x47c2a584990a9e 0x1edc2a48817085a 0x370c007848d01d6 0x12bc1bc87d901da) (w 0x1d74243867492bf 0x1ba410286069b93 0x816243875b0d6a 0x3c3db8403182d))))) (q (q (q (q (w 0x353e6a787b69b97 0x34b42438a3d0dd1 0x10ba51ec2471b1a 0x370c2468dcb1a9e) (w 0x353e3ec837901da 0x34b26e0cdc1095d 0x1edc0c48191040a 0x151c4af4205918a)) (q (w 0x257e24685150a3a 0x5541028a3d10ed 0x280c28e849f118a 0x257c45d842f06e2) (w 0x1edc20b811f0a2a 0x3b46e1800f091a 0x152c6c68dc906f2 0x257e6e08d4f0fb2))) (q (q (w 0x1edc6a7c7e90931 0x147449c82049b83 0x28f446242059b1a 0x81443b851d1272) (w 0xd9444f8a0302aa 0x21e46e08dc90806 0x1f644af88010f6e 0x1f644af85150862)) (q (w 0x21de2018430840b 0x257c4008205023e 0x1522102c7b70fb2 0x1232400c28b080e) (w 0x2a642184205840a 0x1262462c8790026 0x21e43f488c507b2 0x12346e1801301da)))) (q (q (q (w 0xf663ec83790f6e 0x121e3ad84870ce5 0x21e4462836313e1 0xf642468dc301da) (w 0xde63ec820506f2 0x1edc2a9811f1b81 0x104c446849887b3 0x3c1ec89f1082e)) (q (w 0x1f64246898b06f2 0x10ba102c2050f6e 0x370a1a8c35506a2 0xfda1bcc00f0026) (w 0x143c10243d9870e 0x2e605c82c0840b 0x81628c82050919 0x1232160c2470a49))) (q (q (w 0x100c4ac4205840a 0x12de25284b6918b 0x47a4afc07114fd 0x1f641a88a3d9586) (w 0x1edc24c848d0f6e 0xde600483789533 0x47a345c8690d15 0xdc43f448698a9a)) (q (w 0x143c4248dc89587 0x113c2ce8599090e 0xde43f48d8d091a 0x123428a87b71532) (w 0x60c2a58aa4890f 0xf1428a839a8b33 0x166407880030046 0xdc44c589fb10f2)))))) (q (q (q (q (q (w 0x81424f848706be 0x1f643db848d1532 0x121e20b811e840b 0x2a642468379040a) (w 0x2da437b42058f6e 0xde631f86f10de6 0xd92246c381085d 0x80c0d2459d8e56)) (q (w 0x1f664e487e88f6f 0x18f254cc2050b41 0x363636e86d7107a 0x1e0c3a184850ec1) (w 0x2fe65fc87609b83 0x370422482810eb5 0x33a43094281840a 0x9c01184329b87))) (q (q (w 0x37065fc8dc0804f 0x1c043848b610e1d 0x23f26e4c70b0c82 0x2d8433a48fd840a) (w 0x2d8633586730c6e 0x1e0c3a18bbb0ec1 0x2f2c2424dcb8cf2 0x5940ad85f29b9b)) (q (w 0x37462cf86609b9f 0x31b63358c6d0ccd 0x184a6e9c205124d 0xffc6e94dd580e6) (w 0x1b142b187069baf 0x376e10288cc9bb3 0x377636789890eb1 0x19b26efc56313ad)))) (q (q (q (w 0x17b63b38bb30bda 0x356c3158bd50cd9 0x1ce424087369767 0x356e6d8873897ab) (w 0x36c63b381690e11 0x359a6f0c1690e01 0x1f746f1c6fd05fa 0x379e2f687549bcb)) (q (w 0x19aa6f4cbbb0ce9 0x36c43394de19bc2 0x37ae4c486d09b63 0x19226f6ca011b91) (w 0x19826f7c66b02b6 0x37c6320862102ae 0x254a6f9c1610c29 0x2fe42424953840a))) (q (q (w 0x8145264bf98ec2 0x28b65168700949b 0x1d0a248c2050921 0x37a43ae4de59bca) (w 0xe3c16984849bd3 0x37d60b4847e85a7 0x24726fbc1610df5 0x814484456f8ade)) (q (w 0x181c0f88c669213 0x238a6fcc75b0e02 0x20f44094dfb87fe 0x1914531873d0a22) (w 0x56c5d64a638e86 0x3734339864f00fa 0x2eac41e4dfd840a 0x37fe4d8891c907b))))) (q (q (q (w 0xb443ed8bcb0a1a 0x3806102844f154a 0x19ac3ad883d0c91 0x20f628888131c02) (w 0x298c41e8bf90f05 0x244241ec50b089e 0x21ce3a186fd10e6 0x301463381150be9)) (q (w 0x298e10281f1071e 0x298e53187b10cc1 0x298c38489a90c19 0x184a4d4cdf914a2) (w 0x26a43878d3504f6 0x6240c38a5110e6 0x144424f881302aa 0x1194168844f1132))) (w 0x10e7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,16949685320931284596141119062757670946),(19,14429577351),(25,7416311777694326096007),(54,918845935957803149),(66,932325396946477086),(68,932341339932188702),(71,113261375783055),(72,98968060395688),(88,282270278373146871828672757766),(90,7822230223157177032840),(91,10470252693),(92,7822243737254594003093),(96,103366643761299),(97,133055739748507),(101,64383048328715367900954771),(122,7121267441558950232111),(134,117570471193471488694116358),(136,117660227911766),(137,122407096840658888262115334),(142,12483526811),(143,1013426478418354370),(163,117660630597718),(164,851243555451494426),(165,28413114212497433196412942),(181,85772108693537),(183,85772108308513),(185,123155772473377),(186,105563586043937),(188,8855401009271242760281),(207,2028404386284037923462673126735878),(208,194621209362531),(209,873790146729820294),(210,873792345753075846),(211,873796743799586950),(212,124804368777350),(213,14905419600110310195234),(214,873791246241448070),(215,873793445264703622),(216,873797843311214726),(220,107214464712872),(223,2089335797133173826439968242941962),(226,8855274904080005603375),(228,563003285842657339),(230,788223404620783751),(236,1035923583082487942),(237,1035927981128999046),(249,2170465435547780508135207559380998),(254,11677712430),(258,95),(259,1053937981860438154),(260,579413066993516285054074077322),(261,1053944579064422538),(263,7383104141735320859482716518301739),(283,477901379198520325506740838534),(287,247614909629780805311978291224),(308,4868293345967603203088656224075916),(310,1080969475564880016),(311,67705158993101460292886570),(313,562982392705753130),(314,436899193714614294),(317,292759817121046542),(320,5111761502068838984870571536777242),(327,8966135548799832473746),(328,1089973376620331187),(329,133053122240658),(330,1094480824873926823),(334,127005875183751),(336,121508719665298),(340,35968457975834282608156703),(342,123709823328401),(345,123708951240849),(349,1080990368768385136),(352,576522881958682671),(354,968374537145409671),(361,302090014530779995035746672699),(369,680093575471693855),(373,846779546565165203),(388,2515266397298923014271456770277404),(409,72845418363038630533013646),(424,1761475),(428,117660629778465),(436,1035877398157582407),(439,12027736546106405347334),(442,118210990096519),(444,623994323982922518094483562554),(445,127008022642823),(446,1035941177416278150),(447,1035945575462789254),(456,12175328513094859710491),(459,128656686547147),(460,113263389532298),(461,128656552321162),(469,8154384215269987958920),(480,56220363697737690618519574),(481,869297542688546844),(487,8929151952371149709393),(492,1080978823360118928),(495,954878033860771985),(498,6863008500583537827867),(499,1094498417932353582),(500,1013426478418247825),(501,1085484072456175761),(508,1080987069898670224),(509,1008912432088178718),(516,133055269994707),(517,117661972979858),(518,133055135768722),(524,465519862336850895076083253388),(532,4243161012903637934105),(533,4353868498392762753046),(540,1035945572509343772),(543,9298249016216269512871),(546,3947959048583153762335),(557,123314123386407213708361757),(559,70727916408132433697431580),(566,1139532215182966941),(567,7785075489943191248970),(570,138553499295900),(571,76171182140358783877128334),(573,355810211233259542),(574,4722803379867624931353),(575,508960090381475872),(576,3579078210303484485654),(577,70730646359605113329934350),(578,481935743771074586),(579,1013431426220679362),(580,463918595744325646),(581,391830761847857166),(582,118211594559689),(584,576514084792107040),(593,1022384192871030826),(595,64683139596477515096645646),(597,1859759),(598,15436898483),(599,15705358563),(600,92919471218838),(603,63229100089414),(622,3357699264821437128733),(627,76473487382239287577067700),(628,8966158057452187607214),(634,118211795427475),(636,409875396927135769),(657,123708011520153),(662,1135040161836966048),(663,130307161989326),(664,130307833077937),(672,581027580426731570),(674,7416311777694326096017),(691,15053079155181659799606),(695,38219666106972866089443095907182010397),(708,1085491219483082912),(716,8966131051248525516953),(718,1080980472493310064),(719,4612194960923368357905),(727,562985691509096480),(728,563012083009683516),(729,14315123789751604543522),(730,122406174417886809864421391),(731,15089733908562725388294),(732,15089887040847405711394),(733,14647165183078376472610),(734,576529477954920508),(735,14462783344822954147894),(736,3187043),(737,8523265060698026549423),(738,133605830877331),(740,475423986523432632772171399199),(741,106115489980585),(742,80273610948638),(743,2028448957264014187361744988487686),(744,3219811),(745,14647165200672710262850),(746,15052993570294320398402),(749,66497856761726133561598091),(750,1035908187906162790),(751,1089951383434608754),(752,1080944184179867760),(754,702641815480746012),(755,1053922586415644778),(756,391843406298734618),(757,508960089509019662),(758,70730425516595134570651707),(759,391845605254864921),(763,563003285842886688),(780,684627416971264024),(796,4243165518152532975642),(797,1139534414810308802),(812,563014831117656095),(829,4722659247085215547417),(831,819735405792378934),(832,837749804301860922),(834,864771402066083904),(835,123709018448075),(836,927821796849270862),(837,963870386016411671),(838,963869287847886934),(840,80273610948698),(841,1008886590141939808),(843,3948067152569081397327),(844,576525630670880859),(846,12953550897),(848,62129655521353),(850,1135006073687965820),(852,3357663223379967320081),(855,576522881220599856),(856,1139534415615631554),(860,116009685147786),(864,118211392749703),(932,3357663238224448061471),(965,8264925050529462878257),(966,1080969473349263407),(967,4361020156310428269788256866525258),(968,216198623455862801),(969,4353895526037841174575),(970,117655731068958),(971,3793251341227086427833398817677394),(972,8264979067335235330075),(973,436897547735801887),(974,62127709102097),(975,576525629798441019),(976,436884900063395854),(977,91817140609122),(978,463901001410535466),(979,508942495779250208),(980,12282380311),(981,62266542322313028094386198),(982,118210788794503),(983,12483256427),(984,409860003831472142),(985,3579078213603831308302),(986,4868362675143939162794154221756555),(987,8670843515787013144710),(988,481917598943272974),(989,6862670706971515273230),(990,8633913991687494156302),(991,123154966519841),(992,8965991420966902775942),(993,508942495175229478),(994,118211527385238),(995,127008022782102),(996,3468235601431167705102),(997,1013416029299310728),(998,851266649557827642),(999,132506252337312),(1000,963850593868234838),(1001,132504104542368),(1002,132506252288160),(1003,123158188269598),(1004,76473487328188397346496706),(1005,16912957563),(1006,138553499058305),(1007,123158188269658),(1008,707150362641645626),(1009,1134987379708313724),(1010,9298028310144358809756),(1011,1139534414675984544),(1012,1139534415615557826),(1013,819718358059868190),(1014,1139512972588515494),(1015,963875885588340800),(1016,117659958960158),(1017,1135024766056366199),(1018,1085473624679514269),(1019,106115422896301),(1020,4722929496051092512797),(1021,14315123807345938333762),(1022,846779546229497995),(1023,6752183951195412414550),(1024,1094498968694874259),(1025,1089988770453708864),(1026,132504104698031),(1027,139104395993282),(1028,9298028305192797995054),(1029,117655261200470),(1030,12953510048),(1031,128657693171867),(1032,1135039057694302232),(1033,13825851438),(1034,123708011634841),(1035,133605831123122),(1036,132502829457542),(1037,103916131229862),(1038,15704998011),(1039,995401631259631752),(1040,1089997560506671187),(1041,1135007723424800798),(1042,1134992872366907451),(1043,1139540462124155068),(1044,783706608773414958),(1045,1089999759597133854),(1046,8634085096041432768608),(1047,1008892084880662555),(1048,118211795402899),(1049,133055269232743),(1050,1035930179346415643),(1051,106115422871725),(1052,138553498763357),(1053,562985691307573277),(1054,623994625734892707719159185467),(1055,8264988119618695200826),(1056,1089973376687399081),(1057,6494024117452704669832),(1058,4722929496051495215133),(1059,1035927975893524519),(1060,4722929499900859998300),(1061,97309933518862),(1062,4722875449006535073809),(1063,481917598876090382),(1064,10201669766),(1065,4169256924873861890073),(1066,97309933486094),(1067,4353724365610353369110),(1068,963872585375948886),(1069,9298028310144358883484),(1070,9298244486775166017692),(1071,4353895502947090292758),(1072,463901001343385614),(1073,995365894782664812),(1074,4722929499899450318877),(1075,4722875449006535221295),(1076,1094498418536603842),(1077,508932599234830350),(1078,463901001410535438),(1079,869293696008462448),(1080,132506252443855),(1081,5111763977949618977824965087436859),(1082,869298093920878737),(1083,133605092925590),(1084,118211393167510),(1085,481935193277063238),(1086,7084252354570109820987),(1087,936862535503896711),(1088,968389382498336903),(1089,7084387452663326171179),(1090,121510196502728),(1091,517972787932356655),(1092,517963990765625399),(1093,1094478076094898330),(1094,118211594559695),(1095,1013428127752904864),(1096,8855306449626147848336),(1097,7121280982050149761170),(1098,409860003831472150),(1099,8302003221998886633617),(1100,1085491219483205826),(1101,116562259968194),(1102,1094477526070509718),(1103,15101173920),(1104,508932598966394894),(1105,64682844520629929244934158),(1106,1094477526070542490),(1107,869297544030929050),(1108,12953428128),(1109,8966176069101918019757),(1110,4722929492202801815581),(1111,13893173416),(1112,4538335941879778246681),(1113,6715398548333900587023),(1114,8966081488009433268358),(1115,16980517057),(1116,69518842897454578144632858),(1117,1094498968359362743),(1118,1013430876196044945),(1119,138550679920694),(1120,563017031550247006),(1121,68727396376667),(1122,1094501717474189519),(1123,3209999198797743497241),(1124,1080987619922919581),(1125,549504033309311041),(1126,36876185524866912287866959),(1127,62871485144761566481203340),(1128,106115489833113),(1129,133605025087574),(1130,3948017612972643049501),(1131,4501487493027436552234),(1132,12550840490),(1133,355801964828901393),(1134,3468253615829677219862),(1135,133053390217246),(1136,563003285842771994),(1137,562999986703556637),(1138,1080987063119634462),(1139,563014832325795934),(1140,510087516549287947589281857583),(1141,3579091732100301447185),(1142,3468343687822224572433),(1143,481939042305957930),(1144,16174817468),(1145,8966176068551893532811),(1146,98967590600871),(1147,106114214789265),(1148,1035925232752582790),(1149,4722929499900524372059),(1150,702593979610554390),(1151,138554170097787),(1152,106115422724249),(1153,576529479699775547),(1154,5903647236803349586055),(1155,16913350779),(1156,70377133752411),(1157,14430126281),(1158,4501415414540529975325),(1159,562999985160208413),(1160,562985691509030944),(1161,14430126215),(1162,53199119357155448965939336),(1163,123708011675801),(1164,128655075270710),(1165,132504104698025),(1166,8486470663288825381058),(1167,563017031214792796),(1168,4169450602749730758703),(1169,103366643605651),(1170,1035928531555958952),(1171,36875705900513246224801823),(1172,58639839069354977142194310),(1173,4612235510914348630090),(1174,130307229188301),(1175,15906644173),(1176,1067476820973650114),(1177,116010759110803),(1178,5719040153687721467986),(1179,131956832010407),(1180,133603213631638),(1181,12282380457),(1182,3468253628474060939289),(1183,391848903789723673),(1184,37782879889577884168896591),(1185,1053937981860438159),(1186,94011465785358),(1187,1053937981860438171),(1188,4612194978517701885969),(1189,508950193568473105),(1190,563017031550222401),(1191,54408192786748712834834463),(1192,517972787932618831),(1193,414381198463688733),(1194,4612194984015662809105),(1195,481918149437308975),(1196,127008023134415),(1197,463918595677020207),(1198,138544975421470),(1199,6641602578033477296143),(1200,576527828821663799),(1201,4612194984015662800913),(1202,8633918497494601515146),(1203,569517102465515749645996507168),(1204,869289846577012881),(1205,4612167953620597465117),(1206,6752183937996037775386),(1207,139101912760514),(1208,123708816728209),(1209,4722929468560415916061),(1210,1139540462862344379),(1211,391843406298734606),(1212,6936818045462370459823),(1213,8892366577557722030254),(1214,1035928531555983534),(1215,355801414938869777),(1216,133055337095366),(1217,3468402267056396263453),(1218,106115422879917),(1219,8966153550553756844200),(1220,576527829425700919),(1221,133055337062601),(1222,14430027799),(1223,3468397731017753075726),(1224,4722875425365692776465),(1225,576523981403439191),(1226,576523981135003707),(1227,1013416579323601041),(1228,8855306445777454497936),(1229,1085473625619144864),(1230,4722659249833927499793),(1231,576527830432210975),(1232,3468280645673778593809),(1233,819713961355730998),(1234,1008927826257715356),(1235,72542412068313880431288347),(1237,14161469587),(1238,133055337103558),(1239,5940428105819401977936),(1240,7785075489943191248922),(1241,118210789040281),(1242,869298643206905995),(1243,62871706699349633019265160),(1244,436899193714614286),(1245,127008023109782),(1246,1139516821147566234),(1247,914333540640178315),(1248,846779546028187787),(1249,1058449279075721355),(1250,106115489833105),(1251,8855504605810728960144),(1252,133055337078985),(1253,133056410869961),(1254,106994436554917855330123818),(1255,133603213631654),(1256,3948026620171965292558),(1257,4612122919273658318877),(1258,132504104468625),(1259,576525630670856271),(1260,127008022913159),(1261,4501275802401184669725),(1262,127008022913177),(1263,1139539913106481325),(1264,8929070911221921120426),(1265,1090000867967975594),(1266,139101174456480),(1267,4722875425365692899360),(1268,16242155709),(1269,1139539913106366621),(1270,761196308224721041),(1271,117269494144196338226946082),(1272,9298249016216269783240),(1273,1139531665762648237),(1274,133605092679827),(1275,851282596369686674),(1276,1094477525197996179),(1277,1094492920844198035),(1278,73449401725068866288173190),(1279,58337349238422802915295372),(1280,1013431425616593053),(1281,1013424278791012509),(1282,819754099772031030),(1283,3468280636877081550862),(1284,73146875099738176099835918),(1285,56221765636780341953028118),(1286,1013430876330262673),(1287,106115020095645),(1288,1094478076094660755),(1289,9335065932723253690513),(1290,7121294492848293650486),(1291,4787193422950786419182440184782988),(1292,7121294495598012334134),(1293,127005807689782),(1294,106115422855322),(1295,409845160357371918),(1296,8264965602168368226400),(1297,7933036814230610911367),(1298,91812442529806),(1299,4501487493026295537711),(1300,873796744135131270),(1301,127005875363990),(1302,864774697849143329),(1303,8634085135073625366571),(1304,123159194714208),(1305,9334921798841533825192),(1306,132504104689837),(1307,14430052502),(1308,355810761995763729),(1309,69518621698681124309262435),(1310,1013428127685796034),(1311,16913416315),(1312,8486511180284925698087),(1313,8302030243599805333661),(1314,8302030242499421012125),(1315,1013426478284030112),(1316,8855306453474908422288),(1317,4501537041970260402226),(1318,68727396507707),(1319,79170139185167),(1320,113259361722383),(1321,67706561197861990287278094),(1322,576522880012386321),(1323,3468343696068628963350),(1324,28412671594231251891118105),(1325,508942496047685664),(1326,8264843975289668640829),(1327,123158188392481),(1328,4353823444802960932889),(1330,510078448904709590268682559514),(1331,1080966175620202523),(1332,117659958960218),(1333,9298122867041076772890),(1334,1135039056150757441),(1335,68727060922448),(1336,927847080649941007),(1337,1089970077414260850),(1338,869293696008708231),(1339,73147133340642768407642226),(1340,58640023505268317957251218),(1341,837768498281513018),(1342,98967590600794),(1343,98967590600734),(1344,4501537041969186529330),(1345,106115020071065),(1346,864790096045736000),(1347,864749957629435968),(1348,963875881091752000),(1349,4612167956919938048026),(1350,76473487157030168680571050),(1351,121510397894802),(1352,9335106460720444039306),(1353,1080977169931051089),(1354,1135030814645682332),(1355,133605092409491),(1356,8590934134),(1357,1974499),(1358,1135030815383879836),(1359,106115422920864),(1360,7121285480151480795166),(1361,7195099482442733838508),(1362,138553297805468),(1363,7121235938355818209419),(1364,1053911039865626654),(1365,968389380820631698),(1366,6494042137350181625991),(1367,9335133471322622247056),(1368,9298249016216269521063),(1369,16912441374),(1370,1013431425616011294),(1371,139101174456496),(1372,16241352734),(1373,1085491220020101314),(1374,1053939631262097546),(1375,139099765014558),(1376,58829174300702),(1377,76472860120872193640423618),(1378,111612913737874),(1379,73148498557349453742325960),(1380,106114617516192),(1381,14161494195),(1382,126457864380584),(1383,1080981022584717456),(1384,9298212923638247186507),(1385,1089999768120123498),(1386,12282405030),(1387,116010960478358),(1388,118209983733910),(1389,1035946125889749186),(1390,8929233021562488823895),(1391,139101174366381),(1392,139101174358189),(1393,1089973376687440038),(1394,68008276179991720438661254),(1395,869298643206905886),(1396,8634085101539662078048),(1397,1085491219280551951),(1398,129204831051806),(1399,4722875449006535221265),(1400,4612194984014522097681),(1401,64684468167423723425685638),(1402,106115422748829),(1403,8892199938323725557814),(1404,8855364996965891448886),(1405,594278925122996459962341048334),(1406,62128917184560),(1407,7121262966551994310710),(1408,599233708037462934546846965791),(1409,557137098458473517507625189544),(1410,4501275802401721540637),(1411,9335065932172490965137),(1412,815239504021627016),(1413,927841582420713487),(1414,106114214731921),(1415,563012083009585200),(1416,15033810990),(1417,4722803382617142591520),(1418,68727060922416),(1419,1080994218401956011),(1420,1035941169831927838),(1421,1135030261869674529),(1422,100617059221639),(1423,139101174407344),(1424,9298086833846011830353),(1425,14429634643),(1426,73148498426729119549341864),(1427,73148498557346151113310342),(1428,12282093703),(1429,58336869654602083321651334),(1430,869283245211238416),(1431,7121168354119737008158),(1432,8265069165717538734161),(1433,11744690206),(1434,869287097797943326),(1435,824256598813925514),(1436,4612194984014454841361),(1437,67707741789482703537823758),(1438,8633945524040772264110),(1439,9335137998014611202235),(1440,118209782366361),(1441,1139543211641249949),(1442,4612194984014454849553),(1443,8966153550553756868782),(1444,576529479364337712),(1445,10470252679),(1446,124806650757288),(1447,842273747646120104),(1448,8929260061856581927080),(1449,810742502202335366),(1450,138554707173556),(1451,8929151952371149840465),(1452,9298240005716869087344),(1453,869298093920968871),(1454,914334090999971996),(1455,9298249016216269856968),(1456,8855491083463685529630),(1457,4612194978516896579613),(1458,1012654900665982928595003260938),(1459,3800421136337515962385),(1460,4612194984015327404061),(1461,133055269232670),(1462,6899906535768945041562),(1463,6899906541816393212043),(1464,7121285486199533084817),(1465,1094478076094898346),(1466,133603213631623),(1467,842273747176325270),(1468,842273747176317063),(1469,6457018031068129869854),(1470,9335065932719629418634),(1471,1135023666880766131),(1472,842270998262898835),(1473,968374535332282392),(1474,576522880012378129),(1475,1080943078694838302),(1476,118209782366355),(1477,594281947880267333963476230187),(1478,1040434330542112918),(1479,869297544433631403),(1480,8929287110393790283914),(1481,11342233630),(1482,15503015966),(1483,123708011577497),(1484,1135040161434206343),(1485,9334894775043940892811),(1486,810742502202212376),(1487,1053941280395296874),(1488,3357663238223441420305),(1489,846779546028318867),(1490,98967590625448),(1491,927840490828922958),(1492,8486430115490425069607),(1493,85765866643483),(1494,5755807521800093687822),(1495,216198623187427345),(1496,37783101309053013278023727),(1497,123155504037921),(1498,481918149437243418),(1499,517946946456313882),(1500,1139534414206222496),(1501,3948017612972643278879),(1502,1139516821147631786),(1503,16174006318),(1504,128655343706227),(1505,133056343490679),(1506,963853886832238615),(1507,8633913996085943459883),(1508,1008905284121591904),(1509,85768014356507),(1510,1139539363686260893),(1511,6862891406993494630427),(1512,963872585039691799),(1513,963870386016215063),(1514,67707446308290810794467350),(1515,810742502202146832),(1516,1035926881885814886),(1517,1425454),(1518,139101174407328),(1519,3800277003555106447377),(1520,69520097465186833368743983),(1521,3357519108191891464209),(1522,8633724777281158995983),(1523,3947868970543292342289),(1524,73145325262447478772727855),(1525,355825057190371342),(1526,4612194984015327404091),(1527,94011465785382),(1528,4722659249834464370713),(1529,8265069139324829949967),(1530,355810761995763743),(1531,1008892084880670734),(1533,133055269232695),(1534,1089994267609227360),(1535,124806113878154),(1536,1139516820207960209),(1537,1089956881395236911),(1539,4612194960923368480800),(1540,1080949682677350433),(1541,62266542547518851073302560),(1542,963817602411536399),(1543,123315045737123898500644930),(1544,100616455266439),(1545,837770148085809267),(1546,7896044218846057586715),(1547,1013430876666192066),(1548,123708950970513),(1549,1013416579524960401),(1550,4612194960923368349713),(1551,6899906535768945041547),(1552,7121267459155163291793),(1553,1094498968627724434),(1554,7896075762190894997590),(1555,76169411027718040785748122),(1556,1135013221453004956),(1557,12953395360),(1558,123708011675805),(1559,4612235490020875804698),(1560,12953452577),(1561,1013426477411336337),(1562,562982392370028573),(1563,7896134267199843647569),(1564,8929093430319905046642),(1565,1139531664621674667),(1566,138554707361915),(1567,106115489857585),(1568,7600761188634916823101),(1569,1053965466496622688),(1570,138551351009344),(1571,92368641532038),(1572,1002758937318736161087940681743),(1573,1135007169910759478),(1574,1135028614683091123),(1575,1080987064529297504),(1576,139101174210705),(1577,126458199982199),(1578,3468253615279787155478),(1579,1000285777286411091199117246489),(1580,1035937327380496551),(1581,810742502202245275),(1582,16242262139),(1583,1053965466362183771),(1584,1089999766509543502),(1585,869282699550007326),(1586,128656685883470),(1587,355820107844632593),(1588,873798942822842502),(1589,100617394946216),(1590,1053955571093258270),(1591,4722929486155488034848),(1592,1134986277444886544),(1593,623984045235484459333763465247),(1594,76171255940843680319332532),(1595,58034195135515950376542222),(1596,1080949679992332315),(1597,842272097908883610),(1598,846779545692635274),(1599,2596388618048186549767325564010527),(1600,869294245697290397),(1601,3209999211442194341917),(1602,869298644482187441),(1603,4169428079254035374094),(1604,6862891388849807941646),(1605,106114483200145),(1606,3357573159633824243729),(1607,4612194978517702271008),(1608,76169927045596515364372512),(1609,8264573734020775796768),(1610,7600923351755667136544),(1611,963870381855465495),(1612,1094501715594895529),(1613,15771353134),(1614,72846267003352858871840936),(1615,66497856833787026402918545),(1616,53198971783200660266270860),(1617,806232304699777160),(1618,12483518599),(1619,15502917678),(1620,3800385093794521276447),(1621,62870046285209169762017416),(1622,123153557487675),(1623,133056611442718),(1624,824242854582894622),(1625,8117436682278578372756),(1626,138554572234864),(1627,851283145185796126),(1628,8855491110951476633678),(1629,959354692097482888),(1630,15704481822),(1631,810742502202245148),(1632,133056343752823),(1633,1080962878159519856),(1634,12483256350),(1635,7084400972808057208860),(1636,116561924341929),(1637,105561371598912),(1638,7084207325725359611937),(1639,797180567908302879),(1640,3948040130970779901981),(1641,98967926169768),(1642,8929043885775195013239),(1643,133053121749022),(1644,126456051982451),(1645,6862891410292029530143),(1646,3210089270790290874385),(1647,927820691297132582),(1648,138550948782203),(1649,66800715464475091397607563),(1650,450657326354883521571874848799),(1651,1053948423999193194),(1652,4169446095851568226321),(1653,8966135550998452994216),(1654,8486470648443270660246),(1655,102266326073402),(1656,1135040163111460976),(1657,7600761169943218880526),(1658,1094492369276207272),(1659,1135040163111919783),(1660,2914851293618390671377),(1661,71334740848004539675189385),(1662,1135009369000501275),(1663,138554572284001),(1664,8855491099955487432747),(1665,1135035757548716126),(1666,138554169581598),(1667,1080963428250927248),(1668,132504104411281),(1669,4612194984015663063088),(1670,927843781712404495),(1671,1134975281120272399),(1672,8264843959342521901081),(1673,1053968764628787306),(1674,8855364976073895190575),(1675,7121289948009664471054),(1676,1053965470590263392),(1677,72543851081007913249931343),(1678,138554706968699),(1679,138548129783824),(1680,126452226809958),(1681,14428987415),(1682,8264573734020037599270),(1683,123708011618461),(1684,8855139778497253466126),(1685,67705158993101461030961183),(1686,8633913981797057028126),(1687,9298212957727469461534),(1688,8670789440152602918942),(1689,869297544030847121),(1690,9298212957725321977899),(1691,106114617548957),(1692,6862891436130552897568),(1693,16241868923),(1694,105563317608481),(1695,83569393803297),(1696,1035927980054863896),(1697,133051108515864),(1698,102266796204086),(1699,8928926776787827171359),(1700,680086977596620831),(1701,3210089279036695240729),(1702,8301904116418469838986),(1703,1139534414743142594),(1704,56220363697743738939113494),(1705,9335115474517574041788),(1706,106114684526737),(1707,106114214764689),(1708,8854874055128015036448),(1709,1008919579114192929),(1710,126458199466074),(1711,1135033564296872055),(1712,927820694115704847),(1713,8855364976074700480550),(1714,1089975026156232870),(1715,5111761502068839011908662646652988),(1716,72542633163501801642131488),(1717,510089327982513859688862580767),(1718,126456320450662),(1719,10469466139),(1720,1094475326778867880),(1721,73147133381172415805235314),(1722,3209945155602215018513),(1723,869298643206905946),(1724,69518990471411017923690518),(1725,8855364976071814758430),(1726,7600409871577010921494),(1727,623994928667391429725727867048),(1728,623980117333627604528285425809),(1729,1080990362393010288),(1730,1090003066655006832),(1731,1089997567486255182),(1732,129205099520078),(1733,8486371572000851640494),(1734,623992508675596551167242788890),(1735,9334921798841735151766),(1736,118210050842771),(1737,869298093518225553),(1738,4543774792309250173201555955736712),(1739,62871116281940435107168392),(1740,1080925489730166817),(1741,102816619348115),(1742,6899884008966661201934),(1743,76473524050518865519804555),(1744,8633913976300372017275),(1745,133054732394574),(1746,13893058683),(1747,837749804301860987),(1748,5792966772361025167496),(1749,864793391291703329),(1750,16241778811),(1751,76471457997163812151713915),(1752,1053965470992777249),(1753,1035933474257379361),(1754,626456299680560257235109888134),(1755,62871558931738411075223692),(1756,8117526762517462990988),(1757,16242319483),(1758,8634004018602950508570),(1759,72540862402156670342135838),(1760,76170960639775427544186939),(1761,623965305704639281067289337887),(1762,9298240003518852554908),(1763,5111761500860614587442638550876321),(1764,76171182126824894981734459),(1765,9298212968720438624315),(1766,5755866086741151178811),(1767,702640711069343775),(1768,58033051536459823407415313),(1769,4501419935184131153951),(1770,9297807599670978142223),(1771,7785075488843612250143),(1772,1035933479626268736),(1773,4501487489728901693519),(1774,8486321999415507402842),(1775,4722848424660730241079),(1776,105559626563617),(1777,343044507442773455231107445382045843963963),(1778,41875550224953372229751374198887530555),(1779,8634085146068742012987),(1780,8854941617368897019963),(1781,67706561089789893486051422),(1782,41875550224953675014644668453616091195),(1783,85767947296801),(1784,864776900563173409),(1785,5756068733877083168796),(1786,4169401060405050613791),(1787,878307482668359705),(1789,950328246959071261),(1790,579403089887133719754323746863),(1791,38219666106972866089569197796327383066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577123,get4 s2577123 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577123 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ca4d4c0db1129 0x11c241ec83d0a16 0x1df2439c35f06c2 0x375a531c7431bbe) (w 0x158c6364bf9889e 0x1612602c6710cba 0xb443ed844f05fa 0x1c226fcc83d0fba)) (q (w 0x1c0437e86611776 0x1d526fcc44f1bf2 0x142c6fc4e019bc2 0x99412f8a7c9bf3) (w 0x381623784309c07 0x30126ebcdd71239 0x1434288881301ea 0x8146fc883d0cda))) (q (q (w 0x204c2868dd69027 0x21cc16887db089e 0x16942f64813907a 0x142c41e844f1026) (w 0x204e0f888608bdb 0x29f26aac2671aa9 0x153c0fe8d3709a6 0x1b3a6ebc20501ea)) (q (w 0x38262d08e078ac6 0x1f6c28687591bae 0x8143aa847505a2 0x158c10288c09baf) (w 0x1d542d28dd69183 0x17b641e8df90bda 0x17b4285844f1b95 0x20f610289408bdb)))) (q (q (q (w 0xb4a4a0cdfd194d 0xfbc24f42d389de 0x372e2898706994f 0x1d626ebc24910d9) (w 0x299439e4df98a26 0xb443ed8de294cb 0x2a942898ded1282 0x250610285ed089e)) (q (w 0x25046f1c4cd1401 0x1c2c16987089283 0x37a2169c2fd0dfa 0x37d43394ded8b62) (w 0x37946f6877f0e12 0x250428982d31bce 0x17b416887db089e 0x1cec2b186ca85a7))) (q (q (w 0x1ddc2b186d69283 0x2a945e58dfe9bcb 0x81416887db089e 0x1f6c22785849bcf) (w 0x26c44854ded85a2 0x198432081151402 0x113c6f682fd0606 0x26c610282d10fb6)) (q (w 0xb443ed8bf91239 0x37b417e866110e6 0x1c2a169c2d31362 0xb4c4d8c5a30b4e) (w 0x105c54e42d38bda 0x55403e8bac97f3 0x105c0fe8a9d14ca 0x8145b08bcb0a36))))) (q (q (q (q (w 0x127a532c5ed0a26 0x6245008b61870e 0x29961698a651bfb 0x37fe33a8bb10ce5) (w 0x2e9c4b18c8b0c05 0x382e39c873f0e7a 0x11fa706c16308fd 0x2e7c645860d02ce)) (q (w 0x37fc5dd877f0ece 0x146c0fe854f1c16 0x81423a84cf089e 0x2aa655486749bff) (w 0x17b453285131bfd 0x37f46f34a6585a6 0x127a6f3ca6505a6 0x25243014dff8312))) (q (q (w 0x19b2705c7390e7e 0x384633a8e0f88fe 0x6147058dd302aa 0xbd41a04e1382aa) (w 0x385633a86730b62 0x385e3bc85630db1 0x384e7098dd31c29 0x81433680f51a61)) (q (w 0x384c28b81fd1ba6 0x34c6102891d07fe 0x34c2709c5630bf5 0x29946f3847510e6) (w 0x17b416887db089e 0x346c5fc4a6585a6 0x37f42f6873f05a2 0x29942d285a30ed2)))) (q (q (q (w 0x37b2169c5ed05a6 0xbf42f6875d0b46 0x1922532c2d30e02 0xb443ed844f10ca) (w 0xb4c3ae85a31bfa 0x2c3a432ca650bda 0x133c6bb83cd187e 0x144c3ad847f02aa)) (q (w 0x1d5423a8a65089e 0xb4c3ae873710ca 0x8144d74c3f8bda 0x1cdc1e685a3089e) (w 0x30ac26b49af8eba 0x21cc3aa8c3f135e 0x17b41698a6510ca 0x113c2898dc085a7))) (q (q (w 0x1e3a432cde305a6 0x144c3c1838f040a 0x1f6c22788650eda 0x1e1c3b0874305a2) (w 0x19522f6c5ed05a6 0x1d842278aa50ade 0x81416985ed0adf 0x21964c486dc8f1f)) (q (w 0x5540c38ba10c25 0x184c0b28ba0935f 0x19e44d7849f07d2 0x1d843a1878f08ca) (w 0x19e23c7c2d30e1e 0x21cc48e83ff124e 0xb443ed844f0f1e 0x8142f682d30ec2)))))) (q (q (q (q (q (w 0x15be102856e8f1f 0x249e1ff8dd30cf1 0x280424f8381085e 0x1f6c227856f0312) (w 0x1e3c169876105a2 0x249c48e456f8bda 0x113c2f6856f10e6 0xb4c3b082d10fb6)) (q (w 0x15be0ad8df285a7 0x1d9a2f6cae90ed1 0x1d723c7c7690b62 0x21b2493c737079a) (w 0x37ac3b249af80ea 0x2e843044a65840a 0x25042d04ae9830a 0x30fe2b18a988b43))) (q (q (w 0x81464dc0f51935 0x37066f4877e9a63 0x1b726f3ce070eb1 0x8142244de98ac6) (w 0x37ae0c6849e8893 0x59430143ef87de 0x7f26f6c6fd0cce 0x14446f9c2050e92)) (q (w 0x192c0ad866c9bfb 0x15220bac1750e06 0xa3e218828f017a 0x381e3ae8de108fd) (w 0x3ea70ac2050299 0x1e7a70cc0c901ca 0x35470a479f840a 0x26961af89a49c37)))) (q (q (q (w 0x19d26acc50b1ab1 0xdd270ec667079a 0x15ec6e9437581de 0x1c2a70fc3ff1ba7) (w 0x1b42710c5a90b5a 0x152c1694e238ac6 0x38960f888ee85a7 0x19ac36787c90c51)) (q (w 0x38a60ac80149c4f 0x3852715c191194d 0x61443a4e2d81b6 0xb4e1a882d29c5f) (w 0x19e21bcc3790dbd 0x5b431b4c7398e6 0x5b66f8856f0c2e 0x1d0a22fc45f0c89))) (q (q (w 0x814681456f9882 0x340e5b486749883 0x1c3a6f8c4111239 0x117a718c65502b6) (w 0x38b222fcc6d11c6 0x23343784c6d82ae 0x81448386e90dca 0x38ce49a8c269c5b)) (q (w 0x298e3c18a630db9 0x117c4a088cd1bc9 0x24741ff890714c6 0x8144838ddd040a) (w 0x2336102893488bf 0x233470188510755 0x3bc0c9811b00a2 0xa245a08c271272))))) (q (q (q (q (w 0x153c23c890708be 0x24741ff84071c5a 0xb4c2a68a9d0a1a 0x117e5528475089e) (w 0x169c32088e30cc1 0x23361ff815518e6 0x37763b085a70e01 0x14441f3845f119a)) (q (w 0x1534286891d153a 0x199a22fc475154a 0x19ca466c64511c6 0x23341c7864f11c6) (w 0x31cc466c205088e 0x294469c897b1c4e 0x14440c8818f07ce 0x55448e83ff08be))) (q (q (w 0x113c2a68a9d0a1a 0x241c23a8aa505a6 0x2d142f9445f840a 0x17fa701c64f0ca2) (w 0x19843858e2799d2 0x33cc70189730e12 0x31cc4d8878d14a2 0x1b2c2b78bf09c5b)) (q (w 0x38d637e86250cce 0x20ec31882c90db1 0x185271bc30713ce 0x38dc31b863d14b2) (w 0x25ac3304e37840a 0x38d471b86410e12 0x2dca71acc731362 0x14402b83ab0432)))) (q (q (q (w 0x309c01e811b18b6 0x153c14489f513b2 0x38b40c68e35099e 0x113c28d83e706f2) (w 0x55422f8aa505a6 0xf623a841708f2 0x1c043ad8b690eb9 0xf4716c7610c92)) (q (w 0xde201ec45f089e 0xffc48382051c66 0x24742a3854f123a 0xb4c227803d1c5a) (w 0x17f201ec45f154a 0x1bc4379865f19d2 0x294467943798dca 0x2aac0f689f899e7))) (q (q (w 0x23541ff81051af6 0x19ca46ac8cd090a 0x29440aa88d5131e 0x92470148d5840a) (w 0x33cc46a86510be6 0x31cc1bc84e902aa 0x181a1bcc155120e 0x1d843ad875d1672)) (q (w 0x146c1f383790e6e 0x19e21bcc18f0322 0x1d0c3c187871b86 0x247a274c907119a) (w 0x1d6c3ae88cd89de 0x24741ff84e90ec2 0x2a7401e819106f2 0x113c483845f0a9a))))))) (q (q (q (q (q (q (w 0xf623a8aa505a6 0x70c2fd43798a16 0x26bc362445f8c16 0x19d2274c5ff0e0e) (w 0x2356471830713ce 0x247e101811b184d 0x1b7c37b89b111a9 0xb4c48f86e90c7e)) (q (w 0x2a9423a83e702aa 0x19d43e486d891ab 0x358a48fc2050c62 0x16f43ac86cf0386) (w 0x21ac30945bd8b46 0xbbc17a891f0b7a 0x294469c82030236 0x23540c8818f1b8e))) (q (q (w 0x13ac28b81ed07ce 0xde42a785470a86 0x11e454e83a902aa 0x37c41ff8407110a) (w 0x11d401e8513123a 0xf6169844f154a 0xde614281f50121 0xdea1f3c9c113f9)) (q (w 0x81447545bd81d2 0xbc41bc82ee910b 0x53e102814e86f3 0x381246ac7c112c9) (w 0x247e06a88eb840a 0x263e0eb80ef1139 0x222c02b81170349 0x5a432f49af96e6)))) (q (q (q (w 0x26824fcc6df0dd6 0x197c2fe88eb01aa 0x113c44c849f030e 0x247c52b49fd840a) (w 0x27f4375865f02d2 0x1bc436f81fd071e 0xf4169844f0dca 0x8142888417120e)) (q (w 0x33ce2688a0093fb 0x1d9c3b28ddf0da1 0x8143ee85a09a73 0x111e10284469af7) (w 0xe3c22383ff1239 0x35ec6208dc39bca 0x21cc22787dd120e 0x3106286803d19e6))) (q (q (w 0x4b418b800d12c9 0x134c49c80ef135e 0x27f42a78c410512 0x261a4b2c03d0a22) (w 0x144461f86cf09a6 0x259437487591bba 0x259648382d30a1a 0x23a22c4c1890b11)) (q (w 0xe3c2c486eb1aaa 0x81437286f103fa 0x1b2c3e4862491d3 0x1d924fec2050cce) (w 0x370c54c4c419c46 0x27f65d98a5113fa 0x35ee39c85a50e85 0x294e102890114a5))))) (q (q (q (q (w 0x16943c18b2113a1 0x2ecc4fe8d7b14a6 0x241c22781fd14a2 0x33cc6aa88731202) (w 0x1444286841711d2 0x8144b2803d05a6 0x274448d8c9c93a3 0x143420b88e9061e)) (q (w 0x259401e82d30a22 0x169407a8e0891d3 0x162428887550d6a 0x1d842868759082e) (w 0x241c01e896511d2 0x24d41774589840a 0x246e08b81a891d3 0x13824b2c3cd0efd))) (q (q (w 0x27463a1873d1972 0x1f0408b81a505d9 0xf9e4e083e713fb 0x259248dc1191235) (w 0x8141dd83b9071e 0x1dfc706862e92cb 0x814227893494a7 0x12145298dbc926b)) (q (w 0x7f41238d0a94a7 0x1bdc36f86f30dd6 0x2c8610286e50de2 0x33ce08c81170d11) (w 0x2e924fec11913f9 0xbc43e081f9099e 0x2c842a789fd05de 0x151c1774d0b9bc6)))) (q (q (q (w 0x342c48983ff126a 0x124a49acde31642 0x133c0064493840a 0x342e18b854f11aa) (w 0xc5c68584cf000d 0x2c842a78935025a 0x27f446a49359bc6 0x19d452c863091ab)) (q (w 0x24d252cc2050db2 0x241c01e82d30a36 0x248435a49358b12 0x13bc6f187550a36) (w 0x1d84380875b0eba 0x162401e89350e6e 0x38bc44285fc926b 0xe3c2d882f50cbe))) (q (q (w 0x1b9468685ea9643 0x1bac1c78b211622 0x1b9437886f70de6 0x2c8670587428bd7) (w 0x9be3b4878b04dd 0x9bc5498cff0925 0x10640aa81851642 0xbbc0f6804d050a)) (q (w 0x27f446a82f11422 0x10665888901061e 0x18940b189c51641 0x240418787390cce) (w 0xbc40f6826e91ab 0x9be1878129030a 0xd024fec105029d 0x124a137c30f04de)))))) (q (q (q (q (q (w 0x113c0aa81851526 0x41455e82f09643 0x33fc590834314a6 0x106400188d504de) (w 0x2c44480830f089e 0x113c2f5851b04df 0x383433544199bc6 0x1d743aa89010c52)) (q (w 0x378c20c87370dd2 0xf4169844f126a 0x11bc48544198b12 0x11be102844f1402) (w 0x1b7c2f5cdf50cbd 0x1bac37986e5089e 0x168c6ef86c291ab 0x172c0988ac8926b))) (q (q (w 0x3d40fe8d3714f6 0x1bac46a89350a9e 0x1bbc1c785a308de 0x1b9437886f70de6) (w 0x151c474446f840a 0x8141f3891307fe 0x23540988b6091ab 0x11bc28f8a01089e)) (q (w 0x241c2c4841905a6 0x29b438748d5807a 0x7fc0d248e99362 0x81447485a0926b) (w 0x26c62a3891c8b43 0x30146ed8de50cb1 0x247453183ff1a72 0x23542d088e910e6)))) (q (q (q (w 0x113c48385890832 0x23a4432877c8b43 0x24d41794659840a 0xa2416289af025a) (w 0x168425788010a3e 0xf4483858908de 0xd0a2d0c41905a6 0x172c53a83790252)) (q (w 0x1684137830f07ce 0xb4c237854f11aa 0x10642c48907007a 0x241c227884884df) (w 0x16243ae85a30eb6 0x145c137c26f0ec2 0xf9e285826e86f3 0x329a20cc1650ce1))) (q (q (w 0x253436f446f830e 0x162610286c30ac6 0x16242d0c18916c1 0xb4c37b87db0dde) (w 0x162601e8a011bc6 0x284417785471555 0x200609881290306 0x2684305886d0bf5)) (q (w 0x2a64576894109d2 0x1f143c68a5101aa 0x1194400849f07d2 0x7f41028de31402) (w 0x16241bc850b11d2 0x13a6102803d04de 0x32a2400c16511b5 0x1df436e8679048e))))) (q (q (q (q (w 0x15b465a87430e1e 0x9bc0fe850b09d2 0x8141bc803d1bc6 0x13ac25682ec89d3) (w 0x2c0c1cc821d0422 0x30ac4e18343093e 0xde4274830f0312 0x11a4232826f0b12)) (q (w 0x17f2234c03d1bc6 0x281a256c187170a 0xfa43e285fd01aa 0x12b424f44e9840a) (w 0x169c28586f309d2 0x1bdc37284650dbe 0x7f4686865f1402 0xb4c01e826f0a2e))) (q (q (w 0x23cc0d244ad840a 0x12b44d7812d114a 0x11a44fa83750b42 0x4b6137803d1402) (w 0x1f6c37789890d85 0x1f74137851305a6 0x1e5a234c205025a 0x26c41ff8659040a)) (q (w 0x1b62256c7dd123a 0x12b2274c7790386 0x150c48e44ad889e 0x150c5f784ea8a87) (w 0x1df436e81c3048e 0x12b42b68cb50e1e 0x7f41cf83a90a16 0x37c423884690a2e)))) (q (q (q (w 0x9bc09688730a26 0x230437541fd840a 0x1bdc3ed86ef0d86 0x9bc096851305a6) (w 0x4a4615800688d3 0xbb417781a503f6 0x24744d884070a9e 0x1db2256c30f1386)) (q (w 0x11a22c4ccff189e 0x21cc01e81fd095a 0x7f6096826f0a26 0x1bac1f385eb0de5) (w 0xb4c22786e50dbe 0x1edc27543e7825a 0x24e42a189f501de 0x11c41cf83a910e6))) (q (q (w 0x4b428981fd082e 0xf9e1f383a984de 0x1bdc37585a51935 0x7f41f383a9040a) (w 0x4b613782d3025a 0x18a430380db1341 0x1f540c181870cd6 0x358a0fec2051402)) (q (w 0x1d640e181fd08de 0x28041bc85130d6a 0x1b3c380826f007a 0x142c70341fd825a) (w 0x1d541378737089e 0x1d720fec1fd025a 0x70c42a43a98a16 0x38ac35a83431ac2)))))))) (q (q (q (q (q (q (q (w 0x28041bc81890eb2 0x7f4367830f1bc6 0x4b401e82d30dd2 0x1d5470683a886f3) (w 0x2404335862906f2 0x9bc01e844f03fa 0xb4c09686e90e6e 0x1f84479869083fb)) (q (w 0x1ba450089f506ea 0x2d045168d5886f3 0x1cdc3aa8289089e 0x1ba40fe803d06f2) (w 0xf9e096826f05a6 0x1ad41f385a501e9 0x7f41bc87550a2e 0xf4137812d0ec2))) (q (q (w 0xf62a5820505a6 0x23b20fec07d029d 0x8143e4426f840a 0xde6102869885a7) (w 0x11ea1f3cd690df9 0x5c42fa446981b6 0x10ca0b8cdcf0c6e 0x5a432e446f9a92)) (q (w 0x2b0433944718da2 0x150e1298090895b 0x19b22d0c38f1109 0x1d9c3b4860919d2) (w 0x15c5b945eb8eaa 0x53433346599116 0x295c33a414d840a 0xd4401e4699840a)))) (q (q (q (w 0x127c1f88170807b 0x37c4563479782aa 0x28023dbc03d123a 0x8140a847c99396) (w 0x1256102849482a3 0x112a0a9c20502a5 0x814226444b840a 0x109e1028426889b)) (q (w 0xee21dbc205076d 0x8141da43b9840a 0xeee10283ba876b 0x2582424c20511b9) (w 0x8144e94865840a 0x23061028994910b 0x264a46ac2051305 0x8145d648dd840a))) (q (q (w 0x24f6102893c91db 0x240a473c20511cd 0x81463f4903840a 0x258610289a0929b) (w 0x3d2465c2051195 0x81460540f5840a 0x52e102814a9307 0x259a1e0c2050781)) (q (w 0x81462a4967840a 0x264e1028bbe9313 0x35423d5c2050f55 0x8146bc4995840a) (w 0x1e1445b8788840b 0x19da4d0c5a90b4a 0x283c53949b19a8e 0x53a4e9c7d30fea))))) (q (q (q (q (w 0x11a436d4a07820e 0x28b626986bf193a 0x28b40aa89d31a8d 0x1d0461c89170c66) (w 0x134c288850d0a1e 0x142c4e98b00945b 0x22dc3c485110d7e 0x62458049d3945a)) (q (w 0x1afc2858a2d13a6 0x19dc45b87890a22 0x127c1f68bb893a7 0x169c4038788945b) (w 0x274e39789d30e1a 0x1972529c5531575 0x1bfa345cbd30d16 0x18d252bc7530b4e))) (q (q (w 0x1c1a531c6210b4e 0x1b0a536c77d0b4e 0x169c37d4b0197c2 0x115c4a94b038e66) (w 0x2c860e182b692a7 0x5425b0c48b0cf1 0xe3c4a94bad8d16 0x2ee62a78cea92a7)) (q (w 0x179433280dd0295 0x62457587170c46 0xd4438d8155031e 0x2f6c004800f0026) (w 0x144455d849b0932 0x22642a58b02977f 0x169c37e4bbf977e 0x2efc24c4be18e86)))) (q (q (q (w 0x19e42d38660977f 0x274c2a68bbe97df 0x1f42d38c76977f 0x2f845ed8bef18e6) (w 0x5546ee850f0a22 0x2efc5818a01093e 0x169e2d38782980b 0x14445f08d4b17b5)) (q (w 0x60c5f78a630a1e 0x127c0aa8c05154a 0xb82531ca57177e 0x143c0964bef8216) (w 0x2c0c5df89d314c6 0x153444c412d9bba 0x4b658189d3025a 0x1fd2531c0d502a1))) (q (q (w 0x373432f47f58312 0x3016333866b0ce6 0x3014476c8ed1911 0x5540c88a3514a2) (w 0xf45dc87f5153a 0x2a6c288841717b6 0x113c269850f0a16 0x274c5df854b025a)) (q (w 0x19c42f786ee8feb 0x2d422f7c62d0c9a 0x120c3a649d38996 0xe3c36b4483871e) (w 0x2ee64f4849896a3 0x1d14323890f0dcd 0x115c46a4bbf8ea6 0x19e432f8401180b)))))) (q (q (q (q (q (w 0x302e45b866b0c6e 0x1fd429a851113a5 0x21760c488b710ba 0x302c32488c70c51) (w 0x5540c4818f0fea 0x385444a8bce918f 0x6243fa8c0b13a7 0x231c3744bcf82aa)) (q (w 0x18544718634918f 0x231c2008bcf01ba 0x1fd40c781891816 0x9c45df48c7916e) (w 0x22dc0c48111057e 0x143c3db4bbf918e 0xd4426584131576 0x2efe5df843109a2))) (q (q (w 0x2fc5e7c4130819 0x2efe5df87f50a6a 0x10bc268850d06f9 0x217408849139226) (w 0x143c5df88c71226 0x1edc295849890bb 0x14342688351118f 0x2efe03881509227)) (q (w 0x248a489c50f1225 0x2de407980110616 0x134c5a782bf057a 0x30343024c0b946a) (w 0x29fc26e8cbe981b 0xc2c50c868d14fa 0x6240aa84d311e2 0x28d40c789131816)))) (q (q (q (w 0x316c63d485d90ba 0x330c2d186a491e3 0x1b6426e874e9227 0x168c3ae86510cea) (w 0x313e55b87429433 0x313c309826f0cf1 0x63c345851d0b46 0x313e55b81550322)) (q (w 0x19d4307826f0e7d 0x6440aa851d189e 0x313e0c7868b10ba 0x445de85a30fc5) (w 0x2445d28cc3001a 0x3156129824f14ea 0x4240c7815514d5 0x286432a86790ec2))) (q (q (w 0x6240aa8c550aaa 0x1d7a50ccc4f10ba 0x14645e14a6b8212 0xa8c66a4c4f854e) (w 0x2f0c26783411152 0x1e843b54c55854e 0x335c1b2807d113e 0x10cc21780d50826)) (q (w 0x1d0439784cd0982 0x146c35f8bfb189e 0x315438682a71786 0x31564cb86528f43) (w 0x316e12382a90f4d 0x55466b84c108dd 0x2f0c28d86bf0f42 0x2fec6278741054e))))) (q (q (q (q (w 0x1e8624f876a88df 0x4ea5e1cd230771 0x114c3af4c4f80be 0x126c3ec849e98e7) (w 0xd9c43d47d98e5e 0x31ee39787c898ef 0x175263fc51b17b5 0x125221dc43b087a)) (q (w 0x165c19c443d8b2e 0x1cc0af81508bab 0x326e0848c6c9913 0x201a64ec07d18fd) (w 0xe3c1db4ca98e5e 0x33a670d843099ab 0x1d7c33b81091bf6 0x127c50181550ca6))) (q (q (w 0x32a43c484d10a56 0x280e397850d1982 0x2d7a51ec72f1479 0x12644c5872f0fd2) (w 0x28f65018519147a 0x2f6a654c1051c29 0x5440388ceb8a3a 0x342e1248c7e99ff)) (q (w 0x30e46b28a250d7d 0x11bc36d833f0a36 0x351e03781509a73 0x31fa6a8c51b1981) (w 0x14646604d5993ce 0x184251eca3d1ac3 0x280c3c2879d8f3a 0x18ca6b1ca3d0e82)))) (q (q (q (w 0x5546b1818d1a96 0x1d4433b8a3d0e82 0x156423384a09ad3 0x106c15283e906ca) (w 0x133423d80d501fa 0x1d043978d4b0c66 0x35a43a88677147a 0x56c62a8632854b)) (q (w 0x19dc39782a502c2 0x31ec32942a59ac6 0x15660aa815b0936 0x1e2463d89730ca5) (w 0x91c2cb87d90936 0xa942ac8a030f0a 0x11c11547d98cee 0x10cc2db836717d6))) (q (q (w 0x54406a80d901ae 0x634601404780fa 0x1cb463d80470c66 0x91c51e87410d3e) (w 0x10742b38a030f0a 0xa942ac84b308de 0x3fa4b9c7d90cee 0xec56784c50172)) (q (w 0x1334075818d0866 0x1a7c39680470c66 0x1e141238a3d0e82 0x12cc20e85671406) (w 0x11bc36d84cf13b2 0x12643ec86770ab2 0x1e72023c2a512e6 0x1e143ec8047030e))))))) (q (q (q (q (q (q (w 0x31fc51e87411406 0x342c6838d38808f 0x2e60da8785012a 0x206c11d81bb17e9) (w 0x18440c88341068a 0x146c35f807d0172 0x11c23786db0e1a 0x19dc51e87411406)) (q (w 0xd1410c8a728173 0xa960c888f70682 0x18442accd0b14a9 0x11c38680b9054a) (w 0x1d0450187850b2e 0x26ac2064047947a 0x2b6c23786db0826 0x11c6608a3d0e5e))) (q (q (w 0x2e628c8740808f 0x2e22152cbc302a1 0x3b4418427f84fe 0x3d4123870c8f3b) (w 0x1dac23786db0b2e 0x1a40cb47d9808e 0x30ec1784831814a 0x155418d84cf14e6)) (q (w 0x1dac22784530f12 0x1bd43298493008e 0x385408281150212 0x1e141eb81670b2e) (w 0x1d7c023876b0996 0x1d024b9ccc10c22 0x111a4ecccc1193a 0x10746b04a03871a)))) (q (q (q (w 0x1c346108652947b 0x1dac0aa816902ba 0x54423786db008e 0x2e2451e89d89713) (w 0x1074210867712e6 0x1b024b9c04715ba 0x24dc16146c181de 0x43e087875e93b3)) (q (w 0x29ca51ec07d0771 0xafc21f829f15c2 0x3d45ed82c31456 0x1b6c023876b0b2e) (w 0x21045394add88de 0x3d45ed8ae1156e 0x1dac23786db0b2e 0x147456d4b89808e))) (q (q (w 0x3b453b8b8916aa 0x165c07a8bdb0e5e 0x11bc36d80470ed6 0xb0c0e58adc94ef) (w 0x1dac2cb80f517b6 0x2b7623786db008e 0x3d45ed851b14ed 0x2b74023876b0b2e)) (q (w 0xcfa53bc46f0db6 0x2b5456ec2a30466 0x165c07a8bdb14ee 0x1c3429080470ed6) (w 0x2f6c6a8846f0db6 0x11c3b5859701ea 0x29de23786db0e1a 0x2f6c53b85110f09))))) (q (q (q (q (w 0x1b6c2cb870d01ea 0x29de023876b08de 0x147456d842d1301 0x2606397851b1982) (w 0x146c660851d164d 0x1b6c4c082c303a6 0x10c25c4c00b08de 0x74c5c481a31356)) (q (w 0x146c66089810586 0x260623786db0e5e 0x19da51bca3709ad 0x11c3b58b8982d2) (w 0x166c2704c2194ee 0x30ee2868cc089c3 0x2ce20780b30b9d 0xdbc2eb810f0001))) (q (q (w 0x8a2000c69f0e5a 0x4213410f83be 0x54403c80770166 0x1a7c39687731c2a) (w 0x260435f80d508f6 0x12541e983d50922 0x308433b89730b2e 0x30ec3c280470ed6)) (q (w 0x1492000c7511066 0x1d7a059c59709e2 0x77e34f872d0226 0x77c3d382cd18ad) (w 0x1e453b869f0ee6 0x3ac31989810d7e 0x19dc23786db0002 0x1f640598e151842)))) (q (q (q (w 0x14543c08c2101aa 0x260435f807d0e82 0x143c3c240018cee 0x1afc03e87410002) (w 0x3540a886771302 0x1daa000c6771842 0x18ca059c047087a 0x77e53b82cd0f5a)) (q (w 0x423782c30db5 0x194c0348b7886df 0x16e4086845b0dea 0x9405281df13de) (w 0x31640ec801f002e 0x1a7c396877306de 0x11c3b5846f0db6 0x260435f823d0482))) (q (q (w 0x8ec2868cc114ee 0x155c1b2401789a6 0x294034806b14e6 0x1cbc0ec801f004a) (w 0x494329836f1302 0x13442698017066a 0x8ec2868a770b2e 0xf3c1e385970922)) (q (w 0x1dac05987410796 0x1afc03e814f008e 0xc2200bc7411302 0x1dac2dc845b0f72) (w 0xcdc14c857d008e 0x1afc53b85970672 0x1dcc396869f1302 0x7742aa8a72803f)))))) (q (q (q (q (q (w 0x7c106822a804b 0x29dc2cb8337004a 0x1e044c086bf00fa 0x16da00fc4f709fe) (w 0x8ac056801b0086 0x1f423d814f045a 0x7c3c48c0f0037 0x1afc34f872d0ee6)) (q (w 0x2cc3a083cb1302 0x7e00b80470ed6 0x1e240238c730ed5 0x165c19b82f50b26) (w 0x5c00f844f14ee 0x11c3b585970922 0x2a200bc6770a1e 0x4676401f9062))) (q (q (w 0x260423786db09a6 0x143400b89730ea2 0x25cc1528750802f 0x19dc4c086bf00fa) (w 0x25cc4dd8750804b 0x2cc1e680b88087 0x5c3c280470ed6 0x660878018815b)) (q (w 0x11c3b583cd0049 0x9605680170f0a 0x2b401280430e81 0xe0c4ec40258002) (w 0x9466080438866 0x11bc36d8001002e 0x11c3b58a771712 0x2a6200bca990003)))) (q (q (q (w 0x29ca012c0010b52 0x3340508c8b04c2 0x943c2404781ee 0x2a9a012c70d04ce) (w 0x34ec01280a1006a 0x1c3402f80510232 0x482012c6110c66 0x1c3405d80250786)) (q (w 0x9632986110c66 0x98404d8b0914e5 0x2b63298069068a 0xc7453982611941) (w 0x2b402381390642 0x3344ff40478ca6 0xd1404b826114e6 0x194c01280471916))) (q (q (w 0x59c0ae86330c22 0x1c340aa867702c6 0x27b453940259712 0x35ca023c969019a) (w 0x11c07c8139006a 0x364c539404792d2 0x2b60668133012f 0xd404d8c8114e5)) (q (w 0x25a402380ad01f2 0x59c0ae86110ca6 0x2e2438681550cee 0x2a0c5394047804a) (w 0x25a04dc0f9006a 0x322c04d812b019a 0x59c0ae86110ca6 0x945c4870d02aa))))) (q (q (q (q (w 0x19da012c677008e 0x96012863302c6 0x11e24d8e2b1401 0x11a04bc07d02a5) (w 0x943b581550e5e 0x18440af8676808f 0x11e4d88633008e 0x127a04dc1590ced)) (q (w 0x943b580ad82aa 0x280404d86528167 0x2cc1f886110936 0x1dac0aa872f0faa) (w 0x148c023409b804a 0x2a62023c0250ed6 0x1e2468e80b38b46 0x11c5398c39063e))) (q (q (w 0x41a283410432 0x11e04d878502aa 0x19da04dc3a513c5 0x1844023870d02ca) (w 0x2ee0408caa8173 0x1c3433b815b18a9 0x1dac05c872f008e 0x58433b4025804a)) (q (w 0x11c38680250c66 0x11e28b8bda804b 0x278a05cc07d17d5 0xe3426d8781128a) (w 0x149c0008a9909da 0x317454c410f876e 0x142c3c241258002 0x194a095cc5d048e)))) (q (q (q (w 0x2d744f141df8636 0xa661e383b4841b 0xeda152c2871701 0x1cc0a54309950e) (w 0x74c14381a286df 0x203a0d1c2c3057e 0x125c1d2c3c50a2a 0xf0e2b98a98876b)) (q (w 0xf3e08a8109198d 0x1132207c1fd17b5 0xdc0804427871e 0x354318860f031a) (w 0x10f670a84f911b6 0x1fa42ce818d1179 0x236c21e86310c1e 0x23a221ec72b09f2))) (q (q (w 0xe7c1cc445b8a1e 0x136e2d387088733 0x136a278c22d17b5 0x14342858a6d12a2) (w 0x4b452b845b17c2 0x231a096c7dd11d2 0x134422dc50f0a1a 0x1f744748b03025a)) (q (w 0x2a142d68bc8825b 0x1da42d5870289b7 0x152c4d645a79c42 0x1264561812d0b6f) (w 0x4b428785a7023e 0x154c09645cf86a2 0x16b437d45cf8b9e 0x16ac38645d78e3e))))))))) (q (q (q (q (q (q (q (q (w 0x10043ae469f8f0a 0x1cb654485ab0e9e 0x1c1c29dc4a50a75 0x1dce2cb85950e12) (w 0x16ac3bf853b0ef1 0x165c2ca872d0ee6 0x14ec2a5869e8a77 0x146409685cf0a1e)) (q (w 0x1bec1b2453b8a2a 0x19022cec59d0b56 0x1d722e7c6510b56 0x198234fc7010b56) (w 0x1882396c6750b56 0x1d3a3b9c6310b56 0x1ce23d6c6ff0b56 0x1f6629d86fd0b5a))) (q (q (w 0x236a3eec5ad0c81 0x5846a5480f82aa 0x1bf42d5873e9063 0x61c24d48338a76) (w 0x1dca463c46b117b 0x1fa41f788e989f2 0x169c46385cf0df6 0xab44744969825a)) (q (w 0x4b446385cf12d2 0x4244bf48e98b4e 0x25ce47485ff12d3 0x173c0c1848b0ee5) (w 0x169c24d815512e6 0x25ce47485ff00e6 0x25cc23589690b9d 0x169c09688e90bfe)))) (q (q (q (w 0x4242ca844891d3 0x25ce1ff8ce892d3 0x127c084815512d2 0x11ac01e89c90b9e) (w 0x14ec096844f0fd2 0x23a43d686fb0b4e 0xfa44bf85fe92d3 0x169c4b484990df6)) (q (w 0x260609685530212 0x173c0c3880f0bfd 0x169c4b4849b1302 0x164c497859c901f) (w 0x203c1e7854b1392 0x12644c085cf1192 0x15f447487ad12d2 0xf3e2d3853b025a))) (q (q (w 0x1a7a2cec073076d 0x173a1e7c72d079e 0x60c396860f0d52 0x5541e785ab055a) (w 0x1aa634f85a70936 0x126c0aa8cdd0e59 0x183c35487730b4e 0x173a407c3cf0b56)) (q (w 0x203c463872d09f2 0x1dcc34f85a7025a 0x1d402346a98d52 0xf1c43d83b90efe) (w 0x16ac34f85a70932 0xf3c2d5860f079e 0x4b42a983e88ee7 0x203e2d384990e56))))) (q (q (q (q (w 0x2b3c3b983670b6d 0x4b4354874f101e 0x12641e785ab0a76 0x56c21e45b78b4e) (w 0x118c3d6872d18f2 0x173c34f83cf0b56 0x4b42d385b708d6 0x127c0aa8972887b)) (q (w 0x1fa429d803d1392 0x1cb463c872b087a 0x16dc23583cf0b56 0x31e4224812d0b4e) (w 0x1a7c22785950e5a 0xf3c2d585a708d6 0x1c5a1e7c12d0b6e 0x2b1c204443d86a2))) (q (q (w 0x169e28587268813 0xf3c2dbc07d1325 0x1a7e26887e88b9f 0xf3c09685cf0cca) (w 0x126457589928b9f 0x522e7c3cf0b9e 0x1f5a354c00f0026 0x173e1e785cf0b6e)) (q (w 0x1cb669e81610e05 0x1e5a3b9c4d3079d 0x4b437d85d708d6 0x5542eb849b079e) (w 0xf3c516812c8f2f 0x11b23d6c79702aa 0x1e5c1e7812d09a2 0x136a3cbc7ad02ea)))) (q (q (q (w 0x1e5c26dcb430aaa 0xf3c09687ad02ea 0x136c09647978ee6 0x20ba26dc773079e) (w 0x53c3ef81090fba 0x1e5c2e784db0ee7 0x11b43b944db8fae 0x1f5c2eb87970b9e)) (q (w 0xf3c268812d09b6 0x175e26883ce89b7 0x4c3328a1f0bc9 0x11ac3f48009001e) (w 0x12641e383b68ee7 0x1dcc1c784db0b9e 0x1e5c2e7812d0bae 0x287c32745d789b6))) (q (q (w 0x173c235850b0ce6 0xf3c26d85d70f2e 0x175c2d38a53025a 0x169e1e784db025a) (w 0x136c2d3871b100d 0x201a1e7c12d079e 0x4b441987d90e26 0x53a096c53b079e)) (q (w 0x4b454c43cf80e2 0x14ee2b88a9889b7 0x1ba22d3c5611531 0x1d522e7c8fd13a6) (w 0x136a2ebc76b0786 0x15d454c477398ba 0x152c6c38a988f2f 0x1eb42858c608f5b)))))) (q (q (q (q (q (w 0x143c096850d0a96 0x1f5e0b0867a8f5b 0x2d23eccd210ef9 0x308a3eec7e9006e) (w 0x168c3a147df822e 0x20ce18c89f2901f 0x3852474c44f0891 0x2df42c948fd8846)) (q (w 0x120e24183b692d3 0x2a24b9ccc11531 0x189a4c0c083005e 0x5740ab8747102a) (w 0x216433486470222 0x26c60aa8a9f10b3 0x34cc4d888f70d19 0xd661ac815510b2))) (q (q (w 0x18143a381670cd1 0x309448b485986b2 0x19a40b286ff0a46 0x216642c83590c0a) (w 0x216432381590cd1 0x19a242cc3590c0a 0x181442c862702be 0x280424d485986b2)) (q (w 0x226a4e9c7d51363 0x1b5a44dc0a100d6 0xbc24ecc74d0aca 0xaac2ea49ef861e) (w 0x27fe27788d293e7 0x14922eac2a90ba9 0x11ea4ffc80b13fe 0xc343464a538d16)))) (q (q (q (w 0x165c4ff468d8616 0x27fe3668bfb0ac6 0x314c4ff85130e99 0x62c52983fa93ff) (w 0x18141a2833f0322 0x91c12487350dfe 0x2f6c286874f0a32 0x27fc11d811110b2)) (q (w 0x27fe629851b18a6 0x2ca52bc56b1531 0x234c4ff8a6d8ad6 0x29de28988d38e9a) (w 0x1d4a543c9ff1531 0x91c3eb4a899212 0x2a2655b8a888faf 0x1d32553c68d0681))) (q (q (w 0x1d121bcc74506f2 0x2a9a563c9ff0786 0x1a2c13a4aeb84c2 0xd040c2818b0c8e) (w 0x44433482610d1a 0x9d64ff81111512 0x232c2bb85150e99 0x16a44ff82750dfe)) (q (w 0x19a403e8735181a 0x2bac1a2468d8d66 0x1a3634687449513 0x3034575c1911511) (w 0xf8c6f54b038d66 0x1f5c39a86271687 0x1bfc606866900fa 0x1a343a38b03025a))))) (q (q (q (q (w 0x189e35986cd0222 0x1b3437f824710d9 0x129c334468d8d66 0x2bac54487470316) (w 0x189c36681110d1a 0x1b340e186271146 0x27fc47344a78d66 0x129c3a58a770ea2)) (q (w 0x341c4a289e08c4f 0x189c3a98ab70622 0x14843028c0d0492 0x1d2c0888a770d66) (w 0x9d43a24627894e 0x189c57587470b52 0x2b1c3a842758222 0x129c3a58a770c4f))) (q (q (w 0x1fa213ac275025a 0xde2253c2ad07de 0x4b413a89ff0a2e 0x154c3ee8b0686f3) (w 0x1262346c18d0aaa 0x15c454346cd8c76 0x28641a047dd8e9a 0x16a43a987470622)) (q (w 0x1f7408882750b46 0x234c3a8437986f2 0x9d613a851706f2 0x2a9a1bcc18313a5) (w 0x16943a3885d0fa6 0x22dc3a947dd825a 0x444313812d0fba 0xbb2313c2750e9e)))) (q (q (q (w 0x189a451c2ef128e 0x295c3a646278a96 0x1d4c3ee89ff0a16 0x44413a874f0c4e) (w 0x142c15188a28223 0x71213ac285036e 0x189e116822f1716 0x1b723eecccb0e19)) (q (w 0xbf417048d3916e 0x25160aa814e91cf 0x1cfa4a3c33109b5 0x1c403986bd0a3a) (w 0x27fe0c886750c1e 0x29de3b483c7093d 0x4b2543c0dd1911 0x299c0a74a899152))) (q (q (w 0x2b1e0a78674954f 0x136a575c7b70931 0x2d3c6c28daf15c2 0x3041768b730bc2) (w 0x1cac49481d50396 0x15545d24b0383a6 0x2c0e0e58b0303ea 0x2c0c18a83191985)) (q (w 0x72c5bb4b038396 0x2dde17382be960f 0x22946788d851531 0xc34109812d16ee) (w 0x2c1e58181d5160e 0x2c1c0e9872b1251 0x2dcc0ea843e96ef 0xafc0fa8b03160e))))))) (q (q (q (q (q (q (w 0x2d3c3fe81a29607 0x2c1c0e5872b1606 0x2d6c17541a396ee 0x68e0d182c28ffb) (w 0x330a581c16102a1 0x12bc45d4b078fee 0x8044e781d50d72 0xa942f0420183fe)) (q (w 0x2d6e0d18b750402 0x1dfc5ad853b0f09 0x3b407785e096ef 0x145c0968b7696fb) (w 0x68c5be874f0aba 0x330a5adcb5b0f0a 0xaf40e587fd0546 0x68c3958a290bc2))) (q (q (w 0xb9411c47fd906e 0x9f45a78a790b96 0x140148023057a 0x68c39588370ffa) (w 0x15c452547fd96b6 0x1de46c285170efe 0x273c15e82710f0a 0x56c70a4b5b8a36)) (q (w 0x41408c865116ef 0x1ff40ff80d505e6 0x2d6c0d182b90cea 0x236466141a38e16) (w 0x2d6c0e581a3106e 0x1c020d1c7fd03fe 0x45437947fd9bde 0x157c54c4b5b8eba)))) (q (q (q (w 0xd0464283449703 0x2f862ad80009713 0x1e125f5c0711bad 0xcda5fdc5a30fea) (w 0x165403e822b05aa 0xe744db42d5848e 0x15160bf8544936f 0xeda606c1cf0585)) (q (w 0x11062ca84930882 0x368a610c0f50525 0x30ee03e8c258a2a 0x194c0ad8a1f18ba) (w 0x31562b98a3f08d6 0x300a62bc5170d7d 0x28fc39787e91c56 0x1f7462a86769807))) (q (q (w 0x3172601c75f1806 0x31543af4c738a2a 0x31563ee86770932 0x19dc2ca807d021d) (w 0xf1c3c2812b1b46 0x142c3ee8c5518e6 0x11ac601410f98ba 0x43c0c8849d1807)) (q (w 0x2d5c293449d947e 0x1274308824918e6 0x142c3c2859509da 0x300c4ba449d98ba) (w 0x34ec51f810f093a 0x2d5e24b8340893b 0x34ec087831112ea 0x1842601c49d147e))))) (q (q (q (q (w 0x13b41a08191109a 0x1e1424e83c71806 0x165408783110a16 0x315c51f8c5d1a76) (w 0x149c3c2410f98ba 0x28fc2ca84ed09ee 0x31cc6d1449d98ba 0x43c3b58785079a)) (q (w 0x77c2c9484d9b76 0x1654249849d08aa 0x4ac3af8a3f1a76 0x19dc0b48dad17b6) (w 0x4ae426810f0ed6 0x4ac3ee849d12e9 0x1b6a0efcd3b147e 0x385464d80d51b1e))) (q (q (w 0x194c55c8d430212 0xf5c30881850316 0x43c3b5875f03be 0xd040aa8b3f0f0a) (w 0x4ac3ee89df0622 0x1a7469d8a3f18ba 0x34ec09587dd0622 0x2134249412b947e)) (q (w 0x113c087876b0b2a 0x4e2087c0250256 0x27f46ce412b822e 0x30ec0a841df848e) (w 0x2ae46d68bdb01b6 0xc441a0815518ba 0x181a1ebca3f1a76 0xf5c6a1818b0f22)))) (q (q (q (w 0x7b455c8dad17b6 0xc441a08ab70476 0x15cc3678a3f1a76 0x3546c743d7821e) (w 0x1d540c88607177e 0xd040aa83d701ea 0x15cc62e859503f6 0x2ae46d68bdb021e)) (q (w 0xf5e51f8d3b0622 0x1d7429383d11849 0x2d744f184ed09ee 0x43c2b98c5d0b2a) (w 0x34ec51f831107ae 0x8ec6108755185a 0xbb46d68bdb0b2a 0x28fc18883d70182))) (q (q (w 0x43c2b986071a76 0x350c63686ce88ab 0x31440c58b710c92 0x41455b834108aa) (w 0xc441eb82ed05e2 0x43c2b98a3f1a76 0x11ac3aa43d79572 0x12e222ac7fd1bc2)) (q (w 0x70c2cd82b70a72 0x3542198c96893b 0x36b45ed8ab9093a 0x37e408785730d9e) (w 0x1276087857318ba 0x70c24e83670975 0x1b3c2cd8dad17b6 0x127608785730eb2)))))) (q (q (q (q (q (w 0x12e653e81fb1519 0x12e225dc4a70c0d 0x34ec24e8555099e 0x43c2b98c5d147e) (w 0x368c12386ae893b 0x1d5428585150eba 0x43c2b98c5d0b2a 0xf5c3ee8dad17b6)) (q (w 0x91c52a84ba8973 0x14546d1871b0b2a 0x12e46d68bdb18ba 0x43c2b983d70fba) (w 0x15cc62e83a9147e 0xe7c4f144b9821e 0x7ec27e89df1722 0x28fc3488c0d169e))) (q (q (w 0x77c143815101aa 0xf5c3ee816100fa 0x34ec62e8dad17b6 0x15cc25c8d431572) (w 0x2c9a25dc49d021e 0x1d1425d80030a26 0xa1c0a880d501ba 0x31741d8807d03be)) (q (w 0x34ec24e810f0ae6 0x2ae425c8d4302c2 0x36b45ed83d70fba 0x15cc1d48c5d184a) (w 0x292087cc5d021e 0x33220efc851159a 0x15341fc8055075e 0x1474011808d0a0a)))) (q (q (q (w 0x62409882390a2e 0x355c5648a79025e 0x1444196832b15c6 0x2440e582c3017a) (w 0x5944c8412f8e66 0x52c3b041318b56 0x1f34564865502aa 0x1fc30981310e1e)) (q (w 0x1bc0118a290cf2 0x1e1c39980d505ea 0x4bc0f4823905a2 0x2440e582c30a22) (w 0x126441c8584825f 0x1fc28e85a3159e 0x4c618782f50346 0x12620a5c15107f5))) (q (q (w 0x52c0c8808f077e 0x52e0aa806f01aa 0x30f40a58131025d 0x28a4284805513c6) (w 0x27c4172835d06c6 0x135455b833f16be 0x134c2678c2b03d2 0x8c13e82890366)) (q (w 0x2c4407a8bf6825f 0x32cc07989170b12 0x2d546bf841b12b2 0x1444de8c4d16fe) (w 0x2664045808f02aa 0xc3451a821116e2 0x4bc0488985106e 0x1bc13e82870512))))) (q (q (q (q (w 0x2b3c5dc408f8046 0xa2426a892913e2 0x1fc028800f0046 0x2a62097c5110a3a) (w 0x544338813197c2 0xa2428b8c3d025a 0x1fc52f806f01aa 0x2dfa0a5c51b011e)) (q (w 0x14441d4c4d706c2 0x146c09743bf8a36 0x14ea097c14b077e 0x8d455b814b825a) (w 0x177c28b85e717c2 0x145c04942358046 0x15c42f383bf8a2a 0x146c11a85dc87af))) (q (q (w 0x17745f08a4a846b 0x179c11a80930a32 0x9c41eb8b7f077e 0x69c1ae82890bbe) (w 0x22dc3954093850e 0x146c51d85e6846b 0xd44079435d8a2e 0x8d439943bf902a)) (q (w 0x1a4c07a85a50b52 0x69c41484db077e 0x235c3484235850e 0x20dc2a143bf83da) (w 0xd741df82390296 0x145c28e85e70d12 0x177c15c827d046a 0x24e04982870512)))) (q (q (q (w 0x43c049855d0879 0xa1c0d382890bbe 0x52e0878a988127 0x19b20d3cb3b0cd9) (w 0x65a11ac6750b52 0xbc42c980a30252 0x7c669821d0436 0x2dc455b401f8632)) (q (w 0x136a00fc27d003e 0x2dac54c41299982 0xefe5b8834486bb 0x34f4315872d0cd9) (w 0x5545d983bf07af 0x106e4168764877f 0x127654c8e1516d5 0x12e631a85690c65))) (q (q (w 0x2a6425dc55d0001 0x141608784da89ef 0x43c4b945098976 0x30dc4054527825a) (w 0x142607782890a12 0x14e630b847d0cd1 0x11ec312847d0e69 0x12cc28c85090a72)) (q (w 0x39c1df812d0a4e 0xa2406a809301de 0x11f427b874688fb 0x4b4144810f01de) (w 0x146c4b9447d8126 0x3bc096847d17b6 0x11f6144810f0126 0x142653c8b8f0471)))))))) (q (q (q (q (q (q (w 0x133c07a8cc10bad 0x261455b80910b12 0x182229cc27d0512 0x10a229dc66d177e) (w 0x18c43ae874f02f2 0x3d44d085a90cea 0x2f6c29c8b710a76 0x3bc1448c0b01aa)) (q (w 0x11f428480e7077e 0xae404980091652 0x29ba0bcc28704fa 0x10a633a86791552) (w 0x2cc32889ff143d 0x2cc3ae447d82aa 0x195223ec10f08fa 0x11f43b0861317c6))) (q (q (w 0xf1c56785150852 0xc3c5ed89f11772 0x1354660819102aa 0xcfc1a28091099e) (w 0x3bc6058985156e 0x24594850901ce 0x24c0bc828704fa 0x1a23ec2890572)) (q (w 0x62408d81e9143a 0xa1c23e8c850682 0x11f60bc809304fa 0x12722a1ca011179) (w 0xbc4082854302da 0x864266851b04da 0x7a400383a919a6 0x3bc073800901aa)))) (q (q (q (w 0x30f4049847d025a 0x150e13e81790512 0x4b427784f70e99 0x1aca2b4c12d0a4a) (w 0x330425d82470a36 0x4b42b48a991006 0x61c1d0806c8ad3 0x29405483c50366)) (q (w 0x183c28c83e30752 0x54423d80710e7e 0x1af4318870b02c2 0x39c59480d50346) (w 0x11f40bc802b003a 0x854103406d8126 0x13dc3a94215814a 0x11f4096806d0ad2))) (q (q (w 0xa2461e809301de 0x4b4077835d0a86 0xa2461e809308fa 0xd76233839a80db) (w 0x1c3f4883312dd 0x150e00484cf099a 0x149a2b4c4671065 0x9f4144806d0a86)) (q (w 0x24c23e817901de 0x26e1ce809a80db 0x11f403685130a4d 0x1b6144809301de) (w 0xa2461e84cb0251 0x142c049847d01de 0x5e4036880700da 0x136a036c0930012))))) (q (q (q (q (w 0x19c40488be1146a 0x9f4265882309a6 0x2f8426d40938512 0x19c423ec10f02f3) (w 0xa2404988b70a1a 0x43c45b84da8127 0x182c0ad83ce8a87 0x150c5f0864d0e0e)) (q (w 0x4645ed822504be 0x2e6c28881050096 0x6cc27f831903f2 0x134c048425f916e) (w 0x1b413e828904be 0x25ca049c50d0126 0x97e0968871123a 0x1df43b288450c99))) (q (q (w 0x136c5f080010e0e 0x25ec09684d104be 0x313460f850b187a 0x2440fc800f16aa) (w 0x9f404984cb09a6 0x24e03685110512 0x193430583071339 0x4c409687070efa)) (q (w 0x31346dc8b7e84bf 0x43c6c384da89ff 0x2f3c28d8ada8a87 0xc079800f0512) (w 0x15ce5ed828700da 0x23c40a85091621 0x3c15c827d050e 0x149a2c2c57300da)))) (q (q (q (w 0x15cc07582890a36 0xea2293c58517b6 0x146c11c857383d2 0x7fc04982b9025e) (w 0x2dc572412f80da 0x2e6c08c816d0d1a 0xd04036800f0006 0x7ac05a40b782aa)) (q (w 0x16160aa816d0aa6 0x4fc17883ad162d 0x270c23581190b26 0x1b413e80b70b0a) (w 0x2de0aa83410126 0x19c02f83d90941 0x3c08c8a01027e 0x175c651816c8baf))) (q (q (w 0x177e0aa84d503d6 0x2164346c4bb0295 0x13342eb816d01d6 0xa2405b85df0752) (w 0xd04096809300da 0x100422a40b782aa 0x43c0678b7f0a7e 0x9425d8139027e)) (q (w 0x3ac08c835900be 0x2dc1df817514be 0xa2413881550682 0x135423640b780da) (w 0x133c28f4359827e 0x270c08c8b9b077f 0x19c4668864c88ab 0x14fe5f08ad30eb2)))))) (q (q (q (q (q (w 0x9f428083bf0121 0x14060498527044e 0x150c2f5853f09b5 0x2942a1c10f0a7f) (w 0x13341c58051130a 0xd94178821d0446 0x3c2808b170a0e 0x89c22a852f0aa6)) (q (w 0xa2403680930a4e 0x13ec66480908447 0x3c2c9822313be 0x88e036827d0aa6) (w 0x14fa106c2030419 0x7a40f58ab7014a 0x19b227dc10f099e 0x1406563847f029e))) (q (q (w 0x1406280807d1c21 0x9f40488851003d 0x14fe25d8734803f 0x9b400f8a9901d6) (w 0x3d200fc289025a 0x1cfc39c801f0b52 0x13ec04882250a02 0x12c08784730746)) (q (w 0xc178810500a2 0x8342278553016e 0x89c22a82230b16 0x1b413e80930a4e) (w 0xeac2a1401f8512 0x13540f58ab706ca 0xba45cd84cf03d2 0x162c106801f00a6)))) (q (q (q (w 0xa2422a85530446 0x149c113806d001e 0x7e4112401f8126 0x149c11383be8447) (w 0x15bc19b43bf8126 0x387421444558dfa 0x14040a644298cda 0x35417881051072)) (q (w 0x19427f414d83f2 0xefc048814d0232 0x149c049806d04fa 0x2392032c01f016e) (w 0x2943c6845504be 0xea40f481eb067e 0x43c276852f0a26 0x14402c804b13c6))) (q (q (w 0x19410189c305e2 0x1b4144801f0b12 0x7e05b80930a4e 0x11ec32281090e6d) (w 0x1c3a032c0d51c2a 0x12620a6c787048e 0xcfc5b8825f87b2 0x2dfc1b18c4d0126)) (q (w 0x83455443bf803e 0x19e41238b1509da 0x149c03286750cc2 0xa2403680b70126) (w 0x24c5bf88c9077e 0x24b458b43bf803e 0xefc2c980930406 0x12721ecc06d003e))))) (q (q (q (w 0x3540758815025a 0x3cc485893088ab 0x4140878bcf08aa 0x164c2a983d905e2) (w 0x3c00182870512 0xefc00f80b700da 0x1334106851e816f 0x2dc23587e90b16)) (q (w 0x3c144801f077e 0x149c113809300da 0x5d46a3805c803f 0x133c048830d043e) (w 0x3541cb84290a3e 0x89c00f82e705ca 0x9f403680930a4e 0xcba05bcb7f06c6))) (q (q (w 0x2b6c0d981e90a72 0x3c05b85130752 0x24c293801f179e 0xa24143827d00da) (w 0xd941ca89e2816f 0x163426784d50a3e 0x2dc10fcb9b0aa6 0x24c036800f0512)) (w 0xb9c1728527044e 0xb7803e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241320050),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,133049497895026),(12,16949685328359529442341665865445228578),(13,1012658830855564870146263875615),(15,7600905337914900504727),(18,16241279009),(19,14429577351),(25,7416311777694326096007),(30,133605495595214),(33,1080990368836018326),(35,1925166),(50,7600761202926487339039),(54,842273747645948042),(66,932325396946477086),(68,932341339932188702),(71,7121285486199532871823),(72,98968060395688),(73,1085470326815875223),(75,355810211166109718),(77,1090000316467355818),(86,15101198369),(88,282270278373146871828672757766),(89,68727664984177),(90,7822230223157177032840),(91,67707446799251349764800663),(92,355825057190502431),(93,62871780292669494613074056),(96,103366643761299),(97,133055739748507),(101,64383048328715367900954771),(122,869295341987176495),(134,117570471193471488694116358),(135,1982587),(136,14362787926),(137,122407096840658888262115334),(142,12483526811),(143,1013426478418354370),(146,133056611483762),(148,1089997568023724154),(149,56826413324833400558870668),(150,1572993),(151,9298001286897260159127),(152,133049497895015),(163,117660630597718),(164,851243555451494426),(165,16241393782),(166,9298239982621621100591),(167,17594266632206),(168,17594266599438),(169,17044175241230),(181,85772108693537),(182,105563586494497),(183,85772108308513),(184,85771571175457),(185,123155772473377),(186,123158188490785),(188,133053792862311),(207,2028404386284037923462673126735878),(208,194621209362531),(209,1080966727188471920),(210,873792345753075846),(211,8265105198911462834190),(212,124804368777350),(213,14905419600110310195234),(214,873791246241448070),(215,873793445264703622),(216,873797843311214726),(220,107214464712872),(223,2089335797133173826439968242941962),(226,8855274904080005603375),(228,563003285842657339),(230,788223404620783751),(236,1035923583082487942),(237,1035927981128999046),(239,4665390016630416050140292574183558),(249,2170465435547780508135207559380998),(254,355810211233259546),(256,8965959893570219761815),(258,8486204891527316242454),(259,1053937981860438154),(260,579413066993516285054074077322),(261,1053944579064422538),(262,73148720008337135053799563),(263,7383104141735320859482716518301739),(266,4746598883509989897574609851596936),(271,2821373700826321826140593226942432481778024587),(273,71333560175304735051579531),(282,131956428775454),(283,477901379198520325506740838534),(287,247614909629780805311978291224),(303,8855450586256848289936),(308,4868293345967603203088656224075916),(310,1080969475564880016),(311,355801964828868625),(313,562982392705753130),(314,1094507213153018030),(317,292759817121046542),(319,118209782390931),(320,5111761502068838984870571536777242),(327,8966135551550222188726),(328,1089973376620331187),(329,133053122240658),(330,1094480824873926823),(332,114904267309126),(334,127005875183751),(336,121508719665298),(338,842273747041968275),(340,35968457975834282608156703),(342,123709823328401),(345,123708951240849),(349,1080990368768385136),(352,576522881958682671),(354,968374537145409671),(361,247715573772001294),(362,304567404733485990960005644319),(369,680093575471693855),(373,846779546565165203),(388,7084031653450363699214),(409,72845418363038630533013646),(424,1761475),(428,626456299717390696637214703756),(430,9335106467319728660618),(436,1035877398157582407),(439,27505977125928692286144529),(442,118210990366855),(444,1085491218274820249),(445,127008022642823),(446,1035941177416278150),(447,1035945575462789254),(456,12175328513094859710491),(459,128656686547147),(460,121509860958346),(461,128656552321162),(466,8154397743114857177230),(468,76171182108807749506064552),(469,8154384215269987958920),(474,68010231746557456021676174),(475,43985767317518),(476,43985767284750),(477,43435675926542),(480,6862837339606965542934),(481,70376663965787),(487,211686776753045521),(491,123158188458017),(495,954878033860771985),(498,6863008500583537827867),(499,72543150100180579761258528),(500,1013426478418247825),(501,1085484072456175761),(503,123708548259985),(508,1080987069898670224),(509,1008912432088178718),(516,8929260076152112398536),(517,117661972979858),(518,133055135768722),(519,783669768019501082),(524,1035883993750577169),(525,8634112177563386011744),(531,4501487489178541875226),(533,4353868498392762753046),(540,1035945572509343772),(541,123314123386405014953541657),(542,1597526),(543,9298249016216269512871),(544,37178048031371698632917006),(546,3947959048583153762335),(547,549489738181656650),(548,549489738181656602),(549,549489738181591066),(550,549489187821797402),(557,1085491219684458690),(559,8486322008206566809616),(564,2914833287466285522969),(566,1139532215182966941),(567,133048893849655),(568,1008906376451637281),(570,138553499295900),(571,76171182140358783877128334),(573,355810211233259542),(574,16241918055),(575,508960090381475872),(576,3579078210303484485654),(577,70730646913550066519760910),(578,481935743771074586),(579,1013431426220679362),(580,463918595744325646),(581,391830761847857166),(582,118211594559689),(584,576514084792107040),(585,576514084792041504),(586,576514084523606048),(593,1022384192871030826),(595,1139534413803233425),(597,1859759),(598,128648162664478),(599,15705358563),(600,92919471218838),(603,63229100089414),(604,1135040157205880856),(605,16241320023),(621,12885901430),(622,3357699264821437128733),(624,535987736466440234),(627,76473487382239287577067700),(628,8855473083357954695207),(632,95660733153294),(634,118211795427475),(635,133049497894999),(636,409875396927135769),(639,623978606213260086836378943628),(642,16241918070),(644,3935265364487511920122878875549838),(657,123708011520153),(659,7600900832115981213742),(662,1135040161836966048),(664,130307833077937),(669,8264789916147932987414),(671,1089988771393232974),(672,581027580426731570),(674,7416298266895443984529),(684,1040401890250711057),(691,15053079155181659799606),(692,1139534414541709485),(697,76171182108807749506064561),(706,9334917291392877428769),(708,138554573062273),(716,8966131051248525516953),(718,360331405865246737),(719,4612194960923368357905),(720,3948040130970779901969),(723,70376932302935),(727,562985691509096480),(728,563012083009683516),(729,14315123789751604543522),(730,122406174417886809864421391),(731,132496453001231),(732,15089887040847405711394),(733,14647165183078376472610),(734,127008022667399),(735,14462783344822954147894),(736,3187043),(737,8523265060698026549423),(738,133605830877331),(740,475423986523432632772171399199),(741,106115489980585),(742,80273610948638),(743,837755294745616406),(744,3219811),(745,14647165200672710262850),(746,294653608033182348305372545055),(749,66497856761726133561598091),(750,1035908187906162790),(752,1080944184179867760),(754,702641815480746012),(755,1053922586415644778),(756,391843406298734618),(758,8855491120847081283680),(759,8486340029209193005143),(763,563003285842886688),(780,684627416971264024),(787,72544183090852945235066894),(796,4243165518152532975642),(797,1139534414810308802),(812,1094478076094898315),(829,4722659247085215547417),(831,819735405792378934),(832,837749804301860922),(834,864771402066083904),(835,123709018448075),(836,927821796849270862),(837,117659959230487),(838,16241393751),(840,80273610948698),(841,1008886590141939808),(843,3948067152569081397327),(844,8854941601972713947158),(847,1139543211977187522),(848,62129655521353),(850,1135006073687965820),(852,107212048482320),(856,1139534415615631554),(860,116009685147786),(864,118211393020039),(870,1139534415548506306),(932,3357663238224448061471),(953,133056612008054),(965,8264925050529462878257),(966,1080969473349263407),(967,72544183261979289003458620),(968,216198623455862801),(969,4353895526037841174575),(970,117655731068958),(971,70376663965755),(972,8264979067335235330075),(973,436897547735801887),(974,118211795673235),(975,70376663769147),(976,1089985469771300960),(977,91817140609122),(978,463901001410535466),(979,508942495779250208),(980,12282380311),(981,7600896253739697168406),(982,139104395722830),(983,12483256427),(984,409860003831472142),(985,3579078213603831308302),(986,4868362675143939162794154221756555),(987,8486497687635368673474),(988,481917598943272974),(989,6862670706971515273230),(990,8633913991687494156302),(991,123154966519841),(992,8965991420966902775942),(993,508942495175229478),(994,118211527385238),(995,127008022782102),(996,73148535495878545505796253),(997,1013416029299310728),(999,132506252337312),(1000,963850593868234838),(1001,132504104542368),(1002,132506252288160),(1003,38689795484593007452479513),(1004,138553901146214),(1005,16912957563),(1007,73450582433783175621877915),(1008,707150362641645626),(1009,1134987379708313724),(1010,9298028310144358809756),(1011,1139534414675984544),(1012,1139534415615557826),(1013,819718358059868190),(1014,1139512972588515494),(1015,963875885588340800),(1016,117659958960158),(1017,1135024766056366199),(1018,132506251698290),(1019,106115422896301),(1020,4722929496051092512797),(1021,14315123807345938333762),(1022,105563585986593),(1023,6752183951195412414550),(1024,355820106770759697),(1025,1089988770453708864),(1026,132504104698031),(1027,139104395993282),(1028,9298028305192797995054),(1030,12953510048),(1031,1135020364452995150),(1032,1135039057694302232),(1033,3948067134974747598862),(1034,123708011634841),(1035,133605831123122),(1036,132502829457542),(1037,103916131229862),(1038,15704998011),(1039,995401631259631752),(1040,1089997560506671187),(1042,1134992872366907451),(1043,1139540462124155068),(1045,1089999759597133854),(1047,1008892084880662555),(1048,3210089288933306523673),(1050,1035930179346415643),(1051,106115422871725),(1052,138553498763357),(1053,562985691307573277),(1054,4612167954171159003215),(1055,8264988119618695200826),(1056,1089973376687399081),(1057,6494024117452704669832),(1059,1035927975893524519),(1060,265729972281516054),(1061,97309933518862),(1063,481917598876090382),(1064,10201669766),(1065,4169256924873861890073),(1066,97309933486094),(1067,4353724365610353369110),(1068,14362001441),(1069,9298028310144358883484),(1070,1085491218207744129),(1071,4353895502947090292758),(1072,463901001343385614),(1073,995365894782664812),(1074,70376932171831),(1075,4722875449006535221295),(1076,1094498418536603842),(1077,508932599234830350),(1078,463901001410535438),(1079,869293696008462448),(1080,132506252443855),(1081,138553499295945),(1082,869298093920878737),(1083,133605092925590),(1084,118211393167510),(1085,481935193277063238),(1086,7084252354570109820987),(1087,936862535503896711),(1088,968389382498336903),(1089,7084387452663326171179),(1090,563003285104230429),(1091,517972787932356655),(1092,517963990765625399),(1093,1094478076094898330),(1094,118211594559695),(1095,1013428127752904864),(1096,8855306449626147848336),(1097,7121280982050149761170),(1098,409860003831472150),(1099,8302003221998886633617),(1100,1085491219483205826),(1101,4300388353549971644717447615987848),(1102,1094477526070509718),(1103,15101173920),(1104,508932598966394894),(1105,8633923006042299809964),(1106,1094477526070542490),(1107,869297544030929050),(1108,12953428128),(1109,8966176069101918019757),(1110,4722929492202801815581),(1111,13893173416),(1112,4538335941879778246681),(1113,6715398548333900587023),(1114,8966081488009433268358),(1115,16980517057),(1116,69518842897454578144632858),(1117,1094498968359362743),(1119,138550679920694),(1120,70376462540859),(1121,68727396376667),(1122,1094501717474189519),(1123,139103321694353),(1124,1080987619922919581),(1125,67078129066049),(1126,563017031214784604),(1127,62871485144761566481203340),(1128,106115489833113),(1129,1085473625283199030),(1130,414381199000559645),(1132,12550840490),(1133,355801964828901393),(1134,70376462573655),(1135,133053390217246),(1136,563003285842771994),(1137,562999986703556637),(1139,4612235493320014774298),(1140,995362593965752346),(1141,7932775558715596824650),(1142,837755294745616398),(1143,481939042305957930),(1144,842272097908883612),(1145,8966176068551893532811),(1146,98967590600871),(1147,106114214789265),(1148,1035925232752582790),(1149,4722929499900524372059),(1150,4390716948342334808090),(1151,138554170097787),(1152,106115422724249),(1153,70377133752379),(1154,5903647236803349586055),(1155,16913350779),(1156,70377133752411),(1157,14430126281),(1158,4501415414540529975325),(1159,562999985160208413),(1160,562985691509030944),(1161,9298239976027773534337),(1162,53199119357155448965939336),(1163,123708011675801),(1164,128655075270710),(1165,1022419930287661190),(1166,8486470663288825381058),(1167,7932649441433288785943),(1168,4169450602749730758703),(1169,103366643605651),(1170,1035928531555958952),(1171,1080977166776877137),(1173,4612235510914348630090),(1175,15906644173),(1177,116010759110803),(1178,7158178969948368552070),(1179,131956832010407),(1180,133603213631638),(1181,12282380457),(1182,265742616665235481),(1183,391848903789723673),(1184,1035941176207663182),(1185,1053937981860438159),(1186,88512766623758),(1187,8188248129),(1188,4612194978517701885969),(1189,508950193568473105),(1190,316941969902793790093026131999),(1191,54408192786748712834834463),(1192,517972787932618831),(1193,4612167953620597694493),(1194,4612194984015662809105),(1195,481918149437308975),(1196,127008023134415),(1197,463918595677020207),(1198,138544975421470),(1199,6641602578033477296143),(1200,292759816382890001),(1201,4612194984015662800913),(1202,72544182690003443488702478),(1203,69521130672060028032958496),(1204,76473265967241366862971018),(1205,4612167953620597465117),(1206,6752183937996037775386),(1207,139101912760514),(1208,123708816728209),(1209,1089997568023199866),(1210,1139540462862344379),(1211,391843406298734606),(1212,6936818045462370459823),(1214,1035928531555983534),(1215,355801414938869777),(1216,62870636662092568835793031),(1217,7600896307069098254368),(1218,106115422879917),(1219,8966153550553756844200),(1220,265729422391451670),(1221,133055337062601),(1222,14430027799),(1223,8966158069546815512711),(1225,1974318),(1226,6862837345655286136854),(1227,1013416579323601041),(1228,8855306445777454497936),(1229,1085473625619144864),(1230,4722659249833927499793),(1231,576527830432210975),(1232,1089977221353717857),(1233,819713961355730998),(1234,123160135016604),(1235,72542412068313880431288347),(1236,3357573164031870754841),(1237,14161469587),(1238,133055337103558),(1239,73449401725068868234485894),(1240,1013419880341569693),(1241,118210789040281),(1242,869298643206905995),(1243,7564079388915934544008),(1244,436899193714614286),(1245,127008023109782),(1246,1139516821147566234),(1247,914333540640178315),(1248,846779546028187787),(1249,1058449279075721355),(1250,106115489833105),(1251,8855504605810728960144),(1252,133055337078985),(1253,133056410869961),(1254,106994436554917855330123818),(1255,133603213631654),(1256,623994323983012571395736059946),(1257,1085491218274844829),(1258,132504104468625),(1259,576525630670856271),(1260,1053959972763656298),(1261,4501275802401184669725),(1262,127008022913177),(1263,1139539913106481325),(1264,8929070911221921120426),(1265,1090000867967975594),(1266,139101174456480),(1267,4722875425365692899360),(1268,16242155709),(1269,1139539913106366621),(1270,761196308224721041),(1271,869297543829495962),(1272,9298249016216269783240),(1273,4390617853758443618327),(1274,133605092679827),(1275,851282596369686674),(1276,1008911882129981473),(1277,1094492920844198035),(1279,8855450571410420662287),(1280,1013431425616593053),(1281,914297800740266066),(1282,819754099772031030),(1283,265729972281516046),(1284,73146875099738176099835918),(1285,56221765636780341953028118),(1286,1013430876330262673),(1287,106115020095645),(1288,1094478076094660755),(1289,9335065932723253690513),(1290,7121294492848293650486),(1291,4787193422950786419182440184782988),(1292,557137702331055992014961385601),(1293,127005807689782),(1294,106115422855322),(1296,8264965602168368226400),(1297,7933036814230610911367),(1298,91812442529806),(1299,4501487493026295537711),(1300,873796744135131270),(1301,127005875363990),(1302,1139543211976966304),(1303,8634085135073625366571),(1304,123159194714208),(1305,9334921798841533825192),(1306,132504104689837),(1307,1080990368835895446),(1308,355810761995763729),(1310,360331405596942367),(1312,8486511180284925698087),(1313,8302030243599805333661),(1314,8302030242499421012125),(1315,1013426478284030112),(1316,8855306453474908422288),(1318,68727396507707),(1319,79170139185167),(1320,113259361722383),(1321,64684246648816068347559967),(1323,70377133752427),(1324,72542264476329302072614944),(1325,508942496047685664),(1326,8264843975289668640829),(1327,123158188392481),(1328,4353823444802960932889),(1329,83015275634702),(1330,8486511180287073796192),(1331,1080966175620202523),(1332,117659958960218),(1333,1089933784067055643),(1334,68727396507755),(1335,68727060922448),(1336,927847080649941007),(1337,1089970077414260850),(1338,869293696008708231),(1339,1080951879016120401),(1340,58640023505268317957251218),(1341,837768498281513018),(1342,98967590600794),(1343,98967590600734),(1344,4501537041969186529330),(1345,106115020071065),(1346,864790096045736000),(1347,391856600371109905),(1348,11611144321),(1349,4612167956919938048026),(1350,76473487157030168680571050),(1351,121510397894802),(1352,9335106460720444039306),(1353,1080977169931051089),(1354,1135030814645682332),(1355,133605092409491),(1356,8590934134),(1357,1974499),(1358,1135030815383879836),(1359,106115422920864),(1360,7121285480151480795166),(1361,7195099482442733838508),(1362,138553297805468),(1363,72542412068296287104262158),(1364,1080992561818869790),(1365,968389380820631698),(1366,6494042137350181625991),(1367,9335133471322622247056),(1368,9298249016216269521063),(1369,16912441374),(1370,1013431425616011294),(1371,139101174456496),(1373,1085491220020101314),(1374,1053939631262097546),(1375,139099765014558),(1376,58829174300702),(1377,76472860120872193640423618),(1378,111612913737874),(1380,106114617516192),(1381,14161494195),(1383,1080981022584717456),(1384,9298212923638247186507),(1385,1089999768120123498),(1386,12282405030),(1387,116010960478358),(1388,118209983733910),(1389,1035946125889749186),(1390,106115020218535),(1391,139101174366381),(1392,139101174358189),(1393,1089973376687440038),(1395,869298643206905886),(1396,37222298785695295744195475372966674463),(1397,69521536631062629763842242),(1398,129204831051806),(1399,4722875449006535221265),(1400,4612194984014522097681),(1401,64684468167423723425685638),(1402,106115422748829),(1403,8892199938323725557814),(1404,8855364996965891448886),(1405,594278925122996459962341048334),(1406,62128917184560),(1407,7121262966551994310710),(1408,69520097636370898410143791),(1409,292751019887214606),(1410,4501275802401721540637),(1411,72542670462362300680831088),(1412,815239504021627016),(1413,927841582420713487),(1414,106114214731921),(1415,563012083009585200),(1416,15033810990),(1417,4722803382617142591520),(1419,1080994218401956011),(1420,1035941169831927838),(1421,1135030261869674529),(1422,100617059221639),(1423,139101174407344),(1424,4353895502396998934550),(1425,14429634643),(1426,73148498426729119549341864),(1427,73148498557346151113310342),(1428,12282093703),(1429,58336869654602083321651334),(1430,869283245211238416),(1431,7121168354119737008158),(1432,8265069165717538734161),(1433,11744690206),(1434,869287097797943326),(1435,824256598813925514),(1436,4612194984014454841361),(1438,8633945524040772264110),(1440,118209782366361),(1441,123708950913169),(1442,4612194984014454849553),(1443,8966153550553756868782),(1444,576529479364337712),(1445,10470252679),(1446,124806650757288),(1447,842273747646120104),(1448,8633895931661332865078),(1449,810742502202335366),(1450,138554707173556),(1451,1013431426220564668),(1452,9298240005716869087344),(1453,1080966172666748955),(1455,9298249016216269856968),(1456,9297717507334311452686),(1457,4612194978516896579613),(1458,1012654900665982928595003260938),(1459,3800421136337515962385),(1460,4612194984015327404061),(1461,133055269232670),(1462,6899906535768945041562),(1463,6899906541816393212043),(1464,7121285486199533084817),(1465,1094478076094898346),(1466,133603213631623),(1467,292751020155682838),(1468,842273747176317063),(1469,6457018031068129869854),(1470,8855405529915917942896),(1471,1135023666880766131),(1472,70376932401207),(1473,968374535332282392),(1474,576522880012378129),(1475,1080943078694838302),(1476,106115422937248),(1477,594281947880267333963476230187),(1478,1040434330542112918),(1480,8929287110393790283914),(1481,11342233630),(1482,15503015966),(1483,123708011577497),(1484,1135040161434206343),(1485,9334894775043940892811),(1486,810742502202212376),(1487,1053941280395296874),(1488,3357663238223441420305),(1489,846779546028318867),(1490,98967590625448),(1491,927840490828922958),(1492,8486430115490425069607),(1493,85765866643483),(1494,7896026202244900970510),(1495,216198623187427345),(1496,37783101309053013278023727),(1497,123155504037921),(1498,481918149437243418),(1499,517946946456313882),(1500,133056008159421),(1501,3948017612972643278879),(1502,1139516821147631786),(1503,211686776753012753),(1504,128655343706227),(1505,968317905651556366),(1506,963853886832238615),(1507,8633913996085943459883),(1508,1008905284121591904),(1509,85768014356507),(1510,1139539363686260893),(1511,16242073746),(1512,963872585039691799),(1513,963870386016215063),(1514,67707446308290810794467350),(1515,810742502202146832),(1516,1035926881885814886),(1517,1425454),(1518,139101174407328),(1519,3800277003555106447377),(1520,16241320039),(1522,8633724777281158995983),(1523,3947868970543292342289),(1524,73145325262447478772727855),(1525,4169428061659701960721),(1526,4612194984015327404091),(1527,4501415414540529909789),(1528,4722659249834464370713),(1529,8265069139324829949967),(1530,355810761995763743),(1532,1135030815987859612),(1533,1089994813539852402),(1534,1089994267609227360),(1535,124806113878154),(1536,1139516820207960209),(1538,562999986703786013),(1539,4612194960923368480800),(1540,1080949682677350433),(1543,123315045737123898500644930),(1544,100616455266439),(1545,837770148085809267),(1546,7896044218846057586715),(1547,1013430876666192066),(1548,123708950970513),(1549,1013416579524960401),(1550,4612194960923368349713),(1551,6899906535768945041547),(1553,1094498968627724434),(1555,76169411027718040785748122),(1556,1135013221453004956),(1557,12953395360),(1559,4612235490020875804698),(1560,12953452577),(1561,1013426477411336337),(1562,562982392370028573),(1564,8929093430319905046642),(1566,138554707361915),(1567,70376932302903),(1568,1035951071812313184),(1569,1053965466496622688),(1570,138551351009344),(1571,92368641532038),(1572,1002758937318736161087940681743),(1573,1135007169910759478),(1574,1135028614683091123),(1575,66496823744058005491163275),(1576,139101174210705),(1577,126458199982199),(1580,1035937327380496551),(1581,294663884419202946561789394975),(1582,16242262139),(1583,1053965466362183771),(1584,1089999766509543502),(1585,869282699550007326),(1586,128656685883470),(1587,355820107844632593),(1588,873798942822842502),(1589,100617394946216),(1591,4722929486155488034848),(1592,1134986277444886544),(1594,76171255940843680319332532),(1595,896275155826376783),(1596,1080949679992332315),(1598,846779545692635274),(1599,1892398),(1601,3209999211442194341917),(1603,4169428079254035374094),(1604,355801414670401553),(1605,106114483200145),(1606,3357573159633824243729),(1607,4612194978517702271008),(1608,76169927045596515364372512),(1609,8264573734020775796768),(1610,7600923351755667136544),(1612,1094501715594895529),(1613,409857804741091353),(1614,126998894862351),(1615,66497856833787026402918545),(1618,12483518599),(1619,123708548317329),(1620,85214298890262),(1622,123153557487675),(1623,133056611442718),(1624,824242854582894622),(1626,138554572234864),(1627,851283145185796126),(1628,8855491110951476633678),(1629,959354692097482888),(1630,15704481822),(1631,810742502202245148),(1632,133056343752823),(1633,1080962878159519856),(1634,12483256350),(1638,7084207325725359611937),(1639,797180567908302879),(1640,3948040130970779901981),(1641,98967926169768),(1642,481935193277063182),(1643,133053121749022),(1644,126456051982451),(1645,6862891410292029530143),(1647,927820691297132582),(1648,138550948782203),(1649,66800715464475091397607563),(1650,450657326354883521571874848799),(1651,1053948423999193194),(1653,1695790),(1654,8486470648443270660246),(1655,102266326073402),(1657,7600900817820719300686),(1658,1094492369276207272),(1659,1135040163111919783),(1660,2914851293618390671377),(1661,71334740848004539675189385),(1662,1135009369000501275),(1663,932262717132292113),(1664,8855491099955487432747),(1665,72540161344831919896117277),(1666,138554169581598),(1667,1080963428250927248),(1668,132504104411281),(1670,927843781712404495),(1671,1134975281120272399),(1672,8264843959342521901081),(1673,1053968764628787306),(1674,8855364976073895190575),(1675,7121289948009664471054),(1676,1053965470590263392),(1677,72543851081007913249931343),(1679,138548129783824),(1681,14428987415),(1682,8264573734020037599270),(1683,123708011618461),(1684,8855139778497253466126),(1685,67705158993101461030961183),(1686,8633913981797057028126),(1687,9298212957727469461534),(1688,1058452027586117729),(1689,869297544030847121),(1690,9298212957725321977899),(1691,106114617548957),(1693,16241868923),(1695,83569393803297),(1696,1035927980054863896),(1698,102266796204086),(1700,680086977596620831),(1701,3210089279036695240729),(1702,8301904116418469838986),(1703,1139534414743142594),(1705,9335115474517574041788),(1706,132504104444049),(1707,106114214764689),(1708,8522972284932885807136),(1709,1008919579114192929),(1710,126458199466074),(1711,1135033564296872055),(1712,133055269953655),(1714,1089975026156232870),(1715,5111761502068839011908662646652988),(1717,510089327982513859688862580767),(1718,126456320450662),(1719,10469466139),(1720,1094475326778867880),(1722,3209945155602215018513),(1723,869298643206905946),(1725,1135030265225158734),(1726,7600409871577010921494),(1727,623994928667391429725727867048),(1728,623980117333627604528285425809),(1729,1080990362393010288),(1730,1090003066655006832),(1731,1089997567486255182),(1732,129205099520078),(1733,8486371572000851640494),(1734,623992508675596551167242788890),(1735,9334921798841735151766),(1736,118210050842771),(1737,869298093518225553),(1738,4543774792309250173201555955736712),(1739,62871116281940435107168392),(1740,1080925489730166817),(1741,102816619348115),(1743,76473524050518865519804555),(1744,8633913976300372017275),(1746,13893058683),(1747,837749804301860987),(1748,5792966772361025167496),(1749,864793391291703329),(1752,1053965470992777249),(1753,1035933474257379361),(1754,626456299680560257235109888134),(1755,62871558931738411075223692),(1759,72540862402156670342135838),(1760,8855491059272215289915),(1762,9298240003518852554908),(1764,76171182126824894981734459),(1765,129205502001216),(1768,58033051536459823407415313),(1769,414381199000559647),(1770,9297807599670978142223),(1772,1035933479626268736),(1773,4501487489728901693519),(1776,105559626563617),(1778,1053968768856678506),(1779,126456051982426),(1780,1135007169977966695),(1782,927847086018904097),(1785,6419876808651683659807),(1787,878307482668359705),(1789,950328246959071261),(1790,8891740514528763576351),(1791,123709018349725),(1792,123158187950113),(1798,4169401060405050335257),(1799,8264650302362608730142),(1801,819734305005428752),(1802,17594266632214),(1803,1080990366620901488),(1804,7932820613957418115208),(1805,83015275634714),(1807,950310105017442335),(1810,3948044634570407501871),(1811,475412500584538248063121621023),(1812,44131105699797611298676765),(1813,123708548587665),(1815,869298093920854161),(1816,9298023790048297885727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577123 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257433a8e0f0ccd 0x361c46543958cda 0x1cfa1dfc47f0dfa 0x114c1df43d988f6) (w 0x11ec3a187370e72 0xe56087839507b2 0x2ac28f809b07e5 0xe540aa8a5f00be)) (q (w 0x135426781eb03d2 0x2dc187831b16da 0x7c17282e701aa 0x1b40498527044e) (w 0x55424d409b8512 0xa2404d801f13d2 0x19d44f38660816f 0x2dc464812d00ca))) (q (q (w 0x149c04d8b7f05ea 0x97a032c01f0126 0xd8c0328b890322 0x24c00f89e916fe) (w 0xb9c10f809b0512 0x149c113801f05ca 0x24c036800f0512 0x1964ae866c803f)) (q (w 0x28204dca5d0e05 0x2db402f81eb03d2 0x5540ba8a5f0232 0x2a4c5988768816f) (w 0x5540508a5e843f 0xe5608c883884bf 0x97c1dfcc4d0935 0x14c0aa81eb03d2)))) (q (q (q (w 0x1b40fc8091009a 0xd642c2425f84fa 0x7e4026809104be 0x1b4007827d05d2) (w 0x5d2026c1550682 0x3c17881190fce 0x17c27f425f82aa 0xefc0ba8a5f0232)) (q (w 0x1b41a0804d04be 0x2da026c155003e 0x1b41df8a5f0102 0x1341728155003e) (w 0xc6c2c28b9a816f 0xb9c036827d016e 0x1360aa8b89009a 0x2ee45aa888d01e5))) (q (q (w 0x288409840b7902a 0x2c4407a876d0eca 0x24426780b70b12 0x7c0498003061a) (w 0x1b4007808f0a12 0x9f414482870572 0x7a428c83a8816f 0x7c04980b7067e)) (q (w 0x164c4d288ae816f 0x2adc6698c1f138e 0x97e55b81e90622 0x3cc174c98b0fd1) (w 0x2dc412f88150d9a 0x23c28480b7156e 0xae413e82870512 0x24c036800f0006))))) (q (q (q (q (w 0x1ed41da408f803e 0x1fa426a83831736 0x47c5dc84990b16 0x2de00785530fce) (w 0x13541c183a51735 0x4c43b2425f870e 0x19c45df860a86b3 0x7ac1d5847d0753)) (q (w 0x97c457836503d2 0x3c28c851d17b6 0x4fc326425f8aa6 0xf3c0cc8109020a) (w 0x365433887590c16 0xef45f081e9075a 0x26b426d88af06ca 0xc07988511316))) (q (q (w 0x43c28e8bdb001e 0x66407581288333 0x154c12f8593021e 0x2dc28c804d01aa) (w 0xa2413e8093011e 0x2de143806d003e 0x1c1c338899d0c15 0x18c0bc8199825a)) (q (w 0xd94087839300ba 0x3c28c855309aa 0x2e6c28e8bdb05ea 0x23c05b82e505ce) (w 0x2de144806d003e 0x2f8454c8151195d 0xbd428a85190332 0x20404382f117b6)))) (q (q (q (w 0x2dc037805100a6 0x7c03680d50512 0x136047812d009a 0x1c1c3be82471691) (w 0x4b45f08d8515a6 0x23c5ed812d1532 0x7c28a8289187a 0x1464049804d025e)) (q (w 0x2e3421f401f803e 0xa2404884d30586 0xf0a026c01f04fa 0x1dac3aa87470976) (w 0x21e25d89d680db 0x1bdc32a8a070cf1 0x24e66a8766811f 0x1fb205bc8490c95))) (q (q (w 0x106c29e412f83c2 0xc8c61a876c82f3 0x18243c58bae8333 0xb9645b8d7a84bf) (w 0x30ca173c5a50cf1 0x1cba1d5c1870cca 0x238a1d6c4bb0786 0x2cda1dec10911fa)) (q (w 0x222c5b9828900ae 0x279c48882f50c7e 0xefe2868651048e 0xef46ac850d0ce9) (w 0xef433843d9860e 0x19821ecc56107b2 0xef609683d9077a 0xf66277850d0e15)))))) (q (q (q (q (q (w 0x1c1c1ec85130e11 0x15846e543d98ac2 0x10a6229894c8837 0x146c28c8d6b17b5) (w 0x273a22ac5610e0e 0x128c611447383aa 0x222c5b9811703da 0x12ec144841d0b36)) (q (w 0x228c1898a8488fb 0x127418b847c893b 0x1b7c14484731932 0xf6420d870908aa) (w 0x190436286610e0e 0xef42b084bb0aca 0x308c5ba81a887b3 0xc5c4458659022e))) (q (q (w 0x106e25d8289083a 0x106c28d83bf17b5 0x12ec1ec83bd025a 0x222c25787de877f) (w 0x107421c83171156 0xef41df84bb0512 0x106e5a8894a877f 0x112427785d90721)) (q (w 0x107c2c085d3088e 0x11fc1e983d5086e 0x1b1c2cd84930922 0x1b6422985650da6) (w 0x4b420e8c530a1a 0xe462b283bf0da2 0xf560c184650935 0x107e3648a470d95)))) (q (q (q (w 0x314c1c7851313b1 0x5141dd4437883a 0xf5420f8437089a 0x10945e984230306) (w 0x159420e865d0b36 0x327428c86ca8777 0x314c1c883bb02a2 0x10741df865d0c7a)) (q (w 0x314a1c8c3bd0aca 0x153c67a841d099e 0x308a1ddc41d0976 0xefe14488bb1266) (w 0x26bc6cb854d07bd 0x2d1c305873b03c6 0x1f44e78b75130e 0x12a421c867100e2))) (q (q (w 0xd5c25d8561083a 0xa8c5d243d580de 0x12fc4e7441f83a2 0x12ac5ed83d5095e) (w 0x54431b43d58976 0x2dd415f891b01aa 0xefc1ea84bb0512 0x19c2211c41d0976)) (q (w 0xafc06a8151083e 0x108c44588a5139e 0xeec14483bf07aa 0x158425d841d0722) (w 0x2efc2fe4391877a 0x13bc28986f08777 0x1bcc28d8bdb0582 0x4b41c886ef0a1a))))) (q (q (q (q (w 0xd12160c3d90ac2 0x22e21c8c19104ae 0x1d9408a8c53102a 0x10742b085970852) (w 0x314c3d4889487ab 0x166c16f8271083a 0xf5438382fd022a 0xf562b086710ac2)) (q (w 0xafc41b81cb169d 0x2ca41da43d98586 0x35fc47c8c5912ea 0x6cc5c48519114e) (w 0x158405943b5930a 0x1cec21887430e6a 0x2b84670851d0e7e 0x72c14f8acb0122))) (q (q (w 0x107e16182bf1456 0xbd428b8cb90b05 0x2b8419f8ce10e86 0x33840984423849e) (w 0x1cec5d385550a9e 0x109621181d50396 0x2f43898ad514f1 0x2f543334437857a)) (q (w 0x554372832d0312 0xcfc40d8d650a96 0x108c2128437068a 0x1df220fc41f01aa) (w 0xf562b08d5d07aa 0x249220fc51d083d 0x108e15c851903ca 0x23dc1a2821916a5)))) (q (q (q (w 0x359410c8d70884b 0xaf447b8341068a 0xbd44ab8a30886f 0x2dc37544398dd6) (w 0x5540c88185165a 0x35407a8095086e 0x55407a853a88ab 0x21245df85f288cb)) (q (w 0x2654239c1551a5a 0x2efc33c447d82aa 0x35423e449d8c26 0x119423ec49d0312) (w 0x341c57185150a96 0x108c22a80d5067e 0x11f2232c15517b6 0x14542a5815501aa))) (q (q (w 0x3d42328d650872 0x108c22a82bd04e2 0x30ac4cc443997b6 0x2f6c21184550872) (w 0x7145c582dc8847 0x8a45f286268873 0x17f45d7865e88ab 0x10e423ec45508cb)) (q (w 0x86404844398322 0x10e41a281e10947 0x23fc13881bb05ea 0x18546ba86468873) (w 0x11f2254c6370be6 0xcfc1a0823b0322 0x11f414d843888fb 0xafc16181bb17b6))))))) (q (q (q (q (q (q (w 0x269c16d44398846 0xd0216dc4551716 0x12ae0c4847d864a 0xbd419f823b08a9) (w 0x9c40dd8bdb05b6 0x12ac21182c3057e 0x2f7404842db8872 0x11560c888f71802)) (q (w 0x12fe1a281e11331 0x115416d81c508c9 0x6ec15f8bdb0872 0xb6e28a84230586) (w 0xd1447b829b0945 0x96c04844398682 0x664048446583c2 0x19b432582bf04e2))) (q (q (w 0x119419f81e50dd6 0xafc21c81850586 0x2f6c07a82db0846 0x97c21182bf053e) (w 0x6ec16d87690cda 0x2f6c07a84230586 0xb6e5288a068333 0x108e0c486450cce)) (q (w 0x1ce4372846582aa 0x107c5ed819901ea 0x128c0f489988947 0x11941a244a3883e) (w 0x3d439c84a30dca 0x119620f8bdb0332 0x2e9a251c1bb19bd 0xd1447b82190546)))) (q (q (q (w 0x13fe0c884fb8682 0x3d40cc873908ca 0xd020ccc41f17b6 0x64420fcbdd084a) (w 0x16a42d187390e86 0x14644be44658e7e 0x14061c88191068a 0x1426130825b16a5)) (q (w 0xcfc19181e516a5 0x14042c485550a12 0xaf415f802908ca 0x15542c444658332) (w 0x66423284390322 0xc8c12d833e8a03 0x142428080908a13 0x119421c81910b12))) (q (q (w 0x299c16f45018332 0x61413885950de6 0xcfc17a84650872 0x149e0cc850104c2) (w 0x1bac3258b051659 0xcfc17a85270b52 0x6440c2850104c2 0x25423282710872)) (q (w 0x337a21cc1990b2a 0x212433344659a2a 0x1fb2280c6e50c8a 0xcb2293c1b503ca) (w 0x78425f833f0312 0x12fe0d981b50396 0x12742d184730de5 0x1454280447382aa))))) (q (q (q (q (w 0xcb42e58bdb08e6 0x6d40d981550312 0x162425f82c301aa 0x11ce21c85270332) (w 0x30aa24ec80f0e7d 0xf3c5ed447388e6 0x35442444bf8c1e 0x2a9c33a45018586)) (q (w 0x5542c4818913fe 0x14be2a58b248a4f 0x14644cc8527155e 0x10e40cc873f0a3a) (w 0x1464297452788e6 0x144c592452f955e 0x8ac0f8854b0e7a 0x14bc3728d1514a2))) (q (q (w 0x11cc21c8bdb155e 0x2b842aa8ba68a5f 0x1c5a98ae28a73 0x14bc28e85388a77) (w 0x1c4047452f88e6 0x26640aa81890cf2 0x1274309851d17b6 0x149c2d1852f0b12)) (q (w 0x6660cc843908e6 0x12a221cc81b0681 0x2fec3c44473940e 0x5442398bd08953) (w 0x149e287819888e7 0x108e0aa81910845 0xd14151825d174d 0x66421187d30682)))) (q (q (q (w 0x108e29386e517b6 0x108c39c82e501e9 0x14440cc8bdb0a4e 0x61452441998332) (w 0x25f2172c31d141e 0x2c7c13e8b3d0a26 0x14742e585388847 0x5e2293c1990622)) (q (w 0x2f843b582710ae2 0x2d1c4be87650ece 0xcfc39c85190a2a 0x2f6c0cc831101ea) (w 0x209c1d241798a4e 0x87450e8b2912ea 0x363c0f08c5903b2 0x14644be801f0586))) (q (q (w 0xcfc38f8739074b 0xe92297c1990622 0x14bc2d4873f0e56 0xc442938179067e) (w 0x15cc6c541798332 0x13449d43a5867e 0x2cf41d2830d1792 0x2f6c07a85150a32)) (q (w 0x2f6c07a87390b12 0x149e0cc81790b12 0xaf40e581d3046d 0x5e42938837009a) (w 0x242c4f841798332 0x8c41758bcf01e6 0xcfc2a785550aae 0x74c0ea8b530616)))))) (q (q (q (q (q (w 0xf6400f82bd0396 0x664118c815106e 0x131449b423782f2 0xaf400f82c285d7) (w 0x8441da846487b3 0x33dc6c78ab7043a 0x64411b8bdb003e 0xf640dd81791712)) (q (w 0xc4455843b58332 0x145428c8b3d1146 0x2f6c1da87f708ca 0x5e45c48191046e) (w 0x5e60cc83d90376 0xf640bc82890529 0x201459e41798332 0x134c5a9830b0a16))) (q (q (w 0x8de1ec8a3516f2 0x1d0a0bcc1790332 0x6cc49241998a1e 0xa5628685110512) (w 0x9d414a84d3174d 0x10d213ac50f0a22 0x3b61bb840701da 0xb6016802b1139)) (q (w 0x84e15282131245 0xa563228b770ccd 0x22ea1bbc9e717b5 0xed60d281a906aa) (w 0x22ea232cb731246 0xa9405f821317fe 0x1bf2293c9390016 0xc5c6138105052a)))) (q (q (q (w 0x5e40db83190512 0x147428c8924852b 0xa240d980d5052a 0x149c14488b4852b) (w 0x4642a5832e8a5f 0xa540bc852f0a73 0x14e2297c2a31272 0x24e4151829502f2)) (q (w 0x14740b083768a73 0x17842e686890c32 0x14bc07585390d0a 0x149c13a8179025a) (w 0x17fa1bbc2f51272 0x2ecc19b8661177e 0xf141ef811f0f1a 0x35409680f3085a))) (q (q (w 0x3cc0758c2281e7 0x2f6c28f88bb102e 0x3c47981ff095e 0x22941da805300b6) (w 0xbd4293817906ee 0x3ce14482751272 0x3cc28c8c99174d 0x2dd449c82950546)) (q (w 0x19645ba846481e7 0x1cd2079c93901e6 0x31840bc812d09ee 0x1dca13ac2ed03f6) (w 0x7ec13a85191982 0x9d6079817905da 0x122214ac4d51249 0x6dc5464377878e))))) (q (q (q (q (w 0x14e658b85070a5f 0xafa29ec1cf07b1 0x2dcc45185438402 0x241a2b7c1b718ba) (w 0x241a2b7c56f062a 0x7944e745718622 0x31744838319173e 0x150c5b9456f8ade)) (q (w 0x1c222a1cc5d0ade 0x15ce3178105127e 0x3d41a08d4d0ecd 0x3bc073874d0ae6) (w 0x165449184650ce6 0x15ce62e86591116 0x5e41a0807d1289 0x1f4287873c8b03))) (q (q (w 0x1c243e1822f0efe 0x7b444581050b02 0x2dcc2b9889d0376 0x31742b7854317b6) (w 0x196423245438ce6 0xa94109820688cb 0x22ec25781a903aa 0x11ea0d4cc5d0d72)) (q (w 0x15c4232420782b6 0x3ca152cc5d16ea 0x1924380866b040e 0x2f6c15289070636) (w 0x3542a1857703fe 0x273c15f81a908ca 0x65a103cc5d16ea 0x28405280eb07d2)))) (q (q (q (w 0x12bc30388171846 0x7840f181d1133a 0x367c006870117b6 0x19ac18a83110632) (w 0x1f84028804b120e 0x3c0058207114a 0xafc23282f50352 0x31742ca8b75139e)) (q (w 0x2962a1857705a2 0x6a636f85790e11 0x17fa052c0a51039 0x5c4320866102b2) (w 0x81e62f875483c7 0x123c6f085771b61 0xc562af846e854b 0x1eb2237c9a10259))) (q (q (w 0x21740964543916e 0x15c60c58d928adf 0x247221bcb89086d 0xd4456d457386a2) (w 0x16162ae83c28b03 0x2c822c5ca190259 0x16ac3eb458d8ac6 0xa5626682948baf)) (q (w 0x359a281c5390a05 0xd443db4539893a 0x16ae2d58d588bb3 0xa022d6c5ad1531) (w 0x270c1064281920e 0xcc40968336841b 0x107e20f8436866f 0x1b5a2efc0eb0085)))))))) (q (q (q (q (q (q (q (w 0x310c3b645eb9896 0x1c942bc86e08c4f 0x1c6c2bb87268c8f 0x241c2a58c5c8d3b) (w 0x14c01381ae8d5f 0x62424d46b39286 0x1af603e8a068d73 0x2f7404a8155165a)) (q (w 0xb943258179155e 0x8ec3dc880885cb 0x5540c4808e8e5b 0xee41b48744811f) (w 0x22845ed43698906 0x1d1606e86288907 0x29605282891039 0x8b459281bb07b1))) (q (q (w 0xcfc5ed823b0a96 0x6cc0db832315c2 0x19e454386128f53 0x1db440a81910c6a) (w 0x1eb62d185a902f2 0x1ea62598a890f52 0xf44597848b0be1 0x64440a815502f2)) (q (w 0x784579826a8917 0x2adc1888d8f16f2 0x6d409747b587b2 0x5e42458488825f) (w 0x784119826a8917 0x12223dbc3d9156e 0x16a40bc83b11662 0x1f340c581a68f9b)))) (q (q (q (w 0x10742d481550916 0x152c097853a834f 0x14ee1a2848b97ba 0x69e0d387cd9712) (w 0x1eb43ebcb891851 0x69e09187a9034e 0x170c21c8a2517b5 0xd041a287e50476)) (q (w 0x2d822e1c1231712 0x205431a85c302aa 0x168c2d4876d0efa 0x72c5ed45c3834e) (w 0x1eb60aa81508f53 0x1eb23eecb9314fd 0x1f74267862d01ba 0x205426787648f5b))) (q (q (w 0x155463585a90f5a 0x69e0d385c30f9a 0x152c5048a2507b1 0x2b8419f8bdb0476) (w 0x170e0d381b70646 0x1db440a8b610c69 0x69c54481550b86 0x120a0d3c5a30b52)) (q (w 0x120e1ec81bb0462 0x13342e1cb4b11f1 0x154c1088365137a 0x1ed45708ab70ad2) (w 0x1eb61ec87170ea6 0x652175c38305d5 0x10a0cac0950906 0x1edc3fb84c3003e))))) (q (q (q (q (w 0xf640c887ad0c26 0x95c2118bc88087 0x182455b850904c2 0x16a40ca80430b12) (w 0x1f1c51b40438b46 0x1d1c55b80eb03c2 0x10c1ec88150b12 0x281c33640438b52)) (q (w 0x10c0aa85a90dd6 0x26b20cac123034e 0x15542a58ae305d6 0x281c33444838aa6) (w 0x10c0aa84830dce 0x1fb2241c123034e 0x120c04746e7963e 0x168c0918043032a))) (q (q (w 0x122c3eb4043834e 0x2e24047c3451512 0x10e0918043032b 0x2b842848a4f17b5) (w 0x29443d441a782f2 0x5e41d881910dce 0x152c4204483825e 0x19b403e86b70917)) (q (w 0x31aa241c1790906 0x69c24187ad8aaa 0x6446ea86788907 0x23c24187b58eda) (w 0x23e2d185a902f2 0x2c7c241c48b18d5 0x25e4211448b84ae 0x69c0f08b4f1466)))) (q (q (q (w 0x2e243da8ab70622 0x168c021808f07b2 0x10e09181790b52 0x108c43780750c1d) (w 0x5e40d18ab717b6 0x5e40398674811f 0x1f42458bda8f6b 0x1ed430785090cea)) (q (w 0x120a047c179011e 0x281c33a448395c2 0x10c379808f02aa 0x6ec42a8bda8917) (w 0x122c1ec81a3156e 0x34a2047c043011e 0x644307807302aa 0x13c2245c67502f2))) (q (q (w 0x1622278c23b049e 0x10c091808f0916 0x1942021c123032a 0x349c047c6550b46) (w 0x78429d8c6b0b12 0x10c5c483451512 0x122e0f28c6a832b 0x10c0c486550aaa)) (q (w 0x2f6a3dac1950b46 0xc8c570833f199e 0x62431b86550f6a 0x6540dd804302f2) (w 0x13c463546558b46 0xcfc03984f183c2 0x155419286090cda 0x19542c4864b18a2)))))) (q (q (q (q (q (w 0x6ec02181790b52 0xc94278833e8cab 0x183c2c480730aaa 0x19440c281890cea) (w 0x5e40dd81950caa 0x6dc3f641958086 0xf643f644f187b2 0x6542c485550cab)) (q (w 0x1ede2aa84828f6b 0x14ec0aa826f0c6d 0x12ac27884550be6 0xf6415e804302f2) (w 0x1ed40ca82c301aa 0x14ee03a8c86832b 0x168c30987530efa 0x1d3c5b387788ea7))) (q (q (w 0x1d4e3a9860f14ee 0x65404781891855 0x31aa3e3c7b50086 0x62469387c71512) (w 0x10c3da8195011e 0x20d44bf86708087 0x216a0cac64d0c16 0xe1c4f884d70a9e)) (q (w 0x1ed60bc83b1159e 0x10c0ca87db0b4d 0x5e440681890322 0x1f1e5318ad8832b) (w 0x236c0c48155182a 0x1f360aa817900e6 0x17cc2808dc50931 0x6243da81950f9a)))) (q (q (q (w 0x1f3640681550322 0x199424c8aa515d5 0x6541d887cd0cd2 0x20340c881890f6a) (w 0x5543e3419582f2 0x2f4413747b5901a 0x17f432f80730f6a 0x55440a8179032a)) (q (w 0x5e20cac80d0322 0x5e23dac80d1a36 0x1ed40ca80430ab2 0x75416d8bda8ab3) (w 0x17cc2fe8b2d0a02 0x5e41d881950ab2 0x6240c88155091e 0x128c5ed4195901a))) (q (q (w 0x6440ca83d903aa 0xb6e0bc83b1101a 0x261419f830b18d5 0x128c11d82da8947) (w 0xb6e0ca83d903a2 0xb6c0ca82310749 0xcec0f284a28463 0x20340ca83d90462)) (q (w 0xc8c24586e6832b 0x65419f8b1f156e 0x31ac5708b2483cb 0x8c62a5812f0aaa) (w 0x334c57085c31379 0xf640f0855518d6 0x65425581e50462 0x79426183d883cb))))) (q (q (q (q (w 0xec40c88cde8463 0xb6e0bc8bdb0476 0x75c16d841f1331 0x8c409781e50376) (w 0x115413542db832a 0x4bc16d82bd09e2 0x1eb216dc1950462 0x8c409782db15c2)) (q (w 0x133c6354231832a 0x8c419f8b1f0646 0x28e20cac19503ca 0x4c20f2c6090f16) (w 0x3d42a5876517fa 0x133c0ca804317b6 0x2c7c19f832318d6 0x2c7c55b8483156e))) (q (q (w 0x3d417286ea8463 0x65402187b717b6 0x6ec0d3822c85b7 0x2f6c16d8c6b0caa) (w 0x8c411d812f0f6e 0x10c07a806c825f 0x108c669831116e6 0xf640f081950466)) (q (w 0x1ad2036c12f0462 0x17e435d865b0b42 0x14240bc806d0d6e 0x30c26484350a26) (w 0x26f4635821d12ea 0x2ef400f831116e6 0x654119842319a6 0x4bc11883d903c2)))) (q (q (q (w 0x278c106839880db 0x8744ba806d0a3e 0x108c6698c6b16e6 0xf6418881e10466) (w 0x5e41d88231025e 0x1d1c2b08a4c80db 0x151c15c84350dd6 0x2ac44928c59130e)) (q (w 0x1db43b481b70366 0x1b458880f50eca 0x10fa061c043032a 0x4be03689251ae2) (w 0x5543758ae90659 0xd14349866d0a4e 0x7840e78ab1067e 0x5e4061812f036a))) (q (q (w 0x6540368b1101ea 0x2c4407a87550086 0x2eca061c043032a 0x39c23d8155086e) (w 0xb0c06a8a290cda 0x1c7c0bc80c3057a 0x6540218b1101ea 0x18240c284368187)) (q (w 0x192c28987671672 0x9c4375866d186a 0x1da40bc82bd07b2 0x10c58880f50eda) (w 0x30c097c06d032a 0x1d1c25d8a4c834f 0xa1c37582eb086a 0x1db43b482b90516))))))) (q (q (q (q (q (q (w 0x6540218b1101ea 0x10920f0c9ab00da 0x55c1a0864b063a 0x1f412f815102aa) (w 0x354071862b0cda 0x75c34981e1057e 0x1da406181a70376 0x10c0bc8b1101ea)) (q (w 0x69e28b80c3832a 0x146c036829f18e9 0x75e1ec82bd0186 0x29d40f0c209067d) (w 0x153c1ec8b29034e 0x7820d3c0c303ae 0x93c55141e187b2 0x2340c285e48413))) (q (q (w 0xd140f08155110a 0x1f8c2f083cd0412 0x69c28b8c690d26 0xb0c05e81d70a9e) (w 0x1b40bc83b1057a 0x1792046c0c3032a 0x1a4c3f185e116c6 0x20dc3f281550b8a)) (q (w 0x5e42a78c6b1a6e 0x2340e981cb00da 0x30c0ca851b095e 0x69c56e8ab0834f) (w 0x1b404680c30a36 0x34aa046c0c30a2e 0x1bac3368179032a 0x1f1c1b440c3832a)))) (q (q (q (w 0x30c1d88a931a62 0x69e0bc80730086 0x253406a8ad90c09 0x69c3038c710902) (w 0x69e03680430186 0x1b4021895d0925 0xec40618a93034e 0x252437441a782f2)) (q (w 0x17f403686f70de6 0x2bea061c0c3034e 0xec458880f514a2 0x6ec0ca804302f2) (w 0x29ba0d3c0c307b2 0x11fc3b68b310bda 0x72c6358b6f1072 0x7fc0d188370a2e))) (q (q (w 0xec4046806d034e 0x30c1ec819502f2 0x2ac46a489388187 0x76407a81b5165a) (w 0x1b402181791622 0xf6404a808d0006 0x69e0618b89032a 0x69c0e582570945)) (q (w 0x77a0d3c0c307b2 0x72c1518c6b00c2 0xcfc046807f0006 0x30c12b83450316) (w 0x8e40fb832c80c3 0xd140c280611036 0x1b412b807f067e 0x1860d380c3011a))))) (q (q (q (q (w 0x3540c280b71659 0x1bac04a82c3086e 0x6d40d98d80816f 0x3d405b81d911f2) (w 0x30c0d380611622 0xc03681950086 0x8cc47c4061811a 0x30ac635406d8006)) (q (w 0xd1410c806d0872 0x23403081550682 0x10dc0aa80b680c3 0x4bc030406d87b2) (w 0x79205bc0610a36 0x3d43b481790376 0x18405b81d51622 0x5e2061c1950086))) (q (q (w 0x2c4407a81bb1a4a 0x65403080b703aa 0x1af4336412f8086 0x41c0a941a782aa) (w 0x69c1a241cb80fa 0x1bac0bc812f0476 0x7440618b2b0c96 0x3d4046800b0006)) (q (w 0x18405b81d51622 0x3492046c043032a 0x3d404684a30476 0x6ec0e881d51622) (w 0x10c0ca8061016e 0x236288806182f2 0x18205bc23700c1 0x213c3c140c38a16)))) (q (q (q (w 0x22dc37b8d0f0186 0x4be0bc80b700c2 0x65633684450dd5 0x1d9a07ac5a501e9) (w 0x4bc07a8179032a 0x4be06180b70376 0x359419f8d0f0e59 0x1e0c37b81790a42)) (q (w 0x65603088b701ea 0x18412e82631ae1 0xcfc17a8956834f 0x1e0c0ca81a7834e) (w 0x22dc07a86f70186 0xaf413880b700c2 0x9c40d340c3825e 0x4bc05b86eb057a))) (q (q (w 0x359468b40f58186 0x1d405b86eb01ea 0x30c097806d0c12 0x142c3b3406d82f2) (w 0x264c03080c300da 0x6444ea406d80c2 0x30e2b08668816f 0x19c207ac96708e6)) (q (w 0x3d454c40c38186 0x2f6c3ed83b114a2 0x205445b8179011a 0x6242b78155016e) (w 0x236030806d101a 0x18445b8a350099 0x3d62ec8498809b 0x5e41d884d1011a)))))) (q (q (q (q (q (w 0x14ac030806d009a 0x136030850d00c2 0xa403085111031 0xa602682bf057a) (w 0xd62026c39d072d 0xf54377406198ba 0x20c4316406d8ac2 0x3444315408d8e76)) (q (w 0x15b436e412f82de 0x18a406d86ce82f3 0x4740258142832b 0x1d2437b411d8242) (w 0x69e3a186790ec2 0x1e7a0eac115084d 0x1d9436886eb0ac6 0x384c30541d78eaa))) (q (q (w 0x101c146854883bf 0x1d643a486ee83c3 0x486028812083cb 0x19c40fbcc3f0cb9) (w 0x8c656887608413 0x1df2119c2e70cd9 0x323c6f342379bd2 0x55409f817484bf)) (q (w 0x1d540498738851b 0x1b0c2b186ee8127 0x4140bf8c9e853f 0xb9617e8bf085b7) (w 0x19ac32f8e251729 0x3946d442e78cce 0x19e42b6820885d7 0x2fcc33642098cd6)))) (q (q (q (w 0xda62298742865b 0xe5e33a807d0e7d 0xe763aa856d0ed9 0x1bda063c0e5018d) (w 0xe96412863f060e 0x1f640e18179108d 0x47608e813c883f 0x10ba09ec3690e6d)) (q (w 0xda620e843d1586 0x5ca211c54b021d 0x10d65d984259506 0x10de36a80e10ce1) (w 0x44201cc0390169 0x1bf205ac1470052 0x1f6a0a3c70b079a 0xf3437944398846))) (q (q (w 0x1c0088da6887f 0xf2c6074455801a 0x29fa239c491092a 0x5b2241c25104aa) (w 0x32f2245c3110636 0x25c428344918a2e 0x5b423585930a22 0x122c28b887507ae)) (q (w 0x199425344a382aa 0x32449180fa8993 0x2a4444d40fb8636 0x173404181cd1302) (w 0xc6c4e0851701f6 0xd4241866502ea 0x5540d984a30992 0x19ca07dc483156e))))) (q (q (q (q (w 0x143433a81cd94da 0x19a43f885a70ce2 0x19e46d482eb1962 0x5d4005812d006a) (w 0x1fc2e681551592 0x226a251c5170106 0x144428e83f306c2 0x128c05480a1074e)) (q (w 0x3ec248866502ea 0x5542418ac9006a 0xfce5b48636874f 0x265c33a8673089e) (w 0x19942888517055a 0x2b2433080fb0cf2 0x2a6207dc3a702aa 0xc3c0b743a799ae))) (q (q (w 0xeaa248c66d07ae 0x19c40e68be10a9a 0x145c288851b0cea 0x19e4248839102da) (w 0x199460d41cd8916 0x7340aa887507ae 0x335c1628b6a8723 0xe4443a816c858b)) (q (w 0x29fa0e6c155039a 0x2b241a1830b061a 0x144433a439184ae 0x19cc18384570b62) (w 0x19e21d5c5170cd6 0xe4433083ab094e 0xe440ba86370cca 0x3ea1d5c155039a)))) (q (q (q (w 0xe9a07dc1cd036a 0x9f6096827d050a 0x19cc16289d71665 0x45c33585cd0a9e) (w 0xe44096827d05de 0x270428b8d0502aa 0x9f61d580fb196e 0x2e8c2888b7b08ed)) (q (w 0x29fc0fa8069044a 0x5544e0827d0906 0xeac07d8cb70a2e 0x4ae064812a844b) (w 0x20ac0f68ac109c9 0x199c33888d918ba 0x19cc28e851b0aa2 0xbc48a427d8a2e))) (q (q (w 0x29fc5d185cd0106 0x8944e0827d0906 0x73407d83ab196e 0x9dc487408382aa) (w 0x7360618a9881f7 0x2f6c2fa81f104f5 0x2160378089010a 0x101c07684af0a91)) (q (w 0x280469740898516 0x280a076c6650fd2 0xf141ff866b197a 0x89628a844f085e) (w 0x19e407985a303ed 0xdc43f48ab501da 0x2f6c33a8671044a 0x147428785190a2a))))))))) (q (q (q (q (q (q (q (q (w 0x199408f83b10cca 0x1984042865e81db 0xec401480f30112 0x146433840858ce6) (w 0x21432e856303ef 0x105c07640858a2a 0x19e2042c03d010a 0x19943f48a0107e6)) (q (w 0x13340148661089e 0x21406187f1172a 0x113c68140858cea 0x280431b87e90cf2) (w 0x2e5428686610cca 0x21405940ed8052 0x2ad428682258cea 0x9ee33287e90cf2))) (q (q (w 0x9ec66b8ab51531 0x19e433a85a301da 0x18e2076c6650fd2 0x30640b8427b9796) (w 0x1434076427d82aa 0xa162878a5081db 0x3b43388ab50261 0x2ad405986748517)) (q (w 0x2f8433287e90cf2 0x1762162c0ed0ce2 0x266c55042ef8f9e 0x100446a865f0fa6) (w 0xa2c2b782ef0cd2 0x280431b866b089e 0xb1433b80ed0cca 0x19c455a8be109b6)))) (q (q (q (w 0x116c0e6428b81da 0x3b429a87f5156a 0xa2c11286650516 0x19943f48ab50cf2) (w 0x199471485e481db 0x736004800f0026 0x11ac0da80390fd1 0x1224301403988c6)) (q (w 0x14cc26b42258c16 0x106c2fd42c5870e 0x8742c942ef8db2 0x376c38943918432) (w 0x1c9c38d844f0a32 0x1c6c087843d0802 0x119c1b2854b0e5e 0xe9e266839108c6))) (q (q (w 0x1c8c26b89510a85 0xd6c3978727087a 0x22543f585408757 0x2f6c345852f1602) (w 0x10c0c78191049e 0x84411d8585025a 0xfce0aa8401083a 0x10c0c884370751)) (q (w 0x2f6c2c28155025a 0xfcc252873b0a3a 0xb140878ddb093e 0xe9c1d587e909a2) (w 0x152c1c881b3089e 0xbc437843a98802 0x193c22481050216 0x11ac10884010752))))) (q (q (q (q (w 0x113c10c854b021e 0x2f7c5ed43a98722 0x96c12786cf0c0e 0x19ac11d812d0086) (w 0x152c25d810f1532 0x152c1d587e909a2 0xea41d387590366 0x14bc37a43a98722)) (q (w 0x112c09680430216 0x113c108838f1532 0x194c3af84bb021e 0x136a021c39108d6) (w 0x2c021f9c4bb04b6 0xa4297867717ce 0x2f6c1f9826d0c22 0x8ec02187410a3a))) (q (q (w 0x152c3c0810f0422 0xeac3f484d10752 0xe440d9854b074e 0x9b64d687508087) (w 0x44425287a307b1 0x2d43a5874d1982 0x10c13689ad0a96 0xe9c1d587e90706)) (q (w 0xe442a584630366 0x1b9444486ca8087 0x42c22443a78e6e 0x18f436786c30802) (w 0x1d6441084468217 0x43c1d3810b12b6 0x1d044ad86da8217 0x2d45ed810b0ef6)))) (q (q (q (w 0x14544d6820d164a 0x13341c185171722 0x278c1c683530fd2 0x8440d981b70086) (w 0x119c231846b089e 0xe4410c821d0a96 0x1924444863c8087 0x1b3c641866a8217)) (q (w 0x18fa085c10b04f6 0x1fa213dc1091796 0x190c3f443918df6 0x9ec37443a788d6) (w 0x2c340dc427b9756 0xc8c02183428753 0x191417d86fc8757 0x10060f8873c87e7))) (q (q (w 0xeba20dc3c70941 0x5942fd43af80aa 0xf9436744378d8a 0x1cdc540874087cb) (w 0x1942225c10f0e6a 0x1dca22dc67502b6 0x146c20744678052 0x2dac25d8cc110b2)) (q (w 0x14fc225440f88ce 0x112c28c81288897 0xa41388c5d081e 0x3044ef8bcf0862) (w 0xbb400f82f1020a 0x4a618c8593042e 0x1c5a207c02909b5 0xda44b943ad875a)))))) (q (q (q (q (q (w 0x4a40878d9b179e 0x112e28c8029025a 0x7c5e7836904e9 0x4a418c844b0426) (w 0x8345c842138762 0xc642b484fd03f6 0x12c0218222841b 0x7d4178811b0632)) (q (w 0x11ac18c851f1746 0x12e109820d0252 0x8e415c843112e5 0xbb4087812d0a3e) (w 0x103463e82f100a2 0x87410b84630182 0x11ac10682130096 0x12e01483190252))) (q (q (w 0x1fa44e585850e69 0x30639b87410e26 0x4a43f484cd0095 0x1c9c04387168237) (w 0x12c060811b0e36 0x4b40948213041a 0x272c3f440878052 0x4a4025808706a2)) (q (w 0x1c6c1a883ac8097 0x4b4094804b0d3e 0x85c4b4404b8052 0x2dcc32c888b0a4e) (w 0x12f2025c3190096 0x21e2cb836d038e 0x30637884a50ddd 0x19d208dc1eb188d)))) (q (q (q (w 0x4a6385860f02ca 0x1c1a0e3c4370cb9 0x1bfc2b0820d8a32 0xa41eb42138052) (w 0xa41098504842f 0x14540d48a988447 0xa409683b101e6 0x1132109c2230426)) (q (w 0x2af410a4223822a 0x9d643f82c2842b 0x358215cc3c50056 0x126a1b4c3b101e6) (w 0x43c207436d948a 0xda61b483b101e6 0x9d615c802304e9 0xae630780710ce9))) (q (q (w 0x22ba052c0a5021d 0xd7c45743ad870e 0x9d41cd8c11039e 0x30440e78515075a) (w 0x301c3be41cf8006 0xaec2b086ef04eb 0x10e420743ad816a 0x136a225c369086f)) (q (w 0x10e424f815500da 0xa4004811f016a 0x119e2a6854b0a32 0x119c28c8cc1086d) (w 0x10de36083690d82 0x2202036c06d0169 0xda2233c0ef15ae 0x152c1d643698d82))))) (q (q (q (q (w 0xda4233844b1982 0x14745ed850f0a32 0xda4360821286d3 0x84c0e782168427) (w 0x1eec33941cf886e 0x85e28580a48427 0x1baa1b4c24715f9 0x145405243ad995a)) (q (w 0x18a42b68634886f 0x4b42d28ce68897 0x11de62c843288cf 0x78c0aa8897093d) (w 0x5b4075848382ea 0x2d0c0f1448b8052 0x1246014816d02ea 0x128e342815b0bc9))) (q (q (w 0x129c0aa8bf90559 0x5d40b8816d0c86 0x22dc09641718662 0x12f66e886748977) (w 0x87a264c03d0935 0x16ba272c3c70932 0x143c01e44f18556 0xa9c2b281110a03)) (q (w 0x19c2282c55f0002 0x114c6ed45099ba6 0x379414783ff1bce 0x152c3be850b1536) (w 0xb442af80010b36 0x12643b2850f0e76 0xa9c28285650222 0xd12147c5630a1a)))) (q (q (q (w 0x100c2b9425d84ba 0xfb644c83ed0a0b 0x15ca282c3610a09 0x9745ec448d891a) (w 0x5f4383854f09a6 0x157c000856302aa 0x152c3be84530926 0xfb43b283c70b2e)) (q (w 0x143c28283eb03be 0x1594088855f0002 0x158c1538723051e 0xa9c2868de70a1a) (w 0xa3e602864c82fb 0x1c1c33882e51a81 0xffc14786b90306 0x165c24c849b091a))) (q (q (w 0xf42a5877d1bce 0x157c00085650222 0x1422147c563054e 0x1df46f3876508a6) (w 0x42b1828f0a96 0x1602147c2a70abe 0x1594088828f07fe 0x152c000428f854e)) (q (w 0x218c60b42e58abe 0xa3c391859b0b2e 0x15342b182e50efa 0x1d921f5c55f0002) (w 0xa9c6f383eb11f6 0x166c2b182e50efa 0x14546f243eb8b2e 0x5f470b83eb09de))))))) (q (q (q (q (q (q (w 0x158c172877d051e 0x92c309428f854e 0x165c2d783390f0e 0xfb62cf85f087d7) (w 0x1f8c2f08c070d09 0x142664787008a0b 0x14ae30389530be5 0x5a299c1871835)) (q (w 0x36c5df453f821e 0x4237814a8a83 0x15660f383448a87 0x62c1a08b0d1871) (w 0x184401283ce8ad3 0x194a2b4c6bf0ad2 0x19dc2b4890114d6 0x19dc2a086108ad3))) (q (q (w 0x1e2418883410322 0x14fc23785a30ed6 0x15a431980290db6 0x15a601286bf0f0a) (w 0x11bc3b588b70951 0x19da2b4c5690a7e 0x64411d8611175e 0x1dec0e18341067e)) (q (w 0xa436d86bf0a26 0x19dc06d81ca8b0b 0x14543a080290db6 0x194c35f85690dea) (w 0x148c31941cb864a 0xc7c1918a730396 0x2fbc32941cb8b0a 0x7c408782f5064a)))) (q (q (q (w 0x1bd43af81cb0f02 0x1dac25485690d7e 0x8ec5f4458588de 0x16141a0833f0322) (w 0x1dac25481cb0f02 0x15a437a86bf08de 0x4b400b41cb8a7e 0x72e08781cb002f)) (q (w 0x126a237c1350205 0x12c297453f831e 0x145c0e5456983ea 0x170e28d81ca8b0b) (w 0x1716198812d17e1 0x354a2f6c001128d 0x29cc5878789063e 0x964129824f0f0a))) (q (q (w 0x8ec29885ed0e1a 0x150c3b581cb0e5e 0x9661e3878118ba 0xf843a0836f0ebd) (w 0x25d42b4892f0a0e 0x150c3b580250396 0x18cc4c486f4804b 0x12a401286530cee)) (q (w 0x18cc30880db024a 0x64424b86530cee 0x150c3b58189031e 0x426d8259068a) (w 0x14440e5402598ba 0x1fa405987888397 0x1dac000872f0932 0x1e140128c5d0a86))))) (q (q (q (q (w 0x63c24f40018396 0x1d7c34b826c804b 0x19da0e5c5c30ef6 0x150c3d042599936) (w 0x62412c865284db 0x150c3b580250c66 0x966096826d0ebe 0xf741c081cb0e81)) (q (w 0xd840928259078e 0x150c3b587810002 0xa400b40018b0a 0x608780010db6) (w 0x15ac198812d0b05 0x1aaa00bc30709de 0x17c2092c0290a36 0x12e454c41cb8a66))) (q (q (w 0x2aec201848c84b3 0x1404136c8710932 0x15bc5f0825886df 0x18b4311849b04da) (w 0xf8426885d887c3 0xdba1f0c50d0a1e 0x185a1b7c6230a1a 0x144430d815508f6)) (q (w 0x262c3128a2d01aa 0x188c55d836f0fd2 0x18bc1c788eb07c2 0x113c4c586250a16) (w 0x2aec08786290fd2 0x125e1b783e10c46 0x185430f831b0b25 0x137c084811509da)))) (q (q (q (w 0x18bc252838f029e 0x554314810f0a16 0xdbc0008623145a 0x17c430b80730c5a) (w 0x21c4312849907e2 0x14341f0849708c6 0xf86264800086df 0x126a231c46b0935)) (q (w 0x188c0aa816d0f92 0x40968796892f 0x12a617e85aa894b 0x18841b786310c6a) (w 0x12942ad862d092e 0x2f9c30d44c98002 0x18c412586170a36 0x27ac317862106de))) (q (q (w 0x188c299846b0be2 0x92e2678555173a 0x92c30a82fb0b55 0x156c31684970992) (w 0x18841b78631094a 0x72a125c61f0002 0x1884311816d02ca 0x113c6e941cb8c2e)) (q (w 0x10c41ff84978932 0x22542f880d507c6 0x187c30b8629191a 0xfb2252cceb0396) (w 0x152c24c863507d2 0x188c2a684a5007a 0x18c40e5861f0c42 0x35020e5c24b06de)))))) (q (q (q (q (q (w 0x3cc125ca990a32 0x4b4225803d0762 0x144c31743ed8396 0x113c1b786310b62) (w 0x1294098862c894b 0xfb425c8635025a 0x129608486288263 0x1f243168be10165)) (q (w 0xc1c30a844b07da 0x18c431186350262 0xf0a098c62106de 0x44e5862d17c2) (w 0x18a431187e9025a 0x14541ae43ed8262 0x3c40c980031446 0x27ec43c87e701e6))) (q (q (w 0xfb401e83b107ba 0x188c098846b0fd2 0x364430c41318396 0x141c1fb89c306ea) (w 0x64c18d8593125e 0xdbc3118c1707d2 0x12c098849b0932 0xf0c314435d8396)) (q (w 0xd762a9835c86eb 0xc54000812d06e9 0xd762a5835d0c3a 0xfa420185130919) (w 0x4c424c862307c6 0x145c5c2861a86eb 0x47c4628d4087bb 0xfb6311862501e6)))) (q (q (q (w 0x4b41ba83dd0be1 0x136c1f6836f0c62 0x4c424c835d0896 0x5c30a41cb8396) (w 0xdbc31886230a66 0x18bc1ae86350c42 0x2bbc2f840178396 0x72c31784ef002e)) (q (w 0x1884096836f0c62 0xd7424c83c70c6a 0xc1c6ac40178262 0x2bc42f885330c2a) (w 0x2f8431685130c5e 0xf1c0aa84db002e 0x4b431184990936 0x18d41b786310c42))) (q (q (w 0x5e098835d0896 0x30ac1d585551465 0x24bc27385028263 0xa44ba854b0aaa) (w 0x262c46d86248397 0x17c430b86290212 0x72c3f4854b0322 0x4c40aa81890c2a)) (q (w 0x4c600b836f0c46 0xa430e831504b1 0x18c409886350b46 0x18b20e5c01706de) (w 0x147428c861b17d6 0x17c430b81cb007a 0x5c014861d0322 0x14b212cc36f0c62))))) (q (q (q (q (w 0x96424f8487007a 0x4c609880170c46 0x9660398bc304dd 0x21a431284a512fd) (w 0x18542f886170396 0x126c35c84990322 0x4c600b86230262 0x18542f88cf90c2d)) (q (w 0x1ae40e5c1550322 0x5c01e83158936 0xd7631281310c3e 0x187c00b83150c49) (w 0x27241fb43158262 0x3ec31a43758746 0x14cc3f486150c52 0x418a83751c56))) (q (q (w 0xa430e862306ba 0xdbc098861f002e 0x127c6ff81ca81f7 0x187c00b862501f6) (w 0xba431a40fb8262 0x18740008277185e 0x126407d84390052 0x37fc30a8617020e)) (q (w 0x4c430f80170c46 0x18d42d1824a8397 0xdbc31881cb0a96 0x4c421c80170052) (w 0x9dc61741cb81f6 0x18ec2a686350002 0x47c21c80290c3a 0x1ae430a8617020e)))) (q (q (q (w 0x188c07d81cb090e 0x3ee098861f002e 0x18aa0e5cc531531 0x22dc318424b9a7e) (w 0x355c5ce42e98b52 0x16941748634862b 0x17ec03986ca85d3 0x1b642d486d086bb)) (q (w 0xba6174862a86df 0xa42978211067d 0x2ada1d5c54b0622 0x15541d58a3303d2) (w 0x1d742d487548757 0x9ae0f4826a87bb 0x22dc68085a9145d 0x4543ad43ed97b6))) (q (q (w 0xacc30644a582a6 0xace03e80710e7a 0x14b2233c5a908cd 0x4b43fa8535116e) (w 0x126c23387670ade 0x12e623387670ade 0x1dfa04bc115012d 0x152c4f044b98972)) (q (w 0xacc50344c98aaa 0x5540c4864f0ce6 0x168c3c183ab0de2 0x4b423387670972) (w 0xacc06d84a489a3 0xeac37880290dae 0x1d9c25c85a30f06 0x18bc339812d08ce)))))))) (q (q (q (q (q (q (w 0x126c01c89988567 0x1e0c26882b3094e 0x1d9c25c85210b46 0x89c096872708ce) (w 0x1bac2d28d348073 0x7c4113812d07da 0x1b8c35842b38072 0xe40f8849f0936)) (q (w 0x4b21f6c12d13ca 0x14b409644a58fa6 0x12e420d84888973 0xc2c5eb8bd900ea) (w 0x4b44cd8341016e 0x2e9a05bc7f50a6a 0x129428680b7153e 0x1f3c096899b07da))) (q (q (w 0x106e28685d8816f 0x2dc088849b0faa 0x2de09680290f9e 0x129630985a30c1d) (w 0xa436e85a30db1 0x14b424d44d1825a 0x2a2448944df825a 0x2dc26f854f1856)) (q (w 0x7ca05bc3ed025a 0xb1c1658279010e 0x165c06f82b5056e 0x70c0f886e10dda) (w 0x128403a8376810f 0x1f3c25c85fd0dca 0x4b4043861f1a12 0x7c437787f50a6a)))) (q (q (q (w 0x1f54287841a80eb 0x1d4088849b010f 0x1bcc3fa850d0182 0x2dc5e38d350b46) (w 0x7c4096802907da 0x169435240758072 0x1f4c54f80b79792 0x306096899b116e)) (q (w 0x3042c483110991 0x4b401480750566 0xeac2c4407583da 0xeac09640c1825a) (w 0x1ccc2d1872a81bf 0x19d415c82d284f3 0x18d2163c5a30c62 0x134416386790a82))) (q (q (w 0x168c3ba42c7894a 0x168c33a42cb8ee2 0x36c09843778cf2 0x37c16343ed8d16) (w 0x3040c8818f02aa 0x197a060c075025a 0x64430f85fd0a82 0x3045e382b3031e)) (q (w 0xe40f8812d0052 0xeea060c07502aa 0x7c409682b30322 0xb1e03a81550072) (w 0xeee3b285a50ef9 0x106e3ba85a50ec5 0x428688870ef9 0x4b406088b70072))))) (q (q (q (q (w 0x4c60c781308993 0x137e03a8155177d 0x5540968ca91379 0x70c28683ba89cf) (w 0x1822281c0c10a03 0xcfc26482670b4a 0x304096830b0a9e 0x9345fa8d7a8993)) (q (w 0x7742dd85c70a1e 0xadc14b84c9016e 0x165c51a8503056a 0x7bc0ce812d0662) (w 0x139c20d85210072 0x1d406082c709be 0x30403a856f03da 0x1b442d288d283bb))) (q (q (w 0x7be09680290ade 0xd9c2a784b70001 0x134c21983bb016e 0x2de0968a350a1a) (w 0x36c06a8131116e 0x7bc0ee80e10222 0xa401c80750182 0x63c30f4131825a)) (q (w 0x77406d81310566 0x1d406081ef025a 0x30201cc03903e2 0x8ca03ac0750ade) (w 0x30445b80750072 0xba40964039825a 0x306233876680eb 0xa436885a50db9)))) (q (q (q (w 0xa141154131825a 0xe409682670476 0x14343d28bd883bb 0x36c07d41ef95ee) (w 0x12943c88376849b 0xace1a0812c850b 0x162415981910509 0x77411d8039025a)) (q (w 0xa4c0058abc83bb 0x4b4014855513c2 0x155414842858a96 0x4b4014854b050a) (w 0x4b20eec1dd044e 0x7760ee8285867e 0xa4e06d80fb0d15 0xa40aa818f02a2))) (q (q (w 0xace1bb84d1025a 0xb1e3be85a30ef1 0x1f409682b30689 0xace28c849d06ee) (w 0x444174c0e1056d 0xfb415b43318862 0x4b40148597172e 0xcc21f6c37709a2)) (q (w 0xfb44fb80bd018a 0xddc15982c70386 0x4b4014859709a2 0x22ca05ec1dd04e2) (w 0xa42cb8151056e 0xa42062c227025a 0xc4414d82918a96 0xace096802903ba)))))) (q (q (q (q (w 0xc4414840bd817a 0xacc0f489128523 0x77414d80bd0432 0x4b42b78344817b) (w 0x7ba198c0bd0567 0xcc411d821904c6 0xa6c01c812d0052 0x17ba05ec0bd03ba)) (q (w 0x143c6bd41ef8b1a 0x12ec198c23300fa 0x140442743ed817a 0x169437b441b8262) (w 0x2dc08844678dd6 0xeec2c680d501c2 0x9c409680290a1a 0x2de05e81310182))) (q (q (w 0x8cc05b841b08cd 0x2f406083ed0976 0xa41488588816f 0x2f405b829b025a) (w 0xcc411740b783ba 0x4c428683bb0386 0xd1409640bd8072 0x2f615980bc8183)) (q (w 0x4c60388159140d 0x2f411d87910ce1 0x143422f850d0072 0x4b405e82670052) (w 0x70c3c8865c83bb 0x99c11d845f03ba 0xa42868039017a 0x2f411d8229025a)))) (q (q (q (w 0x152400040bd8072 0x2f625d80bc83bb 0x18f2119c0391095 0x1baa098c5fb0262) (w 0x192a133c6f30b52 0xa12138c6510b52 0x168c3bf42858466 0xe3c3ae42918f06)) (q (w 0xa4401c859509c6 0x2d6214dc0bd093a 0xb1c28c812d061e 0xace05e84d10386) (w 0x9dc2e080451399 0xb8416e85b3033e 0x13cc15986f304e6 0x165439487870536))) (q (w 0xb2c14282f50072 0x7040de819b0522 0x13440e182c70a32 0x129401c886b017a) (w 0x45817a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,1013428126544494616),(12,16949685328359529442341665865445228578),(13,1012658830855564870146263875615),(15,102816619585687),(18,123709018349721),(19,14429577351),(20,1581239),(22,1094484123408851079),(25,7416311777694326096007),(28,128651517878315),(30,133605495595214),(33,139103321858221),(34,76170960360537402072424462),(35,1925166),(37,1139534413333717165),(38,128656887890123),(48,8929278100447098306656),(50,138553498247198),(54,9298194958724136624160),(58,123155503915032),(65,842269347316768798),(66,8966198607443301163038),(67,1085491220087234720),(68,8966171580347039801491),(70,569514683359254693258908262431),(71,1135039057962737692),(72,98968060395688),(73,8634085146068741914638),(75,3357663238224448053270),(77,8265006121920630620221),(82,15704973435),(86,15101198369),(88,282270278373146871828672757766),(89,68727664984177),(90,14362820694),(91,128654873993263),(92,355825057190502431),(93,62871780292669494613074056),(94,132506855677999),(96,11812470913),(97,126458199466014),(98,356565721016758188408142290966),(99,64987511238522682488291475),(101,64383048328715367900954771),(111,16980074625),(118,123709890822174),(121,133603213631566),(122,8486515702034012422344),(125,123709487775768),(133,55011880694581165350674464),(134,117570471193471488694116358),(135,1982587),(136,14362787926),(137,122407096840658888262115334),(141,9664798854),(142,66497856892333821558685842),(143,1013426478418354370),(144,102264984453263),(146,127005874454574),(148,1080969473349779489),(149,56826413324833400894414988),(150,1572993),(151,1008892088638775327),(152,55011880825167410387869727),(158,1135020362305347662),(163,8855365002463449587776),(164,851243555451494426),(165,16241393782),(166,9298239982621621100591),(167,17594266632206),(168,17594266599438),(169,17044175241230),(181,85772108693537),(182,105563586494497),(183,85772108308513),(184,85766269313052),(185,123155772473377),(186,123158188490785),(188,1135007169910628406),(190,132499137585207),(202,819738701105192983),(204,138554639351886),(208,194621209362531),(209,1080966727188471920),(210,873792345753075846),(211,9298086856935755604000),(212,1053947878404218944),(213,14905419600110310195234),(214,873791246241448070),(215,873793445264703622),(216,873797843311214726),(220,107214464712872),(223,2089335797133173826439968242941962),(226,8855274904080005603375),(227,864791193677381665),(228,563003285842657339),(229,1035945574254248058),(230,107212853870625),(231,13893034119),(234,36876185511350615042121759),(235,8486511182489720979552),(236,1035923583082487942),(237,1035927981128999046),(238,124258908258418),(239,1035927979517992976),(240,1094498968694907027),(241,105563586428961),(242,69520097276047193354272799),(247,4665414769688213525982483294052374),(249,2170465435547780508135207559380998),(251,13892370462),(254,355810211233259546),(256,8965959893570219761815),(258,8486204891527316242454),(259,128657893843040),(260,1135033562149421086),(261,1053944579064422538),(262,113812339212352),(263,7383104141735320859482716518301739),(265,8633913922418194497550),(266,579418808948415062281202778248),(267,16174735483),(271,1080987069696835665),(273,4501415426636164587551),(274,69520835334965726346870798),(280,1135035757279961163),(281,1053939628241182734),(282,131956428775454),(283,1135033562149388407),(287,247614909629780805311978291224),(293,1008889883777048600),(294,8302003190655757836311),(300,7932460283098153869329),(302,132504104575136),(303,569507428808289400993008443424),(307,1080987068354535482),(308,4868293345967603203088656224075916),(309,1080961229026328720),(310,73451135908183874486329538),(311,355801964828868625),(312,1080987066341269532),(314,623991297203883063285142380576),(316,138554572824705),(317,102265050619931),(318,1013423726081351713),(319,118209782390931),(320,623994323983012554901987754010),(322,1053945675555135502),(325,1089994819714482206),(326,67707963330606158870315041),(327,126451823632439),(329,8301854571868054609943),(330,110513200971950),(332,114904267309126),(334,127005875183751),(335,1035930181091385402),(336,121508719665298),(338,1053947874176147489),(340,35968457975834282608156703),(342,123709823328401),(348,1080943082922696719),(349,1080990368768385136),(352,58033051563499017048899616),(354,126457864396968),(361,247715573772001294),(362,304567404733485990960005644319),(365,66497856833785376866967579),(369,680093575471693855),(370,16979517495),(371,8523323605838209605662),(372,4353823444802960932895),(373,7932807100959110078600),(375,594281947732693398967999184927),(388,7084031653450363699214),(394,58337312398977850890395672),(406,1008919572671488015),(409,72845418363038630533013646),(411,35738154827808),(424,1761475),(428,8929260082743611441248),(430,7600878292668978028559),(436,508960089576054831),(438,1013423728632266909),(439,1080987068086100022),(442,73148867519254174830805136),(443,138554572283934),(444,1085491218274820249),(445,127008022642823),(446,1035941177416278150),(447,1035945575462789254),(456,9335065932722649694272),(458,9298167922280885215325),(459,1080977167783157775),(460,121509860958346),(461,128656552321162),(462,138553498493024),(466,1135009371148263485),(467,1139534415615557660),(468,7195099482442398113937),(469,16980123835),(470,123157785567328),(471,71334740861516985543000203),(474,73449143448125039587704966),(475,43985767317518),(476,43985767284750),(478,58033051563499017048686621),(479,1094498968627798199),(480,6862837339606965542934),(481,70376663965787),(487,211686776753045521),(490,76170813101831291438325792),(491,123158188458017),(492,12550856870),(494,131956428775514),(495,954878033860771985),(496,1013428127484084338),(498,837769589873172507),(499,72543150100180579761258528),(500,1013426478418247825),(501,623994320662206793621736718368),(503,123708548259985),(505,7600923335263932358715),(508,1080987069898670224),(509,1008912432088178718),(512,8634004010904221769771),(516,8929260076152112398536),(517,117661972979858),(518,133055135768722),(519,12281921654),(524,1035883993750577169),(527,9298194941127722131495),(529,2072699),(530,8265010639266032779297),(531,4501487489178541875226),(532,316950432567998533234344591391),(533,4353868498392762753046),(538,1008912431550955553),(539,13893034107),(540,1523835),(541,123314123386405014953541657),(542,1597526),(543,8855274878243026100282),(544,37178048031371698632917006),(546,3947959048583153762335),(547,549489738181656650),(548,549489738181656602),(549,138548666654744),(550,549489187821797402),(554,837768498281513083),(557,1080949679992610849),(559,8486322008206566809616),(561,139103321718941),(562,8965964399369407094918),(564,2914833287466285522969),(566,1139532215182966941),(567,8154181542841932685448),(568,1008906376451637281),(569,8275540068722560238990303989088288),(570,138553499295900),(571,8486470643495065673878),(573,355810211233259542),(574,139101174235293),(575,508960090381475872),(576,3579078210303484485654),(577,968379483471134753),(578,481935743771074586),(579,1013431426220679362),(580,463918595744325646),(581,118209782186017),(582,1035946125889773774),(584,113811735674913),(585,576514084792041504),(586,576514084523606048),(587,8301971631925073764383),(590,1135039061318180942),(593,58034195383254618657267743),(594,1135039057157431312),(595,1139534413803233425),(596,8522958774134003687456),(597,139103321989277),(598,128648162664478),(599,15705358563),(600,92919471218838),(604,1135040161836695681),(606,72542633289584446112251921),(607,72541969292395322546577434),(616,138554572283958),(621,12885901430),(622,3357699264821437128733),(624,535987736466440234),(626,1080984870673580113),(628,8855473083357954695207),(632,37783322480813119646203927),(634,118211795427475),(635,133049497894999),(636,409875396927135769),(637,927847636849008718),(639,1013423178809221198),(642,5111761489372904341708802294669344),(644,58033051536480717282738208),(657,123708011520153),(659,133603213631635),(661,47153420190272548759887888),(665,123708078530705),(668,623994323983012571395333406780),(669,4169428079254035619857),(670,102816619503751),(671,123709823656089),(674,7416298266895443984529),(684,106114214789257),(691,15053079155181659799606),(695,132506251960449),(696,869298093518168209),(697,1035946125889749192),(704,126458267320526),(708,138554573062273),(709,68009973402059636387094657),(710,463901001544753174),(716,8966131051248525516953),(718,360331405865246737),(719,4612194960923368357905),(720,3948040130970779901969),(723,70376932302935),(726,67078128934977),(727,562985691509096480),(728,563012083009683516),(730,122406174417886809864421391),(731,132496453001231),(732,15089887040847405711394),(734,127008022667399),(735,14462783344822954147894),(738,292766964819157017),(740,475423986523432632772171399199),(741,106115489980585),(742,80273610948638),(743,837755294745616406),(744,3219811),(745,14647165200672710262850),(746,294653608033182348305372545055),(747,4169256924873861881881),(748,1035949424760176840),(749,66497856761726133561598091),(750,1035908187906162790),(751,1080990368836018329),(752,1080944184179867760),(754,702641815480746012),(755,1053922586415644778),(756,391843406298734618),(757,1135035761172635702),(763,563003285842886688),(780,684627416971264024),(787,1135035763991208032),(797,1139534414810308802),(803,128655343706179),(812,1094478076094898315),(829,4722659247085215547417),(831,819735405792378934),(832,837749804301860922),(834,864771402066083904),(835,123709018448075),(836,927821796849270862),(837,117659959230487),(838,16241393751),(840,80273610948698),(841,1008886590141939808),(844,8854941601972713947158),(846,15705071739),(848,62129655521353),(850,1135006073687965820),(852,107212048482320),(855,1917051),(857,70730093421201498525810831),(860,123709823656093),(864,118211393020039),(870,1139534415548506306),(930,684596627222290455),(932,3357663238224448061471),(937,41875550215046827903602671711924379695),(966,1080969473349263407),(967,72544183261979289003458620),(969,4353895526037841174575),(970,117655731068958),(972,8264979067335235330075),(973,436897547735801887),(974,118211795673235),(975,70376663769147),(978,463901001410535466),(979,508942495779250208),(980,100616656707630),(981,7600896253739697168406),(983,12483256427),(984,409860003831472142),(985,3579078213603831308302),(988,481917598943272974),(990,8633913991687494156302),(991,123154966519841),(992,8965991420966902775942),(993,508942495175229478),(994,118211527385238),(996,73148535495878545505796253),(997,1013416029299310728),(999,132506252337312),(1000,963850593868234838),(1001,132504104542368),(1005,16912957563),(1011,1139534414675984544),(1012,1139534415615557826),(1015,963875885588340800),(1016,117659958960158),(1017,1135024766056366199),(1019,106115422896301),(1020,4722929496051092512797),(1021,14315123807345938333762),(1022,105563585986593),(1023,6752183951195412414550),(1024,355820106770759697),(1025,1089988770453708864),(1027,139104395993282),(1032,1135039057694302232),(1033,3948067134974747598862),(1035,133605831123122),(1036,132502829457542),(1038,15704998011),(1039,995401631259631752),(1047,1008892084880662555),(1048,3210089288933306523673),(1052,138553498763357),(1053,562985691307573277),(1054,4612167954171159003215),(1055,8264988119618695200826),(1057,6494024117452704669832),(1059,1035927975893524519),(1063,481917598876090382),(1065,4169256924873861890073),(1067,4353724365610353369110),(1068,14362001441),(1071,4353895502947090292758),(1072,463901001343385614),(1074,70376932171831),(1075,4722875449006535221295),(1078,463901001410535438),(1081,138553499295945),(1083,133605092925590),(1084,118211393167510),(1085,481935193277063238),(1086,7084252354570109820987),(1089,7084387452663326171179),(1092,517963990765625399),(1095,1013428127752904864),(1096,8855306449626147848336),(1097,7121280982050149761170),(1098,409860003831472150),(1100,1085491219483205826),(1103,15101173920),(1105,8633923006042299809964),(1106,1094477526070542490),(1108,12953428128),(1110,4722929492202801815581),(1111,13893173416),(1112,4538335941879778246681),(1113,6715398548333900587023),(1115,16980517057),(1117,1094498968359362743),(1119,138550679920694),(1120,70376462540859),(1121,68727396376667),(1123,139103321694353),(1124,1080987619922919581),(1125,67078129066049),(1126,563017031214784604),(1127,62871485144761566481203340),(1128,106115489833113),(1133,355801964828901393),(1134,70376462573655),(1135,133053390217246),(1136,563003285842771994),(1139,4612235493320014774298),(1140,995362593965752346),(1141,7932775558715596824650),(1142,837755294745616398),(1143,481939042305957930),(1144,842272097908883612),(1145,8966176068551893532811),(1146,98967590600871),(1147,106114214789265),(1151,138554170097787),(1152,106115422724249),(1153,70377133752379),(1154,5903647236803349586055),(1155,16913350779),(1156,70377133752411),(1157,14430126281),(1158,4501415414540529975325),(1160,562985691509030944),(1161,9298239976027773534337),(1163,123708011675801),(1164,128655075270710),(1165,1022419930287661190),(1167,7932649441433288785943),(1168,4169450602749730758703),(1170,1035928531555958952),(1171,1080977166776877137),(1173,4612235510914348630090),(1178,7158178969948368552070),(1179,131956832010407),(1180,133603213631638),(1182,265742616665235481),(1184,1035941176207663182),(1187,8188248129),(1189,508950193568473105),(1191,54408192786748712834834463),(1194,4612194984015662809105),(1196,127008023134415),(1198,138544975421470),(1199,6641602578033477296143),(1200,292759816382890001),(1201,4612194984015662800913),(1202,72544182690003443488702478),(1205,4612167953620597465117),(1206,6752183937996037775386),(1207,139101912760514),(1211,391843406298734606),(1217,7600896307069098254368),(1219,8966153550553756844200),(1220,265729422391451670),(1221,133055337062601),(1222,14430027799),(1223,8966158069546815512711),(1225,1974318),(1227,1013416579323601041),(1231,576527830432210975),(1233,819713961355730998),(1236,3357573164031870754841),(1238,133055337103558),(1240,1013419880341569693),(1241,118210789040281),(1242,869298643206905995),(1243,7564079388915934544008),(1244,436899193714614286),(1245,127008023109782),(1247,914333540640178315),(1250,106115489833105),(1252,133055337078985),(1255,133603213631654),(1256,623994323983012571395736059946),(1257,1085491218274844829),(1259,576525630670856271),(1260,1053959972763656298),(1261,4501275802401184669725),(1262,127008022913177),(1263,1139539913106481325),(1265,1090000867967975594),(1266,139101174456480),(1270,761196308224721041),(1271,869297543829495962),(1272,9298249016216269783240),(1273,4390617853758443618327),(1274,133605092679827),(1276,1008911882129981473),(1279,8855450571410420662287),(1280,1013431425616593053),(1282,819754099772031030),(1283,265729972281516046),(1285,56221765636780341953028118),(1286,1013430876330262673),(1287,106115020095645),(1288,1094478076094660755),(1289,9335065932723253690513),(1290,7121294492848293650486),(1291,4787193422950786419182440184782988),(1293,127005807689782),(1297,7933036814230610911367),(1298,91812442529806),(1299,4501487493026295537711),(1301,127005875363990),(1305,9334921798841533825192),(1306,132504104689837),(1310,360331405596942367),(1312,8486511180284925698087),(1313,8302030243599805333661),(1314,8302030242499421012125),(1315,1013426478284030112),(1318,68727396507707),(1319,79170139185167),(1320,113259361722383),(1321,64684246648816068347559967),(1323,70377133752427),(1324,72542264476329302072614944),(1325,508942496047685664),(1327,123158188392481),(1328,4353823444802960932889),(1329,83015275634702),(1330,8486511180287073796192),(1332,117659958960218),(1334,68727396507755),(1335,68727060922448),(1336,927847080649941007),(1341,837768498281513018),(1342,98967590600794),(1343,98967590600734),(1345,106115020071065),(1348,11611144321),(1349,4612167956919938048026),(1351,121510397894802),(1354,1135030814645682332),(1355,133605092409491),(1356,8590934134),(1357,1974499),(1358,1135030815383879836),(1359,106115422920864),(1362,138553297805468),(1364,1080992561818869790),(1365,968389380820631698),(1366,6494042137350181625991),(1368,9298249016216269521063),(1369,16912441374),(1371,139101174456496),(1373,1085491220020101314),(1375,139099765014558),(1378,111612913737874),(1380,106114617516192),(1381,14161494195),(1383,1080981022584717456),(1391,139101174366381),(1392,139101174358189),(1395,869298643206905886),(1398,129204831051806),(1400,4612194984014522097681),(1402,106115422748829),(1404,8855364996965891448886),(1406,62128917184560),(1407,7121262966551994310710),(1408,69520097636370898410143791),(1409,292751019887214606),(1411,72542670462362300680831088),(1412,815239504021627016),(1413,927841582420713487),(1414,106114214731921),(1415,563012083009585200),(1417,4722803382617142591520),(1420,1035941169831927838),(1421,1135030261869674529),(1422,100617059221639),(1425,14429634643),(1427,73148498557346151113310342),(1430,869283245211238416),(1434,869287097797943326),(1436,4612194984014454841361),(1440,118209782366361),(1441,123708950913169),(1442,4612194984014454849553),(1445,10470252679),(1446,124806650757288),(1451,1013431426220564668),(1452,9298240005716869087344),(1453,1080966172666748955),(1455,9298249016216269856968),(1458,1012654900665982928595003260938),(1460,4612194984015327404061),(1465,1094478076094898346),(1466,133603213631623),(1468,842273747176317063),(1470,8855405529915917942896),(1472,70376932401207),(1473,968374535332282392),(1474,576522880012378129),(1475,1080943078694838302),(1480,8929287110393790283914),(1482,15503015966),(1483,123708011577497),(1484,1135040161434206343),(1486,810742502202212376),(1487,1053941280395296874),(1488,3357663238223441420305),(1489,846779546028318867),(1490,98967590625448),(1491,927840490828922958),(1492,8486430115490425069607),(1494,7896026202244900970510),(1495,216198623187427345),(1496,37783101309053013278023727),(1497,123155504037921),(1498,481918149437243418),(1499,517946946456313882),(1501,3948017612972643278879),(1503,211686776753012753),(1504,128655343706227),(1506,963853886832238615),(1508,1008905284121591904),(1510,1139539363686260893),(1511,16242073746),(1515,810742502202146832),(1516,1035926881885814886),(1517,1425454),(1525,4169428061659701960721),(1526,4612194984015327404091),(1530,355810761995763743),(1534,1089994267609227360),(1539,4612194960923368480800),(1540,1080949682677350433),(1545,837770148085809267),(1547,1013430876666192066),(1548,123708950970513),(1549,1013416579524960401),(1550,4612194960923368349713),(1553,1094498968627724434),(1557,12953395360),(1560,12953452577),(1561,1013426477411336337),(1562,562982392370028573),(1567,70376932302903),(1568,1035951071812313184),(1570,138551351009344),(1572,1002758937318736161087940681743),(1575,66496823744058005491163275),(1577,126458199982199),(1581,294663884419202946561789394975),(1582,16242262139),(1585,869282699550007326),(1586,128656685883470),(1587,355820107844632593),(1588,873798942822842502),(1591,4722929486155488034848),(1595,896275155826376783),(1596,1080949679992332315),(1599,1892398),(1604,355801414670401553),(1605,106114483200145),(1607,4612194978517702271008),(1608,76169927045596515364372512),(1609,8264573734020775796768),(1610,7600923351755667136544),(1613,409857804741091353),(1618,12483518599),(1619,123708548317329),(1620,85214298890262),(1626,138554572234864),(1629,959354692097482888),(1631,810742502202245148),(1632,133056343752823),(1633,1080962878159519856),(1634,12483256350),(1638,7084207325725359611937),(1640,3948040130970779901981),(1642,481935193277063182),(1644,126456051982451),(1645,6862891410292029530143),(1649,66800715464475091397607563),(1650,450657326354883521571874848799),(1653,1695790),(1654,8486470648443270660246),(1655,102266326073402),(1657,7600900817820719300686),(1658,1094492369276207272),(1661,71334740848004539675189385),(1662,1135009369000501275),(1663,932262717132292113),(1664,8855491099955487432747),(1666,138554169581598),(1670,927843781712404495),(1673,1053968764628787306),(1676,1053965470590263392),(1679,138548129783824),(1681,14428987415),(1683,123708011618461),(1687,9298212957727469461534),(1689,869297544030847121),(1693,16241868923),(1696,1035927980054863896),(1698,102266796204086),(1700,680086977596620831),(1701,3210089279036695240729),(1703,1139534414743142594),(1706,132504104444049),(1707,106114214764689),(1709,1008919579114192929),(1710,126458199466074),(1711,1135033564296872055),(1718,126456320450662),(1719,10469466139),(1723,869298643206905946),(1726,7600409871577010921494),(1729,1080990362393010288),(1731,1089997567486255182),(1732,129205099520078),(1734,623992508675596551167242788890),(1736,118210050842771),(1740,1080925489730166817),(1744,8633913976300372017275),(1746,13893058683),(1747,837749804301860987),(1749,864793391291703329),(1752,1053965470992777249),(1753,1035933474257379361),(1754,626456299680560257235109888134),(1755,62871558931738411075223692),(1759,72540862402156670342135838),(1760,8855491059272215289915),(1764,76171182126824894981734459),(1769,414381199000559647),(1772,1035933479626268736),(1778,1053968768856678506),(1779,126456051982426),(1782,927847086018904097),(1785,6419876808651683659807),(1787,878307482668359705),(1789,950328246959071261),(1790,8891740514528763576351),(1791,123709018349725),(1792,123158187950113),(1798,4169401060405050335257),(1802,17594266632214),(1803,1080990366620901488),(1804,7932820613957418115208),(1805,83015275634714),(1807,950310105017442335),(1811,475412500584538248063121621023),(1813,123708548587665),(1815,869298093920854161),(1816,9298023790048297885727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577123 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3418588f71225 0x67e2c4812d0322 0xd120dec5a30eb9 0x4b402281910466) (w 0xe411780bd0b12 0x7062a58000808b 0x2f22119c2dd04ee 0x99a139ccc30b52)) (q (w 0xa42ca836f0466 0xc4417a80bd0072 0x8ce0968285008a 0x28145cf881317b1) (w 0x924274429194f6 0xa4117822b08be 0x64405e8039025a 0xa414881e9068a))) (q (q (w 0x11418f83230622 0x8ce119812d050a 0x1c00689db0b99 0x133c53d8cbf0022) (w 0xbd401c85950466 0xc7c19183250622 0x1160968285008a 0x8ce09681e9067d)) (q (w 0xa161bb86650fcd 0x1c425286010fcd 0xcec1308a51050a 0xa160968045017a) (w 0xa46252807106ed 0x1c433887a50cb9 0xa6e09680290492 0x17f406d82770189)))) (q (q (q (w 0x17d422f85f10bf6 0x152c18880010536 0x64452885190522 0xd145cb815513fe) (w 0x4b40148233050a 0xe602280bd0072 0xa442aa895f17ad 0x11405e812d0322)) (q (w 0x1f9c5d340c58072 0x15540dc8a7f00fa 0x6e60628039008a 0x244c119c2a30681) (w 0xe405e812d0372 0x96c1a24039818a 0x4b41488191018b 0x6e456f812c8373))) (q (q (w 0x10c05e80450072 0x11405e80390372 0x18242d482b88073 0x9ca021c23500e2) (w 0x6e6096825b04c2 0x38540828107107d 0x61403a827101b6 0xdbc1a181550316)) (q (w 0xada142c12d0052 0x2c3413b807501b6 0xc44139807584ce 0x152c00082850646) (w 0x165c19685191482 0x8d4014836f016e 0x155402280430372 0x2f401c812d0b12))))) (q (q (q (q (w 0xc4403a8cc2816f 0xa41b785970646 0xcfc11a8589025a 0x1464274854b0002) (w 0x6e405b85a90e7e 0x11411a807d0086 0xe42c485550052 0x1de201cc12d017a)) (q (w 0x126a021c7650b52 0x1160c8849f1426 0x1d639585a90e3d 0x2de37985a30ded) (w 0x70c21e859714c1 0x144c000872304ee 0xe437188930a92 0x1b24009835506ae))) (q (q (w 0x15ca05ec12d0052 0x9e20dcc35506b6 0x4b405e850b0756 0x1d8205ec6230072) (w 0x222426841bd837a 0xa16289875284f3 0xd142a7891304c2 0x428a849d1512)) (q (w 0xe4096841d04f2 0x17620dec1bd091e 0x126c24f8515070e 0x67c14242798a26) (w 0x145424e83410072 0x9e408881bd016e 0x123c01c812d0052 0x345d28b90833f)))) (q (q (q (w 0xe42a58c2b113e 0x67c05e80451122 0x2d5a05ec12d044e 0x4b405e849b0b22) (w 0x4b4454819f093e 0xe205ec0390a16 0x1a2c5df419f8a16 0xa407d85f10c2e)) (q (w 0x2f4096819102aa 0x9e62898038837b 0xa1614882d306ed 0x4b401481c51601) (w 0xe428a8580838b 0xe0c4d6429184f2 0xa442a985150812 0x9e414280390a96))) (q (q (w 0x5540c8856f037a 0xcfa148c12d017a 0x4b42c984fd04d6 0x42a135c039044e) (w 0xa44088826b089e 0x624014854b0002 0x6f414280df038a 0x6440aa856f04f2)) (q (w 0x7ba085c12d017a 0xa142a5800104ee 0x1a2c0888155038a 0x37c0c4812d0052) (w 0x15bc0de8279050a 0x2f40aa812d0322 0x152c204848c838b 0x163c0e28499070e)))))) (q (q (q (q (q (w 0xe428a810b0aa6 0x15bc0de8279050a 0x2f40aa812d0322 0x37c50386c28217) (w 0x134431e865d1166 0x55411380290216 0x15bc09681890322 0x98c5cb40bd817a)) (q (w 0x7415080fc81bf 0x27c1c4803b000a 0x148c24d849f103e 0x2f40c78917068a) (w 0x2434138403b825a 0x99c17a832504ee 0xf742ca8ab7067e 0xec0cf836f0b12))) (q (q (w 0x152c000812d0052 0x2f601d819f0b12 0x42e2aa81e904e5 0x67c2c4803909fa) (w 0x42c2c441bd8076 0x242a085c03b033e 0xe7c0058365179e 0x164c2a989e30732)) (q (w 0x152c08583230422 0x4b428a80bd037a 0xec01c858900ea 0x165c1744075833e) (w 0x4440e1823504ee 0xeac133854b0002 0x67c1b7858900ea 0x1d609680290076)))) (q (q (q (w 0xe403a85130085 0x264c01cc03b033e 0x10e1268bc48077 0x48c084816b1c29) (w 0x2f6c48b804304ae 0x32fa03ac12d0072 0x2f6c2e585550956 0x93c03a812d0072)) (q (w 0x1d6096803917b6 0x172c01485551409 0x4b401c8bdb049e 0x1554139407580ea) (w 0xe45ed824f0b96 0xcfc09688b700ea 0x24f453d4075825a 0x28cc5ce8a05197e))) (q (q (w 0xa42aa8bcd15c2 0xe45ed89170b96 0x22dc03a83dd025a 0x2b845ed4075825a) (w 0x2afa05ec12d0072 0xe45ed80750b96 0x1b3a03ac0bd025a 0x145c03a40bd9416)) (q (w 0xfda03ac03917b6 0x52403a410b913e 0x1d419280011ade 0xdba091c54b025a) (w 0x5260968029116e 0x154c60b835d029d 0x55436480450b1e 0x94c1a2865d020e))))) (q (q (q (q (w 0xc8c502803917b6 0x48c31e8149063e 0x4b403a83250052 0x52601c8c7e8247) (w 0x17f40aa826f19dd 0x63c32f80430322 0xe45ed8253068a 0x99c18f832314f6)) (q (w 0xa409186c3116e 0x1d609680750622 0xe45ed851106ee 0x1474644849c8247) (w 0x10c408803917b6 0x12942688123031e 0x162409680c10322 0x162a060c0750076))) (q (q (w 0x162205bc0b7135a 0x1d412789131a4e 0x4b406082530076 0x244a0cfc03917b6) (w 0xec03a824f0a9e 0x2f6c09680c104a6 0x262404741bd8072 0x16240218811033e)) (q (w 0x1d401d84d10246 0xa448b8341016e 0xd840de80750b12 0x30412984d70706) (w 0x52401c8bdb025a 0x12e4250408f8076 0x6f4162808f0676 0x162406082530292)))) (q (q (q (w 0x4b401c8bdb0076 0xee54c803980ea 0x1b1203aca970001 0x14d45db88030916) (w 0x1c3c1818661020e 0x5b40f186fb094e 0x30ca047c64102ea 0x78c37d81550a9a)) (q (w 0xf415640b782ea 0x2dc00040c19832 0xe4481408f811e 0x129c387808f0247) (w 0x5d40b681e30df6 0x12842a683e8811f 0x4b60aa80850cca 0x78c096815b02e1))) (q (q (w 0xfc4056412d82ea 0x2da0a4c1e302ea 0x1ff205bc149025a 0x4b62538e311212) (w 0x78c0b680b70df6 0x24220a4c03902ea 0x190c09641718072 0x5b405b814902b6)) (q (w 0x4b601c817503c6 0x19942538ab31531 0x5d40f1816d016e 0x18d205bc12d0072) (w 0x1cf2096c62f0ad6 0x72a0a4c7430ad6 0xe4432419f8072 0x23e04786de837b))))))) (q (q (q (q (q (q (w 0x17d432f81770979 0x71630b86610cf2 0x17c20e5c0390a51 0x185a0f7c5f502c2) (w 0x5de0f7817702ca 0x1d0a0f7c0391701 0x10f461942358ada 0x9360c8841d0aae)) (q (w 0x98e332807d0e25 0x2133c54f0001 0x1f04000426b8aa2 0x9ce01c833884e3) (w 0x125213bc5350819 0x100c00042798072 0xa462038000850b 0x161a14dc5470001))) (q (q (w 0xe429242a18072 0xae601c84928567 0x2144c2890001 0xe419a42c58a9a) (w 0xb2e45d8000858f 0x26b2169c8f30001 0xe44cf42dd8a6a 0xba601c87f885c3)) (q (w 0x2186c03913ad 0xe4456431f902e 0xcc629a89c88647 0x219ac9f50001) (w 0xe44604339930e 0xdbe01c8b128677 0x19ea1bbc5351315 0x14d44f8439f8072)))) (q (q (q (w 0xf7629a8ab08777 0x23721f6ca110001 0x2dd400044038072 0x10365b98000880f) (w 0x2e6220dc9cf0001 0x14d44f1445f8a6a 0x124e611800088cf 0x330224ac0390f3d)) (q (w 0x14d46c3449d8a6a 0x12ae01c8b84894b 0x225bc53517f9 0x14d459344b99272) (w 0x12f629a88de8977 0x2264c5990001 0x263c000403d807a 0x137e32c800089a3))) (q (q (w 0x2271c53516bd 0x33d400044e7914a 0x102629a840889d3 0x2279c5351a75) (w 0xe42d342018402 0xf0e01c83c28a03 0xd62281c03914ad 0x13da1acc5350072)) (q (w 0x10a227bc5350072 0x3cc00044298072 0x43e29a810e81e7 0x2283c535179d) (w 0x119400043b5876a 0xe429a806088cb 0x148e29a8c5c80c3 0x2292c5270001))))) (q (q (q (q (w 0x214000402d805a 0x11ce01c8472810b 0x149e01c85350d19 0x822145c5350515) (w 0xe40eb42098072 0x14a601c8a6483af 0x2044c0890001 0xe463741e183c2)) (q (w 0x14be01c8c3e8a5b 0x219a298c8770001 0xefc00045418072 0xe429a814a877f) (w 0x52e29a87c88073 0xdd2136c26d0001 0x30400043758a6a 0x605b80008183))) (q (q (w 0xea05bc9dd0bbd 0x24d417845358ab6 0x336401d454387da 0x152629785dc8a8f) (w 0x95612a82510019 0x92a2a5c18f0085 0x156c24a417b82f6 0x15360f684668497)) (q (w 0x1b122a7c4a70bf5 0x19722a8c1690682 0x55c32e455782c6 0x153c36845698c7a) (w 0x1974364815d02b2 0x1b440b3865c8a9f 0x1b1419285508ad7 0x1b440aa865d08e2)))) (q (q (q (w 0x18f22b7c6c9094e 0x18722a7c56f0a9e 0x1b422b4c54f0ad2 0x15a432e8163118e) (w 0x71a2a7c54f0c3a 0x11f62a7815508fa 0x11f431e81590cb9 0xea23ec54f0bf6)) (q (w 0xab42fd454f917e 0x5740ac861d0da2 0x15a631e865d02ae 0x11d62b4847d08e9) (w 0x17ec364841707d1 0x11d42b4849f02b2 0x56632e863d02aa 0x2bfa237c46f0941))) (q (q (w 0x56423886c51506 0x15a623886c488eb 0x11d22b7c0cd15fe 0x55405180a908de) (w 0xcf42b440a982b2 0x4ce0ac81550266 0x55423883450d89 0x32ec1f4409d813a)) (q (w 0x5640aa86c9013a 0x11d60aa8102813b 0x27405089970ade 0x5640aa86c90152) (w 0xcf45868a14813b 0x27404c84710d8a 0x1b240aa8159132e 0x1b144cb84708133)))))) (q (q (q (q (q (w 0x2760ac86c915fe 0x554055846f0265 0x26623a809902b2 0x2640ac80cd0139) (w 0x1b2460d409988ea 0xcaa04ec15902aa 0x28542b440a98432 0x56436489968267)) (q (w 0xd409981588657 0x197204cc32b0132 0x2640aa86d10aa2 0x126c36840998656) (w 0x17ec0aa865d02ce 0x2640e341338132 0xfdc1c487ca8657 0xe8c04c832b07f2))) (q (q (w 0xe2408143f98266 0x5541fc837907ea 0xe8c364809902b2 0x1f3c2b543f58266) (w 0x21cc1fe43f982aa 0x17ec1fc83a308fa 0x56436483f51486 0x15aa099c1330132)) (q (w 0x17ec1958133004a 0x4dc46840258132 0x71c01281550936 0x56432e81670da2) (w 0x1972012c0990bf6 0x187404e85fb02be 0x155c3684099804a 0x266012861d0132)))) (q (q (q (w 0x1ae204ec6c90a65 0xe2099c189148a 0x104c60b415999b2 0x1b2a0e3c6c912b2) (w 0x17ec1e381c704b2 0x44404e814b0932 0x26436480390aba 0x9ba0e3c1590cba)) (q (w 0x307432e432b8d16 0xe8e36c809d0bf6 0xe8c36e846b0d99 0x1b0c36481330d8a) (w 0xd743d886ce8747 0x1b0c32e80990746 0xde45d643a3813a 0xd741d180990d92))) (q (q (w 0x2aea1fac65d013a 0xfd41fcc03d058a 0x143c1d181c70d92 0xb0401d43a38746) (w 0x2404522803d0222 0xe8c16881c70132 0x11ac36e856d0d92 0x2eb21d1c6cf0936)) (q (w 0x1b24522835d007a 0x126c0e3865d0132 0xcaa1d1c3a3013a 0x26436486cb07f2) (w 0x60c04e85fb0cba 0xfd628781c70746 0xfe636482c5182d 0x26345df43fd838e))))) (q (q (q (q (w 0x280428c8c5306e2 0x264364803b07fa 0x1a9c04e85fb0cba 0x11ac45f43fd8a3a) (w 0xfe60e383fd07f2 0xf4432e809904b1 0xfd436c83f90d96 0x1b2c195809d0bf6)) (q (w 0x17ec1d1818307f2 0x27632e8099013a 0xea195c18515e9 0xa9401d43a38872) (w 0xfd66d3803a854b 0x3c0098ccd0e3d 0xe40e043f98012 0x35bc5db43fd85ca))) (q (q (w 0x11c640e803a88df 0x297a23acdb30ec9 0x5742f24435886a 0x59c00a45518d26) (w 0x38ac0b545578d26 0x188a2b4c16d025e 0x15a41d387e902ae 0x157c01c4569825e)) (q (w 0x15be014847d0ad7 0x15a4235c46b07ae 0x160e467842e8ad3 0x5541458ca702d5) (w 0x19b2145c46b0ad2 0x11ac145858582de 0x15bc0f1428b8ad2 0x56c2b7839088d7)))) (q (q (q (w 0x3b414583ef074e 0xa2e235828b07de 0x157c0ae84b70075 0x5544f2802908fa) (w 0xe9e2ba81ee8723 0xa423e83910c7e 0xea1c8c15513ca 0x27941c8846b897a)) (q (w 0x5d4014847d0abe 0x336223ec1550516 0x3e225bc03b0a32 0x21f438740318062) (w 0x3bc58e40f9874a 0x12f6187834281df 0xea2b4c51b0bb1 0x3334349456f8186))) (q (q (w 0x161e52f80810aeb 0x102a2c4c4370075 0x163e05f858b8826 0xec24c850f0109) (w 0x14d41aa811f086e 0x104c21b85190ce2 0x7de2ad81f68b23 0x19b433084370b59)) (q (w 0x164414281f70052 0x70433c41f78b1e 0x14745ed8593980e 0x143c33a80290cc2) (w 0x16413b84e70cbe 0xa42c883d700b6 0x1b042e681f701d6 0x71202cc58f017e)))))))) (q (q (q (q (q (q (q (w 0x71601480f30382 0x19c40e2855b09b5 0x143c07584370a32 0x7161d8858f0052) (w 0x136e04083df0789 0x17340fb8059038a 0xd542c786c1085a 0x104c1ef4059817e)) (q (w 0x18620e2c355078a 0x1bc04086851606 0xa405f80d5038a 0x297a0e2c0eb0d82) (w 0x3540a88155148e 0x1640e2802906aa 0x4ec0f141f780de 0x144024815102aa))) (q (q (w 0x1640e2802901aa 0x7dc208841500de 0x1a140bb81508093 0x2fc06a806f0092) (w 0x71407586c10052 0xf64565404980b2 0x14641c38937057a 0x126024850f078a)) (q (w 0x554028c49f07ad 0xd9414d829480b3 0x14741aa8507050a 0x31a402480bf0726) (w 0x162c05f83550d82 0x5fc6274049817e 0xd8428c837e838b 0x10b405f802b0816)))) (q (q (q (w 0x341401d402b8092 0x3e41d286de8093 0x7de483803a81f3 0xf0214ac7db0075) (w 0x155c2e6437f81aa 0x197c0b1861e874b 0x102e29786708783 0x1abc01584158cba)) (q (w 0xea2c5c5190a2a 0x146466c85918d5e 0x77a2cac02b0a2a 0x165e01d851919fe) (w 0x2f6c01d8bbf03bd 0xa6c4df45998a3a 0x165c1aa84db00b6 0x162c28a86af01aa))) (q (q (w 0x163c2168595050a 0x22546f3405b8056 0x162c02d8519053e 0x14542c880d50056) (w 0x165e28a859080b7 0xe4c0278db706c9 0x5ca027c08109b6 0xe4e0aa8a5f15ea)) (q (w 0xa7a027c3df009d 0x168e28c84db851e 0x26402783930b2e 0xc078805b02aa) (w 0x10b401580bf06aa 0x16e2c78595050a 0x16642ab80e91765 0x1abc01580bf01aa))))) (q (q (q (q (w 0x16c28c858b0a2a 0x49c5a543938b1e 0x2f414d82f305da 0xbca05ec03b0ac6) (w 0x22543778ca90536 0xe6c4db80bd0eb2 0x8c511851d042a 0x1abc01580d5003a)) (q (w 0x16c28c858b0a2a 0xa141aa839307be 0x19fa00ec58f0b2a 0xac05f801d0a92) (w 0x16c28c85150d5e 0x29c0f388ae803b 0xe6c1af83a1136e 0x145402d842d078a))) (q (q (w 0xa141aa839307be 0x740aa858f0b2a 0x4144f78680817b 0x1544430815303e2) (w 0x1acc2c385e70bba 0x2f6c05e806f0046 0x145405f835501aa 0x163c02d85190b16)) (q (w 0x1474015801d0132 0xf14343839a803b 0x47c25b828480b7 0x16e1aa86af00b6) (w 0x8c0788b430115 0xac05f851d00b6 0x145400e858f085a 0x127c208811e8047)))) (q (q (q (w 0x16e1aa818f0a7e 0x6cc13d832f1145 0xa6c07684d71c2a 0x9dc26482670382) (w 0x143c0aa81830822 0x146424f84990a2a 0xc078805b01aa 0x7405f802b0046)) (q (w 0x47c28382848047 0x742c783550046 0x177200ec51d017e 0x8e28c867f0ac6) (w 0x37940ef8955046d 0x1b0a015cc411c2e 0x1b0a045c6cf092a 0x26436886cf0902))) (q (q (w 0x6042ac40bd8cba 0x2fe014800301e2 0x2342093c2770079 0xc07880bf136a) (w 0x3c40c081030052 0x22a205fc0290006 0x338c09f41e78302 0x7a4006406780ce)) (q (w 0x3340c0833d03ce 0xa400180f1017e 0x133c26d803a83cf 0xa424d87db017a) (w 0x26d4192818101aa 0x4dc00180f1061e 0x2f60f38029017e 0x2fe0748351035d)))))) (q (q (q (q (q (w 0x14a209bc17d0075 0x5f610380290a36 0x6be1fd8257067d 0x19e20f3c3fb067d) (w 0x93c5a28a7f0aaa 0x19d433981e70476 0xfec2e585110a2e 0x147433381af0bea)) (q (w 0x20c3df41af8cbe 0x79e5bc83d88107 0x15dc38c41b7836e 0xd2c5138bda842b) (w 0x1b8426c8647069e 0x256400e89ba867b 0xd2405c8662867f 0xd2c111435f8696))) (q (q (w 0xd2405c4223869a 0x24aa1c9c7110696 0x88a1a6c34d0696 0x1e4a111c6630af6) (w 0x1c842b1834f0692 0x85610a8724869f 0xd7c3888519069d 0xa9c2d1434f8d5a)) (q (w 0x85428b834e86bf 0xd3439842158076 0x158c28d8720869b 0x126210ac34f042a) (w 0xd2401e82998532 0xcf439243498696 0x85420786c6867b 0x158410a86c7042e)))) (q (q (q (w 0xd2e38a850d0e42 0x85e10a82170d8d 0x1c7438c81c10699 0x1444285833c869b) (w 0xc7c01e8aba867b 0x142c07984af0762 0x85c1a6833d0512 0x1b1c1a3850d0696)) (q (w 0xec41a44217842a 0x114c0e08730867b 0x1c741e6817b0572 0xa437c8b41067a) (w 0xa2410b87290e32 0x5ee10a86c701e6 0xefc25784c70835 0x5ee10a86c702f6))) (q (q (w 0xaf40dd8bf50cc5 0x1ab412380f30512 0xa437c817b0a2e 0x85c39482150d8e) (w 0x85628d86ac82f7 0x1c640bd82230dc1 0x5ea10bc10f02f7 0x5ee39082170a6a)) (q (w 0x85433183930a32 0x14f45d2417b82f6 0x144c34e4215836e 0x5ec06b8b64842f) (w 0xaf61f484988447 0x386a19ec53d000d 0x107430c87ff02c2 0x173434284931682))))) (q (q (q (q (w 0x46408b81051236 0xc5c19e82890052 0x2ab219ec40d0626 0x2de40d2425184a2) (w 0x11a21a3c20303f6 0x1014065434982c2 0x17fc0af86608197 0x188a0bbc1770c42)) (q (w 0x241a1a5c6651bee 0x312470a434d8a26 0x32d21a7c17b02a2 0x1c2a1c9c10f0382) (w 0xc4617a83110b8a 0x2f6c3b4816314b1 0x18c4395851b0a66 0x326c30786510cea))) (q (q (w 0x18c426886d91912 0x3a428c873f0cea 0xdee1bd875d01aa 0xe6e064818301f9) (w 0xe8633a839712ed 0x2221e2cd830075 0x32d401d43fb8a2a 0x45c1f68311081f)) (q (w 0x125437943118cea 0xf82188c75d0622 0xfb62b2874f06da 0x1d3c20dc0e500e9) (w 0x4a457a8b5a885b 0x1cfc039815102a6 0x183c33a80e106da 0xfb41888631085a)))) (q (q (q (w 0x129c20744938026 0xfb418886310926 0x4c1b643118026 0x306c400860e87db) (w 0xfb439f852516b6 0xa438586750026 0x1712188c3110db2 0x385c01d43ed85ea)) (q (w 0x3741fd874e8927 0x1d745d08e150e7e 0x1bcc30786310cea 0x60c0aa867516b6) (w 0x2f6a06ec311030e 0x68c07981ed18ce 0x1c2c06e811709ce 0xc440c3860f0312))) (q (q (w 0x45c1f6854281bb 0x25845ed8013000a 0x183c0c4870b0c62 0x37436c8043030e) (w 0x10e33a83110306 0x1b6402189a90de5 0x5540c1863101ba 0x10e33a875d0622)) (q (w 0x43c33a8b5b12d9 0x1c2c37982fd0086 0x60c1b640dd8052 0xc465d0873e830f) (w 0x19d45ad8e1b01b9 0xfb6293804281bb 0xfb43a78b7d057d 0x37600580dd050e))))))) (q (q (q (q (q (q (w 0x4c00281171b69 0x12fc33a40058016 0xf1433a8b5b0a36 0x1e1c0028043021e) (w 0x16009853301ba 0x18c40948013132d 0x1c2c33a800502c2 0x15ac36c40058052)) (q (w 0x1d72002c043000a 0x1d72021c55f0786 0x19d40028c7911d2 0x2df421883ff021e) (w 0x1b64293874f0016 0x1e7415e80dd8086 0x1d3c02186d90026 0x37424d42878a4e))) (q (q (w 0x1b6401480050326 0x1cfa1e1c2870086 0x13d406e8c1711b6 0x1d3c143860f0786) (w 0xa4385845b0a4e 0x31e400980430db2 0xc42021c675000a 0x1bcc1e78bdb0a3a)) (q (w 0x1463c875d0a4a 0x1b6206ec0430cea 0x129c30780dd09ba 0x19d4328875d0026) (w 0x140218001085a 0x7043c340dd881e 0x1d7400080dd077a 0x10c21680050ca2)))) (q (q (q (w 0xfa408f83f681bb 0x127c44f8387058a 0x4c06e811f831e 0x83c47740dd8086) (w 0x35403a420f871e 0x1d7427c8e150e9e 0x10c33a8c790ca2 0x3740028c090c62)) (q (w 0x10e1c9803a800b 0x7ca03ac291018d 0x5ec2e940c782f6 0x7ce0bd87fa81bb) (w 0x6fa089c17b0225 0x5ec2da41bf82f6 0x4360bd810c850f 0x10ea058c17b0161))) (q (q (w 0x5ec00d429182f6 0x8fe0bd823e8037 0x1a620bdc17b08e5 0xcf4273431181aa) (w 0x5846a482be867b 0x68c144870b17b6 0x19d439f84930052 0x130414d842e877b)) (q (w 0xf0e13384cf160e 0xf0c1f6ce170085 0xb424943c38052 0xef61c983bc805b) (w 0xec41fdc0f30925 0xa62207c393077a 0x1dfc39f803d071e 0x18c42078513067e))))) (q (q (q (q (w 0xa6621983670eba 0x227c207c18316b1 0x144c1b983650382 0x10c414284330e56) (w 0x1f1424c42998532 0x10cc01e829906fa 0xec419f83fa8533 0xa661c9829907f7)) (q (w 0xa64016c37b0059 0x1c2a14cc4330726 0xfea216c7691b32 0x24ac3c343fb8726) (w 0xe3c3b483930382 0x1cfc1be85130efe 0x10cc21883ff07f6 0x2d0221dc75d0532))) (q (q (w 0x1e1c4618e170512 0xdcc1de86310382 0xfec3b4875d0876 0x10cc01682990866) (w 0x3cc1f6402d8726 0x385a14cc5190762 0x3c21c9c0430a36 0x144c24d840f000a)) (q (w 0x1cfa002c03d0382 0xdec002842d0622 0xe4c5ed80431c2e 0x161e1802d0532) (w 0x18c433a83971605 0x140d180eb17b6 0x1c2c01680d50532 0xb4405a40058786)))) (q (q (q (w 0x10e15384da805b 0x2f2078c0291429 0x4bc2c240bd8016 0x49e0938a8e825f) (w 0xb214cc167079d 0x10c01d402d87aa 0xdee50386408623 0xe4e33983cf0c19)) (q (w 0x2d21cbc33f0169 0x127401d43bd89ee 0xf56291803a8787 0x2621f6c8ff0075) (w 0x43c29a43fb83de 0x184c3998c1a881f 0x5a400081650eda 0x10ee014870f02aa))) (q (q (w 0x5440a6807d0331 0xbd415f80d5066e 0x2f6c014870f0512 0x101c23282be829b) (w 0x139a0a6c14d0512 0xafc06a82011952 0x53633c814d0512 0x5360a6843b0cf1)) (q (w 0x187a0ccc06d0075 0x806372865f1062 0x18c2203c4f30075 0x5a40b08769132e) (w 0x19d4395845b0252 0x220c38441298e16 0xc8418e8bd682c3 0x19e40b4870e863b)))))) (q (q (q (q (q (w 0xc362b2830c8877 0x116e28d85130415 0x98c1ec81bb045d 0x2f6c22d81ed0a32) (w 0x1a42131c1a50a36 0x1a242f3843d061a 0x98c33f85190a26 0x15b42974263834a)) (q (w 0x704399430d8d22 0xed433f830d08b7 0x103c13185dd034a 0x10f2186c2630bba) (w 0x368401d84738ac2 0x98c2ee81a50a2e 0x15cc05a44b7861a 0x17741aa835b0ac2))) (q (q (w 0x82c28a83f587ea 0x98c0d2830d096e 0x15842b987d0834b 0x82e2ee835506b6) (w 0x183a0d2c0130349 0x103c39d426391b6 0xae4221814e861b 0xee21aac3cd076e)) (q (w 0x1b7a1adc965124e 0x2f6a221c701022a 0xbc08044b79926 0x131e66d865e897f) (w 0x5ba264cab30075 0x5540b18bb318c6 0xe9c04c4163891e 0x55450743a78052)))) (q (q (q (w 0x5bc5d9831502de 0x2ecc645848f02c6 0x2620b1c16f091e 0x112c01d416f8ad6) (w 0x136607d862a862b 0x15a2203c55f080d 0x55424d8c191c56 0x19940af860089b7)) (q (w 0xd04564831c89bb 0x58c26c815502be 0x2b9a18ec4db02d6 0x5ac18e83411592) (w 0x5f218ec15509b6 0xc760b1831d0a2e 0x99a1a0c3510a65 0x96c1a08bc90ad6))) (q (q (w 0xa404c8c3104c2 0x38ac076426182c6 0x34cc13d43418936 0x133c03e8cbf02a6) (w 0x93460c85d90c8a 0xc745ed8e2b0936 0x55c014809901b6 0x98409781550682)) (q (w 0xf2097c16309b2 0xa404c81578ad6 0x58c26c84dd0266 0x126c0978bb302d6) (w 0x4be0aa812f1766 0xd4424d813302ad 0x2a9424383f682af 0xa2c0e6849f113e))))) (q (q (q (q (w 0xa404c81570936 0x55424d808702aa 0xf402d888e810f 0x55409780870936) (w 0x16c2b580c080b7 0xa404c8155025e 0x2a0c64583a880b7 0x3a405e81ac810f)) (q (w 0x58e0aa88f682af 0x4ba0d6c0e91209 0x39407e41cd9202 0x2f407e424d819a) (w 0x3340d6824d0362 0x114c70f81dc835b 0x7040488b4d0d4a 0x29fc5e48a7d074e))) (q (q (w 0x21c0e681ad14f6 0x58c0aa812f00b6 0x2f22043cc3104b6 0x24665f8a7f02ba) (w 0x2420aec1550189 0x16c097815d161a 0xe9c133415d810e 0x57404384c702c7)) (q (w 0x6c61c8826a835b 0x2c6c1818bb704cd 0x192c37581070362 0x5740148099035a) (w 0x197a043c05b010e 0x2a7c0ae808702c6 0x1094043c15502ba 0x197a0aec12f00b6)))) (q (q (q (w 0x155c3324137826e 0x58e004800f0026 0xc60748031000d 0x4bc07280bd0749) (w 0x6b602d808702e6 0x3f2019c0e90065 0x6b409780fd82aa 0x4e44808ca4835b)) (q (w 0x57401883210436 0x16c043817302aa 0xc841a1812f035a 0x5cc0ae81ad0062) (w 0x16c043812f02aa 0x1c00683a48063 0x55e0ab84b0800f 0x40421980210235))) (q (q (w 0x8405e80be8043 0x58c0aa8157000e 0x4bc01880c902ba 0xc602d808702e6) (w 0x55401780270145 0x9c24f8a5e804f 0x554028803102aa 0xc402c40278062)) (q (w 0x280409a803280a3 0x297a019c0090942 0x1440748033097e 0x9e0188155004e) (w 0x554013849f02e9 0x14cc0bb40278062 0x1461eb803382da 0x55452f89b103c5))))))))) (q (q (q (q (q (q (q (q (w 0x9c1c480090062 0xf5c299816c804f 0x240188027005e 0x240188032804f) (w 0x16e074810080b3 0x166013815500b2 0xc41eb802700b5 0xeb2013c05902aa)) (q (w 0x10ec3b640599b56 0x4fc06680a880b7 0x2802043c05f038a 0xdb424d803d0662) (w 0x18fc0ad865e817b 0xbec32184a6817f 0x2fc04c846f01f2 0x40b6808f0916))) (q (q (w 0x55460d40bf8062 0x2fe05f80e986a2 0x1a12080c0e50735 0x562e6801502ca) (w 0x46e0aa856b07c1 0x26407587c50215 0x5400783790236 0x2fc0bb81e30202)) (q (w 0x2fe013803102aa 0x21ec085c5131b61 0xd9c6ad8e01078e 0x2fc1c0802706fa) (w 0xc9c006411b8062 0xa14217412f8652 0x27c58441358ad6 0x42c0ed409f84aa)))) (q (q (q (w 0x15c2268239071e 0xd407b813b020a 0x55403f809f0142 0x5d402f8d5b07ae) (w 0x20f45ca405794be 0x15c5ed407f80ca 0xb9402d807f012e 0x3804093803b0086)) (q (w 0xf5c4d980991ab6 0x3544fc80270aea 0x2fc21783ff0866 0x26409a811b0062) (w 0x2fc1eb811b1366 0x39421940578062 0x2fc1eb811b00ae 0x3ac29840578062))) (q (q (w 0xec2b1855b004a 0xfe41ef833f08ea 0x15c01883d714be 0x540078186804b) (w 0xf8c0bb81e30202 0x9c0188057004a 0x7600e842e804b 0x2b202bc87906e2)) (q (w 0xd2c019407f804a 0x11d204fc3d7012f 0x286018807f081e 0x954037886d17b5) (w 0x3dc05580a30476 0x4a2056c05f019a 0x11b4199805b119a 0x36c401a8037001a))))) (q (q (q (q (w 0x55404085150176 0xfe452f817507ae 0x106c2ba4081889e 0x9c01e82670102) (w 0xc40aa849f07ae 0x11b428784e28103 0x127c1fc817506ee 0x2fe040803102aa)) (q (w 0x386425d80eb02dd 0x20405f85d9006e 0xf5c52f8175004e 0x2060188155093e) (w 0x8740678cfb06c9 0x21c0068143158a 0x29c01a80370152 0x15d42c3805f0176))) (q (q (w 0x297c0ba83d702aa 0x48405340bb87f2 0x17c08e81c50152 0x3ac0568098817f) (w 0x48404340ad82aa 0xdf41c280ab0146 0x17c05f80ad0866 0x99c20d85750176)) (q (w 0x9c04080a10382 0xf5c23a8a5f02ea 0xc40aa8025093e 0x32407280fc8103) (w 0x21e01880e50906 0xcfc01e89dd07f5 0xa8c00640a18102 0x28c05380350432)))) (q (q (q (w 0x55409d811d0242 0x21c2ba805f004a 0x1fc52f8175004e 0x36c2056c0a10062) (w 0x1bc5ed85130f72 0x2ac051823b04aa 0x27e4012815501ee 0x21c2ba805f0102)) (q (w 0x2b40668a5f004e 0x2ee018807f02ea 0x2a411083af014d 0xd944f6812f001a) (w 0x55405d843306e6 0x20420e843d004a 0x9c043857500be 0x33c06680a114be))) (q (q (w 0xc403f8175015a 0xd9410e8a168103 0x29c01a8037001a 0x20414681210146) (w 0x28405680cd019e 0x5d452f857500be 0x55420e843d00fe 0x21c01280270062)) (q (w 0x1f6a012c031013e 0xc40aa800108c6 0x940878059004a 0xf409f40258062) (w 0x55408c851500be 0x32403a4037804a 0x9c2ba8271022e 0xfe40ba83d7004a)))))) (q (q (q (q (q (w 0x14bc23a40598062 0xc6c02d856d0a26 0x26452f8e01006e 0x5d402c811905a6) (w 0x2aa01bc0250062 0x3401a815503d2 0xf414683170626 0x2c013805d0b0e)) (q (w 0x5d402c805f0232 0xc452f83d7004a 0x1d41e38cd480eb 0x1bc01b8db11c02) (w 0x9c02e85871ab6 0x16402f81190016 0xc40ba802514be 0x33418981388017))) (q (q (w 0x1942d8805a80bb 0xa3403e82f50636 0xf7c6ad803d0456 0x9942168103019e) (w 0xd442180a30476 0x7fc0298bdb001a 0x36c41fc81ed03f2 0x297c02f805d006e)) (q (w 0xf5c0ba80590232 0x14e0aa80250062 0x28c0268cbb07bd 0xdc41b2404d806a) (w 0x19c01e80cf009e 0x3418b813f0272 0x14c0058055009a 0x46402f803700ba)))) (q (q (q (w 0xf5c012815500b2 0xc41fc8a5f02ea 0x4640fc82f08017 0x1a418b812b0aea) (w 0xf5c012802702aa 0xde0188a5f02ea 0x43c1fd80eb13d9 0x174006800b14be)) (q (w 0xc41eb81750232 0x2e01b8155004a 0x174008803505d5 0x5540058575022e) (w 0x5d41eb8025004e 0x2e01b803114be 0xd9400882830195 0x3940648545006a))) (q (q (w 0x1ac2ba8e19022e 0xfe401b800b00be 0x5541eb817514be 0x2e01280270062) (w 0x10f40aa84f51865 0x14cc251400d883a 0x107421e800d0b9a 0x3600580270062)) (q (w 0x340f181010029 0x25c00580270062 0x2a006c00b0062 0x122c0b7401581d2) (w 0x5601880150002 0x78c012c0bd093d 0x34007800b002a 0x24a005c03102aa))))) (q (q (q (q (w 0xeac483400d865a 0x123c6d88015903a 0xc62478db0804f 0xa44ec80270075) (w 0x1832013c0310016 0xf34454818b04b2 0x132c5cf873d0efe 0x27642678267067e)) (q (w 0x1b5c013855f1bca 0x1abc01d86730052 0xd600a803a8063 0xa401a851b1bc9) (w 0x14646f2803a806b 0x11ea01bc0150052 0x1cf401a8bdb004e 0xa436b80db006e))) (q (q (w 0x9e33980310c5e 0x2f6a018c5230a69 0x357401d403583ea 0x1363f8803a806f) (w 0xea027c47b008d 0x12a43b44053840e 0x1664b5863c80ab 0xea02ec0270ecd)) (q (w 0x1e643aa405f869a 0x1d63ca803a80d3 0x25b2003c011000d 0x1594536407f81aa) (w 0x1b443b4876d0ece 0x21e0de80b48103 0x11d2049c2f5066d 0x9bc2fd40978a02)))) (q (q (q (w 0x108413c409f8aca 0x27e2b286cb013e 0x2162050c2350e6d 0x35451540a9837a) (w 0x1d2463f40ab912a 0xf2422e82b8815b 0x16e4148817a8177 0x1a6a05dc0bb059a)) (q (w 0x1c2a05ec19b0f86 0x28340bb40bf949a 0x1c3a064c155030e 0x280205fc6df017e) (w 0x129c305405780ae 0x1b2a065c7650c5a 0x33636786d7084e 0x33e17e807f1129))) (q (q (w 0xd92072c2fd0391 0x140405a40e990f2 0x3f62af894681ef 0x17ec36583e511b5) (w 0xb742628c128203 0x7bc57c85550aa6 0x12da081c50d0872 0x42e39c86eb0a36)) (q (w 0x42a08bc0fd0da1 0x7bc57c41038206 0x10e408183bc8217 0x1f41aa86f28207) (w 0xda43ae411b8e92 0xda439f411b8236 0x1534115411b8236 0xedc12384fd071a))))))) (q (q (q (q (q (q (w 0x1ce43b48bc9001a 0x146c5ed811b065a 0x143408184cf0aaa 0x2ae0558df2801b) (w 0x1d0a081c3cd0de6 0x46e39f86e50952 0x1db2081c9270206 0x1bda02ac6eb00aa)) (q (w 0x486374811d8a5a 0x1d82055c0ab0eb9 0x48405580ad0952 0x15602a81030236) (w 0x1b3a055c1ef0db9 0x42c055852d01fa 0x10e40068055022e 0x10fc372400d8a1a))) (q (q (w 0x3f653489468157 0x143400681c100a9 0x1ecc1d988e080ab 0x40e08a83cd0f0e) (w 0x1d0c17e85130a71 0x249c0558103027a 0x114c2d88a1a8207 0x42e36e86d905fa)) (q (w 0x5c42d782ab0901 0x1e0c63b8432822f 0x45c44a80d50a26 0x46c3f989468237) (w 0x45c3a181170872 0x704081811d0216 0x1a8411f410b8872 0x11643cd82fd0b8a)))) (q (q (q (w 0x1d6c27782b908ba 0x1ba43ae87570a26 0x1d8407e86cf083a 0x70421c81030216) (w 0x3f602a850d001a 0x144c3b384f114d9 0x1db43b486d1112a 0x15407e86eb0eaa)) (q (w 0x36286800d0382 0x83a02ac40f0ddd 0x3742f181d50a6e 0x344c3b78bbb08a2) (w 0xec29084390ab6 0x37621c83c90796 0x10e407ec4a50075 0xe3c2db83b68207))) (q (q (w 0x40c06e84951a26 0x3762be850b00aa 0x40e02a824b0ef9 0x1ec409185b70949) (w 0x37606e80550206 0x14445ed891f0f55 0x10e428586f1071e 0x1b437b84530dca)) (q (w 0x40e21c803b0382 0x37ca085cdfd0e85 0x70408541178a2e 0x3406e810301ca) (w 0x40e207875881bb 0x33b2085c0dd001a 0x2ec31480eb09a6 0x8f42d787570d1e))))) (q (q (q (q (w 0x1f40f8822b0482 0x1d8439b851117b6 0x142c3ad86e90382 0xdc06e800d0216) (w 0xde006843901ba 0x376186811700a9 0x2c8a018c0310ddd 0x42e44a81d501aa)) (q (w 0x10e4018803b1a26 0x3406e843901fa 0x40c00684390786 0x323c37b4031801a) (w 0x40e12381ca81bb 0x2ac023811b8de6 0x91c0e08c90823b 0x145c5ed87490e7e))) (q (q (w 0x10a46af803a8243 0x472091c0b50382 0x47601880370242 0x1b9437981c101b9) (w 0x42e085878281bb 0x42c229847f1b81 0x42e06e84390382 0x1cfc3a1813d17d9)) (q (w 0x37408581c10e7a 0x10e408e80dd0246 0x3760188037001a 0x11a03fc07f1c29) (w 0x42e493875d0206 0x43608686a103e5 0x1ee03d836b06b5 0x116403d810d00fd)))) (q (q (q (w 0xbf415c84ef08ba 0x1d7437481c10ec2 0x1a3c3ab89270e6e 0x42c3ad84390eb2) (w 0x3401b803101ba 0x1bac6498046806f 0x1db203dc0370e72 0x1843aa81c1019e)) (q (w 0xdc375806900f6 0x151a01bc00d0872 0xa7c01d40698872 0xea03fc43900f7) (w 0x39411b40cf9bce 0x33c03f81c1092a 0xdc00684390062 0x36006803703ae))) (q (q (w 0x227c012841108f1 0x3542a584310936 0x92018c41d087a 0x10f401885cf0312) (w 0x2b43614025883a 0x40201bc6cf0d96 0x1b2417486dd008a 0x1b0c0e3863d0d9e)) (q (w 0x9203fc4070052 0xe8c2b280b50382 0x96014803700fe 0x181c7178d571aed) (w 0x54403988950b9e 0x1fe6be847b17b6 0x2b602e844518fd 0x2e9c0c08c8b0041)))))) (q (q (q (q (q (w 0x30d413384cf0c8a 0xabc05687430c4a 0x35428980db0562 0x860e0802500fe) (w 0x114c28680ab0571 0x1bac0e086f70dd2 0x8401d4025804a 0x10e40438439004a)) (q (w 0x15ac010c029006e 0xde014808a804b 0x10c41ff81170199 0xa436586cf021e) (w 0xdc2ae80b505c6 0x9436783e50d86 0x3462010c0290042 0x3c47174025804e))) (q (q (w 0x8628c8020804f 0x2a201bca070c79 0x8601080990016 0x95c1278435000d) (w 0x1e0aa834504a6 0x1fe005852710b1 0x82012c5790049 0x862898029103a)) (q (w 0x9401080290a8d 0x17ec17a89c4810f 0x13bc6c682990542 0x17401286dd08a6) (w 0xf9436786d117b6 0x21c0e080290db2 0x21e01280210622 0xd72045c0250075)))) (q (q (q (w 0x172c31e80270a3a 0x1b743d882f50606 0xa8401486cf010e 0x21c0be8453004a) (w 0x17436e84ef0d9e 0x156c0e080290db2 0x8401486d50116 0x9e01280210622)) (q (w 0x9c043c00b033d 0x9e01080250052 0x84188408b8a2e 0x1b3c58587b08153) (w 0x9c0458bdb0a2a 0x8ba056c0290152 0x35b2066c145108e 0xb6406680cf8b1a))) (q (q (w 0x1cda066c57b05ae 0x3342bd851503fa 0x9c0458bdb015a 0x2b46a280290042) (w 0xa404340ad8052 0x67a066c021015a 0x2f6a06ec00b0042 0x384010808b019e)) (q (w 0xa404c800b10b2 0x22e06682d7015a 0x3840a9807d1b11 0xa404c800b10b2) (w 0x33428b8bdb0116 0x1444013c027015a 0x1ec42878b0a8117 0x22c5ed80a90d9e))))) (q (q (q (q (w 0x372045c0270052 0x92045c08b0052 0x96013808b0a16 0x84012802900f5) (w 0xad414b80b0804f 0x1040e18079056e 0xa4010807a8083 0x9c28b801480f7)) (q (w 0xee41b384328117 0x145437280ab1a1a 0x1bac06a80e1016a 0xa4361808b17b6) (w 0x7407440ab804a 0x1b9200ec36506e2 0x2f6c055851508f6 0x9c00a80250116))) (q (q (w 0x322c54184548117 0xf043ed83250ae2 0x22c26381670bfa 0x142c01380250dd6) (w 0x1ea012c027002a 0x45c36540278872 0x9c01480a90d9e 0xa404384390a2a)) (q (w 0x272013c4390042 0x94014881d0622 0x11c203dc0270042 0x115c466408b804e) (w 0x379c0e0863d046e 0x33640218e171bca 0x84014881d0116 0xc42045c07b004e)))) (q (q (q (w 0x2a60138021103a 0x2ae36782ef0d95 0x22c01283f1093d 0x2b40548100815b) (w 0x21c045850f0052 0xa4013881d0042 0x2a409886c28043 0x22c014851117b6)) (q (w 0x94010819100f6 0x9608a871a8043 0x9e6d2835f0075 0x1ee01080290cba) (w 0x21e2af802108d5 0x2bb4045ccc50075 0x702054c0210052 0x257423f4087810e))) (q (q (w 0x843338675015b 0x84336808700f6 0x23fc010813680f7 0x1974054807b116e) (w 0x7ba03dc0210052 0x21c14a40a98a46 0x21c2898042810f 0x33621c83108163)) (q (w 0x22e01080430115 0x306c47b8a9509ad 0x2e1c52887bc819f 0x74c5ed40dd97b6) (w 0x3a6113851e81cb 0xce2078c22703b1 0x89c40c4101844e 0x43611389248217)))))))) (q (q (q (q (q (q (w 0x9a208bcba317b5 0x68c5ed411d844e 0x48e11384768243 0x2f6a095c93517b5) (w 0x20c5ed412f835e 0x4c61288bda8107 0x2f6a003c00717b5 0x2b245ed40ef81de)) (q (w 0x37611380dc826b 0x4de004800f0349 0x21a09cc00b10b1 0x1ee03d81390aca) (w 0x21e09c856508e1 0x84014807b0cb9 0xa419f804c80f7 0x8404580b1002a))) (q (q (w 0xd440de8716809b 0x8405880dc8117 0x1140668c7f009a 0x4d459a404580f6) (w 0x18dc60d85f51672 0x19d4339866b0646 0x19aa06ec6791552 0x3740c486370646)) (q (w 0x197c33386791552 0x114058804d0042 0x1434066404580f6 0x20740458045009b) (w 0xa4010865d0162 0x19c419d865e8043 0x1ee0b88700808b 0x118c24d847d0001)))) (q (q (q (w 0xddc4b740b182aa 0x55452280c881bb 0x1ee03d870e8193 0x197a09ac5130199) (w 0x4ee01086df001a 0xd5c1a9813709d5 0x1bec064808e826f 0x67405e408f8042)) (q (w 0x4fe27782b2817b 0x1bc20a1c4070381 0x51601d81350f5e 0xa9c0a28c7f053d) (w 0x23fc02188ca82a7 0x10e01086df026a 0xcfc3728c5b0cbd 0x10c01d85650222))) (q (q (w 0xa9c0a9814311fe 0x1bcc01086df026a 0x4e42b281448087 0x50c1f640438086) (w 0x50c05f4145826a 0x110c54540bf8042 0x198419f86fd0e02 0xa9c06680bf0fde)) (q (w 0x50c38781350e12 0x3205fc0210e06 0x54e06680bf0a32 0x199c0abc06508fd) (w 0x9e0a18153004e 0x19d40a9c33f0019 0x5142b28111004e 0x9e05f82a7019a))))) (q (q (q (q (w 0x44414781530cd9 0x1d9c3b6808114da 0x10c15380270ed2 0x9e05f81350286) (w 0x9e0138135010d 0x8409a81a90075 0x1bf42998e268103 0x198419f87011b92)) (q (w 0x50c04087ef051e 0x8437d870b0e12 0x9c0218135054e 0x184c118859c8103) (w 0xb7a05fc6790e86 0x38546df40cd855e 0x3e46b780bf019a 0x20401082ad0306))) (q (q (w 0x126c09a814311fe 0xcfc01e8499078e 0x15940888043051e 0x101c01382a7028a) (w 0x3ec16483ea819b 0xa9c2b28111019a 0x10c0a18145004e 0xb141f440818102)) (q (w 0xf424c8081019b 0xa3c0888351067e 0x101c15381450aca 0x3252013c0270086) (w 0x21c01340438042 0x14d2013c04d026a 0x18ec6a7404d8872 0xf0c040c35106ee)))) (q (q (q (w 0x5443d88744810f 0x4d6010816081f7 0x10e40a1c5470381 0x301c28c80270dba) (w 0x8404c86c30d8a 0x143c67580270db2 0x8429a8706828b 0x10e404341538872)) (q (w 0x56e19d8706810f 0xbdc17c80190f4d 0x7c434a876f066e 0x360c689855b048e) (w 0x33ac28a80270746 0x19c200cc15300aa 0x640e040558a6a 0xa1c12181aa82bb))) (q (q (w 0x5860df884f0452 0x1c0436f80af1ba5 0x842218e150042 0xa8418082ff02c2) (w 0x57438784ef08a6 0x2d40448685007e 0x4d438187010ac2 0x1c1438587070e12)) (q (w 0x10e401086df0d06 0x641d18ceb039e 0x138209ac1450a2a 0x11220b1c7c3096a) (w 0x44c143834f015e 0x4fc37b407980f2 0x1bc437982470382 0x24443c140af99d6)))))) (q (q (q (q (q (w 0x59e07582c28227 0x59c31a80d71c29 0xfc3e181610376 0xbe40f887750d46) (w 0x91c67e833705ee 0x842828c0719d6 0x9d40448ceb039e 0x91c0ae806d0226)) (q (w 0xe8c09a80af19d6 0xfe0a285150032 0x7043c382fd1769 0xfc680877f16b6) (w 0x14546758135015e 0x164c33a403f8032 0xfc32f86610113 0x146467580210032))) (q (q (w 0xef2043c087007f 0x10e404380af867e 0x15741cb8d82810f 0x232a089c4390076) (w 0xdfc2184135893a 0xeec24c841307c6 0x4d4675837709c6 0x21c01f843902a6)) (q (w 0x21e21c80af0226 0x113c02b80f90541 0x13bc03682c5182e 0x1c2c384870f0746) (w 0x70421c80210df6 0x2be28a803f010e 0x305c02b80f914b5 0x33ac01082c506a2)))) (q (q (q (w 0x21c0e084390332 0x1e1a01fc0af007e 0x1bcc6808b5b11ce 0x33ac21c80af007e) (w 0x146428a80870382 0x6419f8074807f 0x1984044803f0872 0x33ac010803f0cbe)) (q (w 0xfe27b81388033 0x146402bc0970271 0x1d600c84390042 0x3240b28c190d51) (w 0x842488075011e 0x640aa8145039e 0x1d4064827c810f 0x6404386610cca))) (q (q (w 0x197200cc50f0042 0x9c01086c5001a 0x10c02340758032 0xf3457e40878032) (w 0x19d43368667048e 0x640238087001a 0x84092815a810f 0x6418486fc8113)) (q (w 0x224538808f8042 0x843818709028e 0x64043813b00ea 0x2265e0803a80eb) (w 0x2242ad8c7f0ce1 0x21c00c8075001a 0x19d433683cd06d2 0x6403a800d0cce))))) (q (q (q (q (w 0x704284870e80eb 0x3438586fd0e06 0x21e03a80190042 0x19d433681c102ad) (w 0x1d400c80870cce 0x6420086e480eb 0x1b941f98336810f 0x1e1a044c0190042)) (q (w 0x14cc10240af9222 0x1d400c86ef0372 0x10241c0849681f3 0x12ec21983ff080a) (w 0x1bbc03a80190862 0x252c30541138eb2 0x11c3bb838f01f2 0x1cec3ac811301aa))) (q (q (w 0x1a4077804d0ce2 0xf1421c83c30032 0xf415e404d8872 0x3b41564069858a) (w 0x1cc04740ed87de 0x198437e85ff0e12 0x1bc2039c0190042 0x180a047c5fd15e2)) (q (w 0x75430640ef8b3e 0x3bc2cf85f50c0e 0x12341ff8073011e 0x70424c84e5017e) (w 0x6401e81b900d2 0x13403a80470872 0x23e21c80f700e7 0x1cfc395806904c5)))) (q (q (q (w 0x2fc15d83a2817f 0x1d4047867516b6 0x1df2047c04d0032 0x1ddc0e0802d14da) (w 0x1de43778073008e 0x14aa026c04d011e 0x29c41bd40738b3e 0x6401086df0cc2)) (q (w 0x17f41e8811a811f 0x13400c86f30dca 0x3be00c8042817f 0x79425240f7809a) (w 0x13407cc0190ab6 0x158403480b48227 0x1d400c86ef017e 0x1cea05fc0f70746))) (q (q (w 0xb42b080cb1a96 0x6404a8069016a 0x2fc0268075091e 0x182a016c3a30226) (w 0x13940e54095879e 0xe8c089803d0197 0x13401680210f1a 0x45404a411b8032)) (w 0x25605a8d5d0ac2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,105563586183201),(2,1080982120619196528),(3,123158254698529),(5,1761313),(6,8265069188804061167647),(8,98967590600851),(10,15705055355),(11,1013428126544494616),(12,1695930),(13,123615579857358102141861919),(14,968390482010407106),(15,102816619585687),(16,1581242),(17,7637771781921546748023),(18,107206343385115),(19,1523767),(20,1581239),(21,5111761502069724888002753771528240),(22,72544035552952248898420767),(24,76170628638934833752694807),(25,1013416581672402977),(26,102815948431406),(27,55011880442358691805782030),(28,966771),(29,999542),(30,121510464962674),(31,8188223521),(32,19608425387555504962285767212813959183),(33,927843782115057696),(34,126456320385054),(35,1925166),(36,138554169540638),(37,1139534413333717165),(38,1080990366888738848),(39,1058389345289101334),(40,106665514041377),(41,128657893802080),(42,126452025417758),(43,1035951072483426337),(44,450657327019011344221692411935),(45,1135030264285593633),(46,128657894416490),(47,16913326198),(48,1053968771675218016),(50,138553498247198),(51,507612241893141447603477659787),(52,8302003220351900852338),(54,9298194958724136624160),(57,3164412462684076084701357417127968),(58,131956429242400),(60,8214677974657163524731474645606415),(61,138551350968384),(63,942113),(64,1139534415212961907),(65,8264983553889412587550),(66,8855450586800764895262),(67,1053944572620955691),(68,6862891399847138951200),(69,13087227959),(70,569514683359254693258908262431),(71,837755296893231136),(72,8264952087524081369121),(73,103908211294240),(74,4665484103397062150599804000141343),(75,8486511185784228995105),(76,12214255649),(77,8265006121920630620221),(78,123707273224246),(79,4178627032052264253866388188561439),(80,138552290533454),(82,15704973435),(84,15704416311),(85,72544183180945835013095455),(86,9297667973239122690078),(87,76171181577315914944479264),(88,139103321980961),(89,68727664984177),(90,14362820694),(91,131955825238169),(92,355825057190502431),(93,170157800778005888907665418252958143086617),(94,131945757794339),(95,72544035552952246818258976),(96,8302003195060381950066),(97,126458199466014),(98,106114483224721),(99,264949393471234821048244518918),(100,8301967184957678002209),(101,8855428060557968547888),(102,1013424828143771762),(103,623994323835524226787774300305),(110,9335020889030063046771),(111,1085491218207809689),(114,100616522227758),(116,1080992568866095151),(118,123705326968862),(119,102258876735520),(120,1035920284480225327),(121,102816619053134),(122,8486515702034012422344),(123,1080990366888886304),(124,69520097352628178228871199),(125,5608202044013025681422),(126,1035941172181098574),(128,8486344547653301190703),(129,62127776210991),(133,132502359425071),(134,1035928531555909679),(135,1007731),(136,14362787926),(137,72544035516886616226660383),(139,846779545893888046),(141,594280740024584125414107250719),(142,4868293345967529362060919318872111),(143,8855450571962324295794),(144,1080966727187955758),(145,8486470640196463542319),(147,995412080043081874),(148,131954281152545),(149,7158178967747667476526),(150,1135035759159369752),(151,1008912423295762462),(152,6383339152709354840110),(153,1013423728632537245),(155,15839617219),(156,704545),(158,1135020362305347662),(159,68727060914224),(161,139103657443450),(164,1135035762783248462),(165,69823768112991732306780275),(166,1135009922716500082),(167,17594266632206),(168,17594266599438),(172,15436529779),(177,294663885489303280410780098602),(181,85772108693537),(182,105563586494497),(185,123155772473377),(187,105563317993505),(188,1135007169910628406),(202,819738701105192983),(207,126458199982202),(208,194621209362531),(211,9298086856935755604000),(213,14905419600110310195234),(219,102816619602055),(222,8187994167),(224,2072690),(229,7583957040),(231,13893034119),(239,1035927979517992976),(240,1017931725836279922),(241,105563586428961),(243,102816619528327),(251,16913350774),(254,355810211233259546),(256,62266542583543798929244207),(260,138553901629470),(261,69520835564681746829066359),(262,113812339212352),(265,8633913922418194497550),(266,842273747176349831),(267,15503745147),(271,1080987069696835665),(273,15089589791725851959306),(274,69520835334965726346870798),(281,12953493664),(283,1135033562149388407),(302,132504104575136),(303,569507428808289400993008443424),(307,1482866),(310,72846267147486191037202546),(313,35737886392352),(315,116562393710707),(317,102265050619931),(319,118209782390931),(320,623994323983012554901987754010),(324,102816619585650),(328,15052993577442018426905),(329,8301854571868054609943),(333,14161436786),(334,127005875183751),(338,1053947873840603169),(340,35968457975834282608156703),(342,123709823328401),(352,58033051563499017048899616),(354,1745010),(355,35738154893344),(357,1017928977057505394),(362,304567404733485990960005644319),(365,66497856833785376866967579),(366,118211728687219),(368,67078128787487),(371,8523323605838209605662),(394,138548666613784),(399,124259109585010),(405,106115422724241),(408,118211527385203),(410,118209782112370),(411,35738154827808),(414,842273747042017394),(415,15503909071),(419,71031550081333810429223058),(420,2914878327861612371993),(424,1761475),(428,1035951067785748576),(430,7600878292668978028559),(439,436899747497377824),(442,72543703606147162779549811),(443,118211393167475),(444,1085491218274820249),(457,8633724803119682158618),(458,9298167922280885215325),(460,121509860958346),(462,138553498493024),(463,292764215570333721),(464,72543149739887109530312736),(465,1523830),(469,16980123835),(474,56524034345510701504708722),(476,43985767284750),(479,1017931176080760946),(481,126458199490675),(482,1080990362594336880),(487,211686776753045521),(490,15704440947),(491,123158188458017),(492,12550856870),(494,9298240003516101091443),(495,954878033860771985),(499,72543150100180579761258528),(506,69520835564703737598525574),(508,123158390112289),(510,2072631),(513,7718395991),(516,8486457153039699083379),(517,126452024926238),(518,846779546565165170),(519,942183),(522,126456052006942),(524,1035883993750577169),(525,118207768846450),(527,9298194941127722131495),(529,2072699),(533,4353868498392762753046),(534,1080987068757049377),(539,13893034107),(540,1523835),(544,37178048031371698632917006),(547,549489738181656650),(549,138548666654744),(557,13087244402),(559,1135025315678052467),(562,6936818045460558168178),(563,1062978718233084019),(564,2914833287466285522969),(566,1139532215182966941),(569,13087203431),(570,1035951072483262497),(573,355810211233259542),(575,508960090381475872),(578,481935743771074586),(580,463918595744325646),(582,1035946125889773774),(585,1080990366620926064),(590,126458199466099),(594,1035941171979771982),(597,62127708954641),(598,128648162664478),(599,15705358563),(604,102816619348082),(605,69521167655616869062197363),(606,869297544232173725),(612,16912400414),(616,8523364138790316728434),(623,846779546564911218),(626,1080984870673580113),(627,842273747041992818),(628,963869287847886962),(637,927847636849008718),(639,1013423178809221198),(641,8389574763),(657,15704481907),(658,102816619323506),(660,1035951071812337760),(663,8188125239),(665,123708078530705),(669,4169428079254035619857),(672,508966136890007599),(679,138550679879734),(691,15053079155181659799606),(695,126458199490590),(704,126458267320526),(705,532377693172809480414463901836),(708,13893034102),(712,1917046),(718,360331405865246737),(720,3948040130970779901969),(727,562985691509096480),(728,563012083009683516),(734,127008022667399),(735,14462783344822954147894),(740,475423986523432632772171399199),(742,80273610948638),(744,3219811),(746,294653608033182348305372545055),(747,4169256924873861881881),(749,66497856761726133561598091),(750,1035908187906162790),(752,1080944184179867760),(756,391843406298734618),(757,1135035761172635702),(763,563003285842886688),(787,1135035763991208032),(836,927821796849270862),(837,117659959230487),(841,1008886590141939808),(846,15705071739),(855,1917051),(932,3357663238224448061471),(966,1080969473349263407),(967,72544183261979289003458620),(979,508942495779250208),(980,100616656707630),(1001,132504104542368),(1016,117659958960158),(1017,1135024766056366199),(1019,106115422896301),(1027,139104395993282),(1047,1008892084880662555),(1052,138553498763357),(1053,562985691307573277),(1065,4169256924873861890073),(1067,4353724365610353369110),(1071,4353895502947090292758),(1100,1085491219483205826),(1103,15101173920),(1112,4538335941879778246681),(1124,1080987619922919581),(1125,67078129066049),(1126,563017031214784604),(1141,7932775558715596824650),(1142,837755294745616398),(1144,842272097908883612),(1146,98967590600871),(1147,106114214789265),(1152,106115422724249),(1155,16913350779),(1160,562985691509030944),(1163,123708011675801),(1164,128655075270710),(1167,7932649441433288785943),(1168,4169450602749730758703),(1179,131956832010407),(1184,1035941176207663182),(1187,8188248129),(1189,508950193568473105),(1191,54408192786748712834834463),(1200,292759816382890001),(1201,4612194984015662800913),(1205,4612167953620597465117),(1211,391843406298734606),(1217,7600896307069098254368),(1225,1974318),(1233,819713961355730998),(1240,1013419880341569693),(1244,436899193714614286),(1256,623994323983012571395736059946),(1257,1085491218274844829),(1262,127008022913177),(1263,1139539913106481325),(1273,4390617853758443618327),(1276,1008911882129981473),(1282,819754099772031030),(1298,91812442529806),(1306,132504104689837),(1310,360331405596942367),(1319,79170139185167),(1320,113259361722383),(1321,64684246648816068347559967),(1325,508942496047685664),(1327,123158188392481),(1329,83015275634702),(1332,117659958960218),(1335,68727060922448),(1336,927847080649941007),(1343,98967590600734),(1357,1974499),(1358,1135030815383879836),(1364,1080992561818869790),(1365,968389380820631698),(1369,16912441374),(1373,1085491220020101314),(1375,139099765014558),(1383,1080981022584717456),(1398,129204831051806),(1404,8855364996965891448886),(1413,927841582420713487),(1415,563012083009585200),(1420,1035941169831927838),(1430,869283245211238416),(1440,118209782366361),(1442,4612194984014454849553),(1460,4612194984015327404061),(1473,968374535332282392),(1475,1080943078694838302),(1490,98967590625448),(1492,8486430115490425069607),(1495,216198623187427345),(1496,37783101309053013278023727),(1497,123155504037921),(1508,1008905284121591904),(1516,1035926881885814886),(1525,4169428061659701960721),(1548,123708950970513),(1549,1013416579524960401),(1561,1013426477411336337),(1568,1035951071812313184),(1570,138551351009344),(1577,126458199982199),(1581,294663884419202946561789394975),(1585,869282699550007326),(1586,128656685883470),(1599,1892398),(1607,4612194978517702271008),(1613,409857804741091353),(1626,138554572234864),(1640,3948040130970779901981),(1650,450657326354883521571874848799),(1653,1695790),(1657,7600900817820719300686),(1666,138554169581598),(1670,927843781712404495),(1673,1053968764628787306),(1679,138548129783824),(1681,14428987415),(1687,9298212957727469461534),(1696,1035927980054863896),(1698,102266796204086),(1700,680086977596620831),(1701,3210089279036695240729),(1706,132504104444049),(1709,1008919579114192929),(1719,10469466139),(1736,118210050842771),(1752,1053965470992777249),(1772,1035933479626268736),(1778,1053968768856678506),(1779,126456051982426),(1782,927847086018904097),(1789,950328246959071261),(1791,123709018349725),(1792,123158187950113),(1798,4169401060405050335257),(1802,17594266632214),(1803,1080990366620901488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577123 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2fc08d81c1015d 0x1e341d180f70226 0x254010804d005a 0x13408980bf005a) (w 0x1a4065402d8746 0x30c2ad8247007a 0x3dc01686710cea 0x13400c80750746)) (q (w 0x82c16a803a805b 0x1b8c39586650e26 0x2400780130df6 0x13400c8021005a) (w 0x232a026cc7f005b 0x8436286d91a8a 0x144c0164095804e 0x25604a803b014a))) (q (q (w 0x27432e8b0b006d 0xde00c80270d86 0x23b2047c533011d 0x2be00c865f1a1a) (w 0x296c17d81fd0c6d 0x91c04480af1ade 0x1d40268533011e 0x127c1ba849a811f)) (q (w 0xd9c1dc8982817f 0x29442ae80b505ba 0x52c46484e50032 0x277404780bf0326) (w 0x64010855d016a 0x13401b8095005a 0x21c4e8403780ea 0x91c05e82e70036)))) (q (q (q (w 0x144c2e880430342 0x10742df85670382 0xb42598019004e 0xdc02680950b36) (w 0x10e00c82008037 0x2bc039827b0725 0x3bc12380891a5e 0x640e081a7011e)) (q (w 0x13401680370a26 0x13340c189b0806f 0x294407d804280e7 0xdc03982130032) (w 0x3bc123801b016a 0x294401680750a26 0x6e00c804d011e 0x19d402687490eb9))) (q (q (w 0x6400d86f30e7e 0x70417e87328037 0x2d401d855d14b6 0x1cac63f843906a2) (w 0xb400d86fb0dc6 0x8404b401b8042 0xb621c801b0272 0x5b415684171865)) (q (w 0x8401680379836 0xd92016c01b02aa 0x127c5678387113e 0x55400c802114be) (w 0x31fc01640438036 0x10e401f404d8086 0xb2039c01b007f 0x3802016c0430a26))))) (q (q (q (q (w 0x646ad89f91762 0x16c0168db1009a 0x8409480730382 0x8402180370036) (w 0x4da016c01b02aa 0x1214537872709da 0x1ccc38d83c7089e 0x94058849f0936)) (q (w 0x55401083f90cca 0x1c4c39586e30036 0x264c00dc02d0032 0x3600c800c804b) (w 0xb0a016c03d04d9 0x10e26980378246 0xe8c2b080b501d6 0x8400686c50e0e))) (q (q (w 0xda026c01b004e 0x634060403781d6 0xec2fd855b18a6 0x1b5431e8107079e) (w 0xde421c80270d86 0xdc03640738036 0x1cc26988070746 0xde00d8025009a)) (q (w 0x36012800d01dd 0x6c1d180f90059 0x360068019004a 0xe8c2b0808d0e0d) (w 0x2d401b80250032 0x10a006c021001a 0x8f448840379706 0x195c2d782cf0176)))) (q (q (q (w 0x156c0e086790cde 0x198432f866d0746 0x19c400c86670042 0x9c32e8025006e) (w 0xb2012c01b001a 0x6c00c8025008a 0x10e4006856f001a 0xfc006c01b0a1a)) (q (w 0x274c2868096804b 0x55409c80250002 0x6c0108439001a 0x861628898801b) (w 0x3c009800907e9 0x6c286800d0032 0x3200cc2d1001b 0xc4c006401b8616))) (q (q (w 0x9e0fd800c804b 0x3201bc2030019 0xc3c006403f8232 0x136176800c808b) (w 0x32036c31b0019 0xa24006407385e6 0xd601a800c80eb 0x32043c3190019)) (q (w 0x1fdc0064089862e 0x23e165800c811b 0x3204ac1010019 0x2404006409793be) (w 0x2c6206800c815f 0x3205ac1170019 0x12e400640bb946a 0x2fe6c8800c817b)))))) (q (q (q (q (q (w 0x32065ccf30019 0x137c00640eb89a2 0x3de273800c81df 0x3207cc8f10019) (w 0x6416040fb8242 0x3ce079800c8203 0x32083c3d90019 0xed4006401f803e)) (q (w 0x456232800c8227 0x3208bc3950019 0x784006404b8096 0x46e1df800c8233) (w 0x32090c3ab0019 0xcac00641238256 0x4a625e800c824b 0x32095c019025d))) (q (q (w 0x6dc00640838106 0x4d610a800c825f 0x3209bc1e70019 0xd1c006413b867a) (w 0x51e292800c828b 0x320a5c14d0019 0x640204005800a 0x663d48106801b)) (q (w 0x4c2020c0a50075 0x11c02940e581ca 0x4c6211814280a7 0x385c4a0825f046d) (w 0x4c4675804703ee 0x20c09586608263 0x1c02382a48107 0x1e098800b18a6)))) (q (q (q (w 0x264c0038c4100a5 0x14e2368140800f 0x48a020c0470081 0x2d2091c035026a) (w 0x12ea008c011010e 0x167400f860b01ca 0xf341c78087009a 0x344c338875917b2)) (q (w 0x11c01c855b094a 0x1554008812301f6 0x4608783c30032 0x12943ac8c8f0ef9) (w 0x3ec008803b0ab6 0x264c0038ceb021e 0x20c24e82e08023 0xe6087800b1ab6))) (q (q (w 0x33ac01c801100c1 0x460038029008e 0x41417a88390501 0x48c07b80b10276) (w 0x46c047833507fe 0xec402384af0382 0x1c008899301e6 0x4600d8916800f)) (q (w 0x18f436e8307066d 0xd7200dc6c5013a 0x135a01cc14f0bd2 0x1024246404d83d6) (w 0x18624684130662 0x3d41b0838305b9 0x252c0ef406180c2 0x37946f38069071e))))) (q (q (q (q (w 0xec70b8c531282 0x33ac02386af082a 0x20e00381591326 0x2e940a3827f0785) (w 0x11c05280350246 0xf0a00cc0830032 0x104041403580c2 0x127467580608083)) (q (w 0x2a72020c0070082 0x46c5a080690326 0x70418f813b19d6 0x11c25780290082) (w 0x6600c8083000e 0x6403a8ceb0069 0x20c0038047014a 0x22401288f4800f))) (q (q (w 0x9664786d08033 0xd63f9810114d1 0x15943f8809f0da1 0xd408840418076) (w 0x1a023c03b006b 0x2fac309400798fe 0x20e36e86790efa 0x10cc1b389a30171)) (q (w 0x298c36586d7000e 0x148c01d855d0222 0x2a432e81590a32 0xcfc2018110810f) (w 0x2a436b80871616 0x5642898159000e 0x2a623d8006810f 0x19d42fa8b871689)))) (q (q (q (w 0x18f404e80248163 0x1b7436c86cf12d6 0x28f2012c6d70d96 0x2d61e6847b1a46) (w 0x41a05cca25020d 0x2d434440e583a2 0xe6423340f58d26 0x4dc013809709fa)) (q (w 0x1292013c0bf01ea 0x12ec06a803b08f6 0x1c05f80270006 0x21c289810f078a) (w 0x9e097845e8007 0x45c252847f06b1 0x7c01b80730076 0x2fc01384bb01ea))) (q (q (w 0x21c2898003021e 0x144c08783c5000e 0x41c26a89368007 0x144c0308002803f) (w 0x144c08783c28007 0x103c33840038006 0xe0018513004f 0x1c07484c3020d)) (q (w 0x2e2001c003010e 0x2afa030c24700fa 0x1434001404b8096 0x25e28583d480e7) (w 0x25c24e8d490085 0x1cc285852301fa 0xe0018087000e 0xe0018073004d))))))) (q (q (q (q (q (q (w 0x65c036803f00a5 0x162400140278b06 0xa4106403f810e 0x146400140438ab6) (w 0x1de412380b880a7 0x34413b802680db 0x2dc1b1806307b6 0xa406e85550102)) (q (w 0xc1bb8087017e 0xf740da80f0804f 0x1c43058027020e 0x1774021806d00de) (w 0x73c2ad8007017e 0x14c24e8003010e 0x9e001850f007e 0x10dc013805300a9))) (q (q (w 0xe03f80870006 0x5540b980c50121 0x96c4a78bc8804f 0x9c05781291766) (w 0x55447b81550466 0x32460c81e2807f 0x2bc5d9404382aa 0xfe01f817300a7)) (q (w 0x8cc0b988f7004d 0x318c029402782aa 0x2da2013c155004e 0x215c312405388c2) (w 0x14ec38540559752 0x18e37e87070bfe 0x1bf2036c0030381 0x1984039c6c508d2)))) (q (q (q (w 0x35405e407f8c42 0xc079800708f6 0x189416486ca8103 0x1c3d3807e810f) (w 0x246001800507ae 0x25e383856300f5 0xb240bc40b78d8a 0x2e6054844b032a)) (q (w 0xaa46208af90395 0x1412380b90076 0x2e604380070006 0x2f630b82c90cb9) (w 0x1b404880b70172 0x1fa048c3d70a26 0x2bb426440b787ae 0x24628580908173))) (q (q (w 0x251c163857f1161 0x11ec39c86250e86 0x217c33840bf800e 0x2fe00380bf0cba) (w 0x2fc04380a90179 0x244088868b18a6 0x1b400383d7016e 0x1fc00340918a26)) (q (w 0x27441d863c80ff 0x1f40a882930dba 0xa4c15a40b7800e 0x2dc3658ba91282) (w 0x24403f800700da 0x2de03680b90a26 0x2e605482930a9d 0x2742c08dfb0c79))))) (q (q (q (q (w 0x314c6a082c91bce 0x21c03680b9046e 0x244289807f016e 0x21e03f80b7017a) (w 0x5540008c1b02ed 0xc0488087016f 0x1c00f8094810f 0xc043850b0a26)) (q (w 0x1fe1eb807e803f 0x542043c01f0b21 0x2562b280919616 0x2c3a05cc1490075) (w 0x1b5c36e86d115f2 0xc002824718b6 0x2f62c8850d000e 0xc00388530009))) (q (q (w 0x1b2c312807f07ae 0xf5c00f80bd0a1a 0x251a05ec06d00fe 0x254003847b0292) (w 0x1b405e81110d16 0x1fc1eb8007003e 0x36c096803a817b 0xea05fc00708f6)) (q (w 0x11ea05fc0bf0bd6 0x379c229838f123e 0x166c6f282371882 0x2e205fc007017e) (w 0x1b405f80b99282 0x2fe05e83d7003e 0x1b2a064c68b0151 0x1a2c62980c900aa)))) (q (q (q (w 0xf5c00380bd017e 0x2484002405580fe 0x2f600180071552 0x19c403686790a1a) (w 0x199c00f80870ac6 0x15403f865d0cda 0x1fc41fe804880ff 0x7c02a865d00fe)) (q (w 0x1bf414980a880ab 0x1a03fc0550d8a 0xa4c23d40bf8692 0x1ce03980068193) (w 0x1b7404e80590d9d 0x126202cc0bf0dae 0x258401e8603019a 0x1cc02c86cb0526))) (q (q (w 0x7c001801700da 0x251a00bc055000e 0x7c03f80a918ca 0x1a2c04a80170d16) (w 0x5e00380170222 0x16638485030e1d 0x15400180b7002d 0x1260368048802f)) (q (w 0x8455485410009 0xf433c8499078e 0xc02487f10382 0x15400b8661000e) (w 0xf5c0408017803e 0xc05e80f280ab 0x194256844680e7 0x2a6c04783ff0cd6)))))) (q (q (q (q (q (w 0x19b403980a501e6 0x19d2032c0030296 0x30c2868aa91242 0x154330866d00ca) (w 0x1c043806d0296 0xc00b80f3003e 0x5c005808080ab 0xc7c0938aba80cb)) (q (w 0x1d40a38a9b011e 0x19433040738006 0x173404980ee80cb 0x91c0a380e901d6) (w 0xc03980050102 0x5c03280070016 0x202032c055003e 0x1ce00b80550066))) (q (q (w 0x52c01d81010cd5 0x3a4072804b00ff 0x12e00180a5000e 0xcc025850d0add) (w 0x7c00b8055014a 0x5e03280730cd2 0x7e36886270379 0x5a016c0030059)) (q (w 0x146400b40338a2a 0x1b1429787068097 0x5c1d880f300ab 0x12c0368c450006) (w 0x1c2eb831480cb 0x32d424940738a9e 0x185c1cf865c810f 0x314c043824700e6)))) (q (q (q (w 0x3cc0394087800e 0x1ce00180170762 0x542047c853000d 0x1b440d5845300f2) (w 0x6c16782cd060a 0x1c1238273066e 0x58a03cc6d30cfa 0x1e9c16782cd018e)) (q (w 0x1b5403c80d901ae 0x379c277808f0da6 0x1cc6f282371a82 0xc00b83b101e6) (w 0x241c20a8907000e 0x19404380050066 0xc00b83b101e6 0x5c287804b00da))) (q (q (w 0xce090801780a2 0x282025c0db0151 0xec06d80330152 0x31042298e0c80a3) (w 0x1444a082371bce 0x1428980330052 0x82400180170a16 0xcc28980170052)) (q (w 0x1446a0831480a3 0x5c28980330052 0xd0c0c281de80a3 0x18f411d8249008a) (w 0x2be42a789b90396 0x197458586d10d9e 0x144c019802900a2 0x5c2858005000e))))) (q (q (q (q (w 0x352c00340458006 0x44401d83150142 0x14600b802918a6 0x185c58c842b0cd9) (w 0x1a2c088803300a2 0x5c014804518a6 0xc40a840458a26 0x199c2558b2c8063)) (q (w 0x1b2c25585fa80a3 0x126c52880510062 0xcc014803d00d2 0x14022848f000e) (w 0xc600180170a16 0x25dc028c4ff14a1 0x4440228007009e 0x5c01480310d16))) (q (q (w 0x17d459680ce80cb 0x199c33886750a76 0x144c019800700ca 0xc40888045091e) (w 0x11600b850b0052 0x1c02280910cb9 0x5c01480310d16 0x61464d86448063)) (q (w 0x1cdc4b1860309f6 0x5c39c8743000e 0x11601880330e7a 0x1cfc022805102a1) (w 0x143400380db0096 0x323c3144045802e 0x12c064862a8097 0x11431286350c62)))) (q (q (q (w 0x143400380330052 0xcc0564045802e 0x31453f404b8cce 0x2c40c888f70466) (w 0x19e433a804b0cda 0xcc00386670ce6 0x12e00b850d0062 0x143402580450049)) (q (w 0x5c01880330052 0x114c1c788ea804b 0x36c0ca86350c56 0xa400a847b01aa) (w 0xc402e80070066 0x5c0148a53002e 0xb40744015800e 0x32400a402d800e))) (q (q (w 0x2e400b8029000e 0xc401980170052 0x355431e4015804a 0x168401d896b03be) (w 0x11601486cf0052 0x114368802d033d 0x1b2c36e86d70bd6 0x3a40198029002a)) (q (w 0xc40038017004a 0x19c4682852e802b 0xa401280150cba 0x560188033002e) (w 0x145435740258a32 0x1932016c03b002a 0x258c0ef8c9b024a 0x31042b186710eb2)))))))) (q (q (q (q (q (q (q (w 0xb411b8d411c2e 0xcc014800700ba 0x5c00a85150a1e 0x326c3ac4031804a) (w 0x35042b186710c9a 0xa40188133005a 0xc60128017002a 0x4645558dfb0d9d)) (q (w 0x27431e865d0006 0x18f2022c0170052 0x12e0148109024a 0x17dc14883d306dd) (w 0x38540a780770446 0x258c22981df0096 0xa4369867d000e 0x12c02286d08097))) (q (q (w 0x1b640168c530d9e 0x197430e86dd0dae 0x143c28a84af0062 0x9400a80170052) (w 0x23dc27440158066 0x9e01f8026804b 0x112a016c017002a 0xec1128ab302be)) (q (w 0x5ac5288dff078e 0x144c28a850b019e 0x15940908155000e 0xa400a80990272) (w 0x92018c017005a 0x17a012c233018a 0x26409c85650242 0xce00b8029002a)))) (q (q (q (w 0x1f4c12e89d301f1 0x55400b8233005a 0x4cc0b5403f802a 0xcc01f80e9004a) (w 0x55400180070062 0x5c01680150016 0x561c5804c8017 0x25da00bc3a1000d)) (q (w 0x13a012c00714e2 0x342f4402d81c2 0x8b40708003000e 0x91c0168ba90e76) (w 0x4440038017004a 0xf34220400d98a6 0x1d843a1807d0076 0x2d4050803a802f))) (q (q (w 0x316c4a04025800e 0x140038097004a 0xe7429440258006 0x1b1457c8102805b) (w 0xc002802d004a 0x153a012c209000e 0x8240128035001a 0x3628a806d0a26)) (q (w 0x6d40d9813b065d 0x39c08a810d028a 0x1c15f810701c6 0x144c00180750016) (w 0x142c006802580da 0x347c0c68c32801b 0xb1465a8247175e 0x2c036841f0006))))) (q (q (q (q (w 0x31142858513000e 0x144c02a402d80da 0x2502018c00d005a 0x14123803b0baa) (w 0x144c28a80070006 0xb403680470a16 0x2a72016c031001a 0xf3c2fd818d058a)) (q (w 0x1b3c04e863d0212 0xc003806d005a 0x2a006c00d0016 0x1322016c0030836) (w 0x940068aed00da 0x96285842c801b 0x4e404c856500f5 0x2ca018c06d001a))) (q (q (w 0x1b402d8565073a 0xc40b480990272 0x13240068025001a 0x4e404c856500da) (w 0x39c0894025801a 0xafc005800301c6 0xc03a813b006e 0x89424484188063)) (q (w 0x37b45278063078e 0x10c2898c1b093e 0xde409c8155000e 0x40058031004a) (w 0x1ce2006c003001a 0x7c2ea8111067e 0x7e3b4803b048e 0x1ea012c33f07cd)))) (q (q (q (w 0x1c3c2298025006a 0x1d0a012c7030e02 0x5e12380170baa 0x175432280530e79) (w 0x1412380171196 0x241c0038003067e 0xce01a89468063 0x3403689070062)) (q (w 0x1db404d878e8063 0x1b401288390062 0xbd42ed4031801a 0x1a244b185b10c06) (w 0x175409e80cb0e7a 0xf412380170076 0xcfc01680050b7a 0x241c00380030016))) (q (q (w 0x3403689070066 0x241c0128031003e 0x1434006800700da 0x7e6ec8058802f) (w 0x84401780670045 0x41408e80a70146 0xb40a88e1500de 0x1ac005817f000e)) (q (w 0x741ef82f513e6 0x114c4a0864d0b62 0x8dc2ea856300a6 0x37946208de70056) (w 0x1416282470076 0x7c35780070006 0x1abc036804700da 0x164200ec00d002e)))))) (q (q (q (q (q (w 0x33444a0401f801a 0x77a011c64d0a1e 0x1f42d0814f05b6 0xc003803d1282) (w 0x960448de70016 0x92015c9f302a1 0x158c5ec80230a1e 0x7c6f28c411bce)) (q (w 0x74001826709a6 0x1b4023800d002e 0x1b2a00bc00d0d5e 0xec4908035067e) (w 0x1b6403686dd09de 0x3436b89190d8a 0x1b7200ec50d000e 0x1b640368247027e))) (q (q (w 0x946724023800e 0x143c62986cf0d96 0x1b42a784d3140a 0x1b5c00e82670046) (w 0x3400b86c50da2 0x248433340178006 0xec55487f1067e 0x19d40368d050cf2)) (q (w 0x5c3368661000e 0x12200ec50d001a 0x743388563001a 0x20400bc0170cba) (w 0x1b403f8668803b 0x29403a800b1682 0x5c00e8003001a 0x36c42bb8e00802f)))) (q (q (q (w 0x159401d8017001a 0x7600b81390132 0x7405284cf00ad 0x452011c017001a) (w 0xafc083829d0032 0x4e4005856108ea 0x7403a80170002 0x29401d80230006)) (q (w 0x1aba000c00d003a 0x17240884017801a 0x63406080468033 0x2c03680170006) (w 0x2d1437e401d8002 0x642ff878d067e 0x1c3c286870b003a 0x1b400680070e12))) (q (q (w 0x63406080328033 0x2c03680170006 0xac05540238002 0x126401d80210f1a) (w 0x1c19f8a51007a 0x400b800d0006 0x5c02380190046 0x5c02a401980da)) (q (w 0xac00d40218032 0xec0ef8071048a 0x5c000801d0042 0x66003801900da) (w 0x21419f84e5161d 0x143433a803b0fe2 0x3b42fa82450006 0x19e420580070016))))) (q (q (q (q (w 0x64330865d0ce6 0x4006801700da 0x2642b2801e8003 0x3a2000c0010272) (w 0x41c073810b0986 0x1d40058007057e 0x400180f30762 0xe46824001801a)) (q (w 0x1b402080010052 0x40148111043e 0x19c429d8674801b 0x29444bb85f50cce) (w 0x8cc06280f8802f 0x40c580af11ee 0x298c07f40198016 0x106c13380d3002a))) (q (q (w 0x400582c5015e 0x5c2a740158006 0x82400a811118a6 0x1b40008029004e) (w 0x144c00ac00714a2 0x23200bc50b0032 0x130407c842f0536 0xc0578267099e)) (q (w 0x20ba00dc00b0002 0x6c088800d013e 0xa400580af0076 0x1b400b89070002) (w 0x6c3f88019043e 0x241c000803b0052 0x6400a806d002e 0x2ec26980f8801b)))) (q (q (q (w 0x3400580af04ce 0x401380030002 0x144668082801b 0x640368029000e) (w 0xc28a805d0a32 0x241c0cf8001001a 0x401485150a32 0x2bc0368839001a)) (q (w 0x32002c0010016 0x3e2002c0050a1e 0x63c1bc80df04ba 0x2c00080050022) (w 0x2c0028003023e 0xe00480018002 0x2002c00f0001 0x85c00040078026))) (q (q (w 0x2e04580008013 0x1b2401480610df5 0x19942f087130016 0x1400380010012) (w 0x2001cc7f0006 0x15b422d400588e6 0x1e000871b021e 0xc39180050076)) (q (w 0x142c34e40038002 0xea004c0010006 0xc2868723000a 0x1c8a001c0010012) (w 0x1c01d80050a32 0x10006 0x0 0x0))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h79 h92 h95 h108 h109 h119 h123 h124 h128 h136
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u60 := (R u124 Z3071 124)
  have u122 := (R (R u124 (R (R (R Z3120 u92 92) u108 108) u123 123) 124) u128 128)
  have u116 := (R (R u124 (R (R (R Z3122 u92 92) u108 108) u123 123) 124) u128 128)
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
  have u114 := (R u116 (R u98 (R u82 Z2583 82) 98) 116)
  have u52 := (R u116 Z2647 116)
  have u58 := (R u122 Z2965 122)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577123 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1064,Z2076,Z3905⟩,⟨Z330,Z1265,(R u63 Z2392 63),Z3986⟩,⟨(R (R Z616 u92 92) u108 108),Z1509,Z2799,(R Z4069 u109 109)⟩,⟨Z815,(R u98 Z1826 98),(R (R Z3198 u58 58) u190 190),Z4159⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1120 82),Z2180,Z3925⟩,⟨Z400,(R u82 Z1331 82),(R (R Z2487 u108 108) u128 128),Z4012⟩,⟨(R (R Z670 u79 79) u109 109),Z1540,Z2859,Z4091⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1187,Z2284,Z3946⟩,⟨(R u65 Z449 65),(R (R Z1391 u92 92) u123 123),(R u119 (R u116 Z2626 116) 119),Z4033⟩,⟨Z722,(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2938 u185 185),Z4111⟩,⟨Z934,(R u119 Z1996 119),Z3495,Z934⟩⟩,⟨⟨Z276,Z1225,Z2345,(R Z3966 u79 79)⟩,⟨Z531,(R (R Z1471 u31 31) u157 157),(R (R Z2722 u55 55) u181 181),Z4051⟩,⟨Z783,(R u98 Z1736 98),(R u63 Z3035 63),(R Z4132 u109 109)⟩,⟨(R u82 Z997 82),Z2045,Z3767,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1074,(R Z2111 u109 109),Z3909⟩,⟨Z345,Z1274,(R u63 Z2399 63),Z3994⟩,⟨Z622,Z1525,(R Z2805 u114 114),Z4074⟩,⟨Z819,(R u98 Z1838 98),(R (R Z3202 u58 58) u190 190),Z4166⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R Z2193 u171 171),(R Z3930 u109 109)⟩,⟨Z404,Z1350,Z2525,Z4018⟩,⟨Z701,Z1546,(R (R (R Z2884 u52 52) u55 55) u184 184),Z4095⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),(R u63 Z3272 63),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1192,(R Z2299 u173 173),(R Z3951 u109 109)⟩,⟨Z486,Z1400,(R u119 Z2639 119),Z4037⟩,⟨(R (R Z745 u31 31) u143 143),(R u34 (R u1 Z1663 1) 34),(R (R Z2964 u123 123) u125 125),Z4116⟩,⟨Z941,Z2013,Z3560,Z941⟩⟩,⟨⟨Z287,Z1230,Z2370,(R Z3970 u79 79)⟩,⟨Z547,Z1490,(R u119 Z2739 119),(R Z4055 u109 109)⟩,⟨Z787,Z1763,(R u63 Z3125 63),Z4137⟩,⟨(R u116 (R u82 Z1009 82) 116),Z2052,Z3854,(R u116 (R u82 Z1009 82) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1103 82),(R u98 Z2148 98),Z3915⟩,⟨(R Z351 u79 79),Z1283,(R Z2458 u176 176),(R Z3998 u109 109)⟩,⟨Z632,Z1530,(R u127 (R u119 Z2841 119) 127),Z4079⟩,⟨Z823,Z1875,Z3223,Z823⟩⟩,⟨⟨Z175,Z1156,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3936⟩,⟨(R u1 Z423 1),Z1361,(R u34 (R u18 Z2560 18) 34),Z4022⟩,⟨Z713,Z1606,Z2901,Z4101⟩,⟨(R u82 Z903 82),Z1958,Z3318,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1211,Z2330,Z3957⟩,⟨(R Z509 u66 66),Z1447,(R u124 (R u116 Z2690 116) 124),Z4041⟩,⟨(R (R Z749 u31 31) u143 143),(R u98 (R u65 Z1689 65) 98),(R u122 Z2998 122),Z4121⟩,⟨Z952,Z2021,Z3633,Z952⟩⟩,⟨⟨Z308,Z1235,(R Z2376 u109 109),(R Z3975 u79 79)⟩,⟨(R Z559 u79 79),(R (R Z1497 u95 95) u125 125),Z2757,Z4060⟩,⟨Z791,Z1777,(R u63 Z3135 63),Z4145⟩,⟨Z1038,Z2057,Z3895,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1113 82),(R u98 Z2161 98),Z3921⟩,⟨Z389,(R u18 Z1299 18),(R (R (R Z2482 u108 108) u111 111) u128 128),Z4008⟩,⟨Z652,Z1535,(R u127 (R u119 Z2849 119) 127),(R Z4083 u109 109)⟩,⟨(R Z828 u79 79),(R Z1900 u109 109),(R u63 Z3235 63),(R Z828 u79 79)⟩⟩,⟨⟨Z187,(R Z1176 u95 95),Z2230,Z3942⟩,⟨(R u65 Z440 65),Z1381,(R (R (R Z2616 u52 52) u55 55) u179 179),Z4028⟩,⟨Z718,(R (R Z1631 u31 31) u160 160),Z2930,Z4105⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z1983 u55 55) u167 167),Z3328,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z238 65),Z1217,Z2341,(R Z3962 u79 79)⟩,⟨Z517,Z1467,Z2700,Z4046⟩,⟨Z779,(R u34 (R Z1729 u2 2) 34),(R u122 (R Z3016 u114 114) 122),(R Z4127 u109 109)⟩,⟨Z966,Z2039,Z3665,Z966⟩⟩,⟨⟨Z317,Z1251,(R Z2380 u109 109),(R Z3980 u79 79)⟩,⟨(R Z612 u92 92),Z1502,Z2782,Z4065⟩,⟨Z795,Z1790,(R u63 Z3139 63),Z4154⟩,⟨Z1057,Z2061,Z3900,Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1069,Z2093,Z3906⟩,⟨Z332,Z1267,(R u63 Z2394 63),Z3987⟩,⟨(R (R Z617 u92 92) u108 108),Z1510,(R Z2800 u114 114),Z4070⟩,⟨Z816,(R u116 (R u98 Z1828 98) 116),(R (R Z3199 u58 58) u190 190),Z4161⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1121 82),Z2186,Z3927⟩,⟨Z401,(R u122 (R u82 Z1332 82) 122),Z2488,Z4015⟩,⟨Z671,Z1541,(R (R (R Z2880 u52 52) u55 55) u184 184),Z4092⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1942 98),(R u63 Z3266 63),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1189,Z2285,Z3948⟩,⟨(R u65 Z450 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u119 (R u116 Z2627 116) 119),Z4034⟩,⟨Z723,(R (R Z1656 u95 95) u128 128),(R u122 Z2946 122),Z4113⟩,⟨Z935,(R u119 Z2003 119),Z3496,Z935⟩⟩,⟨⟨Z277,Z1226,Z2367,(R Z3967 u79 79)⟩,⟨Z541,(R (R Z1473 u31 31) u157 157),(R (R Z2724 u55 55) u181 181),Z4052⟩,⟨Z784,(R u98 Z1739 98),(R u63 Z3036 63),Z4133⟩,⟨(R u82 Z999 82),Z2046,Z3813,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1075,(R Z2112 u109 109),Z3912⟩,⟨(R Z347 u79 79),Z1277,(R u63 Z2401 63),Z3995⟩,⟨Z628,Z1527,(R u127 (R u119 Z2834 119) 127),Z4075⟩,⟨Z820,(R u116 (R u98 Z1841 98) 116),(R u122 Z3220 122),Z820⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z2195 u171 171),Z3931⟩,⟨Z405,Z1351,(R Z2537 u114 114),Z4019⟩,⟨Z703,Z1548,(R u119 (R u116 Z2891 116) 119),Z4096⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1949 98),(R u63 Z3273 63),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1202,(R Z2300 u173 173),Z3952⟩,⟨Z489,Z1402,(R u124 (R u116 Z2678 116) 124),Z4038⟩,⟨(R Z746 u143 143),(R u34 (R u1 Z1666 1) 34),(R u124 (R u122 Z2992 122) 124),Z4118⟩,⟨Z948,Z2016,Z3602,Z948⟩⟩,⟨⟨Z288,Z1231,Z2371,(R (R Z3971 u79 79) u109 109)⟩,⟨Z548,(R Z1494 u95 95),(R Z2751 u125 125),Z4056⟩,⟨Z788,Z1765,(R u63 Z3126 63),Z4138⟩,⟨(R u116 (R u82 Z1012 82) 116),Z2053,Z3857,(R u116 (R u82 Z1012 82) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1107 82),(R u122 (R u98 Z2151 98) 122),Z3917⟩,⟨(R Z352 u79 79),Z1285,(R Z2459 u176 176),Z4000⟩,⟨Z633,Z1532,(R u127 (R u119 Z2843 119) 127),Z4080⟩,⟨(R Z824 u79 79),Z1882,(R (R Z3227 u125 125) u128 128),(R Z824 u79 79)⟩⟩,⟨⟨Z176,(R u119 Z1162 119),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3937⟩,⟨(R u1 Z424 1),(R (R Z1364 u31 31) u155 155),Z2594,Z4023⟩,⟨Z714,Z1619,(R u116 Z2904 116),Z4102⟩,⟨(R u82 Z906 82),Z1962,Z3319,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1213,Z2332,Z3958⟩,⟨(R Z510 u66 66),Z1455,(R u124 (R u116 Z2691 116) 124),Z4042⟩,⟨(R (R Z750 u31 31) u143 143),(R u98 (R u65 Z1692 65) 98),(R u124 (R u122 Z3003 122) 124),Z4123⟩,⟨Z960,Z2025,Z3635,Z960⟩⟩,⟨⟨Z309,Z1236,(R Z2377 u109 109),(R Z3976 u79 79)⟩,⟨(R Z560 u79 79),(R (R Z1499 u95 95) u125 125),Z2762,Z4061⟩,⟨Z792,Z1780,(R u63 Z3136 63),Z4147⟩,⟨Z1039,Z2058,Z3896,Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1114 82),(R u122 (R u98 Z2163 98) 122),Z3922⟩,⟨Z391,(R u82 Z1319 82),(R (R (R Z2484 u108 108) u111 111) u128 128),Z4009⟩,⟨(R (R Z666 u79 79) u109 109),Z1536,(R u127 (R u119 Z2850 119) 127),(R Z4084 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1903 u109 109),(R u63 Z3237 63),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1182,Z2236,Z3943⟩,⟨(R u65 Z443 65),(R (R Z1388 u92 92) u95 95),(R (R (R Z2619 u52 52) u55 55) u179 179),Z4029⟩,⟨Z719,Z1646,(R (R Z2933 u58 58) u185 185),Z4108⟩,⟨Z917,(R (R Z1984 u55 55) u167 167),Z3488,Z917⟩⟩,⟨⟨(R u65 Z239 65),Z1222,Z2342,(R Z3963 u79 79)⟩,⟨Z518,(R (R Z1468 u31 31) u157 157),Z2708,Z4047⟩,⟨Z780,(R u98 Z1730 98),(R u63 Z3029 63),(R Z4128 u109 109)⟩,⟨Z967,Z2041,Z3726,Z967⟩⟩,⟨⟨Z318,Z1260,(R u63 Z2385 63),Z3982⟩,⟨(R Z613 u108 108),Z1503,Z2787,Z4066⟩,⟨Z796,Z1792,(R u63 Z3140 63),Z4155⟩,⟨Z1058,Z2062,Z3901,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1071,Z2094,Z3907⟩,⟨Z333,Z1268,(R u63 Z2396 63),Z3988⟩,⟨Z618,Z1515,(R Z2801 u114 114),Z4071⟩,⟨Z817,(R u98 Z1829 98),(R (R Z3200 u58 58) u190 190),Z4162⟩⟩,⟨⟨(R u65 Z126 65),Z1126,Z2190,Z3928⟩,⟨Z402,(R u122 (R u82 Z1334 82) 122),Z2499,Z4016⟩,⟨Z681,Z1542,(R (R (R Z2881 u52 52) u55 55) u184 184),Z4093⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),(R u63 Z3267 63),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1190,Z2286,Z3949⟩,⟨(R u65 Z452 65),(R (R Z1393 u95 95) u123 123),(R u116 Z2630 116),Z4035⟩,⟨Z735,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u122 Z2947 122),(R Z4114 u109 109)⟩,⟨Z936,(R Z2006 u111 111),Z3498,Z936⟩⟩,⟨⟨Z281,Z1227,Z2368,(R Z3968 u79 79)⟩,⟨Z542,Z1478,(R (R Z2726 u55 55) u181 181),Z4053⟩,⟨Z785,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z3037 63),Z4135⟩,⟨(R u116 (R u82 Z1000 82) 116),Z2047,Z3823,(R u116 (R u82 Z1000 82) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1081 18),(R Z2115 u109 109),Z3913⟩,⟨(R Z348 u79 79),Z1280,(R u63 Z2402 63),Z3996⟩,⟨Z630,Z1528,(R u127 (R u119 Z2837 119) 127),Z4076⟩,⟨Z821,Z1852,(R u122 Z3221 122),Z821⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2211,Z3934⟩,⟨(R u1 Z417 1),Z1356,(R Z2538 u114 114),Z4020⟩,⟨Z707,Z1551,(R u119 (R u116 Z2892 116) 119),Z4097⟩,⟨(R u82 Z901 82),(R u98 Z1950 98),(R u63 Z3274 63),(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1208,(R Z2302 u173 173),Z3955⟩,⟨Z497,Z1406,(R u124 (R u116 Z2681 116) 124),Z4039⟩,⟨(R (R Z747 u31 31) u143 143),(R u34 (R u1 Z1668 1) 34),(R u124 (R u122 Z2994 122) 124),Z4119⟩,⟨Z949,Z2019,Z3613,Z949⟩⟩,⟨⟨(R Z298 u66 66),Z1232,Z2374,(R Z3972 u79 79)⟩,⟨Z554,(R (R Z1495 u95 95) u125 125),Z2753,Z4057⟩,⟨Z789,Z1766,(R u63 Z3127 63),Z4140⟩,⟨Z1023,Z2054,Z3866,Z1023⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1108 82),(R u98 Z2152 98),Z3918⟩,⟨Z353,Z1286,(R Z2460 u176 176),Z4005⟩,⟨Z634,Z1533,(R u127 (R u119 Z2846 119) 127),Z4081⟩,⟨(R Z825 u79 79),Z1888,(R u63 Z3232 63),(R Z825 u79 79)⟩⟩,⟨⟨Z184,(R u119 Z1165 119),(R (R Z2222 u111 111) u123 123),Z3939⟩,⟨(R u65 Z434 65),(R (R Z1366 u31 31) u155 155),Z2609,(R Z4024 u109 109)⟩,⟨Z715,(R (R Z1629 u31 31) u160 160),Z2912,Z4103⟩,⟨(R u82 Z907 82),(R (R Z1979 u55 55) u167 167),Z3325,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1214,Z2333,Z3960⟩,⟨Z512,Z1456,(R u124 (R u116 Z2693 116) 124),Z4044⟩,⟨Z777,(R u98 (R u65 Z1694 65) 98),(R u124 (R u122 Z3004 122) 124),(R Z4124 u109 109)⟩,⟨Z961,Z2028,Z3641,Z961⟩⟩,⟨⟨Z310,Z1247,(R Z2378 u109 109),(R Z3977 u79 79)⟩,⟨Z565,Z1500,Z2779,Z4062⟩,⟨Z793,Z1781,(R u63 Z3137 63),Z4151⟩,⟨Z1051,Z2059,(R Z3897 u79 79),Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1115 82),Z2170,Z3923⟩,⟨Z395,(R u82 Z1322 82),(R (R Z2485 u111 111) u128 128),Z4010⟩,⟨(R (R Z667 u79 79) u109 109),Z1538,(R u127 (R u119 Z2852 119) 127),Z4085⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),(R u63 Z3239 63),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1184,Z2241,Z3944⟩,⟨(R u65 Z446 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2620 u55 55) u179 179),Z4030⟩,⟨Z720,(R (R Z1653 u92 92) u95 95),(R (R Z2934 u58 58) u185 185),Z4109⟩,⟨Z922,(R u119 Z1990 119),Z3491,Z922⟩⟩,⟨⟨Z244,Z1223,Z2343,(R Z3964 u79 79)⟩,⟨Z519,(R (R Z1469 u31 31) u157 157),Z2710,Z4049⟩,⟨Z781,(R u98 Z1732 98),(R u63 Z3030 63),(R Z4129 u109 109)⟩,⟨Z970,Z2042,Z3756,Z970⟩⟩,⟨⟨Z320,Z1262,(R u63 Z2388 63),Z3983⟩,⟨(R (R Z614 u92 92) u108 108),Z1504,Z2788,Z4067⟩,⟨Z797,Z1795,Z3177,Z4157⟩,⟨Z1059,Z2063,Z3902,Z1059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1072,Z2106,(R Z3908 u109 109)⟩,⟨Z342,Z1273,(R u63 Z2398 63),Z3992⟩,⟨Z621,Z1516,(R Z2802 u114 114),Z4073⟩,⟨Z818,(R u116 (R u98 Z1837 98) 116),(R Z3201 u190 190),Z4164⟩⟩,⟨⟨(R u65 Z127 65),Z1129,(R Z2192 u171 171),Z3929⟩,⟨Z403,Z1341,Z2512,Z4017⟩,⟨Z700,Z1545,(R (R Z2883 u55 55) u184 184),Z4094⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1944 98),(R u63 Z3268 63),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1191,(R Z2297 u173 173),Z3950⟩,⟨Z455,Z1397,(R u119 Z2633 119),Z4036⟩,⟨Z737,Z1659,(R u122 Z2948 122),Z4115⟩,⟨Z937,Z2011,Z3547,Z937⟩⟩,⟨⟨Z282,Z1228,Z2369,(R Z3969 u79 79)⟩,⟨Z546,Z1479,(R u119 Z2730 119),Z4054⟩,⟨Z786,Z1746,(R Z3042 u60 60),Z4136⟩,⟨(R u82 Z1008 82),Z2051,Z3852,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1083 18),(R u34 Z2122 34),Z3914⟩,⟨(R Z350 u79 79),Z1282,Z2435,(R Z3997 u109 109)⟩,⟨Z631,Z1529,(R u127 (R u119 Z2840 119) 127),Z4078⟩,⟨Z822,Z1866,(R u122 Z3222 122),Z822⟩⟩,⟨⟨Z172,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3935⟩,⟨(R u1 Z421 1),Z1357,(R u34 (R u18 Z2551 18) 34),Z4021⟩,⟨Z711,Z1552,(R u116 Z2897 116),Z4098⟩,⟨(R u82 Z902 82),Z1955,Z3317,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1210,Z2329,Z3956⟩,⟨Z498,Z1411,(R u124 (R u116 Z2682 116) 124),(R Z4040 u109 109)⟩,⟨(R (R Z748 u31 31) u143 143),(R u34 (R u1 Z1669 1) 34),(R u124 (R u122 Z2995 122) 124),Z4120⟩,⟨Z951,Z2020,Z3632,Z951⟩⟩,⟨⟨Z300,Z1233,Z2375,(R Z3973 u79 79)⟩,⟨Z558,(R (R Z1496 u95 95) u125 125),Z2755,Z4059⟩,⟨Z790,Z1769,(R u63 Z3128 63),Z4141⟩,⟨Z1027,Z2055,Z3868,Z1027⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1109 82),(R u122 (R u98 Z2160 98) 122),(R Z3919 u79 79)⟩,⟨Z382,(R u18 Z1290 18),Z2476,Z4006⟩,⟨Z650,Z1534,(R u127 (R u119 Z2847 119) 127),Z4082⟩,⟨(R Z826 u79 79),(R Z1899 u109 109),(R u63 Z3233 63),(R Z826 u79 79)⟩⟩,⟨⟨Z185,(R u119 Z1168 119),Z2224,(R Z3940 u79 79)⟩,⟨(R u65 Z437 65),(R (R Z1367 u31 31) u155 155),(R (R (R Z2615 u52 52) u55 55) u179 179),Z4025⟩,⟨Z716,(R (R Z1630 u31 31) u160 160),Z2926,(R Z4104 u109 109)⟩,⟨(R u82 Z910 82),(R (R Z1982 u55 55) u167 167),Z3327,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1216,Z2339,(R Z3961 u79 79)⟩,⟨Z513,Z1466,(R u116 (R Z2696 u114 114) 116),Z4045⟩,⟨Z778,(R u98 (R u65 Z1695 65) 98),(R u124 (R u122 Z3007 122) 124),(R Z4125 u109 109)⟩,⟨Z963,Z2031,Z3644,Z963⟩⟩,⟨⟨Z314,Z1248,(R Z2379 u109 109),(R Z3978 u79 79)⟩,⟨Z593,Z1501,Z2781,Z4064⟩,⟨Z794,Z1789,(R u63 Z3138 63),Z4153⟩,⟨Z1052,Z2060,Z3899,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1119 82),Z2173,Z3924⟩,⟨Z398,(R u122 (R u82 Z1323 82) 122),(R (R (R Z2486 u108 108) u111 111) u128 128),Z4011⟩,⟨(R (R Z668 u79 79) u109 109),Z1539,(R u119 Z2855 119),Z4086⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),(R u63 Z3242 63),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z194,Z1186,(R Z2247 u60 60),Z3945⟩,⟨(R u65 Z447 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u116 Z2624 116),Z4031⟩,⟨Z721,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2935 u58 58) u185 185),Z4110⟩,⟨Z924,(R u119 Z1994 119),Z3493,Z924⟩⟩,⟨⟨Z275,Z1224,Z2344,(R Z3965 u79 79)⟩,⟨Z522,(R (R Z1470 u31 31) u157 157),(R (R Z2721 u55 55) u181 181),Z4050⟩,⟨Z782,(R u98 Z1735 98),(R u63 Z3031 63),(R Z4130 u109 109)⟩,⟨(R u18 Z972 18),Z2044,Z3765,(R u18 Z972 18)⟩⟩,⟨⟨Z329,Z1264,(R u63 Z2390 63),Z3984⟩,⟨(R (R Z615 u92 92) u108 108),Z1507,Z2794,Z4068⟩,⟨Z814,Z1796,Z3187,Z4158⟩,⟨Z1063,Z2064,Z3903,Z1063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
