import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2400130 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 13825065027) (lf 155659) (lf 155659)) (lf 1360112928808026126) (lf 66526963769431) (lf 1139544861982818492)) (node (node (lf 13892722831) (lf 133056611369066) (lf 13892722831) (lf 13892722831)) (lf 4094058539) (lf 53332555735073) (lf 3522875)) (node (lf 1286299) (lf 127007486173319) (lf 8855486620552901755048) (lf 3539313)) (node (lf 1876149) (lf 53331750363153) (lf 1126035163082145970) (lf 13087506460))) (node (node (node (lf 2617434119) (lf 16643981379) (lf 2617434119) (lf 2617434119)) (lf 62125695688721) (lf 119311441666201) (lf 3187075)) (node (lf 114910844559501) (lf 8389107741) (lf 63229100089443) (lf 3342663)) (node (lf 10805764239) (lf 15638012103) (lf 1941613) (lf 3441021)) (node (lf 1035920284480454790) (lf 132505178546321) (lf 139104933028021) (lf 1597603))) (node (node (node (lf 110511187370119) (lf 126458199326806) (lf 110511187370119) (lf 110511187370119)) (lf 3691421747) (lf 16779018394) (lf 3375377)) (node (lf 1220629) (lf 614467) (lf 2007269) (lf 3318163)) (node (lf 6509830169) (lf 7315529805) (lf 139104396091565) (lf 13087408144)) (node (lf 3154468875) (lf 6241853525) (lf 13872528070710125199448) (lf 16241680498))) (node (node (node (lf 774704907479523466) (lf 15704342629) (lf 774704907479523466) (lf 774704907479523466)) (lf 1098981675319574676) (lf 14832803997) (lf 3440943)) (node (lf 118207768879239) (lf 1026937276964864194) (lf 66528037642343) (lf 3309929)) (node (lf 417827) (lf 114363102445710) (lf 132506789224625) (lf 10201096216)) (node (lf 7315365933) (lf 47834326425623) (lf 2056427) (lf 133052584837166)))) (node (node (node (node (lf 1335431) (lf 15033983072) (lf 1335431) (lf 1335431)) (lf 96218744414351) (lf 66526963769429) (lf 2048246)) (node (node (lf 113811198697611) (lf 136355548954736) (lf 113811198697611) (lf 113811198697611)) (lf 172627352502298) (lf 106390194929471084095471648) (lf 3440961)) (node (lf 1269899) (lf 8486430125394151096454) (lf 58830516477995) (lf 3277173)) (node (lf 56628003282983) (lf 114912858316945) (lf 66528306159669) (lf 15369207836))) (node (node (node (lf 9597689991) (lf 123159127523406) (lf 9597689991) (lf 9597689991)) (lf 7583703081) (lf 136903762026649) (lf 3326211)) (node (lf 7674638256168252850312) (lf 139100905971869) (lf 133606435250403) (lf 3342667)) (node (lf 10738679958) (lf 15638143177) (lf 68726792478765) (lf 3359103)) (node (lf 401449) (lf 8855378520966094717072) (lf 9298276040562678857908) (lf 14362632278))) (node (node (node (lf 1812062219) (lf 136353804124246) (lf 1812062219) (lf 1812062219)) (lf 7717937171) (lf 68725987057749) (lf 3293467)) (node (lf 954862087250813074) (lf 1859779) (lf 1612345848116068390) (lf 3490145)) (node (lf 15100813469) (lf 14027432077) (lf 9298240007367613317292) (lf 15369109520)) (node (lf 96218878664843) (lf 16443449557) (lf 136905641238745) (lf 16912769148))) (node (node (node (lf 25839664226311) (lf 16241279077) (lf 25839664226311) (lf 25839664226311)) (lf 1396146124410372118) (lf 139103322218709) (lf 3211569)) (node (lf 119307280507029) (lf 56629748359175) (lf 66528037642313) (lf 3441003)) (node (lf 1466531) (lf 1712209) (lf 132506722107568) (lf 123155503644696)) (node (lf 12685025453) (lf 12617996333166656798742) (lf 14020102025498824769596) (lf 1597494)))) (node (node (node (node (lf 1597579) (lf 15435874371) (lf 1597579) (lf 1597579)) (lf 96218677297294) (lf 66526963769369) (lf 1056893)) (node (node (lf 13892968591) (lf 138555109113976) (lf 13892968591) (lf 13892968591)) (lf 499765) (lf 123709890961569) (lf 3547567)) (node (lf 121506572230805) (lf 5973286983) (lf 1630361895557480490) (lf 3375481)) (node (lf 56628003266567) (lf 132506252353743) (lf 112434676543674628493180980) (lf 133051376877596))) (node (node (node (lf 11208351879) (lf 128656685744206) (lf 11208351879) (lf 11208351879)) (lf 132503030849709) (lf 136903761928345) (lf 3482023)) (node (lf 5570224147) (lf 138551150084252) (lf 1876069) (lf 3277139)) (node (lf 1318945) (lf 12175202411205714526218) (lf 110016382146554406048989228) (lf 3473791)) (node (lf 11342766217) (lf 63227757764691) (lf 16577880295) (lf 1876131))) (node (node (node (lf 5033385995) (lf 126458870415456) (lf 5033385995) (lf 5033385995)) (lf 1482805) (lf 68725987057693) (lf 3227941)) (node (lf 47832447000599) (lf 1679555) (lf 127008828350631) (lf 3342691)) (node (lf 88521223381137) (lf 1695823) (lf 62129454063665) (lf 133050571571216)) (node (lf 8633859947400709554314) (lf 16443416725) (lf 1121531563521933528) (lf 113261375242286))) (node (node (node (lf 43433863536647) (lf 16912449637) (lf 43433863536647) (lf 43433863536647)) (lf 991287) (lf 139103322218653) (lf 3424567)) (node (lf 972865490711134344) (lf 98530627489893313900199942) (lf 136905372803303) (lf 3309933)) (node (lf 1384611) (lf 62127843434569) (lf 64329148555315) (lf 128653061865496)) (node (lf 15906349229) (lf 135254427492550) (lf 139105067180221) (lf 827446)))) (node (node (node (node (lf 1105927) (lf 16107044931) (lf 1105927) (lf 1105927)) (lf 3288719401) (lf 123709622509769) (lf 8657969249)) (node (lf 114908697059469) (lf 4094074909) (lf 123709823844512) (lf 3260741)) (node (lf 8117414157133615939724) (lf 7047159881) (lf 129758144512170) (lf 3219847)) (node (lf 96218610196615) (lf 123709085556881) (lf 136905641320629) (lf 11678277678))) (node (node (node (lf 13356032135) (lf 138552290541646) (lf 13356032135) (lf 13356032135)) (lf 132503030800529) (lf 16846135451) (lf 3326217)) (node (lf 10134659219) (lf 401441) (lf 958565) (lf 3424599)) (node (lf 53328528777233) (lf 6241755211) (lf 132507057873101) (lf 85771570872336)) (node (lf 15637749897) (lf 1744981) (lf 2039929) (lf 15704809578))) (node (node (node (lf 10403045515) (lf 136354475212896) (lf 10403045515) (lf 10403045515)) (lf 7852236853) (lf 15101305037) (lf 3162407)) (node (lf 10268893331) (lf 1876169) (lf 1044962122311188646) (lf 3457383)) (node (lf 1008894837687255184) (lf 12322848423588720590862) (lf 13577380161131920359472) (lf 10200834072)) (node (lf 4094009387) (lf 48934106587159) (lf 16980599019) (lf 15369355310))) (node (node (node (lf 9731956871) (lf 133056342933606) (lf 9731956871) (lf 9731956871)) (lf 991285) (lf 6510338135) (lf 3391803)) (node (lf 1946378251) (lf 127008023060679) (lf 136904835915945) (lf 3408241)) (node (lf 1482921) (lf 62127843434513) (lf 1666395090623021106) (lf 138548666662936)) (node (lf 26941189349391) (lf 135254360244374) (lf 1139548161054703836) (lf 16107044918))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13826023502) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524510375) (lf 53332287348761) (lf 1056863)) (node (node (lf 113811198713999) (lf 136355146301546) (lf 113811198713999) (lf 113811198713999)) (lf 4093992987) (lf 53332287299617) (lf 3350935)) (node (lf 10537361555) (lf 127008023044231) (lf 9150634525732254580904) (lf 3359091)) (node (lf 1026919682631073954) (lf 62128917192721) (lf 2007157) (lf 113260167282716))) (node (node (node (lf 4764917767) (lf 16644595832) (lf 4764917767) (lf 4764917767)) (lf 3288702993) (lf 136903762043033) (lf 3195139)) (node (lf 114910844690577) (lf 8389107765) (lf 106993846205060452603936802) (lf 3490121)) (node (lf 10403111055) (lf 14564335817) (lf 68727060930667) (lf 3473789)) (node (lf 3288670247) (lf 132506252353681) (lf 9298276040563618513076) (lf 13825064995))) (node (node (node (lf 900812294115631238) (lf 128657222615126) (lf 900812294115631238) (lf 900812294115631238)) (lf 7717953587) (lf 16779018394) (lf 3162391)) (node (lf 86321931657363) (lf 680003) (lf 1892455) (lf 3375457)) (node (lf 6509830161) (lf 7315628109) (lf 132507057627309) (lf 113259361976336)) (node (lf 7181033515) (lf 7852466261) (lf 136905775554793) (lf 16643981347))) (node (node (node (lf 918828891648401546) (lf 15705350250) (lf 918828891648401546) (lf 918828891648401546)) (lf 3691405351) (lf 16980353229) (lf 3457327)) (node (lf 14429642899) (lf 1630279) (lf 62129454243913) (lf 3342697)) (node (lf 811043) (lf 13960339598) (lf 132506990739664) (lf 13087473688)) (node (lf 11879686315) (lf 52232641372183) (lf 2072701) (lf 136351119769646)))) (node (node (node (node (lf 1597575) (lf 1876035) (lf 1597575) (lf 1597575)) (lf 96768768688294) (lf 53332287332377) (lf 8658067577)) (node (node (lf 11745222791) (lf 138554572243056) (lf 11745222791) (lf 11745222791)) (lf 172627352436762) (lf 106390194929471083827036192) (lf 3473729)) (node (lf 1286173) (lf 8486466154191170060422) (lf 1630362445917470794) (lf 3309941)) (node (lf 56628540153895) (lf 123709085573321) (lf 68727329415253) (lf 126454307012636))) (node (node (node (lf 11208302727) (lf 13825253454) (lf 11208302727) (lf 11208302727)) (lf 7583703057) (lf 136904298930377) (lf 3350935)) (node (lf 7674638256168252833928) (lf 139100905906333) (lf 8634112179769926238370) (lf 3457359)) (node (lf 10738679950) (lf 15638012041) (lf 59930564993069) (lf 3383707)) (node (lf 7046832169) (lf 8855446076609906966672) (lf 16712130803) (lf 15033172003))) (node (node (node (lf 2885804043) (lf 138552827412566) (lf 2885804043) (lf 2885804043)) (lf 92487031301390908245950482) (lf 53332555767837) (lf 3375389)) (node (lf 954862087519248530) (lf 630857) (lf 1612345298024710182) (lf 3514795)) (node (lf 10805780625) (lf 15906611405) (lf 1974385) (lf 126453501706256)) (node (lf 129204361715851) (lf 14564368533) (lf 1121531563521933528) (lf 11677384750))) (node (node (node (lf 43431850270727) (lf 16242221170) (lf 43431850270727) (lf 43431850270727)) (lf 450613) (lf 123709890928797) (lf 3162419)) (node (lf 119307817394327) (lf 56630687948871) (lf 66528037642281) (lf 3457387)) (node (lf 1859747) (lf 53331750412365) (lf 1085497268139327664) (lf 10201374744)) (node (lf 11879686285) (lf 12617996332616565440534) (lf 14020102025498287898684) (lf 13825065014)))) (node (node (node (node (lf 1335443) (lf 15436636262) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 123709622509781) (lf 8658034801)) (node (lf 7600842263877932630150) (lf 499757) (lf 123709890896033) (lf 3178821)) (node (lf 121506840682637) (lf 7047028807) (lf 138004616011947) (lf 3424633)) (node (lf 56628540137479) (lf 123709085573265) (lf 112434676557187076642734132) (lf 136349911810076))) (node (node (node (lf 13355835527) (lf 131955220676686) (lf 13355835527) (lf 13355835527)) (lf 132503030849705) (lf 9150593986187843240136) (lf 3547567)) (node (lf 3422773267) (lf 499761) (lf 827491) (lf 3293523)) (node (lf 2214830105) (lf 12175328511995280900106) (lf 110016824868412175078228012) (lf 3506559)) (node (lf 15637749927) (lf 63227757748243) (lf 16577880279) (lf 15435874339))) (node (node (node (lf 5033517067) (lf 128657893703776) (lf 5033517067) (lf 5033517067)) (lf 434227) (lf 68725718556701) (lf 3260709)) (node (lf 47832446984211) (lf 1745091) (lf 135805189808295) (lf 3359079)) (node (lf 123705863938201) (lf 44535523139655) (lf 13577380161132188991568) (lf 136349106503696)) (node (lf 1053936882281627786) (lf 1098999269854716052) (lf 136905708339416) (lf 117659421818926))) (node (node (node (lf 9961593089371192508422) (lf 16913309820) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 8120623145) (lf 139103053717661) (lf 3473719)) (node (lf 972865490711117960) (lf 118211393167559) (lf 132506789404873) (lf 3342701)) (node (lf 1417379) (lf 44535523123217) (lf 1666395641519816786) (lf 131951596797976)) (node (lf 15906218125) (lf 118761685827734) (lf 139104664527069) (lf 1876022)))) (node (node (node (node (lf 1543626759) (lf 16107724912) (lf 1543626759) (lf 1543626759)) (lf 26941189333009) (lf 136904298930391) (lf 1056881)) (node (lf 97317584773263) (lf 8389107765) (lf 123709823778976) (lf 3293509)) (node (lf 8117414155484147122316) (lf 99135754527527676485877768) (lf 137454793089194) (lf 3375485)) (node (lf 127005338443943) (lf 132505178579089) (lf 139104664576213) (lf 442403))) (node (node (node (lf 7305658333200028598407) (lf 123159664394326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 797232803100295312) (lf 2048220) (lf 3162383)) (node (lf 10403094675) (lf 1441222253529661472) (lf 1876195) (lf 3473751)) (node (lf 6509830173) (lf 7315497035) (lf 132507057873069) (lf 10939924496)) (node (lf 1400875) (lf 5973385299) (lf 66528306077785) (lf 16107044899))) (node (node (node (lf 11476787339) (lf 138553498501216) (lf 11476787339) (lf 11476787339)) (lf 16443154611) (lf 16980386013) (lf 3244331)) (node (lf 118207768879251) (lf 1745101) (lf 1108013067185733798) (lf 3506535)) (node (lf 1335331) (lf 12322848423038629232654) (lf 132507057856721) (lf 10939990040)) (node (lf 7315234859) (lf 48934106488855) (lf 2072827) (lf 126455514972206))) (node (node (node (lf 96216999387271) (lf 136354877866086) (lf 96216999387271) (lf 96216999387271)) (lf 335897) (lf 6510338127) (lf 3440955)) (node (lf 1270030489893355530) (lf 118210990497927) (lf 136905372803273) (lf 3457393)) (node (lf 1876137) (lf 62128917192781) (lf 1126035163149394146) (lf 10940022812)) (node (lf 1360113478899417126) (lf 1777753) (lf 1139548161054703804) (lf 16241279030))))) (node (node (node (node (node (lf 1138823) (lf 14362001475) (lf 1138823) (lf 1138823)) (lf 97318524510351) (lf 66526426882121) (lf 25636634718)) (node (node (lf 11745222795) (lf 138554169589866) (lf 11745222795) (lf 11745222795)) (lf 3422904347) (lf 106390194929471084095537232) (lf 3375425)) (node (lf 10537361547) (lf 8486466157489772093634) (lf 9150666052578913616040) (lf 3391859)) (node (lf 1368103) (lf 123709085573325) (lf 68727597867123) (lf 117658213859356))) (node (node (node (lf 4765048839) (lf 16913031292) (lf 4765048839) (lf 4765048839)) (lf 7583703085) (lf 136904298930389) (lf 3227907)) (node (lf 6493974569610265067656) (lf 8389107757) (lf 106994141352965631956762658) (lf 3162443)) (node (lf 87971266216078) (lf 15638077641) (lf 62129722712141) (lf 3506557)) (node (lf 335911) (lf 8855446076609906966728) (lf 9150688575524852891828) (lf 13825761358))) (node (node (node (lf 900812294652502150) (lf 131955757547606) (lf 900812294652502150) (lf 900812294652502150)) (lf 3691405331) (lf 2048154) (lf 3162395)) (node (lf 99516339658901) (lf 811075) (lf 1612345848116297798) (lf 3408225)) (node (lf 10805813401) (lf 14832771277) (lf 8855504637150434525356) (lf 117657408552976)) (node (lf 7181000715) (lf 7852499029) (lf 136905775554777) (lf 16644333688))) (node (node (node (lf 918828892453732493) (lf 16107044965) (lf 918828892453732493) (lf 918828892453732493)) (lf 3691405335) (lf 14832738461) (lf 3506479)) (node (lf 14429642887) (lf 47834058006599) (lf 66527500755017) (lf 3359083)) (node (lf 1368227) (lf 114363102445710) (lf 132506990739632) (lf 113259898847256)) (node (lf 12684992683) (lf 12617996333166656897094) (lf 14020102025498824900700) (lf 138550143057966)))) (node (node (node (node (lf 1204363) (lf 1597541) (lf 1204363) (lf 1204363)) (lf 96768768688270) (lf 66526963769417) (lf 8658067569)) (node (node (lf 13892706439) (lf 136355683172466) (lf 13892706439) (lf 13892706439)) (lf 172626681348122) (lf 106390194929469984315408416) (lf 3506497)) (node (lf 85837127663781805736280084) (lf 1646665) (lf 1630362445917470762) (lf 3342709)) (node (lf 30239724199943) (lf 132505178595529) (lf 68727329415221) (lf 128653330300956))) (node (node (node (lf 13355786375) (lf 15369617486) (lf 13355786375) (lf 13355786375)) (lf 91882494582086001678942224) (lf 123709622395033) (lf 3416479)) (node (lf 1204243) (lf 103915929829532) (lf 8929260084949279064226) (lf 3490127)) (node (lf 10738647182) (lf 58829174317131) (lf 68727060930637) (lf 3408255)) (node (lf 860201) (lf 8855446076609906933904) (lf 16712130791) (lf 15033720928))) (node (node (node (lf 5033287691) (lf 15033213024) (lf 5033287691) (lf 5033287691)) (lf 98968060313746) (lf 68725987057741) (lf 3178789)) (node (lf 1237015) (lf 11953940565911115726914) (lf 128108608413863) (lf 3162467)) (node (lf 15100813465) (lf 14832738445) (lf 62129722695729) (lf 128652524994576)) (node (lf 783720904639398026) (lf 16443482325) (lf 136905708437736) (lf 11677491246))) (node (node (node (lf 43433863553039) (lf 16643981413) (lf 43433863553039) (lf 43433863553039)) (lf 450601) (lf 139103322218701) (lf 3359031)) (node (lf 972865490711134356) (lf 56630151012359) (lf 108807751456828358694338600) (lf 3539307)) (node (lf 434221) (lf 62127843434573) (lf 1990771) (lf 15369175064)) (node (lf 15906250925) (lf 119311441649815) (lf 139105067245805) (lf 14362001462)))) (node (node (node (node (lf 1597587) (lf 15704342595) (lf 1597587) (lf 1597587)) (lf 3288719405) (lf 136903762043093) (lf 8658034785)) (node (lf 44533509398537) (lf 499741) (lf 123709622460577) (lf 3195205)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 137454793089250) (lf 3449251)) (node (lf 88858040197222780681601030) (lf 132505178595473) (lf 139104933028083) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 133054732320846) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 8265118743802991411352) (lf 3383707)) (node (lf 5570256915) (lf 499745) (lf 860261) (lf 3342675)) (node (lf 53328528777241) (lf 1679437) (lf 110016824881924623227781164) (lf 3539327)) (node (lf 11879653513) (lf 12470386349580669698066) (lf 16577781975) (lf 15436374118))) (node (node (node (lf 10403029131) (lf 131956428636256) (lf 10403029131) (lf 10403029131)) (lf 499765) (lf 12839492372788570325020) (lf 3309861)) (node (lf 47832446984199) (lf 1679561) (lf 1108013067185963206) (lf 3408231)) (node (lf 123705863938193) (lf 12322848423588720623686) (lf 13577380161132188991536) (lf 138548129792016)) (node (lf 1053937981793255562) (lf 1761367) (lf 136905574121688) (lf 123156980039726))) (node (node (node (lf 9731956875) (lf 128658296356966) (lf 9731956875) (lf 9731956875)) (lf 8120623129) (lf 139103053652125) (lf 3522871)) (node (lf 1269787) (lf 127007486189767) (lf 132506789404841) (lf 3285391)) (node (lf 1482915) (lf 62128917192783) (lf 1666395641519816754) (lf 133051108442136)) (node (lf 1433647) (lf 135254427492502) (lf 139104664527037) (lf 15435874358)))) (node (node (node (node (lf 2617368583) (lf 16241279043) (lf 2617368583) (lf 2617368583)) (lf 3288719377) (lf 123709622509721) (lf 1056865)) (node (lf 114909770817679) (lf 4094009373) (lf 123709555343520) (lf 3342661)) (node (lf 10805797015) (lf 14027399367) (lf 1126029664987136170) (lf 3391869)) (node (lf 127005338427527) (lf 132506252353737) (lf 139104664576181) (lf 1335350))) (node (node (node (lf 40133852274697) (lf 14362124374) (lf 40133852274697) (lf 40133852274697)) (lf 1080961228892078224) (lf 1802394) (lf 3211535)) (node (lf 10403111059) (lf 1597507) (lf 1908965) (lf 3490135)) (node (lf 2214797329) (lf 5167996941) (lf 139104127639757) (lf 95667175669776)) (node (lf 3154485291) (lf 6241820755) (lf 8121131113) (lf 16107462768))) (node (node (node (lf 11476885643) (lf 15435874405) (lf 11476885643) (lf 11476885643)) (lf 12685058197) (lf 15101304989) (lf 3359023)) (node (lf 10268893319) (lf 1876173) (lf 1108012517094375590) (lf 3539303)) (node (lf 319523) (lf 114912858267791) (lf 132507057856689) (lf 95667712540696)) (node (lf 4094042157) (lf 52232641470535) (lf 16846315755) (lf 128654538260526))) (node (node (node (lf 113809185431687) (lf 138553901154406) (lf 113809185431687) (lf 113809185431687)) (lf 991273) (lf 6376054863) (lf 3473723)) (node (lf 10537361555) (lf 127008023109831) (lf 136905372803241) (lf 3482023)) (node (lf 1482925) (lf 53331750395921) (lf 9224480056519836844210) (lf 95667980976156)) (node (lf 1360113478899417102) (lf 53332287348821) (lf 1139548161054572732) (lf 16643981366))))) (node (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (lf 97318524477583) (lf 66526426882073) (lf 2056439)) (node (node (lf 13892706443) (lf 133057014022256) (lf 13892706443) (lf 13892706443)) (lf 172627352502314) (lf 106390194929471084095537184) (lf 3408193)) (node (lf 1269907) (lf 7896134315035445444742) (lf 1925227) (lf 3424627)) (node (lf 30239724216359) (lf 132505178595533) (lf 66528306159701) (lf 123155772080156))) (node (node (node (lf 79187223900077411688054791) (lf 117661569302606) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3288670225) (lf 123709622493337) (lf 3293443)) (node (lf 7674638256168252850316) (lf 8389107741) (lf 106994141370980030466244642) (lf 3293515)) (node (lf 87971266216078) (lf 14027399305) (lf 62129722712109) (lf 3539325)) (node (lf 7046766631) (lf 8265082710607389065360) (lf 9298262528114529304756) (lf 14362001443))) (node (node (node (lf 1138699) (lf 133055269191766) (lf 1138699) (lf 1138699)) (lf 7717969971) (lf 1810525) (lf 3244315)) (node (lf 117108525703317) (lf 1630403) (lf 1612345848116297766) (lf 3440993)) (node (lf 10805813393) (lf 15906513101) (lf 9298226494919463764140) (lf 123154966773776)) (node (lf 90068884478223274941366282) (lf 14832836821) (lf 136905775456473) (lf 16912449571))) (node (node (node (lf 1171471) (lf 16108003440) (lf 1171471) (lf 1171471)) (lf 3691307031) (lf 16980353181) (lf 3522863)) (node (lf 963853893275631750) (lf 56630151028807) (lf 66527500754985) (lf 3391851)) (node (lf 1400995) (lf 13893157006) (lf 132506990543024) (lf 117657945423896)) (node (lf 15906218155) (lf 12617996333166656897046) (lf 14020102025498824900668) (lf 548918)))) (node (node (node (node (lf 1335435) (lf 1876163) (lf 1335435) (lf 1335435)) (lf 96768768655502) (lf 53332287234073) (lf 8658067553)) (node (node (lf 113811198697607) (lf 138554706460786) (lf 113811198697607) (lf 113811198697607)) (lf 1548349) (lf 123709890961617) (lf 3522881)) (node (lf 88521223397517) (lf 5436416071) (lf 1630362445917274154) (lf 3252619)) (node (lf 56628540203047) (lf 114912858284177) (lf 112434528969722038816768052) (lf 131951865233436))) (node (node (node (lf 10134610055) (lf 126457662455886) (lf 10134610055) (lf 10134610055)) (lf 97318524526737) (lf 136904298930329) (lf 3449251)) (node (lf 1812127763) (lf 138551150149788) (lf 8929278099347788546210) (lf 3162451)) (node (lf 10335993998) (lf 58829174300683) (lf 68727060930605) (lf 3441023)) (node (lf 11879653543) (lf 8855446076609772716176) (lf 16712130775) (lf 1876003))) (node (node (node (lf 2885902347) (lf 15369764960) (lf 2885902347) (lf 2885902347)) (lf 133052920774802) (lf 53332555702301) (lf 3195173)) (node (lf 47830433718279) (lf 1646787) (lf 135805190037703) (lf 3309923)) (node (lf 15100813457) (lf 1062970472298815628) (lf 62129722499121) (lf 131951059927056)) (node (lf 1053937981860438178) (lf 14832803989) (lf 136905708437720) (lf 13087653934))) (node (node (node (lf 43433863536651) (lf 16644874360) (lf 43433863536651) (lf 43433863536651)) (lf 450585) (lf 123709890863261) (lf 3408183)) (node (lf 972861642219094152) (lf 56630687883271) (lf 108807751488355205353373736) (lf 3244397)) (node (lf 10773348927599370633250) (lf 53331750412361) (lf 64329148555347) (lf 126454038577176)) (node (lf 12684992653) (lf 135804116066455) (lf 139105067245757) (lf 15033172022)))) (node (node (node (node (lf 873787397950750854) (lf 15705071722) (lf 873787397950750854) (lf 873787397950750854)) (lf 26941189365777) (lf 119311441764505) (lf 1056889)) (node (lf 82209907429028706310520840) (lf 1024061) (lf 123709823844560) (lf 3227973)) (node (lf 8117414157133615939732) (lf 7047094345) (lf 1126029664987136170) (lf 3187075)) (node (lf 88859811120682653817520134) (lf 132506252353741) (lf 136905641320661) (lf 11677319203))) (node (node (node (lf 13355901063) (lf 136353267253326) (lf 13355901063) (lf 13355901063)) (lf 132503030833297) (lf 9150562459341049888920) (lf 3522823)) (node (lf 5570453523) (lf 4094042145) (lf 893029) (lf 3359063)) (node (lf 2214830097) (lf 5436448843) (lf 139104396091627) (lf 83572547584016)) (node (lf 15637815465) (lf 12470512450370236071954) (lf 1117028513516142806) (lf 15704342563))) (node (node (node (lf 11476770955) (lf 133055940280416) (lf 11476770955) (lf 11476770955)) (lf 958517) (lf 15101305045) (lf 3326245)) (node (lf 10256777027746147745798) (lf 1745097) (lf 1108013067185963174) (lf 3424615)) (node (lf 123705863905425) (lf 12322848423588720623630) (lf 13577380161132188794928) (lf 85772107743256)) (node (lf 3288703019) (lf 48934106587207) (lf 16980599027) (lf 11677769774))) (node (node (node (lf 113809185431691) (lf 131956831289446) (lf 113809185431691) (lf 113809185431691)) (lf 434201) (lf 9298167940976408625308) (lf 3359035)) (node (lf 1946378259) (lf 113812943986823) (lf 136904835915977) (lf 3375473)) (node (lf 1417385) (lf 53331750412305) (lf 1666395641519685682) (lf 136349643374616)) (node (lf 26941189349415) (lf 1108004270018969750) (lf 139104664395965) (lf 15704342582)))) (node (node (node (node (lf 4764852231) (lf 16241942642) (lf 4764852231) (lf 4764852231)) (lf 7583703087) (lf 136903762043081) (lf 3162371)) (node (lf 97317584773261) (lf 8389107757) (lf 1859683) (lf 3211591)) (node (lf 10805797007) (lf 14564270279) (lf 137454725906602) (lf 3416479)) (node (lf 783718705347707014) (lf 123709085524113) (lf 139104933028053) (lf 1597475))) (node (node (node (lf 9740205152083657170950) (lf 15369683030) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1466419) (lf 16779018394) (lf 3293455)) (node (lf 12013756563) (lf 581699) (lf 1941733) (lf 3244381)) (node (lf 53328528744465) (lf 6241787981) (lf 139104396091597) (lf 9664118800)) (node (lf 7181017131) (lf 7852433491) (lf 8121032793) (lf 16241279011))) (node (node (node (lf 765696608578928779) (lf 15436914790) (lf 765696608578928779) (lf 765696608578928779)) (lf 16443220149) (lf 16980353237) (lf 3408175)) (node (lf 14429659287) (lf 1876181) (lf 1908841) (lf 3211625)) (node (lf 352291) (lf 13960339654) (lf 132507057660081) (lf 10200989720)) (node (lf 7315267629) (lf 52232641470487) (lf 2056435) (lf 131953073193006))) (node (node (node (lf 11745239183) (lf 131957099724906) (lf 11745239183) (lf 11745239183)) (lf 991257) (lf 1843297) (lf 3506491)) (node (lf 10537361547) (lf 118211393151111) (lf 136904835670185) (lf 3506545)) (node (lf 1876141) (lf 62128917192777) (lf 1126035163149394098) (lf 10469425180)) (node (lf 1360113478899384334) (lf 53332287348809) (lf 1139548160517701820) (lf 16912449590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf2449c4b70a65 0xd5244ac22b043e 0xb8244bc37508f6 0xc741b148998646) (w 0x1c54330489b86ce 0x227e3958684913b 0x222442a84110ee5 0x1a3e319868e9143)) (q (w 0x1a24389c7150e25 0x228e25484d48d13 0x1972210c42105c1 0x13842e048a58e56) (w 0x18d43948604914f 0x22ae39586c29153 0x1b0c456c72b0e51 0x22c624588af8c0a))) (q (q (w 0x1b62459c72b0ced 0x22de26588b58c62 0x22b630288ad0e21 0x145245cc89f0cb9) (w 0x6cc28248bb8592 0x22fe39586f6917b 0xe3c17048c18e52 0x1c3c37743898712)) (q (w 0x231629986511187 0xb3429988c30d2d 0x230e0c781fa8a67 0x1812463c8a50ded) (w 0xb8c1b347338e66 0x232e14a878e9193 0x233609680bd0255 0xfd2467c0dd0259)))) (q (q (q (w 0x3841fb48d181be 0x2356083843e91a7 0x156246bc1c303f9 0x1bdc24588d98b7e) (w 0x53c09648db8d86 0x193438b866a91bb 0x1592125c16f0496 0xfda335c569068e)) (q (w 0x1b4a46fc31d0646 0xe1c17048bf917e 0x1a12470c31d0612 0x14dc2b148e39166) (w 0x239e21185d291cb 0x1272474c5370a29 0x1c7c36248eb885a 0xe4424e48ed8e3a))) (q (q (w 0x23c62da860891df 0x4a2479c0df0259 0x23de3e988f581be 0x23e609480df0fd9) (w 0x5a47dc0910255 0x21447ec8070f52 0x1f2c04887ea91ff 0x1e7404280169203)) (q (w 0x1c6a481c7cb0fd2 0x1b2c36449058c6a 0x1224484c68d120f 0x1aae37e86aa9217) (w 0x1ab2486c39d0939 0x243e33286ad8d96 0x1a1a488c62f0ce1 0xaec489c71d0e3e))))) (q (q (q (q (w 0x245e38f8678922b 0xaea48cc61110b5 0x209400b490b9216 0x202400b491b8f92) (w 0x18ac34e491d8f5a 0xb8248fc657059a 0x11b423489218716 0xd7a491c499093a)) (q (w 0x1164490492585fa 0x1cbe39786049243 0xb8423683850935 0x248e491842d084e) (w 0x11a6236846905c1 0xfc220bc4170841 0x248c41344218b66 0x24a63188662924f))) (q (q (w 0x24ae48e80871051 0x1ea44138087002d 0x24b64958479100e 0x24be23d847d1075) (w 0x2443ea492d925a 0x2443e949319052 0x24ce4988479104e 0x24d63e984790fa9)) (q (w 0x5a49bc38505c1 0x24e617087b18f62 0x41c49dc109002d 0x11f440387a9127b) (w 0x19b6395866c927f 0x17e24a0c23f0511 0x10ea4a1c4bf0982 0x251e2ed894588b6)))) (q (q (q (w 0x1ada35cc7150d71 0x1e7400b46b78e56 0x1bf439849498fd2 0x198e30286631297) (w 0x18cc333494d83fe 0x253e13888488ccf 0x118c17049518fda 0x1fb420087fc92a7)) (q (w 0x1adc36149558fde 0x255e38f871c8d6f 0x1fbc4acc27110b1 0x257622b82e092b7) (w 0x8324afc0870255 0x1a4c16649618122 0x12fc26085fa92c7 0x21cc3e4818292cb))) (q (q (w 0x5bc31586568f93 0x195e042812a8c57 0x173a4b3c0d90251 0x242415d49698b2a) (w 0x25ae042812e9213 0x4ba4b6c2c707f1 0x176c304496f8122 0x2316462816e92e3)) (q (w 0x9a414489170cdd 0x25d6476848c92e7 0x145a4bbc5950af9 0x41c09449798952) (w 0x25f6083801692f7 0x125a4bfc4790911 0x13ec23482e1072e 0x26062e785d30b3e)))))) (q (q (q (q (q (w 0x260e2d585950b95 0x261642284f11081 0x261e30e861710b1 0xc2a338c89d0ce1) (w 0xa543ca489d858e 0x227c3944989852e 0xa9c44fc6050576 0x263614a878a9317)) (q (w 0x1f924c7c2950f21 0x13724c8c77d054e 0x13224c9c2c70592 0x22fc2ac499589c2) (w 0x1e643e78016917f 0xf3c08880ca932f 0x1e9400b40bb8176 0x128442940cb9006))) (q (q (w 0x12f426085cc8223 0xb6416f84329333 0xc8c19485689337 0x267e31886fa933b) (w 0x26863e984010fc5 0x268e25f83470a91 0x269616b82db075d 0x24ea372c72b0dc9)) (q (w 0x4b409580dd01b2 0x24ee18083648e57 0xa2a4d3c03906cd 0x1e1c4d4c2a10386) (w 0xd9a4d5c0f50202 0x181c22249ad806e 0x1c1a4d8c107135f 0x14842b249b38e2a)))) (q (q (q (w 0x26de0a28128936b 0x5a4dcc2c707e5 0x1c7c33749bb811a 0x241438149bd8e0a) (w 0x91c15085750bd2 0xbfc1b349058c06 0x11140808476937f 0x181c16882d30876)) (q (w 0x270e22889049383 0x23f24e2c1070889 0x271e043808d1362 0x272607280e3002d) (w 0x151a4e5c56710fd 0x16cc43c49cd897e 0x16c442349cf8b6a 0x246a4e7c9cf1082))) (q (q (w 0x2746043808d1362 0x21c04689b1002d 0x504395876693a7 0x132a4eac7a90262) (w 0x1c1436c857907ba 0x19bc339862d0c62 0x19ce38b861e87bb 0x275e0b780030c9a)) (q (w 0x1f0441a881f13a5 0x276e0e1885293b3 0x205c3dc89d31061 0x277e38f870493bb) (w 0x21224f0c2130acd 0x212c42085850b5a 0x274c3f549e3939e 0x8024f2c7e90f3a))))) (q (q (q (q (w 0x111c22049e78386 0x16de2b685b693d3 0x9a24f5c5b912b5 0x1fba4dec575137a) (w 0x27b62d58857048e 0xf8c31686d50995 0x27b42ba89bd0e0a 0x1fbc42b818f0942)) (q (w 0x214c4f588590b56 0x27ae49789331076 0x132c382871f0da9 0xf7e1ef83e30af2) (w 0x63c1ef83dd04d1 0x161442c89ed0fde 0x24cc41d88530942 0x16ac4ad43dd925e))) (q (q (w 0x215c1ee89ea87bf 0x16b44ad43dd87be 0xf761ee83df90a2 0x216c1ee85af12b5) (w 0xf8e4e8883887bb 0x274643d85b51091 0x27442d685af1081 0x33412389bc93a3)) (q (w 0x1f1441189d2937b 0x1a1415d49eb906e 0x19743c28635054e 0x87409481ff028a) (w 0x1d144de81070286 0x204043818f11fa 0x209c4998767011a 0x9bc4f585af1096)))) (q (q (q (w 0x180c13889d10942 0xf7423c847b00ce 0x27ac2c283e2937b 0x27ae1b4835e87c7) (w 0x1a143c282a70575 0x19740948635028a 0x8743b381ff01b2 0x1d14083826f0286)) (q (w 0x204043818f11fa 0x212c4138933011a 0xf8c2dc85af13a2 0x27740338603137a) (w 0xf8e1ee847b08f2 0x19762d585af108d 0x197444685b31091 0x25442d989d8937b))) (q (q (w 0x11e423d83e30cba 0x16cc3fd43e387ba 0x22e415d49d98fda 0x87414b88b983fa) (w 0x27b60e189dd8c06 0xf7423d83e313c9 0x188430f800287bb 0x187e18e889c87c7)) (q (w 0x1886002800d01cd 0x12324f2c27513a1 0x245c36a49ef8822 0x91c263828713e3) (w 0x123420889bd0942 0x15942b384df06d2 0x17ac2908523108a 0x27ce30186c30e36))))))) (q (q (q (q (q (q (w 0x27cc32f821303f5 0x19dc33c86350c5a 0x27ce0e1818f0516 0x4ba37cc9570df1) (w 0xda41b149f58c42 0x27d608489f493ef 0x27e633e892903f5 0xd8a4fdc1071239)) (q (w 0x37430fc3670c3e 0x26ac47182ba93fb 0x83a4ffc603043a 0x27fc3ea8a01934e) (w 0x4bc0848107123a 0x52c098874713fa 0x24bc41487ad0e56 0x1da2395c4c3052e))) (q (q (w 0x1fbc39589ff84de 0x280e0f181d28e57 0x42408389a71239 0x281e38f865e940b) (w 0x27e44d54a098cf2 0x8443ea818f0386 0x1eb40848a03140a 0x26ae10987ef10a6)) (q (w 0x26ac09789fd13fd 0x130c3f7892f1052 0x216c4e083dd0e56 0x25421efc3df10a6) (w 0x19dc14482470cba 0xac107472b8fda 0x171c10e80ef0fa6 0x21140a585650e8a)))) (q (q (q (w 0x84c29085230ece 0x17ac060895104de 0x1a1438d810d0576 0x4b439586350c96) (w 0xae3f682970c06 0x3061088a03041d 0x1d9c4f289f30fa6 0x1fb401580dd006a)) (q (w 0x5c3c2829708a2 0x3d408481070202 0x275442587a91086 0x27041ee83df08f2) (w 0x59c108402b935e 0x306060810d82ca 0xf7e13782710eed 0x270a2e3c8e30515))) (q (q (w 0x1f043bd84a10b0a 0x1f143dc879d0f6a 0x26fc48d891d002e 0x1cae0e187e28c97) (w 0x192a471c2710f95 0xf7408481070202 0xac2d985b50b5e 0x20d21eec9af1382)) (q (w 0x1faa325c85708f6 0x20da4d5c7ef08f6 0x216a4e1c85908f6 0x26aa4eac83908f6) (w 0xf742d789c304e2 0xe34170402b8056 0x2796123828c87bb 0x1a024f9c18f0401))))) (q (q (q (q (w 0x14842f546338c66 0x12b422882a10a2a 0xc0441f884b0f0a 0x180c303836705fe) (w 0x16142f4468188f2 0x114415089c313f3 0x209c4ea87830b5e 0x41c08080170d02)) (q (w 0x11ec01586031382 0x17a2340c56d08f2 0x27f630184510542 0x1c6c0b3805d0d01) (w 0x1452340c6770c6a 0x9bc3b34a05895a 0x1a0634089ae9417 0x5c045808d0fa1))) (q (q (w 0x16c0b389af020e 0x283623d86811382 0x73442f81e71409 0x28340fa8201031e) (w 0xac30385b51382 0x197c2b681bb02ce 0x16c03386790c5a 0x127c28a4a058d02)) (q (w 0x278c0f38575141b 0x7d4100818f039a 0x11ec01586071266 0x91c0dd816708f2) (w 0x1c1c33c862d0cbe 0x16c033867b0c5e 0x1112317ca050d02 0x18bc4f2868181ea)))) (q (q (q (w 0x4ba317c1bb0c0e 0x2444df4707819a 0x17408381cd002e 0x12b428a81e7135e) (w 0x16d43f987eb137f 0x27043f681670c0e 0x18bc23c847b0ada 0x2834262462f8056)) (q (w 0x27f42f585bb0a42 0x1b0c38d86d5091a 0x4b431a862d0262 0xdc1b486770cf2) (w 0xd9c1b1828b05c6 0x1e1404684510542 0x174083810111fa 0x212c41389af01ea))) (q (q (w 0x11ec01586030c0e 0x18bc4de89cf0376 0x21ac4df462d88f2 0x270431685b3106a) (w 0x59c23d802b0c0e 0x11e431789cf0986 0x1f04256851e8c5b 0x132a317c60710d6)) (q (w 0x1b4c3e98679831e 0xb8c01c86350422 0x2342f583670e36 0x111c3c288fd0542) (w 0x10ec08381010212 0x146c24f8521088a 0x16cc42588270a3e 0x276426189c10c5e)))))) (q (q (q (q (q (w 0xac3018607139e 0x18be316847908f6 0x110438d84470bc9 0x24b438181070c6a) (w 0xd9c123808d0aea 0x130c26789e30fda 0x146c24f84ad0a42 0x1ea442588270a3e)) (q (w 0xac3018607107e 0x15b4316847908f6 0x12b2267c9c10c5e 0x1c6a369c16b0976) (w 0x1b4c28f47039166 0x181c4e084cf0b6a 0x18bc2b6862d0056 0x181c02e851e899f))) (q (q (w 0x18be223843a8c5b 0x19dc31a871b0bd2 0x180c30382470512 0xa2a31ac4cf10b6) (w 0x16ac4ac46778376 0x133c31a88570f53 0x268c2af820e8c6b 0x147c28a81e7039a)) (q (w 0x1ea425649a38c0e 0xd8c01c83011346 0xac497882906ce 0x1fbc42787ad1012) (w 0x161442b402b899e 0xc062d785b310b2 0x24bc414808d0055 0xa843f786350602)))) (q (q (q (w 0x4040848787123a 0x3d4267885b020e 0xc941d3402b935e 0x209a180c5650ace) (w 0x145a267c82908f2 0x18c434545178a6e 0x14dc2fc46318df6 0x1bee2d787ec8c6b)) (q (w 0x9c441147a98ffa 0x26fe12385789347 0x27062d685ab0959 0x254a4e7c11f0889) (w 0x278e21d895388be 0xbec502c93d0889 0x11ec40142fb8c0e 0x24bc2674a0d9012))) (q (q (w 0x1c165038704899f 0x10ec16382f312a5 0x1baa503c60706ce 0x7b410646eb8dfa) (w 0x7a410646fd83ce 0x181c37e85ff03ca 0x283e0d7820c8dfb 0x8440d780350341)) (q (w 0x1ec45034a11841a 0x4bc1638109020e 0x8421f7c2ff07de 0x284e0608a0780ba) (w 0xb821f7c3ef0055 0x1eb442782fb85f6 0x20b417d4a15858e 0x118c50a847b0f4a))))) (q (q (q (q (w 0x181c1f7843b08be 0x279217dc2c70056 0xa221f7c4cb13e2 0x1c7c37347a5848e) (w 0x247423d80ca8dcf 0x105c13a8764942b 0x181c21d83f308c6 0xac1b3847b105a)) (q (w 0x3942d789c31356 0x26bc0848107142a 0x26ac4ac82fb06ce 0x285e17d85af06ce) (w 0xbec50b83671419 0x181c41f89e285f7 0xd8c18e82c70056 0x285e17d84cf06ce))) (q (q (w 0x285c23c884f13c5 0xd9c1b182c7063a 0xbec267802b0c0e 0xbee1c683648057) (w 0x17fa50bc55f0a89 0x18cc1434a198a42 0x287627985629437 0x133a463c8c703f9)) (q (w 0x11024e3c02b138e 0x21c4dd4a1f92a6 0x1e763f4879d1356 0x17fa4ddc5210ac5) (w 0x11ec4174a21879a 0x268c00b4a2390a2 0x2896015879d0b5e 0x289404682711385)))) (q (q (q (w 0x2896015879d0b5e 0xac30380590889 0x289413887c4944f 0xac4d8879d144e) (w 0x1aba4e3c9c70b5e 0xed434986af8e2e 0x274c2674a25859a 0xf5423c88090f5a)) (q (w 0x1a92015c9c70056 0x208c4be46a58e2e 0x248622b89208f5b 0x125a4bec499093a) (w 0x2444cb49c78722 0x23446749d3811a 0x1f7c10e874e919f 0x28a60fa821f144f))) (q (q (w 0x17aa513c895144d 0x257421d4a2b8a46 0x28be1c58385145b 0xfe2518c4930875) (w 0x1112519c0350072 0x148c2ab4a358bbe 0x1b5e38a86d6946f 0xb8238ac2fd06cd)) (q (w 0xf1c1704a3988b2 0x237e1a288df07ea 0xd7a51dc09106c5 0x6dc2814a3d85e6) (w 0xb8251fc5630ace 0xfe2520c4130832 0x52424d4a4385fe 0x291e21582e0948b)))))))) (q (q (q (q (q (q (q (w 0x28e2524c6070875 0x16144824a4b88ae 0x293e17983f0949b 0x174a528c5df0875) (w 0x72c1084a5389be 0x295e02e844494ab 0xd9a49bc38b126d 0x296616384450246)) (q (w 0x8840e188c70aad 0x205c03389d30a46 0x176c2f08367104a 0xe443a0881b14b2) (w 0xb1c1af83690726 0x231e3018011002a 0xd9a1b0c08106c1 0xe441af4a598122))) (q (q (w 0x1d8c3ad801694b7 0xc33986928eb7 0x9144eb4673859a 0x22fc26346938482) (w 0x22fe30184e1031e 0xb820b8c171002d 0x1d40954a5d873a 0x298601983f894bf)) (q (w 0x298e24e83450931 0x2792532c4df0b99 0x11f441649e59412 0x247c0b74a67907e) (w 0x126c1918498923f 0x29ae1e485f894d3 0x29b6403847d1005 0x29be22b845905c2)))) (q (q (q (w 0x29c6418847d1085 0x29ce3a2847d0e85 0x29d63e8847d0fa5 0x29de422847d1065) (w 0x29e63e5826f0eb9 0x214a255c4bb0955 0x1f5253dc83108f6 0x122a53ec7d108f6)) (q (w 0x1b2c37f4a7f8706 0x2a0e2d983f49503 0x15ea469c41711a5 0x25a2542c43f079a) (w 0x117421f49698b56 0x134626886d2950f 0x12b2544c8af090d 0xea2256c5b30b6a))) (q (q (w 0xb5c24b849902aa 0xd2c2a34a8b85b6 0x2a36291850a8a8f 0x122a547c4f10ad1) (w 0x173235bc3e90d6e 0x109c1704a918b5a 0x137c2b44a93885a 0x10945234a958426)) (q (w 0x29761cb8a5c948f 0x15a42b181ed0a8d 0x15942a182e0952f 0x175c2fc4a99933a) (w 0x29c01480449537 0xbf41fc40458156 0x283e5078210814f 0x4b254ec53d0a29))))) (q (q (q (q (w 0x2a043644a9f8296 0x2a0604083628d93 0x2a86271837f0aa5 0x51c551c1010255) (w 0x1d40a58124954b 0x2a9e1ba8552824b 0x1812554c36f0915 0x11445444aab8e5a)) (q (w 0x1c7438f872c955b 0x179438fc6050e3b 0x1a7634e82cc8e5b 0x135a557c71b0bcd) (w 0x252c36c4ab18072 0x1f7c27084c50c0a 0x244e48985ea8db3 0x4a24a5c55b0b95))) (q (q (w 0x22ac2424ab38262 0x1b2c35e47298e52 0x181438e85ea8d7b 0x22ae0a783a88e3b) (w 0x1cd255ac14d0931 0x18141468ab78c66 0x1e643e7893c851b 0x1f3c3cc8a04927b)) (q (w 0x2ae6098812a940b 0xfd233ac6910ce9 0x2a2255dc3f1006e 0xcc1af4abd8282) (w 0xbc1b34abf86c6 0xa22560ca4305fe 0x17743044ac38542 0x154c3648484958b)))) (q (q (q (w 0x2b260a68128958f 0x2b2e55d830907e1 0xc2a566c0810e79 0x155a185c35f157e) (w 0x106c24b4acf86ea 0x229e45688a695a3 0x1812456c94b092d 0x138426248c19182)) (q (w 0x2b5627c85d295a7 0xc1a34bc6970599 0x2b5e26a84d70072 0x22f626a88bd09b9) (w 0x2a6a56cc4f10b95 0x1e644e44adb8b2a 0x116421d4add8f9e 0x2b860d9850095bf))) (q (q (w 0x16a234dc69b0599 0x16a62bd858104b6 0x13ba571c1df0a65 0x2b9626284cb034e) (w 0x2b32573c41b1595 0x36c3ae4ae98286 0x2bae1fd841107ea 0x5a394c7290c09)) (q (w 0x272409680fd00f2 0x23dc3be873d01fe 0x1e64098813b0286 0x173a3ccc3d50f9e) (w 0x2adc30249c98852 0x2bb645387de956f 0x1f6a36cc6d90fb5 0x31c1e94aed95da)))))) (q (q (q (q (q (w 0xf4e22b843a818f 0xa22577c45f1535 0xf1c24e4ab7956e 0xda43944af18936) (w 0x2bce2348a9a8e53 0x225a57ac3450875 0xbf41f8489785d6 0x2be6278856295ef)) (q (w 0xd6257dc4a90a29 0xb243694afd85c6 0x134616384d08da7 0x67a255c16b0955) (w 0x13042d2419f82ca 0x169e26085a68b4b 0xc12257c16b095d 0xb1c1834305858e))) (q (q (w 0x7360b381cc860f 0x74a0e7c167039d 0x59c0e841d382ce 0x6860b281a083a3) (w 0xc22127c169049d 0x13042d14309858e 0x9360b4824c8b47 0x15120eac16703a9)) (q (w 0x12f42804545897e 0x141625e85048a03 0x140a2a4c4bf0a91 0x21c4e94503897a) (w 0x27060b589c093a7 0x25e2501c1671405 0x5ac25649798bba 0x2b662d68ad8895b)))) (q (q (q (w 0x71a053c5b5014d 0x12e42c841c782be 0xcce16083328b23 0x13b2198c2c10661) (w 0x12d427744ed896a 0x164e25c859289df 0x6522c7c4b90b1d 0x12dc29a419582ba)) (q (w 0x14c625b85308a6b 0xed21dbc2c3076d 0x5740cb43b58586 0xbc615f82f0832f) (w 0x128a252c1630949 0x58c25344a382c6 0x285e25f8a16894f 0x238252ac08514a9))) (q (q (w 0x43450848e1858e 0x1eb63e287ac821b 0x29fa4fac08713e9 0x177c5424a118c32) (w 0x2a162d68ad494ff 0x237a125c1610495 0x11ac54548df92da 0x1ade23c86b69517)) (q (w 0x2602563c619158d 0x18444c549819332 0x236e30b88da9317 0xa313c6270005) (w 0x188c00146298c52 0xe31280028c47 0x5ba013c637004d 0x193c0b746258c9a))))) (q (q (q (q (w 0x1936328816e8c6f 0x5ba327c65302dd 0x1a54166416f8caa 0xb3634c82cc8ca3) (w 0x181218dc6a30635 0x1cc430246538e6a 0xc6e365831a8c0b 0x1b32013c691004d)) (q (w 0x1c5c31d46558e2e 0x190e38b86428c77 0x1962322c7170c89 0x1c6431146598e2e) (w 0x18de38c86368c47 0xa328c7190ca1 0x1c3c32640038e1e 0x1a4638786968c9b))) (q (q (w 0xb32327c6f50c9d 0x1b0431f42cd8dea 0x192636086488c7f 0x1aca34ac6c10d4d) (w 0x1b0431346978d82 0x1a66360869a8c4f 0x18a231cc6830c71 0x59400b46298d06)) (q (w 0x5d60ba801682cb 0x5a0b5c16b002d 0x59c00b415b82b6 0x5a60b4801682cf) (w 0x5a0b9c173002d 0x1f0400b46838f6a 0x1a8e3de80168d37 0x5a353c77b002d)))) (q (q (q (w 0x1ee400b46b38f8a 0x5e39d80168d83 0x60a004c0090305 0x4c0c1400f801e) (w 0x60e3d081828027 0x128a252c2c50949 0xb1425344a3858a 0x129625984a4894f)) (q (w 0x129a251c4b30945 0x203c3d844a78966 0x12ae16484aa8d97 0x2702257c4bb095d) (w 0xb2425646cd8592 0x5ae164816a895b 0x60a0adc79f02b5 0x24bc4994183901e))) (q (q (w 0x1c3e1a38a168deb 0x1a0a38bc5e10875 0x207c34d46839026 0x1a8e40d86a28d37) (w 0x1aca353c7810d4d 0x205c36046b39046 0x5e3a080168d83 0x15a238cc2e306bd)) (q (w 0x27340f681770a06 0x177c1e94503947e 0x1cc63e787d905c2 0x5a6007800902d1) (w 0x1cd627284e7123d 0x294239dc8c10aad 0x53421b477b88b2 0x1cc63bd87308f43))))))) (q (q (q (q (q (q (w 0x4aa3bdc53f147d 0x1f6451647b181ea 0x7b44e647b58f9e 0x15123dcc5630ad2) (w 0x155a2a2c5fd03e2 0x1ef61b48393112a 0xaea152c2a50c55 0x2b623e0c8951322)) (q (w 0x18c415d47c58b2e 0xe4c44a87bd052e 0x244e48982ba8f7b 0x46405c825d0191) (w 0x126a05cc129022a 0x326237839902aa 0x179a08cc05b03a1 0x18a435a492f8df2))) (q (q (w 0x4c00489969267 0x6fc48f49c1801e 0x1f7c291871c942f 0x13c454b471d8fba) (w 0x14841098912945b 0x2b5627885630ad2 0x227a39dc5230e75 0x53c0a48991144e)) (q (w 0xc0c1fc4aff8262 0x1f1621287c49603 0x1ae03582ed06b1 0x159a176c5210bc9) (w 0x255c10985eb0a42 0x2572581caab1316 0x14524aec7cf0fb2 0x79c2a44b058a42)))) (q (q (q (w 0x2c1e28a851f0a93 0x592584c0d107cd 0x1a643704b0b8062 0x2c3e31486e2961b) (w 0x2c4629886990de1 0x1d72589c0790259 0x19c1b34b15829a 0x23ce0a688f2962f)) (q (w 0x1ef258ac27f1629 0x271c3ef87bd8a46 0x257458a84989633 0x3340964b1b8fc6) (w 0x14b448f4b1d80ce 0x2c741f44b1f8a5e 0x9fc3f14b1d86b2 0x2c8e49e843c9643))) (q (q (w 0x2c6c2138b210eb9 0x2c6e3e787d905c2 0x154a590c8c10aa5 0x257424c4b258a46) (w 0x1f641708b1b084a 0x15142fc4b278f9e 0x125c4558b268a8b 0x1f64170842512ba)) (q (w 0x17e2455cb1b0f9e 0x13c456b4b278b3e 0x1f4c17584c49653 0x13c43ed8ae70942) (w 0x1cbc36b85d309be 0x1f442f087dd1156 0x1f6417084250c0e 0x1cc43f08b1b0f9e))))) (q (q (q (q (w 0x1f743f28b190f6a 0x125c09885e10bb6 0x10944ae87b50932 0x1f3c3ec82e11636) (w 0x2a140cf84d68f6b 0x2b2c55d84af09e2 0x16bc1d4843b0bc2 0x12643988a75029e)) (q (w 0x1f641708425092e 0x1ef43f247318f9e 0x10ec2f085db0fba 0x1f7c24b84990262) (w 0x1ed43988425138e 0x1f64170895d1636 0x97c2ff47318f9e 0x17fc12f85a48f6b))) (q (q (w 0x1f644e047bd8bf2 0x11cc23a82e09157 0x1bca23ac5ff08e7 0xf1c535495d8c56) (w 0x1792535c7bd1383 0x1e643ae4a758a46 0x17a40f085309633 0x137c4dd45318bca)) (q (w 0x2c624ddc5c10bca 0xc742b14b198282 0xc942b24b1b8642 0x12a42d44b2b8ace) (w 0x16422d4c5dd0b62 0x10ea2c8c5c104ae 0xce41aa4b2d8bb6 0x6c3144b2f867e)))) (q (q (q (w 0x2cc61ac8355009a 0xf941f480b1076d 0x2cd62238b2c9667 0x2c41db8b310d69) (w 0x1102598c3e507d2 0x2ce63be8b378202 0x17843174b3b88a2 0x1a4435f8454967b)) (q (w 0x15cc05b83b488ab 0x14e428a46918aea 0xd5402683328d7f 0xd0c5714b3f86b2) (w 0x2b8e27085530ab2 0x2d061a183390a15 0x1b8a5a1c13b0ef9 0x17843044b458c56))) (q (q (w 0x2d262ef8608968f 0x23b42434b4b8b66 0xfec4684b4d8bd2 0x14c2468c4110eba) (w 0x67a298c6990de2 0x234c26d86f1835e 0x118c17c84f31656 0x1f3c2da871712a6)) (q (w 0x145217cc5370fb2 0x176c29b82f90da6 0x1a4405b893285f3 0x16ec0c985730aea) (w 0x1f2c26284cb008e 0xfc455d82e3132e 0xfec3cb87cd15d6 0x29d205bc4090802)))))) (q (q (q (q (q (w 0x1e409344db8b0a 0x135a469c0dd0202 0xfda499c4dd0642 0xfc253ac5b50606) (w 0xca44724aeb9636 0x14dc5758b4f8646 0x38406d899695d7 0x38652e849a81b7)) (q (w 0x10fc2bf80f51281 0x16c4304457f8bbe 0x227a5a8c5df1283 0x2c142f24b53852e) (w 0x1df444a898a960b 0x2d5e17583e896ab 0x1cf43be81370f81 0x228e2d888a28f83))) (q (q (w 0x2d6607084130931 0xfc25adc5e115bd 0xe5c3984b5d863a 0x1f8a5afc497073a) (w 0x13cc3dc48e391c6 0x1c4c4dd4b6185aa 0x3345ab49bb92ae 0x2d8e315870c96af)) (q (w 0x25fa5b2c5e1087d 0x4ec59c4b67920e 0x16b43044b398bc2 0x4b403c893c96d3) (w 0x15bc1f580cd0252 0x1cf4370814b15ca 0xdac1bb86990a62 0xff41ff84890eba)))) (q (q (q (w 0x1b5c4ab89070806 0x2aac3998a890d72 0x2da43ed82eb0e5e 0x16e43e687d70a96) (w 0x14c62f0850711c6 0x1f7c1ba8b670e65 0x17845b445318a62 0x119423082e096cf)) (q (w 0xd6424183e888cb 0x4ac0948067019a 0x1aac09d877d0202 0xbac39786050d72) (w 0x4c44718b670fb6 0x1f843f284470a62 0x147c1a585488a63 0x14c438b45498a2a))) (q (q (w 0x160c54845318faa 0x122436289570bd2 0x71a56acad506d2 0x29d25b5c64d0cb6) (w 0x13c456a4a7581ca 0x2db6457848895ab 0x238c5b7c5af168d 0x1cf2298c5310fa6)) (q (w 0x2b743ae8075027e 0x1f4c09488f70256 0x2aec49e48f78262 0x238a5b8c8f715bb) (w 0x17844744b7396ce 0x2cfc352896296eb 0xffc175833916ef 0x225e1e08375112e))))) (q (q (q (q (w 0x1f4c2d78add16c9 0x122424583fb112e 0x241c5ba87df06ea 0x1b4c30287330d56) (w 0x1f343eb8b730fb6 0x225e59c88e30a0e 0xdd43ef84fb11c9 0x4ec2444add86d2)) (q (w 0x1df4399890715ba 0x225c223895308ce 0x238c3ec87cf0a62 0x2c3427645318faa) (w 0x6ac18c8449089a 0x154c2ab84890916 0x1814399899f120e 0x225e3ef83750a46))) (q (q (w 0x1df43f289911605 0xda459d8b3715bb 0x12241ba87df0fca 0x1f9439989071676) (w 0x135401c8b229673 0x12bc47184f109ae 0x130c44b86070f9e 0x238c2dc87cd0fae)) (q (w 0x225e3f287dd0faa 0xbac4cb80e30fa5 0x4ac572802f00ea 0x1a640a386e10252) (w 0x1f5c22884490efa 0xdac1ba836f0f9a 0x1d72591c3770e7a 0x38c06c87d30806)))) (q (q (q (w 0x4ac0178075132e 0x51c56e4b3b8252 0x16e45918a891676 0x1cbc36b87e511c6) (w 0x1cf41ba87df06d2 0xa845814add86ee 0x2b74080877d08a2 0x1f941b483750fbe)) (q (w 0x2cee080843c9647 0x12245b2c4510efa 0x128439989071646 0x1f8459c88970fb6) (w 0x1f9429887dd0faa 0x2c8e59d8b42912f 0x4ac59cc06706b1 0x1df426a810105c6))) (q (q (w 0x2d0e098813b09e2 0xd6449e80670255 0x135c26a82e30072 0x1f7c291855309be) (w 0x4c4355899f1686 0x1f5459188969687 0x2c8e01c819e912f 0x13525b9c5db087d)) (q (w 0x1f2a591c4d71646 0x2cb444b4b79848e 0xdd451687de912f 0x12225bdc7d906d2) (w 0x181439989071686 0x2dec47185ad0fba 0x2d0e3f2844711c6 0x4043be8b791585))))))))) (q (q (q (q (q (q (q (q (w 0x122456e8ac381ea 0x241c55589170fca 0x2d5c0944add8e66 0x4ec3be810111ee) (w 0x2ce25abc1310906 0x4c447b812b05d6 0x1aac56e8b571586 0x2aac30286b9122e)) (q (w 0x2d0c3ed84a10e5e 0x2b0e22387dd0fca 0x175256ec3fb0b9d 0x13ec2b18b398be6) (w 0xda41ba83fb0fbe 0x238c22384891512 0x1df409d8733120e 0x225c561895308ce))) (q (q (w 0x1f643e78531095e 0x2bf2298c7d50fc2 0x225e09783f700ce 0xb8235fc5e10d7d) (w 0x10541704ac389f6 0xff42424415883e 0xc7c56b4afd8892 0x10a41704b4389aa)) (q (w 0x16b42e94b578862 0xd1444c4b7b89e2 0x13ec2e94899878e 0x2dfe29c856296fb) (w 0x10fa5c0c4f70ba5 0xa5c15d41038206 0x5240a78b549707 0x1f7c24c87e50262)))) (q (q (q (w 0x2e025aac53116be 0x53453c4b5f8b5a 0x1cc42a48a79921a 0x1cc45af86d308b2) (w 0x238c2988b5508b2 0x2e06150871c96bf 0x1df422387e514f2 0x2d5422c873108ba)) (q (w 0x17845af4a798a62 0x29e6298894714f2 0x2d5639789b30ae5 0x1f3c3ec8adf148d) (w 0x2b7e29888e314f2 0xdcc172803d0635 0x19ac315869d09be 0x88c113827708a6))) (q (q (w 0xa9c4c58b030426 0x53c3be873d15fe 0x1f5c24d81310292 0x1ccc19a87970f9a) (w 0x137c26a403d8fca 0xbac29187db0aa6 0x297458e87df05c6 0xfec01e8369092a)) (q (w 0x10943e787d9148e 0x22a437b842f0eba 0x1f7439986bd0d5a 0x1f94471841b0fa6) (w 0x12bc22c8adf0c0e 0x1f3c3ec8a4716b6 0x2cb429888e314f2 0x14c453c8a4708b2))))) (q (q (q (q (w 0xf647187d90f9e 0x8ea18dc4fd0ba5 0xb6c398437383c6 0x29745bf453185ae) (w 0x2b7e5428b2294f3 0x15aa57fc5ab0c11 0xa5c56a4b03846e 0x2c761918b6095ab)) (q (w 0x2b6a5afc34b0875 0x2d7c20a4b7f88c6 0xdd45924b858bbe 0x2e262ef8afe970f) (w 0x2dfa01ec03d11c6 0x17ea5bfc415170a 0x116c24b4b858a82 0x2040a3812a9717))) (q (q (w 0x2e3e2a4843a971b 0x15525c8cae906c5 0x1f7c38e8523056e 0x2e4e29c82e0856f) (w 0x1f425cac2fd09a9 0xda4544803d1722 0x2e4645486c3090a 0xc2a5cbc7d507f6)) (q (w 0x28125ccc35f063e 0x79c0e64a05957e 0x1f6c25084c49737 0x2e761af892505c6) (w 0x8b611686370cd1 0x137c2788b250fbd 0x2de42bc466995be 0x1f4457b87d2964b)))) (q (q (q (w 0xf3438b4b9f807a 0x2c262018b089743 0x16345d1c2290c55 0x15542f2869d03ba) (w 0x1f7c38e852306f6 0xff456f84df09e2 0x1e5c3e687d707fe 0x22a437b86690e36)) (q (w 0x13c415b41dd8fba 0x7745448adf09be 0x1f943ee88a90dee 0x2e7c5a384af12e2) (w 0x2e5c3f087d50f9e 0x1f745298b9c83bb 0x2dc424442b78fc2 0xda415b46698fa6))) (q (q (w 0x1cbc36186d70cd2 0x1f443e98b471152 0x1c6426242b7807a 0x1f442e984df0cd3) (w 0x1cbc36b84a1007a 0xb8238ec7e10fba 0x2b7e2ed8953164e 0x1c763ed8b470e39)) (q (w 0x172c2c18b790ae9 0x2c941eb84c509be 0x26cc38e8369090a 0x22a439786c30dae) (w 0xadc5a387dd0942 0x1f843ea81dd0fb6 0x160c2e841dd972e 0xf450287d0856f)))))) (q (q (q (q (q (w 0x1c764c889128ba3 0x732489c5830ba9 0x14540f3836300b6 0x233c44e49918a3e) (w 0x2254574838f06ce 0x122420181310eba 0x267c3618557090a 0xf43e886051152)) (q (w 0x1f7c1b485af0fa6 0x145429088958b5a 0x281630387d90d9a 0x156c1708ba10ba9) (w 0x26441a38a05071a 0xf43e887cf0a2a 0x7743ec86cd0c0e 0x2cda502c7d5172e))) (q (q (w 0x4e439e4b2588ce 0x254c233838f0efa 0x225429187e50876 0xf43e887d90f9e) (w 0x1b0c1b484890c0e 0xe3e3ee87df1152 0xe3c1ca81430e79 0x1b0c2e883690912)) (q (w 0x7743038a051152 0x7763ea803d0fa2 0x1764170853d0f79 0x1b144dd86c6871f) (w 0x225602d83628ba3 0x14dc5a789c10865 0x26ee17a835e8867 0xda41c18acd06c5)))) (q (q (q (w 0x138428a8521158e 0xfdc06d875c940b 0x17a206dc3fb0822 0x140cf48ed91da) (w 0x176c4e040db81b6 0x17042c28af70fca 0x156c1c3871305c2 0xc9424288bd0d8e)) (q (w 0x6cc06d892506d2 0xbf45ca84dd09be 0x7743f187d50fb2 0x1f3c5a384af0fc2) (w 0x1f9206dc03d0fa2 0x22a438d84db12e2 0x121a26dc7dd0fbe 0x1f942c285d115d2))) (q (q (w 0xd8c26d86090bb6 0x1ca43f0803d0fa2 0x1f8c3ea80db1342 0x23da06dcb4703ba) (w 0x2a241af82ff127a 0x136e1ea803d0fa2 0x174634f837b0ca1 0x1b5c25080b709b5)) (q (w 0x1f8c3ed872f1366 0x234424240b78fc2 0x22a436180b706d2 0x75c28640b78fc6) (w 0x6940b785270aaa 0x161c2c484c70d32 0x2bb4270837f06f6 0x1e5c3e687d70fbe))))) (q (q (q (q (w 0x1b5c45486f70942 0x1f6c55586e70e5e 0x1b1e4f5848489b7 0x143419b80530ce5) (w 0x13942b185210a16 0xec41d9802109be 0x132c1f283e9098a 0xda426d86c705c6)) (q (w 0x2dc3e989a1090a 0x1f443cb87cd0fae 0x22a436184a1007a 0x1cbc36b87330d7a) (w 0x1f8c3ed8aab0dce 0x1a7a010c7e10fba 0x174417840b78ca2 0x36c01044db8912))) (q (q (w 0x860ee87d5168e 0x1f7a06dcb191511 0x1f6c01e87d1140a 0x17461b4899089cb) (w 0x181c3ec84ad1321 0x161447487e48d8f 0x145417687e48e53 0x1ca413a875d05f2)) (q (w 0xda424286c512ae 0x16d427287cb0d8e 0x1f543f081dd0fc6 0x8430387d9095a) (w 0x2e8a176c03d0fa2 0x174424444e5844a 0x2c6424445d18f32 0x14842a986ff120e)))) (q (q (q (w 0x13844c8851506d2 0x181c01e87d10fbe 0x16d43ed87d9095a 0x1f8c2c28b048d8b) (w 0x1c9448385d08d8f 0xf43e887e50d8e 0xbe43ec84ad0c0e 0xbb436284110eba)) (q (w 0x1f543f081dd0fc6 0x1e6426d42ed8042 0x1b6427084c7004a 0xf43e687d70fbe) (w 0x22a436184a107aa 0x1024206872f0dae 0x1f6c06d84110eba 0x62c26342f98b6a))) (q (q (w 0x98c263418b89ce 0x36c36b85750b7e 0x1f6c250872f1366 0x1cf226dc7cb0b6a) (w 0xd9c1ca8067012e 0xcdc19e81d706be 0x14ac01f850b0a1a 0x1a8432886370c72)) (q (w 0xb8c01282f10d3e 0x16242dd84c5098e 0x104417c818b09b6 0x1b9c06d840d0812) (w 0x1cbc55586410dae 0xbb43ee84a11152 0xf542da87cb0fb6 0x1f443cb87cd0fae))))))) (q (q (q (q (q (q (w 0x7743f187d5007a 0x2e42010c0210fc2 0x1f540ee80211342 0xfe129824a8043) (w 0x25e34c870b0b1d 0x182206dcb490041 0xc941af418b8bae 0x94e5b1858e83bb)) (q (w 0x96612c83c3012d 0x1792176c5970af5 0x77212cc5eb04b2 0xe1c1ee41dd8642) (w 0xe3427d87b885f3 0xb54185433d85c2 0x2d3c4e082e087bb 0xc7c1af44db8a6e))) (q (q (w 0x14ae1c68a3c89cf 0x238a2ddc38d06bd 0x8601080db0b56 0x2c8a06dc6990e15) (w 0x2a142e8c5ad09e2 0x842238b648bcb 0x144231cc7d50fca 0x177c0814641838a)) (q (w 0x1a7e2da8af68207 0x1a8626a83291179 0x1b1616d853f0f79 0x18e2363c3fb0d3d) (w 0x860108447165a 0x18aa31cc10713a5 0x26ec17046d984f2 0x1c962238b3a8dff)))) (q (q (q (w 0x49a394c39506c5 0x24dc522479781fa 0xf43e880210a62 0x8422e87cf0fb2) (w 0xd8c31c843c8f33 0x14c449b8a4108b2 0x1f6401e87d10042 0x139c39847bd8f9e)) (q (w 0x14c449b8459117b 0x1f6401e87d10042 0x53c3e048d18f9e 0x1e6401086530d1e) (w 0x24dc468849b0fbe 0xf43e880210a62 0x22f23e0c7cf0fb2 0x1f3c3ec8531126e))) (q (q (w 0x26c0d7823a917b 0x158c2b484d70a86 0xd8c22c849b09e2 0x10ec25786070f42) (w 0x11641858b5b0936 0x1ef43e088bd05aa 0x1f440108531126e 0x15b43e787d9007a)) (q (w 0x1ef62f08b8e8f43 0x1e643be86d31702 0x24dc24b84470ada 0x1f443e787d90a62) (w 0x1f943d08021007a 0x125c22c87311376 0x1f6429889370f42 0x8401e87d10f9e))))) (q (q (q (q (w 0x1484109871c8f83 0x1f9427d85630ad2 0x1c7458a87e28e3b 0x111c22c87310f82) (w 0x1e8424e84970262 0x1f440108531126e 0x1e643e787d9007a 0xd8c31c84448e3b)) (q (w 0x1f3c3ec8531126e 0xf43e880210bbe 0xe3a01ec71d0fc2 0x251c01e438f88d2) (w 0x16842e740218042 0x14c61e682e0807b 0x18e62fc88990b95 0x127424d842b08d1))) (q (q (w 0x16762ce85fa8e3b 0x158a398c6330515 0x823ccc2e10696 0x13c426a47a18c3a) (w 0x18444a387e48f83 0x863d087d50042 0x271a3d0c385148d 0x17242b147d188b6)) (q (w 0x4aa2e4c53f0bf2 0x234603a88bd8212 0x2e32471c3c90b4d 0x17744a048e98202) (w 0x2646084844491ef 0x1d7a4d0c0fd1291 0x41c48149bb81be 0x281602e816693d7)))) (q (q (q (w 0x1ff44aa84111375 0xa9c3ff49bb88fe 0x2b3615085ea958f 0x13a627484eb163d) (w 0x28da275c0ff1341 0x95c2f449a18c62 0x8643124ae98546 0x171c5c14aed842a)) (q (w 0x11ac1704af7852e 0x8640b74b0588de 0x3c4a44b15842a 0x1dfa58cc7f30026) (w 0x2b1e237846d158e 0x1bc2593c3770e7d 0x2c62378c031040e 0x1ec1074b198012))) (q (q (w 0x41c06c812e80f7 0x2d8e0448366966f 0x2d9650781a10421 0x28e25b8c0390421) (w 0x16144764a39878e 0x109453c8a4691db 0x2de62ec85fe94f3 0x18225c0c5d90c69)) (q (w 0x18225c7c5670a26 0x5240954b918bb2 0x2e7e0488364972f 0x267206dc0db0b21) (w 0x1fcc58c4591846a 0x16b42da89549633 0x104420187a89747 0x2e9626981a08f53)))))) (q (q (q (q (q (w 0x2ac0dc832b0089 0x7a40f685fe808b 0x6cc0d040ab8c0e 0xcae0f485668373) (w 0x1f2c480807f164d 0x45c0f780629203 0x108c3b44063822a 0x278a08bc26f12b6)) (q (w 0x1c0c51541ef8bb6 0xd92381c2a11352 0x287a03ec2ff00fa 0x25d451549e38bb6) (w 0x199c0fe49758706 0x267c1158a36943f 0x180c1bc8a2b0e46 0x111c03f87471262))) (q (q (w 0x111415085e114f6 0x11943c389e313aa 0xfe418f8107087a 0x285401580e307ea) (w 0x7d437a808b010a 0x1c8e404884f0122 0x1c8c42a8a2d12b5 0x111421e85e111be)) (q (w 0x213c404810713c6 0xfe41fa831f0612 0x21450a802b01c6 0x22c0fa86f50122) (w 0x15a433583a68deb 0x38c083812e8e47 0x24c65a380c091bf 0x2854516c02b1466)))) (q (q (q (w 0x1bd426788df0212 0x171e2e382ba964f 0x2e9e4d580df13fd 0xac3044ba9899e) (w 0x2c9c5d4812e9757 0x52c1d74b278dea 0x13344e6856501ce 0x2274106820f0392)) (q (w 0x93c1304ba9863a 0x8cc118800f0562 0x21625d6c0a3134a 0x1fbc0dc85cb04ea) (w 0x2ea406f82fd0ed2 0xf341e78bad041e 0xd1444c846508ee 0x17842ef85db087a))) (q (q (w 0x28ec095831d088a 0xac48e810914b2 0x2c9c37a8809109e 0xde01b8a589753) (w 0x2d940d0817703a5 0x174c4ac4bad8182 0x226444e80c1099a 0x111421e831d0bc2)) (q (w 0x2f43f78a591476 0xdc5d4800d01c6 0x1bd4404884f0056 0x96c1264ba9964e) (w 0x2962126c5810af6 0x247412dc9310072 0x2ea40978109020e 0x1bd659386f50056))))) (q (q (q (q (w 0x24c65b2805d1759 0x2852593c5290bcd 0x4b409580e50212 0x25ea5d4c4cf11be) (w 0x22c50a8bad81c6 0x2ebe2678ba9010a 0x275a5d8c31f0611 0x145164bb383b2)) (q (w 0x11ec0458479104e 0xa543c14a2d8dea 0x2ede1378764976b 0x1740978bb981be) (w 0x209c46f82110196 0x28b437a847908f6 0x9c421189c29777 0x11e423d882702b2))) (q (q (w 0x2ef4232843c977b 0xc7c23d882d141a 0x47c09083f907ea 0x209c0158bbb00fe) (w 0x2ebc37a847908f6 0x4240838a149777 0x8ac4d08b82942b 0x4c430183831343)) (q (w 0x2ef43918832977b 0x275422285e114f6 0x1d0c18489e3099a 0xfd403f8207063e) (w 0x59407188df07f2 0x11ec413882d0056 0x2ebc50686f508f2 0x81e5168a151776)))) (q (q (q (w 0x209a184c4670881 0x21409784791772 0x11ec5168a15040e 0x10f2103c9ab0dea) (w 0x15844224723868a 0x12bc42589a109ae 0x1d1422285df0bb6 0xac301889d1086)) (q (w 0x4409886f508f2 0x295452c831d06d2 0x4ac51d820f0146 0x1fca506c2070122) (w 0x564232876d04de 0x28c50680df087a 0x244097812b041e 0x296451d831d0022))) (q (q (w 0x9fc3af4a0d840e 0x2ebe1ef87fd145b 0xbf41f681b90ba6 0x2964048812f01be) (w 0x13342e9894e9773 0x1fb4073889d01d6 0x28ec18e8a0d1772 0x11e4015800d14b2)) (q (w 0x244095812f0dea 0x176c22240e7840e 0x1d9c13787ec929f 0x39c47e80d9141b) (w 0x11e41038091025e 0x59410846f58dea 0xb1c52c4bb982ce 0x1bd446f8bb89777)))))))) (q (q (q (q (q (q (q (w 0x81c5dd809101ce 0x81c048812f006e 0x2ee4015825a81cf 0x39c0848bbb020e) (w 0x2962073c2070122 0x21c1b3420785fa 0x13740d9819e84b7 0x70c0fd419f89aa)) (q (w 0x2ef6072812c8deb 0x2efe14a81370575 0x27ea08bc1170fdd 0x17844ed49fb8212) (w 0x4a406c89fe93b7 0xd44046892b0fde 0x24ee046893a9257 0x23409680dd13fd))) (q (q (w 0x4aa5e0c7ef13f6 0x2982495cbc11256 0x133c0158a150246 0x2f045d381289783) (w 0x24ae49584cf1752 0x28260fe8a09050d 0x14524f2c9e503f9 0x9a25cdc51f1736)) (q (w 0x19c60c789f30ce2 0xac4138a611429 0x48c495847b08f2 0x2e9e07181288247) (w 0x2f063b380e30eb5 0x246a5e1c2fd09b9 0x25cc5e2c9710542 0x2a8c07a86a7048e)))) (q (q (q (w 0x26b447e4bc78256 0x4ac0968109020e 0x1d9c09f89dc9793 0x24b4083812901b2) (w 0x19c040808d0e8a 0x210c42581c31792 0x11e407384cf0fa6 0x2eac2ed85e11256)) (q (w 0x1a0c17e819e925b 0x3343ce82470ce2 0x5ac03380e70056 0x1b040e185df0d36) (w 0x23404389d30bc2 0x19c65d5892d175a 0x3d43ce821d13c9 0x1a6c0e186710252))) (q (q (w 0x20404686c1002e 0x177c2f089d3010e 0x19c5d5892d175a 0x1e72091c1230ce3) (w 0x48c09480df176e 0x2eb4495847b0ce2 0x63c3414123925a 0x252434d82fd178e)) (q (w 0x334072899706ce 0x2ea4095812d0212 0x177c4968bad0246 0x48e073802b1756) (w 0x128436085e10a3d 0xa2433e88b50996 0x132a338c16b178a 0x12841f7467d93e2))))) (q (q (q (q (w 0x91c33843ef8386 0x177c1264671831e 0xbf433886828f3b 0x1e7434d83f905c6) (w 0x1a9c0b581671292 0x4040848107127a 0xfba338c96d01ea 0x87c3ea43ef831e)) (q (w 0x6244eb492b81ce 0x39c338492d8322 0x19c60158123023a 0x245615389151455) (w 0xac08e8a430ce1 0x24bc2aa46718246 0x174c2e784df0b06 0x24f63388444925f))) (q (q (w 0x2de15f80b705e1 0x1dc429085e10a39 0x7ec51585eb0376 0x1a1434388a512ae) (w 0x180c14b821f0576 0x1d7451a86d3031e 0x48c09880e704de 0x10f2178c0df0986)) (q (w 0x4bc178851d888e 0xd141d742f18ce2 0x27761378778875f 0xbc4338812f01be) (w 0xd9c1f6892e85e3 0x87c13f87fd052e 0x1fdc3ff85230c06 0xac06f875f168e)))) (q (q (q (w 0x4bc17880e70f96 0x19c44a742f18ce2 0x277c2bb42f185e2 0x22fe11088be925f) (w 0x217a4a7c66703f5 0x279625d84bd172a 0x37c3b7826f0fe9 0x19c4178812f0e2a)) (q (w 0xb1425989d685e3 0x290e137877293e3 0xa1a5d4c0df05e2 0xa8425082470cfa) (w 0x2244441888d0e56 0xa1a5dbc87b0cfb 0x173c5db4bc5848e 0x2edc2e78792976f))) (q (q (w 0xf34073802b04ea 0xb1c17188e108ca 0x11dc089805e91c3 0x39c0bf82df039e) (w 0x29345db41138246 0x1de43b887570942 0x2ea4470876f0eea 0x2d1c072871501be)) (q (w 0x176c2ef802b01ce 0x11941f682e3088e 0xd8c1a282e1079a 0x24f41b382c705e6) (w 0x275a470c671087a 0x86c03480b30486 0x8044d48287042e 0x1b74333863303f6)))))) (q (q (q (q (q (w 0x1284150873f0996 0x1ffc3bf83950386 0x1fe43fa87f70ff6 0x1e6c3f387f10f96) (w 0xb8c2ef871511c2 0xd140898465008e 0xbc45a385db06c6 0x19c421e802b01ce)) (q (w 0x24f41b382c705e6 0x90c29489d680d3 0x26a4143850d0166 0x1b7436a86330dce) (w 0x27ba10bc2a10386 0x137c2e987fd11da 0x12841508217098a 0x1ffc3bf81910312))) (q (q (w 0x1fd43af87f70ff6 0x1fbc3f387f10f96 0x4c4073802b0c06 0x85e0ae84470246) (w 0x1d7413a85cf0fc5 0x173c43d421b831e 0xa1c33f890713de 0x1e2c0e182470542)) (q (w 0x1dbc43e887510f2 0x180c10d88510fb6 0x48c09880e70056 0xb841e68069042e) (w 0x37c023811308ca 0x177c0158b470e2a 0xb1c17184470bb6 0xda41b383ed05e6)))) (q (q (q (w 0x10f449e8363068a 0x63c47040698ce2 0x265c4a486cb0d06 0x38c072871500d2) (w 0x1a6338812f01ce 0xb8c18183ef1445 0x177c53d864b07f2 0x39c53e802b0bc2)) (q (w 0x26ac5d58a1501ea 0x1da2089c069025e 0x173a10bc76508f6 0x20ca10dc5e90b06) (w 0x85a178c85508f6 0x44c4d580df04de 0xcc5d8406980d2 0x1a409083f907ea))) (q (q (w 0x1372089c02b0246 0x1d0a1f6c0310066 0x2e0a1f7c74708f6 0x87409181310c06) (w 0x39c53e807507de 0x1a1445288d68c97 0x1d41f7821d0c96 0x27540738a7d00ce)) (q (w 0x29ec015806912e2 0x13c413f89c287df 0x52c04d82170ad2 0xfbc5308093013a) (w 0x1a4089812101ce 0x273a049c02b0246 0x48c03480930bc2 0x48c4e780688127))))) (q (q (q (q (w 0x70c10f88b8813b 0x176c53d89d5052e 0x19c09886030bc2 0x39c53e812300d2) (w 0x47c222809305e2 0x1b72049c12300d2 0x27b448d4113943e 0x274c5a385db0d82)) (q (w 0x19c098802b002e 0x23404080870246 0x221a10bc0690126 0x1d4454b848d0706) (w 0x128426f886b10ae 0x1b5c48384cb0992 0x70c4f986610cca 0x19c09181310c06))) (q (q (w 0x111c03480930102 0x299433e42f1831e 0x27f44fc84c90b06 0x197c33089570dae) (w 0x272a1f7c2a10c06 0xfbc0ff82130442 0xb84232834b0f1a 0x2204429874d110a)) (q (w 0x19c07382f110c6 0xac091812112da 0x177c03480930102 0xbc60c784470bb6) (w 0x12342bc83811449 0x1b6c36a890713be 0x1f7c54b84df173a 0x2414150858b12ea)))) (q (q (q (w 0x128412383350efa 0x1f9439e82e108ca 0x1f543ec87dd0fc2 0x180c17887d70f9a) (w 0x25b41ea813101ce 0x20401581230242 0x176c2ef80690126 0x278443b42f1888e)) (q (w 0x1e2c15089751412 0x11940e182470696 0x21d443e887905c2 0x279442887db0e96) (w 0x4c4073860305e2 0x2b4040896d00ce 0xf1c22385db0bbe 0xbcc171811f087a))) (q (q (w 0xfec04983f906ba 0x484015821707ea 0x131210bc12300d2 0x159c26f82130226) (w 0xa844ba87f9152e 0x70c250834b0efe 0x1fec3f782e108ca 0x1cfc3fa87f70ffe)) (q (w 0x39c30187f30f96 0x2044b680670262 0xf1c22385db0bbe 0xbcc171811f087a) (w 0xfec04983f906ba 0x1a4090802b07ea 0x44e04e82170246 0x44a10bc21d1705))))))) (q (q (q (q (q (q (w 0x484053809d0bc2 0x1a603480930246 0x24e03480e71269 0x2c9204ec5950af5) (w 0xda42ab40a78bb6 0x178428d8abf0a42 0xa2c0dd81c31086 0x1a1434588b3133e)) (q (w 0x1e1447e82950576 0x3d40808109020e 0x87c26781310c06 0x1a4091809308f2) (w 0x44e2f0844481cf 0x179a090c0e70889 0x255c143850d0ae2 0x1a1434388b30dca))) (q (q (w 0x212c2918b83052e 0xbc62ef85db108e 0x482179c0a71095 0x44c42181c305e2) (w 0x180c23c821f01ce 0x24c03481230262 0x1e1c053885a81cf 0x4860738295052e)) (q (w 0x177c4ed8bc510ad 0xaec34288b31756 0x24c09181310c06 0x39c3f781211256) (w 0x211423c885481cf 0x2142073c0e700d2 0xbdc17d4121831e 0x176c14b885a85e3)))) (q (q (q (w 0x13c426b42f79756 0x63c4ac885105f7 0xac0688269030a 0x2024257883b01ce) (w 0x19ec48885df0bc2 0x24c4ed82f7050e 0x2272015c0691756 0x85c3a340e7871a)) (q (w 0x22cc3b486850296 0x180c12382870056 0x24c4ed81230262 0x176c42d85df10ae) (w 0x1ca2015c2f71756 0xac3f742f78102 0x1d1434282168057 0x282c143814b1166))) (q (q (w 0x4c430187ed048e 0x70c2ef88470246 0xa5c04985e11086 0x176c01584791096) (w 0xa1a015c0691756 0x2e4a034c2410536 0x48e2b38093933a 0xac24c87a10935)) (q (w 0xd76190889c8537 0x2721f7c4fb0ac5 0xde42ac409d8b56 0x48609087ee891b) (w 0x222a267c451090d 0x18342a9458b8c36 0x192e30c8aa68aa7 0xa5c330ca1b0ca5))))) (q (q (q (q (w 0x3c004869a8ccb 0x22c096467190d6 0x41c4b3467b81ba 0x82c02c8b0a8cfb) (w 0xd1c4e6467f841a 0x1b962b285690db7 0x1ca6042808b02e9 0x146a39ec933060d)) (q (w 0x52c589477d83da 0x169651085a48f43 0x168a3e6c08b025d 0xe0c41945a38b4a) (w 0x53409645a586ee 0x1f5e29b85648fab 0x62a3edca130255 0x3f45d3418b8b66))) (q (q (w 0x1f7e02e81d28fbb 0x22c03f8085002d 0x1f9607287cc8fc7 0x1fd2452c5950bf5) (w 0x1b439f48e18942 0x24ae0ce820e91db 0x10bc24c493587da 0xe641cf82e0927b)) (q (w 0xbc01a820e92b3 0x14642ee86d292eb 0xca457045198a36 0x174a4cbc5cd0b9e) (w 0x169c1e482d715c2 0x4142204997932e 0xeac16a83ac9357 0xeb61ba84888757)))) (q (q (q (w 0x270e107805b03a5 0x2d824e5c4e10aa9 0x273616b82cf14ba 0x18d629b87b50c69) (w 0x15923dac9530bfd 0x26cc2bc49cf89e2 0x27561b48b6c93a7 0x125a1ebc3d715c9)) (q (w 0x14dc2fd49d794ba 0x156e2ad85f893b7 0x2c824f0c3a105c1 0x14324f7c60d0a46) (w 0x13e426b49f38386 0x243e48781fe93fb 0xe4c504c08306c5 0xabc0be82b0942b))) (q (q (w 0xac630e8918855f 0x181248cc5d712ed 0xea245bc4a1116e 0x1da24bbc09100fe) (w 0x2162203c401080e 0x101e20387770806 0x286e41d84110ecd 0x298c24c83250a61)) (q (w 0x4240974531893a 0x288e27d8a4a9443 0x592512c11f0879 0x2122526c1070212) (w 0x10f250dc4071436 0xc845654a6188b2 0x100c42b4a6587e2 0x16c1054a7b8eea)))))) (q (q (q (q (q (w 0x2a4c486405b841e 0xf240494a7d85aa 0x24e2e986e50b9a 0x6ce0db81b3041d) (w 0x1b92553c0e31771 0xc842e94ae189fa 0x2292585c5af07e2 0x1aac30248a58bae)) (q (w 0x14c0fe4b218c32 0x1a9430283331252 0x22bc1608afd12c6 0x15642ab84b50a5a) (w 0xd6417288c10c32 0x186423d8b2106ae 0x28642ab405386ea 0x1faa199c6f7088e))) (q (q (w 0x12721abc7f906ea 0x4ec48546a59482 0x106451c48af852a 0x1fa423e87ed1217) (w 0x252257ec02b0fe6 0x17fa590c0d901ba 0x21c45e4b25855a 0x12be16484ae96c3)) (q (w 0x12b2366c4bb0d99 0x7b438744ad8976 0x231e463802a8e1f 0x2bea2a3c4bf0a8d) (w 0x16d45ca4afb8bba 0x2e5601c8ba49727 0x2bba48cc5ab1231 0x16ac176459b8b36)))) (q (q (q (w 0x2bbe3088b8285db 0x28da54ec5e11539 0x4c0b44a378c1a 0x2762eb809c82d3) (w 0x27e25c1c38d07dd 0x183451549f98c16 0x1e8606e87a09457 0x293a31ac5d90c69)) (q (w 0x16cc3ce4a4f8b66 0x27c60b189f08f3b 0x2c2a1d6c6190759 0x16bc5734b0b883e) (w 0x2c1e2f08b0695cf 0x136a219c5d90865 0x12e404b44db8bb2 0x2e1e30c8b86812f))) (q (q (w 0x2682381c60d0e05 0x12f429849a18c36 0x2b860bb8ae08a63 0x2a62453c613114d) (w 0x12dc58f4a9982fe 0x13a625a84e8963f 0x24b2574c61115d1 0x12d439a492d82ba)) (q (w 0x2af630e8abc8e6b 0x2f0a0b4c18302d1 0x18645504b9d8b6a 0x2c2623c8b089543) (w 0x2bda1d6c47b0759 0x184410b4af78c22 0x2d4e3088b52842f 0x2b8a332c6110cc9))))) (q (q (q (w 0x187456a4ae38c26 0x2e9614a889e95ab 0xbac1bb806d06b1 0xd4096447988f2) (w 0x2ea60338706974f 0x16c42548ab1060d 0x47c10643079146 0x2ac625084c69147)) (q (w 0x133601c84cd0371 0x82c02d81e703a5 0x2ec617584c89757 0x39e51d80e714b1) (w 0x2ede25e84bf0ac9 0x2f0e41c82eb10f9 0x14125e2c05d0cfd 0x4aa499c4d71266))) (q (q (w 0x13b25e3c08501fe 0x2341784b45968a 0x2f2604288bc85e3 0x2f2e3a383791051) (w 0x1ca246ec07f11b9 0x13844464729938a 0x4c5dc4bcd90f2 0x3c00986b2979f)) (w 0x5e8c86f0012 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,11677712430),(19,130868802688602808906743815),(21,1835103),(27,113811198763143),(30,1139547611432943797),(31,34458075451054093767082002),(34,70427603630808318149271692),(41,2535581006945450578930107907694606),(45,96768768655499),(49,544755278406032920444406988938),(52,1414199006162493482),(53,100949106390483070995275783),(61,792729752825897095),(62,968388282986668167),(73,41875732796355505116246013331769786540),(75,297140974714950986839901093940),(78,139104933011682),(83,2072733),(85,1139546510176166061),(91,247614002861602096447494873094),(92,66498742218954119836795020),(93,121508115734677),(96,1053938531213361290),(99,9003002018649833971865),(100,123708816728209),(101,927821796849270862),(109,4192714342501109059612010883309064809450373186),(112,72846193360509895997669536),(115,8892366589103936233606),(129,133605428011155),(134,1035924132972388494),(136,8634085096041432768608),(137,1925274),(139,123159866695776),(140,1053937981860438159),(144,1035951066040360999),(145,596758131740148347258279575728),(146,693638465322098827),(173,80273610948643),(178,873790146729820294),(179,873792345753075846),(180,1026919683100868776),(181,124804368777350),(183,14905419600110310195234),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(193,107214464712872),(197,16980533463),(202,10846928735012546469894),(203,10847144912192706764806),(207,9076838540037124898950),(208,126455112851590),(217,128104850071694),(220,128108541042822),(227,10994736874783114616842),(230,95669055742090),(231,128654538801323),(232,1053937981860438154),(233,128654404575370),(234,128654538793098),(238,15638061257),(247,139103523373250),(259,127008023109807),(267,1441220603389673489),(269,940909694565930951751204831292),(278,2271877479334687806636249575604240),(293,282280554095039643588122443794),(294,1126035163082145938),(295,16241811602),(297,2434178864865468816020628893401122),(300,4237315833064303522959802078134545244209348674),(301,13893157003),(326,576512432705716250),(333,75264044977214008176410719),(338,123617277192007761833295906),(343,16912982172),(344,16913268865),(347,1121531562716495989),(358,14794739153262386675778),(374,1126036812349587669),(376,132505044328583),(377,117658281279574),(379,16174932113),(380,8892357580805304344770),(381,9187586566722344992934),(384,72846488503903778604712080),(386,1035945575865450695),(387,73450914556265487358607560),(388,139104999415962),(389,8486466158589753491650),(397,1121531563320475817),(405,1085497266528559277),(408,1486230763086635018),(409,8356979229929166895294285649412144),(414,5111783787106199801156788100366530),(427,1080977166776803382),(430,1049465171377447046),(432,114363102445713),(441,797232803033186448),(452,8412670175645416308881),(455,5132063721132041249219137427275970),(469,1080987069898670224),(470,12987016787981905813536),(471,8855446083207178027152),(474,1522263958689046546),(475,1522279351851835410),(489,16779059413),(491,490066093753129244513101901416082075967560),(494,8486466158589753532610),(495,16644243511),(497,14351864145614343323654),(502,1108012517093924999),(503,1121528814205796553),(515,1117015863091470423),(522,9187505488733838868674),(523,8412692696941886718105),(528,133605160050886),(537,76473708761182573084483798),(554,307039356319737415769300418588),(562,1026942224498704541),(564,9335079445721964413122),(569,9335079443521531822237),(570,626473226450018466892508266653),(572,100949106403997718168330257),(582,111225898279992691517685777),(593,194620672491619),(594,194621209362531),(595,194621209395299),(597,15705358563),(598,16577749207),(599,16242262243),(614,15637995687),(615,871548477895258300936769241117),(616,133056142303399),(621,76473450479740094625972418),(626,15089945614031377539106),(627,119310971953353),(628,2535600816102142132265419658395682),(629,86322065752118),(630,13282196222757367775272),(631,13282196226605859799080),(640,1080992019110232232),(641,5111781311226121239412233716990152),(642,1117024664621220008),(651,9335178533710799323306),(652,129758144544938),(654,1261661),(661,132505581248713),(664,9039954058540412846240),(665,2515288693821595292415957181939756),(666,13429788193594314162220),(674,76473782561672416254984396),(675,1135037413930541228),(676,9298285045013624406237),(681,13577366650333306880080),(685,76473782561672965943689425),(703,11585663297954659401788),(709,138554572284028),(711,13724918087124272185396),(712,1085486820698218641),(713,13724936103172250435636),(717,139104530301141),(718,9335178534810377748661),(721,75567014414489848808702132),(722,1080977166776803345),(723,1135041812513849524),(724,76171477315286115515400404),(731,1117028512710705267),(733,132505044328646),(739,4722636725238385344538),(740,626473226929692370600772370637),(744,9187564043226314031272),(754,9187564043226314375342),(770,28455207006),(783,1035945575932084358),(784,117657945956491),(785,14499438098204019736582),(786,14315123789751604543522),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,1112518315744649355),(791,2048093),(792,3023169),(793,3547451),(794,1139543212648267957),(795,14499591230488700059682),(796,42041906585667374903288646729167675586),(797,3186959),(799,3318031),(800,1630361895557480459),(801,3186967),(802,3186971),(804,3318043),(805,13577312604388730871887),(806,14647165183078376472610),(807,14794739135668052885538),(808,14499591248083033849922),(809,28992077918),(810,3187043),(811,96218006110347),(812,3186983),(814,136905774481494),(816,576512433376870442),(817,20335034462),(818,68725785378858),(819,3547439),(820,13208805619304965660770),(821,132506722082992),(822,3383607),(824,8929034874177625145458),(825,2028448957264014187361744988487686),(826,3547447),(827,172634801668122),(828,13208332681418425950255),(829,96218006102151),(830,10738671763),(831,7158129430352400441490),(832,2048027),(833,1035908187906162790),(836,3088705),(839,3547457),(840,111838108835827811588161620),(841,2028404385074964498368057458114566),(842,3318091),(843,3318099),(844,14942313105852063088706),(845,1089951383434608754),(846,15052993570294320398402),(847,127008090284239),(848,614092617278932528298211352774),(849,1080944184179867760),(850,68917073721255315042222240),(851,702641815480746012),(853,3481935),(854,3514703),(855,3187027),(857,1116972981198831736),(859,316941969755201819257287737366),(860,3449175),(862,3514711),(863,132506923581645),(864,1053922586415644778),(866,76473782579687914745856205),(867,127008023109721),(868,3023201),(869,125903880405126),(870,16712130787),(873,16242229475),(875,3449191),(876,15089981642827859558434),(877,1135037413930442924),(882,9298244509318241452204),(883,3416427),(885,3481963),(888,11879637135),(890,1360145914559586342),(892,3121521),(893,136905774252086),(894,9335165011363018154126),(895,69823878752919930499858626),(897,37783101309053560886108186),(898,3039535),(899,10335928343),(903,130307833077937),(905,3449209),(906,127008023109774),(907,1925340),(908,13960339527),(910,76473745596118426715701408),(911,25569525854),(913,14027432090),(914,1286237),(916,1126006571618656399),(917,1116988373153439787),(918,4722929496601989464156),(919,28186771550),(920,238048294289434),(921,28723642462),(922,2454431560583041301546289728946210),(925,38690238422652149052342320),(926,609136323133382044985236701318),(941,684627416971264024),(957,626472622171585122908373622984),(958,1126029111338573994),(971,720662262109593742),(972,596757225045801650684908077250),(974,133605831139474),(976,10268844167),(978,1414193508939915290),(980,1112442440247590937),(982,1116977929001156728),(984,10738581531),(986,76473782525637019884339388),(988,9298244509318241714380),(990,138554573152482),(992,9187586566722344992966),(994,9187573055923462873301),(996,1135006073687965820),(998,96217603424391),(1000,1139543211977146575),(1002,123705327009934),(1003,1139543212648366256),(1005,1053938531213508750),(1006,118208238690451),(1007,128654404575387),(1009,96217066496016),(1010,118209245298823),(1097,13429788191944845393964),(1098,114363102224523),(1099,6774933939408913381472115136004175),(1100,1026942225639678146),(1101,13893181582),(1102,1035945575462789254),(1103,576512433376854048),(1104,9150666047626010296409),(1105,792729753094463643),(1106,1139547611231781052),(1107,4464634545523806421080),(1108,27717009502),(1109,810743601982406702),(1110,616568497505122282381694959832),(1111,38689205319407381120417821),(1112,4722803383716452892704),(1113,3383611),(1114,3481959),(1115,38689869460746878073749542),(1116,38687840053155602192662542),(1117,137454793089219),(1118,10738581643),(1119,2454451367624186462040841685164049),(1120,24764219486),(1121,11142297321521979711530),(1122,2515288693821595256373964144181282),(1123,113812540940383),(1124,13892698183),(1125,131951865233469),(1126,10738622606),(1127,113810192146567),(1128,10738606219),(1129,720662262310903943),(1130,16779018387),(1131,1360145914559586318),(1132,111225898316026437010325552),(1133,1020099166546597750554042433568),(1134,123706803404945),(1135,14429610126),(1136,1035891143395270710),(1137,1135041812513890484),(1138,1139543212648366288),(1139,1121531562716487833),(1140,13892821137),(1141,1013424278857842841),(1142,648561780674912271),(1143,1085491219751624864),(1144,16779108567),(1145,123709487784078),(1146,118208238665881),(1147,16309379303),(1148,720660613042978870),(1149,113811198836890),(1150,963850593868234838),(1151,7895994673756424421462),(1152,644068078464188462),(1153,657604169670508590),(1154,309520072913306434920503500829),(1155,3514721),(1156,1589841041232887840),(1157,8412728729038313152706),(1158,1085491219751575712),(1159,1508732266602610702),(1160,3449143),(1161,136904768684149),(1162,316950433158366403935129042973),(1163,3416379),(1164,1139547611231699122),(1165,1134987379708313724),(1166,1008886590141939808),(1167,2028448957264014187371642338213922),(1168,8412728729037776216258),(1169,76472970819346635487969433),(1170,127008023118031),(1171,5132014198391760184236746249781326),(1172,3481903),(1173,1040428282691043463),(1174,2089335797133173826439968242941962),(1175,1878064824006098994),(1176,8634112150628035838086),(1177,74962477695182193261084838),(1178,9076838540035648512135),(1179,8412728724089973891266),(1180,64080595611984007657504902),(1181,127007553347719),(1182,1121520017038639257),(1183,963855541401804879),(1184,16779206887),(1185,139105000005852),(1186,16980590817),(1187,2072801),(1188,80273610948662),(1189,75264709168105747360973009),(1190,4722789847626051534862),(1191,1950085030084952102),(1192,16644751446),(1193,1139536064882999490),(1194,1117015867252219958),(1195,3416445),(1196,8412728724089973784721),(1197,16644833376),(1198,13466573562360965169186),(1199,113810192154763),(1200,113811266068650),(1201,14315123807345938333762),(1202,139105000005820),(1203,87971266240659),(1204,139104933011672),(1205,96217603424395),(1206,135254360219798),(1207,113811198787734),(1208,2072822),(1209,2213857014314992615446),(1210,96768768532615),(1211,8855378519866314449039),(1212,1094504467595583658),(1213,10738647187),(1214,8412728726288862822560),(1215,106390194929469984248299552),(1216,76473745677192017242423490),(1217,1139547611231748312),(1218,9187528005075795230806),(1219,16644833409),(1220,16912711741),(1221,563001633689305117),(1222,126454307012669),(1223,133051376877629),(1224,2048139),(1225,135255433961638),(1226,13208413754460270542886),(1227,5111783788617652277633346463760551),(1228,16712122597),(1229,1117018616703426774),(1230,132505715417264),(1231,3481969),(1232,4612194984014521827345),(1233,16644595767),(1234,1080987070167130256),(1235,113810661818503),(1236,11585118287070046167066),(1237,137453718708363),(1238,113809588076679),(1239,2023578),(1240,2023571),(1241,3449203),(1242,132506721845357),(1243,86321998798998),(1244,118761685803158),(1245,1116975727226069046),(1246,135797740027990),(1247,1666395090623021111),(1248,1139548160517677269),(1249,8633868956249298919590),(1250,2048147),(1251,1085491220020134095),(1252,1121531563521777817),(1253,111225898316026438285582384),(1254,76171219020334487710736585),(1255,1121528814205984944),(1256,135797739929686),(1257,1896078671618916402),(1258,7711315536895518933024),(1259,72846193360509896266252482),(1260,135797337145398),(1261,9335178535360469491900),(1262,138548666662967),(1263,3416435),(1264,72846193301957052991029393),(1265,1139536063473664154),(1266,1108011416844623974),(1267,1360145914492403726),(1268,16778477661),(1269,698136566316843054),(1270,37782879894056740824686606),(1271,4612194984016132948048),(1272,29922832695026112912244742),(1273,1630362445917470767),(1274,117661636952203),(1275,13892698193),(1276,14020088512500852293692),(1277,123155705282656),(1278,9187586561224450842790),(1279,123155503644727),(1280,932341891634151559),(1281,128654740119690),(1282,873792346357121158),(1283,788221204657979531),(1284,114363102257297),(1285,117657945423927),(1286,14362542166),(1287,96218677321870),(1288,106389641527148872540094481),(1289,1053938531213467790),(1290,123708951093393),(1291,17780452892580513814275791073520713762),(1292,1139548159443697773),(1293,1117015867252736089),(1294,1085497268072218825),(1295,1950085030084952078),(1296,10067493003),(1297,75264524651118266733535426),(1298,14765269135),(1299,131953073455153),(1300,131951059410991),(1301,14020088508102268911676),(1302,10201538614),(1303,9224398981278901854402),(1304,137454054678689),(1305,135254359990407),(1306,1990810),(1307,13577366650333239574576),(1308,8412728729038313029826),(1309,13960339631),(1310,118211460325577),(1311,74962293209726508034818248),(1312,8412728726839155589314),(1313,131951596798007),(1314,123709823778973),(1315,9187505493132019597506),(1316,2023644),(1317,1026944424931295426),(1318,106663836344454),(1319,1094493471136932041),(1320,1990876),(1321,136905708208233),(1322,129204361674891),(1323,16778616971),(1324,13893157039),(1325,132506252337350),(1326,8892357587952331268290),(1327,87971266175115),(1328,15101173914),(1329,123709555318944),(1330,74357535124984718876590274),(1331,125908444364895),(1332,123709823721632),(1333,76473782579687914410311897),(1334,117661570195551),(1335,68917073748280211475595359),(1336,1053959974374162527),(1337,963883579619401744),(1338,127008090284167),(1339,1080981572138434655),(1340,616566986015765833424005963970),(1341,8929233021562488823895),(1342,72846193360499449428967577),(1343,1108019114164265114),(1344,13960339601),(1345,133605160050838),(1346,136904701575337),(1347,137454054252698),(1348,4722803383716721393696),(1349,8855450584058294812829),(1350,13356005721448725102666),(1351,1121528813870252208),(1352,136905574121703),(1353,8412728726838417309849),(1354,132505110650929),(1355,76171219020335037466517712),(1356,72846340898429289400500397),(1357,1139544862452711644),(1358,139103993348301),(1359,84122707042446),(1360,13577312604388663763017),(1361,10738704526),(1362,10537279630),(1363,64986920929199874894807174),(1364,871548476862227118711013711904),(1365,27918336094),(1366,38690238350587407785787421),(1367,15200693646216236204092),(1368,13208386729564038815782),(1369,10335993889),(1370,123709823844505),(1371,576512433376870426),(1372,10335928353),(1373,135254427492487),(1374,436900847076179993),(1375,13960339591),(1376,135254360318087),(1377,75264524651118265860980930),(1378,16510771435),(1379,1013431425951047734),(1380,123705394143382),(1381,74357424381469331476250818),(1382,14020102025498287898653),(1383,111225898279994891749154864),(1384,1121520017039089872),(1385,13208413754460270772294),(1386,616566985867709923647397003296),(1387,609136625549358436973670891714),(1388,1121530463808970968),(1389,1139547611231781084),(1390,136905708437593),(1391,76473745632148872733720770),(1392,9298280541963685331113),(1393,4103505916690493054526937070523963172245274690),(1394,7302553858654636807934968194465862),(1395,75264118786712700003614914),(1396,208915598639157),(1397,9335160519312289751241),(1398,14315123789751940145186),(1399,175930249445408),(1400,123709354016928),(1401,626471413319579506172942155970),(1402,16778928333),(1403,562976344519213082),(1404,1121528814205984976),(1405,133606502392039),(1406,995414821036482614),(1407,16779256051),(1408,1108012516355784839),(1409,8892393620597372199057),(1410,8412728729037172129949),(1411,1135039063265132748),(1412,12618009843415447429145),(1413,16711868617),(1414,13318999627365622546498),(1415,13318846477486608433158),(1416,2271899778577775247328590166507564),(1417,87970997739655),(1418,14905419600110645796898),(1419,13893156879),(1420,98967590600758),(1421,132506990485703),(1422,9298244509318174679241),(1423,2535581007851665260734022372622370),(1424,84122774093878),(1425,9076843046387410387112),(1426,76473782525632620495470748),(1427,114852675792886373519163437),(1428,5050929130654898388132754884198594),(1429,132506990485680),(1430,2072796),(1431,12322848430735546228806),(1432,3813882065134348635331333489214382666066444322),(1433,846853145309238579751365017670),(1434,2072669),(1435,10268860558),(1436,9335174027911947329752),(1437,1802397),(1438,1925213),(1439,827043686533885356516693344326),(1440,1630361895557636173),(1441,609136625549358438623475253442),(1442,2434149150677748454006948261855266),(1443,2015467),(1444,2015475),(1445,1990871),(1446,2596457949339663019897467078934560),(1447,1139543212648243401),(1448,1990887),(1449,68725785362464),(1450,4722888963654916227154),(1451,9187505488733100589209),(1452,72846193360509896198996128),(1453,15772426445),(1454,1108004270019059913),(1455,16779157709),(1456,13892845707),(1457,113812742463627),(1458,1035924132972314758),(1459,16712032487),(1460,16779256039),(1461,2150183021712667094620374800023562),(1462,4722803383716721328160),(1463,16712032471),(1464,896312544523829383),(1465,16980344986),(1466,139104396075234),(1467,454634856505791655805331191643960242651202),(1468,1139540463869198524),(1469,136905372786904),(1470,1121531563320475849),(1471,76473745663674070997852354),(1472,1139544862318485724),(1473,1121528814205788361),(1474,9335178535360469106861),(1475,111225787599529900205940815),(1476,2040051),(1477,139103322177744),(1478,113809990828177),(1479,9076883580981872033963),(1480,16980558059),(1481,1044962122311327951),(1482,135803042070695),(1483,123705595478158),(1484,8486479672687237652674),(1485,1126029114626916490),(1486,1040455773166624934),(1487,114363102445743),(1488,16443597013),(1489,1112516116586635318),(1490,576512432571416605),(1491,91819959500935),(1492,10334953487),(1493,1067481766359851174),(1494,14429716627),(1495,2031768),(1496,13208337187767973437478),(1497,16616688737389691836617105506075492358),(1498,113260167282749),(1499,16175112368),(1500,7158124910807975280774),(1501,13893132463),(1502,118208238567559),(1503,1441222252724199441),(1504,5608490317826732245016),(1505,9298194954321929101383),(1506,7158129430351393734795),(1507,96218006134923),(1508,11745362059),(1509,8265069165717538734161),(1510,9150675058121249792105),(1511,4624869764775942602002249773301894),(1512,1116991675178483832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400130,get4 s2400130 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400130 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x187a39ec73d09b9 0x168c5c24bd3800a 0x4c0b54bd58a82 0x2f5e25d8009001e) (w 0x28025ecc01302c9 0x16143fe4a01811e 0x7760ee850097b7 0x2e645eec2c706bd)) (q (w 0x2f7e2d9857a9733 0x1be651586f9146d 0x1a725f0c2350419 0xc8c2e94be389ca) (w 0x1c7c4fc4325864a 0xbac598471f8c16 0x2f9647185d29663 0x2c7c27484050b81))) (q (q (w 0x181c3e044058c16 0x11f45cc876489d3 0x1db449047c18ece 0x1bfa5f3c02b0ec6) (w 0x1db45f3845708b2 0x1dc237fc02b0ec6 0x158c28c87730a46 0x1a1c4ab85eb0a42)) (q (w 0x87445c82bb0376 0x1cdc24e8131054e 0x1d7419080670102 0x111c51d835f06c6) (w 0x11743ab86ff0c06 0x1d8c3b6845705c2 0xac22d877908b2 0xb8451e86ff0f82)))) (q (q (q (w 0x11643b1876d08ae 0xf7c3af46878056 0x1db449086868dff 0x1bfa343c02b0ec6) (w 0xf7a37fc7670b5e 0xfc4190875f0ba6 0x1d9c1708a410dfe 0x1d9423e845708b2)) (q (w 0x1d8c3b6802b0d0e 0xf540728bc08d0f 0x1bfe2ed85fc87ab 0x4c00780090d81) (w 0x240b347c190c6 0x63c3f548b98026 0x176428b4a3d905e 0x15d438281fa8a2f))) (q (q (w 0x16ac2ca85cc8e0b 0x2c3658684ee9783 0x12625f3c59f14b9 0x70c3fb4be988d2) (w 0x2fb630a8b6c97d7 0x3c00980091239 0x4e409a873697df 0x2fce30a88b097e3)) (q (w 0x1401881d30419 0x2fde007801697eb 0x1a0a5f7c84f17dd 0x217c00780130012) (w 0x19c6009867097f3 0x21ea4a7c94f0ca5 0x15a25fdc7fd031e 0xc8c2104bfd872a))))) (q (q (q (q (w 0x18343024421863a 0x7ec0258bb297ff 0x4242204bb383fe 0x4ac01781289803) (w 0x301610f82ba9807 0x2bc603c24504d1 0xac42d089869813 0x1e1423386fe9817)) (q (w 0x14c42e946ff9096 0x303621785cf0a63 0x30463038c0f829a 0x172a56ec58315b9) (w 0x181c609c4c1097a 0x1fdc0c78874982b 0x222260bc1ff11ae 0xaa60cc61b0c2e))) (q (q (w 0x1fc5f04c1b829a 0x3076175835897c3 0x83a475c14d11d5 0x1dc1b141998332) (w 0x307e224869880ef 0x23f2151c2a30549 0x832152c67b01fe 0x1c32610c1bb00fe)) (q (w 0x112434e4c2389ca 0x308c2c74c25889a 0x10345544c2384ae 0x307e2268c1e9553) (w 0x7ec0fe801d032d 0x135c0d98932832f 0x309e0e5851e9267 0x65a614c0fd12cd)))) (q (q (q (w 0x4aa0cbc6250cb2 0x1fc1074c2b80fe 0xd0c2994c2d830a 0x30be375850c8a67) (w 0x832618c0911199 0xfb439e4c338112 0x1cf6614878487db 0x233407f87a111f9)) (q (w 0x1e143b38081171a 0x50c09d81410e8a 0x3fc52f48cd8262 0x2e3651d882694bf) (w 0x159a548c4f11521 0x291c2158501072e 0x173a280c5cd0b9e 0x66c4fe4c35885e))) (q (q (w 0x148c6178bfe8337 0x1cc6398865293fb 0x146a4dac4df1369 0x157c5004c378a72) (w 0x2441b180e70a2a 0x28060a6849c81cf 0x123233bc0f50ced 0x1cf43b3448d8456)) (q (w 0x1d1447e813d026e 0x4c403f808b010a 0xd402e88fc8e7b 0x1f6e05e87db021a) (w 0x2bfc4a84c398256 0x1b4c07387bc9877 0x11441bb8b6c81cf 0x5340a2883b0f0a)))))) (q (q (q (q (q (w 0x1d1447e867d1836 0x209c03f808b010a 0x6ec109820c987b 0x31063328b53187f) (w 0x306c33d893f0255 0x39c4138c3d1882 0x25f2073c6110bc6 0x3104015814d085e)) (q (w 0x30e43ea4c438122 0x30f4620802b1836 0x201c41f80e71886 0x1d9c42382470c22) (w 0x39e4a887ed04de 0x306e47e867b1415 0x4ac05e87db0c5a 0x1fb4304873d025a))) (q (q (w 0x39e36980e70262 0x130c304827113a1 0x39e3f68c3b01ce 0x4dc3b382a50f09) (w 0x4b409580bd027a 0x39a152c73d0262 0x24461e462d8bbe 0x1d9c608802b1882)) (q (w 0x1844403895104de 0x1f6e3f68847048e 0x614108805d1835 0x33407a80bd12e6) (w 0x4c439e812d0256 0x18b442382470fb6 0x39e3f6829701ce 0x2e32316c7c514b9)))) (q (q (q (w 0x256424e473d86ee 0x25ce03f8aa28fb7 0x254227ac4f50fad 0x2e362eb85fd0b2a) (w 0x2f8a4eac9d50ad1 0x2cac4a94be386f6 0x30e601881b89837 0xbca2c9c3bf0b25)) (q (w 0x175c57f42f381ce 0x4ac06c88fe987b 0x109424c48ff8252 0x175c4a04c4181c2) (w 0xbcc5d287849887 0x3d45b94c458426 0x1a1401588a896e7 0x84c0a58745177e))) (q (q (w 0x1e140a6883b0c3a 0x126c0154c4785e6 0x272c422855f188a 0x30f442085211092) (w 0x212c2eb89411536 0xaec345899f01ce 0x97c1098785052a 0x211c0f482f3055a)) (q (w 0xaec34288b30f4a 0xbcc3c282950426 0x1e944238b8d0fda 0x1fb433d88ff01ea) (w 0x22cc62380e71096 0x1e1414a82bb0d0a 0x212212fc21305e6 0x187430b883b127a))))) (q (q (q (q (w 0x256212fcc4704be 0x1a2e24c849b084e 0xa9409d87451076 0x201c41f825f0262) (w 0x97e50682f30f0a 0x39c42585d71875 0x91c5b98ab6854b 0x53401582a5108e)) (q (w 0xa54073884b0fda 0x68249ec2f30f0a 0x2eac5fa82ad02f2 0x24f45054a0d83e2) (w 0x24fc493493d8fda 0x23fc07a8ab70056 0x282c403883f0cf6 0x24f41528847048e))) (q (q (w 0xa54073884b0fda 0x1592152c2f30f0a 0x28322fac5f50b86 0x16b42fa85f91702) (w 0x13f428045f58c12 0x17c42f78565139e 0x17f2280c5f50c0e 0x275a2f7c5d70b2a)) (q (w 0x17f4304859f0b8a 0x18045f385668be3 0x14fc52388ac8beb 0x17c430385f50bda) (w 0x20ec42488450a02 0x20fc30e86170c36 0xbcc073884b100e 0x306a12fc2a504be)))) (q (q (q (w 0x1d12152c807107e 0x18cc11582871842 0x19741238653113e 0x1cf43a245018c12) (w 0xac4578369046a 0x1e1441d825f088e 0x209a2f6c21305e6 0xe0c1ba87451412)) (q (w 0x22bc1b485ed108a 0x97c223802b1076 0x116c10982f30f0a 0x17b612f80e71096) (w 0x2eac5fa81b913a9 0x16b415285370a82 0x1fb42808609108a 0x97c22380e71096))) (q (q (w 0xac4a885ed052a 0xbcc3c2883b0276 0x116c073884b0bb6 0x6e612f80e71096) (w 0x6e430e845b1075 0x39e12f80e71096 0x18920dcc5f30b95 0xebc1b1425f853a)) (q (w 0xf2454c429d9136 0x273c54880930ba6 0x201c41f8845130a 0xa962dc89d11082) (w 0x2272179c9911735 0x1d9c27d83650f42 0x9bc5fe83950102 0x2d4c10b82130e8a))))))) (q (q (q (q (q (q (w 0xebe30886530d1e 0x2d4c1d7821f1089 0xdbc27743af919a 0x8c26483590a03) (w 0x9a460481f901ae 0x211c12387a50cca 0x18ac32186e31712 0x854135826f15da)) (q (w 0x1e9c41e8b530432 0x1ab40c785b9052e 0x194c31986750e66 0x35e308872f0dae) (w 0x7fc2f6c0671545 0x18443298667031e 0x4c409d87850572 0x2d4c10f80d68be3))) (q (q (w 0x21041d788270be2 0x132c18984ee81af 0x302455b43af898e 0x13be3298675048a) (w 0xa96109821f0549 0x2be22f8c84b16a6 0x174c5ab85390736 0x201c41f8845130a)) (q (w 0x2cfa2fac5ad0986 0x18ac5a286a90626 0x15642ab852f0a5a 0x9b413585f506ea) (w 0x130c2dc87a7107a 0x22a437b87330d5a 0x209c15285070c22 0x1d140a08767119a)))) (q (q (q (w 0x35c26185f10286 0x98c0fd42a59096 0x199430886530cce 0x129429089f28a5b) (w 0x2bb44228655139e 0x91c2968213043e 0x210c0e1866500d2 0x2aac31986e7054a)) (q (w 0x18443d3883d0ca6 0x254442580d70986 0x1f4c3f6802b1076 0x48c24e40d781ce) (w 0x1d140a783a315e2 0x84c10f821d108a 0xb82091c807107e 0xa962b3899d0696))) (q (q (w 0x91c2c1865d0b9d 0x245c4ab82870bd2 0x2972296c1fb0cbe 0x1b3428f452f88ae) (w 0x6ec22b82e1064a 0x127424c84470a5a 0x5342178c1114c6 0x20fc0c7826f0ece)) (q (w 0x212c14b8611100e 0x14c461a41238246 0x9bc60787668a63 0x201c09185f193a2) (w 0x14b2091c5b90fda 0x5342178499088e 0xa5c308826f0ece 0xd34022856a8a5b))))) (q (q (q (q (w 0x126c523842f0696 0x1d140a783a3093a 0x84c10f821d108a 0x17c2022c807107e) (w 0x70c022852d031e 0x25442dc81231086 0x1f4c3f6880701ae 0x291a022c84b01ce)) (q (w 0x129c26340d788b2 0xd360e186608247 0x1272296ca471219 0x11bc52345f1948e) (w 0x1272237c49b093a 0x127c04e45f58746 0x16ac2e684df098e 0x1cbc36b818f0b2a))) (q (q (w 0x1f5c42246018fda 0x1324109821f09be 0x189c00d802303fe 0x210c0e081bd02de) (w 0x91c1a6828704d2 0x9b41358601108e 0x245c33386750dae 0x2aac329872f09de)) (q (w 0xac3d3883d100a 0x1fb40c7883b0c3a 0x11407387d312a2 0x87c4e7884489df) (w 0x14340fd85210426 0x127c25488430386 0x194c3738667013a 0x25e2300c8411556)))) (q (q (q (w 0x6ec5ab88430a7a 0xa1c4b48767069a 0x2aac48b826f04c6 0x18043f68807107e) (w 0xac41d861d1082 0x180607387d3008a 0x15e2321c59f05f1 0x128c2c9c5750b26)) (q (w 0x189431586550e1a 0x1986136826b0cbf 0x245c4ef8287037a 0x211c123834d1556) (w 0x1fb43d3883d0c02 0x1142f180e70fa6 0x16e441d861d0056 0x17ba277c4ef12a2))) (q (q (w 0x160c37f460188ce 0x189c05885778aee 0x7ec0ff81c10036 0x9a413682b302de) (w 0x19d43008847048e 0x2aac32989df0cce 0x1e9c41e8805031e 0x20ec30e802b0bc6)) (q (w 0x1e141488293051e 0x1bd433040b1852a 0x198612382930566 0x1bd62ed84671431) (w 0x15da028c0510a1e 0xa340288627016a 0x1c342c984a30386 0x5bc312862b0caa)))))) (q (q (q (q (q (w 0x199c330818d030e 0x2aac32986e713be 0x2c43008847048e 0x178c3d3883d100a) (w 0xa3c41d861d0056 0xa543c282910526 0x1fb427789510b72 0x14602280e70fa6)) (q (w 0x5bc25185890ae9 0x6f40fd40b18d9e 0x13be29b856681cf 0x15de0a783a30935) (w 0x15a2152c3c70549 0x116c24c45898722 0x251c0284601829a 0x295c28f4045808a))) (q (q (w 0x19860f1877c80a3 0x159c2b485431585 0x1bfe1cd89e08d9f 0x70c14346cf8d9e) (w 0xa1c059803e8e7b 0x87c5a9403f8516 0x1d161d08a1c8167 0x14d23bec95d0a69)) (q (w 0xe842b445358676 0x87c44f44f389e6 0x1f4e38685928f4f 0x11d2403c0670259) (w 0x1b9c28844758e8a 0x12623a2c4a11556 0xe645234827948e 0x1a2e0ab868a8733)))) (q (q (q (w 0x159241ec39f11d5 0x9c43bf40938126 0x21061188886907f 0x210e58c84fd0ff1) (w 0x227615f82c307d5 0x19e2456c08f1255 0x23c10848af85d6 0x1d0c1ba874e919b)) (q (w 0xca421a45a58b4a 0xca62e785cd078e 0x22e60c1800f1171 0x2532460c8c10ab1) (w 0x6bc59148ff831e 0x19c64358670921b 0xffc1fe844f123d 0x1d4c138873e924f))) (q (q (w 0x24f615d821d1257 0xeb249fc21f159d 0x1a72364c93f0d92 0x20ea4a6c44f0896) (w 0x243c60e483b8c3a 0x13c42e9490f831e 0xb2416384d492a3 0x25761518c2489ab)) (q (w 0x25e6004801317ed 0x1cfa021c04301e5 0x1cac44140f3843a 0x2c163819e8e57) (w 0xc5c04b49858592 0x1e9e30d87a693ab 0x1ce24ebc247156d 0x2ec24f0c13b0286))))) (q (q (q (q (w 0xbac2654a0b831e 0x4400a8682941b 0x20c429188329433 0x2a6e44c81149533) (w 0x20da41fc83f0f25 0x2f42561c7eb04e2 0x18aa567cb1904e2 0x3fc0924b1984d6)) (q (w 0x187409d8ba4824b 0x219440c891e9647 0x7c4372491f8f76 0xb8c0cf45658aca) (w 0xec61d8867296e7 0x22e25c6c53f15f1 0x70c4414bb183c6 0x2fde0e1887e97cf))) (q (q (w 0x302641982210e85 0x21da60dc71b1455 0x104441b4c3b85d6 0x1d244bc4c3d8eca) (w 0x1d5c09f873892f3 0x11443c94bf197e2 0x222c228878e988b 0x1de4201884a988f)) (q (w 0x311662288909893 0x122461e83751141 0x36a450c47f090e 0xdd445840db878a) (w 0x416082843c987b 0x1d422d3c3cd0b4d 0x2212625c83506ee 0x1a8434f4c4d8386)))) (q (q (q (w 0xbf626182fd13ca 0x3c0c1800917b1 0xdec1bf80da8d43 0x2fcc54488a70e22) (w 0x1d9206dc4e11152 0x138446049e586ea 0x2f660b3851e9183 0x26424afc0ff12bd)) (q (w 0x21c0974c4f8bbe 0x2f7e2ef8bde98a3 0x30a21eac0df07a9 0xb644e64c53828a) (w 0x239e2d788e6939b 0x123260ec47d1839 0x51c52f448d8c36 0xf7616883dc94bf))) (q (q (w 0x2aa253ec2cf14f9 0x184c4e5447b88f6 0x2aa625a8b449397 0x2c425a2c17d17a9) (w 0x12dc2994b11896e 0x1df625b877c8a67 0x1b3a349c1610d25 0x26644cb46cf82fe)) (q (w 0x24e5db8092932f 0x11ea53ec2d914f9 0x186c49f447b8c2a 0x1cee306873a927f) (w 0x1b3a152cbb70549 0x186c36446cf846e 0xbf62da82fc8d93 0x22e2598c47d1661)))))))) (q (q (q (q (q (q (q (w 0x148c4294bd583ce 0x315e3558c1c98ab 0x10da62cca5f1239 0x38221bc49d15e2) (w 0x3072578c499084e 0x22744024c5b86f2 0x22760448bd2900b 0x2f7a62ec45d0931)) (q (w 0x8141b14c5f8b06 0x3d421e45198a32 0x270e4e1820a98c3 0x1f8a631c3751839) (w 0x205458f4c658286 0x1fc54f4b1f8f6e 0x319e5dd8bb8953f 0x15e2184c5db0611))) (q (q (w 0x192634c16102c6 0x87446b4065870e 0x1dee3bd82e098d7 0x31ae3b88c6b0e6d) (w 0x1dee16d83870ef5 0xd7a5a6c5851699 0x2fc2c04c6d85f2 0x50c0a08736817f)) (q (w 0x31be09d86a68b03 0x1da1d8c3b30761 0x25f40154077872a 0x31c62ed86c492fb) (w 0x2bce16a853d15e5 0x314239ec9890e79 0x2446334c518212 0x31ce234849698cf)))) (q (q (q (w 0x20da1f8c2c707e1 0x140a424c84908fa 0x158a281c7b9097a 0x1d923dcc4bd097e) (w 0x11423e883704fe 0xd8a63ac02b029a 0x21c1b14a25944a 0x31e65ad8a4098ef)) (q (w 0x1064437882305c1 0x9fc3ad4c7b8836 0x10f408381090f5a 0x1cfc4f687ca8f5b) (w 0x53c09887ff0fee 0x28cc06049ed8056 0x4bc46f81091772 0x107407287ac91bf))) (q (q (w 0x22c3d64a338056 0xac20e8a3311be 0x1f2c03689ec91bf 0xac0a787eb0e7e) (w 0x28ce08e843c93db 0xf7c4f64c7d92da 0x31f446f802b083a 0x5fc56748df92e2)) (q (w 0x126a4f6c18102f6 0x18246fc02b11be 0x148c58f405580aa 0x2c7e09b873680c3) (w 0x237a589c0e51625 0x1faa46fca490e2e 0x9d463d4afd95fa 0x1074343841308b2))))) (q (q (q (q (w 0x237e46f8afd0056 0x2bf60158a01175d 0x2bf263dcbad0d95 0x37c54f48df91be) (w 0x31fe525843a98fb 0x126a640c47d1071 0x299c5368a4b18ea 0x1ce246fc02b11be)) (q (w 0x25b239cc133027a 0x5345d74c75918e 0x1db2642c02b1907 0x321e015814d04fe) (w 0x1d5a644c0e307e9 0x4f43b94b1f963e 0xf7c3f94c8b8e9e 0x1274525814d191b))) (q (q (w 0x237c5ee802b092e 0x107455f87ac991f 0x2f740158a390056 0x10746468c8f11be) (w 0x1eb251cc02b191e 0x292c24d814d1276 0x2e6401588df17ba 0x27b446f8afd1472)) (q (w 0x237e11586f88f5b 0x212a51cc16b17b1 0x11f43c14afd9902 0x23ac5d747838f0a) (w 0x1faa3c2c02b0f5a 0x1d9a3d6c7ed08fa 0x1dfa3f6c76508fa 0x29924d4c7f71352)))) (q (q (q (w 0x174c1f88a4b09ee 0x2f6601584911332 0x1fac39f848d0ff1 0x320613787ac891b) (w 0xac0a6868717b2 0x2f642d78c8097b3 0xac0a687850d0e 0x32362788b4297b3)) (q (w 0x2b443f6cc810fd9 0xac0a6878517b2 0x32065ee833c97b3 0x292c27b84ff03b9) (w 0x320424885d317ba 0x116422b8999168e 0x1e145ec802b08b6 0x13fe3dc833c83bb))) (q (q (w 0x3040e981771729 0x1dfc48a87f89903 0x289c13787ff0fee 0x53c0a481310c06) (w 0x13fc0a68687088e 0x116c22c845717ba 0x28ec3c2802b17b2 0x28ec5cd44ff97b2)) (q (w 0x16bc4fa86cd09fe 0x5343c281dd0c0e 0x2b820eecbd90056 0x174427884d7035e) (w 0x7745128bd889ff 0x126c5338a6e83bb 0x77424e842b0836 0x292a343c02b0f0a)))))) (q (q (q (q (q (w 0x1274215849b1332 0x2f743c2802b03ba 0x2f7418549158d0e 0x1a1c48a85ad13eb) (w 0x77424e842b0836 0x3b20eec02b0f0a 0xac247849301be 0x123c1f9468783ba)) (q (w 0x2ad23c2c1dd0056 0x26e248ac02b083a 0xda445f4a25918e 0x5c25088bf83ba) (w 0x205c40f8a191292 0x545dd88230f9e 0xac1c9800b0022 0xa9c3ab4a6f83ba))) (q (q (w 0x1c0434782bb04de 0x7741b48603146e 0x28cc1fa46038456 0x77424984950e03) (w 0x292c5ac44958056 0x28ce0ee802b073a 0x1fe45ecc2711111 0xf52519ca33191f)) (q (w 0x44411896d04fe 0x12564f684951466 0xaa648c14d13b9 0x125430381dd1462) (w 0x128448286a69463 0x25240808585088e 0x26bc40f843b1432 0x2c0088823102e)))) (q (q (q (w 0x2eb451989058c0e 0x12542da85b31462 0x222c1e98a5c9433 0x7740158a19104a) (w 0xf4e4f684950c0e 0x25b44a4827507a9 0x125600580111046 0xac2478b5d1495)) (q (w 0x24545d74a1983ba 0x32145d684951432 0x24561388890892b 0xc743c280df175d) (w 0x10ec0ee802b1496 0x32145d68905063b 0x12542da85b30c0e 0x1254303831c8f0b))) (q (q (w 0x31ea18ec785104a 0xac0a788d11626 0xc7416c82dd0752 0x251c0ee83d30a96) (w 0x2894525431d8056 0x774015838b091e 0x10f408e897c8753 0xe1463a8a4107ea)) (q (w 0x29241d481dd0056 0x24c21d4c31d0752 0x244095812d01ca 0x128464388bf0fb2) (w 0x2f7c3388b9310be 0x1fcc43188670e92 0x13040bf84bd10de 0xea40c084bb02f6))))) (q (q (q (q (w 0xac18e83910726 0xc94525431d83ba 0x106c1f88c1303ba 0x1c021d4c5af0056) (w 0x106c1d484990b5e 0x237a18ec31d0056 0x29dc53983d3854e 0x299c57e8a5d12b2)) (q (w 0xda4536878314e2 0x116c0ee8447063a 0xac24ac45d08ae 0x219c40d82e08e03) (w 0x5c1e986a68f07 0x4400a8825102e 0x116c22383690016 0xe2c3c1839308ba))) (q (q (w 0xac22b87010722 0x1e223c2c1dd068a 0x218c3a4887307a6 0xda43c2892107a7) (w 0xe4c22e845b088e 0x1c041c8838b0f06 0x7741a2802b08ae 0xc7413887ac8e03)) (q (w 0xf7a3c1c31d1092 0xac1c887f9029a 0x1dca3c2c78303ba 0xe144be8a9304ea) (w 0xe443fc881b10ce 0x22243c281dd0056 0x77401587830722 0x2eec0cf8a6e8f0b)))) (q (q (q (w 0x1e143c1800b058e 0x1e162ef84af0c0e 0x1fcc3d6ca93175d 0x7743c1838504e2) (w 0x1c040158c850932 0x21bc3d647d98f0a 0x7743c183850fb2 0x1c040158c850932)) (q (w 0x4dc30147838f0a 0x10ea301c7370eae 0x1fb2380c7830e02 0x231c094431d863a) (w 0xac24984391242 0x290c3fc443983ba 0x9bc30187708927 0x1cfa301c02b0292))) (q (q (w 0xda430187f71342 0x1ffa301c13103ba 0xe44249860313ba 0x774015831d0726) (w 0x1d8c13789488c07 0xa6c0058011002a 0x266418e84390c06 0x2a1a3c1c7010c0e)) (q (w 0x5412647858202 0x248414d47ad8592 0xe4438088671036 0x175214dc1dd0056) (w 0x1be23ecc4c1097a 0x209440b8a27052e 0x115c3ec89371776 0x1c041b48447091e))))))) (q (q (q (q (q (q (w 0x77401583930722 0x10ec18e86030536 0x305421c431d8f06 0x774015848f0e02) (w 0xac4a3831c8873 0x10bc24a8498863b 0xac18e814d0e02 0x1a9c07a8702892b)) (q (w 0x209440b84450f9e 0x2c00880151776 0xa6c22e845b088e 0x10bc24c84950872) (w 0xac18e814d0e02 0x10e41e9897c8873 0x117424a83930536 0x10bc24c844708b6))) (q (q (w 0xac380831d029a 0x77214dc1dd06d2 0x1b342a4431d864a 0x299c5258a5d063a) (w 0x178422b83a914da 0xa6c0ee802b175e 0xc9638b829a863b 0x2eec5cd431d863a)) (q (w 0xb2425d8c7e8753 0xe1414d85e1160e 0xac18e838b0722 0xcc0ba431d83ba) (w 0x16434383f30176 0x53433e87d50252 0xac20e80df1372 0x264202cc31d064a)))) (q (q (q (w 0x3c205dc29b0bc2 0xc9c05d80cb01ba 0x2d6c54984991496 0x53414d81dd0cfa) (w 0x299c536802b063a 0x16602c804508fa 0x2c1c16484bb145d 0x1641c283910bc2)) (q (w 0x16614d81dd0056 0x16414d85d91289 0x1ce458f402b8056 0x2ee5d5856680b3) (w 0xbe019802f07ed 0x776305860d1111 0x1d3214dc5b31911 0x5043b8431d8286))) (q (q (w 0xc7618e8852864b 0x1d1a1c2c59915b1 0xe2e2c08769027a 0xac0c786630401) (w 0x10e662a885487a7 0x13ca192c32510a5 0x14dc595447d846a 0x184430b8890892b)) (q (w 0x1d2c0c7873e8977 0x1ee0ce807a8b03 0x13720d9c1b30a09 0x216a282c303033a) (w 0x18442c544398872 0x21dc0c787f88b17 0x185e0a7849c8c07 0x4ec42a4663873e))))) (q (q (q (q (w 0x14dc3da46878f1e 0xac1f246cd92ca 0x122e015848a87cb 0x1222243c02b090d) (w 0xac24244898056 0xfa601583e8890b 0xf9a1f5c02b07d5 0xac46d43e78056)) (q (w 0xd6601583588df3 0xd6a1aac02b06a9 0xac4c5435b8056 0x1c0e0158a888e03) (w 0x22a239cc02b1421 0xac32947838056 0x1cbe015872e8ca7 0x1cca3e7c02b1555))) (q (q (w 0xac30247338056 0x1f560158b3e8c0b 0x2cca146c02b0519 0xac03547ed8056) (w 0x21260158b2e80d7 0x225a42fc02b15a9 0xac5bb48638056 0x860158020912f)) (q (w 0x22c2454c02b16a5 0xac33248b18056 0x22fe01589ee8ccb 0x2d5245bc02b116d) (w 0xac55e48c78056 0x237e0158ba491b7 0x229a482c02b16d9 0xac39648a78056)))) (q (q (q (w 0x1c7e015871e8e5b 0x2fca490c02b156d 0xac5f6497d8056 0x26460158bfe9317) (w 0xd324d0c02b13f9 0xac39d434d8056 0x2ce01580b28e77 0x1d1244fc02b113d)) (q (w 0xac4a747458056 0x23fe01588fe929f 0x1cc2487c02b121d 0xac45047318056) (w 0x26e60158b229143 0x275a3d3c02b0f4d 0xac06d49d78056 0x133e01584ce81b7))) (q (q (w 0x20124f7c02b1559 0xac5a648058056 0x28460158c3c93fb 0x2f92015c02b1181) (w 0x273c54884f10a82 0x2866308888e9183 0x28961a58af90615 0x31ca517c42b1715)) (q (w 0x1722518c86b103e 0x11a45188a470bb6 0x286440f886b145e 0x28c61068020945f) (w 0x2b7a519c06700da 0x11a42cf8a491296 0x29742128397073a 0x2864517881f10d6)))))) (q (q (q (q (q (w 0x15ee164857a9433 0x212a517c6bd07d1 0xe445cc4a438c22 0x43c02a4a498836) (w 0x159c1a7809f03d6 0x27e30887fe80ab 0x21f2087c6110ef1 0x1844439434f8c22)) (q (w 0x299e308882490e7 0x20e2536ca3b0475 0x19842b34a6f8c22 0x2e2450c453b8a76) (w 0x286630888848cc3 0xc610680310341 0x3072538ca4b092d 0x29e42ea4a7380ce))) (q (q (w 0x82c61c820c94ef 0x155c0f08aa89513 0x24242444aab8ab2 0x102c207869c9213) (w 0x2ab617183588817 0x2e32478c5db11e1 0xa9424e4ab7872e 0x2af6577888e854b)) (q (w 0x1bdc24483430aad 0x4aa1bdc37b0d86 0x2b5611e80a38146 0x1e42050c0a10479) (w 0x1d4211ec88f054e 0x7cc08d4afd8456 0xef405a86728237 0x19ce0d281fa83e7)))) (q (q (q (w 0x2a3a195c5410655 0x224a0f6caf903da 0x2aa2583c1c315de 0x19cc0cb4b1f835a) (w 0x2c8e21183f48ce7 0x4a4597c0fd0d35 0x2cfe09287a11667 0x704313826b02dd)) (q (w 0x7f40c3818d037a 0x1d425a6c66703fe 0x4ec3c88143167e 0x2cfe09881410eea) (w 0x36406e8a5f0d35 0x1dd43c88751167e 0x2cfe0a0813b0286 0x100439989070909))) (q (q (w 0x36434d44858c2a 0xd7c41a461581ba 0x2d561a3851a96a7 0x215c09b845d0f21) (w 0x23445b6c751167e 0x25ec34d4b778262 0x1e845bb897b8c2a 0x1a2c5b6c13116da)) (q (w 0x2cfc42b881f10d6 0x2e264ab87ce96ef 0x4a25c5c00d1789 0x1e441a4811501d2) (w 0x2a4c5bb8751026e 0x4c424c881f10d6 0x126c59f885716da 0x2db459f88570262))))) (q (q (q (q (w 0x1d4409b87910202 0x9fc44640e996ee 0x11ac4ac846f022b 0x215c098881f10d6) (w 0x1e4409e8751167e 0x2db607487750266 0x2db424c8a470229 0x324098881f10d6)) (q (w 0x4f43a88b3f10ae 0x3a43ba81330f22 0x4560e1828c81d3 0x17a191c32309cd) (w 0x7b2032c36300ca 0x12bc5a144e78722 0x11ba53cc5ad14f2 0x299c52383970292))) (q (q (w 0xac42c588730976 0x17340bc88e2967f 0x139c54785ad0476 0x15dc1858a3b09e2) (w 0x106c330856d0922 0x299c52383970856 0x162c15888730976 0xc2c51280e08617)) (q (w 0xe5c212842b0836 0x21cc25d8a67148e 0x35a185c2b10b16 0xac443984bb14ce) (w 0x126c02a843c81af 0x12ec5338a47072e 0x156158858b10e6 0x27cc0dd88a30041)))) (q (q (q (w 0x18cc37380f50516 0x131436e86d5087a 0xe5c24d84df0aba 0x14e444282950942) (w 0x19844398a67148e 0x2f0c02a85210b16 0xac425d841b1486 0x1e5418580d710fa)) (q (w 0x1e943ff4491967e 0x1e5414a86dd0c66 0xec0da823a89cf 0x139c26581850422) (w 0x47408381d31236 0x3d40a78109023e 0x198444284a1167e 0x10f415884bb0b16))) (q (q (w 0x14e42a184910cd6 0x21f45e1830500aa 0xc2c20d8a430856 0x291c1cb80d70936) (w 0x162c43984bb14ce 0x13c453c403b8562 0x15b44398a670076 0x12ec20d858b0cc2)) (q (w 0xee308830b0562 0x1560bc85a714ed 0x147c04d820506e5 0x2a5c303805506c6) (w 0x23bc53385890ba6 0x271c5bd86d30722 0x19842b6803b10e6 0x288c15884bb0b16))))))))) (q (q (q (q (q (q (q (q (w 0x162c4398a67138e 0x15601d82b10976 0x12740a6826f021d 0x26e01d82b1013e) (w 0xe744398a671495 0x26c38b858b0562 0x162c297809a81af 0x10ec158887314ce)) (q (w 0x3c0048bce821f 0xbac274834e823b 0x290c25d858b05c6 0x27a0dac05514de) (w 0x1b544ef8575048e 0x173c26f8583098a 0x2ca41a784a10ba6 0x15401d8607036a))) (q (q (w 0x12bc04d8a67073a 0x12ec2c586610ada 0x43c06b8a190562 0x16bc5be8ae680ab) (w 0xe4425d803b00aa 0x25441588a670b16 0x12ec01d80550b5e 0x16bc5be8a710b16)) (q (w 0x299c439803b00aa 0xee158858b0976 0x1e1a02ac61d17dd 0x186c42a409b852a) (w 0x5fc02a409f8c3a 0x202206bc18102f6 0x1f4460c410f8c3a 0x74a0dac03b130e)))) (q (q (q (w 0x2f4a0e7c1cf113a 0x214208cc1d10232 0x16ac2e541d18c3a 0xb8457c83dc840b) (w 0x35a158cb8305f2 0x214a182c7b90722 0xc4105430b8c3a 0xd3e30e88568063)) (q (w 0x70c0e8850d0942 0x18743f743738616 0x2e0c27d81b88923 0x27a0dccc1312a6) (w 0x12ee01d85db128a 0xea273c4fd0ba9 0x29b42b444e9965a 0x2e0c2a085f309ce))) (q (q (w 0x254c1c681b509f6 0xec3e8810f09d2 0x27a0dac4bb060a 0xc7c6368c190856) (w 0x6d416782d705b2 0x251c08781ee836b 0x12ec182803b036a 0xe541c9809e836b)) (q (w 0x2a040da4305836a 0x187441441b5860a 0x18744264305836a 0x235c45788ec863f) (w 0x1bb437486670dae 0x8e4119802106e6 0xd3c2508305013e 0x8e6109830b03a2))))) (q (q (q (q (w 0x57416183b3161d 0xf94572806f003a 0x1ae436b88d703f6 0xdcc37686e90cce) (w 0x152c4c385b90386 0xd3c250831f013e 0xc140e882eb0616 0x334394812c803b)) (q (w 0x1b7c0df863686e7 0x2b94286815d034e 0x22d437584c50996 0x5641b983e90d76) (w 0x8e402a82510b22 0x27c2a585b9021e 0xc2c1a784a1063e 0xc140e882eb0862))) (q (q (w 0xec2ed843b08ce 0x107c41d801d0042 0xfec1868213130e 0x26741f785210a82) (w 0xec255809d03de 0x43c06b809f130e 0x136c4a985c8803b 0xec00e85d9169e)) (q (w 0x43c06b809f130e 0x69e5e084ae803b 0x239429f84151686 0x742d684f115f2) (w 0x27c4c381b50076 0x1c1200ec10f01ae 0x1d1a04fc18f048e 0x6d6182806d0c3a)))) (q (q (q (w 0x35c087889909d1 0x176c01d401d803a 0xc362d68c8c8473 0xc7e2d684f109a9) (w 0x7600e89450075 0x721b9c46d0d89 0x256424d401d8472 0x55424c4239829e)) (q (w 0x251c01d441f88e2 0x53c3318be88857 0x11c40a484988a5f 0xec4a389868a87) (w 0x6d60da890e8aef 0x162600e8c0b0ba9 0x16b441d81b503a1 0x8cc01085d31616))) (q (q (w 0x84c25d84fb003a 0x744250809e836b 0x12bc18585e50386 0x146c010834f003a) (w 0x7a40f185fb0b06 0x84c0da80550462 0x2cac24883690742 0x162400e898307de)) (q (w 0x35c274895309f6 0x10ac01d85db021e 0x13ec59c84bb0aee 0x35c08784e912a6) (w 0x7401d85770856 0x176445d401d8976 0x135456b4055902e 0x35e2d6809f89e2)))))) (q (q (q (q (q (w 0x43e0088015002d 0x6d62ea86070ab5 0x74274845b0609 0x1b5c334401d8076) (w 0x246433884a10e5e 0x2f5c0b487c117f2 0x1ee400e85410a6e 0xee2e984fd09be)) (q (w 0x1b5c263818f1085 0x137c00e88ab0e5e 0x5a448c86710942 0xb8c5cf41d197ae) (w 0x7439786d7098a 0x246433884a109be 0x2436081d102d2 0x4c45c8bd70a2e))) (q (q (w 0x152c3dc84fd001e 0x262e984fd17f2 0xcac2ed81b90bfd 0x2601e803b0012) (w 0x843028929182d 0x84c00e80670122 0x5c10e88fe801f 0x5e00e86831292)) (q (w 0x4c27e800f0ad1 0x2340408021002e 0xd8c0338091010e 0x3e29b8b7b0f72) (w 0x1752009c95311a9 0x5d4009803b89f6 0x2dec00486070f72 0x31dc55f800f0b42)))) (q (q (q (w 0x4e5c18ade801f 0xf740098541001d 0x1ee45bd80090b5e 0x1304321400997ba) (w 0x4e0da85ce801f 0xa3c0a182131211 0x25943a48bb7088e 0x5a600e8943109e)) (q (w 0x1b0a0dac18312a5 0x7448241b98f06 0x10a0f1c36903a3 0x78c0988bf1119e) (w 0x254a021c38d072a 0x97402183059012 0x5a41c681b50552 0x139c1b483950722))) (q (q (w 0x278448240438bee 0x7402182ab060a 0xe541c88169071a 0x2c5c00b404386d2) (w 0x2c1638011002a 0xe340108953002f 0xda41ca839102d2 0x25842af87b4836b)) (q (w 0x5a40da838d1776 0x10c1b483950722 0x14dc45d87b4836b 0xe345dd8952860b) (w 0x252c2d781188617 0x5c00787b5170a 0x6d4182830b0042 0xe440b4838d0086))))) (q (q (q (q (w 0x4a021c369072a 0xe5400b800f801e 0x3a00bc0430027 0x5c010400f9776) (w 0x8200bc043001e 0x5c223800f0026 0x265bd80090bb6 0x160c596803b12a5)) (q (w 0x20b440182470aea 0x243f5872f1366 0x12840048835003a 0x141c255809d106a) (w 0x3e5bd8009105e 0x240078b751061 0x244b486d28013 0x267c302400996f6))) (q (q (w 0x4e1158556801f 0x5e302899f11b1 0x159a01dc92f0f9d 0x2c145784043872a) (w 0x26454d411994fa 0x5a637586048133 0x148c3068783155d 0xc2e5ab8968836b)) (q (w 0xd8a195c14d1245 0x20f4234434f8712 0xdd4245442b8d16 0x4660a981188923) (w 0x1cca25dc263075d 0x2e845c044d58d5a 0x13a610e889e89cf 0xcc22adcb890bd5)))) (q (q (q (w 0xffc34e455f866e 0x19fc3e5457787fa 0xa2c10981bb0386 0x194c319829511be) (w 0x3d409887f70fd2 0xdc41b6869c8b13 0x2444d6896e86db 0x2bdc0f787fe86e3)) (q (w 0x84c44d87e90fe6 0x3d4466820f0376 0xdc096813106e2 0xde04889a70122) (w 0xdc630784511209 0x2445b284d30421 0x162c52b8c808b17 0xd9c01b80910c0e))) (q (q (w 0x162c1b345918122 0x25222c5c0370122 0x16442c581cb020e 0xde3038445006e) (w 0x26c44a48109135d 0x1dfc14a85c68b17 0x26bc00e813301ea 0x25d410980dd0ebe)) (q (w 0x162c01a82110376 0x8ac44f45918efe 0xa542e3c01d0b4f 0x14dc31a8b248b97) (w 0x116c37e85cb0ff2 0x6622e5c77f0c0e 0x30fc39841998466 0x16242e587ff1152))))))) (q (q (q (q (q (q (w 0x3d42c58007052a 0x4b4098877f135e 0x164400e88dd0e7e 0x162600e889e800f) (w 0x164609b858b852a 0xbac2e5ca2f0e65 0x2144d889488b9b 0x2a1a003c0070116)) (q (w 0x1c08080070c0e 0x2b942508896800f 0x1ccc11586d70d5a 0x194436f8bbf0e5e) (w 0x1a14361897f089e 0x1dfc39f83770f06 0x1d7c17581450296 0xff41ff84010fea))) (q (q (w 0x1f9c3f88ba30f52 0x1fbc00e80370fd6 0x22c42f2c131000e 0x1fbc00e83770262) (w 0x17ce01b87eb000e 0x1bf45f084ef0fbd 0x1fe41098369025e 0x22c406687ff088e)) (q (w 0x27bc3818a111372 0x2ebc2d687f50b9a 0x52c03f81470efe 0x4c42f285f30e7e) (w 0x1fbc00e80370fd6 0x28443fc45e5800e 0x4d44ba87a9046a 0x2c843bf89490ebe)))) (q (q (q (w 0x23440968aa3017a 0xdc3f5807f1856 0x17ce00387ef003a 0xddc321c01d1161) (w 0x1fac2f285f30e7e 0x198e00387ef006e 0x19f433d89031545 0x4fc09c875f0efe)) (q (w 0x4fe00387ef03ea 0x19ec48188bd1291 0x198c3d4875f0cfa 0x7d42f9873f027e) (w 0x4fe2f280070fde 0x4b22f2c4eb0251 0x23e406f867b13d6 0x1cfa331c04503ea))) (q (q (w 0x4d424583770be6 0x1ea400e80370fd6 0x1c3f786630ebe 0x4a407189028be7) (w 0x1b0c2f946638256 0x198c275877f0f06 0x4fc022801d03ea 0x17cc0458bbc8be7)) (q (w 0x28b22f9c13f008a 0x89c36c46638296 0x12244a68bbf0446 0x11ec331873f06ee) (w 0x1fc43c186850d86 0x4c400e879b0fce 0x1ea41bb88b08cd3 0x5140a3875f0e7e))))) (q (q (q (q (w 0x1fac00387ef003a 0x19ae2f98131006e 0x17cc33586690efd 0x1fac09f86fb0ffa) (w 0x4fe00387ef006e 0x7401b85cd0fd5 0x25542d887f513b2 0x4fc3fd85b30b56)) (q (w 0x198c39f45f3800e 0x7d44808377025a 0x1c2d587fd0fde 0x4fc01b87eb0ff6) (w 0x2eba01bc5f3019a 0x4fc3fd85ab153e 0x13aa331c5f3019a 0x4a4096877f0116))) (q (q (w 0x1cfc45881310272 0x17cc06680370cc6 0x1fec2d985ab12aa 0x1c3f7801d027e) (w 0xde14b855a800f 0x144209fc5850e59 0x91c146416982d2 0x7ee10f81fa8ab7)) (q (w 0x20522f9c4db0011 0x198e16082c50a16 0xfa41f583bb076d 0xac629c82b0876f) (w 0x163a1f5c3a30c2d 0xa5c01b85e7078a 0x24fa30bc7830e36 0x198444646318c62)))) (q (q (q (w 0x1836306860b110e 0xe3417c895309cd 0x139e3188c04871b 0xe92020c04101dd) (w 0x84401040ef9516 0x18c60a98a68874b 0x221a330c14914d1 0x84c27a46698466)) (q (w 0x109c216838e89eb 0x4460888850871f 0x209a335c9e90e05 0x19fe58280c902aa) (w 0x28bc35dc01d0e65 0x1b560a089e48d8b 0x215236cc21f1115 0x1f6a2d2c5a51796))) (q (q (w 0x29742b146dd9826 0x1b3c2cb8a908dd3 0x5fc31681ec8d9f 0x1bb618b8b1e8c5b) (w 0x10d237ec31f1035 0x2a3c1e4899d14ba 0xf265db8a9116f6 0x1c1620180d107d1)) (q (w 0x223a394c39106c5 0x1004243460d8c1a 0x66e2d6819a8e5b 0x2f5227ec4fd0ad1) (w 0x23443604749897e 0x14123d4c67d0f42 0x17644ed45058b6a 0x133e30784ce8f83)))))) (q (q (q (q (q (w 0x30123e5c46318e1 0x17844d5461b8c36 0x1f6e0088b8a8fa3 0x18b2413c4711489) (w 0x1864248462d863e 0x20ee16e8af28923 0x28fa1bdc61906f5 0xfc456547b98f72)) (q (w 0x21ce1f88a649087 0x23023dac9650f69 0x60c08e489d8b5a 0x60e0af8b6a823b) (w 0xe3a273c61d09cd 0xc7c367438f885e 0x183e30789ee8d9f 0xaa451c60b13f9))) (q (q (w 0x16b427f402b8c26 0x7ce16181f289ff 0x3ba1d8c2c30761 0x76c58340ef85ae) (w 0xfc61f88a4a9157 0xaea45dc3931501 0x178461b42bb803a 0x20ee168883a917b)) (q (w 0x4fa0bec17d1139 0x184401b413f8c16 0x184630c8a10806f 0xc3230cc2d10ef5) (w 0x1764366430d863e 0xc162ec83048d9b 0x1b6a077c2db01dd 0x1b3e4e78a8f0d9e)))) (q (q (q (w 0x26da36dc0dd0f99 0x10bc300477b8202 0x41c181816a8c03 0x16cc6278a3507f2) (w 0xa7e14f8b268607 0x316a1fcc06d0e9d 0x315c30247cd89aa 0x23063088888913b)) (q (w 0x2b6a0dcc1b91141 0x125a0f8c5ef03e2 0x23ea450c7b90832 0x20ca075c96f01d6) (w 0x63c1d248cd9876 0x22643cc48d9830a 0x119c15643c7878e 0x1e1c09b8746855b))) (q (q (w 0x404089479993c2 0x23b63d08a3891c7 0x225a27ec23309f9 0x23e61aa83390582) (w 0x227a480c1451545 0xdbc6124909944e 0x60a48cc4870916 0xa24143804f03ae)) (q (w 0x11bc1cf867e83af 0x25641d180ee8cff 0x3243528a410726 0x3be5248a708193) (w 0xe4e27883c716f5 0x8860368221121d 0x1fdc1e3c2711105 0x24be14a878c9247))))) (q (q (q (q (w 0x1cc22a9c5230aa5 0xde400949458386 0x252e10f85568027 0x230641b88c110b1) (w 0x1ddc3a9842b10b1 0x208c09981370276 0x50c3a9495190de 0x39c312496590b2)) (q (w 0x39e135826d15da 0x25d60e0806f07a5 0x142a069c0d3180d 0x131a19bc3370682) (w 0x2a3a285c1ad034a 0xac24bfc9cf068e 0x177405f42b185b6 0x98c4a740bf8952))) (q (q (w 0x260e14b81c3069a 0x261e3ab813b0ed1 0x1fda4cec1330f0d 0x100445848e191c2) (w 0x26ae0e188c2934f 0x2f8433d80d91409 0x22ba4d6ca9f1856 0xf4c39785090dae)) (q (w 0xd6e17584d506b6 0x292a26ac1070225 0x6bc2e849af907a 0x1e620d7c2fb139e) (w 0xca24d8c1311546 0x16ac1858969148e 0x2bd41d3430b8b2a 0x40460143298842)))) (q (q (q (w 0x1e406e8126874f 0x271e07a8112936f 0x216a007c00f0ab1 0x222a4edc8550166) (w 0x225428d49e58cca 0x27a60438bd2912b 0x22a4482854f006d 0x87c00b897c93d7)) (q (w 0x39407186b2802f 0xc0c083879c93df 0x3f43594303946a 0x2f5c17d49fd81fe) (w 0x177461b46a18d42 0xb842cb85ce940b 0x159c28c81cc9423 0x177450285390a76))) (q (q (w 0x2d7442141cd870e 0x14ee11587548a33 0x28162ef89c50f39 0x51c52f8aa70259) (w 0x53c6154a1980fe 0x185e38686169447 0x143433284e50ae2 0x2644375852300d2)) (q (w 0xa5c0da86530c66 0x185e2728616944b 0x28942b889d50aa9 0x267c034850d0cca) (w 0x194c31989910dd6 0xcfc14b81b5078a 0x285a034c523006e 0x9b419f8069062e)))))))) (q (q (q (q (q (q (q (w 0x26444cf873b0aaa 0xdc14b81b5078a 0xbf402240698a46 0x15bc1aa83e5106e) (w 0xc5e35e86ad0a12 0x189c1ac801b07d1 0x2a3405a8331076a 0x138c43d83170af2)) (q (w 0x1f0c34e83130632 0x1af4356886d1042 0x277c4c886eb0e66 0xf142a581dd0f9e) (w 0x148c01b8297036a 0xc4e35a86a9038a 0xb2c5a084a11551 0x264437585510626))) (q (q (w 0x148c30b84e5006e 0x8940b7854b03ba 0x8a643682290f86 0x22fc1b68961106d) (w 0x91c3d284af0452 0x185c01081bb0ada 0x84c10f8a2509ca 0x21b441087c300d2)) (q (w 0x152c0ee86530c66 0xdc14b81b5078a 0x77613588830a46 0xd641bb8ac910b1) (w 0x9ac0b786270046 0x21b441087c3175e 0x6a405780cd0ffa 0x82c519818504d2)))) (q (q (q (w 0x84c4b0883701ea 0x1aac32986750ffa 0x271435942298c0a 0x30ac098889e8597) (w 0x3d43a98c210426 0xc4e00e872b0506 0x1e4c0a18b9710b1 0x1dda18bc591113e)) (q (w 0x227c559813d01b2 0xc5c04580850d66 0x6ec00e83130452 0x220c0df872b038a) (w 0x8a6141828501ea 0x1cea064c1550191 0x11bc3a883690456 0xa0e40f886b0cfe))) (q (q (w 0x1fea142c15515f9 0x71a189c77504de 0xfc125865b0002 0x9dc13781d70c9a) (w 0x1efc329889f0c66 0x7407481f510d2 0x63ba888f054e 0xfe53e8a4b15e1)) (q (w 0x310422c852d1495 0x92e2f082f2838f 0x233c33e8b610d35 0xa96152849a85e7) (w 0xc5e44682710ff5 0x12644c784711579 0x1e0c342889f029a 0xc5c21780e9003a))))) (q (q (q (q (w 0x55c2fa43318626 0x87c10e88870ea2 0xc5c21787e10662 0x185459941578626) (w 0x1e84468897a8663 0x1d4219fc3130296 0x743f0833f09d2 0xf9614b83b581d2)) (q (w 0x6b418c85bf1619 0x3a459a890489d3 0x223c00e815710ae 0x5144c743e587ca) (w 0xcfc1f28c4b05e6 0xed4189815710ae 0x24143c1833282af 0xa3c1158383003a))) (q (q (w 0xe3c50042f381d2 0x207c43582f310ae 0xe3c2a1898e8667 0x215a19fc81f10d6) (w 0x221c3a8814d05e6 0x2954268825a85e7 0xeac618869b184e 0xccc179867b067e)) (q (w 0x96e44381570ea2 0x2a7c30a8a5f131d 0x96e189815704b6 0x96a179c3411189) (w 0x2f1c198425b8bb2 0xcc60ab81450cf6 0xa0a199c2030dc9 0xdc442b415382a6)))) (q (q (q (w 0x55a141c3690722 0x4c444382831476 0x22a2141c88f0f22 0xcfe44782130262) (w 0x1d441c7c22b0b21 0x1e0c60d43ab829e 0x114439889c71102 0x8340dd83ab10ae)) (q (w 0x55c0488283067e 0x223c3c882a1003a 0x53c00987508507 0x148c515845110ae) (w 0xc4a19fc01d111e 0x8d42b34313829a 0x17ac1b48c4b0a42 0xc4c42b845106e2))) (q (q (w 0x1bdc38d833f110e 0x4c40ab88810f06 0xcfe41a801d111e 0x1044588816d012d) (w 0x17ac1b7836b0786 0x1c6c24484cf0bd2 0x20743c184510d86 0x1e4442b88350262)) (q (w 0xdd41b8416d8eea 0x52c62583708757 0x4c442b83ab02da 0x5b641a87910542) (w 0x55c11182270001 0x5340a78751113e 0xcfc283801d0262 0x1e4444782a10506)))))) (q (q (q (q (q (w 0xa0c19f850702da 0x7444787910542 0x3fe07f8b2e8003 0x5b600e82970e61) (w 0x982141c4950609 0x22343ba85a1018a 0x1dd2062c27104de 0x3143fd43058662)) (q (w 0x8c41198671131e 0x31611f828f02ae 0x207c59585db0f69 0x119c07f8440867f) (w 0x14dc2a08bab17ea 0x263c19f85db02ae 0xa34398828f018a 0x31600e816d111e))) (q (q (w 0x18441ba83db06b1 0x74317890482db 0x29ea19fc5db01d2 0xed623f865d0662) (w 0x139415182570369 0x22c418c8c250547 0x22fc0d5881d120a 0x223c3c186f7146e)) (q (w 0x3a400e8881067e 0xc120d5c7bf10d2 0x24121f2c88d0822 0x6ac074801d167a) (w 0x2e042e18b908357 0xcc43c844418fae 0x2234220888f06e2 0x22c423f8a7b0802)))) (q (q (q (w 0x740748905088e 0x2d1a198c1ab110e 0x9c44ec44418cba 0x1784220888d0c12) (w 0x318406243318662 0x6ac44384470376 0xc400e80e9120a 0x221c0ab833115c2)) (q (w 0x46a062c33f0356 0x3fc2b286e507a2 0x13c44e78ad905c2 0x2df4062897f126a) (w 0xfec40f886b076a 0x6ac44388b1088e 0x1e4419884af02ae 0x241419f888f06e2))) (q (q (w 0x1e441f2801d01d2 0x22c419f888f06e2 0x19c2062c01d01d2 0x14842d085570cd2) (w 0x223c2ff80ab0bfa 0xffc3fd826d12ba 0x20743df86070cba 0x111c00e815710d2)) (q (w 0x19c2055c28f0426 0x137c0db85591082 0x84c0ab803d0ba6 0xc5c44f80ab157a) (w 0x24141fd80c50426 0x1bdc34280e91162 0xc1201ec01d0f06 0x227c4c787fb04de))))) (q (q (q (q (w 0x221a055c0e9003a 0xd4c5a940c58ad2 0x2ea07fc36905c6 0x143c07f84c9030a) (w 0x220443c80310376 0x159c2778a8f0a42 0x1cbc36b815709fa 0xda400e86050dd6)) (q (w 0x1d4205dc213007a 0xdd41c188351412 0x55c05d811b910e 0x31205dc03d06d2) (w 0xc5c05d84df0aa2 0x2ac109803d06d2 0x307c12c87028177 0x88c1c0837d02de))) (q (q (w 0x1d2404182510ea2 0x6140d1820b041e 0x3a4434881d0f7e 0x223c00e87830e36) (w 0x148427e85b90176 0x2ac10981570ace 0x132205dc03d06d2 0x1cbc36b80bb0e32)) (q (w 0x137c5478879003a 0x84c01e83690ad2 0x1fc0ab40bb8156 0x2e3c2878880818b) (w 0x1974062820d0376 0x181437580ff05d6 0x14845478879003a 0x2ac10981570ace)))) (q (q (q (w 0x2ec625883506d2 0x30b426440c5807a 0x137c05d8c4b018a 0x1b5c547856910f2) (w 0xf41b4801d0e5e 0xc5c0ab80ab0426 0xf41b481570236 0x2ae17a85ba807b)) (q (w 0x600082851151 0x303a05dc19d1499 0x9bc44687750b5a 0xf442b881f04e2) (w 0x2c1411e40c58ff6 0x215c40f886b08d2 0x9b412940ff807a 0x17ac1dc852904e2))) (q (q (w 0x3fc1708ae90bd2 0x1efc24c8a63088e 0x215c40f886b10d2 0x1e0c38d8881007a) (w 0xe643a840ff803a 0x1cec2a9822b179a 0xf442b881f10d6 0x211a08dc369018a)) (q (w 0x2d6441a83b91662 0x46c443839114ba 0x1efc07f83fb1132 0x215c40f886b103a) (w 0x22040628879007a 0x1ab43c186f706d2 0x3fe00e87330d7a 0x3fc44784691659))))))) (q (q (q (q (q (w 0xf442b881f10d6 0x46e137877481ff 0xf442b80ff029a 0x2234217877481ff) (w 0xf442b827104de 0x207c4358a7082af 0x55c07f803d10ae 0x215c41e811a81ff)) (q (w 0x1e420abc0ff007a 0xf442b82a702a6 0x263c238863082a7 0x22343ba8153111e) (w 0x8ac44f827104de 0x215c07481570ea2 0x54e07f8881007a 0x215c16b8a5d11d5))) (q (q (w 0x46c435881f007a 0x3fe07f8153110e 0x183208dc2711119 0x3fc01e8857128e) (w 0x178422d854881ff 0x29a41ce80c50da6 0x223a062c03d10ae 0xf442b80e90002)) (q (w 0x96c2d34001910e 0x1d44000888701d2 0xe7c00e80c501fe 0x3fc01e8857073a) (w 0xf418988568003 0x3142f8811a818b 0xf442b82d50002 0x1c5a000c86b103e)))) (q (q (q (w 0x215c435881f1496 0x600080ff007a 0xf616a853f0f71 0x31e2000c0010ff5) (w 0x2942062c76d0ec6 0x290420c87b90696 0x1db43b18765126e 0x229a074c41b0826)) (q (w 0x3a43b980ff98be 0x1ddc3b784ab07f6 0x1c6456940e98836 0x24dc3098605116a) (w 0x104c3b687630eca 0x1cd208dc41b0eee 0x179c286825503b2 0x1c4438d86eb0b82))) (q (q (w 0x231c3c18605077a 0x14842c2860b027e 0x1d6430c87b90ef2 0x1ddc19a876d0ec2) (w 0x1dca09fc76f0942 0x4250813f0236 0x10641fd876f01d2 0x1d9449b8a410836)) (q (w 0x1dc4209876d0ec6 0x1d8c3b28937124a 0x3a606284130eda 0x137c3b985210dd1) (w 0x1db42e081b50bce 0x15fc000411b8ec6 0xfec08d85830b0a 0x16d420d87770826))))) (q (q (q (w 0x10643b687631496 0x1c6c38886530c66 0xa5c06287710f06 0x4fe52880008237) (w 0x46e08d88f10ef1 0x46c30589710ef1 0x46e2da841b0eee 0x3fa0a9c2a10e3d)) (q (w 0x1ddc06284ab07f6 0x1dcc08d876f0836 0x149c0df850c81ff 0x2b4c173869d0c56) (w 0x95c28585870dd6 0x1cbc45386050dae 0x184c07f80010942 0x1dac3b087590ee6))) (w 0x1d8c520833507f6 0x3a406287710eda 0x106c3bb811b0ede 0x1d3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(1,14647012050793696149510),(3,16577323062),(4,1139547611097399374),(7,576522881690370096),(9,13577380161132188786705),(11,38690090848694060877996064),(14,129),(16,1425454),(19,130868802688602808906743815),(21,544997684231667760),(23,1108004270018519175),(24,1035924683063902376),(27,8389492828),(29,576524531696025650),(30,9335169526511208890573),(31,8892357587951122907289),(32,7969898747490334834823),(33,1085497266461343889),(34,1753174),(40,137454725906571),(41,2535581006945450578930107907694606),(42,139104060203114),(44,85772108693537),(45,96768768655499),(48,579393721486876025016562384936),(49,544755278406032920444406988938),(50,4888573273646399558665425487249547),(52,174245343485123591833296188580067361030178),(53,12322888955985366491143),(59,132505043869835),(61,1040428282691068039),(62,968388282986668167),(73,623997044508986248546949136556),(75,297140974714950986839901093940),(76,37887399680271670017446015595208384655),(77,123155772080189),(78,139104933011682),(79,616568497394396775895111680200),(80,8855378505021028368525),(81,941349639235444878),(83,2072733),(85,132506654990537),(88,549957784193497929607120731413282958934050),(89,68727060422688),(91,247614002861602096447494873094),(92,66498742218954119836795020),(93,1040438178295898267),(95,9076892588182670106771),(96,1053938531213361290),(98,8670983143871088885784),(99,9003002018649833971865),(100,8412728725738234290321),(101,927821796849270862),(105,1396163716931960851),(107,75264524642109967228846280),(109,174245177351909006016041879820547385737248),(112,72846193360509895997669536),(115,117276946786429752976916514),(116,8855450584608184401944),(117,977394930338185369),(119,5050916747929848845418435310059714),(121,79168461479983),(129,133605428011155),(130,14765236363),(134,1035924132972388494),(135,107212048482320),(136,8634112177563386011744),(137,1925274),(138,576519579531337754),(139,123159866695776),(140,8892357587951122882713),(141,8523409191281412472856),(142,8412526041763293757582),(144,1035951066040360999),(145,108211921663782136115421222),(146,707149264204210315),(159,1802354),(169,563016481593065501),(173,80273610948643),(178,873790146729820294),(179,873792345753075846),(180,576519582752784426),(181,124804368777350),(182,826978101976098343806891646990),(183,14905419600110310195234),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(190,9187568552323835101357),(193,262473513392659557448776220682),(197,16980533463),(202,10846928735012546469894),(203,411078048925814595148352666896638757109794),(204,1085463728806281351),(205,1121523315976298665),(207,9076838540037124898950),(208,126455112851590),(211,1139547610627768547),(215,75264709154592199297220782),(217,9150666052577034363022),(218,563013732679901244),(220,614090802635468669987398058016),(227,9187564041576979644576),(230,73451135930704620529754250),(231,8634112172072002486443),(232,53332488618016),(233,128654404575370),(234,128654538793098),(235,6368939089060312347606961734664232),(238,9150638971600273023031),(241,114905475416096),(246,1121528813870252205),(247,139103523373250),(248,1139547611231649965),(249,2028471242300489109506482273075206),(253,1360149213027319846),(258,1121530463943196888),(259,127008023109807),(267,1441220603389673489),(269,940909694565930951751204831292),(272,279805581928444819058503049233),(276,1117021358501748763),(278,2271877479334687806636249575604240),(284,8412728728488221622417),(293,15772434606),(294,1126035163082145938),(295,16241811602),(303,117269494126181939113377821),(321,9335137998015148032176),(326,70372099964954),(333,133605160050835),(334,8855446083207043350670),(335,14020102025498824892461),(337,1012672735236750122826550542370),(338,8892344067806392090784),(342,1139532214444654764),(343,16912982172),(344,616566986015747811327707029698),(347,1121531562716495989),(349,175925887369248),(357,1126036255546589304),(358,14794739153262386675778),(374,1126036812349587669),(376,132505044328583),(377,2515288693821595278891962281033762),(379,16174932113),(380,8892357580805304344770),(381,9187586566722344992934),(382,9150666051479267893455),(384,72846488503903778604712080),(385,133606166683798),(387,73450914556265487358607560),(388,16979828890),(389,626472924476817991813362712770),(390,75264524642109967430238414),(397,1121531563320475817),(398,1053965467771551777),(399,136905372786883),(401,14564319433),(402,1053965468308422689),(404,75566829852458674319638672),(405,9335079445721024839833),(409,623994626214584597785366323367),(411,1630361895557537869),(414,5111783787106199801156788100366530),(422,576519580202450991),(423,8412670174545031864462),(426,1504246261309063238),(427,1080977166776803382),(428,1504246261309030414),(429,316944992623153177490748727310),(430,1049465171377447046),(432,114363102445713),(438,123314603015258981840576578),(440,563003285104230429),(441,76473782579687914745897165),(445,15200626076826045120544),(450,9187573055923462799541),(452,8412670175645416308881),(453,123155504037921),(454,76473450479740094089126082),(455,7583539217),(457,75264524642111067210186946),(466,93469629595694),(467,10738704519),(468,9224430507025914945674),(469,4612194978516896579613),(470,12987016787981905813536),(471,891425031574052344718489354278),(472,2332724718724998253256490438705158),(475,103375628089502813068115986),(483,136355146186807),(484,75264524642103368816656536),(489,4722830383870988599310),(490,118207634554904),(491,490066093753129244513101901416082075967560),(494,1035945575999725773),(495,16644243511),(497,14351864145614343323654),(499,1540279456911474710),(500,1540279456911376406),(501,132506252411025),(502,74357461319992925412966543),(503,1121528814205796553),(504,74357350635028732490473672),(508,8855085735304879267855),(514,4192710258614144095408718211193115768867061794),(515,1117015863091470423),(517,123314123386405014953541657),(522,9187505488733838868674),(523,8412692696941886718105),(527,1139534415279661201),(528,133605092892873),(533,9335079445720152088721),(537,76473708761182573084483798),(539,74961702814824861019668632),(540,9298240005718076661856),(554,307039356319737415769300418588),(562,1026942224498704541),(567,75264044999732556069077149),(569,9335079443521531822237),(570,42041906565857311480522130150971908241),(572,100949106403997718168330257),(573,12987052816778052313120),(574,1085494517279613073),(578,544988887400505424),(579,12987084341976316444704),(580,12987084341976316379168),(581,12987084341976047943712),(582,13577884615420161097782),(584,12987016787981637378080),(585,16107372656),(586,1139543212648112304),(593,194620672491619),(594,194621209362531),(595,194621209395299),(597,15705358563),(598,16577749207),(599,16242262243),(605,7302553858654636807933865796984872),(614,15637995687),(618,1925267),(621,76473450479740094625972418),(626,15089945614031377539106),(627,34156139337725794039750688),(628,33853797215873992539865154),(629,86322065752118),(630,13282196222757367775272),(633,1085494517279621265),(634,9335137998015349202993),(639,76171514199766513923932334),(640,891353100192605840606174502952),(641,623996742093032377856596476104),(642,1040455773166362759),(645,196819494387753),(651,1139543212648317098),(652,9076834030941080527054),(654,1261661),(661,132505581248713),(663,9335079445721628819601),(664,75264709082523607659446425),(665,307042076882487431396084695084),(666,13429788193594314154028),(669,1134986279256989745),(673,139103322177693),(674,76473782561672416254984396),(675,1135037413930541228),(685,576523977913352218),(687,1486232412488294410),(699,123314123386405015691821122),(701,1126035163149394115),(704,1035907082286850064),(708,4026925088),(709,3221487645),(711,13724918087124272185396),(712,3221463057),(713,921139219441970303187357696050),(717,139104530301141),(718,9335178534810377748661),(721,75567014414489848808702132),(722,1080987069696835665),(724,76171477315286115515400404),(731,1117028512710705267),(733,132505044328646),(739,62126433763345),(740,626473226929692370600772370637),(741,576509136654090262),(742,4722830402015615115286),(744,9187564043226314031272),(754,720662262109487158),(758,10738704399),(759,1139547611231649980),(761,626472924403062544563535626318),(768,139104932864153),(769,1080990361922691111),(770,3473536),(775,563003285641101341),(776,508960090113040416),(779,21270183530899178409064793675351334946),(781,1441214007192444960),(783,1035945575932084358),(784,117657945956491),(785,14499438098204019736582),(786,14315123789751604543522),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,9187573055923462873261),(791,2048093),(793,3547451),(794,1139543212648267957),(795,14499591230488700059682),(796,42041906585667374903288646729167675586),(797,3186959),(799,3318031),(800,1630361895557480459),(801,53332220182560),(802,3186971),(804,3318043),(805,13577312604388730871887),(806,14647165183078376472610),(807,14794739135668052885538),(808,14499591248083033849922),(809,3539072),(810,3187043),(811,96218006110347),(812,3186983),(815,4125806661722910743014263376384913609589063714),(816,123709823721629),(817,199027308986435),(818,8389017642),(819,3547439),(821,9224065661572645322784),(822,3383607),(825,50180425894264476946820393908281098274),(826,3547447),(827,172634802446396),(828,13208332681418425950255),(829,96218006102151),(830,10738671763),(831,75264044999724857205956753),(832,2048027),(833,1035908187906162790),(835,1080987066341130273),(836,3088705),(837,8412728728487013326993),(839,3547457),(840,111838108835827811588161620),(841,247607957162471252242194317318),(842,3318091),(843,3318099),(844,14942313105852063088706),(846,15052993570294320398402),(847,127008090284239),(848,616568497394396776992341328040),(849,1080944184179867760),(850,68917073721255315042222240),(851,702641815480746012),(853,3481935),(854,3514703),(855,3187027),(857,1116972981198831736),(859,316941969755201819257287737366),(860,3449175),(861,428),(862,3514711),(863,132506923581645),(864,1053922586415644778),(866,48384350666774),(867,127008023109721),(868,34156139337732942140399648),(869,125903880405126),(870,9335137998013269033148),(871,623997044398305785206686482577),(873,16242229475),(874,7600743167640612773921),(875,3449191),(876,1135039055814598703),(877,96217603448967),(878,616568496804033403844071522449),(882,9298244509318241452204),(883,3416427),(885,3481963),(886,36271648864106049949761570),(888,11879637135),(890,139100838666349),(892,124523824041332732282142752),(893,136905774252086),(894,136904701403248),(895,8892357580805304238225),(896,68722698223645),(897,576514084792107040),(898,12618009843414642122777),(899,10335928343),(903,130307833077937),(905,3449209),(906,127008023109774),(907,1925340),(910,76473745596118426715701408),(913,14027432090),(914,1286237),(916,132506252337294),(918,106390195037559124419862560),(919,3440768),(920,70372771053594),(922,2454431560583041301546289728946210),(924,12987016787981636993041),(925,563012083009585200),(926,11585690271164783804463),(930,4722884455657577725994),(941,684627416971264024),(957,10537345174),(958,307042983687456028022492430370),(961,3383424),(962,16779059357),(971,720662262109593742),(972,123155772473377),(974,133605831139474),(976,10268844167),(978,1414193508939915290),(979,62126433886240),(980,1053930284003762282),(982,137455464243395),(984,10738581531),(986,9335178530959671181500),(988,9150670557827942711496),(990,138554573152482),(992,1139544862318485692),(994,9187573055923462873301),(996,1135006073687965820),(997,1139547061408899277),(998,38689795655747387625971726),(999,3408000),(1000,129207381500043),(1001,1010270902270517682980094640178),(1002,100957481266335730660638790),(1004,16711983320),(1005,96768768565387),(1006,118208238690451),(1007,128654404575387),(1009,96217066496016),(1010,118209245298823),(1014,103375628089503363965288518),(1026,188030850195478),(1027,10738647055),(1043,139103322112157),(1053,9335151513212546719949),(1054,123708548259985),(1055,16644276252),(1057,9076834030941080502472),(1060,1504253408134668358),(1071,75264524642054434038972448),(1073,827018303150502121761732689999),(1081,9076847549436611190990),(1097,13429788191944845393964),(1098,9224435015573411848331),(1099,55497419007051623021921723318199173186),(1100,1026942225639678146),(1101,13893181582),(1102,4722830401465389539342),(1104,614091105974079552172769075408),(1105,309521584070576447957808676896),(1106,1139547611231781052),(1108,8389001248),(1109,901317066687058518492334874656),(1110,1040445325188653191),(1111,108202661326189092844003375),(1113,3383611),(1114,3481959),(1115,4722884455657577693222),(1116,1026919682631098536),(1117,15101190289),(1118,132506923409578),(1119,563012083009781840),(1120,74962256262181963698995232),(1121,11142297321521979711530),(1123,576524531696156754),(1124,13892698183),(1125,131951865233469),(1126,8855473096552094556231),(1127,113810192146567),(1128,10738606219),(1129,720662262310903943),(1130,16779018387),(1131,1360145914559586318),(1132,765690008891220007),(1133,53332488683545),(1134,123706803404945),(1135,70371965665309),(1136,1053968764360220726),(1137,1925277),(1138,1139543212648366288),(1139,136904768675993),(1140,13892821137),(1142,75566534569411417056878730),(1143,1085491219751624864),(1145,123709487784078),(1146,118208238665881),(1147,16309379303),(1148,6774587281134563385326454354542662),(1149,113811198836890),(1150,963850593868234838),(1151,4722830383871055749134),(1152,10537345166),(1153,657604169670508590),(1155,3514721),(1156,8855220860889174868000),(1157,8412728729038313152706),(1158,74357498236005666092597415),(1159,255041945181199821217651351566),(1160,3449143),(1161,136904768684149),(1162,138555109113911),(1163,3416379),(1164,67797767510161627584789409332214644768),(1165,1134987379708313724),(1166,1008886590141939808),(1167,594245071879327059109264850984),(1168,70372771119130),(1169,16644915306),(1170,127008023118031),(1171,136129065544308750253478729796626371854365),(1172,3481903),(1173,16644177936),(1174,2089335797133173826439968242941962),(1175,128653330300989),(1176,8634112150628035838086),(1177,614092617278932527195276755086),(1178,9076838540035648512135),(1179,8412728724089973891266),(1180,64080595611984007657504902),(1181,127007553347719),(1182,96723215802819613026541600),(1183,13577312604388260962351),(1184,16779206887),(1185,139105000005852),(1186,576519580202426394),(1187,2072801),(1188,80273610948662),(1189,13577380161132188794927),(1190,123314123386407213708361757),(1191,576487143736950822),(1192,1139547053219913757),(1193,1139536064882999490),(1194,1117015867252219958),(1195,3416445),(1196,8412728724089973784721),(1197,16644833376),(1199,113810192179339),(1200,113811266068650),(1201,14315123807345938333762),(1202,1117015862554853409),(1203,87971266240659),(1204,139104933011672),(1205,96217603424395),(1206,135254360219798),(1207,113811198787734),(1208,2072822),(1209,96218006134929),(1210,4722830397065665044491),(1211,8855378519866314449039),(1212,810742502202146832),(1214,544988887132012576),(1215,1121528813870227632),(1216,76473745677192017242423490),(1217,4722929491650629992495),(1218,135255433961646),(1219,1008892088638775320),(1220,16912711741),(1221,544988887400448032),(1222,126454307012669),(1225,135255433961638),(1226,13208413754460270542886),(1227,623997044508990756547038970023),(1228,16712122597),(1229,1117018616703426774),(1230,1008892084880678937),(1231,3481969),(1232,563012083009732650),(1233,16644595767),(1234,1080987070167130256),(1235,4722911471756710117408),(1236,94909310618605151255388186),(1237,11142315362309238030383),(1238,8892204438073719857297),(1239,8412728729036769140881),(1240,123154967150625),(1241,3449203),(1242,132502963200105),(1243,720660613043462279),(1244,6509953053),(1245,1116975727226069046),(1246,135797740027990),(1247,1666395090623021111),(1248,1139548160517677269),(1249,1053939081573400742),(1250,2048147),(1252,1121531563521777817),(1253,13577348635934797389872),(1254,9298244509318174744777),(1255,1121528814205984944),(1256,135797739929686),(1257,1896078671618916402),(1259,576523978249003034),(1261,9298240000211928080416),(1262,138548666662967),(1264,85771571437601),(1265,1139536063473664154),(1266,1135039055009300522),(1267,1360145914492403726),(1268,126458200187019),(1269,4722929494951983808544),(1270,2031845),(1271,1117010915222438008),(1272,29922832695026112912244742),(1273,1630362445917470767),(1274,1035945575999725768),(1275,13892698193),(1276,14020088512500852293692),(1277,123155705282656),(1278,1116979029653635192),(1279,123155503644727),(1281,128654740119690),(1282,16309305559),(1283,788221204657979531),(1285,108202698242195238399959087),(1286,13208332681419566997542),(1287,96218677321870),(1288,616568497468170235892838498498),(1289,1053938531213467790),(1290,123708951093393),(1292,7932973746240621781126),(1293,1117015867252736089),(1294,1085497268072218825),(1295,1950085030084952078),(1296,10067493003),(1297,123706803437713),(1299,131953073455153),(1300,131951059410991),(1301,14020088508102268911676),(1304,96768432914478),(1306,1990810),(1307,13577366650333239574576),(1310,1035941169227751463),(1312,8412728726839155589314),(1315,9187505493132019597506),(1317,1026944424931295426),(1319,1094493471136932041),(1321,136905708208233),(1324,13893157039),(1325,132506252337350),(1326,8892357587952331268290),(1327,10537279627),(1328,15101173914),(1329,123709555318944),(1332,123709823721632),(1333,76473782579687914410311897),(1337,12323069112615382417487),(1338,127008090284167),(1343,1108019114164265114),(1345,133605160050838),(1346,136904701575337),(1347,137454054252698),(1348,1049465168827113642),(1351,1121528813870252208),(1352,136905574195431),(1353,8412728726838417309849),(1354,132505110650929),(1356,8855491110951476633678),(1358,139103993348301),(1359,96217536315537),(1360,13577312604388663763017),(1361,10738704526),(1362,10537279630),(1365,4103511361042210280158765329497078970909524002),(1366,1504311682318065678),(1368,13208386729564038815782),(1369,10335993889),(1370,123709823844505),(1371,9335174030110903509197),(1372,10335928353),(1373,135254427492487),(1375,13960339591),(1376,135254360318087),(1377,16644685902),(1378,16510771435),(1379,1013431425951047734),(1382,14020102025498287898653),(1383,136351522848936),(1384,1121520017039089872),(1385,13208413754460270772294),(1386,72543260713132264395063438),(1389,1139547611231781084),(1390,136905707397209),(1391,76473745632148872733720770),(1392,9298280541963685331113),(1393,4103505916690493054526937070523963172245274690),(1397,9335160519312289751241),(1398,14315123789751940145186),(1399,175930249445408),(1404,1121528814205984976),(1405,133606502392039),(1407,16779256051),(1408,1108012516355784839),(1409,8892393620597372199057),(1410,8412728729037172129949),(1412,12618009843415447429145),(1416,277331515939597768003812868140),(1417,118208238592135),(1418,14905419600110645796898),(1420,15089887042496673153058),(1421,132506990485703),(1422,9298244509318174679241),(1423,36271648864101102147436578),(1424,84122774093878),(1425,1121531561575129238),(1429,132506990485680),(1430,2072796),(1434,2072669),(1435,10268860558),(1437,1802397),(1438,1925213),(1440,1630361895557636173),(1442,76473782579687914745594029),(1443,2015467),(1444,2015475),(1445,1990871),(1446,8782530966338335751312251983904782),(1448,1990887),(1450,1126029113486319786),(1451,9187505488733100589209),(1452,72846193360509896198996128),(1453,15772426445),(1455,16779157709),(1457,113812742463627),(1458,1035924132972314758),(1459,16712032487),(1460,16779256039),(1463,16712032471),(1464,896312544523829383),(1465,9076838540035513958471),(1466,139104396075234),(1468,1139540463869198524),(1469,136905372786904),(1470,1121531563320475849),(1471,76473745663674070997852354),(1474,9335178535360469106861),(1475,111225787599529900205940815),(1480,16980558059),(1482,135803042070695),(1483,123705595478158),(1485,1126029114626916490),(1486,1040455773166624934),(1487,114363102445743),(1491,91819959500935),(1492,10334953487),(1494,14429716627),(1495,2031768),(1496,1026919682966642856),(1497,3367548648892260790728930442054176270729756678),(1498,113260167282749),(1499,16175112368),(1500,7158124910807975280774),(1501,13893132463),(1503,1441222252724199441),(1504,139104933011688),(1505,9298194954321929101383),(1507,96218006134923),(1508,11745362059),(1512,1116991675178483832),(1513,1035945575932084363),(1516,136355548889143),(1517,1116961434917298230),(1520,132502896590993),(1521,18777373921608059924081185396179214370),(1523,1117021358501781547),(1525,128646484713515),(1531,1080992560945946667),(1532,1035926881885814886),(1533,1117019159478525991),(1534,1085495067438088337),(1536,16779018379),(1540,8855364976073895190575),(1542,9187586557923768402073),(1544,1130540410768736409),(1547,11142887389280432676878),(1550,12322888959833724805134),(1551,122408351372412926619615298),(1553,297140974715081604424039538722),(1554,123315045737123898500644930),(1556,87971467567251),(1557,96218006110353),(1559,1914089222441812010),(1560,113811198836883),(1561,932341891634380939),(1562,1121531563521876121),(1568,75264524628598618993475744),(1569,16980533479),(1570,9298275991627162722397),(1571,9298239962829606887517),(1572,9298122867041077305433),(1574,1135035757279698987),(1576,13892763787),(1577,10537345171),(1580,8264848490437457002592),(1582,123709554950301),(1583,133605831139445),(1585,100949475365906288218857486),(1586,788210208736026657),(1587,932341339932147846),(1588,203417369329699),(1589,91282533141757310112301070),(1591,5756041752418271895585),(1598,118209245290641),(1601,16644841633),(1604,135254427492499),(1605,1080947483117223969),(1607,16644964464),(1608,1135030811961032759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400130 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd414b83bd0bd1 0x170414f85750486 0x231c388871b1366 0x182c2c287830e5e) (w 0x4250803d0ef2 0x1dbc19a87610eb2 0x111c45040ff8eee 0xa5c2f385e90a42)) (q (w 0x3a42098a5d0c16 0x1e0c38d876d0ec6 0x106c3bb811b0c16 0x3fc255877918be) (w 0x46c074841314ba 0x1d8c52080c50ee2 0xf41fd841b0eda 0x297420d811b1482))) (q (q (w 0x1db43b1841301d2 0x31628c8496807b 0x2b42074cb4b0001 0x2ebc2d7803d0a32) (w 0x3fc5be83f081ff 0x2ebc2d7803d0eda 0xe4429580ee81ff 0x1d8c3b68baf01fe)) (q (w 0x3bc5bd8bae81df 0x28d400040ef807a 0x150c46f875681ff 0xf4059821f0ef2) (w 0x46e00e80ef0ee6 0x2e5c39b838f0ead 0x1dcc08d80211446 0x46e0848ab901de)))) (q (q (q (w 0x1d5c635845d0fa1 0x1cdc30285911252 0x2143ae8a27003a 0x3bc08d806700ea) (w 0x2d34056875a80eb 0x23fc3b7865314ea 0x743b587610eb2 0x19c03a803d0ebe)) (q (w 0xa6c017875a8237 0x16443ab402f8b66 0x288c09487370292 0x1d41ea811b0042) (w 0x1dcc115812f0237 0x4be03a83d501de 0x1d74093821f0235 0x4bc39b88dd029e))) (q (q (w 0x1d41ea80ef0ee6 0x44eb875e8237 0xa5c09680f5005e 0x1db4297814f0ef2) (w 0xf5400e803d0ec6 0x2097c11b00ea 0xfd42d9875f048e 0x2efc34288b30512)) (q (w 0x4b40a48757052a 0xf403a83d5003a 0x1cdc115811b01ea 0x55e0778773025e) (w 0x1d5c23882970ef1 0x1d7c2c8849913ae 0x55c08f802f0002 0x3d409787370456))))) (q (q (q (q (w 0x1dcc01e80750236 0x1cda017c01d01de 0xa5c10d403d8456 0x3be11a8bfc80eb) (w 0x297c58987dd0eb5 0x47e20a8a108237 0x261a04ec09d0001 0x14a097c38b11d2)) (q (w 0x1d7436a821f0e76 0x4bc3b287671856 0xc243bc8aa300ce 0x1da408081310716) (w 0x22743b74053930e 0x12bc04f415796ce 0x181c2ef876f16fa 0x55c3b8844506b6))) (q (q (w 0x1d943b383fb0906 0x1dbc2578b72813f 0xd6c30385df0b96 0x1d7c3ae8771088a) (w 0x1dba0abc0cd0eca 0x27c0ab8b670b9a 0x1d943b3875d0ebe 0x14c3b983df019a)) (q (w 0x4bc615875f0c3a 0xe2c1d38aa300ce 0x1da408081310252 0xe2c4c3811b130e) (w 0x16b426b40538262 0xbac1bb86b6813f 0x11ac52e846e825f 0x68e5d4826882af)))) (q (q (q (w 0x20d5c3e10089 0x296c40141b78bbe 0x2cac3da421b858e 0x90e2eb859c847b) (w 0xa1a129cc430001 0x243404f42598d26 0x106c421409f8b5a 0x197a12dc2cf0b5e)) (q (w 0xe8c15242859366 0xb5647b80008537 0x145216bcac50001 0x2d2400042f58aba) (w 0x8861bc8220860b 0x1a82189caff0001 0x3a0f6c1ed070a 0x9ac0eb400f803a))) (q (q (w 0x4120d4c1a9048e 0x1b451e410588ca 0xfe441941d78b02 0xcc64688948862f) (w 0x219fc5b30001 0x1664000434b8b56 0xd6e2be800086a7 0x21bcc5dd0001)) (q (w 0x15b425743858952 0xe6600e848a871f 0x21cec01d090d 0x1654000439f8bae) (w 0xf4600e85c0876b 0x15521f2c01d0aad 0x742f343f1803a 0x110600e848887f3)))))) (q (q (q (q (q (w 0x2234c01d0bd1 0x15b4127446b8b62 0x120e2cb8000849f 0x1b4a243c01d0ab1) (w 0x7438144898ada 0x125e53f80008917 0x2254cadb0001 0x1f1400044af8b52)) (q (w 0x134600e8782899f 0x1cba277c01d0ca5 0x743e744fd803a 0x143e00e86048a13) (w 0x2146c01d0519 0xbb400045158b36 0x146657d800085db 0x2295cb7f0001))) (q (q (w 0x15b4535452d9282 0x154652780008a93 0x2081c1030001 0x15b42d145538f3a) (w 0x155e00e88b68aab 0x231a2acc56d132d 0xc1c000455d803a 0x15962b68b44860f)) (q (w 0x22b4c8a50001 0x934000456f9782 0x15c600e8920849b 0xd32210c4210001) (w 0x17bc000434d803a 0x15fe4b480008afb 0x253a2c0c01d0e89 0x7447f4587803a)))) (q (q (q (w 0x165600e87308b23 0x36a2cbc01d13ad 0x7456640db803a 0x166e41d80008b33) (w 0xf4a2cec56d0f95 0x1eb400043d3803a 0x5f62b6817c8b47 0x2aaa1b9c56d06e5)) (q (w 0x15ec000456d803a 0x156e00e855a8af7 0x17322d3c01d1279 0x740b445a9803a) (w 0x16ae00e872c82d3 0x22d8c01d0cd5 0x2d4400045b38d9e 0x170631680008b7f))) (q (q (w 0x1f3201dc01d0075 0x7414f45c3803a 0x7c60f88000853f 0x24220dcc01d0371) (w 0x7400945cb803a 0x45600e81148027 0x25d22e6c01d1231 0x62c00045d7803a)) (q (w 0xc2e18580008317 0x22eec01d1289 0xc0c00045df940a 0x2fe05f80008607) (w 0x1a22f3c01d13d5 0x7400b4069803a 0x17a65418000802f 0x252a194c3290001))))) (q (q (q (q (w 0x744c145eb803a 0x17c600e86168bdf 0x20e6c1cd0001 0x744d34205840a) (w 0x1d600e80748beb 0x4ba08fc11f0001 0x90c000401d803a 0x60f68000825f)) (q (w 0x230a0f6c9af0d15 0x1b840b784ed03b6 0x121c1a183190d32 0x1f0c4cf89290bd6) (w 0x90e10f886d1042 0x216a1a1c91109f9 0x72c5b244ed83a2 0x5920e5c005010a))) (q (q (w 0x5963f2896d12d6 0x12342c58a190efd 0x195c0988011000a 0x1da41ba800e8c0b) (w 0x1814137802f0ee6 0x25ac06f84d10dee 0x37c26f826f0eca 0xd0c134460592d6)) (q (w 0x61451080cd048e 0x182e2da808509ae 0x2e74109805d0c09 0x9a40c2805b0422) (w 0x182c12384f10686 0x9bc5d7875b010a 0x37c07180cd0a0a 0x143c2508c2e8423)))) (q (q (q (w 0x151c02e843c8687 0x79c28985db03a6 0x181c19984d680bb 0xcce2708ab083cf) (w 0x144e1f286ed07e1 0x2f8a2a3c4e50fa5 0x2c4c62c460586fe 0x183612381148c17)) (q (w 0x297c3d08b210bc9 0x184e09d848a8bcb 0x1fba09ac1350c1d 0xfec3078baf083a) (w 0x16743fc46158efe 0x190c13c844b0c0a 0x1fc43fe89b90916 0x4ec1fd87e70f36))) (q (q (w 0x17243fc459d8efe 0x190c13b860506d2 0x1f9c3cd87f11372 0x112c223813b07f6) (w 0x108c3af877f0bb6 0xfec09d848b0b3a 0x10745d7459d8efe 0x1ffc2ce87ef0836)) (q (w 0x105420b8bae8b3b 0x183a2e4c7e90fe6 0x16743bf83fb0276 0x4cc30a46178b92) (w 0x1fbc20d841d005e 0x1dfc2e4859d0c2e 0x167630887f8805f 0xcc22e4c45102a5))))))) (q (q (q (q (q (q (w 0x1cfc198c7a10cfa 0x1dfc1fd86128c2b 0x10ac39f4613966a 0x184c4a387ee8c2f) (w 0xec417287ea8c27 0x840e2801914b2 0x41c4d4828b1292 0x1fc421e80f50212)) (q (w 0xa843fb82e30f36 0xcd422c8b5b0efe 0x18cc3f487f3148e 0x1aec35e83e709de) (w 0x184c3ff83fb0d8a 0x18520e2c02f008a 0x183c3af81310272 0x71409ac7ef026a))) (q (q (w 0x184c3ff877f07f6 0x1dfc1fd81348273 0x6541d741358ffe 0x196436f87f511c2) (w 0x189431b8397151e 0x87411182770ff2 0x1c04109822b044e 0x2d6c11c81330e7e)) (q (w 0x1fcc3cd87f108b2 0x13f436b877f0fd2 0x10bc3af80cf0b72 0x4e409a8a47084a) (w 0x184c3ff87e90fe6 0x1fe2067c02f008a 0x111c22980e1080a 0xa9c13c89f907f2)))) (q (q (q (w 0x1e6c5d78427029a 0x1dfc3f487f30fce 0x1c441e881ad0e36 0xbc0228bdb09a2) (w 0x184c3ff80cf0ffa 0x17243bf402f87f6 0x33c3fe86130ffe 0x33c01787ee819f)) (q (w 0x10b45828b3a805f 0x33e01787e90fe6 0x2e617083490171 0xf2c310809900c5) (w 0x4a405c82db0826 0x1174330849b172e 0x33c031c1490202 0x26601787f30fd2))) (q (q (w 0x4ec09b86170fdd 0x179205cc7e90fe6 0x2e43bf40cf8262 0x4cc3bf40b9819e) (w 0x107a067c0b90ebe 0x1fcc0a087ef00c6 0x33c05c875f0fd2 0x29c09b877e8173)) (q (w 0xcc205cc0b90e7e 0x6dc4e240cf8262 0x4d628c87f481c3 0x4cc3af87e903d9) (w 0x4ec3f781370e7e 0x2c8209cc7f30efe 0x138409a419594be 0x1ff439d800f0fee))))) (q (q (q (q (w 0x10bc1b4822b068e 0x126c3fc80991526 0x50c3f78119156a 0x1ffc09887e90fe6) (w 0x33c39f81390172 0x50c22e87ee8173 0x2e4067873f0272 0x1fcc3f480630173)) (q (w 0x4c462e40638272 0x1fba031c0630272 0x2e43af80630282 0x4040db8a8680c7) (w 0x33e0a48c5c8173 0x2e606780990171 0x1e64138858b0f25 0x116c2338213046e))) (q (q (w 0x4d645a850e819f 0x254c2a080cf1655 0xb242a940cf82fe 0x121209cc0cf002a) (w 0x168c23587b906d2 0x4e40228823059e 0x111c22d80cf1012 0x33e09f85db0a82)) (q (w 0x2b7c27d86390ad5 0x15a4231857b03d2 0x33c1a581f1076a 0x33e2ed854102fe) (w 0x2e1414786810b2d 0x1a4209cc0cf0bb6 0x194435886df07ae 0x157419b83bb059a)))) (q (q (q (w 0xc5436b89b30dd6 0x13f428784a10916 0x2024409813b03a2 0x203437e80550f02) (w 0x1562dc854b057a 0x7160e8836907dd 0x16420f4c54107dd 0x84c118802100da)) (q (w 0x7a437f8747047a 0x117c00481c510a2 0x160c02a89530bee 0x111c233845b0272) (w 0x176c067854102fe 0x2d5c1ce89fe838b 0x15423181c507f6 0x119c22d81390b06))) (q (q (w 0x1b0c0bf8541088e 0x2c0a0e2c0cf09a2 0x1e640e241e98742 0x1544a984fb03d2) (w 0x5fc22381390b06 0x33c233845b0a82 0x165a02ac5db16d2 0x17fc147844301ea)) (q (w 0x176c02a80cf0a82 0x4e6138822880ab 0x13bc2cb8633050e 0x1542b2828f038b) (w 0x146c06782470bb6 0x33c02a856503ca 0x1e4a02ac5410bb6 0x4cc3b140cf92a2)))))) (q (q (q (q (q (w 0x26ac43d41e58f02 0x7c60e48c3283d3 0x1c2437184bb0b25 0x9ac136864f0c56) (w 0x14c0a0899c8453 0x214409d878a846f 0x1d4c09b87928473 0xa9e59687fe847b)) (q (w 0x18c1fd87250915 0xbe04c87ef005e 0x142448b82b50f49 0x22c632891c8133) (w 0x16743f742cd810a 0x13f216dc0630fd6 0xa4c32f42e59366 0x35c1868b7c8663))) (q (q (w 0x255c28440d78b5a 0x123c4fa430d9456 0x3442d4882d0876 0x1f641fd842f0eda) (w 0x16bc5fc80450fe6 0x5ec16c81810b5a 0xd1e4f6860702fe 0x17ec0bf81810559)) (q (w 0x181c4a184bf0982 0x190c2248604855b 0x2edc1fd8867073a 0x1b0c13582130baa) (w 0x12c426084d10b12 0x213c40587af097a 0x60415687c9068e 0xd263f9817f02f6)))) (q (q (q (w 0xd221a1c5230685 0x5fc15687c9052e 0x5ec567818102f6 0x24e2156c17f0302) (w 0xd2662983a714be 0x1b2c06180d901d9 0x1db44bc8a5f0f42 0x4ec0a081430f12)) (q (w 0x5fc0bd81811336 0xab40988347109e 0x1f743d089388187 0x37c3c48979024a) (w 0xb640c0813b0286 0xb7c16e817f02f6 0x4c41a3884f101e 0x30c3f982750eda))) (q (q (w 0x25e2061c2ad10de 0x4ec0a187890692 0x5fc0bd82d90302 0x213c40782df05ba) (w 0x3b61568131068e 0x16bc07684350fb1 0xd1c16f82d90186 0x6044cc8ace8187)) (q (w 0x30e061817f02f6 0xf92076c4470759 0x169a092c3830456 0x5ee01084d10d0a) (w 0x128427e824713a5 0x2f1a0bfc6c10d06 0x199c2774181828a 0x32606180c884eb))))) (q (q (q (q (w 0x161c27781d7143d 0xab606182e083af 0x254a16cc0c3082d 0x30c49b42dd8186) (w 0xb860618a4085bf 0x291a1a3c0c314b9 0x30c25743498186 0xcf6061833c872f)) (q (w 0x10521cec0c315bd 0x30c26d43a18186 0xeee0618b588763 0x22621e5c0c30a55) (w 0x30c23243d78186 0xfbe061871c87cf 0x11ca202c0c316ad 0x30c4f144138186))) (q (q (w 0x7be06181ee882b 0xbe220bc0c312b1 0x30c23a42f98186 0x1096061868a883f) (w 0x22e2213c0c308dd 0x30c525442d8186 0x10ee06186fe886b 0x14ba08ec0c30239)) (q (w 0x30c08c44438186 0x114e06186a48233 0x10aa195c0c30655 0x30c5d8442b8186) (w 0xe26061838888b3 0x17ca1c6c0c30719 0x30c33f445f8186 0xd3e061834e88c7)))) (q (q (q (w 0xc2a158c0c30561 0x30c1c9430b8186 0x119606186a08727 0x71a01fc0c3007d) (w 0x30c62041c78186 0x7b606181ec88df 0xa0a08fc0c3023d 0x30c00042838186)) (q (w 0x55e06181568003 0x242a082c0c30209 0xa6412f40c38186 0x3e407b834d07c6) (w 0x61c0c6860d048e 0xa661a5830484bf 0xc342c483c51845 0xfec2bf43c5836a))) (q (q (w 0x840e1816888e7 0x208223ac2c50582 0xda4290827115f2 0x1ab437383550cc6) (w 0xb0415f86bb0a12 0x9c441042c18a0e 0xb061608800890b 0x2ee15e80bb1425)) (q (w 0x11d40758b7b0909 0x9bc3b040eb8582 0x141c04880bb01d6 0x26fa05dc2c108ea) (w 0x2052075c2c3058a 0xfa05dc0bb05aa 0xb94075403f829a 0x1aea05dc0bb01d7)))))))) (q (q (q (q (q (q (q (w 0x1aac28742bd8d7a 0x137c47388048583 0x1b5c26584c504ce 0x9bc410876109fa) (w 0x204416282bf04e2 0x208205dc2bd0176 0x11ac1a5881115a6 0xaf609a82c5057e)) (q (w 0x4fa15fc3850495 0x226c0f742c388b6 0x7bc1918550858b 0x6dc15e860885ab) (w 0x2ee07580bb1032 0x1f9a075c1471855 0x10ec2b340bb8176 0x20240a18740857b))) (q (q (w 0x87c10c877c85cb 0x186c647432383be 0xab223ac4d10d0a 0x48441e8425158e) (w 0xdb41ba848d0772 0x1fd4315802b09c2 0x76413887e90fe2 0x7f40ae81a517f6)) (q (w 0x143c494899f03fe 0x2b0c10f847504aa 0x1fba0d2c0bb175e 0x1fd4015837503da) (w 0x2ebc10f87e90ffa 0x10ac05988908057 0xf0412141d9975e 0x256c4608375075a)))) (q (q (q (w 0x9c44d1826d03b2 0x694036892b0056 0x1aec483850f04aa 0xf8a015cac308ea) (w 0x69605d807100de 0x1e5a015c02b191d 0x17843c241d9828e 0xdb643985d28487)) (q (w 0x1eca242c4350879 0x123e0ae8163141a 0xe62257c135098d 0x108c17e44b18806) (w 0x11ac05f42fd8d3e 0x12ee2d78b22817f 0x279213ac27511ad 0x279a25ec1070612))) (q (q (w 0x12f43c7825f0346 0x24a448887f9048e 0x845fb850f09fa 0x21fc07088650f76) (w 0x68e05d81070226 0x6ec10682130575 0x222a106c131050e 0x8344658309052e)) (q (w 0x19bc33689170d0a 0x334060818504d2 0x3447d896f0122 0x91c0d181070226) (w 0x1102070c7f901c2 0x26e41118643124e 0x21943dd88550b4a 0x1e3c0a680bb0e9e))))) (q (q (q (q (w 0x9b409481450296 0x12ec42241a384d6 0x3845598c8f0346 0x41c06c84d10d86) (w 0x49a070c4930ff2 0x126a0d1c14b0102 0xa106c45308da 0x2ec31340038176)) (q (w 0x114e05d862884bf 0x1152236c0bb15c5 0x2ec34c44558176 0x12ee05d89628927) (w 0xf8a25ec0bb0d39 0x2ec31143e38176 0x25e05d8096897f 0x24b2260c0bb112d))) (q (q (w 0x2ec58844cb8176 0x146605d8c1e89b7 0x309228dc0bb1765 0x2ec299452b8176) (w 0x14ce05d894c8a5f 0x102a06dc0bb01b5 0x2ec5a6440b8176 0x154605d85768a83)) (q (w 0x17322a9c0bb0c09 0x2ec034455d8176 0x13a605d84e880d3 0x1e3a05dc0bb04b1) (w 0x17840284259826e 0xbee2d682fa80a3 0x11922b5c5e11801 0x12d427444658b5a)))) (q (q (q (w 0x6be2d681ae89d3 0x11ba000c46b0001 0xcfc08f415782ae 0x5de0bb81a0823f) (w 0xabc1e683cf04c1 0x8cc2168105087a 0x93c1b1889b05f2 0x7242ed80ff001a)) (q (w 0x44084844516ca 0x3604480050e2a 0x2241b180a30539 0x36084800d087a) (w 0x28e44d80110909 0x7444ad424f8112 0x10f405284470262 0x15c1b18369134a))) (q (q (w 0x6840bc85590362 0x2d8c02d84cd0dca 0x145b281c90bb6 0x44c127800d088a) (w 0x22438a810901fe 0x1624115892a801b 0x3439182ac80af 0xd8c44d80110212)) (q (w 0x144498400d8112 0x3430384ad088a 0x3604480050e2a 0x181c2698a070889) (w 0x224006861f16c6 0xc343ff4051800a 0x42444d8484814b 0x10f207fc0110112)))))) (q (q (q (q (q (w 0x42404481a1853a 0x16c26686e48363 0x79c0828064849f 0x176c5b1824f0ac2) (w 0xd8c08981b7071e 0x1444d800d0c3e 0x224084844500ee 0x8c40f840658022)) (q (w 0x7ac02f406580ca 0x283c05041058392 0x17e044810500be 0x2b52050c3d70879) (w 0x80c26b893309f2 0x187c1b1810500be 0xe3c0068051000a 0x4240898445036e))) (q (q (w 0x195a002c0650112 0x2842e98baf0296 0x2d8c266805106c6 0x224084800500b6) (w 0x3fc0d840058022 0x682002c065000a 0x2dec0bd400d8146 0x4ac0ac80df17a6)) (q (w 0x28c4d8800518a2 0xf9c4c483630142 0x3422285db1136 0x276a006c43d0022) (w 0x7bc223836303c6 0x234445d8131087a 0x1400680770042 0x424043889b0022)))) (q (q (q (w 0x360db843e800b 0x732028c1351561 0x16e1c38539112a 0x17e1bc8387124a) (w 0x3444258c490039 0x246a00ec84b0ef2 0x4b409580d90212 0x19c23c80210cf6)) (q (w 0x212c1bb82c1183a 0x2c642a84065803a 0xcb43218223044e 0x1f1c43888850b16) (w 0xce4276407786ee 0x21c41ff83fd0982 0x212c175835508fe 0xd5403b85070c86))) (q (q (w 0x1940a2879505d6 0xb044258377003a 0xa442b6401d8ffe 0x3c2c486f7035a) (w 0x16ec4fa406589a2 0x226197864080ef 0x13e143804f0511 0xa4c45a89b30451)) (q (w 0x162428784fd0942 0x219443f82711152 0x2443a140a18f76 0x2e9c63340a380fe) (w 0x233c6188c6681a3 0x25cc01040ff92be 0x4d61c2824c820b 0x6ca0acc0d903b1))))) (q (q (q (q (w 0x5ee26e84d90b5a 0x13bc31982b5050d 0x6dc2d141a1848e 0x9a20d8c16708d6) (w 0x13f407a89110e0e 0x91c0dd81850ab6 0x83c30382f48367 0x5ec4c984d90182)) (q (w 0x5ac0d982c7059e 0x5ee4a481b102ce 0x8244c985ad1345 0x67a0bdc16702f6) (w 0x5ec0ea8b9b0c0e 0x1fa40b382c702d6 0x2e6c0ea417b82ce 0x17840ea41b182d6))) (q (q (w 0x2eec40141b18362 0x3020d9c1b102ce 0x16520bbc1d302ee 0x3d408086a7052a) (w 0x7360dd81c9888a 0x6c403385e102ed 0x1a9a0bbc1cd02f6 0x3d408085950542)) (q (w 0xda460e88fc839b 0x206c411856704b6 0x280c353834302a6 0x1784223845d0d82) (w 0x111421e81b700ba 0x246c35d86ad039a 0x6cc1a881bb128e 0x59c0bd81770d06)))) (q (q (q (w 0xc04075847682a7 0xd0c0e6881b087a 0x176c3608a031236 0x6ec0db805d0bc2) (w 0x6cc1a882d105a6 0x59c0bd81b10d06 0x1760dd81c902a6 0x1720a9c2470ff1)) (q (w 0xc6458f4167802a 0xaec248825502ef 0x24a0d8c6850d86 0x24e18f84f102fa) (w 0x18920bec7dd0c15 0x7042ba83e30972 0x6ce0af8247037a 0x5ba0e4c18504d1))) (q (q (w 0x9d442941cd8a32 0x1d540a1885a83ab 0x1e64072877a83b3 0x4c4078841d00f2) (w 0x4c4096802901ca 0x16d4580402981ca 0x3941f941e381ca 0x30e00580c283cf)) (q (w 0x6ec2f08b550935 0x30c1dd8a2903fa 0x19c09884ef0cce 0x30e1c5800b05c2) (w 0x22c0108067182d 0x2c21a83bb1452 0x30c27786670832 0xcc0f3808b0042))))))) (q (q (q (q (q (q (w 0xa403c838b0262 0x394098812d03c6 0xce06080208053 0x16203cc45d0879) (w 0x126424e8457082e 0xb82061c1e50262 0x1e40f280c314c2 0x1e6098812901be)) (q (w 0x18c2ef82950b2d 0x424080816b0d4e 0x2eb4014807901ea 0xf5409440798262) (w 0x2eb4014891d0282 0x23d2061c0790262 0x23441c540e58262 0x1e406180e50262))) (q (q (w 0x40463789fa8187 0x2eb403c80c30212 0x165a014c0290262 0x2f8401040799312) (w 0x39610f85ee8187 0x1a8a084c1dd1121 0xde409a41dd81c2 0x78e0418020826b)) (q (w 0x820f2c62b0979 0x9bc1ea41e7846a 0x2c4c4a48081025a 0x9c45b786b283d7) (w 0x1a0c1e981c30d82 0xd620f8c7dd0bda 0xdd430880650622 0x1aec3568271043e)))) (q (q (q (w 0x119413886b280cb 0xb1c0ba817102e6 0x19c03286a3033e 0x7c426185b5154a) (w 0x5ac4a480290042 0x297c0f580cb02b6 0x1960a38b130fba 0x19463e826f0235)) (q (w 0x1f740be8a5f1292 0x1dca032c1471626 0xfec08b87650c22 0x46e01485d311ce) (w 0xc720adc53d0951 0x4c423f83250f52 0x6f4131828682e3 0x15040d2862501ce))) (q (q (w 0xae4136826b056a 0x137c48941738cce 0xc3c1cc41758076 0x1134295855107d2) (w 0x7ae118802082fb 0xaea0f8c2930ce5 0x119c3c342038526 0x1fb435784ba8413)) (q (w 0x1aac424844906de 0x143c24586430d72 0xacc0d4420f89fa 0x89e19882ba8353) (w 0x147a077c4f101dd 0x21da02ec01500ba 0x190a118c82f0c22 0x6a4454424d86fe))))) (q (q (q (q (w 0x2cc127c509122e 0x9864aa82da84b7 0x1fd43f880db0ff9 0x9d614b83c481b7) (w 0x1a2144c2350579 0x16ac41b429d8be2 0x1fc410742af875a 0x114c36842bd8fd6)) (q (w 0x5e411d42c7894e 0xa0c3e0841f0aaa 0x5e629b85d90aca 0xaac15d84f517a1) (w 0x208c0bc828f0552 0x224414b87a482f3 0x1b1c022423b8ffa 0x2bbc34483d08507))) (q (q (w 0x159c2b1821309be 0x2a541e842a98b0a 0x1c84347871315de 0xaa429083f90e4e) (w 0x1be2154c585052e 0x112155c22b0706 0xb4e1fd84010d3e 0x6c61ba81b1090d)) (q (w 0x1102170c1c30ce5 0x157217ac36b089a 0xbd413b862b0816 0x80c37b81b08603) (w 0xb7438b42038d0a 0x15c2128bae861f 0xc663bf87f9052a 0x2fc09a431d8172)))) (q (q (q (w 0x2fe1c2846b092e 0x4d62d582af1111 0x192a157c5510ab9 0xa1a192c4b5096e) (w 0x674060432d837e 0xd0404b408f811e 0xa5c0e8803708d2 0x18aa060c4d10e36)) (q (w 0x1eea04bc097053e 0xd3a0cec15d03f6 0x9c408440838106 0x10242364109991e) (w 0xdd430883ad08f6 0x1ecc170429f864a 0x1fd2170c87510ba 0x2d0405b432f84e2))) (q (q (w 0x17d44c583b9081a 0xd441b483890c86 0x6fc294850c816f 0xd56550852a8687) (w 0xa04286853502d1 0x18ac379870d0b26 0x13f44d982910526 0x6fc0ef850c82d3)) (q (w 0x1e2c08c876e83bf 0x784179436b9026 0x9f415989cb090e 0x10da179c4e104f2) (w 0x3240aa841714d2 0xd92064c4710856 0x116c104415585f2 0x239419087b88413)))))) (q (q (q (q (q (w 0x2bac3dc43218a6e 0x18bc2d5437f8a6e 0xa2614480208707 0x4fa194c32906fd) (w 0xfe209fc3ad088e 0xca21c2c4b9096e 0x1da194c1b7067e 0x14dc187838d1636)) (q (w 0xc6c000407785aa 0x167c15640018b5a 0x6d426f82b68637 0x24a15bc297117e) (w 0x137c02843878426 0x154403a887080a3 0x134438d848b07f6 0xf2c43982048713))) (q (q (w 0xe1c4544205876a 0xe660178b7a870f 0x13121c3c5ad070d 0x93c44243b994a6) (w 0x199443e43bb90c2 0x9bc26f811a878b 0x5740b187b3098e 0xf2e2d784fd0dae)) (q (w 0x160c2a28b5f0bf1 0x26843e343cd8aea 0xf3e0af81630f6e 0x16ca151c2a306a9) (w 0x13c411a847d060e 0xc1e2da83f4846b 0xc1a1aac4831391 0xe4c38b42d985b2)))) (q (q (q (w 0x752055c31f0156 0x7ca0eac8d702e2 0x160c01d41f38672 0x5c60b888528077) (w 0x1fe45f589a10ffd 0x2d9219cc8e10fee 0xb1a1b3c36716e2 0x103412642c782c6)) (q (w 0xf46244824a849b 0x176005801100b9 0xf5603984bf0c79 0x241c24585ab0505) (w 0x24416242838d76 0x30c40688a1287af 0x1aca068c8fb0122 0x286c20088cf0cfa))) (q (q (w 0x2c6c1af43e7800a 0xc3e1c6830f0a6e 0x6e40e88c7d0b49 0xbac19288f88373) (w 0xffc1fe8375075a 0xe3633d86b286bf 0xfe635d8907027d 0x18421c6c1cb0719)) (q (w 0xbac382877306be 0x1aec48386bd0d5a 0x1a8a200c4d10dee 0x16941ba87a111a2) (w 0x103623986108817 0x14840f784211439 0x177c24f84ab13e6 0x166220bc5090dce))))) (q (q (q (q (w 0x128c2bc441988a2 0x108659e848a883f 0xa843078add08d1 0xa86268871b08a2) (w 0xb5a05fc0bf072d 0x441d442d78696 0x233433c43978592 0xf3612383cc8753)) (q (w 0x302416381c103ad 0x265450584af05de 0x34c27e86d709c2 0x75e2778675031e) (w 0xb1c04a80d5004d 0x175c4578c1d0b22 0x20cc46683170e9e 0x9e33a818f01a6))) (q (q (w 0x75c41b82210ea5 0x1aec35684ef004e 0x82013c4fd0dae 0x82c010408b8116) (w 0x75e1198020812b 0x82042c0850041 0x244010407f80fe 0x82e11780208123)) (q (w 0x82110ca130041 0x2964010410d821a 0x8ce5078020845f 0x67a163cbb90041) (w 0x2eec010419f83ea 0x109633d8020862f 0x82216c7e30041 0x25bc0104435942a)))) (q (q (q (w 0x10f65cf8020886f 0x1742220c8dd0041 0x25dc010445783ea 0x92e0fa824a88db) (w 0x82239c1f509fd 0x1414010419b8336 0x1ee03d802088ef 0x8223eca890041)) (q (w 0x47401044859856 0x121e3ed8020823b 0x8224bc9610041 0x1c010449b91f6) (w 0xc60188020800f 0x8224ecc7d0041 0x22b401041998332 0x12ee54f8020895b))) (q (q (w 0x172a25fc6db0041 0x7d40d744c183ea 0x133649a8020835f 0x82269c9ad0041) (w 0x2f1c01044d796ca 0x1376511802089b3 0x8204fc1f5013d 0x59401041818302)) (q (w 0x81e103802082cb 0x82108c2110041 0x319c01041cb8396 0xb36166802089db) (w 0x8227ac9c30041 0x3bc01040eb81d6 0x3fe07f802081df 0x82051c0a30041))))))))) (q (q (q (q (q (q (q (q (w 0x7d40bc43d787ae 0xafe0fa82be82f3 0x26121e8c1f507a1 0x6e401041f583ea) (w 0xe361c680208373 0x82068c0d10041 0xd9c010408f811e 0x8d611a802086cf)) (q (w 0x8227ccbc90041 0x440b340218106 0xa402240118016 0x2a4016835c8107) (w 0x176164805c805b 0x234433e87a10d05 0x34600280d08153 0x59e27b831b0b9d))) (q (q (w 0xb2633e88d111d9 0xf5a18dc0070c11 0x12242ec83970496 0x3fe0a280fe86bb) (w 0xf9414984e30a5d 0xf040d48589001e 0x141c01588c103a2 0x20dc1ba887b10da)) (q (w 0x134437b888910b2 0x33a1ebc4ef0c66 0x9c41eb84e3814e 0x2dd21aec5e306ba) (w 0xb121aec35d0912 0xb1604885d9072e 0x6c455812500e5 0x1934134863b0dde)))) (q (q (q (w 0xa4c14081c101ce 0x1bdc1bd86670cea 0x161c136826b0d0a 0x134427784750b22) (w 0x21b43e18351043e 0x234c35941259112 0x27a4040805302b2 0xa44b280cf0282)) (q (w 0xb145fd81250262 0x496138885910f6 0x20da1cbc2cd058d 0x494444885907f2) (w 0x14a1ebc27106ba 0x33c0a0807f1202 0x9c442c83d712ca 0x15ac4db86b287af))) (q (q (w 0x19c0ac84670202 0x33c0a0890f00a6 0xac098808312ca 0x222443d8375043e) (w 0xf5c1388859106e 0x17403b4125824a 0x2784614839680ef 0x50402984d3084a)) (q (w 0x176403b43758262 0x97402082dc80ef 0x37408e8635025e 0x101c165808b0332) (w 0xa243a983770c86 0xdd403b88370a2a 0x114219827110b2 0xd740e58609067e))))) (q (q (q (q (w 0x49402e853700aa 0x10ec1bf40418bb2 0x17429b85150652 0x22bc022833f0bb2) (w 0x1dc41b84fd0dae 0x127c1ae827110f6 0x106092804116ea 0xe54040832106c9)) (q (w 0xde40a582c880ef 0x21b4283825b00ae 0x224414b88891046 0x70400c83e2824b) (w 0x34c0fd80e70d66 0x3fc040818f02b2 0x21ec43687c313d2 0x63c0698172825f))) (q (q (w 0x318c0338159071a 0x4ec3c9812f106e 0x4c4014808312ca 0x18cc35683df024a) (w 0x13bc35d86670cea 0x1f0c436888910f6 0x496020827110b2 0xd9a01cc039045d)) (q (w 0xb92089c1130cee 0x30e1ba80110186 0x30a43cc412f8396 0x1094269891d0333) (w 0x17a2117c8090262 0x93c0e5804513de 0x2244436850707f6 0x10442c8125025e)))) (q (q (q (w 0xe040e6425d84e2 0x22a4321848b0446 0x12743a9825d0513 0x1141ef826d04d6) (w 0x104448886d0f86 0x4941388859025e 0x40c0a2838c84bb 0x93c0608447188a)) (q (w 0x224443688590a0e 0x30642c83fd07fe 0x1e4c3a9807f1201 0x21b43e1860f0512) (w 0x9b413580c10207 0x494097825d07be 0x9c4020889110b2 0x132428083588183))) (q (q (w 0x27c40d18023106e 0x3d405781f9019a 0x165c3328269009e 0x1b7c1d784a7048e) (w 0x39c10a86550c6e 0x22a42d3826d04d6 0x1a1414b886d0f86 0x18cc33a866709a2)) (q (w 0x1b5c35d86ad09de 0x64359402389fa 0x7044f4815907aa 0x16442c3883700ce) (w 0x34c3c982b902e6 0x20c4b2813b0286 0x18cc1ef80230052 0x3045fd84ef0cea)))))) (q (q (q (q (q (w 0x1f0c436889110f6 0x4942a5827110b2 0x60a00cc5070082 0x1094351402383b6) (w 0xa941d1874a8083 0x3064098213043a 0x298c078832708d9 0x27bc479841d041a)) (q (w 0x208c2db83df1906 0x36440385c281e3 0x10ac1c688370ea6 0x26f41ef8c830656) (w 0x222443d882301e2 0x9c400c8b910396 0xac1958bae81e3 0xb7c06480268057))) (q (q (w 0x17ac29089c10a92 0x150c413847106d2 0x3c40158083019e 0x208c00c85070bb2) (w 0x134437b888910f6 0x3641c6402784e2 0x15c5d78c830882 0x8f2015c2971112)) (q (w 0x364220812901fa 0xac09883df071a 0x19e412384a68057 0xf8c06a801f04d2) (w 0x20c07380d30caa 0x7ec05981ff0382 0x22440158bfb043e 0x199c33a86d7004e)))) (q (q (q (w 0x6428384ef09fa 0x222443d886d0f86 0xfc5d7402784e2 0x8f2064c8230057) (w 0x32400c40f18232 0xa6a00cc02704e2 0x22a42d382131906 0x16bc1b64027852e)) (q (w 0x3f61a582048193 0x4961ee834502b5 0x32c03385c30d05 0x1dec06c82c7085a) (w 0x1322065c145084a 0xfec1ed83d902ea 0x99c25d85a50c86 0x4be27e86d7019a))) (q (q (w 0xb1c2ad80f5097d 0x56646c8b370376 0x20ac5da81a90b11 0xd7a0adc4ef0c66) (w 0x1ab426886f70d86 0x80a0b9c6110d76 0xc940b9848f0352 0x16e428380cb02b6)) (q (w 0x18cc26886f70396 0x11427e86d709de 0x1d920adc34b0b5e 0x9bc0ad876f0802) (w 0x56e2d780450a0e 0x1dcc097815904d1 0x233435187050116 0x91c0ad80e110ee))))) (q (q (q (q (w 0x16bc022834b0396 0x1aec35e84ef0cea 0x32c04d412f8032 0x9bc0d487690b12) (w 0xb14097884d10aa 0x17428384ef0c66 0x16bc022834b0396 0x26e00c85d90c12)) (q (w 0x126c097c0f50131 0x1764304834b02b3 0x56e04d81310032 0x36406584bb0f31) (w 0x4c4212839701c2 0xe2c08282368197 0x72c02e815b0196 0x176430485af008a))) (q (q (w 0x26e04d81310032 0x34c0af80d50a35 0x32e0c788c304d2 0x1ecc32f41058502) (w 0x95412382930196 0x199c10f87a704da 0x13f44d984ef0cea 0x176402e82d48197)) (q (w 0xa3c185857c82b7 0x23446441738f4e 0x38443b86a30cf2 0x56c4f4812502e6) (w 0x1741e8809d093e 0x26c27e86d70bb2 0x12cc2ba415b8032 0xf2c32641758972)))) (q (q (q (w 0x7841a088930dde 0x137c00783f1096e 0x1bdc2f185af0236 0x46e12a821f09a2) (w 0x12d442e8a0b1055 0x9b408d80450196 0x178c2dc826f0f4e 0x32208dc4fd0dae)) (q (w 0x3541f141db8846 0x1dcc0ed804501a6 0x9a407385d704de 0x21dc301883302a6) (w 0x199c08d87bb10ca 0x15a208dc4ef0cea 0x1e9c0b9828f0a7a 0x5ce1d4887682a7))) (q (q (w 0x127c07e804502a6 0x46c1a5809d0b46 0x1b5c2ec850702b6 0x3f600c809b09fa) (w 0x12ba08dc3d10135 0x10142bf415b831e 0x56c428814100a6 0x49424f856f09be)) (q (w 0x6402e811b013a 0x3f4014809b0bb2 0x34c0a183d4824b 0x20a43d182ef0096) (w 0x22bc33c85911186 0x13bc33a8667031e 0x12e04184fd0dae 0x15fc25484310825))))))) (q (q (q (q (q (q (w 0x50449f80530a42 0x12c4288239105e 0x168c26886f7043e 0x27424f85d90696) (w 0x27424f81730032 0x3f404181250236 0x6404d84fd0dae 0x11c42e285fc8097)) (q (w 0xa5430087570a86 0x9bc0d48589051e 0x18cc2ec85070c12 0x26cc123817509de) (w 0x26e025801909fa 0x13c143802307c9 0xad4136826b0352 0x91c31983690a0e))) (q (q (w 0x3f63d880988047 0x72c01181dd0116 0x1bdc4d9824702ea 0xfbc26884ef09fa) (w 0x12c00c809b0262 0x176418985d900ba 0xf8a011c3d10032 0x164406982690036)) (q (w 0x6f432f8625031e 0x9ac027828702be 0x20c10f82b504da 0x15fa00dc24702ea) (w 0xed42d1859b0692 0x176402580230696 0x3341fa40238032 0x16bc277867504d2)))) (q (q (q (w 0x122401187bc8097 0x12e211804a8047 0x1de404dc18f008a 0x2cc137887d0196) (w 0x13f44d981750b72 0x3d40d1411b848e 0x50e0988158824b 0x4ac1c580d90599)) (q (w 0x2aca06cc4850252 0xecc20f4159819a 0x18ac31283e30da2 0x35402783e282b7) (w 0x5ce073826901a6 0x44a09fc13f1071 0x18cc04888e31312 0xc4c00c411389de))) (q (q (w 0x8e01181a386f2 0x117a0f0c1ed0ee5 0x176402e8351153a 0x122412584890226) (w 0x44e0d180190046 0x230c12a826d0209 0x13bc33a86670b12 0xe845be811e820b)) (q (w 0x1f0208fc34b0b46 0x75c22c828f0b42 0xe740dd8495050e 0x17435f85370a2e) (w 0x93c41c41a38bc2 0x91c27e89b302ea 0x7e60a584d283db 0x2f0c3aa87050ef2))))) (q (q (q (q (w 0x93c42d887d003a 0x26cc0d1817503da 0x1aec27e86330d7a 0x174244850709de) (w 0x91c5b780450bc2 0x7608980230032 0x5142128c290d05 0x8bc13780528227)) (q (w 0x8c0e5801d0186 0x7b645489dc803b 0x7600c801d05ad 0x34c06a8453055d) (w 0xf4400e420585ea 0x83606a8044803b 0x7600c801d05ad 0x93c4128c91038d))) (q (q (w 0x26cc12381750346 0x141c27784fd0c66 0x8c244801d0032 0x68e00c82d707a2) (w 0x4c42f0805d038d 0x64011801d0346 0x6a43e182268033 0x93c138826d04d6)) (q (w 0x1a1431989b302ea 0x91c26884ef09fa 0x7600c84c30a0e 0x9c44b2812f0909) (w 0x1372011c01d0262 0x33c11e823b01ea 0x13bc319824304e2 0x246a00ec023003a)))) (q (q (q (w 0x5140c084251852 0x27f44b386b28047 0x68e0a28181084a 0x89e3ca81370ea9) (w 0x9b413582930509 0x222405987a709fa 0x141c13887c310da 0x91c00e80190986)) (q (w 0x97c1d98578846f 0x9a432a818d0946 0x6f40ac816f0c4a 0x15c4143804f01ea) (w 0x9ac33a86331366 0x13bc27e82b504da 0x9c43e1886d048e 0x130c28382370106))) (q (q (w 0x197a11bc01d0032 0x26e4136826b042a 0x141c2f181790f26 0x5d426886850986) (w 0x1f0c12384fd1366 0x37c45e82d88473 0x128c10681b2847b 0x9a436880af047a)) (q (w 0x9ac0dd81f70c56 0x19941ef82150432 0x8e4448823b15de 0x5d413887c310b2) (w 0x1a1433a86331366 0x91c26884ef09fa 0x7400c84c30a0e 0x110c2d340af846e)))))) (q (q (q (q (q (w 0xdcc3c983b1052a 0x9c44885d902f2 0x2bc268868504e2 0x2be11b801d0032) (w 0x5e606a818d04d1 0x42c06782730161 0xc12f864701f6 0x13c0af81bd02f2)) (q (w 0x1f041478571050e 0x15e42ba83b30b06 0x19d431989b302ea 0x130c28384ef09fa) (w 0x2dd424f82470106 0x6411b80af003a 0x13c0de815a8007 0xa5c332826d04d6))) (q (q (w 0x5d413887c31122 0x19d431989b302f2 0x20c28384ef09fa 0x642618003048e) (w 0x7d2001c0af003a 0x74001805d0c0e 0x11ac5c840038032 0x67a00ec0030032)) (q (w 0x33406e83e905c6 0xc00e80be815f 0x59c2e940038032 0xfc200ec5ad080a) (w 0x2d9c00140b1843e 0x41c21b40038032 0x9b413583308033 0x10145bd40bf8f4e)))) (q (q (q (w 0xc443ea40dd863e 0x1de2083c6a9097a 0x2a840e6415b9822 0x6401c84ec82cf) (w 0xcc0c28269019a 0xc2778675000a 0x21d200cc091048e 0x21fc4418831053e)) (q (w 0x134437b86c310a6 0x67e2ed83cc8073 0x4d60dc81350089 0x67e27e89b3033d) (w 0x256a0d9c32f10f5 0x12840cf8447026a 0x134436180390366 0xe600180190bc6))) (q (q (w 0xfec1af80c90089 0x21fc41888750922 0x134437b86c310a6 0x164a064c6bb0d5a) (w 0xc54249870b04ae 0x111c0e8848b066e 0x15e42ba819f077e 0x91c0ba85090dce)) (q (w 0x16e42f184fd1366 0x1d2c0a580a88367 0x80c137822b0ede 0x58c2508877105e) (w 0x2a62dc84d10366 0x8242c5826b0a8d 0x1eac42a8111033e 0xe42dc80c90152))))) (q (q (q (q (w 0x13f44d9824702ea 0x6600c85e30006 0xe607a810100f1 0x10dc01980cd0391) (w 0x1e60018091000a 0x173a054c0030211 0xfec223843f0c0e 0x13443618491075a)) (q (w 0x26cc25085750b06 0x59a064c24709fa 0xd0c29185e70b1a 0x12842ba80c91072) (w 0x5d428486e70dee 0x9b427e89b3048e 0x8940bb40c989a2 0x21f4101826b170e))) (q (q (w 0xf3c0648231105e 0x16e41dd84d10dee 0x157418a806a8193 0x2d448f822d07c6) (w 0x9b4312862b077e 0x15d4044859704d6 0xa5c0ef82f50af2 0x222c05088330942)) (q (w 0x2a406487bb10ee 0x1aec35684d10d86 0x26cc0ba85090dce 0x19d403c83bb09fa) (w 0x64123803909de 0x147401b40898006 0xe4044843910b6 0x111200cc0190006)))) (q (q (q (w 0x3f201bc5db025e 0xe406c40898262 0xde09880370143 0x3264a380198032) (w 0x1e206cc26f0ee1 0x91c27786750072 0x246c303807480f3 0x126433e8445088e)) (q (w 0x53421784bf09f2 0xf445440fd8e36 0x2a407e89dd04de 0x6401c84dd09a2) (w 0x3f43b9403d8192 0xe401e8c8f04de 0xf600c84d10192 0x3f612380030389))) (q (q (w 0x446098800301a1 0x422097c03902b1 0x1d320acc0030192 0x58e41888750b86) (w 0x21f441c85c30ea9 0xae4135816300d2 0x19c04581dd079e 0x13e401c808909ba)) (q (w 0x5d409881590b72 0x26cc00c8111048e 0xf404180c909fa 0x32c04d40198006) (w 0x5d443f88750ee2 0x13f400c89b3048e 0x9bc44185b90006 0x26aa01ec00304e2)))))))) (q (q (q (q (q (q (w 0x26e123834d0566 0x263410f86f50a25 0xa4c04d8877065e 0xd340ce828f0522) (w 0x1bdc123803d0386 0x64277866709a2 0x9c400d403d8bc6 0x13bc319867510fe)) (q (w 0x6400184fd1366 0x68200dc03d0bc6 0xf400d80c98386 0x46c491401b8032) (w 0x6c00c800310fe 0x70c04d83c4807b 0x5cc04140cb848e 0x21d401e8297031e))) (q (q (w 0x5d406587b7110a 0x26cc00c801b048e 0x13f433386750c66 0x2da200cc00309de) (w 0x68c3c9401b8bb6 0x9c407e83df052a 0x78c39c8736807b 0x1c541fd81170ee6)) (q (w 0xf2088c69f05fa 0xe2a00dc0190036 0x1fc09882cd0332 0x80c24e853a822f) (w 0x46e42d88390ef2 0x2b43a383ab01f5 0x594324807f0146 0x3d404a816f1462)))) (q (q (q (w 0x84c112822b0376 0x22a43328597009e 0x13441e7811b052e 0x91c0ba84ef0c66) (w 0x9ac13884fd1366 0x28c20acc26d04de 0x199404282130376 0x222c07086a31152)) (q (w 0x11dc088821102b2 0x9bc12384d10d86 0x4461c785ad0986 0xffc27285330f29) (w 0x12441d682030046 0x1b0c42d88390ef2 0x9a40b6874682b3 0x614033807f0146))) (q (q (w 0x8ac0dd80951462 0x56445486650426 0x19d426883cf00f2 0x5d435d86ad09de) (w 0xc27e89b3048e 0x1e6137826b04e2 0x133451880850d45 0x22a433282130376)) (q (w 0x11403c888b01c2 0xe3c01e85ad0222 0xc00d80190986 0x20940ad4079848e) (w 0x160c61a8736812b 0x772051c1b50456 0x133451880a3010a 0x22a433282130376))))) (q (q (q (q (w 0xe426e8095052e 0xf413785ad16d2 0xe3c12380790776 0xe600d80190006) (w 0x2a203cc1310141 0x4bc13440958036 0x2542d683ed030a 0x19d412381430112)) (q (w 0x64001838f09de 0x6e01c80290036 0x2ba01cc15f0339 0x51409540958aa2) (w 0x235c5d7883f00ce 0xa542778667043e 0x183407a8bd908ea 0x2fc43f40a19246))) (q (q (w 0x13f44d9824702ea 0x28e27786670072 0x176c05a803b0bf5 0x634024852107c6) (w 0x7ec46b86250a26 0x134437b821f04da 0xe427e89b302ea 0x18340e184ef0cce)) (q (w 0xd341498291051e 0xc243c7403b848e 0xd3407a82950076 0x2842dc80a30c1a) (w 0x642f182470986 0x221201dc0030036 0x91c0ba887f04b6 0x112051c4fd1366)))) (q (q (q (w 0x51417e8127012a 0x6c41bd81ed1072 0x276c05085b90b5a 0x1bdc00c84c3071e) (w 0x18cc39e86bb0d7a 0x9b4315860d01ea 0x26cc0ba84d11116 0xd34149829109fa)) (q (w 0x1b6446b80670072 0x28c12381c30cca 0xc27786670076 0x10bc55a40958036) (w 0x254084877908ba 0x70c39e866504de 0x18cc123803b0146 0xee001801b09de))) (q (q (w 0x25600180c902e1 0x28601d801b128e 0x25600d80950075 0x9bc2d68c0d0ee1) (w 0xc00c88170212 0x254050803b0262 0x6600d803b0192 0xf0c2c7401b813a)) (q (w 0x36080800c8077 0x148448380ed0951 0x25630d84e70d1a 0x15a422385210d91) (w 0x25604a828f0afa 0xf7a050c0ff175d 0x1e4c14a80570296 0xc06882710142)))))) (q (q (q (q (q (w 0x2164317813480af 0x641cf805704e2 0x177a02bc4d10d86 0x28600184ab0032) (w 0x7a202bc057191d 0x199c13883c7043e 0x2f6402b800309de 0x9c455180ce80af)) (q (w 0x28e02b8131022e 0x7a2020c4d90081 0x13bc333821f04e2 0xc02b81710146) (w 0x641cf852d17b2 0xe7c00c852c80af 0x38402040a38032 0x2be211869e8083))) (q (q (w 0x15c00d80a30955 0x15e054801b8006 0x28e42a80e510b5 0x120c2308429018d) (w 0x1322010c0210153 0x153443a819305d2 0x11240c180bb00c2 0x179c11285f104ea)) (q (w 0x1b5c2778633079e 0xa5c1c288a909fa 0x1344136826b0e36 0x1d5411582ba80c3) (w 0x2fe0a2814b1312 0x2c2425883bd0aa5 0x1de462488db04ee 0x2fe02280bf03da)))) (q (q (q (w 0x1b0c34280d10142 0xc35d86bd09a2 0x6c44588710f8e 0x1b0c00c888b027e) (w 0x48a050c01b09a2 0x1534368887504c6 0x17c42728275009e 0x13bc31983cf00c2)) (q (w 0xe1445484fd0dae 0x1344135871b052e 0xdf41e1891e80c3 0xdc42348223062a) (w 0x1e3c623874f0c1e 0x1c6c06880ff0296 0x9b413588a9052e 0x184137877309a2))) (q (q (w 0x6c02b85b90142 0x25a063c0030032 0x25e2a883ff07fa 0x177c02282eb041e) (w 0x21fc063883305ea 0x9b403087bb10ee 0x28414b838504d6 0x12ac26886c30e36)) (q (w 0x16e4001801b0032 0x81c05f406180ae 0x21c43e3806101a2 0x134436186851116) (w 0x6c00186bb0d7a 0x1f1c137811a8143 0x9ac0ac40bf89a2 0x184405f80450806))))) (q (q (q (q (w 0x222c26880a11072 0x16e400d87c710e2 0x28603084c300ae 0x190c01081071531) (w 0x205c3c687710e9a 0x1144224844d0a9e 0x171c2f884e504ea 0x22a42dc83cf0bce)) (q (w 0x1c6c1c286bb0d5a 0x5ea010c29709a2 0x38424b84ad000a 0x9ac01088a90426) (w 0x9bc00c805700c2 0x2fe001801b0142 0x102a063c0df0605 0x190c3c785a502a2))) (q (q (w 0x31c02280970c1e 0x2fc41982f501c2 0x843dd887f0ee6 0x1c6c135826d070a) (w 0x64268826f0d86 0x15c2dc80030036 0x86050829700c2 0x2154429827510b5)) (q (w 0x6401087ab109a 0x15c2dc80030036 0x22144d5887c8043 0x4aa030c21f0166) (w 0x1dcc03380f50296 0x9bc1e985950982 0x21dc4458bf7052e 0x6c277866700c2)))) (q (q (q (w 0x190a030c0030042 0x154428880490abe 0x98c02284a5051a 0x7ec05786950caa) (w 0x20e40b786250c56 0x22144388c4d11ae 0x80c148829304da 0x7b41bd86670dce)) (q (w 0x14241e787a70166 0x6c00c84d109de 0x130c00180570b72 0x286010821f00c2) (w 0x2bc00f83b70089 0x18fc34b883300e6 0x2c5457681a50092 0x91413182650402))) (q (w 0x1af433387730482 0x13bc13786650bba 0xa5c43287bb0d76 0x21fc5fb85ef043a) (w 0x6403080a11116 0xc01080570036 0x7e00d802113b6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9187564043225643221106),(1,1925175),(2,1695883),(3,16576331822),(4,1139547611097399374),(6,14765236338),(7,62129386946608),(8,1597611),(9,1657386792527716369),(11,4464621025927287398432),(12,16107069495),(13,139104328876087),(14,9335174024611533176985),(15,131956428169248),(17,1134993428028817454),(19,792356587435803543049450414112),(20,1761313),(21,136355616923842),(22,4726370954754116574936580775616654),(23,14563565622),(24,1035924682728341550),(25,1053933581800390702),(27,1008869542140952609),(28,166042362306595),(29,13724918087124272226356),(30,136347159814190),(31,132506252230809),(32,8855157817642895409198),(33,1085497266461343889),(34,1753174),(37,9187446906743572283430),(39,172627352502283),(40,1049401942277414950),(41,123155503128600),(42,139104395567159),(43,136355549806647),(44,85772108693537),(45,75566756115030221585490034),(46,16779141315),(47,8892389107651829145714),(49,442401),(50,123159732002961),(52,2535598340221989751994633026928674),(53,12322888955985366491143),(58,14020647027580901236828),(59,76473708761182573487054993),(60,9298167882691754967073),(61,1040428280677720110),(62,968388282986668167),(63,9731956782),(65,704545),(66,9597706286),(68,78073043542049),(69,9597673518),(71,8634116671818708344878),(72,13892706350),(73,76171514222288360351072371),(74,626472919717040038660368883744),(75,34712057846538332262739703191333302429446270418978),(76,63225609855002),(77,11142351393308501532719),(78,139104932872306),(79,9187523510829667721263),(81,76171182081742165437243439),(82,9297667978737553473590),(83,2072733),(84,1121513415740956786),(85,1121528814138876111),(88,1657386792527921199),(89,68727060422688),(91,33068805254270961505160498141812225759252645675014),(92,15100780598),(93,6368924221690398223423438432845830),(96,72846267147453198103879727),(97,8892339525717347123233),(98,74357424422004477572866254),(101,91283197575808795699241007),(104,128656753295406),(105,1396163716931960851),(107,9187564043226314358990),(108,128653061865527),(109,5030607071604592314727772222570528),(110,1121528813870219417),(115,117276946786429752976916514),(116,1761394),(117,86321998733358),(119,9187564043225038725166),(120,614091105568089013377053949985),(121,79168461479983),(126,136347159855159),(127,113809990819886),(129,41209171387523031940591086055410958368),(130,31133529595734850531614752),(132,1135043461647253559),(134,1035921382918176814),(135,107212048482320),(137,8486209423169792294958),(138,58827227914266),(139,123154899255329),(140,1085491218274820249),(142,810742502202130478),(143,9224493565667572285554),(144,1035951066040360999),(146,932329245572735003),(156,1117021354139672603),(169,5132066194895724719219573497651232),(170,8892285520461749043342),(171,9187564039925631549597),(180,492749472769627473792103531762765305020450),(181,124804368777350),(183,14905419600110310195234),(184,128657893703713),(186,203417369485362),(188,11437373169107428827143),(190,67797768039999964398932169738355474454),(191,579425457007256649777099194423),(192,86321931575342),(197,16980303986),(202,707149264271319094),(203,411078048925814595148352666896638757109794),(205,1121523315976249390),(208,63225609928737),(210,14351922699557398528015),(211,1139547610627768547),(212,94904920068321883185356846),(213,117653314789399),(215,9187564045975429070895),(219,2056306),(227,1121528813467484320),(229,129208052441134),(231,8634112172072002486443),(232,53332488618016),(233,128654404575370),(234,91282533465963706724917262),(235,132503030800430),(236,1135030261064368161),(237,1121522765482541209),(240,8855450571959102734360),(242,247613398103517349159771635746),(243,132503030603822),(244,747790745615228557737144483887),(245,132503030833198),(246,1134990672672456736),(247,16980181186),(248,50180425894266592640809710752641663010),(249,2028471242300452216018334853971974),(252,1085474173093027886),(253,1360149213027319846),(258,32156492806943437225093704535551025915831311851530),(261,97318390079534),(267,1441220603389673489),(269,132506252238926),(272,1053933582672838702),(275,1134992877669023777),(276,4126125166683064173642484422404038145540980770),(279,72846045462253045388001313),(281,93469830922286),(282,5111783787106089057638648363499566),(293,15772434479),(294,544997683828957216),(297,16980435058),(300,1080949679992348689),(304,9150666047630171815990),(314,309521281802300121994276126752),(321,8523328073703642333216),(332,2039922),(334,20771621605576233811022334998885072930),(336,9187586502941676404765),(337,4103507276490631332923736871355245996810764322),(338,8892344067806392090784),(339,14764965942),(340,72845455040332552542552096),(341,15200662114420499152913),(342,116561924391106),(344,75264524660117768198791362),(347,75264709041941177797795920),(350,4178485897820030376133690340589600),(351,129208119345199),(352,335),(353,16980385906),(355,7157994304219489812526),(361,1040445321497026649),(362,1139528917117845618),(365,1080987069696376886),(368,6125867125758188032855907374587948),(374,1126036811208630386),(376,132505044328583),(377,7464233779847732975262146411077666),(378,12987070831176561827872),(379,16174932113),(380,1085484072456282306),(381,1121528813870399654),(384,58488567363354082089555957818285359129),(386,2015346),(387,127008090284182),(388,16979828890),(390,563012083009683516),(391,1139543212648161474),(393,16779255922),(395,13893132334),(396,614090803336751225850865041440),(397,16777658414),(398,74962256266693264873537568),(401,37480722140563735369343010),(405,1139534414675984537),(406,1414189110893363245),(409,108203325485551235583762470),(412,76171182126845782951116847),(414,623997044324487271618218393794),(419,1085491219483205826),(420,1121520016837673154),(421,16712130674),(422,58827899027503),(423,954876933476327566),(425,136905640812658),(426,1121531561440911474),(427,1080977166776803382),(428,1504246261309030414),(429,9224480056518695600242),(432,114363102445713),(437,8892366595144202551320),(444,16846250098),(445,15200626076826045120544),(449,12987633794325330714656),(450,208915598712892),(451,76171514199764857542041632),(452,8275847115334389870623706137067552),(453,123155504037921),(455,15705333875),(457,9187564043225978699970),(460,1121528813869490230),(463,16980598898),(464,1121515618656944322),(466,93469629595694),(467,10738704519),(474,139104933027954),(476,108208048442062280994865222),(477,76170960229920369031888928),(483,136355146186807),(484,75264524642103368816656536),(487,138554169499683),(488,129208052244527),(489,463901001343385614),(494,1035945575999725773),(495,16644243511),(497,1751918947952836614),(499,614085967227585832221743456343),(500,1540279456911376406),(501,132506252411025),(518,76473745082646489094283296),(522,139101644275866),(523,626470506293078807582966898735),(524,1711436585126076445),(528,129199126544416),(530,87971198984238),(531,9187491972985744785565),(534,80273945772048),(538,123708950847534),(540,9298240005718076661856),(542,114363102445614),(544,123705125642286),(545,1139534415279964305),(553,1841990940500246534),(554,37480390175749196260900892),(555,9187564043226313981999),(559,76473745654670719161221198),(561,9187491965286881665169),(562,9187564043223227007144),(564,1711436585662906428),(567,9187564039927376658592),(569,76171514199766513923932207),(570,1117024653010133024),(572,100949106403997718168330257),(573,12987052816778052313120),(574,1049465168827072558),(577,136905641074802),(579,96767426256942),(580,15436898419),(581,53332488683552),(582,13577884615420161097782),(590,118207768829998),(593,194620672491619),(597,15705358563),(600,12986944724889504055321),(606,1837523629186318408),(613,255045873156951779398740230154),(615,9187564043226247241842),(616,413),(618,1925267),(619,1035921382314131502),(621,33853944816845430664527916),(622,123705394077742),(625,139104864895009),(628,504460888599330892),(629,86322065752118),(630,932325396476641326),(631,432),(633,1085494517279621265),(634,1053939081372024878),(638,420),(641,623996742093032377856596476104),(644,416),(645,196819494387753),(647,424),(650,139104060350578),(652,14942425704640249831496),(662,16779108466),(664,75264709082523607659446425),(665,15052993577442286829597),(681,279804675603033005058632851490),(683,517972787932479526),(704,517972787932512298),(707,26391433527334),(708,4026925088),(709,3221487645),(714,4026875930),(715,63225945579546),(721,137455463850098),(723,11807033179050565034016),(728,1125984575748243488),(735,1892466),(736,9187564043226246914162),(740,563016481593106461),(747,463914196019830795),(750,58827899002906),(751,15168364658),(755,563012082338594848),(759,563008780984778799),(762,544988887064903712),(775,563003285641101341),(786,14315123789751604543522),(789,15089887040847405711394),(793,3547451),(799,3318031),(801,53332220182560),(802,3186971),(807,14794739135668052885538),(818,8389017642),(819,3547439),(826,3547447),(835,1080987066341130273),(853,3481935),(854,3514703),(861,428),(862,3514711),(870,9335137998013269033148),(875,3449191),(876,1135039055814598703),(878,616568496804033403844071522449),(882,9298244509318241452204),(883,3416427),(885,3481963),(888,11879637135),(893,136905774252086),(894,136904701403248),(903,130307833077937),(907,1925340),(916,132506252337294),(925,563012083009585200),(958,307042983687456028022492430370),(972,123155772473377),(976,10268844167),(978,1414193508939915290),(979,62126433886240),(990,138554573152482),(996,1135006073687965820),(1007,128654404575387),(1071,75264524642054434038972448),(1073,827018303150502121761732689999),(1105,309521584070576447957808676896),(1108,8389001248),(1109,901317066687058518492334874656),(1114,3481959),(1130,16779018387),(1131,1360145914559586318),(1136,1053968764360220726),(1139,136904768675993),(1143,1085491219751624864),(1153,657604169670508590),(1155,3514721),(1162,138555109113911),(1169,16644915306),(1173,16644177936),(1175,128653330300989),(1181,127007553347719),(1183,13577312604388260962351),(1187,2072801),(1188,80273610948662),(1194,1117015867252219958),(1208,2072822),(1214,544988887132012576),(1215,1121528813870227632),(1216,76473745677192017242423490),(1222,126454307012669),(1237,11142315362309238030383),(1241,3449203),(1242,132502963200105),(1244,6509953053),(1245,1116975727226069046),(1254,9298244509318174744777),(1255,1121528814205984944),(1256,135797739929686),(1262,138548666662967),(1267,1360145914492403726),(1273,1630362445917470767),(1275,13892698193),(1276,14020088512500852293692),(1300,131951059410991),(1304,96768432914478),(1307,13577366650333239574576),(1321,136905708208233),(1337,12323069112615382417487),(1346,136904701575337),(1352,136905574195431),(1366,1504311682318065678),(1370,123709823844505),(1371,9335174030110903509197),(1373,135254427492487),(1375,13960339591),(1376,135254360318087),(1377,16644685902),(1392,9298280541963685331113),(1398,14315123789751940145186),(1404,1121528814205984976),(1418,14905419600110645796898),(1422,9298244509318174679241),(1424,84122774093878),(1435,10268860558),(1440,1630361895557636173),(1443,2015467),(1459,16712032487),(1460,16779256039),(1466,139104396075234),(1468,1139540463869198524),(1469,136905372786904),(1482,135803042070695),(1495,2031768),(1523,1117021358501781547),(1525,128646484713515),(1533,1117019159478525991),(1534,1085495067438088337),(1542,9187586557923768402073),(1562,1121531563521876121),(1574,1135035757279698987),(1588,203417369329699),(1601,16644841633),(1604,135254427492499),(1605,1080947483117223969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400130 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1cea010c0230f29 0xa5c18684810572 0x12402086868093 0x50409d80530042) (w 0xa72010c1710262 0x215421c885b04d6 0x5c401087ab109a 0x2094054834e8043)) (q (w 0xad405d404980ce 0x20e449f806f0a4e 0x7540c3818d0092 0x1b640ec879503f6) (w 0x5c40e188711116 0x199c31984d10dee 0x15c2dc802109de 0x4ec00180190036))) (q (q (w 0x12600f814100a6 0x124030c2b90bdd 0x15c2dc802102e2 0x7c001801b0032) (w 0x7c0b880210146 0xc00d80570b72 0x64161801b8032 0x860018109003f)) (q (w 0x1dc43b9875904e9 0x12614b826f070a 0x111c03a88250a61 0x1c6c217814d156a) (w 0x1c6c024405789a2 0x6c02b89dd09a2 0xd2c2dc8003003e 0x1b72024c0190042)))) (q (q (q (w 0x4dc3c6405786aa 0x4f43bc406f8e9a 0x10412c40a18eaa 0x1060988c8b0e9e) (w 0x15e1a5842f00ad 0x3643bc876b00d1 0xae4135826f00ae 0x16e4098801b0032)) (q (w 0x12400183cf0042 0x8c11340a3803e 0x11a42c18c348047 0x12642238023052e) (w 0x2a638d8131085e 0xae41378a370ee1 0x164050842706d2 0x4c400d80a30152))) (q (q (w 0x1bdc00c80210696 0xc00f804909a2 0x944105811c80b3 0x43c2168a310466) (w 0x200c2918013053a 0x4418b8825102e 0x1640058015101a 0x6401085b9079e)) (q (w 0xc00f84d10dee 0x9bc02b87728027 0x64009881b0082 0x8402481310036) (w 0x1de42f780d88027 0x17bc3b8404180ae 0x4c40208c0d0142 0x1a440b40418696))))) (q (q (q (q (w 0x9bc020880d104a 0x6c00c821f04d6 0x7c27786670072 0x16e400980030092) (w 0x4cc0f040198042 0x17bc51484630f1e 0x6440d888b10fe 0x4c4009801f0042)) (q (w 0x4e001801b0092 0x2ff41ca802d06c1 0x2cdc04784ec8033 0x145200dc091000a) (w 0x2e5421e81550e1e 0x73c5188233074a 0x1540018091062e 0x62c1cf86090a5a))) (q (q (w 0x113c274401f8026 0x13240e886430896 0x7e4495818506ee 0x1b5c10983df09ea) (w 0x1e4c27e82eb1372 0x208c42c887b106e 0x152c00180a704e2 0x1141cf852d00aa)) (q (w 0xf400f80130316 0x4ac3ef810c803f 0x4c42968117025a 0x4c02a8003003e) (w 0x7e4a3803d073e 0x279a00cc0810031 0xa4405d4021834a 0x6942eb807115da)))) (q (q (q (w 0x11400c80d3106e 0x1f0c4368065028e 0x854109887b17f6 0xb610e87530432) (w 0x105c0d280191585 0xd34073814b048a 0xb43c9829507be 0x8744f3809b0ea6)) (q (w 0x7a45fd887b0426 0x1f0c411888310da 0x19d4333801f17ce 0xc13884ef0c66) (w 0x98c010402d8026 0x16241a68aed048a 0x8613584ef0cce 0x177427980f50829))) (q (q (w 0x26e414a82130b4e 0x1a1401680a70f26 0x220c411885909a2 0x7c009800304e2) (w 0x7c13884e2803f 0xe841e4401f928e 0x27c29f8a85003a 0x7627881af08ae)) (q (w 0x8a2016c0b501f5 0x29cc26b4039865a 0x10940e98377008a 0x5140c0883103b6) (w 0x7e43c6874d01fe 0x21d40d487711372 0x154001881710a6 0x1aec35684ef0c66)))))) (q (q (q (q (q (w 0x13f44d9824702ea 0x1061378013003e 0x18cc25081690071 0x142437386d709de) (w 0x13f44d9824702ea 0x604089403984da 0x274406a82688093 0x18944b8818507c6)) (q (w 0x84c11180f709ea 0x26342c587a5009e 0x7e43a580490f16 0xc01c88130ede) (w 0x16e402a85e30a96 0x5d427786330cea 0x7c27e89b3048e 0x9b4137826b0026))) (q (q (w 0x9a402581aa8093 0x31a43d987590aae 0x9bc020804902ba 0x26cc2778675048e) (w 0x12ac04e801f09fa 0x2a42020c01f0006 0xe3c0cd84650b42 0xc020825300aa)) (q (w 0x13a020c01f0026 0x34c08283e30566 0x39c025804501aa 0x26c13487b70ee2) (w 0x18cc33a8667031e 0x26cc123817509de 0x2632025c26f09fa 0x4541a680f50612)))) (q (q (q (w 0xc123804b10ea 0x12ac04e8041003e 0x7202ac01f0006 0x15437e84f1034e) (w 0x4c2a580030082 0x106c4c0401d803e 0x46449740418b5e 0x18cc0d487710b12)) (q (w 0x26cc123817509de 0x9a202ac26f09fa 0x31a43d9855707c2 0x11402a804902ba) (w 0x19d400e80130082 0x91c27e89b309de 0x205a020c003003e 0xc020879f0092))) (q (q (w 0xdac14a834c8083 0x9bc020804b10ea 0x7c0098003048e 0xc255809d003a) (w 0xd242e94041803e 0x16b437e84f1156e 0x4c2a5801d0082 0xd3401b401d803e)) (q (w 0xc0b88247056a 0x27400ec947003a 0x7e00f80030956 0x7600f801d04a5) (w 0x7407e82971229 0x1f1c01c887c803f 0x6ec5708030806f 0xdc45486650426))))) (q (q (q (q (w 0x4c2a582470776 0x7c2dc8003003a 0x32c02588748063 0x13bc333801f0062) (w 0x1e400fc003003a 0x13bc33380cb003a 0xc00f8171003a 0xe60a48156806f)) (q (w 0xc04c81390341 0x8c05040418062 0x205c0ab806e8047 0x71c00940498262) (w 0xc401b81310097 0x4dc01640558082 0x15400a810f02fe 0x1240df86250c8a))) (q (q (w 0x13c0af826b04da 0x8c14b86650b2e 0x22c042807f0082 0xc412381750112) (w 0x13bc31980370026 0xc00e84fd1366 0x13c06983e2802b 0x21d414b818f01ce)) (q (w 0x5e406587b7110a 0x7c041824702ea 0x19d431989b3002a 0x7427784fd0cce) (w 0xbe41b140158006 0x8e00e8914803f 0x11342ef80970089 0x193c384803b08d2)))) (q (q (q (w 0x7e408187530446 0x21641ef826b04da 0x9c445488230f86 0x248c0118297070a) (w 0x1c6c00a84ab0026 0x5414c800309a2 0x208c01f8776805b 0x9bc14c80318026)) (q (w 0xb600a802d04e2 0x2b0a01bc1b705d9 0x840a585b107ce 0x21643e1877701ea) (w 0x9c413785a70bba 0x1140118297070a 0x5425581b70bbe 0x134434289230e36))) (q (q (w 0x39a011c02d0006 0x7c0698839034a 0x12ac2ef8037008a 0x20940098675002a) (w 0x199c0c788710f8e 0x21f41e9806709de 0xb4001801d189a 0xcf201dc023003f)) (q (w 0xe22020c2f907ba 0xbd42eb820502fa 0x21d4418862b031e 0x19d436187b710a6) (w 0xe1435d86bd09de 0x86410a871b052e 0x126268826b1152 0x20a42c1817d08d1))))))) (q (q (q (q (q (q (w 0x994315802106b6 0x1241a68161047e 0xdc2d180450082 0x1b0c25581b70bbe) (w 0xd2c00986bb0d7a 0xa5c1c280150046 0x22a410c82150e36 0x134401d826b005a)) (q (w 0xc2011c003003a 0xc6011827104de 0x53c39b401f803e 0x6dc2d1803f038e) (w 0x9bc10b834b0026 0xb40118031003e 0x7e2688685002a 0xd414581bb09ad))) (q (q (w 0x4b415a80f50442 0x13bc31981170256 0x8e00f80030262 0x21f4016c2b91355) (w 0x199c0b8802300c2 0x7c001801d09de 0xe8c0f382a48047 0x9c407883de8063)) (q (w 0x204a018c1310062 0xda4033835905d6 0x4410d850309ae 0xc400582cf05a2) (w 0x20c00186bb0d5a 0x4c00e801f0046 0xf1a005c0150532 0x3042f74011805a)))) (q (q (q (w 0x199c008887510fa 0x74009813109de 0x2c011801f0006 0x7c09880230096) (w 0x209403088168023 0x7400f800b0022 0xf42df400b8006 0xbdc56140118016)) (q (w 0x1f0c14b85a70042 0x248c138886d1122 0x7400984d10d0a 0x224200ac0110006) (w 0x740b8827100c2 0x7e00880150006 0x87415283a30ea5 0x208c44185ef0426))) (q (q (w 0x4400f82711122 0xc00e80150262 0x3bc11a40118026 0x190c4fb80d6802b) (w 0x1de41fd86f111ce 0x216c1378b7b0126 0x13c42d6801d070e 0x4c001838f05f6)) (q (w 0x7403c80110016 0x75c45487c8803f 0xab44bf821303d6 0x2a4458e848306a6) (w 0x1bf400e800316f6 0x2c009854b0022 0x30c1174021803e 0x541c587990302))))) (q (q (q (q (w 0x7400f80210052 0x5600880130016 0x1f1c149877d13e5 0x84c4548589110a) (w 0x120c156833512fe 0x9b45bd8a91163a 0x1bf428486e704d6 0x11cc1c7849f0a96)) (q (w 0x2c00e8013002a 0x14a00fc0030022 0x7640a0839b01ba 0x273c10985ef10b6) (w 0x1b9c4f9852115f2 0x127c00f81710a12 0x74009801508e6 0x56008800b0006))) (q (q (w 0x7b200fc5ad0125 0x84c5bd8021885e 0x2c00a8011003e 0x200fc013003a) (w 0x1b941a382130042 0x7400f85c1099e 0x13c42a586fd0006 0x54009800b0022)) (q (w 0x4c41c9846e8003 0x1bf400a89cd0002 0x742a580030022 0xc6a000c0130016) (w 0x12243de80010bb2 0xb8c05b843c8007 0x1384262873f004a 0x1fdc47082ab0666)))) (q (q (q (w 0x1fe43f787fd0fea 0x1b5c26880010fe2 0xc5c28486e709fa 0x1c18240038006) (w 0xe00180010017 0x460008007168d 0x44009c01b175d 0xde418d40038006)) (q (w 0x760038970802b 0x22a42f3850b0545 0x1b5c00e87ff0a46 0x238426884fd0dee) (w 0x1fe43f787f50fee 0x44000879b0fe2 0x154a00fc0030532 0x22a415b82770892))) (q (q (w 0x6c3ff875f0bce 0x2da45b387f70bb6 0x1fc43fc87ef005e 0xc2d680010f36) (w 0x16b4182401b803e 0x18c00d8003003e 0x10d439f40038002 0x2e43bf858b0456)) (q (w 0x18c00180010ff2 0x400e40038002 0x2ebc07f877e8037 0x1ff400d87ff0b92) (w 0x320c3f7401b8002 0x400880d10036 0x174c0c280508037 0xbc00d80050066)))))) (q (q (q (q (q (w 0x24400887f50fee 0x1c1828001000e 0xe64009401b8002 0x4400d80010006) (w 0xbca001c01b0b7e 0x1e6c26884750dee 0x1fe405987fd0fe2 0x43fa800100c6)) (q (w 0xa009c5070006 0x13540b5401b87a2 0x76001824b000a 0x1024026858101b5) (w 0x93415584bd00e6 0x235c292863f0fde 0x2c4315816f0656 0x1ffc5d786f70cce))) (q (q (w 0x6440c482910526 0x161c26884ef09c2 0x1fdc23a80b3043e 0x1fe45f587fd0fea) (w 0x1e6c3f887e900c6 0x4c00183510002 0x49c0a28bae8027 0x1d7a00fc00109d6)) (q (w 0x9fc2ee85a7024a 0x1ff400f877f052a 0xc26886850002 0xfa406f8044803f) (w 0xd9413f82e30ebe 0x1ff44dd897d06d2 0x8606686bb0d7a 0x7c01087290fdd)))) (q (q (q (w 0x4009801d0fee 0x7fc0e084ca803b 0xa4414980ad03fa 0x1cfc2d38949043a) (w 0x740338081010e 0x134427786850cce 0xc00087f50fe2 0xa3c36687fe803b)) (q (w 0x1fa439f85a7042e 0x11fc4aa8420803f 0x8c01387ee8047 0x1dc1ca807d0ffe) (w 0x134434287e9003e 0xbfc1f9401f85e2 0x17d4321804507f6 0x8604687fd0042))) (q (q (w 0x161c01083910241 0xda41ca873f043a 0x7400f8beb157e 0x18c00980030002) (w 0xd0445540138002 0x15d42de80b1001e 0xa0436886f30946 0x199c4d981970c56)) (q (w 0xa4c13e86850dee 0x134427784fd0522 0x228a00ec21f0f4e 0xa440f8401f852e) (w 0x87c27787a70cce 0x1fc43cd801c8043 0x141c26182bf0002 0x43fc87fd0006))))) (q (q (q (q (w 0x111c00f401d8026 0x1fa418787170ffe 0x43fe801305a6 0x1fbc0098003057e) (w 0xa9a00ec01d0002 0x1fe422383690552 0x130c01082830c86 0x4c16987f10f36)) (q (w 0x7e00180010ffa 0x140db88d51291 0x190c22383691276 0x43fe82d30506) (w 0x1fbc5f58013003e 0x4e00e80030002 0xe441098c830549 0xa543d387f90b16))) (q (q (w 0x43f480b90efe 0x403180130006 0xe3c00484728027 0xb540a9401d805e) (w 0x4c1bc805d0006 0xd44158845e803f 0x162c053877e8047 0x43fc8339043e)) (q (w 0x1fe2013c01b0006 0x1ffa00fc001003e 0xa600087f90166 0x7e0138003003e) (w 0x1fe4059809d0ffd 0x9c00980030002 0x4a00fc01f0956 0x82013c01f16ce)))) (q (q (q (w 0x1e6c3f887f917d6 0x9c00f84c30002 0xbc02f401f8006 0xd44004802308be) (w 0x8600087e90026 0x1dfa011c5af1581 0x6429081470832 0x84c10e873f0086)) (q (w 0x6626888a90e36 0x6c1bc805b023d 0x843ff80ab0032 0x6e00080130006) (w 0xed404e8a910955 0x4c1a88009005e 0xbc64440098002 0x144a480e90b5e))) (q (q (w 0x343bf40058046 0x7442f844708a2 0x243ff80050032 0xd4400087ef0036) (w 0x16009801f0006 0x2e410f858b0efd 0x3ca004c0010ff2 0x23bc14a8589029e)) (q (w 0xc000802f0efe 0x4c1a8821b0072 0x4c14c801f000a 0x1d7a001c00100c6) (w 0xaac208873f093a 0x1ff413084d105b6 0x1600180010ff2 0x74422382b7054d)))))))) (q (q (q (q (q (q (w 0xd5c00380110fee 0xc00087f9005e 0x1600087ef000a 0x16bc10f8a53001d) (w 0xd5c00b87fd005e 0x43fc8003000a 0xa4c1bd81e4801b 0xff41ff8255035a)) (q (w 0xb6c3d3800f09a2 0xd5c10f800d008a 0x43cd87f10ff2 0x1fba002c003000a) (w 0x16002800d8002 0x10343ff400f81d2 0x1ff43f8879b04ea 0xd5c00a87f70bea))) (q (q (w 0x1400180010fd6 0x2552008c00f008a 0xd5c3218029012a 0x1400180010fd6) (w 0x43fc800f0022 0x110c3ff4005801a 0x111c14a848d13f2 0x1dfc27086f70e36)) (q (w 0x1fd43fe84d1063a 0x1fa43fc80b9005e 0x3600180050002 0x1ffa007c41b0189) (w 0x1c6c223845b00ea 0x106c2d784d1001e 0x1400680030002 0x2d1c47083b8801f)))) (q (q (q (w 0xbc3f5800705d6 0x143c45a80030002 0x1fd4006800f008a 0x116c052400d8002) (w 0xc643fb8295088e 0x1fa405c80150efe 0x1fe400680050002 0x340db83130002)) (q (w 0xb1a006c0050012 0x1fc03d80bd090e 0x8ac39f844109ba 0x1dfc14a85890426) (w 0x1400087f90172 0x24002400d801a 0x1600087e9001a 0x12004c00100c5))) (q (q (w 0x2c52002c00100c6 0x9e414b89f90a32 0x18ac299400d9152 0x22a410a8300801f) (w 0x1400083988023 0x140fc8bae8027 0x1144dd83f4802b 0x1c1bb85f512fa)) (q (w 0x1fac3fe802f0e7e 0x5400180010fde 0x26e413c8322802b 0x144419d80a70efe) (w 0x23843fb8beb13e6 0x11ec00687ff16ea 0x143c361871b0dd6 0x1fbc3f587fd09a2))))) (q (q (q (q (w 0x14000879b0fe2 0x5e00a80030912 0x11200cc0df060d 0x343ff85db0706) (w 0x1c6c35d890708f6 0x5400187eb09a2 0x1ff43cd87f10fde 0x645d7400d8002)) (q (w 0x5c000802f001a 0x560158004801b 0x360008063001a 0x5140c08b210251) (w 0x114c1248664802f 0x6ec5a084bd08aa 0x72c26b88e10fee 0x38c4a48903008e))) (q (q (w 0x12c4207804510c6 0x1ac1e080170ebe 0x1cfc1bb864303a2 0x1e6c08584eb01d6) (w 0xbc00187eb0fe2 0x134436187f5000e 0x143c37586ab0002 0x660a28424802f)) (q (w 0xddc2588abb0089 0x1d7c1d381470e7e 0x134436180170032 0x1fbc3f5802f000e) (w 0x2400980030002 0x5e00680050072 0xfdc03683771559 0x1bec03280df0e7e)))) (q (q (q (w 0xc3f587ef008a 0x65409440198002 0x1cfc00084eb028a 0xe43f7801908f2) (w 0x1aac3fa802f000a 0xc3f5800d0a1e 0x162200dc0170002 0x5a4288833b0646)) (q (w 0x23843fb8beb13e6 0x9dc00887ff16ea 0x1bac00d875f04f6 0x1224268850f0d86) (w 0x1e6c00485b90a96 0x3401c87ef0fe2 0x400187eb000a 0x140068b7b002e))) (q (q (w 0x6200dc001005e 0x66000802f0582 0x2dec170853716f1 0xa4c3ff844708f2) (w 0x199c3558255051e 0x143c2c488a903a2 0x8741bb801909de 0x1fbc00487a10e7e)) (q (w 0xbc002800d0072 0x5c00080030fd6 0x29c3ff40198036 0x134413d86c30022) (w 0x1fbc3f580190ebe 0xc000879b0fe2 0x3400280390012 0xb9c0f94009802e)))))) (q (q (q (q (w 0x13142888075004a 0x1fdc3ff84c70ae6 0x3e45a3897111c2 0x137c23e81bb0b2a) (w 0x26cc2e785d30b06 0x84c38d88b50dd6 0x1624268850f09fa 0x1dfc00982950fea)) (q (w 0x18c3f5802f000e 0xc000879b0fe2 0x136a003c009001a 0xbd420c83ff07fa) (w 0x141c5ba87ff0c1e 0xc3f580050a96 0x854268871b0d86 0x403182950b12))) (q (q (w 0x14344da84c48023 0x4447087f717d6 0x122400286fb05d6 0x1bac45a87f50fd6) (w 0xa542c482130a1e 0x4600080630006 0xa8427d81ef0ffd 0xbc00280110ba6)) (q (w 0x18c00680090efe 0x1fba008c001000e 0x87439f801107d6 0xbc3bf82950b12) (w 0x24002800100c6 0x160068013000e 0xaf2003c0010016 0x1144aa87ff05d6)))) (q (q (w 0x1fac00280e9014e 0x2600087ef0006 0x86410a8279001d 0x190c1b789b90916) (w 0x1fc43cd80e912aa 0x1fbc00380030fd6 0x4004877f0ffa 0x43fa8015000a)) (q (w 0xc00285be8007 0x1414c800100c6 0xc00087e88007 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h28 h29 h32 h55 h59 h61 h79 h91 h95 h96 h101 h105 h109 h119 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have good : Claims4 f s2400130 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4079,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1155 u31 31) u55 55),Z2229,(R Z3229 u128 128)⟩,⟨⟨(R u79 Z335 79),Z4159,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u29 Z1452 29),Z2450,Z3596⟩,⟨(R u109 (R u79 Z648 79) 109),Z1791,Z2696,Z3832⟩,⟨(R u82 Z914 82),Z2029,(R Z2964 u105 105),Z3948⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4099,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1192,Z2258,Z3318⟩,⟨Z395,(R u29 Z1510 29),Z2499,Z3651⟩,⟨(R u79 Z755 79),(R u98 Z1828 98),Z2753,Z3876⟩,⟨(R Z967 u91 91),Z2056,Z3004,Z3992⟩⟩,⟨⟨⟨Z176,Z4118,Z176,Z176⟩,(R u29 Z1236 29),(R (R u109 (R Z2326 u101 101) 109) u111 111),Z3392⟩,⟨Z459,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),Z3756⟩,⟨(R u32 Z796 32),(R u34 Z1917 34),Z2794,Z3905⟩,⟨(R u29 Z1037 29),(R u34 Z2128 34),(R Z3092 u59 59),Z4012⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4143,(R Z294 u66 66),(R Z294 u66 66)⟩,(R Z1337 u92 92),(R u109 Z2362 109),Z3539⟩,⟨Z547,(R u98 (R Z1745 u66 66) 98),Z2652,Z3799⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2006 u101 101) u111 111),Z2904,Z3926⟩,⟨(R u18 Z1094 18),Z2185,(R u127 (R u109 Z3164 109) 127),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4086,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1167,Z2235,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨⟨Z342,Z4163,Z342,Z342⟩,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2459,Z3616⟩,⟨(R u109 (R u79 Z659 79) 109),Z1795,Z2719,Z3847⟩,⟨Z924,Z2041,Z2969,Z3954⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4105,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1200 32),Z2265,Z3327⟩,⟨Z404,Z1545,Z2525,Z3670⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1839 98),Z2762,Z3880⟩,⟨(R u28 (R u18 Z981 18) 28),Z2060,Z3017,Z3996⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4122,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u29 Z1254 29),Z2341,Z3447⟩,⟨(R Z509 u66 66),(R u98 (R u65 Z1695 65) 98),(R (R Z2619 u55 55) u59 59),Z3762⟩,⟨(R u79 Z807 79),(R u98 Z1944 98),Z2805,Z3911⟩,⟨Z1052,(R u98 Z2157 98),Z3111,Z4016⟩⟩,⟨⟨⟨Z306,Z4147,Z306,Z306⟩,(R (R Z1367 u31 31) u59 59),Z2367,Z3546⟩,⟨Z595,Z1756,Z2664,Z3805⟩,⟨(R u82 (R u65 Z864 65) 82),Z2011,(R (R Z2910 u119 119) u128 128),Z3931⟩,⟨(R u82 Z1113 82),(R Z2195 u59 59),(R Z3200 u61 61),(R Z4037 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4091,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1181 u95 95) u119 119),Z2242,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u79 Z346 79),Z4167,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 (R u29 Z1501 29) 32),Z2474,Z3620⟩,⟨Z704,(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),Z3858⟩,⟨Z936,Z2045,Z2990,Z3958⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4109,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1212,Z2269,Z3335⟩,⟨(R u1 Z421 1),(R (R Z1550 u93 93) u96 96),Z2541,Z3703⟩,⟨Z777,(R Z1874 u45 45),Z2776,Z3884⟩,⟨(R u82 Z999 82),Z2067,(R u127 Z3055 127),Z4004⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4135,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1288,Z2345,Z3491⟩,⟨Z522,(R u98 Z1731 98),Z2636,Z3774⟩,⟨Z814,Z1958,Z2878,Z3915⟩,⟨Z1072,(R u98 Z2163 98),(R Z3121 u92 92),Z4022⟩⟩,⟨⟨⟨Z319,Z4151,Z319,Z319⟩,(R u32 (R u28 Z1401 28) 32),Z2371,Z3575⟩,⟨(R Z616 u92 92),Z1768,Z2678,Z3816⟩,⟨(R u82 Z901 82),Z2017,Z2921,Z3935⟩,⟨(R u82 Z1120 82),(R (R Z2217 u105 105) u111 111),Z3212,(R Z4042 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4095,Z88,Z88⟩,(R u32 Z1187 32),Z2254,(R u63 Z3272 63)⟩,⟨Z383,(R u29 Z1506 29),(R (R Z2484 u111 111) u128 128),Z3637⟩,⟨Z721,(R u34 Z1813 34),(R (R Z2749 u101 101) u119 119),Z3868⟩,⟨Z949,Z2052,Z2995,Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4113,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1227,(R u109 Z2312 109),Z3359⟩,⟨(R u65 Z434 65),(R u32 (R u28 Z1623 28) 32),(R u34 (R u18 Z2561 18) 34),Z3719⟩,⟨Z792,(R u34 Z1910 34),Z2782,Z3896⟩,⟨(R u82 Z1012 82),Z2117,Z3071,Z4008⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4139,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1306 18),(R u109 Z2357 109),Z3498⟩,⟨(R u79 Z539 79),(R u98 Z1737 98),(R Z2643 u119 119),Z3789⟩,⟨(R Z829 u96 96),(R Z1983 u55 55),(R Z2884 u55 55),Z3920⟩,⟨(R u18 Z1081 18),Z2174,(R u127 Z3152 127),Z4027⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4155,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 (R u28 Z1407 28) 32),(R u63 Z2388 63),Z3591⟩,⟨(R u29 Z626 29),Z1780,Z2682,Z3827⟩,⟨(R u82 Z907 82),Z2021,(R (R Z2938 u59 59) u61 61),Z3939⟩,⟨Z1132,(R (R Z2222 u105 105) u111 111),(R Z3224 u128 128),(R Z4046 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4080,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1156,Z2230,(R u63 Z3235 63)⟩,⟨⟨Z336,Z4160,Z336,Z336⟩,(R u29 Z1455 29),Z2453,Z3613⟩,⟨(R u109 Z651 109),Z1792,Z2697,Z3833⟩,⟨(R u82 (R Z916 u66 66) 82),Z2031,Z2965,Z3949⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4100,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1196 32),Z2259,Z3319⟩,⟨Z399,(R u32 Z1513 32),Z2511,Z3658⟩,⟨(R u79 Z761 79),(R u98 Z1836 98),Z2755,Z3877⟩,⟨(R u18 Z971 18),Z2057,Z3013,Z3993⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4119,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u29 Z1242 29),(R u109 (R (R Z2327 u101 101) u105 105) 109),Z3422⟩,⟨Z486,(R u34 (R u1 Z1668 1) 34),Z2594,Z3758⟩,⟨(R u32 Z797 32),(R u34 Z1922 34),Z2795,Z3906⟩,⟨(R u29 Z1038 29),(R u34 Z2131 34),Z3099,Z4013⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4144,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u28 Z1343 28),(R u109 Z2363 109),Z3540⟩,⟨(R u79 Z551 79),Z1746,Z2653,Z3800⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2008 u101 101) u111 111) u119 119),(R (R Z2906 u119 119) u128 128),Z3927⟩,⟨(R u82 Z1103 82),Z2188,Z3177,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1177 u95 95) u119 119),Z2236,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z343 79),Z4164,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2460,Z3617⟩,⟨Z671,Z1796,(R (R Z2721 u55 55) u61 61),Z3848⟩,⟨Z926,Z2042,Z2971,Z3955⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4106,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1202 32),Z2266,Z3328⟩,⟨Z405,Z1546,Z2537,Z3684⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1841 98),Z2763,Z3881⟩,⟨(R u18 Z983 18),Z2061,(R u127 Z3045 127),Z3999⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4123,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1259,Z2342,Z3451⟩,⟨(R Z510 u66 66),(R u34 Z1719 34),(R (R Z2620 u55 55) u59 59),Z3763⟩,⟨(R u79 Z808 79),(R u98 Z1948 98),Z2859,Z3912⟩,⟨Z1065,(R u98 Z2158 98),(R Z3118 u128 128),(R Z4017 u91 91)⟩⟩,⟨⟨⟨Z307,Z4148,Z307,Z307⟩,(R u32 (R u28 Z1395 28) 32),Z2368,Z3553⟩,⟨Z598,Z1763,Z2665,Z3806⟩,⟨(R u82 (R u65 Z866 65) 82),Z2013,(R Z2911 u128 128),Z3932⟩,⟨(R u82 Z1114 82),(R Z2196 u59 59),(R Z3201 u61 61),(R Z4038 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4092,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,Z2250,(R u63 Z3269 63)⟩,⟨Z349,(R u32 (R u29 Z1502 29) 32),Z2476,Z3632⟩,⟨Z712,(R u34 Z1802 34),Z2735,Z3860⟩,⟨Z937,Z2046,Z2991,Z3959⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4110,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1215,Z2270,Z3339⟩,⟨(R u1 Z423 1),(R u32 (R u28 Z1617 28) 32),(R u34 (R u18 Z2551 18) 34),Z3704⟩,⟨(R u32 Z789 32),(R Z1877 u45 45),Z2778,Z3885⟩,⟨(R u82 Z1000 82),Z2080,(R u127 Z3056 127),Z4005⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4136,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u28 (R u18 Z1290 18) 28),Z2348,Z3493⟩,⟨Z528,(R u98 Z1732 98),Z2640,Z3784⟩,⟨Z816,Z1959,(R Z2880 u55 55),Z3916⟩,⟨(R Z1074 u93 93),(R Z2166 u105 105),(R (R Z3122 u92 92) u128 128),Z4023⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4152,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u28 Z1403 28),Z2374,Z3577⟩,⟨(R Z617 u92 92),Z1777,Z2679,Z3817⟩,⟨(R u82 Z902 82),Z2018,(R (R Z2933 u59 59) u61 61),Z3936⟩,⟨(R u82 Z1121 82),(R (R Z2218 u105 105) u111 111),Z3220,(R Z4043 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4096,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1188,Z2255,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z387,(R u29 Z1507 29),(R (R Z2485 u111 111) u128 128),Z3639⟩,⟨Z722,Z1824,(R (R Z2750 u101 101) u119 119),Z3873⟩,⟨Z950,Z2053,Z2997,(R Z3983 u91 91)⟩⟩,⟨⟨⟨Z139,Z4115,Z139,Z139⟩,(R Z1229 u96 96),(R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111),Z3382⟩,⟨(R u65 Z437 65),(R u32 (R Z1630 u31 31) 32),(R u98 (R u82 Z2577 82) 98),Z3721⟩,⟨(R u32 Z793 32),(R u34 Z1911 34),Z2783,Z3899⟩,⟨Z1023,(R u34 Z2119 34),Z3085,Z4009⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4140,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1323 82),(R u109 Z2358 109),Z3521⟩,⟨Z542,(R u98 Z1739 98),(R Z2645 u119 119),Z3791⟩,⟨Z830,(R Z1984 u55 55),Z2897,Z3921⟩,⟨(R u18 Z1083 18),Z2179,(R u127 (R u109 Z3153 109) 127),Z4028⟩⟩,⟨⟨⟨Z332,Z4156,Z332,Z332⟩,(R u32 (R u28 Z1411 28) 32),(R u63 Z2390 63),Z3593⟩,⟨(R (R Z640 u15 15) u45 45),Z1781,Z2690,Z3829⟩,⟨(R u82 Z909 82),Z2025,(R Z2959 u105 105),Z3942⟩,⟨(R (R Z1151 u31 31) u55 55),Z2223,(R Z3225 u128 128),(R Z4047 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4081,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1158,Z2231,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u79 Z340 79),Z4161,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u29 Z1464 29),Z2456,Z3614⟩,⟨(R u109 Z653 109),Z1793,Z2699,Z3835⟩,⟨Z917,Z2039,Z2966,Z3950⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1197 32),Z2261,Z3321⟩,⟨Z400,(R u32 Z1515 32),Z2512,Z3661⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1837 98),Z2756,Z3878⟩,⟨(R u28 (R u18 Z972 18) 28),Z2058,Z3015,Z3994⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4120,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u29 Z1247 29),(R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111),Z3441⟩,⟨Z497,(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3759⟩,⟨(R u79 Z804 79),(R u98 Z1942 98),Z2802,Z3907⟩,⟨(R u29 Z1043 29),(R u34 Z2134 34),Z3100,Z4014⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4145,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u28 Z1344 28),(R u109 Z2364 109),Z3542⟩,⟨(R u79 Z556 79),Z1751,Z2655,Z3801⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2009 u111 111) u119 119),(R (R Z2907 u119 119) u128 128),Z3928⟩,⟨(R u82 Z1107 82),(R Z2191 u59 59),(R Z3198 u61 61),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4089,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1179 u95 95) u119 119),Z2240,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z344 79),Z4165,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2461,Z3618⟩,⟨Z694,Z1799,(R (R Z2722 u55 55) u61 61),Z3849⟩,⟨Z934,Z2043,Z2972,Z3956⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4107,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1205,Z2267,Z3331⟩,⟨Z406,(R (R Z1547 u93 93) u96 96),Z2538,Z3686⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1855,Z2767,Z3882⟩,⟨(R u28 (R u18 Z985 18) 28),Z2062,(R u127 Z3049 127),Z4000⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4133,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1282 u91 91) u93 93),Z2343,Z3488⟩,⟨Z512,(R u34 (R Z1729 u2 2) 34),Z2630,Z3765⟩,⟨(R u79 Z810 79),(R u98 Z1949 98),Z2872,Z3913⟩,⟨(R Z1070 u93 93),(R u98 Z2160 98),(R (R Z3119 u92 92) u128 128),Z4020⟩⟩,⟨⟨⟨Z310,Z4149,Z310,Z310⟩,(R u32 (R u28 Z1399 28) 32),Z2369,Z3572⟩,⟨(R Z614 u92 92),Z1765,Z2671,Z3809⟩,⟨(R u18 Z894 18),Z2014,Z2912,Z3933⟩,⟨(R u82 Z1115 82),Z2205,Z3208,(R Z4039 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4093,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1184 32),Z2252,(R u63 Z3270 63)⟩,⟨Z372,(R u32 (R u29 Z1503 29) 32),Z2479,Z3633⟩,⟨Z719,(R u34 Z1810 34),(R (R Z2747 u101 101) u119 119),Z3861⟩,⟨Z938,Z2047,Z2992,Z3960⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4111,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,Z2271,Z3341⟩,⟨(R u1 Z424 1),(R u32 (R u28 Z1618 28) 32),(R u34 (R u18 Z2557 18) 34),Z3706⟩,⟨Z790,Z1905,Z2779,Z3886⟩,⟨(R u82 Z1008 82),(R Z2086 u45 45),(R u127 Z3061 127),Z4006⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4137,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u28 (R u18 Z1299 18) 28),(R Z2354 u45 45),Z3495⟩,⟨Z532,(R u98 Z1735 98),(R Z2641 u119 119),Z3786⟩,⟨Z818,(R Z1979 u55 55),(R Z2881 u55 55),Z3917⟩,⟨(R Z1075 u93 93),Z2170,(R (R Z3123 u92 92) u128 128),Z4025⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4153,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u28 Z1404 28),Z2375,Z3579⟩,⟨Z618,Z1778,Z2680,Z3823⟩,⟨(R u82 Z903 82),Z2019,(R (R Z2934 u59 59) u61 61),Z3937⟩,⟨Z1129,(R (R Z2219 u105 105) u111 111),Z3221,(R Z4044 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4097,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1190 32),Z2256,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z388,(R u29 Z1508 29),(R (R Z2486 u111 111) u128 128),Z3641⟩,⟨(R u79 Z751 79),(R u98 Z1826 98),(R Z2751 u101 101),Z3874⟩,⟨Z962,Z2054,Z2998,(R Z3984 u91 91)⟩⟩,⟨⟨⟨Z159,Z4116,Z159,Z159⟩,(R Z1234 u96 96),(R (R u109 (R (R Z2324 u101 101) u105 105) 109) u111 111),Z3384⟩,⟨(R u65 Z443 65),Z1659,(R u98 (R u82 Z2583 82) 98),Z3722⟩,⟨(R u32 Z794 32),(R u34 Z1912 34),Z2787,Z3900⟩,⟨(R u29 Z1025 29),(R u34 Z2122 34),(R u28 Z3086 28),Z4010⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4141,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1331 82),(R u109 Z2359 109),Z3536⟩,⟨(R u79 Z543 79),(R u98 Z1740 98),(R Z2646 u119 119),Z3792⟩,⟨(R u18 (R u1 Z833 1) 18),Z1991,Z2898,Z3922⟩,⟨(R u18 Z1087 18),Z2181,(R u127 Z3161 127),Z4029⟩⟩,⟨⟨⟨Z333,Z4157,Z333,Z333⟩,(R u32 (R u28 Z1412 28) 32),(R u63 Z2399 63),Z3594⟩,⟨(R u79 Z645 79),Z1789,Z2691,Z3830⟩,⟨(R u82 Z910 82),Z2026,Z2960,Z3943⟩,⟨(R (R Z1153 u31 31) u55 55),Z2224,(R Z3226 u128 128),(R Z4048 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1161,Z2233,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z341 79),Z4162,(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2458,Z3615⟩,⟨(R u109 (R u79 Z657 79) 109),Z1794,Z2700,Z3837⟩,⟨Z922,Z2040,Z2968,Z3952⟩⟩,⟨⟨⟨Z113,Z4103,Z113,Z113⟩,(R u32 Z1199 32),Z2262,Z3325⟩,⟨Z403,(R u32 Z1516 32),Z2513,Z3668⟩,⟨(R (R u79 Z772 79) u111 111),(R u98 Z1838 98),Z2757,Z3879⟩,⟨(R u18 Z974 18),Z2059,Z3016,Z3995⟩⟩,⟨⟨⟨Z194,Z4121,Z194,Z194⟩,(R u29 Z1248 29),Z2329,Z3445⟩,⟨Z498,(R u98 (R u65 Z1689 65) 98),(R (R Z2616 u55 55) u59 59),Z3760⟩,⟨(R u79 Z805 79),(R u98 Z1943 98),Z2804,Z3909⟩,⟨Z1046,(R u98 Z2154 98),Z3105,Z4015⟩⟩,⟨⟨⟨Z300,Z4146,Z300,Z300⟩,(R u28 Z1349 28),(R u109 Z2365 109),Z3543⟩,⟨(R Z562 u91 91),Z1752,Z2656,Z3803⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2010 u101 101) u111 111) u119 119),(R (R Z2909 u119 119) u128 128),Z3929⟩,⟨(R u82 Z1109 82),(R Z2193 u59 59),(R Z3199 u61 61),(R Z4036 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4090,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1180 u95 95) u119 119),Z2241,(R u63 Z3267 63)⟩,⟨⟨Z345,Z4166,Z345,Z345⟩,Z1500,Z2472,Z3619⟩,⟨Z699,(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z3854⟩,⟨Z935,Z2044,Z2989,Z3957⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4108,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1211,Z2268,Z3333⟩,⟨(R u1 Z417 1),(R (R Z1549 u93 93) u96 96),Z2539,Z3697⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1868,Z2768,Z3883⟩,⟨(R u82 Z997 82),Z2063,(R u127 Z3050 127),Z4002⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4134,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1287 u91 91) u93 93),Z2344,Z3489⟩,⟨Z521,(R u98 Z1730 98),Z2634,Z3773⟩,⟨(R u79 Z812 79),(R Z1955 u101 101),Z2875,Z3914⟩,⟨(R Z1071 u93 93),(R u98 Z2161 98),(R (R Z3120 u92 92) u128 128),Z4021⟩⟩,⟨⟨⟨Z316,Z4150,Z316,Z316⟩,(R u32 (R u28 Z1400 28) 32),Z2370,Z3574⟩,⟨(R Z615 u92 92),Z1766,Z2673,Z3813⟩,⟨(R u18 (R Z900 u2 2) 18),Z2016,Z2920,Z3934⟩,⟨(R u82 Z1119 82),Z2216,Z3210,(R Z4041 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4094,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1185,Z2253,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z376,(R u32 (R u29 Z1504 29) 32),(R (R Z2482 u111 111) u128 128),Z3635⟩,⟨Z720,(R u34 Z1811 34),(R Z2748 u119 119),Z3866⟩,⟨Z941,Z2051,Z2994,Z3981⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4112,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1224,Z2273,Z3349⟩,⟨(R u1 Z426 1),(R u32 Z1620 32),(R u34 (R u18 Z2560 18) 34),Z3716⟩,⟨(R u32 Z791 32),(R u34 Z1906 34),Z2781,Z3895⟩,⟨(R u82 Z1009 82),(R Z2089 u45 45),(R Z3068 u91 91),Z4007⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4138,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u28 (R u18 Z1303 18) 28),(R u109 Z2356 109),Z3496⟩,⟨(R Z534 u15 15),(R u98 Z1736 98),(R Z2642 u119 119),Z3787⟩,⟨Z821,(R Z1982 u55 55),(R Z2883 u55 55),Z3918⟩,⟨(R u18 Z1077 18),Z2172,(R u127 Z3151 127),Z4026⟩⟩,⟨⟨⟨Z330,Z4154,Z330,Z330⟩,(R u32 (R u28 Z1406 28) 32),Z2381,Z3589⟩,⟨(R u29 Z624 29),Z1779,Z2681,Z3826⟩,⟨(R u82 Z906 82),Z2020,(R (R Z2935 u59 59) u61 61),Z3938⟩,⟨Z1130,(R Z2221 u111 111),Z3222,(R Z4045 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4098,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1191 32),Z2257,Z3317⟩,⟨Z393,(R u29 Z1509 29),Z2488,Z3644⟩,⟨(R u79 Z752 79),(R u98 Z1827 98),(R (R Z2752 u101 101) u119 119),Z3875⟩,⟨(R Z964 u91 91),Z2055,Z3003,Z3990⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4117,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1235,(R (R u109 (R Z2325 u105 105) 109) u111 111),Z3388⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),Z3745⟩,⟨Z795,(R u34 Z1916 34),Z2793,(R Z3901 u91 91)⟩,⟨(R u29 Z1032 29),(R u34 Z2125 34),(R u28 Z3091 28),Z4011⟩⟩,⟨⟨⟨(R Z244 u101 101),Z4142,(R Z244 u101 101),(R Z244 u101 101)⟩,(R u82 Z1332 82),(R u109 Z2361 109),Z3538⟩,⟨(R u79 Z545 79),(R u98 Z1742 98),Z2647,Z3794⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2005 u101 101) u111 111) u119 119),Z2901,(R Z3923 u91 91)⟩,⟨(R u18 Z1089 18),Z2183,(R u127 (R u109 Z3162 109) 127),Z4030⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4158,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 (R u28 Z1413 28) 32),Z2435,Z3595⟩,⟨(R u79 Z646 79),Z1790,Z2693,Z3831⟩,⟨(R u82 Z912 82),Z2028,(R Z2961 u105 105),(R Z3944 u91 91)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2228,(R Z3227 u128 128),(R Z4049 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
