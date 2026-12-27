import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 123157516910646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218744414351) (lf 133605361344659) (lf 16577650871)) (node (node (lf 9731956873) (lf 138552827412566) (lf 9731956873) (lf 9731956873)) (lf 828762948696850582) (lf 51133398278171) (lf 3309863)) (node (lf 972861642219094152) (lf 139100906021045) (lf 860261) (lf 3342697)) (node (lf 368681) (lf 50033081294923) (lf 139104396091597) (lf 10940022812))) (node (node (node (lf 13356032135) (lf 126456320278586) (lf 13356032135) (lf 13356032135)) (lf 16174620817) (lf 16443416725) (lf 16980599019)) (node (node (lf 14161207443) (lf 138553498501216) (lf 14161207443) (lf 14161207443)) (lf 101717107974297) (lf 68725718605909) (lf 3506491)) (node (lf 120409073885339) (lf 1581121) (lf 128108608413863) (lf 3449251)) (node (lf 127005338443943) (lf 14027432139) (lf 16175177961) (lf 138548935098396))) (node (node (node (lf 5033385995) (lf 136352327729216) (lf 5033385995) (lf 5033385995)) (lf 133603213631667) (lf 1777753) (lf 139105067245789)) (node (node (lf 47830433718291) (lf 136355146301546) (lf 47830433718291) (lf 47830433718291)) (lf 9150449853405433594008) (lf 139103053766813) (lf 3342663)) (node (lf 121508719730837) (lf 1876169) (lf 136904835915945) (lf 100065222246416)) (node (lf 1515689) (lf 53331750412361) (lf 9076897096180008894642) (lf 1876131))) (node (node (node (lf 918828891648401546) (lf 1876046) (lf 918828891648401546) (lf 918828891648401546)) (lf 16443187381) (lf 136904298930391) (lf 3514795)) (node (lf 118209782145171) (lf 1126003273486450842) (lf 1585320401323098144) (lf 3539291)) (node (lf 53328528777241) (lf 4899528713) (lf 130307900137643) (lf 11678187544)) (node (lf 8633913990596238000266) (lf 1728595) (lf 136905641074869) (lf 14631157850)))) (node (node (node (node (lf 1204363) (lf 128655075131446) (lf 1204363) (lf 1204363)) (lf 16174669997) (lf 1089990970819895442) (lf 1693419988130267192)) (node (node (lf 14026940553) (lf 128657491050586) (lf 14026940553) (lf 14026940553)) (lf 1107986125593821334) (lf 1558295504352788506) (lf 3326251)) (node (lf 1269787) (lf 139101174472885) (lf 1908965) (lf 3342701)) (node (lf 1482915) (lf 129207314784459) (lf 9298226494919463764140) (lf 105563585773596))) (node (node (node (lf 40133852274697) (lf 136351925076026) (lf 40133852274697) (lf 40133852274697)) (lf 1466419) (lf 1540279456911474710) (lf 16846315739)) (node (node (lf 7748434236364146507923) (lf 15705350250) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136902151184567) (lf 68725987057741) (lf 3408193)) (node (lf 14698111115) (lf 175926223011872) (lf 1108013067185963174) (lf 3219847)) (node (lf 127005875364007) (lf 15906513101) (lf 1990771) (lf 12215148598))) (node (node (node (lf 10403045515) (lf 14630469699) (lf 10403045515) (lf 10403045515)) (lf 8929061901273753084066) (lf 66526426882121) (lf 1139548161054572732)) (node (node (lf 47832446984199) (lf 138554572243056) (lf 47832446984199) (lf 47832446984199)) (lf 1531963) (lf 123709890863261) (lf 3359055)) (node (lf 990895282651873420) (lf 125358554317000) (lf 9150634525732254580904) (lf 117657408552976)) (node (lf 15637881001) (lf 62127843434513) (lf 68727597867123) (lf 15704809578))) (node (node (node (lf 43431850270727) (lf 16241279054) (lf 43431850270727) (lf 43431850270727)) (lf 1499191) (lf 136903762043033) (lf 3195157)) (node (lf 118209782145159) (lf 35738222026781) (lf 123709823844560) (lf 3408225)) (node (lf 35736342700049) (lf 7047028745) (lf 1126029664987136170) (lf 10201096216)) (node (lf 7315234829) (lf 63228026216531) (lf 9150688575524852891828) (lf 15436464230)))) (node (node (node (node (lf 2617434119) (lf 138550679928886) (lf 2617434119) (lf 2617434119)) (lf 12953444497) (lf 14564368595) (lf 136905641238745)) (node (node (lf 5570224147) (lf 138553095848026) (lf 5570224147) (lf 5570224147)) (lf 35737953558569) (lf 1126020867820241098) (lf 3359031)) (node (lf 10537361555) (lf 139100905971869) (lf 7047274595) (lf 3424627)) (node (lf 1482925) (lf 128656552321162) (lf 925775) (lf 119857237147676))) (node (node (node (lf 110511187435657) (lf 117660629778496) (lf 110511187435657) (lf 110511187435657)) (lf 63225610002451) (lf 119311441748119) (lf 16846119099)) (node (node (lf 86321931657363) (lf 16913309820) (lf 86321931657363) (lf 86321931657363)) (lf 106115288703129) (lf 68725718491165) (lf 3547567)) (node (lf 8043618171440365453450) (lf 581699) (lf 1908841) (lf 3441021)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 1666395641519685682) (lf 1335363))) (node (node (node (lf 13624369291) (lf 16107044931) (lf 13624369291) (lf 13624369291)) (lf 4094074931) (lf 66526963769417) (lf 2048246)) (node (lf 10268893319) (lf 1414162721943142426) (lf 9298167940976811344076) (lf 3408215)) (node (lf 10335993998) (lf 47834057990151) (lf 7315742795) (lf 126453501706256)) (node (lf 129204361732267) (lf 123709085556881) (lf 68727597867093) (lf 16644333688))) (node (node (node (lf 11745239183) (lf 123159664394326) (lf 11745239183) (lf 11745239183)) (lf 1396146674501828630) (lf 136904298930377) (lf 3522841)) (node (lf 48932092911641) (lf 68723570860061) (lf 123709823844560) (lf 3539297)) (node (lf 319523) (lf 15638012103) (lf 1941613) (lf 123155503644696)) (node (lf 1548461) (lf 102158438020455122562727954) (lf 16712130791) (lf 16644423800)))) (node (node (node (node (lf 11208351879) (lf 117660227125306) (lf 11208351879) (lf 11208351879)) (lf 16174817453) (lf 16443449557) (lf 1121531563521802424)) (node (node (lf 10134659219) (lf 128657893703776) (lf 10134659219) (lf 10134659219)) (lf 66524816023593) (lf 1126020317460381850) (lf 3522871)) (node (lf 102814874558611) (lf 9298023808194401697948) (lf 6913024039) (lf 3252619)) (node (lf 1368103) (lf 6241787981) (lf 1974385) (lf 128653330300956))) (node (node (node (lf 1812045835) (lf 126456722931776) (lf 1812045835) (lf 1812045835)) (lf 133602945179827) (lf 972895731106496662) (lf 1711436585663037532)) (node (node (lf 954862087250813074) (lf 136354877866086) (lf 954862087250813074) (lf 954862087250813074)) (lf 136902151184537) (lf 139103322218715) (lf 3293509)) (node (lf 103914386186389) (lf 630857) (lf 136905372803303) (lf 83572547584016)) (node (lf 10920940896786378440712) (lf 5302214671) (lf 138005018468531) (lf 14362632278))) (node (node (node (lf 42333143965709) (lf 14362001486) (lf 42333143965709) (lf 42333143965709)) (lf 12685058227) (lf 123709622509781) (lf 3293443)) (node (lf 118207768879239) (lf 138001394393243) (lf 9298154428528259072156) (lf 3359067)) (node (lf 1228942) (lf 127008023044231) (lf 7181459499) (lf 136349106503696)) (node (lf 129204361715851) (lf 132505178546321) (lf 136905641320629) (lf 12886327360))) (node (node (node (lf 1187857) (lf 128657222615126) (lf 1187857) (lf 1187857)) (lf 101717107957911) (lf 9150593986187843240136) (lf 3227941)) (node (lf 84628054252200188107210760) (lf 106115557187757) (lf 1053968771944571042) (lf 3178857)) (node (lf 1368227) (lf 14027399305) (lf 132507057873101) (lf 131951596797976)) (node (lf 15906349229) (lf 120410819158163) (lf 16577880279) (lf 12214362166))))) (node (node (node (node (node (lf 1138823) (lf 12214640694) (lf 1138823) (lf 1138823)) (lf 96218677297294) (lf 1089990970954121427) (lf 9150697582724241866934)) (node (node (lf 114908697059465) (lf 123159932829786) (lf 114908697059465) (lf 114908697059465)) (lf 1107986675685277862) (lf 1558296054712647754) (lf 3424553)) (node (lf 972878684850667668) (lf 139100906021037) (lf 893029) (lf 3178861)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 139104396091565) (lf 11678220316))) (node (node (node (lf 13745036271623) (lf 128655343566906) (lf 13745036271623) (lf 13745036271623)) (lf 16174817425) (lf 1761367) (lf 16980599003)) (node (node (lf 12013756563) (lf 15435874405) (lf 12013756563) (lf 12013756563)) (lf 136901614297269) (lf 68725718605901) (lf 3522875)) (node (lf 12550627475) (lf 35738222010401) (lf 135805190037671) (lf 3506553)) (node (lf 100616656707719) (lf 14832738507) (lf 16175177937) (lf 1425443))) (node (node (node (lf 5033517067) (lf 138551351017536) (lf 5033517067) (lf 5033517067)) (lf 133602945163411) (lf 66526426882133) (lf 139104664395965)) (node (node (lf 30238247673863) (lf 138554169589866) (lf 30238247673863) (lf 30238247673863)) (lf 9150418326558640242840) (lf 139103322218709) (lf 3424585)) (node (lf 846763051944411276) (lf 1745101) (lf 136905372803273) (lf 102264245534736)) (node (lf 1384585) (lf 44535523123217) (lf 9224471048769685307570) (lf 15435874339))) (node (node (node (lf 918828892453707914) (lf 15435874382) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685058197) (lf 123709622509721) (lf 3547567)) (node (lf 12282159239) (lf 1126003273486385306) (lf 1585320401323032608) (lf 3244381)) (node (lf 35736342732817) (lf 5973352521) (lf 138004481728683) (lf 100065759117336)) (node (lf 3020251149) (lf 50033618231379) (lf 139104664330421) (lf 15033811040)))) (node (node (node (node (lf 1335435) (lf 131953610063926) (lf 1335435) (lf 1335435)) (lf 12953444521) (lf 1744981) (lf 1693419988130136120)) (node (node (lf 936828446616682632) (lf 131956025983066) (lf 936828446616682632) (lf 936828446616682632)) (lf 1515577) (lf 121510733439179) (lf 3162419)) (node (lf 50031738724379) (lf 106115557073053) (lf 1941733) (lf 3285391)) (node (lf 1417385) (lf 120410282221707) (lf 9298240007367613317292) (lf 10469531676))) (node (node (node (lf 40134926016521) (lf 138550948364346) (lf 40134926016521) (lf 40134926016521)) (lf 32439284441139) (lf 1540279456911376406) (lf 16846315707)) (node (node (lf 1220629) (lf 16108003440) (lf 1220629) (lf 1220629)) (lf 101717107875993) (lf 53332555702301) (lf 3440961)) (node (lf 14698373275) (lf 175926222979104) (lf 1044962122311188646) (lf 3375485)) (node (lf 127005338427527) (lf 14027432077) (lf 64329148424243) (lf 12483584058))) (node (node (node (lf 11476787339) (lf 15033172035) (lf 11476787339) (lf 11476787339)) (lf 8929043885775664726162) (lf 66526426882073) (lf 1139548160517701820)) (node (node (lf 10268893331) (lf 136355683172466) (lf 10268893331) (lf 10268893331)) (lf 1414163272303001642) (lf 139103322218653) (lf 3440975)) (node (lf 8117414155484147122316) (lf 1630279) (lf 9150666052578913616040) (lf 119856431841296)) (node (lf 1400875) (lf 53331750363153) (lf 66528306159701) (lf 16107044899))) (node (node (node (lf 9731956875) (lf 16643981390) (lf 9731956875) (lf 9731956875)) (lf 31339772796951) (lf 136904298930389) (lf 3227925)) (node (lf 7896026202252887867526) (lf 68723839311931) (lf 15101296856) (lf 3440993)) (node (lf 53328528744465) (lf 99135754527527676485877768) (lf 1062978719843958954) (lf 10201186328)) (node (lf 1417387) (lf 63227757748243) (lf 9298262528114529304756) (lf 15704899690)))) (node (node (node (node (lf 4764917767) (lf 105565599039546) (lf 4764917767) (lf 4764917767)) (lf 16174817455) (lf 14832804051) (lf 136905641107641)) (node (node (lf 3422773267) (lf 15033213024) (lf 3422773267) (lf 3422773267)) (lf 35737953558553) (lf 990912328639266970) (lf 3408183)) (node (lf 10537361547) (lf 139100905906333) (lf 57731273482279) (lf 3506547)) (node (lf 1876141) (lf 1679437) (lf 876647) (lf 123155772080156))) (node (node (node (lf 110512261243017) (lf 119859653066816) (lf 110512261243017) (lf 110512261243017)) (lf 92484965266054652776169490) (lf 135804250415303) (lf 9298289549712696230074)) (node (node (lf 99516339626131) (lf 128658296356966) (lf 99516339626131) (lf 99516339626131)) (lf 136902151184565) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 1286173) (lf 614467) (lf 66527500754985) (lf 3506557)) (node (lf 8486322021408760414342) (lf 5436465227) (lf 1666395090623021106) (lf 639011))) (node (node (node (lf 13624500363) (lf 16241279043) (lf 13624500363) (lf 13624500363)) (lf 4094107701) (lf 53332287234073) (lf 3162371)) (node (lf 12282175639) (lf 103916399648939) (lf 8265136760400524181660) (lf 3424599)) (node (lf 10335993998) (lf 98531217785703672605851654) (lf 7315742763) (lf 128652524994576)) (node (lf 102815948431499) (lf 132505178579089) (lf 68727597867061) (lf 16912769148))) (node (node (node (lf 11745222795) (lf 14362124374) (lf 11745222795) (lf 11745222795)) (lf 1396146674501730326) (lf 123709622395033) (lf 3391773)) (node (lf 84628054144109948558278664) (lf 35738221912093) (lf 1859683) (lf 3162467)) (node (lf 352291) (lf 13490512009) (lf 68727060930667) (lf 15369175064)) (node (lf 1417357) (lf 120410953392339) (lf 16712130775) (lf 16912859260)))) (node (node (node (node (lf 13355835527) (lf 119859250413626) (lf 13355835527) (lf 13355835527)) (lf 16174653585) (lf 14564368533) (lf 1121531562716496056)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (lf 66524816023577) (lf 1810525) (lf 3359035)) (node (lf 120407060603027) (lf 9298023808194401632412) (lf 135805324288227) (lf 3375481)) (node (lf 56628540153895) (lf 7315529805) (lf 7584194665) (lf 131951865233436))) (node (node (node (lf 2885787659) (lf 128655746220096) (lf 2885787659) (lf 2885787659)) (lf 102816485367955) (lf 1108004270019068054) (lf 1711436585663037500)) (node (node (lf 954862087519248530) (lf 138553901154406) (lf 954862087519248530) (lf 954862087519248530)) (lf 136901614182553) (lf 123709890977949) (lf 3342661)) (node (lf 121506572230805) (lf 11953940565911115726914) (lf 132506789404873) (lf 85771570872336)) (node (lf 1384615) (lf 12322785372643846045710) (lf 9224480056519836844242) (lf 14631067738))) (node (node (node (lf 86321394720907) (lf 14630469710) (lf 86321394720907) (lf 86321394720907)) (lf 16443154611) (lf 136903762043093) (lf 3326211)) (node (lf 118209782161559) (lf 138001260044443) (lf 1843297) (lf 3391835)) (node (lf 10335993998) (lf 117661167575174) (lf 138004616012003) (lf 138548129792016)) (node (lf 129205167022219) (lf 132506252353681) (lf 139104664576213) (lf 1425475))) (node (node (node (lf 10035389081661512728588) (lf 131955757547606) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 135802102669491) (lf 9150562459341049888920) (lf 3309861)) (node (lf 119307280507029) (lf 106115557187741) (lf 1089997568963535010) (lf 3211625)) (node (lf 1400995) (lf 15638143177) (lf 132507057873069) (lf 133051108442136)) (node (lf 11745452199) (lf 133605361377491) (lf 16577880247) (lf 12214452278))))) (node (node (node (node (node (lf 1204359) (lf 15369420854) (lf 1204359) (lf 1204359)) (lf 12953444525) (lf 981902380739747986) (lf 2039929)) (node (node (lf 14026940559) (lf 15369715802) (lf 14026940559) (lf 14026940559)) (lf 1107986675685277846) (lf 1558296054712647706) (lf 3244331)) (node (lf 972878684850667656) (lf 139100906021021) (lf 958565) (lf 3244397)) (node (lf 1384611) (lf 50033081278475) (lf 139104127393965) (lf 100066027552796))) (node (node (node (lf 22541129293831) (lf 131953878499386) (lf 22541129293831) (lf 22541129293831)) (lf 864786797510852752) (lf 48934106587159) (lf 16980598971)) (node (node (lf 14161240211) (lf 15436914790) (lf 14161240211) (lf 14161240211)) (lf 106115288719529) (lf 68725718605853) (lf 3350935)) (node (lf 14698111123) (lf 175926223011896) (lf 127008828350631) (lf 3539321)) (node (lf 127005875314855) (lf 15906480331) (lf 16175145169) (lf 1425571))) (node (node (node (lf 9597722763) (lf 639043) (lf 9597722763) (lf 9597722763)) (lf 133603213598867) (lf 66526963769431) (lf 1139548161054703836)) (node (node (lf 47832447000599) (lf 133057014022256) (lf 47832447000599) (lf 47832447000599)) (lf 9150449853405433495704) (lf 123709890928797) (lf 3162443)) (node (lf 990878240020267148) (lf 1876173) (lf 136905372803241) (lf 105562780467216)) (node (lf 1908905) (lf 62128917192783) (lf 9224480055968940048562) (lf 15436374118))) (node (node (node (lf 1171471) (lf 15704342606) (lf 1171471) (lf 1171471)) (lf 16443220149) (lf 136903762043081) (lf 3383707)) (node (lf 14429642887) (lf 1126002723126591642) (lf 1585320401054597152) (lf 3318163)) (node (lf 53328528777233) (lf 7047094345) (lf 129207851638955) (lf 102264782405656)) (node (lf 7315234859) (lf 63227757764691) (lf 9298276040563618513108) (lf 1425509)))) (node (node (node (node (lf 1335443) (lf 133053121708086) (lf 1335443) (lf 1335443)) (lf 11745435793) (lf 6241820755) (lf 1693419987324829752)) (node (node (lf 1812127763) (lf 133055537627226) (lf 1812127763) (lf 1812127763)) (lf 35737953558581) (lf 121510733439131) (lf 3309875)) (node (lf 50031738707987) (lf 139101174472877) (lf 2007269) (lf 3359091)) (node (lf 1482921) (lf 129207314768011) (lf 925803) (lf 10469621788))) (node (node (node (lf 40134926082057) (lf 12885450816) (lf 40134926082057) (lf 40134926082057)) (lf 32439284424723) (lf 1540278906820018198) (lf 16846250203)) (node (node (lf 29139004497941) (lf 16242221170) (lf 29139004497941) (lf 29139004497941)) (lf 136901614297257) (lf 68725987057693) (lf 3506497)) (node (lf 120409073868947) (lf 12953559225) (lf 1108013067185733798) (lf 3391869)) (node (lf 127005875298439) (lf 15906611405) (lf 1666395641519816786) (lf 12885426211))) (node (node (node (lf 13624270987) (lf 15435874371) (lf 13624270987) (lf 13624270987)) (lf 8929061900174174208146) (lf 66526963769429) (lf 1139544861982818492)) (node (node (lf 100615582834835) (lf 138554706460786) (lf 100615582834835) (lf 100615582834835)) (lf 1414163272303001626) (lf 139103053717661) (lf 3162451)) (node (lf 990895282651824268) (lf 47834058006599) (lf 1925227) (lf 123154966773776)) (node (lf 10994736873683535806474) (lf 62128917192721) (lf 68727329415253) (lf 16107462768))) (node (node (node (lf 96216999387275) (lf 16912449614) (lf 96216999387275) (lf 96216999387275)) (lf 11437233557518980268054) (lf 123709622493337) (lf 3277077)) (node (lf 1253401) (lf 33539064504349) (lf 15101296848) (lf 3490145)) (node (lf 53330676293657) (lf 14027399367) (lf 1126029664986939562) (lf 117657945423896)) (node (lf 12684992683) (lf 63228026183699) (lf 9298276040562678857908) (lf 16107552880)))) (node (node (node (node (lf 9597689991) (lf 12482797626) (lf 9597689991) (lf 9597689991)) (lf 16174669969) (lf 16443416787) (lf 1121531563521933528)) (node (node (lf 5570256915) (lf 15369764960) (lf 5570256915) (lf 5570256915)) (lf 66524816023607) (lf 1126020867820241050) (lf 3424567)) (node (lf 12550643867) (lf 7084401006900703232156) (lf 7047274567) (lf 3539315)) (node (lf 1876149) (lf 7315497035) (lf 876623) (lf 15369207836))) (node (node (node (lf 900812294115631238) (lf 123158187999296) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816619602099) (lf 119311441649815) (lf 2072701)) (node (node (lf 99516339658901) (lf 131956831289446) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280857) (lf 123709890978005) (lf 3195205)) (node (lf 85837127663781805736280084) (lf 680003) (lf 66527500509225) (lf 3539325)) (node (lf 7046766631) (lf 5436465223) (lf 135806129692883) (lf 1335374))) (node (node (node (lf 7453250302387237781643) (lf 16643981379) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 93091568025198314593337364) (lf 66526963769369) (lf 3227907)) (node (lf 14429659287) (lf 138001394393267) (lf 9298167940976811344028) (lf 3490135)) (node (lf 1261718) (lf 127008023060679) (lf 59930565173323) (lf 131951059927056)) (node (lf 102816082649227) (lf 132506252353737) (lf 112434528969722038816768052) (lf 12215238710))) (node (node (node (lf 11745222791) (lf 15369683030) (lf 11745222791) (lf 11745222791)) (lf 1396146124410372118) (lf 136904298930329) (lf 3490077)) (node (lf 84628054252200188107210772) (lf 68723839311901) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 417827) (lf 14564335817) (lf 110016382146554406048989228) (lf 126454038577176)) (node (lf 1941677) (lf 133605092925651) (lf 16712130743) (lf 102266795671606)))) (node (node (node (node (lf 11208417415) (lf 123157785346106) (lf 11208417415) (lf 11208417415)) (lf 12953395345) (lf 16443482325) (lf 1121530463204868280)) (node (node (lf 10403111059) (lf 133055940280416) (lf 10403111059) (lf 10403111059)) (lf 66524279021593) (lf 68725987057755) (lf 3391803)) (node (lf 102814874558603) (lf 9298010295745849426076) (lf 128108608643271) (lf 3408249)) (node (lf 10847144904496058220550) (lf 7315628109) (lf 7584194641) (lf 133051376877596))) (node (node (node (lf 5033271307) (lf 131954281152576) (lf 5033271307) (lf 5033271307)) (lf 133603213615283) (lf 1108004270018969750) (lf 1711436585662906428)) (node (node (lf 1237015) (lf 131957099724906) (lf 1237015) (lf 1237015)) (lf 7084382990303170461848) (lf 139103053766869) (lf 3162439)) (node (lf 121506572230797) (lf 1679561) (lf 132506789404841) (lf 10939924496)) (node (lf 12416524455) (lf 1712209) (lf 9224480056519836844210) (lf 15033172003))) (node (node (node (lf 112709673787531) (lf 15033172046) (lf 112709673787531) (lf 112709673787531)) (lf 12685090997) (lf 119311441764505) (lf 3350935)) (node (lf 12282159251) (lf 846779546229620890) (lf 53332555735073) (lf 3440987)) (node (lf 18143888220177) (lf 126457260597382) (lf 130307900334283) (lf 85772107743256)) (node (lf 6862972516324592599178) (lf 1008921229187940496) (lf 139104664576181) (lf 1425486))) (node (node (node (lf 10035389081661512728584) (lf 133055269191766) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 101717107859607) (lf 9150593986187708924056) (lf 3326245)) (node (lf 119309428007061) (lf 139101174472891) (lf 1089999767986790562) (lf 3228009)) (node (lf 1466531) (lf 14564270217) (lf 139104127639757) (lf 136349643374616)) (node (lf 11745452175) (lf 120410953375891) (lf 16577781975) (lf 117659958689846))))) (node (node (node (node (node (lf 1335431) (lf 126456051843126) (lf 1335431) (lf 1335431)) (lf 11745468561) (lf 1089988771796639890) (lf 1693419988130267224)) (node (node (lf 14026940557) (lf 126458467762266) (lf 14026940557) (lf 14026940557)) (lf 1107986675685179542) (lf 1558296054712582170) (lf 3309867)) (node (lf 972878684850651272) (lf 106115557138589) (lf 1876195) (lf 3309933)) (node (lf 1417379) (lf 99740291179273090748661770) (lf 8855504637150434525356) (lf 102265050841116))) (node (node (node (lf 22541666230281) (lf 133053390143546) (lf 22541666230281) (lf 22541666230281)) (lf 1080969475229286544) (lf 1540279456911474758) (lf 16846315755)) (node (node (lf 14161436819) (lf 15704342629) (lf 14161436819) (lf 14161436819)) (lf 106115288719513) (lf 68725987057749) (lf 3375425)) (node (lf 12550627467) (lf 1441187618913452064) (lf 1108013067185963206) (lf 3187075)) (node (lf 100617059360903) (lf 14832771277) (lf 132506990739664) (lf 12214255651))) (node (node (node (lf 10403029131) (lf 14362001475) (lf 10403029131) (lf 10403029131)) (lf 6863008549520194945170) (lf 53332287348761) (lf 1139548161054703804)) (node (node (lf 47832446984211) (lf 136355548954736) (lf 47832446984211) (lf 47832446984211)) (lf 9150449853405299277976) (lf 139103322218701) (lf 3342667)) (node (lf 990895282651873428) (lf 1876181) (lf 8855486620552901755048) (lf 9664315408)) (node (lf 12416524425) (lf 53331750412305) (lf 2007157) (lf 15704342563))) (node (node (node (lf 43431850270731) (lf 16107044942) (lf 43431850270731) (lf 43431850270731)) (lf 9002857885867424759956) (lf 119311441666201) (lf 3522833)) (node (lf 14429905047) (lf 1548349) (lf 123709890961617) (lf 3375457)) (node (lf 53330676293661) (lf 7047159881) (lf 1126029664987136202) (lf 105563317338136)) (node (lf 7315365933) (lf 63228026200147) (lf 9298276040563618513076) (lf 1876142)))) (node (node (node (node (lf 89070240874630) (lf 136351656640566) (lf 89070240874630) (lf 89070240874630)) (lf 16174669993) (lf 7852433491) (lf 136905775456473)) (node (node (lf 3422740499) (lf 136354072559706) (lf 3422740499) (lf 3422740499)) (lf 31339772813337) (lf 121510733373595) (lf 3391797)) (node (lf 50031738707979) (lf 139101174472861) (lf 1892455) (lf 3391859)) (node (lf 1876137) (lf 119860459298954) (lf 925799) (lf 117658213859356))) (node (node (node (lf 110511187370119) (lf 12885540928) (lf 110511187370119) (lf 110511187370119)) (lf 63225878470707) (lf 135804250415315) (lf 16846250171)) (node (node (lf 10182981059645553156114) (lf 16644874360) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 136901614297241) (lf 68725718556701) (lf 3522881)) (node (lf 120409073868939) (lf 12953551032) (lf 1108012517094375590) (lf 3416479)) (node (lf 6715398561535624495238) (lf 14832738445) (lf 1666395641519816754) (lf 12886237248))) (node (node (node (lf 11476885643) (lf 15704342595) (lf 11476885643) (lf 11476885643)) (lf 1482805) (lf 53332287332377) (lf 2056439)) (node (node (lf 118207768879251) (lf 138555109113976) (lf 118207768879251) (lf 118207768879251)) (lf 1414163272302936090) (lf 139103053652125) (lf 3359063)) (node (lf 10403111055) (lf 56630687948871) (lf 7315742819) (lf 15369109520)) (node (lf 102816082665643) (lf 132506252353741) (lf 68727329415221) (lf 16241680498))) (node (node (node (lf 9731956871) (lf 119861129461846) (lf 9731956871) (lf 9731956871)) (lf 1396146674501828646) (lf 136903762026649) (lf 3424537)) (node (lf 31338296188951) (lf 68723570860077) (lf 15101264080) (lf 3514795)) (node (lf 53330676293649) (lf 14564270279) (lf 1126029114627145898) (lf 119856968712216)) (node (lf 15906218155) (lf 102157552558725185994768402) (lf 16712130803) (lf 16241770610)))) (node (node (node (node (lf 10134610055) (lf 12482887738) (lf 10134610055) (lf 10134610055)) (lf 12953428113) (lf 14832836821) (lf 1121531563521933496)) (node (node (lf 5570453523) (lf 126458870415456) (lf 5570453523) (lf 5570453523)) (lf 66524279136281) (lf 1126020867820175514) (lf 3506487)) (node (lf 14698127515) (lf 9298023808194401697964) (lf 6913024071) (lf 3309941)) (node (lf 1026919682631073954) (lf 5167996941) (lf 843855) (lf 126454307012636))) (node (node (node (lf 900812294652502150) (lf 15369502784) (lf 900812294652502150) (lf 900812294652502150)) (lf 100617462112403) (lf 1108004270019068102) (lf 68727329235005)) (node (node (lf 117108525703317) (lf 133056342933606) (lf 117108525703317) (lf 117108525703317)) (lf 106115288604825) (lf 123709890977997) (lf 3227973)) (node (lf 85837127663781805736280076) (lf 811075) (lf 108807456308923179341512744) (lf 3383707)) (node (lf 7046897705) (lf 5302214727) (lf 138005152948435) (lf 14362001443))) (node (node (node (lf 24740957921293) (lf 16912449603) (lf 24740957921293) (lf 24740957921293)) (lf 12416622771) (lf 66526426767385) (lf 3260675)) (node (lf 100615582834823) (lf 103916399583387) (lf 9298167940976811278492) (lf 3539287)) (node (lf 1261710) (lf 127007083520135) (lf 59930564976683) (lf 133050571571216)) (node (lf 129205167055019) (lf 123709085524113) (lf 136905641320661) (lf 12483674170))) (node (node (node (lf 783705509597364358) (lf 126458199326806) (lf 783705509597364358) (lf 783705509597364358)) (lf 101717107957927) (lf 136903761928345) (lf 3522845)) (node (lf 84628054252196339615170568) (lf 106115557187765) (lf 133606435250403) (lf 3342691)) (node (lf 811043) (lf 15638077641) (lf 139104396091627) (lf 128653061865496)) (node (lf 12684992653) (lf 118211795902611) (lf 16577880295) (lf 105565330604086)))) (node (node (node (node (lf 13355901063) (lf 15369453626) (lf 13355901063) (lf 13355901063)) (lf 16174817449) (lf 14832803989) (lf 16980599027)) (node (node (lf 12013723795) (lf 136354475212896) (lf 12013723795) (lf 12013723795)) (lf 106115288719541) (lf 53332555816989) (lf 3440955)) (node (lf 120407060603019) (lf 9298023808193998979228) (lf 128108608643239) (lf 3424633)) (node (lf 100617059377319) (lf 7315496973) (lf 7584161873) (lf 136349911810076))) (node (node (node (lf 2885902347) (lf 133053792796736) (lf 2885902347) (lf 2885902347)) (lf 102816619585683) (lf 1108003719927611542) (lf 1711436585126035516)) (node (node (lf 30238247673875) (lf 133056611369066) (lf 30238247673875) (lf 30238247673875)) (lf 9150449853405433594024) (lf 139103053766861) (lf 3211591)) (node (lf 121508719730843) (lf 1745097) (lf 136904835915977) (lf 11678122000)) (node (lf 15637749927) (lf 53331750412365) (lf 9224480056519836713138) (lf 15033720928))) (node (node (node (lf 112710479093899) (lf 827470) (lf 112710479093899) (lf 112710479093899)) (lf 12416622741) (lf 123709622509769) (lf 3449251)) (node (lf 14429642899) (lf 1126003273486450858) (lf 1585320401323098192) (lf 3490139)) (node (lf 35736342732825) (lf 1646665) (lf 130307900334251) (lf 10939990040)) (node (lf 8633859947400709554314) (lf 1080978823225868432) (lf 139104933028021) (lf 14362722390))) (node (node (node (lf 114908697059469) (lf 136353804124246) (lf 114908697059469) (lf 114908697059469)) (lf 100617327796375) (lf 1794139) (lf 3162407)) (node (lf 828746454143238280) (lf 103916399665309) (lf 827491) (lf 3309929)) (node (lf 1859747) (lf 1663051) (lf 139104127639725) (lf 138548666662936)) (node (lf 11745419407) (lf 133605092909203) (lf 16577781943) (lf 119858981978166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23462c7859110c5 0x1fb2469c3750691 0x1dd246ac7e90b1e 0x11543bc48d788aa) (w 0x1aba46cc8c71136 0x236e19586af8cc6 0x235e45c88d7112d 0x1aac46ec7210e3d)) (q (w 0x238627b852691bf 0x1baa471c4670691 0x239e38f88e58e42 0x23ae30588e989ca) (w 0x1a6a476c7370e35 0x23be373869b8e6e 0x23c630588df0655 0x234a476c8ed0d21))) (q (q (w 0x75c10148f38742 0x222c24f879a91eb 0x23e6174879a91ef 0x23ee0ac809d02ad) (w 0x23f61e6816b09c9 0x22d247fc0d90879 0x3a480c58d0b26 0x1a2a481c17d048a)) (q (w 0x39c0ad468b8e4e 0x241e14a826e920b 0x24261b885210a91 0x10f2485c2eb0649) (w 0x91a486c36d06ea 0x1a6c353490f84ae 0x20d425c88429223 0x15dc2d349139066)))) (q (q (q (w 0x19ae38c866a922b 0x13ac276841111e5 0x14a248bc497092a 0x180432849198352) (w 0x24762bb85669237 0x247e42182fb1055 0x204a490c47309dd 0x247e48f830f060a)) (q (w 0x248e396872f0dd1 0x562492c5fd0ca1 0x3540aa492781aa 0x1ff2495c7df1253) (w 0x24b60aa80d301aa 0x1cc497c7b9001d 0x118c06a81009263 0x24d6039800e9267))) (q (q (w 0x1fca49bc7d50f52 0x1caa49ac7d3126a 0x1bbc37649398cca 0x138c49ec6ad1277) (w 0xae423a861c927f 0x2506284850d115e 0x1a524a1c3d509dd 0x1cbc35446958cbe)) (q (w 0x251e19489458e5a 0x1b9c36cc7370db1 0x252e33086a09293 0x1b7a34ec72f0d39) (w 0x1eec007494b9296 0x253636c872a8f77 0x3a4a7c93f0651 0x1ebc00749518fa6))))) (q (q (q (q (w 0x25563df800e92a7 0x44c3d5c7ab001d 0x7c418e49578222 0x130c1a44959865e) (w 0x7d4325495b898e 0x1174471495d861a 0xfec2fc843688bb 0x1f063e0800e91c7)) (q (w 0x1cdc348495f8692 0x258646f860a8d23 0xa124b1c6910d4d 0x8a416649658c02) (w 0x1986330869692cf 0x25a6285850d0c89 0x1b3a4b5c7210da5 0x25b638d86cf8e6e))) (q (q (w 0x3fa4b7c7a9001d 0x21fa4b8c2a701a6 0x25ce41887fd052a 0xd224bac1a90511) (w 0x11144074977897e 0x1b9a4bcc8010ffa 0x1cbc396497b8d9e 0xbdc10581968e5b)) (q (w 0x206443a87b90fbe 0x8140cb497d83e2 0x21d43dc819692ff 0x2606359833a8f73) (w 0x260e285850d0c8d 0x1f4e45887d3032d 0x261641e8591105d 0x19760c1865d0cf9)))) (q (q (q (w 0x55a33ec0a10929 0x32c0aa498780e6 0x19424c5c1231313 0x82c4bf498d8c4a) (w 0x1ea44c5800e92ff 0x24f419447a98fea 0x2646095815a931f 0xa224c9c3fd0875)) (q (w 0x1eea4cac17902fa 0x265e09581270246 0x49c4ccc07302b5 0x18bc0eb856c9337) (w 0x267e3118650933b 0xb344d0c69d0d25 0x13dc2b449a384ea 0x269e0928154934b))) (q (q (w 0x256a364c7370d91 0x1cbc36d49a987aa 0x12144d6c6d11357 0x19a63948668935f) (w 0x26c63f982131191 0x201440889a91015 0x22544bf87e29353 0x14e43f647bf8f7e)) (q (w 0x7140cb49b38fd2 0x7c430c861b04ca 0x5e40be8282936b 0x17d44a089b5136f) (w 0xa9c197860508ea 0x107c0a080ba9283 0x964141414184c6 0x50604c8140936b)))))) (q (q (q (q (q (w 0x26e6083810509d6 0x26dc0d489b512fd 0x26c09c80ba92ff 0x26e40aa841b04c6) (w 0xa9c19780d312e2 0x26de0d4852c936b 0x1e824dcc1a90405 0x209a4ddc2eb05d2)) (q (w 0x1fca4dec79d05d2 0x230a4dfc78305ea 0x3a4e0c79905ea 0x265400749c38f4a) (w 0x4ec05d49958c02 0x21da4e2c09b083e 0x3a4e3c8590b2e 0x14342dd47b58f6a))) (q (q (w 0x5e40d849c98a0e 0x164c2c788bc8363 0x142428686169397 0x1fb42c687ea939b) (w 0x1f7c22287f0939f 0x2284252888293a3 0xea42c549d38f26 0x63416049d58a16)) (q (w 0x1c8438842c1858a 0x1c4639b870c858b 0x1cde0c58191057d 0x125424c83a30721) (w 0x27660e0822493af 0x276e3da80750fb9 0xc9a4eec0df02a9 0x18f24efc63d128a)))) (q (q (q (w 0x1cbc34949e1928a 0x24e649c870c93c7 0x1cc24f2c11102a9 0x197e38f863d0cbe) (w 0x1c7e07280df001d 0x22da4f3c50b0b11 0x21f24f4c5fd0bf2 0x27a64f488770bee)) (q (w 0x27ae12b825d05c1 0x269a4f6c72d0e39 0x244416649ef81be 0x194a4f9c32713e3) (w 0x14c430446538e4e 0x172e2e5860a93eb 0x1c6a387c72f0e1d 0x17c443f49f78e22))) (q (q (w 0x27a444088770b92 0x199438685ae93f3 0x3fa332c6a70452 0xdf401a470d8102) (w 0x27f600b815493f7 0x27fe45c85fd10fd 0x27fc2f885f310ed 0x230414a883a93ff)) (q (w 0x280e2e4886c9403 0x17cc43e4a0590d6 0x45c0ab4a078bde 0x282e173832e9413) (w 0x193c092867d02b5 0x28362e485b08cfb 0x782507c12512a9 0x740ac41e183d6))))) (q (q (q (q (w 0x7860f082029423 0x284e0bc817b0405 0xa543be41e183c2 0x24441674a158526) (w 0x1f5414a87d8942f 0x286e14987f49433 0x18f2331c6630d45 0x3940ac46a38b92)) (q (w 0x21642f9886a943b 0x288605e8154943f 0x56a511c0a102a9 0x7c0ac4a25817a) (w 0x5fc28384fa944f 0x28ae34d872a9453 0x1442b74a2d859a 0x28c63278a2f809e))) (q (q (w 0x15a2516ca2d0c79 0x1342b74a338ae2 0x15dc2b44a358096 0x6640e58202946f) (w 0x171c17386489473 0x26864d0826e9477 0x227a51ec5770c89 0x1ff251fc8010bea)) (q (w 0x16ca520c5f50be6 0x17bc27d4a43845e 0x17fc27d4a458be2 0x12f44bb4a478bf6) (w 0x1174067843892ef 0x192c13286449493 0x6ec00e81b29497 0x13c1014a4d8406)))) (q (q (q (w 0x284c3d24a4f83c2 0x8bc1664a51801e 0x29562d1858694a7 0x169a52bc53b0b4d) (w 0x10743254a598ae2 0x1b3639386cc94b7 0x297619d83ef0d66 0x276a362c7270d89)) (q (w 0x554024885b024a 0x15cc31f49db82b2 0x298614b884094bf 0x10ec531c36f06b9) (w 0x12dc1a44a65887e 0x29a6178878894cf 0x55a535c45909d5 0x105c1a44a6d809e))) (q (q (w 0xe9c486843b14df 0x169c0e2854894e3 0x29ce20c83488a93 0x29d622c845f0691) (w 0x1fda53bc1f10629 0x29e61458297050e 0x1b6a53dc4710691 0x104c1a446db93c6)) (q (w 0x186c13085ea93c7 0x12d45334a7d8c2a 0x2a06225860a94ff 0x1c7a541c12902ad) (w 0x7242a347af8f5e 0x80a542c6150c32 0x7641014a6d94da 0x27560fa89d4950f))))))) (q (q (q (q (q (q (w 0x6c2544c62f0acd 0x2a361428a8b837a 0x1aca3afc75f001d 0x194e19d80010ca6) (w 0xb0a0c2c185001d 0xd22359c32f0382 0x143453e4a8f87aa 0x1ac0ab4a918c2a)) (q (w 0x13bc1d384ea9527 0xcf41a1847b152b 0x2a6612082e4952f 0x2a6e276837509d5) (w 0x1e3a54ec4190c89 0x13e254fc86f0216 0x263c27044f98a0e 0x13541a184d6931f))) (q (q (w 0x135e1e684e489ab 0x2a8612085fb0511 0x23fa551c5f90ca1 0xdbc21d48ff88ba) (w 0xe8c24a4aa5887e 0x8dc1424aa78932 0x2aae1e884ec9553 0x9e013829d01f1)) (q (w 0x13ee2fc85fd09f5 0x8bc24286db04e1 0xe1432946db87d2 0xdb42964aad8702) (w 0x118421d4aaf86ee 0x124402883909563 0xbd41934ab3892a 0x25864b08326956b)))) (q (q (q (w 0x5a440083db0e81 0xeb42c44ab782da 0x2ae609582e08b13 0xd2255dc5f10c2d) (w 0xcaa55ec47308da 0x11ac53d4abf8536 0x2a3e1e78a8e94f7 0x16262d381f50b11)) (q (w 0x23cc1a483a90ad5 0x99416f4ac186ea 0x18ac3284ac384b6 0x2b1e30f8644958b) (w 0x80a564c49d090d 0x25242704acb8376 0x1bbc3894acd890a 0x1b1a567c6df0b5a))) (q (q (w 0x41c3865b0d4a 0x2b4e12085bc95a3 0x54256aca3500ed 0x198436a4ad780d6) (w 0x1e0a56cc2710cc3 0x23942704adb893e 0x22407f46d38da6 0x189c0ed8a988113)) (q (w 0x2b76187832e91cb 0x127c3f983050f05 0xaac1434adf893a 0x1aec19d41a38346) (w 0x1aee31386508557 0x251431f4ae18bf2 0xbac0b68327128b 0x2b962f786ba95c7))))) (q (q (q (q (w 0x1f7236ac6ef0da9 0x2ad2573c7e90b2e 0x552574c6f10d5e 0x1340ab4aeb813e) (w 0x1a66358869895db 0x13b2577c2f10f05 0x256c2754af1882e 0x10dc00f843a95e7)) (q (w 0x2bde17882cc95eb 0x55257cc5970fd1 0x1ccc31f4afb81a2 0x13aa376c6ed0dde) (w 0x17dc3284afd8882 0x2c063138ae715ff 0x10da581c69904e9 0x186a582caf506ba))) (q (q (w 0x11845424b07855a 0x2c2623084e8950b 0xa1a585c12b0fad 0x6f430d4b0d8382) (w 0x14a20dec5410a52 0x1adc19d4b0f834a 0x14a4010835a8d6f 0x2c4e2988b118a4e)) (q (w 0x185258ac26505c1 0x12dc2484b178a72 0x6fc2a34b198712 0x18f258ec61b1637) (w 0x1ae419d4b1f8b8e 0x137c47386068d73 0x192c323849b0b8e 0x2c8e2308b049643)))) (q (q (q (w 0x115421d80cf0ec1 0x1bc00740cf8882 0x44c38f81590222 0x5bc49587830e7e) (w 0x1c7e21187a502ce 0x126236fc6ef0dbd 0x2ba427047a5825e 0x159c029838e95d3)) (q (w 0x130c5634b258ad2 0x105c2774ac78bb6 0xbec1704b2789da 0x16443ee4b29822a) (w 0x14c43034b2b8fda 0x1fc458889d1165b 0x2cc629c85a6965f 0x554599c04902b1))) (q (q (w 0x2cde14d8960966b 0x93227cc17f09f1 0x5e40d7424d82fa 0x179628685e4835f) (w 0x17aa2f4c50d0bd1 0x5fc27e45eb8a1a 0x92e0be824a89fb 0x77a0eec17b03b9)) (q (w 0x5e40d941df82f6 0x242628489088367 0x9222f3c50d0bcd 0x5f4123424982fa) (w 0x17b628685ec848f 0x151a2c3c50b0b0d 0x14242a545478a12 0x162e285858a8a97)))))) (q (q (q (q (q (w 0x26da487c17d121d 0x5fc5224b398bfe 0x291e0bf8a46948b 0x13ea4d2c6271349) (w 0x17c458b44fb82fe 0x7360b981cc962f 0xe1a280c5010a6d 0x14142ea43878666)) (q (w 0x5d60ba82328a6f 0xfc2119c5030ae9 0xcd41f743f1866a 0x6760b8819c87df) (w 0x13d21a9c33106a5 0x142c52a44f582ee 0x17560398a868aeb 0x2b120d1c0d70345))) (q (q (w 0x284c5264a558bf6 0x6f62f881bc9427 0x29e2196c32d12fd 0xccc568497f8536) (w 0x29e61998aac949b 0x232cc6590001 0x1954000465b8cb6 0x632b80008cab)) (q (w 0x60a32bc6790305 0x1a0c0dc41838cf6 0x95634782548373 0xdaa19dc6b50675) (w 0x1cbc339436b8d86 0x95639782548ce7 0x6e2337c7210cdd 0x1c841b541b98e42)))) (q (q (q (w 0x19d6377867486d7 0x19c2333c6b10ccd 0x1ac433b46718d62 0x19e639386f28cef) (w 0x19fa33dc7270d79 0x1ca419d467f8e4e 0x1a0e38c86fc8677 0x195a32ac7190ca9)) (q (w 0x1c6435b46578e32 0x638580008d1f 0x1ae232cc6e50cb1 0x1a9434446b18dca) (w 0x196e352865a8d13 0x3a0bcc179001d 0x5fc00741898312 0x5ee0bd800e82ff))) (q (q (w 0x3a0bec17d001d 0x1ec40074187830e 0x1ad63e2800e8d4b 0x3a35bc7cf001d) (w 0x1e0400746b98f9a 0x1b0e3e8800e8d7b 0x3a372c7c9001d 0x1c0cb400f8e7a)) (q (w 0x2e0058196800f 0x13d2006c00d032d 0x13f20cbc4ff066e 0x6fc48444f58a0e) (w 0x13f61d48574837f 0x2bfa196c5ff0659 0xaa43ea45758c4e 0x42c57b46ef8fb2))))) (q (q (q (q (w 0x1bf607387d48de7 0x1942385c61f0ca1 0x6c1ae47198c52 0x2c003817c8e43) (w 0x1ca617483268e4f 0x1f62397c5810a91 0x2bbc31e473d865e 0xa223c0c49b0992)) (q (w 0x25b421447b19516 0x10542e247c58c16 0x4240ab47c98b7a 0x169c0fa89e68f9b) (w 0x18fc4a684868f9f 0x242600d8a268fa3 0x2c5a4f3c5950fd5 0xd343294a278bae))) (q (q (w 0x16543ee4a8786a2 0x2ab65808a8b8fd6 0x2c4a562c9450651 0x2842024ad189e6) (w 0x2bde053840495df 0x52404c82630171 0x1bda589c155028a 0x132455546f78cb6)) (q (w 0xbe402581de9557 0xbe60ab82e105ca 0x2cee19588df0c19 0x270a59ec5a70a62) (w 0x2cfe005800d000e 0xcbc15b82b10432 0x6642964b418fce 0x4c25a1c34b0a62)))) (q (q (q (w 0x3741424b45800a 0x14e42c44b478486 0x169c2b88ac49693 0x18a457f4ac58a72) (w 0x2d362358a269697 0x29e25a7c5711649 0x15c431c4b5187da 0x25364a6848496a7)) (q (w 0x42438986df0909 0x21427981570b5a 0x15cc3f583df164a 0x1f7c1f4849b0c72) (w 0x1fb432889d50bfa 0x1fc43f985c915ce 0xd2426184b50fc2 0x2d5655687ef0fce))) (q (q (w 0x8a43eb8b2505f1 0x16c4084810b09e6 0x1b6438884850b5a 0x126c4ea8b550e56) (w 0x17f43ef83e90f06 0x1fc43f985c90ca2 0x1f8457384c3098a 0x1fbc3f38349096a)) (q (w 0x1abc19242f9955a 0x18f45aac73513ab 0xbe43ec8a19137e 0x131424d86510bfe) (w 0x2ab43f787f10b92 0x1f9c1a484c30fe6 0x278455a42f995ce 0xd2417c8b2693c3)))))))) (q (q (q (q (q (q (q (w 0x13cc5a742f98fce 0xb1439585ad0c72 0x2d3e24286dd0db2 0x112c3e2c0c50f89) (w 0xcbc5a0828b0ec2 0x55c00b8ad496af 0xe0c27987eb02aa 0x121424185ad0212)) (q (w 0x18f439586d90e22 0x1f742e48b5705ce 0x58c4f04ad587d2 0x2b543ec8a19137e) (w 0x17f42ff87df0faa 0x126c1ed873f0ca2 0x1fcc2e487e10f06 0x1fc457382f9164e))) (q (q (w 0xd2425a84c50986 0xbe655687ef0fce 0xb8c16f81230495 0x27862f88650937f) (w 0x2a1256ac2f911aa 0x2c5c5734a858be6 0x107420b8ad515cf 0xbe617c87e70692)) (q (w 0x18f256ac5f30ca1 0x2536178810b129a 0x120c2d685550c71 0x1b6424245558e5a) (w 0x1f5c3178a8a96af 0x126c3ef83e9129a 0x12d43f084c50f06 0x1fbc3f885c905f2)))) (q (q (q (w 0xd2426187f3155a 0x8bc37e4b598fce 0x18f439a86630de6 0x1bf62e487d705e2) (w 0x1f7437e862f13cd 0x105c24d8b590876 0x1f8426287830826 0x1fc417c864f096a)) (q (w 0x130c3f98aad0fde 0x1bba37ec7e70692 0x198c379822f064a 0x42c24286e10d5e) (w 0xfa414587d705e2 0x1bbc31789ce8ddf 0x2b9c3c187f30936 0x1f8426284c30fbe))) (q (q (w 0x186455687ef096a 0xbe4327841d0dfa 0x1bbe3f38349082e 0x18f437985ab0909) (w 0x2cac58b8b2295cf 0x107437e84130dde 0xd2420b82f90c9e 0x15c42b342f98fce)) (q (w 0x105432446ef89e6 0xbd44a3863c8dfb 0x58c4a3c5c9094a 0x2d6e17c84ea96b3) (w 0x1f125aec0c50851 0x197c30547c5852e 0x16b456886068cbf 0x19142bb89e695a3))))) (q (q (q (q (w 0x17fc3f44b5f8fe6 0x17243e285970faa 0xfa432887dd16be 0x11b420c87df0ec2) (w 0xd245ad844108b2 0x1fbc3f882f90fce 0x2c925afcb2b155a 0x28ec3054b618aee)) (q (w 0x1b3c357871b064e 0x17fc3284a3b8dae 0x2d9649287e896c7 0x2d9e11986b10e0d) (w 0x1bec2804b6983ce 0x1bde37b819696d7 0x2db621385170b59 0x270a5b7c06f02b1))) (q (q (w 0x124424a809d00a2 0x2dc61f9843b15ea 0x2c2a5b9cb630fa9 0x1c9434c8271045e) (w 0x1f5414b80c50c16 0x17242cb87e916c6 0x1f745598a3d0fe6 0x1d845958b0b892a)) (q (w 0x104423684190fbe 0x1f845ad844108b2 0xbe43f3834916be 0x2cae55687ef0fe2) (w 0x36652480d91385 0x2532524c0e302b1 0x17243f9494d894a 0x2b463f58ad10c42)))) (q (q (q (w 0x1c6c2cb85950fd2 0x193c36886cf0e1e 0x16545684b5f8fba 0x122436e82c511ba) (w 0x1fa453c81550212 0xd3c1a680bd0182 0x1f94213842906a2 0x1f7c1f4864f0f46)) (q (w 0x1fc42058b5f0fba 0x2cac23687610882 0x2d6c22c87df07d2 0x2ab43f787e70692) (w 0x28860848a208183 0x3043f0862d1515 0xbac4b040c19656 0x11ac5ad4a8b8536))) (q (q (w 0x2b463f383490182 0x2c42595c5f50ca1 0x171c30c4b5b8a72 0x2b9a5afc63d0516) (w 0x2b42573c4a50216 0x9943254b75952a 0x2de613285e896ef 0x120a5bdc2c50db9)) (q (w 0xa9c1974acf959e 0x55407d814496fb 0x2dfe00d843e81f7 0x237430385310b4d) (w 0x16443f64b818dba 0x1ac25c2c3cf1707 0x65c24186f50942 0x109c2d683b7069a)))))) (q (q (q (q (q (w 0x181c38d86cf0e22 0x169c2a485310a1e 0xe4c2a685791702 0x120a5c3c3e90b92) (w 0x126c1d683831702 0xf3c5c384ed0fd6 0x1f943f383e91706 0x1fbc2e48ad10fb6)) (q (w 0x2be25c4c7f1155a 0x11045c487df0bfa 0x181c4f687809713 0x169c31785310fae) (w 0x16442ca87ed0fd6 0x1e062e483ad074e 0x19443c08b8509d9 0x1fc43ee8ad11712))) (q (q (w 0x1e062208aad0fde 0x2de63228b790c95 0x2b4426383a909d9 0x2de431089e6970b) (w 0x131c5568343170a 0x1f743c087f315a2 0x159a3c0cb750fc2 0x1f9c59f4b858746)) (q (w 0x2e260b3898e967f 0x14f42d3822107b9 0x2e361da84de9717 0x26ac4b586e9084e) (w 0x25ec2134b8f8dba 0x120c1d983b709be 0x2e2c59f4b8f971e 0x2e2e2f183430626)))) (q (q (q (w 0x2cfa5c8c1b70a01 0x3543b04b93843e 0xfa45c74b958876 0x2e6606a843a972f) (w 0x2e762d68b9b87c2 0x2e7e26684cf0691 0x120a5b2c59716c9 0x1c840ac4ba19736)) (q (w 0x1faa390c0d5087a 0x2a725d1c5951602 0x86c59f4a9d882e 0x2de25d3c221174b) (w 0x5b41934ba9953a 0x10dc05084089757 0x2ebe1aa8bad887a 0xb9c38f8b410fb1))) (q (q (w 0x79c119471f8c7a 0x8ca5a0c6390c7a 0x14ec2934bb18e0a 0x15225d9c3550bfa) (w 0x14c452c4bb58bfa 0x27425dbc6070c72 0x1fac3f9862116ca 0xe045d04bb98b2a)) (q (w 0x2e740cb86f50d62 0x1fa42fe87db0fca 0x172439587110dbe 0x2e8627985ae973b) (w 0x2e762e48b9d0e3d 0x17245ce87330e3d 0x4241f084848e3f 0x1942495c92b1732))))) (q (q (q (q (w 0x1b644954b9d8c5e 0x165438f84e30dce 0x1c7e2cb87e90bfa 0x1bd40cb8b9b159d) (w 0x1f941d983bf0d62 0x17f422085950fb6 0x172438f85970fd2 0x11042c887ed1772)) (q (w 0x2744226844508a2 0x1c7e3f884550ec2 0x2d92495c0db035d 0x1fcc2ca87eb0c42) (w 0x1f64111873e96cb 0x2ee60b6816b1737 0x1c7c5cb8b650fbd 0x6dc19d8b6a96cb))) (q (q (w 0x120c303860b07ce 0x1cac39886d911ba 0x1a3c1f3848296d7 0x2d042b887051702) (w 0xf041df8b6b0c72 0x16542cb83bd0766 0xce45a04b6b8b92 0x197438087090a02)) (q (w 0x182c0f381b704a6 0x237431c863d0c0e 0x137c37486eb0e5a 0x2d942e48b6b04a7) (w 0x1fc43d187db0fca 0x16542cb85910fda 0xcfc5c5471f8e3e 0x15dc5bc86450c96)))) (q (q (q (w 0x16543f487eb0c42 0x127c3f987830b2e 0x1fb438f849b093a 0x1c7e26d85a90b22) (w 0x169a5b2c0d50879 0x1fba5b5c37106da 0x1c7e4f3871f1602 0xf72580c4f70acd)) (q (w 0xcfc1a185a7174e 0x994303853116f2 0x188c32586450b8e 0xa640c14b818fe2) (w 0xca4195824f05e6 0x88c11087d9167e 0xfc20c1c7a30fca 0x246213842b0122))) (q (q (w 0x8860b381651735 0x1cf214cc11702a5 0xbce14582e70646 0xa6605e80650531) (w 0xd2429e8b6b11c1 0x9942ed8389167e 0x19144d28b0103da 0x18b43f385770c96)) (q (w 0xe3424b43238bee 0x1cfc10d818287e3 0x13920c1c3c709ba 0x1b8c25981830442) (w 0x1f6c3f2868f0d62 0x71c0f88b3e8307 0x10ac05e81010206 0x13945dc8761069a))))))) (q (q (q (q (q (q (w 0x45c24a41c78782 0x60c25587830443 0x1abc367893b038e 0x1054392871b0e46) (w 0x2e0413284190842 0x15dc325864516f2 0x126c26d87f10fe6 0x1f8431689d10fbe)) (q (w 0x181c5c8860a8307 0xcac1358174838f 0x94411187d905d6 0x1f5c1178b728957) (w 0x16b41f084950242 0x71c38d87110b5e 0x1ac437d86f5032e 0x12ce3ed87e50676))) (q (q (w 0x18b43f485990936 0x12b43c185c90952 0x8822edc5950fd6 0x1f7c21383e10c5a) (w 0xbcc305422193a2 0x1bac38d863b09ca 0x1b444b586cf0e5a 0x176c1e0834d0442)) (q (w 0x27443ef849b0ae2 0x1e0c3f887ef0b92 0x1f845d18183095a 0x1c7c2cb85950fd6) (w 0xca425585ae8443 0x1c9438d86af0e22 0x88c30381970fb2 0x14c41f586f50d1a)))) (q (q (q (w 0x109c21586b10e7e 0xf041e384dd0b4e 0x1f6c3f283bd076a 0xbce2e484a90b2a) (w 0xeea255c62d0921 0x12ca14cc42b0532 0x1fac31687e90b32 0x12ce3c185c90b2a)) (q (w 0xa1459782291741 0xb9c1978a190bfe 0x2744305828b017a 0x2cfa26ec7f10b92) (w 0x87c10c832f060e 0xa2c26e83290fb2 0x1abc38888dd0c16 0x139437886e70dd6))) (q (q (w 0x8663f885c913a2 0x1d841ee80b70111 0x14c414580ef0b4e 0x1b2c46e86070c16) (w 0xdfc1c482990692 0xf8405e82190956 0xd7c1a684270856 0x136c3f382f30966)) (q (w 0x12a44e887df0936 0x1e0c3f887ef0b92 0x1f845d18183095a 0x165c3f485950fd6) (w 0x71a044c2210e3e 0x286205bc33b0df6 0x7ac0ee8b2916c6 0x16b411484f30ad2))))) (q (q (q (q (w 0x125c1f0838d0b62 0x182c3168117092a 0x1b44367870f0e36 0x17243c182210112) (w 0x2e8c3f78183095a 0x1fa44e8849b0fe2 0x1f842ca87eb0b2e 0xc8c5bc40898e3e)) (q (w 0x102c25387f30aee 0x16543f5862d0112 0x1c7c3f085970fd2 0x17fc14240898936) (w 0x8a413587d501df 0x60e14580bd0b62 0xfba044c0891705 0x8662d785ad012e))) (q (q (w 0x8862bc83890acd 0x17f4135c62d0ca1 0x1fa42ca87eb0533 0x2dc2179c7e10b2e) (w 0x15dc51e8b790832 0x1c7c17943238c5a 0x1cb45a040898112 0x1a3c05b87050e3a)) (q (w 0x1a0c38243ef8b92 0x1cb438d8b41038e 0xf9421386d10d9e 0xed41e083bf07de) (w 0x94c2e485950b2e 0x94e2ca85970b92 0x245439f853d1749 0x24ec26f83bd078e)))) (q (q (q (w 0x2e045bc85e30e46 0x94c3f98577147a 0x16543f487eb0c5a 0x1e8c3ed87e50b2e) (w 0x16a43f684db0fe2 0x16443ef871f0fc2 0xc245c943bf8112 0xb9c0f8898f0fb2)) (q (w 0x60e0c184288783 0x1ec03480670cb5 0x19740c1805707d6 0x71c12781b70e02) (w 0x191c2e385e90c16 0x1c4446e83c11642 0x1bac0b286670d9e 0x137c39f86f10dce))) (q (q (w 0x1e0c48a83bd07b2 0x25dc260835f0a76 0x1fcc3168577097a 0x165412987e90fd6) (w 0x1f6c3f287e70b2e 0x1c7c3f087f10f46 0x2242c887ed0fbe 0x1f8202bc3bf0b52)) (q (w 0x1fa42fb871f0e32 0x15e02b87ef0b2e 0x1cb42d686ef0c71 0x60e38d871d0e22) (w 0x15e38f82f300ad 0x13820dbc92309c1 0x28b2129c327127a 0x1e0c3eb82f1045e)))))) (q (q (q (q (q (w 0x1264084811f025e 0x270c06d838d0faa 0x1104067843b15ea 0x18b42e484550ec2) (w 0x2d0449c8218819f 0x1bd438386cd032e 0x2d9208fc6b11302 0x47c1c9834906aa)) (q (w 0x1f9c2a680cf07e6 0x114422087db0fca 0x1d843f0844d088a 0x143c2e4859908aa) (w 0x33e3f789e70bfa 0x47e35887071681 0x2e52067c0cf15f1 0xfec2fc844108aa))) (q (q (w 0x1f844e88089019e 0x2263f880570e3e 0x10f429681bb1255 0x12fc1aa853b11fe) (w 0x1f9c2fe832312ee 0xb5c0f681dc819f 0x4be31184950c96 0x25dc5b580d90871)) (q (w 0x2de206cc7e7025e 0xe3406c83f30916 0x28a42b385690712 0x279c3118577019e) (w 0x11543b089d10882 0x1c7c3f087f100ae 0x2e62044c0890fe6 0x110404483fb0bf2)))) (q (q (q (w 0x1d8438f87e113a2 0x2e0c3f8805708aa 0x22605e842880af 0x33e29783710a51) (w 0x92a06cc2e91711 0x4be17282e304b2 0x8661ba837b1229 0xbce24b80a5080d)) (q (w 0xd0c25b83891632 0x11cc58587608647 0x1f9c54784e90882 0x2af42754389867e) (w 0xf060518284877f 0x1fc43ef83891705 0xf9602b87e30182 0x1be40e3844109dd))) (q (q (w 0x8bc2d781970cf2 0x1fb45478b630faa 0x23742cb85910fd2 0x18f439587310e22) (w 0x126c25d878305e2 0x1f8c3f885c90fce 0xfae1af833f00ae 0x15c3f187e7122d)) (q (w 0xf941f7c407014a 0x30419f85e507d6 0x1fbc02b87e30646 0x2e1a060c54d0fe6) (w 0x1f9c1e78b750882 0x1f843f887db0fca 0xf9602b87e315a2 0xfae02b87810fc5))))) (q (q (q (q (w 0xfaa205ca8f09d9 0xfae02b87e31536 0x1cac0aa86cf0111 0x4242d385710c72) (w 0x13bc5a7844106f6 0xfa42e487e7151e 0x13142c887ed0fc2 0xfac24d84c905f2)) (q (w 0x1f841f4894d0f06 0x1f7c02b87e30182 0x1fc43f987ef0b92 0x18b44f3408993ce) (w 0xdbc29340c18112 0x2a3c2d384ef0ab6 0x16443f487ed0a76 0x18cc3c0833f0b2e))) (q (q (w 0x1f9c044864f0182 0x2263eb80570fc6 0x12542df810912cd 0x2ab404440c18c52) (w 0x18bc19183e48113 0x1f8c56887ef0fbe 0xe2217cc9e700ae 0x15c3f187f107de)) (q (w 0xcfc19e87ef0fbe 0x1d8414b8b728713 0x13bc22084730c16 0x15c431c873111ba) (w 0x18bc1ea853b0b4e 0x1f8c1c4849b15f2 0x1fc43f785c900ae 0x1fcc17c833f0bca)))) (q (q (q (w 0x2be21c4c0890c5e 0x1d843e287d516c6 0xfa4277844108e6 0x1f7c31783890fc2) (w 0xf543f887ef0b92 0x22417c80570fc6 0x109a044c9e70fe6 0x2ab404442f9869e)) (q (w 0x17dc47040899706 0x4140a081068713 0x29ac2054141865e 0x2245c187e707cb) (w 0x13ba1f5c0570fc6 0x29d42c887ed151e 0x1f9c1f584b5096e 0xfae02b87e30112))) (q (q (w 0xfbe19f836d1759 0x12ae3c0845f1285 0x12ce19f85fd175d 0x15c3f184ab0111) (w 0x1f3a044c3eb1706 0x2eda1f5c33d0a76 0x2de2255c72d11ba 0x1e041d483430c46)) (q (w 0x137654d84ed15a2 0x2e0c29ec2191285 0x15c3f185950fd6 0x1f9c26e895b0112) (w 0x15e02b87e30112 0x294044c391092d 0x137655984070012 0x2454592853b1451))))))))) (q (q (q (q (q (q (q (q (w 0x15a29dc6210aee 0x26405d4057955a 0x1c2a2edc105020e 0x18b44f0465d8bf2) (w 0x165c4f087e88d07 0x2aea346c62d00ae 0xc9c31e828b0b8e 0x1bc437486af0e5a)) (q (w 0x1a3e56283bd09c6 0x1b2e32b86850399 0x1a3a371c5f304d5 0x1a343f0468f8a72) (w 0xbc437684e28d1b 0x840d746ed895a 0x932377c5290a4e 0x1c06144828704ae))) (q (q (w 0x279a383c0e3035a 0x2e941ee468d8d1a 0x88238fc5a70382 0x116c1a442218c5a) (w 0xdbc588473d88ca 0x11bc1a447818a4e 0x107453e446f88ee 0x14e42f88b1708ef)) (q (w 0x105c1d388d28f9f 0xcfc2a18a7c8fe3 0x23862bc85a691a7 0x186c0f881c1167d) (w 0x28f429c864b0bbe 0x124247fc5f10aee 0xbac19342f385e6 0x24e617583289257)))) (q (q (q (w 0x259e19f837714f9 0x2cfa191c62d0645 0x178438f82bb0af6 0x2c5c4698a7d0c36) (w 0x1fa43f685f10a72 0x28663f385970b22 0xd0c2f8853914f9 0x164450c87e90fda)) (q (w 0x1d8402b87e70b2e 0x1fcc24e8b97088e 0x28663f187ef0d1a 0x15c50c8ad50fbd) (w 0x2ab611f8288945b 0x2cfa562c2a30c31 0x1c7c2ad857b037a 0x29f430d85e10686))) (q (q (w 0x193c3f38539162e 0x28643ef84b31706 0x28b4346847f00ae 0xc4c32541bd95f2) (w 0x1786310857f0af7 0x13cc2b6837f159d 0xe9c59f8b2503d6 0x24542e385df0382)) (q (w 0x14e458b849b0c36 0x188423f857711fe 0x278238fc3e90be2 0x6f402b88ff8c42) (w 0x17c42a08b06837b 0x15140e0861a9433 0x6f60de8af8945b 0xd0c53e853915f1))))) (q (q (q (q (w 0x6f43f388d315a2 0xd0c5684a7d80ae 0x29f45c14acf867e 0x29f42f88af894fb) (w 0x16444d94a7d80ae 0x1c7c5c149b38b2e 0x1a343f78a7d00ae 0x2a3c48a471f95f2)) (q (w 0x2dd41f784ee94fb 0x1f7c2f9868d08fe 0x279c0de80570e3e 0x42c05780f2837b) (w 0x56c3eb85cf017a 0x19b43178b410052 0x432887090556 0x19403480670cb6))) (q (q (w 0x16443d187db0fca 0x1fac3f3873d0726 0x1f7c234876102d6 0x1a3424e8441172e) (w 0x4240de80570fde 0xd8401c86528003 0x1f41dd807b0046 0x120c1f383ed0002)) (q (w 0x1e8c3ed87e51592 0x5ac3f3873d0726 0x2e5c3ef84690ec2 0x19c433380570fde) (w 0x1b9c36c86c90de2 0x127426f86e90e5a 0x60de84410d1a 0x56a01cc3e716a1)))) (q (q (q (w 0x10d40f581dd0096 0x23cc2938ac11512 0x29e2032c1090fce 0x16b42d985cd0126) (w 0x13cc03240678072 0xa401c848500ce 0x41dc807d0046 0x5ac33386d90e22)) (q (w 0x137c39f86f10dce 0x15e42d383bd07a6 0x1e8c3f285950fd6 0x16443f685390be2) (w 0x1d8422d87e70e7a 0x11045cb87df08d2 0x15c3f7868d093a 0xbac4c74001837a))) (q (q (w 0xe631086508053 0x15c00088ff0fe5 0x1964d980568003 0x63f1800113cd) (w 0x2be2033c3e905f1 0x2a3c47040018002 0x1ee084815480d3 0x29ec56780691705)) (q (w 0x6f402b80010fce 0x2b12000c9e700ca 0x194202bc5ef0bb2 0xbac34740658bde) (w 0x65d1800080fb 0x137c31c83bd14b1 0x24e24e86e70e56 0x16f2079c5830c8d)))))) (q (q (q (q (q (w 0x13aa0dec5bb15ee 0x17bc38542f98936 0xee61788ae686c3 0x2934360833906a5) (w 0x4c020808d0cb6 0x10a42138483090a 0xeee06f89e48673 0x116e4c086c5070d)) (q (w 0x2d722e6c57f0c8d 0x27c17045cf888e 0x18762e3861c8ccf 0x10a4213801306a5) (w 0x181c2cd863886a7 0x15f45bc459b8b92 0xce2336c6210692 0x188451e433987d2))) (q (q (w 0x24e59680928d1b 0x12ae37484ab0dd5 0x2a7423c46c189c2 0x24a364c5770432) (w 0x1c445b640938e36 0xfa42e480930d9e 0x1cb446e859a8e3f 0x166e26f86e90dd6)) (q (w 0x1cfe2d7822912c9 0x1afa3d1c8e709c1 0x27b4303433b8676 0x166c2ce859f0c72) (w 0x16ac138459b8b92 0x16ae154832e8b3b 0x14de35887170a6d 0x10ea35fc2b9065d)))) (q (q (q (w 0x10ea38bc3ff01c2 0x2a741a447d787fe 0x11e23f2c5770432 0xcba23cc33d0686) (w 0x91417247e7860e 0x1fb61d189e28fd7 0x1b9c36786d90671 0x14fc30a48e789c2)) (q (w 0x26ce22284e491e7 0x1252040c0810069 0x3740aa49e387f2 0x279e208840893cb) (w 0x2de24f6c6d50e25 0x186a526c3430b02 0x29662f885410576 0x161a0d7c1bb035d))) (q (q (w 0x17dc3854a798686 0x2b161f484289583 0x109a564c11102a5 0x17244b04acf87d2) (w 0x5a414d88f095a3 0x2b564a582ce91e3 0x13b2336c95b0cd9 0x43ee4ae78972)) (q (w 0x2bd620e83488003 0x2bde1a483ad0b4d 0x268a36dc0c50db5 0x14e42934af9845e) (w 0x2c1e05384069603 0x2c2e30b84190bd5 0xa0c14380dd0499 0x2c860db86389633))))) (q (q (q (q (w 0x1212594c0d302b1 0x17ec35d4b2d8216 0x2cbe2fa861a8d77 0x2cfe00e80a102f1) (w 0x1fea5a7c0710fa9 0xe345a8c8090b2a 0xa624e802896bb 0x25ba5a7cb4f02ad)) (q (w 0x12b45744b658222 0xbd4256898e95d3 0x2dc62c887fa96db 0xb925b9c29b101d) (w 0x24fc49c4b7583ae 0xbc431f4b79893a 0x2d960898b649703 0x94a4a2c9451271))) (q (q (w 0x24e2129c4550536 0xd225c1c2eb142e 0x2bfa5c4c4c9098a 0x127c06c4b8b8c56) (w 0xb8c12c82e49723 0x34005896e9727 0x128419d4b95900a 0x1b3c19c83530946)) (q (w 0x194219cc3e90db2 0x201c2fe85a70ab6 0x20242c8880b0b2e 0x165c4038bb30b2a) (w 0xdec1ba85911016 0x2e6e2e485ac8677 0x29ec37a880f032e 0x128c25088010d62)))) (q (q (q (w 0x2b3c1db8483093a 0x1c4419d87fd07d2 0x1fe440286cf0db2 0xd7c19e84411006) (w 0x165c4038389101a 0x202c48a881106de 0xdd42ca88090b22 0x17240e3433b86f6)) (q (w 0x1ac453d86ff101e 0x127425184a11002 0x110440187f9100a 0xe24406835f067a) (w 0x20441b78597100e 0x20242c8880b122a 0x1c6c1bd83750b2a 0x17245a944a18676))) (q (q (w 0x200453d880f0b4e 0xcec39584a1172e 0x203419e8441100a 0xdbc2cb88070712) (w 0x164440589151022 0xdec1ba85951012 0x5a446d87348677 0x1fdc3a086390536)) (q (w 0x172410982150ae2 0x11cc40787630b4e 0x1f5419e880514f6 0x165c4038389101a) (w 0x202c48a881106de 0xdd42ca88090b22 0xf1c3a044a386f6 0x1104255821509be))))))) (q (q (q (q (q (q (w 0x172425188010faa 0x164440589151022 0x20241c4880d06ea 0xdbc2cb88070b2a) (w 0x4841714b5386f6 0xb9c17a87f50f0a 0x1fdc0b6868f00fa 0xcec10981fb0ffe)) (q (w 0x1d8c3fe85a70ab6 0x11bc23285270a5a 0x20045a9880f0be2 0xdbc19e88050946) (w 0x20443ea8597100e 0x20242c8880b122a 0xcee1bd83750b2a 0x18b42cb89e1100d))) (q (q (w 0x202419d84a10ffe 0x23a405b44a18b2a 0x12a4253816f078e 0x1d8a05bc5910b2e) (w 0x2dc400847311e2 0x84c10a87f70e82 0xd7c22088030ff2 0x203c2e4833b0faa)) (q (w 0x202c48a88110942 0xe2440683750b22 0x165c40385951012 0x6ba05bc37b06de) (w 0x1fea0d7c01903fe 0x127436040b7816e 0x127c566433b8b92 0x12860038b948713)))) (q (q (q (w 0x1ff429c88e10e79 0x20142cb8b97100e 0x2e1451e44a38882 0x1f9429c86111452) (w 0x1942308c9150aee 0x1fea307c5a70c1e 0x1ff4360c49d172e 0x15e453d873d1002)) (q (w 0x201430888110c1e 0x183e4068b510882 0x127438f8b970671 0x1fda049c5c90126) (w 0x5b419cc7410446 0x1ff422e876302d6 0x237430383650126 0x12ac31c84df0e62))) (q (q (w 0x1fe4402849d0676 0x172422088030f4e 0xcee27688008127 0xd2440884170126) (w 0x20142b885790aee 0x20345a8854d016e 0x126c24e833a8127 0x159c1bf84830677)) (q (w 0x12ae1f485ad09e6 0xa7401680af01ed 0x5d432b80bd0772 0xf9c128843f023e) (w 0x16b42d783e107da 0x19e4345866b032e 0x1d8c5a087030e0a 0x201453a84630726))))) (q (q (q (q (w 0x110440187a70ff2 0x172431e863903ce 0xf2c1758338805b 0xf9c128811f02ea) (w 0x65c2d685af07da 0x2d0438186790d16 0xb440084df0736 0x2ed419d86390c7a)) (q (w 0x1cb449d84ab0ffa 0x19c433186d90e22 0x1c9438d871d0e46 0x200c3fc85c90c0e) (w 0x16645a8854d0882 0x143c2d38531101a 0x183c40780930a92 0x194207bc0b7100a))) (q (q (w 0x29344ad86c9176a 0x24c07b88110fca 0x2dc402860f101e 0xf1c3fd40f796a2) (w 0x1fdc26f82230e82 0x18f401682eb1002 0x1c44396893b0676 0x1c8c33886630db2)) (q (w 0x181c392871b0e3a 0x169c2a485310a1e 0x201430280930b92 0x16642a680b70882) (w 0x1884408864f101a 0x2d4407b862f0fea 0x127425187fa805b 0xb440784611002)))) (q (q (q (w 0x3dc3108811101a 0x1b04408402d96a2 0x165c3fd411f8c42 0x1a429c8175900e) (w 0x47c400846b14f6 0x20345a88441100a 0x47e01687fd01ee 0x43c3fd83b70911)) (q (w 0x65c04786f50cb2 0x10a42d685b10026 0x1b3c36c8711159e 0x14c428786070e36) (w 0x24c2e485a70a92 0x1ff41f4811f101e 0x18bc40887f5005a 0x1fe440280f70c42))) (q (q (w 0x153405b84410f4e 0xb3a009c80d16a2 0x104417584950212 0x75c1a487f5082e) (w 0x146c2b482210396 0x201410987f70ca2 0x165c403862d016e 0x1c9433185a10faa)) (q (w 0x14c422085c90c0e 0x1f944bb8a4c805b 0x19f44b7408f8c5a 0x1e0429581af0356) (w 0x10442488b5d0aba 0x169c2bc8349082e 0x165c40387d5005a 0x23c408862d101a)))))) (q (q (q (q (q (w 0x2d4400987ff0c0a 0x203c4928805016e 0x1fec2cb880713c2 0x2d4400987ff0c5a) (w 0x106420885ba8027 0x13dc1108349005b 0x1f52047c6270bee 0xd242bc89a503f6)) (q (w 0x17dc27b852f005a 0x2014009862702ea 0x202a009cb51016e 0x4e009802d96e2) (w 0x1244179842f0ca1 0x2dc402862d011e 0x16444058597100e 0x10c403d8484811f))) (q (q (w 0x12741f08b8f0ffa 0x152049c4411002 0x2d9449b896f03b2 0x17f421f80e501be) (w 0x2e5c1dc87fd0f0a 0x198c36c872d0126 0x137c37886e70dd2 0x20341d583bd093a)) (q (w 0xd0c04787ff0aea 0x26743fa88050fe2 0xf3c40083a90742 0x110400985911016) (w 0x23e2cb88070faa 0x204431089e11499 0x20143f88575011e 0x16444058597100e)))) (q (q (q (w 0xbac351408f8026 0x17f45cb87fc8127 0x12742ba8651101a 0x20442cb88070882) (w 0x10642c8880b147a 0x1fc405b808f0692 0x1fda07bc8050026 0x182c14d811f8426)) (q (w 0x20342e483e90306 0x202c2cb88070bee 0x1fd20c1c7d50b22 0xb9c1758147022a) (w 0x202c55b829b12c2 0x12943c2811f0b22 0x194440681830b92 0x203c3fe87630aea))) (q (q (w 0x20042358a75157a 0x124440887ff01ee 0x4c3f88441147a 0x16444058597100e) (w 0x104420c841b0faa 0x201405b808f0692 0x60e24e8b9681ef 0x2af422e88010ffa)) (q (w 0x202a0d7c441100a 0x1f54128c5910426 0x1fdc55b8a8a853b 0x110440785c9053a) (w 0xa763b185911016 0x11ac19cc21507b9 0x20343ff81af053a 0x189c31688110fea))))) (q (q (q (q (w 0x4c07b86210c5e 0xd243ea85911016 0x3de40280b7011e 0x80c2b285a50a55) (w 0x4944b781ab00ea 0x1fc43168b5d092a 0x202c2cb88070026 0xd2420887d50b22)) (q (w 0x3dc40280b7011e 0xe3c0288aec8027 0x4e04780f70026 0x18bc047c1d705c5) (w 0x2d4400987fa81ef 0x2b2c0d982028027 0x137a0d9c1d9035f 0xfa44d7433b893a))) (q (q (w 0x105c53343cb959e 0x11ac0348a7a87db 0x2044310864a885f 0x1abc194893905ce) (w 0x1fd40b784e50de2 0x84c4ce87410fee 0xef43f883a107a6 0x1f5422085791662)) (q (w 0x201c29c842f1002 0x20242c8880b0b2e 0x117640287fb0b2a 0xce4598855f0405) (w 0xd6c588801b0042 0x14e4217845d0e7a 0x4c05b88050be2 0x165c40385951012)))) (q (q (q (w 0x1fec3ea85911016 0x75c08a82e288bb 0x1fd43c284a38c5e 0xca449c82e705ea) (w 0x5bc27286f10d5e 0x8543fb8741078e 0x146e40884ab8426 0x146a2aec1a10a51)) (q (w 0xd2420b84190d1a 0x202405b8441100a 0x1f542c8880b0b2a 0xe4408451b8ff6) (w 0x164440587d50956 0x11e421985951012 0x117428d801309b6 0xd6a219c4410ff6))) (q (q (w 0x2dc32885fd1212 0x4c3fd8597100e 0x25fc0b48ad08957 0x118c21a82eb0ec6) (w 0x1ff429087f70e82 0x2e1c0348213042a 0x1fe44028343079e 0x4c05b84411006)) (q (w 0x203c3ea8597100e 0x202c219880108ba 0x1884408864f0b22 0x189c406862f0fea) (w 0x1654404862d0ffe 0xa7457840138ff6 0x20340098349157a 0x18bc31388110fea)))))))) (q (q (q (q (q (q (q (w 0x202405b88050c42 0x10cc400845d0b2a 0x55a009c4ab0ff6 0x104457740b7822a) (w 0x13e42e18602853b 0x252424144338c9e 0x8f416f445d89c2 0x49c091896e8957)) (q (w 0x15a41d2838e8a37 0x157e32785218ade 0xcba250c8050941 0x1846183860f8562) (w 0xb82335c2110fa9 0x17f44bc4671848a 0x290440746798be2 0x10f233ec455088e))) (q (q (w 0xb7a345c1590036 0x182360c2e30146 0x7de0a2814703ee 0x1b2615882b70941) (w 0x16d62da84150bd1 0x1c0e31189770929 0x16ba23bc4770c29 0x2cfc21e4705845e)) (q (w 0x5c0be471f886e 0x18c43d24723813e 0x1e964fb85ac8e63 0xe4420b862d0929) (w 0x285c19443918692 0x200e12c831e8f4f 0x2552470c9e70879 0x27c0be48e981ca)))) (q (q (q (w 0x24261fe8a6491e3 0xfec2dd825b0b89 0x16ec12385c48b77 0x754097424787f6) (w 0x126455383908b77 0x25260d482868723 0x25fe0bd81790405 0x25924cec16d0edd)) (q (w 0x58c19447b18f62 0x4a450749af85d2 0x26864d082cc93ef 0x283e3b680df0ebd) (w 0x16c2123c629048d 0x27344574a41845e 0x2a2e117826e94cf 0x10fc21d801b14c5))) (q (q (w 0x6400d852e94c7 0x10ec1aa8390956f 0xf2442e4391887e 0xfdc20b843a8793) (w 0x38c06e892e95db 0x101c209849695df 0x2407547318e62 0x38c4784af18006)) (q (w 0x101a5a0c2870506 0x3444aa4b538826 0x12f437e870296bb 0x14e429444bd867e) (w 0x172422a865e8dfb 0x1c0e12c824c8cbf 0xe962b483a50add 0x1ada5c3c4ad09c1))))) (q (q (q (q (w 0x2e3e456800b000e 0x2e561058205000d 0x207c00580070f55 0x4ac31882e4972f) (w 0x2e8e03a81589743 0x4944c44ba581a2 0x2ebe1f48acc974f 0x1f525cbc00d172d)) (q (w 0x18ac1254bb7840a 0xb8a125c2e305ba 0x104c2044bb9824e 0x344a94bbb891a) (w 0x2ef641b80070016 0x6225dfc07512a5 0x5525e0c07300ea 0x1cc5df4bc381a6))) (q (q (w 0x1e8e3d1860a977f 0x2f16091812712a5 0xd6a5e3c5ff0a5d 0x28c4f24bc9819e) (w 0x14a25e6c2891797 0x97416f4bcf89ee 0x2f4e18189be97a3 0x17a25eac4130809)) (q (w 0x7440f04a5b94b6 0x7c417141d18406 0x95c5e84bd7839e 0x179e52d85e697a3) (w 0x296e1e383cd10cd 0x2f6624e849f0f41 0x5625edc1a70405 0x5843b04bdd81ce)))) (q (q (q (w 0x11543b74bdf8f06 0x13c5094be1911e 0x13b41d5814c9427 0x48c4ee4be38992) (w 0x1c4039800e93bb 0x1d40ad4be580ea 0x17243d14be781ca 0x2fae073899497d3)) (q (w 0x2b32290c62f0a41 0x1bc4ca4bed893a 0x5525f7c0e700d6 0x18ac3384bf181ce) (w 0x1e4425688908ce3 0x280c4344bd997b2 0x55c02582e29407 0x2a5426c4bf3824e))) (q (q (w 0x1c8c1704bf589d6 0x27c125472382ae 0x1b4c5624bf785ba 0x1be633f86f88da7) (w 0x80a391cbf30e45 0x161a16dc65105b6 0x191c0eb8bf3875a 0x9845e88bf98c92)) (q (w 0x2ff60e180fe97f7 0x1825ffc12702ad 0xebe0a18147075e 0x23d2290c1d70a41) (w 0x7447a4a119422 0x300e03a82029803 0x99a219c5f70865 0x14245884c058156)))))) (q (q (q (q (q (w 0x275a603c5070682 0x1362511c0091446 0x274a26cc33d067e 0x136454d49d397b2) (w 0x75c2fb84f89813 0x29436085c30b7e 0x1922338c6710c56 0x9843238bf397e6)) (q (w 0x2bf624d8afc9817 0xbdc3128bfb065d 0x12362468bd497f7 0x2f561e883d70691) (w 0xe9c4ad897709a5 0x2c6a606c41d173e 0x2c6e30b861906f6 0x17ac20c833f1639))) (q (q (w 0xd0c1ee4b1d9636 0x30461e284e2981f 0xfaa609c0310201 0x28f21f5c33f151e) (w 0x192a51ec57716ee 0x13a25bbc647181a 0x15dc3234c0d951e 0x193c12e8616982b)) (q (w 0x19162ef86450c9a 0x2fd21ecc3d90691 0x125260bc4eb083a 0xd7260cc1210c62) (w 0x306e2048bad000a 0x14a260ec37b0a95 0x112c3e24c1f8a82 0x308629f83488f8b)))) (q (q (q (w 0xc6618c81910635 0xc4e5cf83130c99 0x1c7a18dc9d10fc5 0x152a010c0030042) (w 0x5e45a0471f86ee 0x1114225877093a3 0x1df4223889e9847 0x11543b64c259846)) (q (w 0x3745e64c2790e2 0x13ac1bb8af4979b 0xf7a57ac4ef152a 0x5e2614c33f0686) (w 0x21fa615c1250252 0x2162612cc25184e 0xa0a616c76b088e 0x26544974c2f84b6))) (q (q (w 0x12dc1c584929863 0x10dc1b88b048717 0x1dec223889c8927 0x30d61bc80349867) (w 0x30de19e8abd1285 0xfa456289ed0b65 0x30e606f897e93db 0x193c0ad820105c9)) (q (w 0x30ee06e823f050a 0x1282363c6890d8d 0x245a61ec217043a 0x29d42774c3f8976) (w 0x8a42e382669883 0xb3431e80ab8156 0x19cc34e872d026a 0x178c1a4413585e2))))) (q (q (q (q (w 0xba40b3894e9887 0xfb622f83ec929f 0x311606580d112dd 0x291a522c5071489) (w 0x141c27d4a478a0e 0x13f60fa84fc89f7 0x2eea14ec4310539 0x39c5774431814a)) (q (w 0xa9e15386c895df 0x309a33cc5ff0cf1 0x34c62246c99846 0x1c5e30087169777) (w 0x1c9a3f5c62b0fd5 0x3445b74727801a 0x28f63108a3c9847 0x234a1f7c37507dd))) (q (q (w 0x17e412348d38682 0x2c8e2f98b22848f 0x1f925dac5f31769 0x1438347e58c42) (w 0x14de28285368e0f 0x1ec222dc33308b5 0xd1c25e47b18c02 0x2fee0c88bfa897b)) (q (w 0x2c6a57ac50915e9 0x59c5b64b1b939a 0xc4e0c9831296db 0x2d1a511c1251445) (w 0x9143384b478bf6 0x19c62ff8706848b 0x12f22ddc0090b75 0xcf429d44bd8c46)))) (q (q (q (w 0x94e0b682528a77 0x16f2383c81f172d 0x2dfa2dec7c90bda 0x69c38045ed802e) (w 0x2e5e17a89de96ff 0xc1c0598111075d 0x126c24a43af8012 0x127c0858bae984f)) (q (w 0x2d160018b44988b 0xf1c3ad4c4782b6 0xf1c3c64c4990da 0x29ec2774c4b8e76) (w 0x2aa606e8aa8989b 0x2c92627c12513c9 0x314628383450a16 0x6c2385c5fb0e15))) (q (q (w 0x3be0c6825901de 0x1c0a0d8c35d0879 0x5c14382810bf6 0x4444f24703800a) (w 0x17d40d48b1a98a7 0x374121828898ab 0x31660b0878898af 0x33e29480cf0a95)) (q (w 0x322a5c0dd02f5 0xf044f24aa99552 0x44c0ab43c181ba 0x56262ec07318b7) (w 0xf7c2744c5f80e2 0x318619f83430826 0x15a42b3805303b9 0x2d040d3817883bb))))))) (q (q (q (q (q (q (w 0x374071897e98c7 0x185a633c15918cb 0xf243a64c6984ca 0x2d605a814c8793) (w 0x1a8a4a4c5ff1291 0x7646334c6b85e2 0xe942c54c6783fa 0x344bf458b8ad2)) (q (w 0x82c5ca800b18db 0x343614c6f840a 0x31c645780070016 0x2a0a5e4cbc90a5d) (w 0x2b144384c7380e6 0x1cc0ac4c759106 0x31e61c1848898ef 0x31ee43e85c91101))) (q (q (w 0x2e7263ec60114c9 0x179c0794c7f8c02 0x132453a40f38b06 0x22b42e488b09903) (w 0x17245c74c83915e 0x2c00686c312a2 0x15a2641cc83000e 0x5fa642c62f03ae)) (q (w 0x141c003800b001a 0x17fc0d480ce990f 0x322e11a87269913 0x2312646c00d02f1) (w 0x223a647c8c90b92 0x2232648c79f094a 0x203a649c79d094a 0x325e4068c958b92)))) (q (q (q (w 0x326617f823505b9 0x15a264dc6250c8d 0x6446054c9d8c5e 0x179c64d4c0b8c9e) (w 0x10fc1b78a6e993f 0x112c5624a6f8876 0x18945f98c9a9943 0x327c53c85e897e7)) (q (w 0x186a53ccbf30c4a 0x32625f9c37706ea 0x2741424c99823a 0x8fc16f82dd0c9e) (w 0x29e40fa8c9e9947 0x162c0fa856894f3 0x25960708964993f 0x32962ff81a90505))) (q (q (w 0x329e27089230d45 0x32a627581c30281 0x2f22655c0e71291 0x193c656c6710352) (w 0x193c5804caf89ea 0x32c611782709603 0x32ce5e881c1190d 0x32d615182ad190d)) (q (w 0x32de312830105c1 0x2c563158b1515a5 0x283a65cc46109dd 0x1daa507c42301ca) (w 0x343af4cbb8b22 0x1dcc00387730016 0x32fe3118648997b 0x3400580070dc9))))) (q (q (q (q (w 0x1c0bd4cc19152 0x1c3da4cc3801a 0x3316430800d0016 0x28da663c2370505) (w 0x189416f4a378c42 0x127c3dd4cc985fa 0x2552665c6bd12aa 0x3336005800d000e)) (q (w 0x333e35e8165001d 0x33460b281610e71 0x82669c2130001 0x2c00740218c9e) (w 0x333644a8ccc99ab 0x2c00680070d69 0x345c74cd7914a 0x2a9c5378494971f))) (q (q (w 0xdd44714aa787f6 0xfc0e648e386da 0x318a66cc2cb059a 0x10642f24cdb81ba) (w 0x17961f48a408833 0xb342d884810c79 0x120634e870f0e5a 0x11d430c8af50c35)) (q (w 0xd257ac64f1483 0x1852041c3790106 0x305a66ec50d0a12 0x331260bc4eb0c82) (w 0x121a15dc2b50576 0x163443d4ad595aa 0x552670c87919bf 0x129c3584ce395de)))) (q (q (q (w 0x3396089892e8d63 0x33940ab4ce7974a 0x1c8e391815499cb 0x1ac2674c38d0add) (w 0x16a458c46b18952 0x33b603880b699d7 0x4466c81810339 0x1a44658822f1516)) (q (w 0x440ce4cef8d36 0x33ce08c892e99e3 0x1c1267ac1111311 0x55a382c87d18f6) (w 0x12742714cf780e2 0x2ade55b8bc899f3 0x2a4a67dc4ad0f1d 0x48c4974cfd8226))) (q (q (w 0x340629c8aba99ff 0x307a681c4750c31 0x195c5d84c1f8342 0x83c10487b89763) (w 0x1a043438cee9a0b 0x2f52677c03f0cb2 0x13bc683c4eb098a 0x342e2ba89c69a13)) (q (w 0xb2c046801119dd 0x1a6c6588a8b059a 0x8bc19386a70d22 0x34364f0897299df) (w 0x6760ce86f90a01 0x28ca37cc6a91215 0x1c1431d81cb09e6 0x1a74387872d0596)))))) (q (q (q (q (q (w 0x19444ff89f90df2 0x21f411782eb0c6a 0x342c4e38d0d0a1e 0x27e641887fd10f2) (w 0x1c3c16585590e09 0x8bc14a86f90d3a 0x194457f89e913fe 0x1ff44fc859310ee)) (q (w 0x1be641882eb0c6a 0x58c3b68cf50f1d 0x1cc3a4892f02d2 0x1db2382c07100ea) (w 0x32c56449f9974a 0x17143e484049593 0x1be637c8818880b 0x21dc3e4c59310f1))) (q (q (w 0x34362c988769a17 0x343e43c859510b1 0x155e31f8557090d 0x1e3a688c6271a1d) (w 0x5a40b1876d19ce 0x1c140ac8157013a 0x344668886f899cf 0x33be2ca859719dd)) (q (w 0x1a6c6588a210599 0xbac19386a70d22 0x2162689c87d045e 0x345e43d8d158b22) (w 0x21bc24e89c70d1e 0x18b46874d1985d6 0x1db457a88711a32 0x344c14589730526)))) (q (q (q (w 0x24ba689c7fd1062 0x32c4027829313f2 0x1a7c0cc86950406 0x42404e82cd1346) (w 0x1c140ac8157017a 0x344443e822f1a26 0x1ff441882eb0df2 0xc2c3dc46959032)) (q (w 0x163443c4307860e 0x1be61e68cf88617 0x1a544fcc2131a2d 0x66405e89a28d2b) (w 0x1f9e15987e699f3 0x25ca688c59110f5 0x2bfc4e34d138bde 0x346610a87489a2f))) (q (q (w 0x171c4fa4d1b99ce 0x347e2c788769a3b 0x3382690c49f1659 0x1ee22f0c2090bc2) (w 0x21ec43c820f147a 0x17862f085910b2a 0x2162670c61f1a2d 0x33be3db884719de)) (q (w 0x5540ab80cb1261 0x102c23584ea9263 0x17862f0885888d7 0x345e5648ba519c9) (w 0x178634a85e11101 0x24c40398111125d 0x21e2498cba51a2e 0x271c2ca85f10072))))) (q (q (q (q (w 0x106c0a64d1790b2 0x13b45ea80871a47 0x11b45ea408789d6 0x21c4692c4eb09da) (w 0x33bc68b89729a4f 0x1e3c17486951102 0x21f43fe88310bc2 0x33844404cef9032)) (q (w 0x1db2670ccef0d2a 0x57c0b387491a4e 0x20c443a8ce119ce 0x4c22f0c5e10f1e) (w 0x55c04e892115e2 0x256c25c8c5f07ae 0x178434a888110ea 0x304442c4ce180e2))) (q (q (w 0x21e458b8d0c99df 0x150c3dc89150bbe 0x21ea68bc209041e 0x30941de8d1719de) (w 0x24ec27084e30882 0x2e7c24d832b0d5a 0x132c438816d10ea 0x1db414989310eda)) (q (w 0x20c42f087fd1262 0x1bc2677c6951102 0x14c0f048db91b6 0x1d241e388589a2f) (w 0x178424d894f042a 0x2064677878f10e2 0x2a7c5294d279062 0x34a630f862310fa)))) (q (q (q (w 0x349c43d83c510b1 0x178424d8871129e 0x20c440c8cef0f1e 0x66c29981b89a4f) (w 0x9632b8655004a 0x943428d0d0399 0xd8443b887f12e6 0x8b401d81e315fe)) (q (w 0xb3409b887d0456 0x19cc6948a53059e 0x1a9c35486ab0d36 0x2a7c3a48163135e) (w 0x211c69384b919c2 0x22043fe87b710e6 0xba42f0849b0d2a 0x20c440c8cef0f1e))) (w 0x4b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,14564114486),(16,1130522268155568263),(18,7896071256942939856982),(19,693282995252667918627511648273),(20,37782510941183410327478304),(22,16107618358),(28,16980558059),(43,1121529912375042229),(50,16779256051),(51,103367400792108542938767439),(52,72846451646456524242059469),(61,1228827),(62,5050916748228279694518374927654944),(64,900812294048522374),(65,941344690694856838),(67,8412728728486610706577),(68,75566497793053147725512842),(71,9224430486133851676826),(72,846853145309220565352855535686),(73,114852565094406981989965883),(85,6936804533559882047509),(90,8117414168678488023180),(91,12550643854),(96,6369285755799394025239218410192955),(103,74962477695182193261084838),(108,3579082729848245280797),(119,467996952189899595032875417734),(121,626473226892803397595906343085),(123,1058449279075868826),(125,8117544759873340907660),(143,1085467577498992694),(151,75566792792319196128297106),(154,69289822828910869351608530264234631194),(160,8154433764214355206280),(186,15436529718),(188,91819019944070),(189,94018043199622),(190,98416089710726),(191,124804368777350),(193,37783175050993312446734415),(194,92918531571846),(195,95117554827398),(196,99515601338502),(203,194620672491619),(206,33853797224871842992676870),(209,1107986124989735047),(215,8486322025257252274310),(216,74357424381469331073187974),(217,71032878224384719387189382),(219,1715924790516842528),(222,619044377583702044082964185300),(223,136355079839911),(227,931039717331005828323848421448),(230,1342130966025822218),(232,6862977020473640075402),(238,75566571647587284057178284),(239,1053937981860438154),(240,8633913992245169733770),(251,66498447057536491931697290),(268,1139543212648243401),(272,1085496717980950733),(281,13429734148749316948012),(290,9003105586046356021395),(291,73450582456316567458594962),(292,1089973376620331187),(293,56826413423925238221193362),(294,1089973376486105234),(296,869294795385331766),(297,4464548965583463874585),(298,126034796609696959604080660),(309,16510705883),(332,129208120205527),(334,119861331779735),(339,869296444452053046),(341,15052993570294320398402),(349,1121498023584800846),(352,1116998273120780440),(354,3449203),(365,9076640353613826449550),(377,75566792940958327749902538),(380,15101263965),(387,7896075762190894997590),(389,128657222672470),(393,9335151509361906786461),(396,1135012671898730652),(397,1117015867252916313),(401,8929282601297611768013),(406,8523422688884410474671),(412,8892339564757191819439),(413,12987070831177367224400),(425,846849518089030855946956030024),(437,127243279833567804797796360),(451,12175328513094859710474),(452,29319808829438021958082586),(453,8302021236950171861131),(456,41543364913038334341374276187655946378),(466,1126029114627170474),(471,7121258458552978268304),(476,940939013525403965817992208413),(477,14429692051),(479,1026944424864219289),(480,135252279746707),(484,1008885488952279121),(485,34760011924706101771681818),(492,8892357580805304320145),(498,1085492869623152855),(501,76171219020334487710736585),(502,8412728729038447386839),(503,9076888075236120600777),(504,9224430503728185032843),(514,619044377546731990343564542098),(517,1085492869623152852),(524,1135043461982863577),(535,75264524660127665212891353),(536,133055739748507),(537,5030649197838462411066895628681394),(557,262473514573395310948597170186),(558,29319845736440270149992480),(565,1121528813669064924),(567,1121521666105114777),(571,623997044508990752148858577112),(572,1117015867454570701),(576,1032479775976032695517148831794),(582,995413179554291858),(585,9076847549436611190994),(592,819754099772031030),(593,1058449279075868829),(597,9224466514930870689962),(601,8929264583050610270409),(606,1139531116543705242),(618,1135030266232520860),(619,12987016787981636993041),(620,1135028616763613340),(622,619043168288843961339609776332),(634,16242262243),(636,15705358563),(637,16577749207),(638,15906717905),(640,13282160193960348811304),(653,842273196279382070),(656,8670987648018593210506),(667,297140974714950986839901093940),(669,76473487400253688167137481),(670,1139543212648308937),(675,1080992019110232232),(676,74962293209726508034818248),(677,824252750187544710),(682,69293514628534381390676508779802746962),(683,7708172341677700124820318760296474),(686,9076843046387410395305),(687,9113750042584395628682),(698,16309379303),(701,9335178530961013186717),(707,1080994218401956012),(708,76171219020335037466517712),(709,76171551088751611135492266),(717,37783396492999085485949016),(718,93696068076206599713513494),(725,136902151209143),(730,1117028513717313716),(733,75566792792319196463841419),(734,623997346814250652546679341234),(741,13872496542212319518776),(742,9335178535360066453677),(743,12618009843415447429145),(746,129204361674891),(749,65289816507438526236926088),(754,111829918476942290041921591),(755,75567014414489848808702132),(756,1117027414004367540),(757,1135041812513849524),(758,1108003719927160967),(775,106115490029721),(776,106115020071065),(782,1121523865061097589),(802,9335174027362191507637),(809,2028448957264014187361744988487686),(812,14942159955973048975366),(813,15089733908562725388294),(814,16980533463),(815,309521584070576447955929595929),(816,2810167),(817,3547451),(818,1445753894462185570),(819,9224218816399394660499),(820,3219733),(821,106115087081526),(822,626472622208501129055070486728),(823,3449113),(824,1089998115900416135),(825,3416349),(826,3514653),(827,3547421),(828,1112516116586635318),(829,3187015),(830,9113511280876987007001),(831,3186983),(833,136904970133723),(836,3350827),(837,1108004270018576519),(838,1139544862318485724),(839,5050916748228279694518374927663136),(840,3383607),(844,3547447),(845,3383611),(846,3416379),(849,14020088512500852293692),(850,80273610948675),(855,3547457),(856,122408351372412926619615298),(857,9150454358654328406168),(858,1035908187906162790),(859,1089951383434608754),(860,1080944184179867760),(861,16309379255),(862,702641815480746012),(863,136902151209113),(864,1126003273486385299),(865,1116972981198831736),(866,3187019),(867,2711851),(868,1008923974476701785),(869,262473513392650549699564290058),(870,3187027),(871,3383639),(873,284755528881373903497283764246),(874,3514711),(876,3383643),(877,2332704912893443004169322554933273),(879,3514715),(881,136904970035415),(882,1053922586415644778),(886,37782916796570231252451357),(887,74357498236005666428141736),(889,11585118278274758623261),(891,262474119589653374185372729350),(892,106390084321065885076029457),(894,9187586566722344992934),(896,74357866968201516813566098),(897,57128607994349596349423751),(898,7895994672103331209249),(899,837768498281513018),(901,16980533431),(902,6789090952341408063631),(903,3416435),(904,3383667),(907,1094493471136735379),(908,16510771419),(911,1117024664621293736),(912,9076834030941080453273),(913,137451571470490),(915,1026919683100868776),(916,11806208973589243494429),(918,3416445),(919,626472622171585122908373622984),(920,5071201630088516470234298402881675),(923,1116998273120780461),(926,1121521666105204940),(927,916140615623211750071573831778),(943,684627416971264024),(960,9076843046387410739414),(977,36574286124867380446691360),(978,1697920838911410258),(979,2398346977998295793690),(980,6715303969448559853622),(981,837749804301860922),(983,968379483135492160),(984,69521167552049472674644102),(986,80273610948686),(988,963869287847886934),(989,981864992377716826),(991,123158255796320),(992,125903880405126),(994,4464634531228745654297),(996,128657222590550),(998,1163291),(999,623997044361412295409798979800),(1000,37782916774058281436413978),(1001,1135006073687965820),(1003,9076892577736235860115),(1010,9335137998015148269772),(1011,136902151151773),(1013,1094477525197996179),(1014,1026942225236975816),(1016,125359158403281),(1025,9298023808193931870364),(1128,1884273),(1129,76171514222288910778302665),(1130,16108011694),(1131,9150621011629736509529),(1132,9150666047626010296409),(1133,194068164837408),(1134,3449209),(1135,3088705),(1136,609139647384242586384453517458),(1137,1094495120404390089),(1138,8966176068551893532811),(1139,1282437145588709876344517400990511179273355296),(1140,8265109701964690702432),(1141,36574286124865180886564896),(1142,3088695),(1143,2892091),(1144,98416425255046),(1145,9187586568371612352713),(1146,1058448728514674830),(1147,8855419025868775497821),(1148,8855139778499468304443),(1149,1204366),(1150,12987016787981636935697),(1151,139104932946151),(1152,16108011627),(1153,1094477525801844870),(1154,118209782169742),(1155,11437526296992653131814),(1156,74357424394980126599831686),(1157,1441220604597854264),(1158,1108003719860527254),(1159,837771247731761298),(1160,2629947),(1161,8154325639884241059904),(1162,1139543212648366288),(1163,9224398981279640150170),(1164,9076843046387410460847),(1165,16778977463),(1166,9335178533710799323338),(1167,851266649557827642),(1168,123709018415257),(1169,3121505),(1170,16779108567),(1171,14429659278),(1172,14429667481),(1173,11806479192865622130720),(1174,84672663699510),(1175,963850593868234838),(1176,963866538062061654),(1177,1013428123927216264),(1178,1134987380043858044),(1179,819735406127923254),(1180,1441220604597854240),(1181,3514721),(1182,2892097),(1183,1445708812874547232),(1184,1121520015226888345),(1185,132506252411081),(1186,37782916774043986845720608),(1187,37783396492986988710068253),(1188,1040432681274695830),(1189,2842939),(1190,4612208486017445355549),(1191,3579082725450198769693),(1192,1134987379708313724),(1193,864771402066083904),(1194,1008886590141939808),(1195,837755852756664378),(1196,9298028310144627409052),(1197,1139536065151606984),(1198,1139548159443738797),(1199,7822338331537795268742),(1200,36574286084320138514333728),(1201,2629943),(1202,968375087236792467),(1203,623997044508990749949029916873),(1204,139105000005852),(1205,3449175),(1206,3088727),(1207,819735405792378934),(1208,869295343665315976),(1209,9150548936445525671993),(1210,9076838516396282732694),(1211,1139536064883155144),(1212,9150593984536427307062),(1213,2892119),(1214,963876435813646394),(1215,788210208669253766),(1216,14315123807345938333762),(1217,139105000005820),(1218,16107700288),(1219,11745312907),(1220,10336018579),(1221,12550611091),(1222,16980558011),(1223,3579082729848245288992),(1224,120409073827982),(1225,9076784491345178968211),(1226,7932924192900087103622),(1227,102814740168794),(1228,96217603424395),(1229,102816082477195),(1230,8043465016613079097377),(1231,16980558043),(1232,18136064262251954405949466),(1233,18136064257745605194104854),(1234,1094504467595583658),(1235,14698070163),(1236,68010231755555856700014646),(1237,3416411),(1238,2842967),(1239,1441187618846122001),(1240,138551418126448),(1241,12987052816778589241376),(1242,1013416031312617608),(1243,9076843046385531412655),(1244,1040432130981970062),(1245,1134992872366907451),(1246,8929061886975671803965),(1247,75566792796825545340256426),(1248,9298212941231439749181),(1249,95667310641286),(1250,121508115734677),(1251,15436791894),(1252,1126035163082170578),(1253,16108044391),(1254,136905708314808),(1255,16108044462),(1256,9076626847211648532614),(1257,1135030266030686301),(1258,238048629981240),(1259,9224425999578197868682),(1260,864792844959056016),(1261,10067066958),(1262,14429937811),(1263,37783211921949166198521888),(1264,16779256039),(1265,9224362949183616008339),(1266,12282183827),(1267,1089990971155439762),(1268,135797337276502),(1269,1126002723596443802),(1270,34760233285634986286137366),(1271,14698602643),(1272,1445688469694595098),(1273,19647258443769736931311642),(1274,1693481561117065272),(1275,1008926723457204320),(1276,117660697616470),(1277,977373487780929670),(1278,10335936647),(1279,135797739929686),(1280,9150639008432972570679),(1281,1135040155125456974),(1282,1135043453391888462),(1283,136905774481494),(1284,14698127502),(1285,12953518141),(1286,13651153631026661179442),(1287,968357492902936600),(1288,1058448728514478215),(1289,69519950030899164897984651),(1290,1116976274834137143),(1291,1445688469694529562),(1292,1121523315305275561),(1293,6863008486290155315225),(1294,14429569159),(1295,135797739798606),(1296,221207),(1297,137454658740371),(1298,10335928343),(1299,9187573055923462799573),(1300,16242229475),(1301,3121467),(1302,1121531563320475817),(1303,1126029114626760843),(1304,1112518315744649355),(1305,1126029114626883693),(1306,1126029114626662539),(1307,1139543212648317098),(1308,96216797241383),(1309,6957492967278382196123699555794976),(1310,1139543212648267957),(1311,1112512261316673590),(1312,1121531562246471833),(1313,13651108582383788974135),(1314,16712130787),(1315,16577749175),(1316,12282085511),(1317,1139548160517701813),(1318,76473782579687914745856205),(1319,8633913992245169840270),(1320,80273879416966),(1321,11585073225236054728730),(1322,16308986039),(1323,1085497268072218825),(1324,1121523315305160857),(1325,131947905556497),(1326,2028463815567242959403672777801746),(1327,14020088508102268911676),(1328,9150449786876590481433),(1329,9076834030390988685455),(1330,9076834030390988685446),(1331,135255299653752),(1332,7084252354570109820987),(1333,123709823836373),(1334,96218408665227),(1335,74357350617011035043365014),(1336,74357350617011035043405974),(1337,1103507267595632840),(1338,1026944424662982860),(1339,864795044787683484),(1340,5132068674705845428627354439606452),(1341,1121521666642092236),(1342,76473450479742294387597524),(1343,1026944424931451080),(1344,13872496542762007986201),(1345,14698004619),(1346,616567892894588977933727752392),(1347,16617114724944771795730637837180223498),(1348,1062978719843958971),(1349,11437499272096421175334),(1350,609136019315345003808002588806),(1351,1085492869623087313),(1352,76171514222288910174322900),(1353,10335953035),(1354,15101264077),(1355,1117016417008984216),(1356,9224466514380846350490),(1357,15101296841),(1358,1139548160517677269),(1359,8043744272225300602907),(1360,1094477526070509718),(1361,16779206871),(1362,1108003719927636118),(1363,619044377546740998092642009238),(1364,74357350450360254094180499),(1365,123708816728209),(1366,9076640358011872919699),(1367,1108012515953549478),(1368,9187586557925178097814),(1369,9224426000128558121164),(1370,11806479192865420607517),(1371,9076838540038198575247),(1372,1126020315983863986),(1373,1121530463204991160),(1374,1026944424662892697),(1375,1441218405574377497),(1376,16980533479),(1377,1126034609567867050),(1378,12618090910408166268950),(1379,1139544312227045589),(1380,86321931640974),(1381,96218677321870),(1382,29319845736440270149648410),(1383,12618090910408166268998),(1384,309521584070535900715876286496),(1385,75566940623010503427842231),(1386,27808651491857247890653210),(1387,84672462856331),(1388,1544765462205054998),(1389,783712103579754587),(1390,139101174431901),(1391,6973711528656550731867),(1392,16309379287),(1393,309517654397557380915957006361),(1394,16712098027),(1395,139103322202320),(1396,37782510927659966457446429),(1397,12013748371),(1398,9076793497994543677587),(1399,100615448510550),(1400,963870386017198219),(1401,1139536065151566024),(1402,1130540410768654489),(1403,72846340947973834312122568),(1404,34758831188952051053969430),(1405,10336018567),(1406,15100256345),(1407,16779206887),(1408,9261387053816065310918),(1409,1950088878576943126),(1410,9076834030941080535240),(1411,1089988771796639923),(1412,1121520017039089872),(1413,623997044508990752148120076468),(1414,1107986124989841558),(1415,9076843046387410460841),(1416,9076843046387410714824),(1417,8117522241875204046988),(1418,609139949910719279037230235802),(1419,1121530463808970968),(1420,74357866968202067710476454),(1421,75264709168105197135134887),(1422,41875732796355807458372374231394975911),(1423,1711502556964552764),(1424,37783211994024354570240032),(1425,9187514500331140169928),(1426,9224435015574619898060),(1427,15101239504),(1428,12282175630),(1429,16779255991),(1430,12765561280206010277917),(1431,1121523865061097655),(1432,1121528814205984976),(1433,10403102859),(1434,1228939),(1435,36574286084320138514137113),(1436,1044962120432017583),(1437,4464580488581832179744),(1438,596758433233301074223644999712),(1439,116009685147786),(1440,1107986675685179530),(1441,1108012508973162535),(1442,981886983818403975),(1443,133603012305043),(1444,623997044324487282064988283088),(1445,16309346523),(1446,9187573055923462873301),(1447,100065894080566),(1448,15704965174),(1449,1089992620221554834),(1450,209461327659064),(1451,1860037229746470938),(1452,37783396492986988710043665),(1453,75264709154589450182508744),(1454,8264830478787793731680),(1455,940909694565930950099722534969),(1456,76473782548158868056916172),(1457,16779108535),(1458,819741454247182390),(1459,2271899778577775247328590166507564),(1460,2271899778577775247328590166507581),(1461,132506990485703),(1462,563003285641371677),(1463,10067517575),(1464,12214738998),(1465,9150404751430072582169),(1466,9224430485583491883162),(1467,76473782525637020488368316),(1468,37782510941179012280967200),(1469,3039579),(1470,106115490046105),(1471,609139646203506830684535799943),(1472,14020088505352482938909),(1473,4611978784841578840090),(1474,9224435015574619922637),(1475,12987070831177165439005),(1476,1026944424931295389),(1477,16309346491),(1478,12986944727638820380743),(1479,8929251051358054056050),(1480,3579078226248617910301),(1481,1126002723327918234),(1482,1026926829993582727),(1483,37783211921949165929889821),(1484,1108004270019068057),(1485,13651153631026661310546),(1486,16510705851),(1487,1139536064882999453),(1488,120409074057386),(1489,11745280135),(1490,11745304711),(1491,14698094739),(1492,76473782579687914410311897),(1493,11806353092076122865689),(1494,74357867112334850120122566),(1495,284755528881373903497283764250),(1496,2271899778577775211286597128749090),(1497,1085494518957662409),(1498,74660061754821750357098696),(1499,106115087310902),(1500,1126003273486385291),(1501,84122774093878),(1502,864790096045736000),(1503,864787345521631296),(1504,99517547561103),(1505,12282183833),(1506,864793943195304000),(1507,1040455772025577638),(1508,9076838540038198575238),(1509,12282388627),(1510,135252212498579),(1511,9076892588182737838246),(1512,1126002723596443818),(1513,626473226671194738295756398762),(1514,1026944424327389329),(1515,1126002722925289626),(1516,1135026963334570077),(1517,824254950485901447),(1518,14429905038),(1519,783712107270774817),(1520,9150566928848098377817),(1521,1013422628717961364),(1522,96217066496016),(1523,118209245298823),(1524,309521584070576447957808644128),(1525,968374534997622918),(1526,37782510941183411468107802),(1527,968374534997680271),(1528,14429905050),(1529,1121531561172869304),(1530,9298172442927037055132),(1531,56826413423925238221193367),(1532,5132068673496845587823410407637163),(1533,9335133471323024957615),(1534,828755250437603476),(1535,12550520971),(1536,8670811983991209574535),(1537,96218677297287),(1538,9002857885867424759829),(1539,135255434240214),(1540,1135030815786868892),(1541,76473671863190273866014901),(1542,8892357587952868196564),(1543,1008923428546740368),(1544,12987016787981905813536),(1545,7969898747490334834833),(1546,9335178535360469491900),(1547,9261369030620590309532),(1548,990912328639144093),(1549,4990071994998603429497121143414984),(1550,1117024664621359272),(1551,9187586561224450891945),(1552,9187528014429429596364),(1553,10268844167),(1554,1117015867252736089),(1555,1126020317459988573),(1556,131955691233424),(1557,120407731691654),(1558,963853889651286094),(1559,9076901567341157327014),(1560,6752183951195412414550),(1561,8929233021562488823895),(1562,941344690761965702),(1563,1085492869622997145),(1564,7932888164652555518086),(1565,56524071293057989317181587),(1566,869294795721416758),(1567,9224398981279572533402),(1568,1026944424528707788),(1569,9335156008563756302517),(1570,284755528844466903999347687453),(1571,8043618171440029876359),(1572,1134986279256858705),(1573,702640713217220636),(1574,1121521666642018508),(1575,14698340499),(1576,137454725931226),(1577,12282208403),(1578,75264635363083714307678375),(1579,1108019111278198931),(1580,7084252339176946802713),(1581,10537255051),(1582,11745337483),(1583,11745280145),(1584,8855450584058294853776),(1585,9076626847213594755210),(1586,824254949210833034),(1587,129204898619563),(1588,9187586561771723751605),(1589,114852565094406981989916701),(1590,564555066033151200969620537478),(1591,1026926829993582734),(1592,1116991675178483832),(1593,14698274955),(1594,846818694760842776950768074774),(1595,11745280139),(1596,12765628834200420999194),(1597,9298249001915302977622),(1598,8486470663287281467526),(1599,129207046201527),(1600,8412728729038313152669),(1601,76171477310752275358351477),(1602,1062978719843836079),(1603,124806650757288),(1604,74962256293718160435437736),(1605,8412557571359201657000),(1606,68915413320611904489603206),(1607,9298249016208954138736),(1608,9150566931049000927325),(1609,8929206002164486258781),(1610,9150404784419448447030),(1611,9150675031733708955702),(1612,6899906541816393212043),(1613,1139544861982556347),(1614,1062978719843836074),(1615,9298285045013624406186),(1616,103367622207080622914215958),(1617,6936818046012461760659),(1618,1040432681274720431),(1619,309521584070576447957808676896),(1620,8302007716804031750297),(1621,1040449723772100783),(1622,609139647863907473545265340591),(1623,621519048367464258734650745007),(1624,11437499272096421175318),(1625,9224394456786942656682),(1626,1121521114201645228),(1627,1139513522210095258),(1628,136904298914000),(1629,10201473048),(1630,810742502202212376),(1631,1139544860909068476),(1632,1053941280395296874),(1633,8412526040113959207050),(1634,98967590600782),(1635,9076626847213997572243),(1636,1139516821147631786),(1637,67707889381477186628796509),(1638,1008905284121591904),(1639,47153494062834282639663137),(1640,684626314707345437),(1641,1974465),(1642,564555065922452710034360025104),(1643,1035926881885814886),(1644,94911671576630870917136428),(1645,9076626847213594796170),(1646,136905708314840),(1647,131955757506646),(1649,100615649837142),(1650,7895913608963064643670),(1651,7895994640765840269329),(1652,9224430507026720047243),(1653,74355800923858063028699251),(1654,102816082534545),(1656,1324114368224616471),(1657,64684431138816591129526358),(1658,10537345171),(1659,11745312913),(1660,50478224155869445255217178),(1661,7895909093815544946774),(1662,10537279627),(1663,7896048721899419648086),(1664,1121530463808970936),(1665,9187586568371209437337),(1666,1085485170021490774),(1667,8412728726288996737169),(1668,1026944424595398801),(1669,128658297241686),(1670,126458199367766),(1671,15705227350),(1672,131955757334607),(1673,74660135442699059968262201),(1674,14362222678),(1675,70729650663315482233585806),(1676,1085485169685217296),(1677,8892294510061300490273),(1678,1693488165703065656),(1679,126458199416918),(1680,12765583798204147130397),(1681,8117544790661948219532),(1682,1026944424863801489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66e353869b14a5 0x1924326862109f9 0x27e401241b989da 0xd8634e8a52804b) (w 0x29ea27eca7b1285 0x14ce27684ef0992 0x295a012c0250fbd 0xae468145e1955e)) (q (w 0x18fc2a988788cab 0x1a6c39686bb059e 0x59c55a86a70d52 0x1db4498878f153e) (w 0x21c4437849d04a6 0x1c64012881905d6 0x2ca232bc0250bf6 0x21fa342c76d0e0a))) (q (q (w 0x1bc49746578cae 0x1f7a34ac15115ae 0x277a32bc8810cae 0xbac43882530d0a) (w 0x2b42342c0251032 0x21c43b68c2502da 0x24c467d47b790fe 0x1edc3ef88710d0a)) (q (w 0xbac32b887d18f6 0x195e43f88191102 0x21bc3c781171259 0x271a342c49d095a) (w 0x1f7c01280d31292 0x195c145829b0eda 0x155c167465790fe 0x1a6c36c872d0f6f)))) (q (q (q (w 0x3462496c6a70d52 0x3044271887b078e 0x1ee2498c6ad1276 0xf624fcc2a3055a) (w 0x8244fc43d387a6 0x1ee4220805687b3 0x2064104820f0052 0x17d438c886f004a)) (q (w 0x195c4408871004a 0x86c3dc4a9f8fbe 0x8e4089892f0346 0x34c5a382850d2a) (w 0x1e3c3b68749055e 0x2a7c0b3816d02de 0x9432b85f510e2 0x297c35d88788347))) (q (q (w 0xbac49c86a90e5a 0x12740d1887b1032 0x195c2fa871910de 0x2a7e4408871004a) (w 0x2c6a557c11318c5 0x1a6c0d6872b163e 0x42408982cd125e 0xa1414386950452)) (q (w 0xabc0698685168e 0x5bc3c7876d0e92 0x68c54f816702da 0x2204175887104d2) (w 0x9432b85f51032 0x17540d489c68347 0x83c4fc8aa918c6 0x195c2fa88750412))))) (q (q (q (q (w 0x32bc68641ad804a 0x68c32b80251656 0x68e3ef81ad10f2 0x21620d6c62d1655) (w 0x206417583291262 0x195c0d6886f093a 0x1f7c4408871004a 0x20c40d1887b0616)) (q (w 0x2b2455781508347 0xabc3ef80d300e2 0x5bc3c7876d0e92 0x17d40d1816702da) (w 0x21c441880250cae 0x98412e86468347 0x194430f8cae835b 0x21e4012859310ee))) (q (q (w 0x319c01242878072 0x1f240128a47146e 0x9414385ff10ee 0x347a143c87b0346) (w 0x195e01280390bfe 0xc2a066c0cd125d 0x1f7c14381a30cae 0xa1e2fa80388347)) (q (w 0x2c3a185c01f06b5 0xa0a0e4c5ff0392 0x2bba32bc25904ba 0x120411482890baa) (w 0x940d485ff1032 0x18b45b144818d52 0x31ec240886e8d0b 0x220435d868510fa)))) (q (q (q (w 0x24e4687802510fe 0x206444082eb138e 0x17ec38c44819062 0x120624087de8d2b) (w 0x2cba3e4c6bb0049 0x271c29c842f07b2 0x9424081a310ea 0x19c42ea892e87b3)) (q (w 0x21bc1dc878f18a6 0x1b6439689e10c5a 0x24e435386a90d36 0x21ec2c788770352) (w 0x22043e4887d07b2 0x9424088311032 0x1cc67143d98fbe 0x163e01281090f9a))) (q (q (w 0x13ac53d83cf19bd 0x126c252878f0a66 0x24e41758875125a 0x206444081a30b1e) (w 0xf6443c84811062 0x21da2c7c7df10de 0x12042fa8593195a 0xf6427a802510f2)) (q (w 0x163c01287df0d2a 0x15dc2be83de87b3 0x942ff89c68903 0x15f61ec86210ca2) (w 0x164c43b85ff1959 0x1c2c2be84f510f2 0xf663ef802507b2 0x13aa2bec19f1631)))))) (q (q (q (q (q (w 0x346c3ef458f94f6 0x1e3a3e4c83107b2 0x2bbc3b6811302be 0x1d240ac81571a4a) (w 0x1f7c43a8ce70e0a 0xf640d18831004a 0x20c467387de8e0b 0x1f7a498c3d9125b)) (q (w 0x27e601280d318be 0x1cb435d86a310f9 0x242c2c686a910f2 0x1d244fc876d0536) (w 0xbac3e4887b1262 0x126c01288311032 0x24c61578af48f93 0x1e3c2628bd50a65))) (q (q (w 0x1db40b4815f0e92 0x24c643a8b2b1262 0x1c1449887c910fd 0xf640d18831004a) (w 0xf5c49047c99102 0x58c3b687491263 0x132c4ad878f02be 0x20c443a87c90e0a)) (q (w 0x1e820d1c3d90346 0x22ca1ecc79d0b92 0x21a2382c9011396 0x223a3e4c8bf0b2a) (w 0x182a480c8cf093a 0x18de38d83270c6e 0xc7a2d8c3e90b61 0x272e17082e503da)))) (q (q (q (w 0x27e619883350859 0x18f254fc2030001 0xbd43c64aa9893a 0x16542c68866955f) (w 0x1d1c1e28754956b 0x165c4524a5b94b6 0xd0428488611622 0x15042964b0f8a0e)) (q (w 0x12741e3885a8a5b 0x1d8a2a0c4e109ca 0x1d9a588ca1516e6 0x1dda530ca1514c2) (w 0x2c7e3b58b1b8b2a 0x326a5a3c00b1985 0x2e3a5b9c50d0a16 0xe342b64b8f915a))) (q (q (w 0x1fbc03387e898cf 0x1b9c36787e10fba 0x1d6c24e874a80cf 0x1fa61d383dc8fbb) (w 0x32b642d810b0f19 0x186a0d2c1a51631 0xe6c5b44b198a72 0x1b5a5b4c6390c7a)) (q (w 0x4746794b039606 0x2c6458cb6823b 0x1c0068cd4996f 0x59c0b7873a9987) (w 0xa54222860c99ab 0x105c20f810099bf 0x344037815099c3 0x21942b9886699c7))))) (q (q (q (q (w 0x339e3f881448ae7 0x33be3fd829510d5 0x33ce250829518e1 0x2c003800d0d79) (w 0x2b5e0898ad699f7 0x2c003800d0d71 0x34360b3878c9a07 0x346611783e90b65)) (q (w 0x436086810f0cb1 0x2cc2087c2291341 0x7ac5a34d1b8b02 0x183a693c1c51a3f) (w 0x5b441e4d298612 0x1c3dd4d2b8ef2 0x340a696c00d0016 0x11544354d039156))) (q (q (w 0x22146964d2f8ed6 0x34c622a88289a5b 0xf1c3ac84550e71 0x34ce27084e31a5e) (w 0x1d2269acb471991 0x330a69bc76d02d6 0x5ac39d4cc38e9e 0x33ea668ccd10eba)) (q (w 0x233a69cccbd02c2 0x1d9269dc77f08aa 0x12b43cf4d319a62 0x1e34256886c9a7b) (w 0x138424e8c489a7f 0x127469d4d4189ca 0x88c6814d439a66 0x34f44674d45842e)))) (q (q (q (w 0x350e6a18d409a7b 0x1e6a6a3c4470ee9 0x1e526a4c77902c2 0x32f669c8cbd02c2) (w 0x15ce43685730c7d 0x220443f8c7b0c79 0x52420f80b89a73 0x299c39340b98286)) (q (w 0x7762bb81dc8293 0x306417084bd160d 0x12f631281210982 0x1f744488be10a81) (w 0x1d5a2a0cd331a86 0x6923eec869078e 0x32320d2c18d0bfe 0x1732583c00b000e))) (q (q (w 0x15fc2f385cd861a 0x329a2bfc621061a 0x1e5467d45e7893a 0x1de4223887a97c3) (w 0x32360358a829833 0x2f7267dc0e316dd 0x27245534bdd97de 0x272631483fb0252)) (q (w 0x283a041c0150105 0x8746a24a0f81aa 0x173631085cc843b 0x2b4a1f5c34107d5) (w 0x9746054ad38c56 0x15fe0c8857e97df 0x1a24e4c5f91391 0x643814069868a))))))) (q (q (q (q (q (q (w 0xebe0c883ae8033 0x2c52381c2b71951 0x17e45534b15846a 0x77631081dc954f) (w 0x3ba4b3c34112cd 0x64407940ef84ba 0x302e2088c6081e7 0x2d9a61dc1231875)) (q (w 0x140c5d84b678a06 0xe462fe83909763 0x2c7225ec3050979 0x189453c4b1d939a) (w 0x2b4e2fd8ad294f3 0x30da48cc5ff1231 0x17ec58a4c378682 0x2a9e3148aa6962b))) (q (q (w 0x2ba24b3c37512cd 0x1343984ae982ce 0x303e19f8c0e8e63 0x2222a5c0e30a95) (w 0x275c20384130686 0x214c56788468113 0x323c54044078662 0x214e3bc88c710f6)) (q (w 0x152c630c17d05c9 0x5544f280170e62 0x1cc6318812b02ae 0x23862f6801b11c1) (w 0x1ada0f7c1ef168d 0x265c665892f175e 0x2ebe093810909b6 0xe22654c7271a69)))) (q (q (q (w 0x17fc01c43898216 0x1d0c0b587649997 0x298c6238a649a6b 0x26ac3878554988f) (w 0x2d5e0848b568aab 0x9ee327827b05bd 0xf7c2778b2708f5 0x12943c34b27952e)) (q (w 0x3bc1404d439036 0x348c27540ef84b2 0x2af42774d23898a 0x13ac236840a9a8b) (w 0x35360bc8bc89a97 0x353e003800b001a 0x354643c844b0eed 0x354e3cb810b110d))) (q (q (w 0x20726aac23f02f9 0x219a40cc819088a 0x234646888b50b2e 0x355e43b844b0ee9) (w 0x356646185931175 0x356e45f8593116d 0x357644b859710b9 0xf626afc59710d9)) (q (w 0xf6631f863b095a 0xcba6b0c5931981 0x141c643832d053e 0x2344102820b1912) (w 0x30d4083432d8002 0x18b42b4410789de 0xcb6669832c986b 0x358e41185931041))))) (q (q (q (q (w 0x35963cb85930f31 0x359e44385931111 0x221a6b4c0e70509 0x8140004d6b893a) (w 0x15f60c6857c9adb 0xd22635c4a518d5 0x18b425a84b707d6 0x35c62ca88629adf)) (q (w 0x33326afcd5f1175 0x35ce3dc8c71088a 0x231c43d84451135 0x206640c88289aeb) (w 0x25926bbc5ff1319 0x73c5a34d79847e 0x35f65e08c5a9af7 0x25926bfcc2b02ad))) (q (q (w 0x5ec2c54d818486 0x264e07089929b07 0x27926c2c16b0e89 0x1cc5ff4d878246) (w 0x2ebe08a8bae97ff 0x8fc06e8c3b0501 0x2efc0b78be49877 0x362e0b6875e9b13)) (q (w 0x3636409816d0ec9 0x239427c8b150b79 0x16f6120862b0bf6 0x9042fd8a8d1541) (w 0x8fc07087b09543 0x30ec4cd86b88f63 0x34c6c48158962b 0x136c300831a9b1f)))) (q (q (q (w 0x30c606d8c309b23 0x6de24e81b71551 0x364e14480a70e01 0x2a3611f8a8d1559) (w 0x2b4c2028643092d 0xb8417284f900a6 0xc0c65b405391ca 0x14a202c62505c6)) (q (w 0x32da029c5fb0482 0x14a0e9c40503a6 0x5ea029c0090c4a 0x90617182e1047e) (w 0x1af2066c0db0199 0x1d9a202c123022a 0x2f0c3af48e59b0a 0x34c0b08766955b))) (q (q (w 0x12408981590f12 0x68c300843a95a7 0x265265bc441088a 0x1d7a4cac12515de) (w 0x1d72066c09d019a 0x116a6cac11301a6 0x103e2438485081e 0x1d7a22dc1d919d1)) (q (w 0x8fc1724c319862 0x167c59d4ce983ae 0xb1a2cfc8db09ca 0x27440c2818901da) (w 0x2cee21186011862 0x2ab2618c4c10929 0x2ab64c3895302da 0x365e31283050481)))))) (q (q (q (q (q (w 0x419689e51559 0x3666310856e955b 0x27ee08189fb01fd 0x26540528c53188d) (w 0x68c57786011676 0x254c6c78d8a988f 0x2a663158a989b17 0xb9c193828b1875)) (q (w 0x1cc4824c3b8482 0x97c07e82c69b1f 0x1c5c14480a9033e 0x180412183ff1b02) (w 0x14c2de424381c2 0x48c09386c280a7 0x1f7c03384e08b7b 0x1f82033c4db0636))) (q (q (w 0x261c029806715b6 0x142c1ee85a680a7 0x2c1a083450a12 0x1cc64c8acb0412) (w 0x14c67e800103aa 0x21a2029c4db11a2 0x10440d84067869e 0x298c0d8c409067e)) (q (w 0x24146c780e71542 0x14e02986010012 0xc6e41c85931075 0xedc432859310c5) (w 0x1b3c36c8acf0906 0x1c5e1f484e10dce 0x1172077c9eb01dd 0x1fbc3ef8adf07d2)))) (q (q (q (w 0xc7c2bb8a8906fe 0x20fc2f3891e863f 0x197c3f9445d85ce 0x117414d87ef15be) (w 0xc7c6cb8bc30ec2 0xb9c0f681df01de 0x193c6c8824105ca 0x8fc06e87b1151a)) (q (w 0xb24468832d1386 0x3182077c0531452 0x77e3178ce903ae 0x2b3c2d685171165) (w 0x1ba436787110aaa 0x17241f484e10dce 0x342c6ac8d5b093a 0xc7e2228d0a8483))) (q (q (w 0x164c37242418482 0x1abc61d845d8d6a 0x1e3228bc4e10de2 0x127c2f3c7970b2e) (w 0x90418d86250a2e 0xcb4077805303be 0x14c0ef82411b2e 0x3bc0ef831f01de)) (q (w 0x12745f4431f80a6 0x2da228bcd591ab6 0x155427188a7109e 0x35646ad849d0b92) (w 0x1aa4356872d1276 0x10ec1f0831b0656 0x145c220844d08a2 0xa2c07086010b32))))) (q (q (q (q (w 0x180459d898d1af2 0xcb407781df063e 0x3be52a805311a2 0x77c6b3431f8fc2) (w 0x14e0778053063e 0x2b142158067116d 0x3be0d88a6480cf 0x1dda0d8c0bd1331)) (q (w 0x2f0c3ba41df9786 0x1abc55f81df0b26 0x6c42228ac50dae 0x363c0d1831b1ab6) (w 0x77e000832d00a6 0x1b9c36781b100cd 0x363c0d184451a82 0x77c0ec8a37042a))) (q (q (w 0x23441968a290002 0x1cbc1a4406780a6 0x3564014831a8363 0x164c3bb41df888a) (w 0x363c0d1431f91ae 0x1c2c1968d6303be 0x1aec03380530002 0x7b4079406780ce)) (q (w 0x3ce31081dd146e 0x17240dbc2eb036d 0x219228bc8bb03bb 0x22ca2aac5930b2e) (w 0x1cbe2aa865f9ae2 0x1eac35b81dd12a1 0x145430341dd92a6 0x1b3c46e8acf0f63)))) (q (q (q (w 0x127427086e70dd6 0x2084413882b0b92 0x6dc41747e1888a 0x165c0dbc86d1406) (w 0x68c3f084450fe7 0x20e2459c053065a 0x1f8422288b30a2e 0x145e029832d0346)) (q (w 0x22ce45b859710d1 0x29341c745178a2e 0x235e31085770ace 0x159c46b83a3071d) (w 0x145c3108577071f 0x28a446880670e5e 0x1444145873e8747 0x1c4446e86070c16))) (q (q (w 0x172427086e70dd6 0x2084413882b093a 0x20e404988ba8a23 0x1384374872d0fe6) (w 0x22ea049c0e10a22 0x1444049849d0fe6 0x24e45980e1065a 0x197c30080390aa9)) (q (w 0x180402980930072 0xe8c19680671676 0xa8410487068127 0xbac4ef45119a62) (w 0x21b428bc49d0b92 0x22ea2aac28b105e 0x15542cb88390a2e 0x2e3a28bc28b065a)))))))) (q (q (q (q (q (q (q (w 0x145c3bd82a10412 0x335a28bc45511a2 0xe418f82a11ac2 0x67c28885170412) (w 0x32dc0538d9312ca 0x2cec070809308aa 0x136c19683a30c02 0x2344000806700a6)) (q (w 0x29e14d8a808127 0x20ba18fc6bb1ac5 0x77a1d1c8390b2e 0x14c18f81a30d76) (w 0x14e19680930e16 0x24c02982431675 0x14e19680670002 0x19e443859710b5))) (q (q (w 0x18044c9405380a6 0x24c6c78b3a8127 0x14c5f887308127 0x15c424d8b2083bf) (w 0x1d0a121c567092e 0x165c40b431f878e 0x1ec421345119042 0x1a9c35586cf11ba)) (q (w 0x1ed41fe81a31272 0x71a28bc3e10b2e 0x1bd437f81970f4a 0xfe41a4835f0d62) (w 0x213445188a50d6a 0x17242cc83e10a2e 0x309c28882eb194e 0xe3428882eb194e)))) (q (q (q (w 0x8842a685c90486 0xe8c3978a291166 0x18b439741c79abe 0x234402981df038e) (w 0x18b422d41c7865a 0x111404981a28487 0xcb40e3844103be 0x16d2049c0530002)) (q (w 0x1254397868d147a 0x2344049899f0c46 0x3646b241c780a6 0x126c260831b1ac6) (w 0x152c0fe815a81b3 0x71c06c8a370486 0x267c30081a3088a 0x28a40ef80930002))) (q (q (w 0x1a5402988d1065a 0x24e093805380a6 0x2cea06cc2411acd 0xcb404980d90246) (w 0x1c5c6ad409380a6 0x68c0338d59093a 0x18cc48d8093065a 0x39c07740d98126)) (q (w 0x111448d81a2838f 0x24c319832d01b2 0x3660ee87ba8127 0x77642184ad0f11) (w 0x77e094812508b9 0x24a120c1291329 0x2fb2049c05303be 0x1adc4a8892f07d2))))) (q (q (q (q (w 0xf6444841df8f76 0xdfc2b882e7090e 0x75c2b785690d82 0x1ba436c872d0002) (w 0x4645ec84e10dce 0x18bc517810903be 0x111467f41199452 0x18bc5178c7f0232)) (q (w 0x4660298a290126 0xbd42568445194d 0x1adc4a88953125e 0x48409686bd1676) (w 0xcb43178a2f0232 0x4660498a2900a6 0x165c41c80291175 0x68c03387e1036e))) (q (q (w 0x71c0dbc32d0232 0x28a40498a310012 0x71c0d141df80a6 0x2451881df088a) (w 0x24c5148053065a 0x31f40db41c78232 0x71c06c80a5013a 0x366029832d0232)) (q (w 0x33465b80a51675 0x36422284550346 0x464029832d038e 0x1ad42cb87b4819b) (w 0x18b4517812501b3 0x14c04980cd1452 0x49c59d8bae8127 0x14c0918053065a)))) (q (q (q (w 0x46659d892e819b 0x1114029832d024e 0x4ac0298123019a 0x2e446b240cd80a6) (w 0xcb418d8d671ac6 0x44c06c41b7819a 0x4620dbc053036e 0x11140d180e71666)) (q (w 0x334029832d036e 0x242118c468233 0x358c6228d64836f 0x6dc0d18d671ab6) (w 0x2740528cb70222 0xcb406680530232 0x15dc517838e8233 0x28a402981190c42))) (q (q (w 0x90208cc8d10126 0x46c18a41b78846 0x123c0bd8a3d0c96 0x3cc51785670412) (w 0x188c3978577146e 0x28a404980cd0232 0x14e02988d1065a 0x24e05180a50b89)) (q (w 0x14e02986bb0e5d 0x3360b7816d0e71 0x5640b3816d1b29 0x1af2079c04915a6) (w 0x188c618411982ce 0x71e55680528237 0x33543c481650e89 0x4440ac807103bf)))))) (q (q (q (q (q (w 0x71c0798d8b013a 0x14e0008053065a 0x3ce45c859710d5 0x71e10181c11af5) (w 0x2382120c6231499 0x24441654243800a 0xd7e0b186bc8637 0x2a121c7c1d505c9)) (q (w 0x4944f143d98bae 0xa2406982c687f3 0x6140bc817d13a2 0x259c1ef445b8312) (w 0x142428585a688bb 0x180407089088a2f 0x29d41d48ba881c3 0x7240d2455588c2))) (q (q (w 0x7261788a52834b 0x32c22dac5fd0071 0xa6c59e45c591da 0x1a560b187388cbf) (w 0x552358c0e516dd 0x112c3b546ff81ca 0x57c0b4873a8e2f 0x1ce606f87d68e63)) (q (w 0x1de234ac6950eb9 0x360a39dc75502d2 0x23c40aa473f830e 0x5e40c280ce8f4b) (w 0xbd42e489de819f 0x1cfe0bf873e8f63 0x18a1f8c12907e1 0x297a031c08b03e6)))) (q (q (q (w 0x5a400747d785ea 0xa2c2e389de8fc3 0x17023f9c61b0c2a 0x175c1fa8619121e) (w 0xaf44e645d78bde 0x20aa451c195031e 0x1e1c41188250fae 0x22e62f88b9c8faf)) (q (w 0x2c8a46bc46309d5 0xfd62308a2707ea 0x1076209841d0b81 0x238609181270d71) (w 0x23b647d80eb02b1 0x24261ea8a7f07c9 0x1fba345c0e50d15 0x10cc2df490f930e))) (q (q (w 0x2b411582548867 0x9560938a92815b 0x2ea48dca3502ad 0x416080810504be) (w 0x2fd409880df15d9 0x264e2c68d02923f 0x6240c386e507aa 0x2656072895f030a)) (q (w 0x5644afc01b12bd 0x4444ca890d087a 0x26561d3891f098a 0x1ffc3fa86f30f09) (w 0x1a4434d826d1352 0x99c114832b0d4e 0x2b2c101800b0332 0xc64024804f0412))))) (q (q (q (q (w 0x42cc83210226 0x1a56398869484db 0xb0408983db04da 0x2a7a136cb110642) (w 0x1496114841d0a4a 0x1cb43eb89bb059a 0xcac35386a90d36 0x18ac313861f0936)) (q (w 0x26ec4f883248faf 0x1d940af8786933f 0x270c292899e9387 0x10dc588826d0fae) (w 0x107c05e80e7160a 0x56449383470826 0x12426c8bf5182e 0x17e44ca8113009e))) (q (q (w 0x42431586270c3e 0xb0c197426d89de 0x3940c2818912a6 0xb0e0ac892701ce) (w 0x53c486895f0879 0x1314088813f0586 0x43a09fc3a7123e 0x1fdc18c826705e2)) (q (w 0x204c3c488430582 0x80c109800b0332 0x44c08482091596 0x208a087c049009e) (w 0x149640b82c38b2a 0x1fda087c10f0001 0x43c66987d794c2 0x20ec2c6883c821f)))) (q (q (q (w 0x43c1ef80010422 0x249c1a3841f01ce 0x13645fa8c1702b2 0x9b409f81130092) (w 0x18ac313861f0bf2 0x10da087c4ef074e 0xddc1b686150b6e 0x39c2eb413f8bf2)) (q (w 0x2453884370a3a 0x104c1fa83d90c2a 0x2e241a48c17123e 0xe9c0878cdd027e) (w 0x18ac30f85f909de 0x23c40bf841c821f 0x2fd406f80e5027f 0x43c30f85f902aa))) (q (q (w 0x1b94547899284db 0x1f040c28189030e 0x13bc0aa80df01ca 0x43c313826d098a) (w 0x7cc0f5805484db 0x20ec2ca882e80ab 0x2ad42c888bc83d7 0x1a6c353832686db)) (q (w 0x261c00043d9859e 0x43e087826d07eb 0x9b600d80170879 0x10f42dc81bf0511) (w 0x21920dfc5f90876 0x93c662441d956a 0x114c22782090a6e 0xa2c4ef80290002))))))) (q (q (q (q (q (q (w 0x16dc26886190726 0x1f42a284930826 0xbac129886b0fe6 0x211442d882f0ed6) (w 0x17e42d4849b10ba 0x94a127c10f0c3e 0x20ec460877705d6 0x39c0df43939132)) (q (w 0x10f4136835c837f 0x2d5a20fc0e7120a 0x2e64353815507c2 0x33bc127832701aa) (w 0x1d1c417816f05d6 0x17e424d885d10b6 0x1654372424f821e 0xffc1368113087b))) (q (q (w 0x3545cc815902aa 0xe4a136c6270bf2 0x6fc127826d0b2a 0x145c2c484d50936) (w 0x6fe087861f0c4e 0x35f40ac8b3f03c1 0x7860c882251782 0xa24089802102f1)) (q (w 0xaf2010c0e7083e 0x18640f080210e42 0x124c1ff85b90b6e 0x6fc5a485450a86) (w 0x43c26a862b0bf2 0x189c30f85170b12 0x317c000402199a6 0x94c0f0ca0f037f)))) (q (q (q (w 0x2174417886b05d6 0x94e10a8000849f 0x37c09f40218042 0x303c2098cfd0876) (w 0x1a2c01083a709a2 0x187c08784d50bf2 0x4fe2ca88c28043 0x189c010826d90da)) (q (w 0x17e439c40218c3e 0x20bc0b787468727 0x5bc3a943ff90ba 0x10f621e87b4883f) (w 0x1ed4249c11307e9 0xe4c345836d0a3b 0x187c26a86270bf2 0x14de313836c8727))) (q (q (w 0x149408780210725 0x155a010c62b0c4e 0x1a9c35486d90e5a 0xa6c65683d91256) (w 0xbac435876b1712 0x20bc230846308be 0x2194436886110b6 0x1654087c49b10ba)) (q (w 0xe4e30f86270042 0x23043bb83ad0cbd 0x139c230846314ea 0x189c44c88a91076) (w 0xe4e01083930882 0x43a1d6c6af1271 0x187c31380210a6e 0x57c3c6410f8726))))) (q (q (q (q (w 0x118c22f8b890ed6 0xe4e42e8861105e 0x16543bb815f0f31 0x117c28b8b8903d6) (w 0x8431384e708c6 0x14de2ca889887b3 0x43c1c9862707b2 0x33dc00043d98042)) (q (w 0x189c1ec836c8a87 0x334c010810f0726 0xe4e1b6841c821f 0xe4a1ecc59110c1) (w 0x93a087c627021e 0x5b467e876b08d2 0x216c417802907fe 0x187c26d844110da))) (q (q (w 0x24e42ca883a849f 0x126c27086f10d5e 0x3624000441d8882 0x3540ac81550222) (w 0x155e4ce88328a8b 0x162641d816d0eed 0x151423e8b490e5d 0xd1419e84d5083a)) (q (w 0x105c26d84d1074e 0x189c24d824f027e 0x43c01084db09aa 0x44428e413f8c3e) (w 0x1dac5078c2302aa 0x13841ff816d19fa 0xbac2b987331276 0xdb426d886d105e)))) (q (q (q (w 0x1104313849b027e 0x43c01084db09aa 0x334c1c940218c3e 0xb0a010c0210c4e) (w 0x18ac01088170c4e 0x43e4a18b888043 0x2262010c0211545 0x5a43a6413f883e)) (q (w 0x216a066c0cd0ee2 0x2192127c8890b2a 0xf5c27743ff86da 0x107e67e86e4883b) (w 0x11f642d83c51115 0x1346102820b190d 0x142437744d58c22 0x226228ec507031e))) (q (q (w 0x1ac04545458b12 0x14de29b885c8ae7 0x20d22c4c1630e95 0x256a2c6c0cd11ca) (w 0x343441745b788be 0x175e47c883c8b73 0x21b2345cb110655 0x73c3934721955e)) (q (w 0xb8e17182e1047a 0x24a228bc5171691 0x118c2774739822a 0x14b60d0852c8fe7) (w 0x22f61ac81ab0a5d 0x239620984171609 0x226a2dcc5b910b9 0x152247cc79b02ce)))))) (q (q (q (q (q (w 0x15264c1857716ee 0x306a14ec29d0509 0x23960108b0511ca 0x241643585951181) (w 0x24366358a2b0de5 0x247e1668a2b0d45 0xa24145822913e5 0x80a4afc1a91292)) (q (w 0x8fc13f817d002e 0x264e00b8bda9307 0x23924cac2130fdd 0xa742e048e594fe) (w 0x170617889a2853b 0x2b524cec2090001 0x1fb421b49e38216 0x1e5c17888208fdb))) (q (q (w 0x27ce4a58b2c93e3 0x2f4a121c0170485 0x12e41f74a038c4a 0xaf613082bc87df) (w 0x346a513c0750fdd 0xc2c4a44a2b879e 0x2864156852d08e2 0x11c611b89648617)) (q (w 0x14b61518c2f1a01 0x25620680950ca5 0x1ada206c1f51661 0x308c329c1550222) (w 0x1e740b7875715ae 0x25960b6877b02ce 0x32c0688cfd0d6d 0x1dec3ce875712ca)))) (q (q (q (w 0x25960b6816702de 0x286662d80730fdd 0x28d606880cb0d6d 0x2314530c59110d1) (w 0x20fc532c22314c7 0x1dec0b5875712ca 0x1d5a50cca19146a 0x28643ce816514ca)) (q (w 0x5544b2c965107e 0x44451386b69433 0x1fba513c1590092 0x1e740b2875718be) (w 0x25964b28a19144e 0x231209ec13d0115 0x1fba4caca61132a 0x40250cc6b7174a))) (q (q (w 0x298a513c4eb138a 0x58c3ce8b89186e 0x20fc4b2889d115a 0x1fba532c757132a) (w 0x299453088c5042a 0x22744568d2494c3 0x3ea532ca6112ca 0x1d5c0b1879d0756)) (q (w 0x13ac4568abd14ca 0x20fc4b2889d14c2 0x259444e84ed132a 0x44450c40fb94c2) (w 0x58c3ce80fb0226 0x265441f8a650eae 0x132c188808681f7 0xbac50b890a810f))))) (q (q (q (q (w 0x72c5c78087119a 0xa4c10181d1041a 0x42435b880d003a 0x33dc04e8c65104e) (w 0x40388c5f19da 0x1d5c0af879d115a 0x20fc07d877b02d2 0x21e4b2889d132a)) (q (w 0xdf4043805b0ae5 0x1e746848b8909ce 0x1dec0b4875702be 0x22744ca883f01f6) (w 0x5120e8c8ad12ca 0x106c043805b0226 0x34240e884ed17aa 0x5a40af87570f3a))) (q (q (w 0x265441f80fb0ef6 0x16e4568965113a 0xd72043c1d71595 0x3ee5cc84390bfa) (w 0x20ca0e8c9410659 0x2844eb420d958a 0x2a02096c631025a 0xd7665085c912da)) (q (w 0x2a2b9c62f16e9 0x25060ea8acb17ae 0x259636889ab0905 0x56a4b6c1a9178d) (w 0x172454042db85b6 0x285e36a8ace932b 0x2c5a50cc25d0c91 0x1e02530c539085e)))) (q (q (q (w 0x31b2532c5390be2 0x824003c00b000e 0x2a165e889be94e3 0x10ca479c5f111e5) (w 0x10ce2e185bf148e 0x16fe3b380c50fed 0x79e0f381e5059d 0x13722e1cb110fad)) (q (w 0x131c52644dd8972 0x29365ea84ec8faf 0x2544c4cb09d5 0x10745794a8d9232) (w 0x2ee05d81009543 0x1a551c94315e5 0x306c2014aad841e 0x2d6a201c4030be6))) (q (q (w 0x160c2bd4aaf8be2 0x160e2f88a2c8af7 0x32fa516c3e90909 0x25dc1fc4abf92ee) (w 0x15dc5bb43f98692 0x14071870095a7 0x159c1d08b2495ab 0x2b7e677882e95b7)) (q (w 0x1b1e1c386c70399 0x185c4b98b551a71 0x28a40d4851f0a46 0xdfc3e8451f9062) (w 0x147c2b4856f0ae2 0xb944408109094a 0x2f4456182590602 0x21d40dd81ff000e))))))))) (q (q (q (q (q (q (q (q (w 0x25f40f881d705ce 0x3414688451f8592 0x24bc09182e504b2 0x80c2ea807510b2) (w 0x344a28fc1d70a3e 0x8c452e46178bf6 0x16b425784b106ce 0x34e456886090b5e)) (q (w 0x21cc43e8c7b0a3e 0x1c44440887f108e 0x2374354872d0d4e 0x8c617383250d56) (w 0x58c11884f7138d 0xb7c17f83010f1e 0x84c41884f303ae 0x8c668282150e92))) (q (q (w 0x574418860f0ed9 0x954497436782c6 0x212ac98b1846 0x9543b644af8422) (w 0x12bc41881a302be 0x68c67687de84ab 0x95612a878f095e 0x5943c78ac919c9)) (q (w 0x9544388d370e92 0x9417d824a8963 0x24bc024804b1786 0x1e3c67a86110962) (w 0x1d240b7883102ca 0x12e12a88711a6e 0x944b8813916f9 0x5540ac8115002a)))) (q (q (q (w 0x20c43c7804b01a2 0x21c40b781651a6e 0x1f7a025c2550e92 0x27f405b42fb974a) (w 0x16ac19644b1822a 0x20c425880250a3f 0x1db40ae878f02d2 0x183e12a874905f6)) (q (w 0x183c18382a50031 0x12c40128aef02b2 0x5a40ae88310f1e 0x1d2400182fb0eda) (w 0x30a4589401984aa 0xcb42998b2f09ce 0x24bc62d8049008a 0x1db40ae878f18a6))) (q (q (w 0x9543a48875136a 0x70c10f80190096 0x1db210fc2a5038a 0xc1c3c7815d03a2) (w 0x12c12a8749043e 0x2fdc0aa404b8a3e 0x347c0ae878f022a 0x21d415c82b30eda)) (q (w 0x12c01282550e92 0x92a0e8c32f0382 0x644c5892f024e 0x21d43598d1f004a) (w 0x74419781c10096 0x5541d780ea83a3 0xac41b3878f023a 0x9543a4832f03a2))))) (q (q (q (q (w 0x25f402580250032 0x6602580250592 0x12e61b8b891a95 0x9543a480191259) (w 0x3ae24e84e08033 0x2ea03fc07f19cd 0x31a205dc33f06ea 0xaf430d411d84ba)) (q (w 0xf3427141d18c2a 0x3494498895a843f 0x95624f84868497 0x343a152c1230ae5) (w 0x2b0c64d42bd83ae 0x343a17dc6250602 0x345443d82bd146e 0x1e0458b42bd804a))) (q (q (w 0x21fc29c850f13fe 0x184c4698b5a860f 0xd9e28789ff10fe 0xc1c1b387811631) (w 0x14e428789ff057a 0xc1e68a887b10fe 0x1e3c51781210a41 0x18ec17382f5011e)) (q (w 0x25cc19586a90e5a 0x181400c82131062 0x18bc0eb85690ae2 0x343c68a887b004a) (w 0xaf41838c7b1102 0x4860eb8d0a811f 0x8c2047c08f138d 0x20c44b9832b0cca)))) (q (q (q (w 0x21ec3fe80190426 0x9431784f31a2a 0x340443f887d18f6 0x34143178bd11586) (w 0x75c68a887b1452 0xaf6012808f09ea 0x75c15e857705f5 0x9404784f51a0a)) (q (w 0x23e3ef8d1510f6 0x8f4171848d0865 0x3414122862b031a 0x21d43248c9b0aee) (w 0x177468242458c56 0x21ec012808f048a 0x23c31580651a2a 0x2bfc6854065804a))) (q (q (w 0x1941808d04848b 0x1f7c68a887b004a 0x9162a6824480cb 0x110423a8b8710e1) (w 0xa4c30b86190eda 0x23c3fe801912e6 0xaf641880651102 0xb8e0128b8b011d)) (q (w 0x129431f82311465 0x19442f7812b10de 0x21e415e81d70ae6 0x1ab4122872d1276) (w 0x974194878f0d52 0x6417382ff04ca 0x194440862b0ffa 0x23c0128d05047a)))))) (q (q (q (q (q (w 0x345443d82131062 0x19409082de80cb 0x21ec682823d05c6 0x94047862b1a2a) (w 0x12b465340258fbe 0x2044407880112f2 0x31e2032c785101a 0x1ffc3fd880907d2)) (q (w 0x5bc4c7408f901a 0x85410987410fee 0x126c25c82e71002 0x20242bb868d0c8e) (w 0x16442ca880b0faa 0x17c440741218c46 0x744784231900e 0x2b1211ec8f50ae6))) (q (q (w 0x91622384e512f6 0x14ac2d281c50e3d 0x95215ec64f13c2 0x165c40342558216) (w 0xbee2ca880885c7 0x13c10185231462 0x25bc3fd817502ae 0x1644405430791f6)) (q (w 0x1fd417487a686cf 0xbea1bac1090f0a 0x1fdc0af837511ea 0x3443b181570ff6) (w 0xc1c00e82030396 0x5643fd82510f0a 0x941f4894c84a3 0x17c42fe880d192e)))) (q (q (q (w 0x13bc40389a90bee 0x4c5b8859709d6 0x1ffc3fa87850ff6 0x1cc4b78123024a) (w 0x2532183c25100ea 0x12045d443758b92 0x126c27584ed1536 0xfa4327808f165a)) (q (w 0x3282047c7ff101a 0x203c406808f135a 0x2042047c10b08fe 0x203404783e906ea) (w 0x1fec2cb88070bee 0x250c405408f901e 0x245c53f801316e2 0x193c402808f0ffe))) (q (q (w 0xbea047c155017a 0x1fec04787f50ae6 0x1d8c47880710f0a 0x55406f80251776) (w 0x1d4039896f060e 0x17c4171408f84a2 0x23c2047c7fb011e 0x30fa128c15500ea)) (q (w 0x43c1b342fb8c9e 0x23c3fd88050026 0x13b41d58144821f 0x17dc171414583ee) (w 0x2640878144860f 0x33dc0aa807512de 0x43e0478157130e 0x10b4650834f0461))))) (q (q (q (q (w 0x4c275414587d2 0x26ac242849b0463 0x20341f481450da2 0x2f40728025060e) (w 0x2e943ff81590ec6 0x4245b2811700ea 0x23e04787fb021e 0x1fdc2e1816d0655)) (q (w 0x16442f8880b0426 0x23c4008597100e 0x1d8c0a286d70d5e 0xbac08f410f8ff6) (w 0x1fda08fc80f0d46 0x46c3c28213129e 0x125424d811f1022 0x1394374872d0c9e))) (q (q (w 0x25842e381208237 0x1e142d482e900ca 0x4b40444065901e 0x4ac4c885bb047a) (w 0x170c03240898c9e 0x8541b340658fee 0x84c032411f8ff6 0x17c42c8880b0846)) (q (w 0x1fec0478597100e 0x25bc6bf85d480cb 0x4865d38ba5126e 0x46c03a80a1126d) (w 0x19408b8a0902aa 0x202440585f10242 0x165c2ca8591100e 0x1fec08f8741078e)))) (q (q (q (w 0x2822032c08f1002 0x1e145d38ba5126e 0x20040b581650ec6 0x2a0c4b7411b811e) (w 0x1d8c5d38ba5126e 0x1d0408d80650cfa 0x1960478801023e 0xb8a08dcb6502a9)) (q (w 0x47e04787fb0cf2 0x1b641da86e709bd 0x1e1424f8d210796 0x4861f4810916ca) (w 0x4844c38bbb02a9 0x23c40087fb174a 0x4b603287ff023e 0x5640aa80750241))) (q (q (w 0x47c096810f017a 0x20043fd80650ffe 0x288c3ff4065811e 0x2f4478810f0ae6) (w 0x55c4c38155126e 0x1943fa864f0a36 0x2f408787fe811f 0x23c03a81590112)) (q (w 0x1943fa84230b52 0x1ea428d89868113 0x1943fa8089174a 0x942fe82e280cb) (w 0x2872032c7fb00ca 0x17dc0ba408980ea 0x29fa032c065101a 0x17cc472408f87aa))))))) (q (q (q (q (q (q (w 0x25d2087cb0908c2 0x97458a411f8bfe 0x4860d3819f1a06 0x1c12096c1a711c1) (w 0x4b454c8a29193a 0x6a409081f903da 0xb7413b8b148243 0x4b609081a7039e)) (q (w 0x322c16e820102b5 0x4840cf88ab025a 0x340a090c1a711c2 0x4b612e81c103e2) (w 0xb4c0a2cc030d71 0x4840968281047e 0x9ec14441ed9336 0x8fc0a241f98502))) (q (q (w 0x7b44cd812103f2 0x7b603a81c6828b 0x2524382807511e9 0x266c11f86b90242) (w 0x8d409081ec83f3 0x8fc35c88ab03f2 0x75c38241219336 0x486090811f028a)) (q (w 0x38c35c88e1071d 0x340a0a2c12101ba 0x1b411341ed8382 0x7e60ea806d8406) (w 0x1ae211acc650241 0x7e411a801701ba 0xa7c0c6812104fa 0x53c16e401783da)))) (q (q (q (w 0x9f445581c7025a 0x73c0c8812104f2 0x1cc4c14017802e 0x4840a2827f0406) (w 0x9fc47082dc825b 0x1cc09089930406 0x264c00b8ca30d72 0x2a4c63241458242)) (q (w 0x67c0ff81f1044e 0x51416a82d90506 0x484096864f065a 0x7542a5412d802e) (w 0x2cba096c12d0242 0x336c09041459616 0x53e09685f5002e 0x74c58e826518a9))) (q (q (w 0x22ac13f819f05ba 0x4b42fa80170242 0x26e400188e11532 0x80c0a781d500e6) (w 0x5e0a781d500e6 0x48656783e912c9 0x4b646184a50f31 0x53e41482951025)) (q (w 0x2c620cfc5730001 0xd5c29541c78be2 0x7562fb8bce83a7 0x10ac0f6c6611961) (w 0x8d622581f9818a 0x8f665889631255 0x1dec465846f038d 0x22b41458293052a))))) (q (q (q (q (w 0x9de04e866684bb 0x19b213cc93b09c5 0x2ee213dc46d08e6 0x17d40a241db83b6) (w 0x9f61048726828b 0x9fe5c48aab0b1d 0x226a106c20d1061 0x105420442819832)) (q (w 0x226a144c9e70c32 0x1f8a169ca5b0792 0x1b4c44542d597be 0xb7608f800085b3) (w 0xc1e15185d91a01 0x8e42ec829d00ad 0x31421540578546 0xcba1a7c447053b))) (q (q (w 0x280a14fc29f0cae 0x29d460643578322 0xc0c5c7438f8972 0xebe22284e08607) (w 0x56a1e4c5f1183d 0x142c0f7427784ee 0x1a61a1806883df 0x22f21e5c1270809)) (q (w 0x188460a43cd8bfa 0x76e31781da880b 0x902219c6311571 0x140704241897e) (w 0x15e2f7805681c3 0x3212240c5f50a59 0x337423b448d83ea 0x12c625c8d6e88ef)))) (q (q (q (w 0x2d82056c2ed0159 0x5cc36542ed8c42 0x8d614b823482e7 0x9ea05dc3790175) (w 0x35407d427b88ea 0x25619a809481f7 0xfe225fc1271281 0x188c26e43f98c46)) (q (w 0x103e282840e89bb 0x2b2029c60500a5 0x18842a440ad851e 0x146e3108ad2851f) (w 0x155225fc073097d 0x17fc4af44e789ce 0x14b608b81548a3f 0x1e8a2a4ca3b0851))) (q (q (w 0xd640bf4555888a 0x2724553843f024a 0xe3a21fc3fb0bf2 0x42c3c9438f87e6) (w 0x176664888ce8b1f 0x17be17e8b731951 0x205cc0450171 0x2c1c141460f8416)) (q (w 0xaa43028a670292 0x20a4c32d0bea 0x52414f826518aa 0x16ac15481f10bea) (w 0x526669860f065a 0x169a141cd8d1039 0xe942bc8adb1a4e 0x6ee0dd8b0c853f)))))) (q (q (q (q (q (w 0xbb20a7c14f0fe9 0x1644463429f853e 0xa5449542a990d6 0xe9624e886c865b) (w 0x26ec3c382f51055 0xe961d2885a85eb 0x126213ec20f04f9 0x251224bc49716a6)) (q (w 0x7bc2b7449985d6 0x4944a941ef8ace 0x252c16845678252 0x15be1f4822f0912) (w 0x28a42d98229023d 0x23222d5c5a909e6 0xaf230bc2f10072 0x233215ec56503f6))) (q (q (w 0xcc2ed45659926 0x105c3f88af68c37 0x68c0a48024882f 0x20d40b1874c8347) (w 0x5620efc1df0f26 0x1b2332c0d1002a 0xa2c6b4406d83b2 0x160432546678c02)) (q (w 0x9fa33ccb9f0692 0x341a13fc53307ae 0xf5e5558c4114ea 0x19f629c84170f9d) (w 0x1f12365c22f1219 0x321400046d387d2 0x1c162cb876a8dd3 0x1884628853d12b5)))) (q (q (q (w 0x14f646884b90e5e 0xadc55e861b12b5 0x130c265818d031e 0x16942a3461b898e) (w 0x64c610437786ee 0x151e27584c70986 0x62c2a3837709dd 0xe0c2b688be8317)) (q (w 0x193c30a437786fe 0x190459543838c8e 0x19044f0853c8a8f 0x13ac0fa818b0706) (w 0x16543cc418b83e2 0x190641b895a8707 0x1c9e265879512b5 0x20ba3a4c3830f19))) (q (q (w 0x1aca3b6c78d05d2 0x20ca3c0c149061e 0x33023c7c76f0526 0x29c3b747a38b2a) (w 0x29e4378833111e 0x13ba259ca750965 0x3aa38fcc1d0e3e 0x98450c47a78882)) (q (w 0x2b144d68b2c8f53 0x5bc3ac47d187d2 0x16a446947df913e 0x1a442ce84288ffb) (w 0x189c049459d8d9e 0x59c3b3409389ee 0x1e4a403c75d0ee2 0x2e24276483182be))))) (q (q (q (q (w 0x21be481857290b3 0xbb2438c93114fd 0x21ce3108577170a 0x21e60aa811112a5) (w 0x1d8a255c2f70955 0x179235fc1490d7e 0x27f4504487f8b92 0x145bf4881822e)) (q (w 0x1b263648b36917b 0x200e2b9880301ed 0x1e3245fc0db1291 0x1c43c148d38b2a) (w 0x23ee2e385548f07 0x1b5c36786af0c6d 0x10943888a0c8c6f 0x272a212c23d0d4e))) (q (q (w 0x35c45e490393d6 0x245e2c8878c81af 0x12360eb848d0b15 0x91a491c92309c5) (w 0x2a9c21f81250256 0x44c08886c2848f 0x24b649e892a887f 0x394507816b001d)) (q (w 0x321c37e492f81be 0x30e40ac4931960e 0x225a4a0c07119fa 0xb6c33849459a8e) (w 0x25b45e4801b003e 0x292200dc5ff0352 0x19432842db80ea 0x2596317892492bf)))) (q (q (q (w 0x17dc0498a2f0261 0x31024b8c4f70c4e 0x1232047c3e5011e 0x6ac601448d8c5e) (w 0x1d403986b692e7 0x25e612f814292eb 0x25f661b8a7f1a95 0x11ac25b84fd14fd)) (q (w 0x13f651a8652896f 0x48c4ba8a110d6d 0x266207bc7ef01ee 0x24942918af1145e) (w 0xc0a48039035e 0x6be03981d90baa 0x1fbc5d28c5d09f9 0x1adc47882a489fb))) (q (q (w 0x1d460042a58fde 0x1f243f782a50ca7 0xa94093890e854b 0x1ade194883e854b) (w 0x9ca487c2151189 0x18bc4df4983852e 0x8cc34487089317 0x1642a981cd839a)) (q (w 0x4dc31f81e30076 0x154e10986b68467 0x78c01d80590d8d 0x26ac09b82cf090e) (w 0xa7201dc6730d3a 0xad413340598896 0x99e180830283c7 0x20fa14ec48f1495)))))))) (q (q (q (q (q (q (q (w 0x23143f782131706 0x562181c8690b22 0x154c3f7448f92ea 0x154e167869b0d4e) (w 0xf5435682791139 0x3294406825d0656 0x6b412d833d0936 0x101428d8a3d116e)) (q (w 0x21a43e485970c42 0x20fc45683bd0b46 0x83c1048b8f0426 0x178c33c41ad8fde) (w 0x188420288b714ae 0x21a43e485970aee 0x8245c7825d915a 0x97228dc7ef041e))) (q (q (w 0x20fc5c789bd035a 0xb9c1098209041e 0x233416487ef0aa6 0x17d4142425d8606) (w 0x95c08f42c9855e 0x154e06989488607 0x14a2f1ca0704d5 0x243a0d3c1a70352)) (q (w 0xf163f787dd078a 0x126c2568a3d1199 0x82441f8b8f129e 0x16444628213041e) (w 0x1f243f78869078a 0xc440d6851a8cf3 0x83c1048b8f00b6 0x178c46541ad8fde)))) (q (q (q (w 0x24ec2728c3308aa 0x24e45bc86ad111a 0x84c41f81ad119a 0x21a41e28591118a) (w 0x1e7427e877b0f92 0x136c02d87ef0cf2 0xbfe17f84a2835b 0x1fbc152899b01ed)) (q (w 0x200c091848e81ef 0x2e3c17f80f704ce 0x1fbc109820f0412 0x1f2407bca63054a) (w 0x99c0d6882684cf 0x99e2d0852a835b 0x2cf422087ed09d1 0x232c3e4856b052a))) (q (q (w 0x7ec40685a50b42 0x14bc4b685271602 0x27a402d88ad1766 0x2494109883f0a1e) (w 0x1fbc43e81ad113a 0x2eb420983e4854b 0x6b444e88ad086e 0xf3c32f88ca85ff)) (q (w 0x118c53a84610ef6 0x156c31682ff0882 0x227402d88ad09ea 0x143c4f482a5035a) (w 0x21f44928213107e 0x22fc3bd42a58fde 0x1fbc14a829b101a 0x11840e342ff8516))))) (q (q (q (q (w 0x227414582ff1196 0x9840e342ff835a 0x47a1e2c46114c2 0xb0221bc7ef01ce) (w 0x97c12b84371266 0x4d221bc1ad113a 0x1e7418c85650216 0x209c44688cd00b6)) (q (w 0x4d45c483e4826b 0x18b431783c5086e 0xcac3e486a90072 0xd541ac803505fe) (w 0x20fc5c78925054a 0x84c1078209042a 0x227402d87ef115a 0x143c4f4887d035a))) (q (q (w 0x7c4659413594c6 0x7fc5128272854b 0x67217fc7ef0332 0x3e4306802306d2) (w 0x9cc3bd844b004e 0x8e0aa80bd146a 0x8543ab82ff0baa 0x1a442cc81350a1e)) (q (w 0x1aac33788dd0d4e 0x27844658295064e 0x20fc173805b101a 0x2a8a013c7ef14c6) (w 0xc6407cc7d70fca 0x1fbc45689750222 0x157a17fc1ad113a 0x6ac2918c2b1462)))) (q (q (q (w 0x3dc01382ff0406 0x298c3f789e10ca2 0xbfe3e6825c804f 0xd56413805b0396) (w 0xd6607b8a63004e 0xd6403880230ead 0x72c0ec825d0212 0x1a4446e866f004e)) (q (w 0xa5419386a70d56 0x16c3f789e11196 0x298c2cc81350a1e 0x20fc17380f7104e) (w 0xf3c0fb4023901a 0x178404c8b8910b2 0x2f24088855b02aa 0x22b4038807512ea))) (q (q (w 0x31743278a630846 0x1fbc0d6889d026a 0x9c1aa8202804f 0x1a9c34882730332) (w 0x1dec0628293064e 0x8c31083190096 0x227402d88ad101a 0x298c09a87ef035a)) (q (w 0x8e41f82e701ee 0x332c32b81f1062d 0x1fbc01185ff0352 0x298c3f7821301ee) (w 0x72c0fe82fe8047 0xbfe413805b0fde 0x3e631088ff01f1 0x22340858377090d)))))) (q (q (q (q (q (w 0x126c53f85a310d2 0x22b44a184eb09de 0x301218bc1ad113a 0x31413880f50452) (w 0x1a455e877b0582 0x110420c860d0a62 0x20344658295062e 0x209c09a8b6313c2)) (q (w 0x237435386d90d22 0x16c19486ab0cde 0xbfc109883f137a 0x8c104820f171e) (w 0x227453180f90f3a 0x3dc45687ef035a 0x42c119825c85ff 0xbfc316888d0aca))) (q (q (w 0x19cc39680f9119a 0x1d5c4de83290d52 0x1e741098215107e 0x227402d87ef115a) (w 0x209c5318599035a 0xe540e642ff81ee 0x126424381e50086 0x10e49c86a70db2)) (q (w 0x102c1a180611a45 0x97462e80430936 0x6b444e88ad0b32 0x84c41f82150412) (w 0x9a0e6c05b0fde 0x734084815703fe 0xbfc01188270a9a 0x298c07c88cd01ee)))) (q (q (q (w 0x22b43f781ad113a 0x9c2013c62d111a 0x19bc07a89610156 0x1aac062844b0d22) (w 0xb042e188cb0d4e 0x27841758939101a 0x9c41f8b8f16c6 0x2334109820f0412)) (q (w 0x4d402d87ef01f2 0x1dec01180f7104e 0x298c45682ff0096 0x8e3e481ad113a) (w 0x9e08482290ae5 0xb7a011c0231165 0x2efa02dcca5054a 0x5240d488f5047e))) (q (q (w 0x264c51789528157 0x47c2b9805b013a 0x5240eb862f0156 0x5245df89b880b7) (w 0x152a055c11f01ba 0x2ae08f80ab03b2 0xb1a07bc5911079 0x23c45a082570376)) (q (w 0x17fc30286710baa 0x52402d80ab0352 0x9f44c2411f81da 0x4d60558837046e) (w 0x1b463141ad8292 0x6340c882a30902 0x47c42081ad049a 0x16c05581a90bfe))))) (q (q (q (q (w 0x4d43ec411f8292 0x34c38041358292 0x47c3b381a9026a 0x17fc0a487d900b6) (w 0x2ef40fa89a480b7 0x75411c81c51a3e 0x2ac0d48149106e 0x7ac0a487d900b6)) (q (w 0x8e413e405b8292 0x2e40ab40ab994a 0x47e08587888173 0x1dac09ac5910ef1) (w 0x6ee3b98a8f035b 0x1d920e2c069163d 0x84c3b382eb173a 0x1dac2ca80010eee))) (q (q (w 0x1cb431c8571176a 0x71429886070e3a 0x1dcc53a845f0882 0x7160d684590376) (w 0x1a8a0e6c77307c9 0x181c38e872d038a 0x1dfc01080230b92 0x73424d895b14fe)) (q (w 0x117c22080690a62 0x11843be877314ea 0x1d92034c76b026a 0x1a458d413592ca) (w 0xfec06040698ed6 0x1c143ba41c58046 0x75603484ee839b 0x4d436580e70ec5)))) (q (q (q (w 0x1d7421d85950eee 0x1df41f284c50826 0x1a40e6876b0bfa 0x8c0ea8773151e) (w 0x1f3c27541358efe 0x1a40e68773026a 0x4d4484876e826b 0x2c7a09ac77303aa)) (q (w 0x2a8c0e681350aea 0x317a09ac0690ee6 0x283c0aa41d5941e 0x8de4718a7e83eb) (w 0x24aa09ac1350359 0x8211cc2eb16be 0xfbc1ef4237846e 0x9361d385f308ba))) (q (q (w 0x15dc10c8a9d08f5 0x1f9458f42578c42 0x9763b98a971546 0xa963b082150359) (w 0x332160c1110ebd 0x31740ea42a5854a 0x189439141d58ec2 0x1d82163c115060a)) (q (w 0xb7e15287670422 0x17bc25585dd17f1 0x1894109820b040a 0x2fec2f742fd85fa) (w 0xd5a17fc2130416 0x52417e82ff039e 0xbfe06880ba85fb 0x14a217ec2fd0001))))))) (q (q (q (q (q (w 0x31440543178be2 0x112c44743558ef2 0x10ac21683e90ede 0xd5447b82d886af) (w 0x2a3c29942d99136 0x16dc1f24359898a 0x18ac01143699546 0xe565c5802286ef)) (q (w 0x921e7cac10045 0xfbe2208461158a 0x31c2209cae50045 0x18bc5c9808717ae) (w 0x944172441983ae 0x1cc0eb84190c5e 0x1d42de42518832 0x8a128c90504a2))) (q (q (w 0xa942df44198fd6 0xa943b3442b818a 0x11ee2208428886f 0x8a1fdc3fb0045) (w 0x18a4011448f8bf6 0x12ae2fc80228947 0x8a274c6270045 0x16a42f444f789ee)) (q (w 0x146e2d485ea89fb 0x102227ac5a909e9 0x187c01144098b52 0x100620080228acb) (w 0x8a2d1c5a90c65 0x16a430145b78bee 0x9262d482488b7b 0x2a422eec5a91451)))) (q (q (q (w 0x295401145e18b52 0x17a656380228bc7 0x1f3a2f5cb4d0045 0x16a433845f78b52) (w 0x17ee57f80228bf3 0xbca060c0c10045 0x16a44b342f38b52 0x6f60de80228c07)) (q (w 0xc8a29dc5a90a75 0x16a433643238b52 0x189e2d48ba88c3f 0x1c022bac5750045) (w 0x16a42dd46298b52 0x11de2d484768b77 0x8a218c5a90861 0x1c64011462b8cba))) (q (q (w 0x18e62d48c8e8c67 0x8a32bc5a91905 0x16a4657465d8d76 0x19b62d48a788cbf) (w 0x214a338c70b0045 0x16a42bf46798b52 0x1a265a580228aff 0x15f2203c5a9080d)) (q (w 0x16a425e457d8b52 0x11762d4845c897b 0x90a120c5a90481 0x16a46c942438b52) (w 0x3be2d480ee8d6f 0x692273c5a909cd 0x8401141a58b52 0x1aee2d48ad48043))))) (q (q (q (q (w 0x1372363c5a90fad 0x16a454244dd8b52 0x100e2d484028e03 0x512183c3070045) (w 0x16a414441458b52 0x4be2d4812e8513 0x8a13dc5a904f5 0x16a424b405780ae)) (q (w 0x12ce2d484b2892f 0x8a33ec5a90cf9 0x24c0114247848e 0x1c164b880228127) (w 0x8a384c5a91315 0x16a445e470b95c2 0x6e2d4801a8e33 0x8a06bc5a901ad))) (q (q (w 0x315c011471d90de 0x3e62d480f88e47 0x8a055c0ab0045 0x16a41264023846e) (w 0x9364388d24846f 0x36122d4c5d71049 0x164444d475782da 0x1dee60584088ebb)) (q (w 0x5fc1098cc90919 0x75c091812702fa 0x12345c984d0891b 0x1ed2268c1d70c5e) (w 0x148421e479d8b2a 0x224091817f0256 0x2243ce47c9824e 0x75c097871c8f3b)))) (q (q (q (w 0x2243ce86e50c5e 0x1ec23cec2690f92 0x27743ce47b1852a 0x27745f5896e8f3b) (w 0x1f244c380890f3a 0x129417887b68f93 0xff41c847b78216 0x1bca1c8c1250c5a)) (q (w 0x3ac41a43fd93e6 0x1a84420893b1562 0x10ec37986cb0882 0x24c0528789045e) (w 0xe4441981550222 0x1f244098843106e 0x5623e7c7af0bfa 0x1f3e3d787cf177e))) (q (w 0x317408485c10f11 0x8bc63b80bd130e 0x6643e488131086 0x7ac2ba87cf0baa) (w 0xf9f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(3,8412526041763293757582),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,14564114486),(11,1080966727188471920),(12,14362001441),(13,8523413693229625106547),(16,121510666362994),(17,8412728729038178885746),(18,14362787926),(19,1058448728513732635),(20,37782510941183410327478304),(22,16107618358),(28,16980558059),(29,567608602161276519391595796357003050434577),(33,20771459326486016481161409988053434394),(37,1085492869622636697),(41,1035928528602734689),(42,909822242820571275),(43,9187496482082192269426),(44,12618117929805699014681),(45,15503646784),(49,62871669594184056575180936),(50,135801901277238),(51,15436824666),(52,1013429227599626264),(54,594282250333222840224126910603),(61,1228827),(62,5050916748228279694518374927654944),(63,564566249851293671611146838159),(64,900812294048522374),(65,114910240563337),(67,1058448728514699406),(68,14429839495),(71,8892357587952801079500),(72,846853145309220565352855535686),(73,9076856557181527548018),(74,2028471242300489109506482273075206),(83,931005870987166365753912754266),(85,72846304054465343981478002),(86,126034796605192810220724249),(90,8117414168678488023180),(91,12550643854),(92,56826155056903920744022155),(93,63173790476715710720688274),(96,6369285755798545470503273898672187),(102,1008889889078911009),(103,614092617278932527193330368646),(107,74355800919350063542624371),(108,126453636219014),(112,1035948325248360595),(117,12987070831177367224352),(119,609136020606783708958334959731),(121,16644882552),(123,131954280882240),(124,76473450479741744631783539),(125,7969961829224554897542),(130,65289816381322892860866696),(131,557138306461838821665126088838),(134,122407096840672632358789126),(135,75264118800228997047910600),(140,47153494035810483368894497),(141,819741453911638070),(142,1121531562716274869),(143,7084252335878412132379),(144,34760011924706101771714630),(150,9298212941231439978587),(151,75564763627946491797192819),(154,123709487775768),(158,66800826086393288456257672),(159,8634085111984552419361),(160,8154433764214355206280),(162,76171514159206626265301107),(164,1581239),(167,9150449853955188408377),(185,32040223802813787805122570),(186,15436529718),(188,91819019944070),(189,94018043199622),(190,98416089710726),(191,124804368777350),(193,37783175050993312446734415),(194,92918531571846),(195,95117554827398),(196,99515601338502),(197,1139547610023657645),(203,194620672491619),(205,11843327642267988451354),(206,33853797224871842992676870),(207,129205167079578),(209,14362820694),(210,8523413677836462268531),(211,824254950284402785),(214,16107372568),(215,76473782521114177125417099),(216,626472622171585122908642083016),(217,71032878224384719387189382),(219,986406528176316550),(220,1139544861244620988),(221,1013426478417903640),(222,619044377583625478490983923826),(223,1228945),(226,6369285755798545470506022677741627),(227,1121528813870317752),(228,94905289043713214034190362),(230,15436283928),(232,616568497062287809880083726488),(233,8560329705973458714759),(234,968360241749172248),(237,129205234262155),(238,9298023790046486437952),(239,1008911880117420065),(240,118207231901720),(241,75264635128894884081246356),(243,1414190210337841178),(245,15705047104),(246,12654984380961251581974),(247,9224430507025579278504),(250,118207835881496),(251,66498447057536491931697290),(252,284752808613717738307371589657),(262,846816881224440323224990384150),(268,1139543212648243401),(270,106114952863856),(271,12987016787981905428497),(272,1085496717980950733),(280,123709823565878),(281,517276387849255355810583870719605722005521),(282,36574249186331140179812377),(283,616566683415326501548720259187),(284,63144820787425168969048615455581233184),(286,309519768837001462063827255318),(288,9335169526510470668403),(289,9076779987190963822707),(290,284755528844462396549617623062),(291,69823878784448974503985266),(292,837769598330101875),(293,1139536065151049873),(294,1026944424796692625),(295,15705260122),(296,1116995523670302840),(297,1974417),(298,12765583798203610259485),(299,76473708761182572614697112),(302,76473708761177074854723608),(307,8892398123648451920038),(309,16510705883),(310,16913350780),(315,9224218816399394627726),(316,1932097572630560800),(317,76473229087284363451900019),(318,1085492866602918063),(319,1121521666641600657),(320,8855446079355061403737),(321,8265006138415116664865),(323,139104932946103),(324,75264709050995660817580147),(327,76473708761182573486997692),(332,129208120205527),(334,76473782525632072283234459),(335,626473226634517448222305894580),(338,1008889883777048600),(339,869296444452053046),(340,16644964472),(341,15052993570294320398402),(349,1121498023584800846),(350,611613412322217341253833842859),(352,5792975780659187466264),(353,128655343345722),(354,3449203),(355,16980074653),(356,1121496924475826326),(361,131956428898385),(362,1008901984512835617),(364,326708295049998853493360253717230616502304),(365,12282355847),(366,127005875388566),(367,1008889889145757720),(369,126456051654710),(374,9335137998015014060236),(377,75565981279712735988891763),(378,1135009371148263485),(380,15101263965),(381,9113718516837315223706),(382,16980123835),(383,63173790476715710720655495),(385,8523229028602338467990),(387,9187564043223428407410),(389,616568497025434866224006029481),(393,9335151509361906786461),(395,1121523866068074662),(396,1135012671898730652),(397,1445688469694595114),(399,6862837367098044964922),(401,8670983144970533838963),(406,96718677800160054364004384),(412,8892339564757191819439),(413,12987070831177367224400),(423,12618009843414642122777),(425,846849518089030855946956030024),(426,8855256894083166822423),(427,846825948315481241548315213846),(428,9187564041576979865757),(430,309521584070549423609117614102),(431,47153494035810481221148689),(432,15385102504420222361626),(435,131953609793590),(436,1139543212178546903),(437,127243279833567804797796360),(438,16108044367),(442,37783396492986989851140125),(443,16845856882),(449,128653330079772),(451,12175328513094859710474),(452,29319808829438023770046493),(453,8302021236950171861131),(455,626470506071762928445400178892),(456,581901642342913178174944862346),(457,1966314),(458,15503679602),(465,15436611648),(466,1135026959375114318),(470,1950127362490720288),(471,12987052816778924843040),(476,940939013525403965817992208413),(477,14429692051),(479,1026944424864219289),(480,135252279746707),(482,616566986015761329824378577077),(484,1121523315976298665),(485,102814740168732),(486,1040455773166362759),(487,16980435058),(489,1085492868750647441),(491,1026944424528289937),(492,1876081),(498,1085492869623152855),(501,9298244509318174744777),(502,8412728729038447386839),(503,846826250805483333048840445974),(504,1126029114224631947),(506,1261707),(508,9335079442422288679059),(509,120410953375858),(510,37782326473739374294351901),(511,16108044394),(512,120410684416114),(513,616563660842500528296580153459),(514,1139544862318485692),(515,12618536779965616816195),(516,981901281160478835),(517,1085492869623152852),(518,1121528813870252205),(519,57491484122092335728539755907505143818),(521,16712032370),(523,8892375604000712237256),(524,842266599142613106),(526,123709555286161),(527,8633783371911648034922),(530,3579439765654531617179110517549393493321203744),(533,554655172754491303161277718551),(535,75264524660127665212891353),(536,121510196109427),(537,120409141239986),(539,1008911879848075288),(542,128652659474566),(543,1116979029653635192),(557,74962477478983017499279494),(558,623997044508981732303608873075),(565,1121528813669064924),(567,1121521666105114777),(568,968375087236817043),(571,76171514222283411877986419),(572,1117015867454570701),(573,1540350375411466262),(574,1080983763846643793),(576,9187564043223428407462),(582,8670839012187654283398),(583,16577388658),(585,1286283),(587,75565944363699989470396531),(588,4612172457769041354784),(592,819754099772031030),(593,16846119026),(597,16577650802),(599,1581201),(600,75868987551918382066147547),(601,571997215223580456965610479731),(603,1121528813669064923),(606,9335038907275722072179),(607,9224398960386234507403),(616,8670992137874325233798),(618,1022423230030520473),(619,12987016787981636993041),(620,1135028616763613340),(622,626468390340871114055342456947),(627,626473226154857060261531623539),(628,16846250098),(634,15705333875),(635,129208120270962),(636,15705358563),(637,16577749207),(638,1117027411990839411),(640,13282160193960348811304),(648,15436562490),(651,76171514199766513923891408),(653,1135041810500321395),(654,1108012517295571118),(655,4685689757393953241241532473016346),(656,8670987648018593210506),(658,15704997946),(662,14698127510),(665,1121521666642018461),(667,15705309280),(669,76473450479734596463829107),(670,139103657795805),(672,871585959134110364018242494496),(673,1261713),(674,8634085138375918829601),(675,1139547611365875895),(676,344407298161287724538416036308078697906198),(677,100616790794378),(681,1040432681274695833),(682,36574286124867380379582496),(683,8043645190835213647905),(686,9076843046387410395305),(687,9113750042584395628682),(690,16980598898),(691,986393881913376832),(695,284753715308100463677694885914),(697,1058448728716075162),(698,15772475506),(701,9335178533709792256157),(702,74355800923858062693179507),(703,9335169523210190692467),(705,1121528813870317737),(707,1080994218401956012),(708,8043428983966091452445),(709,76171551088751611135492266),(710,1008911879848984609),(711,8264843959346414444571),(717,37783396492999085485949016),(718,1022573837773095336522956595222),(719,36574175444400737622622240),(721,9298289545313575714931),(724,8855301948774091194429),(725,111834013960417611940257874),(728,13651113095329869389874),(730,139103993389271),(731,16577781874),(732,1008911880116879393),(733,75564763627949240576204915),(734,9150697576126098096243),(735,7084369463005371957271),(736,309502843506551433487194472470),(737,1116998272919207993),(738,13909362977973501091862),(741,13872496542212319518776),(742,1139544861915488429),(743,12618009843415447429145),(746,129204361674891),(747,8855301932278463569979),(748,9298276025714439290973),(749,65289816507438526236926088),(750,15436898419),(752,76171514222283411542409331),(753,12550856818),(754,111829918476942290041921591),(755,15436316700),(756,1139540463198052466),(757,9187564043226247241842),(758,1108003719927160967),(759,9334921798841533825192),(763,623997044324473769616368926835),(764,1040433780785995891),(765,16779108466),(769,9298280544710786883699),(775,1581225),(776,106115020071065),(779,74357793401862564006551581),(781,9335065932722179743897),(782,1121523865061097589),(783,626472621950215185175605215347),(787,76473782579684614801662067),(788,74355800919345115539062899),(789,16980303986),(793,16510574706),(795,849264650346164774728439889952),(796,9298239943588489093232),(800,9335065932722649694272),(802,9335174027362191507637),(809,1058448728514551943),(810,9187586568371209511065),(811,76171477031524700146016371),(812,14942159955973048975366),(813,15089733908562725388294),(814,15772082290),(815,621516630405067988447014543475),(816,2810167),(817,3547451),(818,10268778631),(819,118209782366265),(820,3219733),(821,106115087081526),(822,626472622134709627167821955187),(823,3449113),(824,16980041842),(825,3416349),(826,3514653),(827,3547421),(828,7626810007715084128178995918143544),(829,3187015),(830,623997044324473769616368795763),(831,3186983),(833,136904970133723),(834,129208120205495),(836,15503941746),(837,11807033199947460124704),(838,1139544862318485724),(839,5050916748228279694518374927663136),(840,3383607),(842,702645114417717281),(844,3547447),(845,3383611),(846,3416379),(849,14020088512500852293692),(850,80273610948675),(855,3547457),(856,14429593735),(857,9150454358654328406168),(858,1035908187906162790),(859,74356723270068946821365875),(860,1080944184179867760),(861,9076635854412245426291),(862,702641815480746012),(863,1121502422704242712),(864,1126003273486385299),(865,1116972981198831736),(866,3187019),(867,76473782579687363916177523),(868,4543789635498434097596882393235481),(869,37783396492986988307603485),(870,3187027),(871,3383639),(873,36574286205931623916429337),(874,3514711),(876,3383643),(877,2332704912893443004169322554933273),(879,3514715),(881,136904970035415),(882,1053922586415644778),(884,129758144512187),(886,37782916796570231252451357),(887,74357498236005666428141736),(889,11585118278274758623261),(891,262474119589653374185372729350),(892,106390084321065885076029457),(894,9187586566722344992934),(895,14429667463),(896,75564800543960885569601651),(897,1013428676367556761),(898,71032915280008501645238386),(899,837768498281513018),(900,71031328720404376762794099),(901,15772344434),(902,6789090952341408063631),(903,3416435),(904,3383667),(907,684613669787197518),(908,74355800919350063341297779),(910,71031291772857637833588850),(911,1117024664621424808),(912,1134992873239355453),(913,1107986124788359282),(915,1139534415615557660),(916,11806208973589243494429),(918,3416445),(919,1917158),(920,702640711069343769),(923,1116998273120780461),(924,118210050629785),(925,8855121781696299016225),(926,1121521666105204940),(927,76171551088751605766504582),(932,15704752156),(939,864770299802165273),(942,131956428505167),(943,684627416971264024),(950,864776895597092923),(957,72543851193611646823170163),(960,9335169500119573962904),(961,85771638923292),(967,8043645190834743615543),(974,968376735967035447),(977,1053941280395296847),(978,98416626581638),(979,12987485177736650776608),(980,1139548159443673269),(981,837749804301860922),(983,968379483135492160),(984,309521584070553915114050027549),(986,80273610948686),(987,940939013525403961419945697309),(988,963869287847886934),(989,981864992377716826),(991,123158255796320),(992,125903880405126),(994,4464634531228745654297),(996,14429937839),(998,1163291),(999,623991603198879142419123068960),(1000,284754017687192385712879280150),(1001,1135006073687965820),(1007,9150593946049359388705),(1008,44131105699797613446176793),(1010,9335137998015148269772),(1011,136902151151773),(1012,1008927826593251472),(1016,125359158403281),(1017,123709488234649),(1022,76171514222288359344644211),(1027,8265006121922442043416),(1036,9150593984536695742522),(1048,8264843959344669401113),(1068,1026944424058880157),(1081,9335137998015014084826),(1084,7084256871918599192640),(1087,916113412467674390415538610231),(1088,14698127495),(1105,9187586560122657620120),(1116,136904970133691),(1128,1966310),(1129,10469859356),(1130,16108011694),(1131,123709823836313),(1132,9150666047626010296409),(1133,194068164837408),(1134,3449209),(1135,3088705),(1136,1080966725309087856),(1138,609136020975763665466160767176),(1139,1282437145588709876344517400990511179273355296),(1140,8265109701964690702432),(1141,36574286124865180886564896),(1142,963870386017124486),(1143,2892091),(1144,98416425255046),(1145,1121530463137759433),(1146,1058448728514674830),(1147,8855419025868775497821),(1148,8855446047466539458593),(1149,74051171000361621890990112),(1150,12987016787981636935697),(1151,139104932946151),(1152,9298276025712023183453),(1153,623997344747949572024136073370),(1154,16644915320),(1155,11437526296992653131814),(1157,1441220604597854264),(1158,37783396492986988307562525),(1160,2629947),(1161,8154325639884241059904),(1162,1139543212648366288),(1163,10469908508),(1164,1044962122311065775),(1165,1126029114626752651),(1166,9335178533710799323338),(1167,309521584070553912365539541018),(1168,123709018415257),(1169,1715924790516776992),(1170,16779108567),(1171,14429659278),(1172,14429667481),(1173,11806479192865622130720),(1174,13023964301730452537376),(1175,7932780074412939157537),(1176,616568497394396776992341328040),(1177,1013428123927216264),(1178,1134987380043858044),(1179,819735406127923254),(1180,1441220604597854240),(1181,3514721),(1182,2892097),(1183,1445708812874547232),(1184,968370137689366662),(1185,132506252411081),(1186,8486511163792654278743),(1187,37783396492986988710068253),(1188,1040432681274695830),(1189,2842939),(1190,4612208486017445355549),(1191,3579082725450198769693),(1192,1134987379708313724),(1193,864771402066083904),(1194,1008886590141939808),(1195,837755852756664378),(1196,9298028310144627409052),(1197,1139536065151606984),(1198,1139548159443738797),(1199,137451168718902),(1200,36574286084320138514333728),(1201,2629943),(1204,139105000005852),(1205,3449175),(1207,819735405792378934),(1209,127005338452103),(1211,1139536064883155144),(1212,6936809037162194616460),(1213,2892119),(1214,1085492869623144601),(1215,788210208669253766),(1216,14315123807345938333762),(1217,11437526291493953937430),(1218,16107700288),(1219,11745312907),(1220,10336018579),(1222,16980558011),(1223,3579082729848245288992),(1226,113643639274792352479641625),(1227,102814740168794),(1228,96217603424395),(1230,1974445),(1231,76168082312639050517200922),(1232,18136064262251954405949466),(1233,18136064257745605194104854),(1235,14698070163),(1237,3416411),(1239,1441187618846122001),(1240,138551418126448),(1241,12987052816778589241376),(1243,9076843046385531412655),(1244,1040432130981970062),(1248,9298212941231439749181),(1249,6862891440529069260833),(1250,121508115734677),(1254,136905708314808),(1255,16108044462),(1256,9076626847211648532614),(1257,1135030266030686301),(1258,238048629981240),(1259,9224425999578197868682),(1260,864792844959056016),(1261,10067066958),(1263,37783211921949166198521888),(1264,16779256039),(1265,27808651491857247890653213),(1266,12282183827),(1268,135797337276502),(1270,34760233285634986286137366),(1271,14698602643),(1272,8486340029207381065789),(1274,1693481561117065272),(1275,1008926723457204320),(1276,188022327369750),(1277,55616786497414924738887814),(1279,135797739929686),(1280,9150639008432972570679),(1282,1135043453391888462),(1285,12953518141),(1286,13651153631026661179442),(1287,118207634554904),(1289,69519950030899164897984651),(1290,1116976274834137143),(1291,15827824379233628250182),(1293,6863008486290155315225),(1294,14429569159),(1295,135797739798606),(1296,221207),(1299,68010047157495888950247560),(1301,9335174030110903509197),(1302,12765664863547799822362),(1303,1126029114626760843),(1307,1139543212648317098),(1308,96216797241383),(1310,1139543212648267957),(1311,1112512261316673590),(1312,1121531562246471833),(1313,13651108582383788974135),(1314,16712130787),(1315,16577749175),(1318,1026944424864284817),(1319,8633913992245169840270),(1320,80273879416966),(1321,11585073225236054728730),(1324,1121523315305160857),(1327,14020088508102268911676),(1330,9187564043226314383574),(1332,7084252354570109820987),(1333,123709823836373),(1334,96218408665227),(1335,74357350617011035043365014),(1336,8892357563210836279438),(1337,1103507267595632840),(1338,1026944424662982860),(1339,864795044787683484),(1341,1121521666642092236),(1342,76473450479742294387597524),(1343,1026944424931451080),(1344,13872496542762007986201),(1347,16617114724944771795730637837180223498),(1348,139103322177693),(1349,11437499272096421175334),(1350,127558852821175),(1351,1085492869623087313),(1354,15101264077),(1355,1117016417008984216),(1357,15101296841),(1359,11409866894),(1360,1139536065151565969),(1361,1139543212178546904),(1362,1108003719927636118),(1364,14020088509750865256508),(1366,8892357563210836312206),(1367,9187564043226314358984),(1368,9187586557925178097814),(1369,9224426000128558121164),(1370,1966187),(1371,9076838540038198575247),(1373,1121530463204991160),(1374,1026944424662892697),(1375,9335151504965135564988),(1378,12618090910408166268950),(1380,86321931640974),(1381,96218677321870),(1382,29319845736440270149648410),(1383,12618090910408166268998),(1384,309521584070535900715876286496),(1387,86321730297995),(1388,1544765462205054998),(1390,139101174431901),(1391,1116998272918601785),(1393,309517654397557380915957006361),(1395,139103322202320),(1396,4612122915974116999197),(1397,12013748371),(1400,963870386017198219),(1402,1130540410768654489),(1404,34758831188952051053969430),(1405,10336018567),(1406,15100256345),(1409,1544764912113598486),(1410,9076834030941080535240),(1411,1026919682631073959),(1415,16510656726),(1417,8117522241875204046988),(1419,1121530463808970968),(1421,128653061644312),(1423,15704719384),(1425,9187514500331140169928),(1426,9224435015574619898060),(1427,74962256266689966742110352),(1428,12282175630),(1429,16779255991),(1430,12765561280206010277917),(1432,1121528814205984976),(1434,1228939),(1436,1044962120432017583),(1438,596758433233301074223644999712),(1441,1108012508973162535),(1442,981886983818403975),(1443,1026919682631098536),(1447,100065894080566),(1448,15704965174),(1450,209461327659064),(1452,37783396492986988710043665),(1454,8264830478787793731680),(1457,16779108535),(1458,819741454247182390),(1459,277331515939597768003812868140),(1461,132506990485703),(1462,563003285641371677),(1465,139103590383803),(1468,37782510941179012280967200),(1469,3039579),(1472,14020088505352482938909),(1476,1026944424931295389),(1478,12986944727638820380743),(1481,1126002723327918234),(1482,1026926829993582727),(1483,37783211921949165929889821),(1484,1108004270019068057),(1485,13651153631026661310546),(1486,16510705851),(1487,1139536064882999453),(1488,120409074057386),(1489,11745280135),(1490,11745304711),(1491,14698094739),(1493,11806353092076122865689),(1496,277331515939561726010775109666),(1499,106115087310902),(1501,84122774093878),(1502,864790096045736000),(1503,864787345521631296),(1504,99517547561103),(1505,12282183833),(1506,864793943195304000),(1508,9076838540038198575238),(1509,12282388627),(1510,135252212498579),(1514,1026944424327389329),(1515,1126002722925289626),(1518,118209782104209),(1520,810742502202245148),(1521,1013422628717961364),(1522,96217066496016),(1523,118209245298823),(1527,9335165022362093953205),(1529,1121531561172869304),(1530,9298172442927037055132),(1534,828755250437603476),(1535,12550791307),(1539,135255434240214),(1540,1135030815786868892),(1542,8892357587952868196564),(1543,123159598211216),(1544,12987016787981905813536),(1545,7969898747490334834833),(1548,8855401009271242760281),(1553,10268844167),(1554,1117015867252736089),(1556,131955691233424),(1557,120407731691654),(1558,963853889651286094),(1562,1062978719844098218),(1563,132506252288153),(1566,869294795721416758),(1567,9224398981279572533402),(1568,1026944424528707788),(1569,9335156008563756302517),(1572,1134986279256858705),(1573,702640713217220636),(1574,1121521666642018508),(1575,14698340499),(1576,137454725931226),(1577,12282208403),(1580,7084252339176946802713),(1581,10537255051),(1582,11745337483),(1583,11745280145),(1585,9076626847213594755210),(1586,824254949210833034),(1587,9224435015574149742731),(1591,1026926829993582734),(1592,1116991675178483832),(1593,14698274955),(1594,846818694760842776950768074774),(1600,8412728729038313152669),(1602,1062978719843836079),(1603,124806650757288),(1604,74962256293718160435437736),(1606,14698029195),(1610,9150404784419448447030),(1615,9298285045013624406186),(1616,103367622207080622914215958),(1619,309521584070576447957808676896),(1621,1040449723772100783),(1622,981870485908709403),(1624,11437499272096421175318),(1626,1121521114201645228),(1627,519992851802214254281273122905),(1628,136904298914000),(1629,10201473048),(1630,54408008319310178454085665),(1632,1053941280395296874),(1633,810742502202146832),(1634,98967590600782),(1635,9076626847213997572243),(1637,139103993389239),(1638,1008905284121591904),(1639,47153494062834282639663137),(1640,702645114417979425),(1641,1974465),(1642,702640713217089569),(1643,1035926881885814886),(1644,94911671576630870917136428),(1646,136905708314840),(1647,113643491624268673533354039),(1648,995412625906122888),(1649,84672664182919),(1653,74355800923858063028699251),(1656,1324114368224616471),(1657,74960116241692341310070841),(1658,10537345171),(1659,11745312913),(1660,50478224155869445255217178),(1661,12282110087),(1662,10537279627),(1664,1121530463808970936),(1665,1080962878159519856),(1668,1026944424595398801),(1675,70729650663315482233585806),(1676,111829881506892948957519927),(1678,1693488165703065656),(1679,125356406562984),(1682,1026944424863801489),(1684,139101174407321),(1685,8855301930079440609313),(1686,981883686357368922),(1687,1116976276981882958),(1688,9150422813660022513722),(1689,106394622395774242019573792),(1690,6862873421734660751393),(1693,9298275989428407902297),(1694,9298275991627162722397),(1695,1134992874514653262),(1697,8043618171438351753274),(1698,1026944424058912921),(1700,8855139800492855271457),(1702,74357461319992921386205318),(1703,609136323207223068872374845608),(1704,8634040080387332194393),(1705,8486484144393913065499),(1706,842273747645841542),(1707,8486466127797655748697),(1710,15436873824),(1711,16913318012),(1717,8486484127351483146333),(1718,1581229),(1721,74961665921321318558793817),(1722,9150666047630171045977),(1723,139103724593335),(1731,12550856851),(1732,7084337934513203847201),(1740,1139539913509257386)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe00180730365 0x4d20d9c7cf0745 0x77c21d815d08c6 0x1d141dd80a50f12) (w 0x5540ac8071177e 0x1d1410a80f68faf 0x1d9c3c4815d105e 0x1f5c3d780d518ba)) (q (w 0x3de0d983a30bfa 0x29aa0d9c135100d 0x22c1178bd50046 0x4245658037133e) (w 0x33dc023804f1812 0x1af43c98071191a 0x1cc4149816d0f2a 0x1f244e181b302be))) (q (q (w 0x6ce07280d501be 0x283c0b48941001d 0x37c07281b318ba 0x89c025875e8367) (w 0x61c0c2816912aa 0xeec5f28d890f82 0x1f5e03a807300e2 0x10ec052835f17c9)) (q (w 0x77c398813508c6 0x1c403980750fae 0x17f40d9815502b2 0xd7e1e3894e8367) (w 0xa4c0a784690ec9 0x1d92398c44115d2 0x2b3414983e11732 0xe5c20747d795d2)))) (q (q (q (w 0x4dc52f8c11007a 0x19cc396893b090e 0x1a9c35486ad0db2 0x1a3c5d58b97104a) (w 0x1d94698829308a6 0x206c39887d7124e 0x17f440e882b0f0e 0x1f2407b82f50366)) (q (w 0xe0c3b6403d93a6 0xe0e11789a105d2 0xe5e5f3899902f1 0x208c41483c514e1) (w 0x16442ca8947104a 0x20ac40d803d0f0e 0x1a44545881f102e 0x2b2c19381990d4e))) (q (q (w 0x44c02782f50406 0x6cc4c381090252 0xf613480730f92 0x1440278d990585) (w 0x2a2c05e881702b6 0xcac353869104e6 0x66401e87c900e6 0x270c6cc83828587)) (q (w 0x3540848051009e 0xb0c0ac815718ba 0x66401e80730f92 0x1a9c3488cb0807b) (w 0x29b2161c52500a3 0xca201ec073007a 0x6b21c1c11305ea 0x35421a85c3038e))))) (q (q (q (q (w 0xa4c0ac828b04d2 0x17f4039803d0a4e 0x35465d43c58642 0x1d7c1e285390ef2) (w 0x37c1e682930b86 0xf16073832101aa 0xe44a881b30479 0x1eac3da85950dca)) (q (w 0xf342fe83c5007a 0x1f2419080df017a 0x19242c08c42807b 0x2c12190c1950c96) (w 0x52a1e2c64f0806 0x168429440b38166 0x13e402b414b8c9e 0x25ec5674057860e))) (q (q (w 0x100e3108392860f 0xa92189c5850625 0xc4c3c2440f82da 0x1ac44aa43138942) (w 0x20942c88816886b 0x340c2c88cc488a7 0x1616038800089f3 0x1d041088223139d)) (q (w 0x18843c281650e63 0x1f766b682a68faf 0x1f743b1816b0e61 0x1f5c187832f0c42) (w 0x308c5dd811a8e63 0x1d043c2811b99fa 0x1fdc0b7840f02ce 0xafa398c4db0e62)))) (q (q (q (w 0x11e215fc4a1040a 0x257c3ea4479898e 0x1f7612587408faf 0xbce248841105e5) (w 0xd24208c3ab1625 0x2bc403f81f68923 0x12441a184590836 0x2a6c276815702aa)) (q (w 0x200203fc1170976 0x2e7c4ad878502c2 0x19ac3a0441b900a 0x5b40b587f70fd7) (w 0x1d04009841c8fdb 0x2004265878502ba 0x106e3b1841b0fda 0xa9c19783091879))) (q (q (w 0x2edc25047ed842e 0x594400861b1a52 0x128620d87ed0e82 0x59c0b187dd1001) (w 0x12843fb461b900a 0x1f52250c41b0c36 0x184415c82b7057e 0x106c0b787f715ba)) (q (w 0x12843c284cb1002 0x1f765b28b4e857f 0x338c068813b1825 0x4ee4028b9f0fba) (w 0x1f74671806f0279 0x2e7c018813b0fe2 0x1e1415f8741100a 0x1fda018c41b0942)))))) (q (q (q (q (q (w 0x46c3c2861b0fda 0x20040098aa080df 0x1d8c402878502c2 0xec42c3411b80de) (w 0x1924326814d0c42 0x88c61e826104be 0x4ee187821715ba 0x5b440080131511)) (q (w 0x1d8c018813b0fee 0x1e02037c11b00de 0x2f8c309826101fa 0x46e18784eb0372) (w 0xc4c4ae84fd0ac9 0x1d8c35f8611054e 0xcf40e0830f0266 0x46c400413b8686))) (q (q (w 0x1d04018813b02d6 0x6e208dcadd00de 0xc3c54d84eb14e6 0xa9c398895c8277) (w 0x4ec400816b0ec6 0xc44028add0236 0xd9a08dc06f0e82 0x20043b187fb0096)) (q (w 0x46c3fb816f02d2 0x46e0378741100a 0x59409dc2311001 0x1bc3a0811b0f0a) (w 0x4c54a40318062 0x20040b287ea80df 0x1be3c2806f0237 0x349408dc11b0f09)))) (q (q (q (w 0x58409d413d900a 0x4ee3c2813d0ec6 0x5943b183bf1001 0x201409d874102ba) (w 0xd9a037c06f0f0a 0x2edc153413b87b6 0x1fc438180350282 0x4a426c80d1100a)) (q (w 0x5743b181591776 0x46c0ab866b0e82 0x4f63c2806f0062 0x4f40b0c01309dd) (w 0x58408d413d8236 0x6e6068893682c3 0x11fc5fa8ce10196 0x4f438180830062))) (q (q (w 0x1d8c40281610fe2 0x46c335874102ba 0x2ea118c78500de 0x1ffc53f8ba70372) (w 0x20c0a082b10462 0x1fc409e811b0e06 0x1d8c402806f02c2 0x1e14335874102ba)) (q (w 0x4c09d84ee80df 0x20040b187410ff6 0x1e1403787f702ce 0x46e62e87d480df) (w 0x4c080413b80de 0x2eec4b78159002a 0x560378cf50276 0x2c44b78ba50fa9))))) (q (q (q (q (w 0x1bc08d806f002a 0x2e241ea802c802b 0x2c640284eb09de 0x3422080c01300de) (w 0x5b43a088010026 0x1d8c037880502d2 0x5ac3f5406f802a 0x1bc3fb81011002)) (q (w 0x182a00ac0150ec6 0x13a43eb406f8b8e 0x2c600980b08203 0x18ea08dc0650fa9) (w 0x1d2209dc6a90e5a 0x77a09ec24f093e 0x1f7c420414184a6 0x6e6263834882c3))) (q (q (w 0x552118c7270c99 0x8543ec42bf8226 0x1e1c0b3881c8627 0x2e94000433d9026) (w 0xf601e800086cf 0xec6392860d1209 0x42c39482e90335 0x22243cc883b1046)) (q (w 0xf56298860c877f 0x220a08fc11f1065 0x237c193441b8b1e 0x9ba24fc2950c12) (w 0x6b2250c27119e2 0x13f621b84d999a6 0x8bc562828b15b1 0x2094445828115ba)))) (q (q (q (w 0x23f43a5458785fa 0x1b5449d8c75158a 0x184e69a881c8b1f 0x111c61282b31999) (w 0x184c65886970b1e 0x84419781c10516 0xc3c2c38001040a 0x52401880c505fa)) (q (w 0x13f466985878032 0xc5a2c7c4cb0982 0x13cc28c88390a7e 0x66441b89ed0692) (w 0xa4c3c785c301e2 0x8bc1348cb104ea 0x8340b68c748a33 0x120c1db885c8c27))) (q (q (w 0x111c44183e9085a 0x1a5c36a86df0c26 0x64134842b0a32 0x429f89b68857) (w 0x151c30a45199aba 0x28fc1a4851906e2 0x111c2258c25112a 0x13f421580150882)) (q (w 0x133426084cf0032 0xdc6265858f0936 0x21742c882531135 0x20ba28cc835019a) (w 0x137c1f484830766 0x1b9c28c816d0aae 0x184c36886cf1356 0x130400c84fd06e2))))))) (q (q (q (q (q (q (w 0xdc6265858f0936 0x34ac41d83d30a75 0x20dc41785910b2a 0x5b43ab88370692) (w 0x4442c2815087a7 0x225c2fc8ad712aa 0x20d4066885d0b2e 0x541b880bd07a6)) (q (w 0x133c27e82830856 0x163c24d84cd0982 0x254a0a8c2c70996 0x1d5c1dd8cfd0d62) (w 0x5442658437106a 0x7f42af8bee858f 0x52435980010426 0xf4e497895486e3))) (q (q (w 0xdc2215ca1d02b2 0xdc618784fb0be6 0xdc453785ed07a5 0x102426784cb0856) (w 0x2b7426084cd0776 0x1d3a1b8c151095e 0xf4e44a877302d6 0x316c02289790171)) (q (w 0x12bc1e983710226 0x54426583bb15ba 0x37c4744045861e 0x124c1dd84348173) (w 0xb1c066816d06e3 0x132c0a88045086e 0x3360b68830808b 0x10dc0668c591069)))) (q (q (q (w 0x20e4665883a819b 0x54641785970b2a 0x12140f580270fb1 0x204c34c89ab04e2) (w 0x8343e886d70da2 0x54401885bf0b86 0x29ec53a801907d2 0x5743a2841d0882)) (q (w 0x1e243b386411226 0x136c24d8635106e 0x11406684b9098e 0x1c45788062804f) (w 0x57c3ca415198be 0x11c0ab420d8ee6 0x1d82023c0630116 0x11c038878302be))) (q (q (w 0x834550837d17aa 0x8344ad8695019a 0x33426184c7004e 0x5440004027808a) (w 0x2a845ea837d14ea 0x524022804792b6 0x18e26384c3004e 0x31436d80f10fa1)) (q (w 0x84428e40f18216 0x640a4853d0bfa 0x1e542f7870701e2 0x126c0ca818f0ee6) (w 0x85c0a48031008a 0x11a031c063004e 0x5240228063110a 0x131c25c84c3004e))))) (q (q (q (q (w 0x1e440ae876e808f 0x3c43a140638e96 0x524018801905fa 0x12cc29e40f182ba) (w 0x1d3c4ad80f102a3 0x131c013849b02ba 0x3c602284b900c6 0x1e5425c84c702a1)) (q (w 0x5460788727008a 0x1e7c321853f1575 0x8361458297065e 0x1e7c22085c711e5) (w 0x1c3c6508ac50b62 0x32c434b86930daa 0x1e1c117853d041a 0x54400c82fd018a))) (q (q (w 0x52401880f10e4e 0x12e40238063004e 0x9740d64047808a 0x1dcc09a81bb189a) (w 0x11e26384c3008e 0x114023821105a9 0x1d7442e4027804e 0x1dc40ae879280c7)) (q (w 0x11c0138cd10e9a 0x1345ae4027808a 0x2e9c24b815502ae 0x42420d8623008b) (w 0x1f8a023c2fd103a 0x188c02289f7174a 0xadc1588ccc808b 0x171c19788990b9a)))) (q (q (q (w 0x16c468c82e70ab2 0x198c1628a5305a2 0xfa459686e10dba 0x8bc02380451106) (w 0x126c00c82fd103a 0x1e4c0a48031004e 0x11615887be8063 0xc2466689c517f9)) (q (w 0x554022832f061a 0xc6013803101aa 0x116661816517c1 0xcbc18683090c1e) (w 0x1d0a023c1df0062 0x112026c78702ca 0x11c15b82b11ada 0xc601381df0062))) (q (q (w 0x11e105821309f1 0x9c6948d6d0002 0x330c0b18be081e3 0x17540004151977a) (w 0x32c51381548377 0xcc0e085da841b 0x5440c781b908e6 0x3c401884c3004e)) (q (w 0x30dc0c682268067 0x130c07881950372 0xce01380310066 0x8360c8820d030d) (w 0x1cda12ec00505fd 0x2405d80d30316 0xde42ed825d041a 0x64c0dc84731242)))))) (q (q (q (q (q (w 0x9c07880330322 0x1e7a018c0310986 0x2552019c75902c6 0x2ee03980751b12) (w 0x2092078c2590491 0x144440b81c70b22 0x9cc117828b029e 0x17243e2418b84ea)) (q (w 0x31240b284e28373 0x8ca106c8a10eb6 0x543fd87410b22 0x8341788a53059e) (w 0x19dc33186e70e56 0x2cb408586e10db2 0x16443cd420d87d2 0x52410682498f1a))) (q (q (w 0x1b9c5c68ace841b 0x96636e86d912d6 0xecc1db83070675 0x9761f482590906) (w 0x13d2163c1270b75 0x4644a942d591ea 0x25540b789528233 0x96424242ff801e)) (q (w 0x31c37b425987d2 0xb142168d190192 0x1a7c1c283b70daa 0xfa4168856f0d42) (w 0x9e43894307845e 0x20941c4879a84f3 0xcee0cd89ae861b 0x2c0a1bcc17f1791)))) (q (q (q (w 0x11040098ac5045e 0x14dc222890486fb 0xf4e616885c876f 0x71c58b82611261) (w 0x173a130c20f0412 0x160c0e8440987d2 0x106e480889e83a3 0xab41518cb51a9d)) (q (w 0x80413b441d980e 0x3312100c1230d82 0xc0413bccc10b2a 0x189416381790402) (w 0x48c5c98b06885b 0x75c64281790a16 0x6840d58523085a 0x6866bb8625058e))) (q (q (w 0xb1c09187a50ae5 0x2e84290442d8c4a 0x25cc216817d02fe 0x35dc31282c703ae) (w 0xe4c1078276885b 0xb8411d843c886b 0x10f211dc3010c4a 0x8ec21a443d8246)) (q (w 0x18941638075087a 0xa5419344739aee 0x10b418084348967 0x2dcc556866c8603) (w 0x191c00f82668987 0x56c170825b0476 0x74a11dc4f50c4a 0x126c32583210b42))))) (q (q (q (q (w 0x1a9c1f486d9090a 0x7ac14a832b049e 0x8ec084812b087a 0xe4c27a82fd0c4a) (w 0x189416383010986 0x17c4032842d08e6 0x1966bb80250342 0x33429582150e3d)) (q (w 0x34400f818d0d2a 0xb5c21e81eb0986 0xb1c0ab8159022a 0x80c27a86251aee) (w 0x4540328904822b 0x6842f8842d08e6 0x196000898d05fa 0x123208ac2130725))) (q (q (w 0x55c0ac81150ca6 0x6862c88d02822b 0xcba023c2f7008d 0x74e0a4864f0e02) (w 0x2f2211dc4d109e9 0x8ee03a823b03fe 0x11c11d81fd03a5 0x2d645f24047822a)) (q (w 0x2f144cb83cb126a 0x2f245ce84f4822b 0x2bac09741d380ea 0x48c08a412f85ca) (w 0x17fc2f88251025e 0x11c03281d30c9e 0x17244fa411580ea 0x4560fe8114825f)))) (q (q (q (w 0x9b409684a511a5 0x4560ff8114825b 0x49c16b897312fd 0x7fe0ab81d38246) (w 0x93a11dc43d02ad 0x16b411483e90866 0x275438a42518b5e 0x7ac2a7825104b7)) (q (w 0x2b7c482826d0b92 0x2d5431d42518b2a 0x7ac2ca8adf04a2 0x946482826d0b92) (w 0x182c22084eb076d 0x1c92133c9050b92 0x99e24d826713aa 0x28041338b550d45))) (q (q (w 0x9b40f582511012 0x25cc0bc4251920a 0x75c47a81db0402 0x94401241db8c5e) (w 0x275a100c1ff03b6 0x165439042518c62 0x76c0f580b71382 0x11c08a81ff0402)) (q (w 0x7c62f406580ca 0x1bf45e4852f044e 0x7e27a83c90be2 0x17c45578a650ff9) (w 0x6ac5ff823a816f 0x74c5c9401f803e 0x23d404381db160e 0x301c00f862f03ae)))))))) (q (q (q (q (q (q (q (w 0x45402380650be2 0x6a416a801a803f 0x7e0008115003e 0x11e09281290f55) (w 0xb9c36c872b0c79 0xac46a1832f090a 0x206c10587070c22 0x1c1c1078824822b)) (q (w 0x28c40b81e30b22 0x11d40c541d38136 0x5640cc833d017a 0x1eac03985d50706) (w 0x1a8c2e3882903a6 0x204c18c82f50c7a 0x2e944ab8d430fea 0x62e310882b0c5a))) (q (q (w 0x209440e804d0df1 0x8441098af50e86 0x1c1c2e482b11052 0x1b9c0c5820b022a) (w 0x1b7c39986af0d32 0x350c24286e10db2 0x206c41583e912ae 0x2e9408486210c5a)) (q (w 0xb9c5298012809b 0x193c15c832f0c32 0x233c0e4879e822b 0x176208ac115101e) (w 0x13820c5c9d30caa 0x1d2c441844102ca 0xac410886550c32 0x28b4696888f0f22)))) (q (q (q (w 0x1a8436f893b0316 0x456105864f022a 0x62e197826512b1 0x62c15882b918e1) (w 0x34b208ac20b022a 0xa9c3e98be10d96 0x274c106418b8562 0x27ec05e837d020e)) (q (w 0x1ffa083c0010416 0x17540cc810715f2 0x27ec05e809d0262 0x84c4ac82e704c6) (w 0x4540c58211065e 0x2e9408486210c5a 0x3532083c0010416 0x41c26a811319ea))) (q (q (w 0x40268ba50c9e 0x210a026c01f0346 0x2182083c2f514d2 0x62e66b81158b2e) (w 0x7260ca818f0326 0x722041c083144d 0x12e44b441d38be2 0x78e37488a883b7)) (q (w 0x7220ffc3d91155 0xbac18d42018bfe 0x72c40f822f1216 0x22a46798569190a) (w 0x16542db8bbd044a 0x80440281c919a6 0x1f4c0e9864f0a0e 0xf6c0ca8193031e))))) (q (q (q (q (w 0x218428585090b4e 0x22a2100c3d91156 0x896430820d8b2a 0x72c4f186e9103d) (w 0x8940f7856906fe 0x1c9c0c78507032a 0x143432382e70682 0x22144b4849b0a16)) (q (w 0x76e327820103b6 0x2e9c6468c230f81 0x63c0ca8cbd008a 0xc3c26988950326) (w 0x76c285850d0c8e 0xd141a3864f12d2 0x7be66988d0808b 0x10d400042018b6e))) (q (q (w 0xb2c0e585690477 0x1ee41d786f10cc6 0x7bc2f885fd115e 0x20140228201045e) (w 0x63c28381950292 0xb9c0ed88950326 0x126c285850d0c8e 0x11640f864f12d2)) (q (w 0x1304112864f18a1 0x64c0ca8045062a 0x25a4285850d0c8e 0x24f41d740458c9e) (w 0x164c66b42018966 0x6540c785f104cb 0x17f445242678326 0x201410088750b26)))) (q (q (q (w 0x59c4b4849b05ce 0x143432383050f2a 0x76c44a864f0a16 0x63c02285ef177a) (w 0x99c4578193032a 0x99c2ff826484cf 0x78c0c98195031e 0x1162858507008a)) (q (w 0x23ac6798cd3106d 0x35cc2db85ff0cae 0xef40c78193032a 0x142c28481ff0b4e) (w 0x17f40ed8895115e 0x74e02281d30392 0x308c67e8ac90f81 0x1e543b98cc3010a))) (q (q (w 0x2ef45b6816d02de 0x7fc6b985a719a6 0x76c44a850b0a12 0x64c0c780450fa6) (w 0x17c42fe81d3032a 0x8c445840458392 0xd0417382eb05d2 0x892042c50b0a1a)) (q (w 0x143428381bd09d2 0x62a0dec045068e 0x63c28485071232 0x62e0008193032a) (w 0x65414589cd19e5 0x7260228193031e 0x114451847519b9 0x45429488a483a7)))))) (q (q (q (q (q (w 0x76e02285090a0e 0x8320f1c4631731 0x2ef40d988610072 0x1bbc4028193032a) (w 0x141c2848115114a 0x2c3c022818f0316 0x258c259420d808a 0x19440f80851516)) (q (w 0x2ef40e48805037a 0x74c4578193032a 0x229437781db0332 0x62c2838509022a) (w 0x6f61068045031e 0x1a9c27486911515 0x21445484b3164a 0x1f24430881f0b2a))) (q (q (w 0x664377820d037a 0x22bc08a81db114a 0x62c40281c903a6 0x142c28483450a0e) (w 0x6540c78bbd008a 0x30d421a40458326 0x6540ed800103f6 0x11428581930a0e)) (q (w 0xd0419c85a6808b 0x1142858509068a 0x3a438c40458002 0x84c02281fe810b) (w 0x92c022c00103fe 0x41c17a881281d3 0x45602283d6820f 0x25da0c5c0450691)))) (q (q (q (w 0x11453a418f808a 0x6560228a8e8327 0x2af20dec04514f5 0x11400641c9808a) (w 0x2e022800a801b 0x1cf20e9c0450bed 0x1143f241db808a 0x7fe02283e483f7)) (q (w 0x102a106c04514f9 0x11430f4225808a 0x92e022846e8463 0x2e7a132c045085d) (w 0x1145ca4267808a 0xb1e0228bd4854f 0x31ba16ac0451819 0x11429942d7808a))) (q (q (w 0xb960228b4685c3 0x12c20d8c0450361 0x11427342f7808a 0xc160228c808603) (w 0x2afa18ac0451711 0x1140034319808a 0xce60228aa0800f 0x23921a0c0451499)) (q (w 0x11425f4345808a 0xd260228aa2868f 0x12a1bec04507f1 0x114620404b808a) (w 0xbee02282fa86ff 0x43a1c1c0451a3d 0x114583410f808a 0xf5e0228c3e8797))))) (q (q (q (q (w 0xe3a13dc04504f5 0x11420b438f808a 0x9fe022827e87b3 0xa7a13ec04504f9) (w 0x11433e429f808a 0x91e022824687b7 0x21621f2c0451261 0x1144be43f9808a)) (q (w 0x105e02284b68817 0x11aa047c045011d 0x1141b4442d808a 0x936022824c86d3) (w 0x8a07cc04501f1 0x1140554023808a 0xd6602283588157 0xe42217c0451a89))) (q (q (w 0x1142484391808a 0x1fe022807e8867 0x9821f6c04507d9 0x3144c14045808a) (w 0xcd419b8b9a84c3 0x10f62ca8844886b 0xcaa0cec1b50339 0xcdc521446b852a)) (q (w 0x15d44274337866a 0x126c596446f887a 0x102c275878b1092 0x2152239c3350096) (w 0x11cc425844513c2 0x27e422080c50ed2 0x1b5419a8331084e 0x11bc19b87130dbe)))) (q (q (q (w 0x11cc492884688e7 0x13ac220840688e7 0x126c24e884b03fe 0x18b442b88490906) (w 0x1b5436f84730c42 0xcd419983370e26 0xcde237843d109e 0x15dc0fd84790c4d)) (q (w 0x1b44387843510ae 0xcd41988441084e 0x212a203c84710aa 0x12e4235878b02ce) (w 0x1b5c42486af097a 0xccc19884270242 0x211c45c8855066a 0x11bc49282fd105a))) (q (q (w 0x213c19b88150c5e 0x212a090c49b087a 0x1ba07cc44501f2 0x484367868d0e36) (w 0x20b414a80f9084e 0x215419a833105fa 0x11bc49288471172 0x213c19b88150c5e)) (q (w 0x120c424406f887a 0x212c275849b0816 0x1b5436f8427088a 0x10d40dc87130ed2) (w 0x211c203806f10ae 0x18bc45c892510aa 0xccc1988337102a 0x11bc21e884f066a))))))) (q (q (q (q (q (q (w 0x1bc2cb884c80df 0x165c422406f908a 0x164442240f9909a 0x1be03788510243) (w 0xcd419987cd0911 0x12e410c82d485fb 0x19744274219867e 0xcce21e884e8663)) (q (w 0x1bc3fc85950661 0x1e9c11c4331908a 0x1d45e686a4866b 0x1bc3fc82fd00e6) (w 0x10d438986df0fb6 0x18b419942fd8662 0x6a42ff82fd1092 0xbf603787f90fb6))) (q (q (w 0xbf442b80390665 0x215407c85ff0ca2 0x100a17ec06f0ff2 0xcc401c84f50dfa) (w 0x1fe42fa86510352 0x512199c7db00de 0x82429c8481196a 0xccc09088510dfa)) (q (w 0x6a417e85f50662 0x3e43ed806f0ff2 0x33ec67e895280df 0x2e4c00340f998a6) (w 0x21e0eb808717ae 0xa41958a1b0ec9 0xa607586f10d5e 0x4860b788db043d)))) (q (q (q (w 0x20a2c11707ad 0x18b40a241d783b2 0x2b9c18084ea828b 0x28f2104c6230972) (w 0x251443b42fd90e6 0xcc622384e48603 0xcce25682f1194d 0x2a1a14fc2fd053d)) (q (w 0x331c67542fd80de 0x12e41d7889a866f 0x84441e43d78936 0x24e2db80928807) (w 0x275c2cb85751169 0x49400484a310ce 0x1a1446844018802 0x269a203c86706da))) (q (q (w 0x10d6004800511e2 0x231a1b6c19f06d9 0x15cc128443d8c72 0x94609280090002) (w 0x10d412880a1134d 0x10d616e88d084a3 0x2f41aa839110f5 0x111e1c988d10012)) (q (w 0xf5a028c0510e51 0x125443d8679004e 0x1c6c4d380a101be 0x32c434b86911276) (w 0x4943bc8447052e 0x18b412888250802 0x101c34188c71016 0x4944c488d10726))))) (q (q (q (q (w 0x26240518434804f 0x9ec04940a18196 0x226c27588d10726 0x126c25288f71192) (w 0x4443cd80271116 0x13cc2af42519312 0xb1446485b30072 0xfa40e586dd07fa)) (q (w 0x222c3e58307145a 0xb16037822f10ce 0xb1443d85fd03c5 0xe4c55a85970126) (w 0x294084800911a2 0x9c00288e1104a 0x202c4c481110f36 0x24e43382510142))) (q (q (w 0x24cc07d83730871 0xae408140fb88c6 0xe4a162c4411aea 0x964183c8d10e0a) (w 0x4244458423058a 0xc1a12cc8671136 0xccc46342c5804e 0x110423488c902ca)) (q (w 0x317c21d80390eaa 0x23441c980010bfa 0x32c12c887b058a 0x238441280a50136) (w 0x4443cd8027000a 0x24c44d82511312 0x9541d984e284b3 0x294c35086df1276)))) (q (q (q (w 0x16a447c830704ab 0x226c4338259107a 0x28440582510126 0x238408888250f36) (w 0x222c00289890212 0x6a43914093804e 0x9462ba83928143 0x974433425991a2)) (q (w 0x34ac2c388c9093a 0x136c43d87791116 0x16ac00d425d9832 0x1b9c05e83550e22) (w 0x33dc1698331048a 0xfa43bc88d10002 0x44412e887b09b6 0x9c445809304b2))) (q (q (w 0x232426581f684bb 0x21ec30281b9152e 0xe9c20841b98ef2 0x17c447f8c2908ba) (w 0x2640dc88c705c2 0x24468839302aa 0x226c08889e51016 0x9c44583e904ba)) (q (w 0x150c049825910f6 0x2740df40998222 0x361c16c41b98a86 0xfa444d8281061a) (w 0x574013888b10f6 0x1e6c04987790eaa 0xe4481828483ef 0x23544e785ff0c5e)))))) (q (q (q (q (q (w 0x5e0a4823f002e 0x42c468851f00ed 0x56c00b88250b52 0x140a480dd107a) (w 0x574013888b0012 0x1e6c04987790eaa 0x14200bc0990372 0x11ec275423f8526)) (q (w 0x1b6c34b849b0daa 0x121212ec3e91962 0x1b5436f83ef05f2 0x231c1738a530d42) (w 0x9741458297065e 0x574085823f107a 0x8fe1f4880b0eaa 0x55404f836d10cd))) (q (q (w 0x5c1aa823f104a 0x2643cd81b903ee 0x24c3bc825910f6 0x8fa00bc0271116) (w 0x202a04fc269018a 0x2384412809f086a 0x7dc00b809d0146 0x21ec04c879b0372)) (q (w 0x1de4013888b000a 0x10d2002c2590126 0x5e00280df1796 0x231c11886cb1191) (w 0x2a9421d8ab108b2 0xeec0aa879b014a 0x37c12c80271116 0x209446885fd0726)))) (q (q (q (w 0x202c00280090f3a 0x95204cc001002e 0x3524084809f8c2e 0xeec0aa879b11ee) (w 0x96404980271116 0x17f41c9886701be 0x243ce882511a2 0x400b880b000a)) (q (w 0x27a002c0991136 0x222c3cd88f70216 0x24fc4954017904a 0x1bc32c4093893a) (w 0x27e037865a8133 0xaaa051c06f1301 0x1bc47341b980de 0x8c60378b6683ef))) (q (q (w 0x2037c06f0219 0x17c437e410d8f92 0x95626d840e847f 0x21a12ec62d07e1) (w 0x17c41f240878c5e 0xa16310891c8503 0x3e2022c5f10089 0x52435940f98292)) (q (w 0xb160a488ec8557 0xe4216cc3590859 0x123c05042f98012 0xc1e0a48cb68143) (w 0xc2a186c14908b5 0x188414f430b8bea 0xd662fa841c853f 0x2032c7c900c9))))) (q (q (q (q (w 0x12b44ef436d9372 0xe460d4848086e7 0x23221d3c0750001 0x44c08343d78b22) (w 0x26e46af43e5824e 0x1d6a027c04f00e6 0x85442183e50676 0x21b42c888c91362)) (q (w 0x4a408480030e0a 0x44c3d081271056 0x13e136804f1022 0x31240b788db09c9) (w 0x12646af407980f2 0x12e451e433b8a22 0xb6e16d800087cb 0xfe165803f0599))) (q (q (w 0x18fa0cdc19b0651 0x1daa0f3c2ef03ce 0x1d1a177c86b052e 0x84c3aa43ef80e2) (w 0x136c2c687470b22 0x100a0b5c16b01da 0x5ac0b68591042a 0x854108882e842b)) (q (w 0x5ae000816d02d6 0x1364000861105ad 0x1ed42c886b8842b 0x1d4200ccf507e3) (w 0x100e000821300e6 0x101e0b5821509b2 0x1d54207c5910e8d 0x594124441199a6)))) (q (q (q (w 0x5962038cd30822 0x31745d28cf5001d 0x5ac21b800103be 0x21e2203c4db02ca) (w 0x1f6462e8411974a 0x31743ec441d83be 0x107406880cb12a6 0x10dc0ef840702de)) (q (w 0x101e0b584db02ca 0x317a189c3131309 0x1c44bf441d8196 0x94c20344238002) (w 0x23e42c885b8886b 0x2e9462e83f08873 0x10d4000841d0872 0x5ac21b84070626))) (q (q (w 0x252c516431389b6 0x764633441d859e 0x5ac47541d98c5a 0x1de444d82970c72) (w 0x8d221cc80b118e 0x219c21c8825076a 0x182a11ac60501da 0x164450288170b8a)) (q (w 0x31414b8605046a 0xbe606f82f8846b 0x10e650285910879 0x222a21ec5130b5d) (w 0x21b2223c85b0b22 0x35aa22dc8c90b22 0x11761d28d5f0b2e 0x111c24e83d70749))))))))) (q (q (q (q (q (q (q (q (w 0xc0e181894888df 0xb464838a3905a1 0x11ce52989110965 0x99e18882670641) (w 0x2103c2070001 0x2ce40004479808a 0x120605e81be88f7 0x3342244cbe50001)) (q (w 0x1e0216fc4db05be 0x7540b2448d8f52 0x1dc20b5c16b05be 0xe9c21541d5826a) (w 0xdc41dd811312aa 0x124c05c42df82d6 0x2e60b582df02aa 0x1e4c0ae84af0e99))) (q (q (w 0x2e60b581d50172 0xb7e22c83051625 0x10ae3aa815d0f35 0x6240c2856b0f45) (w 0x2240bf817b0f6a 0x64c1fc83a90742 0x81462e83bb08be 0x65404483f08743)) (q (w 0xe8427584ef098a 0x103a044c3bb18ba 0x84c215891702ba 0x5ac0ea80010112) (w 0x2e600082110172 0x118c277802309d5 0x5ae15b8bfc8047 0x27da0eac09b001a)))) (q (q (q (w 0x100c0988ccf0412 0x1f241028ba503aa 0x12406a862b0002 0x2e46948929124e) (w 0x82605c80d5037e 0x249a1d0c0d5037d 0x4e44fd43a9874e 0x5944aa440f865e)) (q (w 0x24a4493804903aa 0xea406a83a10046 0x81403b40238172 0xe841d4802300ef) (w 0x2e449489270092 0x119c33280808047 0xcbc131810301fe 0xac40c680d5124e))) (q (q (w 0x8e01180818172 0x3540c2809b02d5 0x40e49489270092 0x1c320b5c10d0639) (w 0x40c0b5840f0272 0x35419781f1124e 0x1e8c3da41039252 0x41028213193e)) (q (w 0x3209cc2b702f6 0x193c27d81391ada 0xadc49489270092 0x2e410480810206) (w 0x3410b80768273 0xadc49489270092 0x2e410480810206 0x5ae086813080ef))))) (q (q (q (q (w 0x126c25688d712a9 0x11c11782f1123e 0x42435e816b0256 0x78c025877a808f) (w 0x45606a852d022a 0x5ae2428b7b1419 0x11042cd821d02c9 0x12740b583e10876)) (q (w 0x1eac117811512aa 0x11c29687390f76 0xae436189510212 0x82401180810206) (w 0x12403b8149002a 0x35409c8929124e 0x2e449383a70172 0x11e1d381588047))) (q (q (w 0x5743c4407781ca 0xe0a040c6950e8a 0x13aa05cc2030382 0x2612072c4bb00fe) (w 0x12d404782c70d2a 0x8c2758a9509de 0xe2c34a8952811f 0x11640c983ed0682)) (q (w 0x3944f78077011e 0x8c0aa80d501ce 0x40e0f0800e811f 0x159c35e816302be) (w 0x8c0478129022e 0xfc2047c9ef00ee 0x1dc094843103fe 0x45604783fb13de)))) (q (q (q (w 0x1dc35e815f03e9 0x323434a413993de 0x1d1209cc1391252 0x24a409a815d191a) (w 0x8c09c878912a6 0xfe209cc9ef00ee 0x24a425d8a9b0866 0x23c1f981150272)) (q (w 0x5bc0b68102811f 0x1dc011895512a6 0x40e249808f13de 0x54c035811912a9) (w 0x40c06681df01aa 0x23c4f780770046 0x45c08c89f68207 0x27bc04781030252))) (q (q (w 0x77a047c0770046 0x40e01180cd0742 0x2ec000411586e2 0x8c0ac83bb0177) (w 0x9543d741198206 0x45408c802301aa 0xda08ac1030926 0xbfa01bc08b0386)) (q (w 0x124c01180770776 0x4d2045c103022a 0x5a440941038102 0x17c16f41158e86) (w 0x254a02fc4630226 0x118c034805f0fc2 0x8c26483bb09e2 0x204034405f80ee)))))) (q (q (q (q (q (w 0x40a034c02308c6 0x1a427741038046 0x1a402f837e80d3 0x24a4041892680bf) (w 0x5a409a8a0f08c6 0x254c0078189030a 0x124c1dd80770046 0x26c07d400f80be)) (q (w 0x5540248131014a 0x3c08180d5124e 0x3e045808f00ee 0x6fc03b80df0845) (w 0x6cc509405f801e 0x8c62f8cf701ee 0x64c19c801500d6 0x40048bdd07a2))) (q (q (w 0x8e045800f00be 0x117c0c9805d006d 0x1ac03b87f309de 0x22c007805f0046) (w 0x8e00286b8801f 0x43400740378b22 0xeec67e8422801f 0x32c20f405d8d62)) (q (w 0x444372405f82aa 0x1e64611805f0226 0x20ec2a2813f02ce 0x88c1ff405f89b6) (w 0xb3a02fc40700be 0x17242aa40698466 0x20e49d833080d7 0x2045c69904e1)))) (q (q (q (w 0x165c180408f841e 0x3de0e78000814b 0x3ee482857501e5 0x2b42081c3bd1679) (w 0x7b4562411185d6 0xed404186968233 0x2041c1f91962 0x24b407541358352)) (q (w 0x21e04380008273 0xa0209fc19904e5 0xc0c0004153841e 0x596631800082bb) (w 0x59e66282810341 0x2ada0b5c0990d01 0x1fda0bdcc870796 0x694644418980b6))) (q (q (w 0x20640c1882a831b 0x64e0d1881b102e 0x154a05cc0b91291 0xebc43541a1855e) (w 0x147c00041a59822 0x6a418180b88367 0x233c1758a528173 0xc1a0e0c841101e)) (q (w 0x11ca06dc0db0d6e 0x7ec1a441c385d6 0x21b20e7c6210d8e 0x205c43587fb065a) (w 0x36c69741d5905e 0x1abc19440db90d6 0x2e605c800083c3 0x11aa0fac04b0efd))))) (q (q (q (q (w 0x13043c28c4b127e 0xb9c174864b0936 0x1daa0fdc5770c5a 0xa6c19b89d101ae) (w 0x36c0d140d78516 0x1b206dc86b088a 0x35c675857d0322 0x6a406d859f0516)) (q (w 0x1b62ff886b10ce 0x206bc18d0001 0x83c66640db8e32 0x231a0c6ca3d0af6) (w 0x26e20d2c3af034a 0x13d406b42039a2e 0x6a419b89d081af 0x20d4c0010bfe))) (q (q (w 0xb0c19340ab8156 0x83e08481c28413 0x212109c67f0145 0x85e02980858c02) (w 0x876348869b05a1 0x68c10b82e303a9 0x1cd414a84450d5e 0x435189df194e)) (q (w 0x357c17580f30b92 0x12c3ba41d58a22 0x29dc14742178f2e 0xc9a10cc21907ca) (w 0xd8c118413b8276 0x1414281863a8447 0x14f42f482d48467 0x8341bd81b084ab)))) (q (q (q (w 0x15dc2f48255032a 0x1144ec81c68363 0x1034598857903b6 0x9561518470841b) (w 0x74e1ed846503a5 0x15f2147c4650ff9 0x112158c5f5055a 0x1edc3c640458026)) (q (w 0x3ac23e42b790ca 0x1c5c43542c389ca 0x22442e4888e858f 0x97c19742cf8b5e) (w 0x26ac34e82b684bf 0x112411842b78e5a 0xb7e25283fc85a3 0xb8e2768a9b07bd))) (q (q (w 0x16202fc05f1131 0xbbc163860d0a2a 0xbfe07988630ed6 0x184410582e50b15) (w 0xadc436430189aa 0x110c16842b790b6 0xe7c0f4822285a3 0x4dc27084e31702)) (q (w 0xf9c33a893b0e56 0x1bcc1fe86a10d36 0x20843cb89f11aa6 0x30b209bc887093a) (w 0x30b406887b5174e 0x68a0f4c47f13b6 0x28bc48d42239732 0xe00180008607))))))) (q (q (q (q (q (q (w 0x2cd45d1812507e1 0xfc2092c00102aa 0xc2410582a7001a 0xa2c0cc832f0baa) (w 0x41178cb104ea 0x7a42c88d748417 0x139410882d283d3 0x69424d825d03d2)) (q (w 0x2f410586971276 0x68c2298001024a 0x7bc34185b50afe 0x2e9c65d80268417) (w 0x924199877e804f 0x9c1f88881174a 0x40f482a9046a 0x414c8c730346))) (q (q (w 0x1a0c0a4820b08a6 0x125a013c06303de 0x18b40048129071a 0x4a622283328013) (w 0xaaa013ccd3004d 0x2b741878cf50f52 0xe240fb878d0936 0x16443d9886b088a)) (q (w 0x8520f4c3e9000a 0x2f41698131048a 0x1d45d1821102ae 0x82e000844707e2) (w 0x82c18185230ba9 0x1534223800103d2 0x68c31080390a1e 0x18c2da88ff08a6)))) (q (q (q (w 0x8561218a1c83d3 0x92443686cb10d5 0x8d600283bb0b22 0x92408485c1009d) (w 0x31744c380bd0332 0x8d41f88b350baa 0x111c229822f0002 0x7bc0f485fd042a)) (q (w 0xb0c1eb404f804e 0x6941d2841b088a 0x111c21c85e4834b 0x64c0d286e70e22) (w 0x9c0f4804f0346 0x23bc10f404f83de 0x21b43c683ef0de6 0xeec06f859102b2))) (q (q (w 0x282a06fc001000a 0x42416b89a30566 0x261c03980bd0332 0x37c1f88b350baa) (w 0x114c237822f0002 0x1e3206fc215088e 0x7dc61683fd19ea 0x142c887b310da)) (q (w 0x814026419387d2 0x82c59a8af1130e 0x11bc11780010326 0x37c0d1844708a6) (w 0x52402785f113c2 0x9c0f4850f0a9a 0xb3a013c06303de 0x9a027c22f1a32))))) (q (q (q (q (w 0x31cc000402799a6 0x334c013839281bf 0x9c2ba88d0804f 0x1cba013c39319a6) (w 0xadc40b41938bf6 0xb46698026834b 0x20a013ccd30292 0x4dc45d4083852e)) (q (w 0x1dfc204889083d3 0x29605283d283df 0x233c43680c50105 0x10f430440838efe) (w 0x7de11785c91516 0x81656e84cb0919 0x82e46080590eed 0x18b45d38ba50e7d))) (q (q (w 0xee4447421598e6 0x13aa10fc829119e 0x8de2308cb9046e 0x2222072c14901c9) (w 0x90e46187990de6 0x9160ab8b450589 0x7fc18289430629 0x12e425782e284bb)) (q (w 0x15d431689250646 0x85610a800084eb 0x2204068802f0209 0x10bc39f8c2907be) (w 0x18b45d3824d0392 0x1d401b82ee805f 0x42434c81571962 0x8bc351891f0e6a)))) (q (q (q (w 0x116c17882a90002 0x410882e30936 0x9242298125017a 0x2413a802f01ca) (w 0x15d431689250646 0xb94005855e805f 0x9ec6948703190e 0xb1c06287d08017)) (q (w 0xdc24d8cbb0f1a 0x1c403a82e30046 0x114c2238001035e 0x2c1028a97048a) (w 0xe42da857f0346 0x2e01785750c42 0x2011c17f019d 0x1cc00040718356))) (q (q (w 0x1d60fe800080e7 0x2067ca4f0001 0x319400040d18a42 0x4165e0800081cb) (w 0x2092c65f0001 0xf2400041ab9956 0x7261e68000835f 0x20fec30b0001)) (q (w 0xd1c0004007800e 0x8462ae8000840b 0x2126c2bd0001 0x6c000427584fa) (w 0x9f638e80008037 0x214bc6530001 0xe5c00041a7834e 0xace3e78000854f)))))) (q (q (q (q (q (w 0x215bc9730001 0x284000406580ca 0xaf61c880008143 0x20d0c1a10001) (w 0x76400042c38822 0x226044800083b3 0x20a9c1530001 0xac400042c587de)) (q (w 0x80e10180008563 0x2167c3010001 0x214000406d80da 0x1160228000810b) (w 0x210ec21d0001 0x3c00c4001831a 0x101c66980628033 0x1a013c027095e))) (q (q (w 0x17c43f38d6d02f6 0x346427b417b8c1e 0x2d0c130418d89e6 0x2bd2172c05905af) (w 0x840ff42b98572 0xf0c015836a8043 0xbf411882d10a6a 0xf8c1c283811762)) (q (w 0x2cb45c081e7090e 0x1d4c116822b0216 0x222446182430f32 0xae45387c71182) (w 0x10b20f3c4751529 0x2c468422b87b6 0xe4a005c393004e 0x2e468800b11fe)))) (q (q (q (w 0x6ec178810b19f1 0x2241f88249166a 0x116c117823500ee 0x1340ab4089888e) (w 0x35b40a48403059e 0x50c12f82aa809b 0x121431e810905ce 0x2a5c17180610936)) (q (w 0x9246b68493009a 0x1c4416f86df0e56 0x942d883e90e26 0x10e422384af0112) (w 0x9c0a4802f08b6 0x114c117800b11a2 0xdc3c6402f8726 0x91416f83a700e6))) (q (q (w 0x8dc012817b07d2 0x524257845b088e 0xae412c80270d06 0x9c46885f10ca2) (w 0x964117802f0726 0xb466984530016 0xcaa005ccd30292 0x2c1d140278d4e)) (q (w 0xb2c0fd8d5c805f 0x11ac12986a70d36 0x16f40078a370396 0xa7c13486210ca2) (w 0x8bc468802f0bba 0x2942026c0f30a22 0x40c4d940618176 0x24ec6ae8089888a))))) (q (q (q (q (w 0xbc14a846b0d5a 0x194425580250aee 0x9a4026862111a2 0x335467a8060809b) (w 0x5b4152825306ce 0x1340178d5d0207 0x9a446880030016 0x50e6af804d81e6)) (q (w 0x11443e180110129 0x2a2c01f8a0d0952 0x70c088823d03ee 0xa54005822f03aa) (w 0x1a9c388869b0d22 0x1cb411986ab11ba 0x526175832d0d52 0x5ee1e3805d0ea1))) (q (q (w 0x24428a83b510c5 0x129c1b280a30d9a 0x26cc66f81390952 0x1c2c0128445075e) (w 0x237449d82330292 0x1aac35686cf0e5a 0xcb417586a70d52 0x144414a82690286)) (q (w 0x1366ae804d005e 0xbc048c0030205 0x134468800b04d2 0x50e67a81de809b) (w 0x5261b3825312aa 0x136079804d1ab9 0x2a2412e804b04ad 0x177410c829e83f7)))) (q (q (q (w 0x2c46881b103f6 0x32c4a941b1809a 0x5ca116c3670586 0x16fc012423183ca) (w 0xea11ac25d0096 0x19a437d403b894a 0x174c04b8501015e 0x9c407a81b50ba2)) (q (w 0x2a043068429069a 0x355c02c80c504c2 0x9417f85970eea 0x2374337825d04d2) (w 0x1a9c35586910d9e 0x4cc0258d5f065a 0xea04bc2950b32 0x102c3a38067195a))) (q (q (w 0x12ac01282ff04a6 0x7dc3c684e90ca2 0xee2a682690b2e 0x221c6a984a500d1) (w 0x1664129840b0ea2 0x6d411840698f2e 0xb2c09d849f015a 0x8bc2e48a8b007e)) (q (w 0x1a9c34d8691052a 0x12cc354872d0466 0xd341a8819c815b 0x355c02c82610c1a) (w 0x13a432884ab13d2 0x1e5c0348775015a 0x16642a6803b10c6 0x1b3c34d8691052a)))))))) (q (q (q (q (q (q (w 0x1cb433986a70e22 0x12cc35588dd0d52 0x25c17a80971abe 0x6c4468802f0a22) (w 0x12c3b5403b809a 0x58c3a340598f1a 0x12c12980698f1a 0x5a41298746812f)) (q (w 0x25e2cb80970ed6 0x94c10b81630ea1 0x94c3a840ad81da 0x25c056877502d2) (w 0x13401d88d1005e 0x13fc2d7403b81e6 0x255c2a1404d8a0a 0xcf40b783670e86))) (q (q (w 0x2c40e88130506 0x2b611685be812f 0x2be31d85a10c39 0x24ec353872b0669) (w 0x22a07ac6a10d36 0x1dfc36b8293018a 0x177c202408b83de 0x23c1c1816f85ce)) (q (w 0x67651b81cb0596 0x5cc61a81e5015d 0x153401f82cb0396 0x1dac1d6824b0e6a) (w 0x8bc2ee822110be 0xa34148828b05d6 0x5bc19440af847a 0x1a6c353808f0706)))) (q (q (q (w 0xcea0b7ca37033a 0x30d429685711a7e 0xb2c05781cb017a 0x8bc0b78d5f05d6) (w 0x2c1d1803b0bba 0x24e2057c8d101da 0x2bc076c69b0d4e 0x8bc0b78d5f1aba)) (q (w 0xec46883a30bba 0x8f2057c5110016 0x1daa0b9c293018a 0x5bc6af8173015e) (w 0x2c1d185dd045e 0xec37180250a22 0x1e5a057c26911a2 0x15c406586ed0a5a))) (q (q (w 0x72c57d8c350d6a 0x177452982cb0212 0x3b411782690006 0x1dd41298751078e) (w 0xbac0b980af0b2e 0x35741d1816f1abe 0x1b8c0128511045e 0x234401d82690016)) (q (w 0xfdc14440af8bba 0x2e64328828f078a 0x18140128a1f08d2 0xd9c67a87b481db) (w 0x3b41f482df0f1a 0xfc04f40ed8576 0x30c1cd80f50372 0x287c1b1844f017e))))) (q (q (q (q (w 0x4e411e809315c6 0x3b43b5829302e6 0x1814134885f0f66 0x1ad204fc2eb045e) (w 0x9205fc36719ea 0xa4c0b9809302f6 0x165c09b80bf0eea 0x19c22e8d5f013e)) (q (w 0x14441178d5d0746 0x153400580af053e 0x17744ce85990076 0x27e134800311a2) (w 0x27c6ae80910745 0x104c46882690016 0x169430a40918076 0x43c59182d5082a))) (q (q (w 0x17cc230828f068a 0x27e2ee822f02de 0x16610b859700b1 0x162057c40b0399) (w 0x2bc03383e905be 0x357c04f802502e6 0xbc288822f02de 0x244468803b04d2)) (q (w 0xbe01d84130bba 0xfa416f82d90bcd 0x14446af8067045e 0x105c00c85dd053e) (w 0xec4688091005e 0x8b2017c03b0826 0xeec011403b8926 0x16603b85fd0926)))) (q (q (q (w 0x18c697859111b1 0x27e08584728123 0xa5404985b508b5 0x167c00b8866815f) (w 0x2bc16983a10122 0x111c02c82a9052a 0x17f414c898500c6 0x5e017800b08a6)) (q (w 0x150c084821d004d 0x9e15482950b0a 0x9c16988db1365 0x8bc03182a9052a) (w 0x2c2298025130a 0x116a00bc01704d2 0x92422382a90d96 0xa642da845300b2))) (q (q (w 0x28840284027805e 0xa543b6878d08e6 0x12cc0e5831a80b3 0x164401b85d7056e) (w 0x240a282a900b2 0xd9c2004037845e 0x132c2a440918926 0x444062845b0c42)) (q (w 0x2be15482c70ed6 0xd5405fc1ed1941 0x24405785910ef2 0x9a4154844707d2) (w 0x175c04f879a815f 0xaa422380590b22 0xa54154409f815e 0x114c4c28037013e)))))) (q (q (q (q (q (w 0x9400b800b005e 0xc9200bc269004e 0x2a7c0e582cb1222 0xde1898062804f) (w 0x46204fc0170016 0x2a6c2208b270902 0x6b2057ca890996 0x111c05784390da6)) (q (w 0x2be1548091028a 0xbcc1f88561056d 0x2a6c275837d0c4e 0xc8c004862d0972) (w 0x8540af81ac81db 0x3b600780ed0492 0x9ec074803109d5 0x2bc404e8130821f))) (q (q (w 0x3c34a81bf0a86 0x116c4a68248826f 0xfa409b810f0872 0xa5405780ed088e) (w 0x27c22989850552 0x3c01782690016 0x22200bc0170032 0x3362044c025127a)) (q (w 0x1a0434384a10302 0x16d404440998132 0x226134857708d6 0x27e494836712ad) (w 0x34c447583c7102d 0x207402e8743013e 0x2c134814f1052 0x205c2a1831e813f)))) (q (q (q (w 0x23ac24e881b022e 0x27c01288190aaa 0x9a40a78829103a 0xdcc3c3409f8016) (w 0x20ac2e4809f020e 0x20a4409814f0112 0x2c0178269103a 0x23ec202409f802e)) (q (w 0x9451e83110936 0x267404785b5177a 0x2b465840af84d2 0x1c9441986990012) (w 0x11142aa860b093a 0xacc42180250b92 0x170a056c269015e 0x210413480ad0076))) (q (q (w 0xfc0b584a08077 0x2a2c30682e7036a 0x237420280c9018e 0x171c2ce86990cc6) (w 0x155437886e70dd6 0x28f4222849b09c2 0x23c2da8bbd004a 0x8bc2878269133a)) (q (w 0x1ac01240ad8f5a 0x2b4159884303ba 0x32c054406b84d2 0x242b689530916) (w 0x42408f81cb15f6 0x3c413182cd0596 0x932004c00b05ce 0xa1451b891516d6))))) (q (q (q (w 0x20cc2798531031e 0x171c2d885af0c0e 0x1c4446e8009080a 0x1bc437386eb0cc6) (w 0x28f4222849b09c2 0xe42da8bbd004a 0x18844ce8577011e 0x8bc01782690016)) (q (w 0x210c09480248013 0x1ac2e180090566 0x210441a803b0f12 0x5c005802f04d2) (w 0x6341764009813e 0x130426787111106 0x22400086a7004a 0x9a4310846b0b6a))) (w 0x1852a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,344405803084300998477537446252919405338656),(1,129208052793483),(2,16107331696),(3,98967590600846),(4,614089292142430053592763654176),(5,1581242),(6,98967590600851),(7,1761313),(9,14564114486),(10,12214255649),(11,9150666053675605975095),(12,704545),(13,1040455773099319411),(15,1040449174217523315),(16,1085491219885908082),(17,74962477695182187892129926),(18,14362787926),(19,50175660682091009350762546),(20,3772978842397303845547785587269664),(21,173208439168541325721369560739172571808138000946700683468140404791),(22,16107618358),(23,129208052826167),(24,9335047882586253582369),(25,9150287701274698194977),(27,131956429291553),(28,16980558059),(30,69823804979423092287217719),(31,1414163272303001611),(33,20771459326486016481161409988053434394),(34,1121528813870039094),(35,1228935),(37,132506251927705),(38,203417369485362),(39,7505115550092362003010017387044919),(40,284745856257174233466464870422),(41,1035928528602734689),(42,909822242820571275),(43,75264524655616365983866994),(44,3894608917767626905839635528081440),(45,15503646784),(46,14429692049),(47,128657893703713),(48,8265006116423945207841),(49,16107962464),(50,9150625494890412605555),(51,15436824666),(52,702640711942021153),(54,2765619114740799458700898096073199619286769696),(55,14942272559708702466054),(56,15503515783),(57,1171595),(58,1400975),(59,1761415),(60,76166901865149464704385041),(61,1228827),(62,5050916748228279694518374927654944),(63,8302021240796919079064),(64,7084252369418885275673),(65,343045835007408607208134679693736576213024),(66,968376186748067955),(67,129205166882958),(68,42041724009314082927915494345806372896),(69,41875103808889698946974033923531006002),(71,1974441),(72,16107413657),(73,309514329630138468605683499040),(74,2028471242300489109506482273075206),(75,123157785034785),(76,28685426392421414464849089134966413808733343793158),(79,614089292142430053592361000992),(80,127005875134578),(81,1747451636638908488),(82,1035951073960067161),(83,931005870987166365753912754266),(85,1085494516138827890),(88,123707273224246),(89,66497856869814173953056908),(90,8117414168678488023180),(91,76171514199764864320847987),(92,127005875159182),(93,1008911879446323233),(95,2454456315757160154205651422355478),(96,6369285755798545470503273898672187),(102,1008911880117485601),(103,1053944578527420558),(104,1058470171877269642),(107,74962256307231708298010739),(108,126453636219014),(109,9076635854411171684467),(111,1794187),(112,1035948325248360595),(114,100615448543370),(116,139103321661585),(117,12987070831177367224352),(119,609136020606783708958334959731),(121,16644882552),(122,52343403263126653600875749773700194336),(123,12550774955),(124,100615851221056),(125,16643981426),(128,129204831010870),(129,72846045637893430922715169),(130,12147900559),(131,1135012671697158205),(134,1761467),(136,309521584070535900715809177632),(138,7084387473003888517145),(140,284753715345052498620337020950),(141,16577380406),(142,1121531562716274869),(144,4169401060404111015953),(146,75868729297493650933473395),(148,309521584070576445207083221021),(150,1135035759427559515),(151,13873000950870357991480),(154,15503646887),(156,309514329630174497402702463008),(157,37783211994006760236449824),(158,1053962170041901149),(159,1396207697464320022),(160,1085490668384780321),(161,8265006120272839966753),(162,129207717552285),(164,72846045637901680011640865),(165,9261351022820023091366),(167,9150449853955188408377),(168,58035080944080241179099169),(169,1121528813870022828),(174,127005875413142),(176,9150593972439249518625),(178,1107986675685015690),(179,1121523312889266344),(185,309519769648685224554079191065),(186,15436529718),(188,91819019944070),(190,98416089710726),(191,124804368777350),(193,37783175050993312446734415),(194,92918531571846),(195,95117554827398),(196,127006478434358),(197,14228750536),(198,916146661986501892092209881143),(201,16779133042),(202,132506252378321),(203,194620672491619),(205,34759015660898587941011482),(207,129205167079578),(208,136904701304985),(209,14362820694),(210,126039814907800413132783694),(211,100616522113121),(212,69822329100303200804716659),(213,127008022921399),(214,16107372568),(215,136904701657257),(217,571983612040409045366091284506),(219,986406528176316550),(221,15771943051),(222,136904298930380),(223,1228945),(224,6369300612286909530330409959120922),(225,309521584070432314625576140826),(226,6369285755798545470506022677741627),(227,1121528813870317752),(228,127008761372807),(230,15436283928),(231,9335169526511544574067),(232,5050929130654935304139999012110488),(233,76171514199764863985311859),(234,41875712474317008984058252680722128928),(235,15771984011),(236,129758144454795),(237,136903762043084),(239,1008911880117420065),(240,238048629981216),(241,1108009217821393049),(243,136904298832025),(244,2810206991017661578817176561220803868230041632),(245,15705047104),(250,9298244504365405536280),(252,284752808613717738307371589657),(253,9335169526511544574109),(254,9187519003930700210345),(255,132506252443863),(256,299610809352780439751368302624),(257,70730683757550851753033870),(258,137451504304267),(259,1417361),(260,4746544395708120701562857948708886),(261,846825948905777046959218540599),(262,616566986015761322676411957392),(263,383799195574960857913384951840),(264,1108013067185963177),(265,1328616871293452360),(268,42041866001037801908819393397038465180),(271,63145348291008883589319002928257589277),(273,9076770977245815840854),(274,132506252443860),(277,76171514199764864253624435),(281,208915598712892),(282,72846082531405771624153111),(284,63144820787425168969048615455581233184),(285,15704948908),(286,309519768837001462063827255318),(287,1121528813870399654),(288,9335169526510470668403),(291,8523382168581922013298),(292,16107405340),(293,136903761952921),(295,15705260122),(296,16108019826),(297,1974417),(298,1121514516997644435),(300,1966194),(301,203963769520184),(302,132506252402845),(306,9187564045425740357849),(307,9335178533708450144413),(309,16510705883),(310,16913350780),(314,16174710963),(315,128654941454504),(316,1670888794243072032),(318,8670811972445465002098),(319,136904298438801),(320,9187564043223227007144),(322,1139543212648317130),(323,139104932946103),(327,76171514222288359277535347),(331,129205166858375),(332,129208120205527),(334,76473782525632072283234459),(335,1139543212648317146),(339,968365739441569938),(344,1121498574078943347),(345,76170849999863169115676704),(347,15503540359),(350,1121528813870047413),(351,10537320587),(352,5792975780659187466264),(354,9597206544),(355,1116976276444995662),(356,1121496924475826326),(361,131956428898385),(363,6288156113451276906255365213446169),(364,136905372737693),(365,1499271),(366,127005875388566),(367,4612095891077415190557),(368,136904298856605),(370,6937351681630689067815430565322777),(374,9335137998015014060236),(379,9261351019521085513947),(380,1058472920723677331),(381,1112512817716764826),(390,9150693046683383709830),(393,12885696545),(394,123709890822301),(395,1121523866068074662),(396,1139544860841803964),(400,76473782548150619974631605),(406,96718677800160054364004384),(420,139104395993304),(423,12618009843414642122777),(425,846849518089030855946956030024),(427,846825948315481241548315213846),(428,9187518997881440100524),(430,309521584070549423609117614102),(431,29319845682384428693954577),(432,15385102504420222361626),(435,1253511),(436,139104395993303),(438,127005875323022),(442,37783396492986989851140125),(443,16845856882),(444,74357461265923337578692742),(449,12080996520),(451,12175328513094859710474),(455,76473450434699150415782092),(457,1966314),(458,15503679602),(464,14429659281),(465,15436611648),(467,1171591),(470,1950127362490720288),(472,15939103901042480971832),(475,1117021365481447511),(476,940939013525403965817992208413),(477,14429692051),(479,38884340917427581238689006064270499872),(480,135252279746707),(487,16980435058),(489,1008923974476439630),(490,1693481561116835896),(492,1085495068377948360),(493,76171514199764863985188979),(501,9298244509318174744777),(506,1261707),(517,132506252435609),(518,1121528813870252205),(524,842266599142613106),(526,284754017687187867269845041178),(530,3579439765654531617179110517549393493321203744),(538,16174030881),(539,1008911879848075288),(543,1116979029653635192),(547,16107913306),(553,16107651130),(557,16913399932),(558,1135033564565086301),(565,1441218405574565920),(567,1135039062123225181),(569,299616248522722925113529073690),(571,76171514222283411877986419),(572,136905372786904),(573,127558852591799),(580,9799065616),(585,1286283),(592,93702598165047054264844328),(601,11806461178467179749408),(619,12987016787981636993041),(622,626468390340871114055342456947),(634,15705333875),(648,15436562490),(651,76171514199766513923891408),(653,1135041810500321395),(658,15704997946),(662,14698127510),(667,15705309280),(669,76473450479734596463829107),(672,871585959134110364018242494496),(673,1261713),(677,100616790794378),(690,16980598898),(698,15772475506),(706,1187983),(708,8043428983966091452445),(710,1008911879848984609),(721,9298289545313575714931),(730,139103993389271),(731,16577781874),(732,1008911880116879393),(734,9150697576126098096243),(735,7084369463005371957271),(737,1116998272919207993),(738,13909362977973501091862),(741,13872496542212319518776),(750,15436898419),(752,76171514222283411542409331),(753,12550856818),(755,15436316700),(757,9187564043226247241842),(764,1040433780785995891),(769,9298280544710786883699),(788,74355800919345115539062899),(793,16510574706),(795,849264650346164774728439889952),(802,9335174027362191507637),(814,15772082290),(816,2810167),(819,118209782366265),(824,16980041842),(829,3187015),(833,136904970133723),(836,15503941746),(837,11807033199947460124704),(839,5050916748228279694518374927663136),(840,3383607),(842,702645114417717281),(845,3383611),(846,3416379),(849,14020088512500852293692),(855,3547457),(860,1080944184179867760),(861,9076635854412245426291),(862,702641815480746012),(865,1116972981198831736),(866,3187019),(868,4543789635498434097596882393235481),(869,37783396492986988307603485),(871,3383639),(873,36574286205931623916429337),(874,3514711),(876,3383643),(889,11585118278274758623261),(895,14429667463),(899,837768498281513018),(900,71031328720404376762794099),(903,3416435),(904,3383667),(918,3416445),(919,1917158),(925,8855121781696299016225),(943,684627416971264024),(950,864776895597092923),(967,8043645190834743615543),(978,98416626581638),(984,309521584070553915114050027549),(986,80273610948686),(1003,16778706998),(1012,1008927826593251472),(1087,916113412467674390415538610231),(1116,136904970133691),(1128,1966310),(1134,3449209),(1144,98416425255046),(1151,139104932946151),(1154,16644915320),(1155,11437526296992653131814),(1158,37783396492986988307562525),(1169,1715924790516776992),(1170,16779108567),(1171,14429659278),(1172,14429667481),(1173,11806479192865622130720),(1181,3514721),(1182,2892097),(1192,1134987379708313724),(1193,864771402066083904),(1194,1008886590141939808),(1195,837755852756664378),(1200,36574286084320138514333728),(1218,16107700288),(1220,10336018579),(1223,3579082729848245288992),(1226,113643639274792352479641625),(1230,1974445),(1241,12987052816778589241376),(1249,6862891440529069260833),(1256,9076626847211648532614),(1257,1135030266030686301),(1258,238048629981240),(1263,37783211921949166198521888),(1264,16779256039),(1279,135797739929686),(1286,13651153631026661179442),(1290,1116976274834137143),(1291,15827824379233628250182),(1296,221207),(1301,9335174030110903509197),(1303,1126029114626760843),(1307,1139543212648317098),(1310,1139543212648267957),(1312,1121531562246471833),(1314,16712130787),(1315,16577749175),(1320,80273879416966),(1321,11585073225236054728730),(1324,1121523315305160857),(1348,139103322177693),(1349,11437499272096421175334),(1350,127558852821175),(1354,15101264077),(1359,11409866894),(1364,14020088509750865256508),(1369,9224426000128558121164),(1371,9076838540038198575247),(1384,309521584070535900715876286496),(1402,1130540410768654489),(1406,15100256345),(1417,8117522241875204046988),(1419,1121530463808970968),(1421,128653061644312),(1423,15704719384),(1428,12282175630),(1429,16779255991),(1432,1121528814205984976),(1448,15704965174),(1457,16779108535),(1468,37782510941179012280967200),(1483,37783211921949165929889821),(1484,1108004270019068057),(1486,16510705851),(1505,12282183833),(1510,135252212498579),(1529,1121531561172869304),(1543,123159598211216),(1556,131955691233424),(1557,120407731691654),(1563,132506252288153),(1575,14698340499),(1577,12282208403),(1581,10537255051),(1592,1116991675178483832),(1603,124806650757288),(1610,9150404784419448447030),(1622,981870485908709403),(1624,11437499272096421175318),(1658,10537345171),(1661,12282110087),(1662,10537279627),(1664,1121530463808970936),(1678,1693488165703065656),(1687,1116976276981882958),(1689,106394622395774242019573792),(1693,9298275989428407902297),(1694,9298275991627162722397),(1704,8634040080387332194393),(1706,842273747645841542),(1710,15436873824),(1711,16913318012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1dc1dd820f12a1 0x254201dc4931252 0xafc3af406b81be 0x44411e8455017a) (w 0xbe408b86ff00d6 0x1d6a035c03b052a 0xa5469d807780f2 0x1ab449d854080f3)) (q (w 0xec0358079065a 0xfc04a8a0c80d7 0x30c34d8711073a 0x1a9c09d89df08ae) (w 0xbac0e18111047a 0x224c450832d0b92 0xec03587710f7a 0xee14a822f00ba))) (q (q (w 0x124c1b38cf512a1 0x1114088808300d7 0x10940884079852a 0x9403c88a1065a) (w 0x8bc13480010076 0x31c04c4001852a 0xba4028803f0192 0x1ef43c986910d36)) (q (w 0x16d404486a7004a 0x143c2a6826908d6 0x26201dc295045e 0xfc0b88011011a) (w 0x1a4434d8a8b1962 0x4625984730d4e 0xa54000803b020e 0x2c017850f0a9a)))) (q (q (q (w 0x2404f822f002e 0xef413c818c8003 0x133c29d888f05da 0x28f4133849b0982) (w 0x23c01c8c7113fe 0xe62878621133a 0x2f434d807b0381 0x9a4495823d0d4e)) (q (w 0x2624361403b919e 0x28542498367087e 0x21aa01cc0390076 0x1d6444f803b86be) (w 0x31c451e849b04a6 0x1e63cf899d011e 0x34f4129803b0eb1 0x227c01c879f00f2))) (q (q (w 0xbc04f80090002 0x20d2000c0170016 0x94c2c640098626 0x124c00481030292) (w 0x5c00580010282 0x1724369881a8003 0x20ac3b28145004a 0x9a40fd804b04ba)) (q (w 0x264148001002e 0xe600081cf002d 0x20ac3d88afd15a1 0x243c38039020e) (w 0x2c4148813029e 0x20ca01cc00104d2 0x8d4421876706ba 0x2fa01dc5c31082))))) (q (q (q (q (w 0x1e60fa8891018a 0x1e40e18a210479 0x233c0b9877c80f7 0x514012803b00f6) (w 0x7ec025825d0b86 0x17144ca407b84d2 0x102c2e187670b7e 0xacc36580251066)) (q (w 0x20e13487891086 0x41c04182950021 0xbc287854d039e 0x401c807b045e) (w 0x27fa008c00b002e 0x102c328877d018a 0x1b64396821f0c5a 0x14435386a90d36))) (q (q (w 0x73c174850f064e 0x44420807b0f3e 0x2c00b80010072 0x27fc0f14051805e) (w 0xb7c1f083e9004a 0x14450a840b111e 0x21043cf81cf119e 0xe4117807b0022)) (q (w 0x2c017850f04d2 0x1d0a008c001002e 0x243c3825302c6 0x4400b800b1026) (w 0x12c0a2803a8013 0x94c040403983f6 0x1b2c419840b0ece 0x210401c87891086)))) (q (q (q (w 0xb0201cc01904d2 0x2f40628155008e 0x21fc053403b8926 0x9a42e180790b92) (w 0x1bd41a8806e808f 0x5dc0cb886b111e 0xd5c02780470382 0x1b5434e870f0e36)) (q (w 0x32c434b86930d22 0x12c2e181450076 0x1d6a023c54d04d2 0x1e42027c7a102c6) (w 0x94c34a40518b12 0xa5412d887e80df 0x94c019804f00a2 0x11c083806f0816))) (q (q (w 0x6400481cf0072 0x143c0008011001e 0x600b800b005e 0x4004c575005d) (w 0x4633082728003 0x5e00088ff005d 0xbc31689e10001 0x180c12983dc8067)) (q (w 0x228201cc5f11662 0x1a4413740478116 0x9c19381990d4e 0xe842c281ad0526) (w 0x9c1698b78804f 0x111c031845b05d6 0x922013c22f0566 0xb7c0b981ad0122)))))) (q (q (q (q (q (w 0x261422383e908b6 0x114c1178027004a 0x5c01782690016 0xcc0058037004f) (w 0x2c5c2108146806f 0xa3c0e981db0316 0x11a4014404f8be2 0x13c1a185e10882)) (q (w 0x41c17385390be2 0xa6005849d0d1e 0x255c0e48563056d 0x127434781070052) (w 0x2c409882b103a 0x11e2014c5f10ca2 0x13e01281830882 0x20ac40d88170052))) (q (q (w 0xcc00b8269103a 0xa60178001006e 0x20ba028c49d00f9 0x210c1598833009e) (w 0x1da027c269106a 0x11a43bf82530526 0x1de45084790882 0x1ac38a810703c1)) (q (w 0x9405b8047031a 0x8bc134889100ee 0xcc01b804f0052 0x2c0178001002e) (w 0x1e3c4ea86f0808f 0xef4220846909ca 0x17602e820d08f2 0xeac035c11d0169)))) (q (q (q (w 0x1dbc598803902a6 0x9405b81730ab6 0x14424d89d300ba 0x194429c826900fa) (w 0x11e202ec2eb0be2 0xeac059407788d2 0x8340ed8105023a 0x94c23c8a9f02a6)) (q (w 0x6643c981090396 0x9bc1dc8a530596 0x1cd435386910d36 0xa4c4ea83270dc2) (w 0x17c40e980770ee2 0x1de175822f0a72 0x2dc0c683ad0e29 0x1744418077004a))) (q (q (w 0x2c014804f008e 0xcc00b802f04d2 0x77a014c001006e 0x1fa41d5858d00d6) (w 0xe412981530c06 0x2dc328855b1662 0x17c40058029001e 0xbc01b8539002e)) (q (w 0xad414040298002 0xe612581c714b2 0xa44ce8033004d 0x178407e8d00804f) (w 0x77c607814d0a36 0x86c0f983db0b1a 0x14e420681f10c06 0xa40c88027006e))))) (q (q (q (q (w 0xbc00085f10016 0x2c4c24027802e 0x2a5423080248053 0x6b430183df02e6) (w 0x9a404882e104fe 0x32b40cd403788b6 0x8e2023c2eb0b22 0x1a9c395802508c2)) (q (w 0x1bcc16f869b07d2 0xdc023879b094a 0x8bc134844708b6 0x17c4014803308a6) (w 0x40138017005e 0x99423b84ea8067 0x17c401980378a72 0x40138017005e))) (q (q (w 0xf7c0f387648067 0xb8413f8603022a 0x81c38340478016 0x1d0c3288af5056a) (w 0x1e1c23a8a5902c6 0x2c40980471386 0x5a43a340478be2 0x9fc39d81ad0b22)) (q (w 0xfa416f82490122 0x17c4135844708b6 0xcc023822f0032 0xbc0008017004e) (w 0x5c01380370052 0x2401780010be2 0x2ec0a1858c8003 0x4fc06740098b0a)))) (q (q (q (w 0x240ac8157017a 0x183200bc0010016 0x35443bb820b05ae 0x1e6200cc269004a) (w 0xe4a013c75302c6 0x2c0f5402f8002 0xe3c55940338002 0xde31184b90482)) (q (w 0x1cba023c0010a49 0x61413b404f8002 0xeec2498927020a 0x1db4656847280bb) (w 0x174035c3bf0b2a 0x2c0e489250c46 0x427a802f133a 0x84c250405d852a))) (q (q (w 0x26cc0da83650732 0x241c02685cb09c2 0x1c4446e893b0762 0x1aac35686af0d22) (w 0x8bc1db832b0d4e 0x13c29b82950a1e 0x1de0008033008e 0x14a41888d1d0c99)) (q (w 0x66424d813d0296 0x237449d89071a66 0x1a9c35586ad0d22 0x188c129823b0d16) (w 0x9449285fd00ba 0x9a414a853700ee 0x13d4019802f133a 0x13c023822f0002))))))) (q (q (q (q (q (q (w 0x50202ec001120a 0x33c00e81790926 0x240ac8157013a 0xbc000800b00ba) (w 0x9401d8118803b 0x1fc1b48441049e 0xee134804b1512 0xec005840b00d5)) (q (w 0x176000802f052a 0xa54000800b00d5 0x1ddc062820880d7 0x164190859505ce) (w 0x1374012823b067e 0x188c25c8241006e 0xa5401d805d00d6 0xbc4ce82690016))) (q (q (w 0xcc023801d0002 0x89201bc001120a 0x1bc074846d0062 0x24141a482950076) (w 0x4023801d006e 0x64a00ec02f0066 0x7600e85650002 0x177c545828b1a01)) (q (w 0x6bc18b82810332 0xc629c899d09ea 0x1d940628011069d 0x285c3b74011903a) (w 0x4401881f90d2e 0x19142c081db004a 0xa2c15a831907b2 0x2c5c680844106de)))) (q (q (q (w 0xd2c14085df023a 0xc5c29382110332 0x2674000826909ea 0xbc00e85390be2) (w 0x742008c04f079e 0x14e451581bd0072 0x2c008804f0be2 0x74017899d04d2)) (q (w 0xa5412981608023 0x5e017800b002e 0x664482812f0a51 0x1aac34888dd1516) (w 0x13d4027892b0d4e 0xa54482401d8002 0x13c2fe801d0063 0x112404a401d8002))) (q (q (w 0x444506813b073a 0x5c448285c90d46 0x2a2c529803f009a 0x1a4434d87110e5a) (w 0x8f435386a90192 0xbac11780011256 0x9b400e80250062 0xcc000801104d2)) (q (w 0x10d441a401d808e 0x4008826c8063 0x1a4c0848360806f 0xbac00b800902ae) (w 0x7404b8031006e 0xe1a00bc00b005e 0x120c02085510766 0x28c1f086c5090a))))) (q (q (q (q (w 0x1134228839b1732 0x3ac049863f0882 0x354123824f093a 0xc617582330b6e) (w 0x241422a8b1b1a5d 0x171c24d81c48073 0x4e44b084e1049e 0x1cb449d80310072)) (q (w 0x1aa4356869b0db2 0x241414a832d0d4e 0xbac2db82690a6e 0xee172860c8063) (w 0x28c1da867b06a5 0x26cc1f08365084e 0x1a6c49d83b10182 0x12a412785050b8e))) (q (q (w 0x1abc24d8637094e 0x4e44b086a70d5a 0xedc14a832d0402 0xc40128537120a) (w 0xcc023803705d6 0x16dc287800104d2 0x50200bc04f002e 0x274038817918b6)) (q (w 0x240ab8159019e 0xbc0278001002e 0x18cc01040098016 0x5e017804f0b6e) (w 0x69409685950055 0xbc2cc804b04a6 0x93c02380090022 0x1daa010c72d0002)))) (q (q (q (w 0x642ca82c70076 0x237400b80250042 0x1a4434d86cf0db2 0xcb435386a90d56) (w 0xcc01b8905052a 0x742db80470c66 0x24027800104d2 0x9c2ca8068802f)) (q (w 0x1d4c0b487768033 0x1d1c0b4876a803b 0x64025801d0b2a 0x2c017825303d6) (w 0x2600b80010012 0x1c4615803d02a9 0x18cc27a823f016e 0x14dc2928051049e))) (q (q (w 0x4005826d03d6 0x13c00485f10022 0x124c0814017805e 0x16540f585370b72) (w 0x4005801700be 0xfac1154017805e 0x65428b84ec8033 0x2400b80190bd6)) (q (w 0x40178011009e 0xe0c15181a88003 0x26158836d03ae 0x16344aa8cfd0f25) (w 0x5e1578a408023 0x1b200cc0010059 0x18a4002801d8b22 0x2344073813501ae)))))) (q (q (q (q (q (w 0x2342010c00b0c02 0x64014800b003a 0x13d400d88d0803b 0x1ae42fc88d0804b) (w 0x231c00281a70376 0x640108025003a 0xa2c090401d8052 0x240d5846f058a)) (q (w 0x21446882990b22 0x7400c82870052 0xca449e84d68043 0x2417583d3058a) (w 0x164422d85f90342 0xa1c010845311a2 0x2600c801d0052 0x39c07081b7054d))) (q (q (w 0x2600483928043 0x18a409a802101dd 0x13d2010c08501ce 0x17e400d86b90376) (w 0x1401088d1026a 0x7400c85f50012 0x5f2004c25900c6 0x2e416e83a700e6)) (q (w 0x863008020803b 0x38c06d402581c2 0x124c16d830c804f 0x2f34011402998a6) (w 0x4d435d80d70376 0x94400c88d10bfe 0x841bc402b91a2 0x4d435d8c530926)))) (q (q (q (w 0x32b406e81b2805b 0x6ec01687b50eda 0x164432e868305b6 0x17c4005839308a6) (w 0x6402d81350056 0x150c113402d91a2 0x6ec067820300aa 0x39c35c81fd00e6)) (q (w 0xb4002801d01c6 0x2c0158019026a 0x33a002c8d10012 0x4d42c280e50376) (w 0x5446881bf0a86 0x72004c001000a 0xa45e6869501a6 0x662ff813500b6))) (q (q (w 0x2ca41e0804913a1 0xb62fa82af1786 0x314c07c816d0021 0xb421b80cd0266) (w 0xabc0b2401199f6 0x16346298bc30226 0x17d4005801103be 0x5a008c001002a)) (q (w 0x44c0b240178bea 0xf7c18a83ab1626 0x314c00b85f517e6 0xd62017c2e11852) (w 0x234416d8493030e 0x440078c53005e 0x2400080150056 0x2043b3400f800a))))) (q (q (q (q (w 0x5c007802f8d2a 0x2c01580110012 0x160008005002a 0x321a004c00102e9) (w 0x2c0c4400f933a 0xac400740178002 0x112007ca8d057a 0x14e400780050002)) (q (w 0x7546ae400f800a 0x12015c9d30746 0xa740ad403184a6 0x1d42a5808f000e) (w 0xa7c1428a3703b2 0x144ce86210aee 0x357c09485e6800f 0x68c28880f31aba))) (q (q (w 0x2406980250a5a 0x10fc02989548067 0xafc5e1836718a6 0x2c019802b01a6) (w 0x1724364402b8012 0x3cc6af81cd05d6 0x9400583a30a22 0x752015c02b0012)) (q (w 0xac1d18d5d08ba 0x242ee800b000e 0x9ac5a840078e5e 0x321a015c0010236) (w 0xbe40ae801b011e 0x26740dd830d01ba 0x4d42fc85ff000a 0x6c5e680208067)))) (q (q (q (w 0x4d4019803789ea 0xee003802b0bfe 0xbac24e89231551 0x18845a8403d992a) (w 0x19441e3803d1022 0x1fec08d87410ffe 0xf600087f51002 0x3740ae827505b9)) (q (w 0x1401fc1bb061a 0xdc09a85f90bfe 0xc401e85ff026a 0x1e00380170076) (w 0xc608b82fb0051 0x5e00580170745 0xa6c2258ad11abd 0x7340d1821905d2))) (q (q (w 0x9439785110bce 0xc4002840b0016 0x9600b80070056 0xcc17b81ff0249) (w 0x14003802516c6 0xcc07940258056 0x960158025120a 0x314c16d849301b1)) (q (w 0xac523801a8057 0x4058825d0052 0x170a00dc007000a 0x2e5c1f083e90446) (w 0x204464a84a506ea 0x46c3c287d70c42 0x1fd400987ff16a2 0x4e00b80010016)))))))) (q (q (q (q (q (q (w 0x8a41f486670345 0x12944868375172e 0x179c14f8d5f0b92 0x1774397851100ce) (w 0x17fc01f402b800a 0x5c01581350bf2 0x14012801b0026 0x168c1b481248063)) (q (w 0x4c0158b630062 0x5c0128005000e 0x37436140078036 0xb6c09a81b30376) (w 0x3cc44782e90216 0x1e7c414880f120a 0x400b801b000e 0x5a43af4007804a))) (q (q (w 0x1844a984890096 0x2c629849314a2 0x400a82db000a 0x29440b184888027) (w 0xb6c06f8c4f0d7a 0x1400581408037 0xa8407f40258026 0x4c40a880350136)) (q (w 0x2ca4039899d011e 0x1a540698bc3186e 0x5c00d802504a6 0x1400582db0026) (w 0x1e0008007002a 0x8412a899d0019 0x1400780090562 0x2944c7400d800e)))) (q (q (q (w 0x357c01682eb001a 0xa1c135802708ba 0x1444004872f0bea 0x440078d5d002e) (w 0x4e003800505b2 0xb3200dc00f0011 0x21b4656885b01ea 0x1cbc143826b13a6)) (q (w 0x205c42e882f0eda 0x7a2010c5f50016 0x165c2ca828704d6 0x842fa85990e5e) (w 0x4406982c90452 0x145958af50342 0x1c009801b055e 0xabc57a81a11aba))) (q (q (w 0x46003801b1656 0x129408580430839 0xa1c1358d5f00ce 0x144439782e90a9a) (w 0x142cc80170bce 0x1c009801b0bea 0xba006c00d0346 0x14005800d04a6)) (q (w 0x1c00780110026 0x2432e872e800f 0x1c3444009800e 0x4045a8400d8012) (w 0x4e2007c001000e 0x9b429280d30072 0x74145824f0a6e 0x2ac050805b0cba))))) (q (q (q (q (w 0x1400480070ce2 0x3a008c00d001e 0x1c00485b70052 0x11ec22583d48027) (w 0xd6c58f81a311ba 0x38c06980e70d56 0xa2c00e80fb064e 0x19741f580ab0142)) (q (w 0x4c08380170022 0x1400480070ce2 0x1cba005c00b001e 0x5432e82530032) (w 0x1400380010016 0xab44ce81668003 0x3402b80090156 0x1400080070cba))) (q (q (w 0x163178001801e 0x2003c12b0001 0x48c0004009824e 0x361bb80008017) (w 0x2007c0f70001 0xe5400040118bc6 0x5620c80008027 0x200bc0d10001)) (q (w 0x67c0004019973a 0x7610280008037 0x2010c8b90001 0x9f400040258e12) (w 0xa614b8000804f 0x2015c10d0001 0x7c000402d80ca 0xbe6aa8000803f)))) (q (q (q (w 0x5a000c0870001 0x1cba018c005145e 0x6601585bd0032 0xc01383a70001) (w 0x64003872f004f 0xe9c039802e8067 0x562017c0010036 0x2c0bf83a70052)) (q (w 0x640018027002e 0x1cba00bc72f0066 0x55c1d388f10036 0x1e9200cc3f502aa) (w 0xc000801b074e 0xe00380308003 0x143288a450002 0x1cba000c72f002e))) (q (q (w 0x442ee80190006 0xb400940018002 0x16000800f0007 0xac00f81f10049) (w 0x1e1c98001000a 0x16dc00a801d0045 0x1415b8007001a 0x64400140058002)) (q (w 0x61a002c001000a 0x24000800f056e 0x1400180078016 0x841c940038002) (w 0x7a001c0010006 0xc000802b133a 0x2ada001c0010026 0x1c1b6802f09ea)))))) (w 0x17fc015801f001e 0x4c0008003026a 0x2 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h79 h80 h88 h95 h97 h103 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4041,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1167,Z2109,(R u127 Z3063 127)⟩,⟨⟨(R u88 Z385 88),Z4123,(R u88 Z385 88),(R u88 Z385 88)⟩,(R Z1388 u95 95),Z2283,Z3505⟩,⟨(R Z613 u80 80),Z1533,(R u34 (R u18 Z2557 18) 34),Z3800⟩,⟨(R u18 Z890 18),Z1854,Z2793,Z3942⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4059,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u88 Z1227 88),(R u98 Z2163 98),(R u127 Z3152 127)⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1423,Z2335,Z3595⟩,⟨Z654,Z1606,Z2630,Z3861⟩,⟨Z950,(R u98 Z1932 98),(R u88 Z2898 88),Z3960⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4077,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1274,Z2223,Z3209⟩,⟨⟨Z516,Z4160,Z516,Z516⟩,Z1443,Z2365,Z3651⟩,⟨Z716,(R u98 Z1737 98),Z2682,Z3901⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2016,Z2962,Z4004⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4107 u103 103),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1329 82),Z2255,Z3337⟩,⟨Z554,(R Z1496 u95 95),(R (R Z2458 u47 47) u64 64),Z3741⟩,⟨Z790,(R u34 Z1803 34),Z2736,(R Z3922 u23 23)⟩,⟨Z1074,Z2064,Z3007,(R Z4024 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4045,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u88 Z1212 88),(R Z2115 u97 97),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u88 Z398 88),Z4128,(R u88 Z398 88),(R u88 Z398 88)⟩,(R Z1393 u95 95),(R (R Z2302 u47 47) u61 61),Z3525⟩,⟨Z618,Z1539,(R u98 (R u82 Z2583 82) 98),Z3817⟩,⟨(R u82 Z903 82),Z1886,Z2804,Z3946⟩⟩,⟨⟨⟨Z159,Z4063,Z159,Z159⟩,Z1235,(R (R Z2193 u47 47) u59 59),(R u127 Z3162 127)⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,Z1427,Z2343,Z3615⟩,⟨(R u79 Z659 79),(R (R (R Z1630 u24 24) u31 31) u64 64),(R Z2642 u119 119),Z3868⟩,⟨Z961,(R u98 Z1943 98),Z2912,Z3984⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4083,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1283,Z2231,(R Z3226 u128 128)⟩,⟨⟨Z532,Z4164,Z532,Z532⟩,Z1447,Z2370,Z3680⟩,⟨(R Z721 u80 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697,Z3907⟩,⟨(R u82 Z1011 82),Z2021,Z2966,Z4008⟩⟩,⟨⟨⟨Z307,(R Z4111 u103 103),Z307,Z307⟩,Z1341,Z2259,Z3413⟩,⟨Z558,Z1503,(R (R Z2482 u111 111) u128 128),Z3759⟩,⟨Z794,(R u34 Z1815 34),(R Z2748 u119 119),Z3926⟩,⟨(R u18 Z1095 18),Z2076,Z3015,(R Z4028 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4049,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u88 Z1216 88),(R u98 Z2145 98),Z3111⟩,⟨⟨(R u1 Z421 1),Z4132,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1399,(R Z2323 u111 111),Z3572⟩,⟨(R u79 Z645 79),Z1545,(R u55 Z2595 55),Z3837⟩,⟨(R u82 Z910 82),(R (R Z1901 u97 97) u103 103),(R u63 (R u55 Z2814 55) 63),Z3951⟩⟩,⟨⟨⟨Z185,Z4068,Z185,Z185⟩,Z1251,Z2200,(R u127 Z3166 127)⟩,⟨⟨Z486,Z4152,Z486,Z486⟩,Z1432,Z2349,Z3620⟩,⟨Z669,(R u34 (R u1 Z1663 1) 34),Z2647,Z3876⟩,⟨Z966,(R u98 Z1950 98),(R (R Z2935 u59 59) u61 61),Z3991⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4095,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1293 18),Z2240,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨(R u79 Z543 79),(R (R Z1473 u31 31) u61 61),Z2376,Z3718⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1764,(R u55 Z2703 55),Z3912⟩,⟨Z1053,Z2052,Z2977,Z4014⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4115,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1364 u31 31) u59 59),Z2266,Z3439⟩,⟨Z584,Z1510,(R (R Z2487 u80 80) u128 128),Z3764⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2753,Z3931⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2089,(R u127 Z3049 127),(R Z4032 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4054,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u88 Z1223 88),(R u98 Z2157 98),(R Z3120 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4136,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1412,(R Z2328 u111 111),Z3579⟩,⟨Z650,Z1549,(R u55 Z2607 55),Z3854⟩,⟨Z917,(R u34 Z1916 34),Z2859,Z3956⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4073,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1265,(R Z2218 u111 111),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4156,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1439,Z2358,Z3639⟩,⟨Z703,(R u34 Z1719 34),Z2678,Z3895⟩,⟨(R Z995 u24 24),(R u55 Z1974 55),Z2957,Z3996⟩⟩,⟨⟨⟨Z262,(R Z4103 u103 103),Z262,Z262⟩,(R u82 Z1319 82),Z2250,Z3325⟩,⟨Z547,Z1483,Z2380,Z3733⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1792,(R u55 Z2713 55),Z3916⟩,⟨Z1065,Z2056,Z2995,(R Z4019 u23 23)⟩⟩,⟨⟨⟨Z353,Z4119,Z353,Z353⟩,Z1370,Z2270,Z3491⟩,⟨Z590,Z1528,(R Z2537 u97 97),Z3793⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1838 98),Z2782,Z3936⟩,⟨(R u82 Z1120 82),Z2097,(R u127 Z3056 127),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4042,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1181 u95 95) u119 119),(R Z2111 u97 97),Z3068⟩,⟨⟨Z386,Z4124,Z386,Z386⟩,(R Z1389 u95 95),(R (R Z2297 u47 47) u61 61),Z3510⟩,⟨(R Z614 u80 80),Z1535,(R u34 (R u18 Z2560 18) 34),Z3810⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,Z2794,(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z146,Z4060,Z146,Z146⟩,(R u88 Z1228 88),Z2170,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z449 65),Z4141,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1424,Z2337,Z3596⟩,⟨(R u79 Z656 79),Z1618,Z2635,Z3863⟩,⟨Z951,(R u98 Z1936 98),(R u88 Z2901 88),(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4078,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1277,Z2226,Z3222⟩,⟨⟨Z520,Z4161,Z520,Z520⟩,Z1444,Z2367,Z3654⟩,⟨(R Z718 u80 80),(R u98 Z1739 98),Z2690,Z3902⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2018,Z2963,Z4005⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4108 u103 103),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1331 82),Z2256,Z3339⟩,⟨(R u79 Z555 79),(R Z1497 u95 95),(R (R Z2459 u47 47) u64 64),Z3745⟩,⟨Z791,(R u34 Z1810 34),Z2744,Z3923⟩,⟨(R u18 Z1082 18),Z2065,Z3010,(R Z4025 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4046,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u88 Z1213 88),Z2117,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z401 u80 80),Z4129,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1394,Z2307,Z3553⟩,⟨Z628,Z1540,(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨(R u82 Z906 82),Z1887,Z2805,Z3947⟩⟩,⟨⟨⟨Z160,Z4064,Z160,Z160⟩,Z1236,(R (R Z2195 u47 47) u59 59),(R u127 Z3163 127)⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,Z1428,Z2344,Z3616⟩,⟨(R u79 Z660 79),(R (R (R Z1631 u24 24) u31 31) u64 64),(R Z2643 u119 119),Z3873⟩,⟨Z962,(R u98 Z1944 98),Z2922,Z3986⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4085,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1285,Z2233,(R Z3227 u128 128)⟩,⟨⟨(R u79 Z539 79),Z4165,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1469 u31 31) u61 61),Z2371,Z3683⟩,⟨Z722,Z1746,Z2699,Z3908⟩,⟨Z1023,Z2029,Z2968,Z4009⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z4112 u103 103),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1344,Z2261,Z3415⟩,⟨Z562,Z1504,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3760⟩,⟨Z795,Z1824,(R Z2749 u119 119),(R Z3928 u103 103)⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2080,Z3016,(R Z4029 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4050,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u88 Z1217 88),(R u98 Z2148 98),Z3113⟩,⟨⟨(R u1 Z423 1),Z4133,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1400,(R Z2324 u111 111),Z3574⟩,⟨(R u79 Z646 79),Z1546,Z2598,Z3840⟩,⟨(R u82 Z912 82),Z1905,(R u63 (R u55 Z2817 55) 63),Z3952⟩⟩,⟨⟨⟨Z187,Z4069,Z187,Z187⟩,Z1256,Z2204,Z3175⟩,⟨⟨Z491,Z4153,Z491,Z491⟩,Z1433,Z2354,Z3632⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),Z2656,Z3878⟩,⟨Z967,(R u55 Z1961 55),(R (R Z2938 u59 59) u61 61),(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4097,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1299 18),Z2241,Z3317⟩,⟨(R u79 Z544 79),Z1478,Z2377,Z3719⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1769,(R u55 Z2704 55),Z3913⟩,⟨Z1057,Z2053,Z2978,Z4016⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4116,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1366 u31 31) u59 59),Z2267,Z3452⟩,⟨Z587,Z1514,Z2488,Z3765⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),Z2755,Z3933⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2091,(R u127 Z3050 127),(R Z4033 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u88 Z1224 88),(R u98 Z2158 98),(R Z3122 u128 128)⟩,⟨⟨(R u65 Z437 65),Z4137,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1413,Z2329,Z3589⟩,⟨Z651,Z1550,Z2622,Z3858⟩,⟨Z926,(R u34 Z1917 34),(R u55 Z2860 55),Z3957⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4074,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1267,(R Z2219 u111 111),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4157,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1440,Z2359,Z3641⟩,⟨Z704,(R u34 (R Z1729 u2 2) 34),Z2679,Z3896⟩,⟨(R u88 (R u82 Z997 82) 88),(R Z1980 u47 47),Z2959,Z3998⟩⟩,⟨⟨⟨Z275,(R Z4104 u103 103),Z275,Z275⟩,(R u82 Z1323 82),Z2252,Z3327⟩,⟨Z548,Z1493,Z2435,Z3735⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z1794 u97 97) u103 103),Z2731,Z3917⟩,⟨Z1069,Z2057,Z2997,(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R Z377 u24 24),Z4120,(R Z377 u24 24),(R Z377 u24 24)⟩,Z1371,Z2273,Z3495⟩,⟨Z595,Z1529,(R Z2538 u97 97),Z3794⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),Z2783,Z3937⟩,⟨(R u88 Z1156 88),Z2102,(R u127 Z3057 127),(R Z4038 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u88 Z1210 88),(R Z2112 u97 97),Z3071⟩,⟨⟨(R u88 Z389 88),Z4126,(R u88 Z389 88),(R u88 Z389 88)⟩,(R Z1390 u95 95),(R (R Z2299 u47 47) u61 61),Z3521⟩,⟨(R Z616 u80 80),Z1536,(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨(R u82 Z901 82),Z1867,Z2799,Z3944⟩⟩,⟨⟨⟨Z147,Z4061,Z147,Z147⟩,(R u88 Z1229 88),Z2174,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1425,Z2339,Z3613⟩,⟨(R u79 Z657 79),(R (R (R Z1628 u24 24) u31 31) u64 64),Z2636,Z3864⟩,⟨Z952,(R u98 Z1937 98),(R u88 Z2904 88),(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4079 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1280,Z2229,(R Z3224 u128 128)⟩,⟨⟨Z522,Z4162,Z522,Z522⟩,Z1445,Z2368,Z3661⟩,⟨(R Z719 u80 80),(R u98 Z1740 98),Z2691,Z3903⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2019,Z2964,Z4006⟩⟩,⟨⟨⟨Z300,(R Z4109 u103 103),Z300,Z300⟩,(R u82 Z1332 82),Z2257,Z3341⟩,⟨(R u79 Z556 79),(R Z1499 u95 95),(R (R Z2460 u47 47) u64 64),Z3756⟩,⟨Z792,(R u34 Z1811 34),Z2745,Z3924⟩,⟨(R u18 Z1083 18),Z2067,Z3012,(R Z4026 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4047,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u88 Z1214 88),(R u34 Z2122 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4130,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1395,Z2309,Z3560⟩,⟨Z637,Z1541,(R u98 (R u82 Z2587 82) 98),Z3833⟩,⟨(R u82 Z907 82),Z1898,(R u63 (R u55 Z2808 55) 63),(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z161,Z4065,Z161,Z161⟩,Z1247,(R (R Z2196 u47 47) u59 59),(R u127 Z3164 127)⟩,⟨⟨Z471,Z4148,Z471,Z471⟩,Z1429,Z2345,Z3618⟩,⟨Z663,(R u88 Z1643 88),(R Z2645 u119 119),Z3874⟩,⟨Z963,(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61),Z3987⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4091,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1286,Z2235,(R Z3229 u128 128)⟩,⟨⟨Z541,Z4166,Z541,Z541⟩,(R (R Z1470 u31 31) u61 61),Z2374,Z3697⟩,⟨(R Z723 u80 80),Z1751,Z2700,Z3909⟩,⟨(R Z1046 u23 23),Z2031,Z2971,Z4010⟩⟩,⟨⟨⟨Z329,(R Z4113 u103 103),Z329,Z329⟩,(R Z1362 u31 31),Z2262,Z3417⟩,⟨Z565,Z1506,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3762⟩,⟨Z796,(R u98 Z1826 98),(R Z2750 u119 119),Z3929⟩,⟨(R u82 Z1107 82),Z2083,Z3017,(R Z4030 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4051,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u88 Z1218 88),(R u98 Z2151 98),(R Z3118 u128 128)⟩,⟨⟨(R u1 Z424 1),Z4134,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1401,(R Z2325 u111 111),Z3575⟩,⟨(R u79 Z647 79),Z1547,(R u55 Z2600 55),Z3841⟩,⟨(R u82 Z914 82),(R u34 Z1911 34),(R u63 (R u55 Z2820 55) 63),Z3954⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4070,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1262,Z2205,Z3177⟩,⟨⟨Z497,Z4154,Z497,Z497⟩,Z1436,Z2356,Z3633⟩,⟨Z694,(R u34 (R u1 Z1668 1) 34),Z2667,Z3879⟩,⟨(R u18 Z974 18),(R u55 Z1964 55),Z2941,(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z244,Z4099,Z244,Z244⟩,Z1311,Z2242,Z3321⟩,⟨(R u79 Z545 79),Z1480,Z2378,Z3722⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1780,Z2706,Z3914⟩,⟨Z1063,Z2054,Z2989,(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4117,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1367 u31 31) u59 59),Z2268,Z3456⟩,⟨Z588,Z1516,Z2511,Z3773⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),Z2776,Z3934⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2093,(R u127 Z3051 127),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4056,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u88 Z1225 88),(R u98 Z2160 98),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4138,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1414,Z2332,Z3591⟩,⟨Z652,Z1551,Z2623,Z3859⟩,⟨(R Z940 u23 23),(R u34 Z1922 34),(R u55 Z2862 55),Z3958⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4075,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1268,(R Z2221 u111 111),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,Z1441,Z2361,Z3642⟩,⟨Z706,(R u98 Z1735 98),Z2680,Z3899⟩,⟨(R u82 Z998 82),Z2011,Z2960,Z3999⟩⟩,⟨⟨⟨Z277,(R Z4105 u103 103),Z277,Z277⟩,(R u82 Z1325 82),Z2253,Z3328⟩,⟨(R u79 Z550 79),(R Z1494 u95 95),Z2450,Z3737⟩,⟨Z788,(R (R Z1795 u97 97) u103 103),Z2732,Z3918⟩,⟨Z1070,(R Z2059 u103 103),Z2998,(R (R Z4022 u23 23) u103 103)⟩⟩,⟨⟨⟨(R Z378 u24 24),Z4121,(R Z378 u24 24),(R Z378 u24 24)⟩,Z1375,Z2275,Z3496⟩,⟨Z607,Z1530,(R Z2539 u97 97),Z3795⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1840 98),Z2787,Z3938⟩,⟨(R u88 Z1158 88),Z2103,(R u127 Z3061 127),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u88 Z1211 88),(R Z2114 u97 97),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u88 Z395 88),Z4127,(R u88 Z395 88),(R u88 Z395 88)⟩,(R Z1392 u95 95),(R (R Z2300 u47 47) u61 61),Z3524⟩,⟨(R Z617 u80 80),Z1538,(R u98 (R u82 Z2577 82) 98),Z3816⟩,⟨(R u82 Z902 82),Z1875,Z2802,Z3945⟩⟩,⟨⟨⟨Z158,Z4062,Z158,Z158⟩,(R u88 Z1234 88),(R (R Z2191 u47 47) u59 59),(R u127 Z3161 127)⟩,⟨⟨(R u65 Z452 65),Z4143,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1426,Z2341,Z3614⟩,⟨(R u79 Z658 79),(R (R Z1629 u31 31) u64 64),(R Z2641 u119 119),Z3866⟩,⟨Z960,(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4081,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1282,Z2230,(R Z3225 u128 128)⟩,⟨⟨Z528,Z4163,Z528,Z528⟩,Z1446,Z2369,Z3670⟩,⟨(R Z720 u80 80),(R u98 Z1742 98),Z2696,(R Z3906 u103 103)⟩,⟨(R u82 Z1010 82),Z2020,Z2965,Z4007⟩⟩,⟨⟨⟨Z304,(R Z4110 u103 103),Z304,Z304⟩,Z1337,Z2258,Z3399⟩,⟨(R u79 Z557 79),Z1500,Z2472,Z3758⟩,⟨Z793,(R u34 Z1813 34),(R Z2747 u119 119),Z3925⟩,⟨(R u18 Z1094 18),Z2070,Z3013,(R Z4027 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4048,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u88 Z1215 88),(R u34 Z2125 34),Z3105⟩,⟨⟨(R u1 Z420 1),Z4131,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1397,Z2311,Z3564⟩,⟨Z638,Z1542,Z2594,Z3835⟩,⟨(R u82 Z909 82),(R (R Z1900 u97 97) u103 103),(R u63 (R u55 Z2811 55) 63),Z3950⟩⟩,⟨⟨⟨Z176,(R Z4067 u103 103),Z176,Z176⟩,Z1248,Z2199,(R u127 Z3165 127)⟩,⟨⟨(R Z484 u2 2),Z4150,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1430,Z2348,Z3619⟩,⟨Z664,(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2646 u119 119),Z3875⟩,⟨Z964,(R u98 Z1949 98),(R (R Z2934 u59 59) u61 61),Z3988⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4093,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1288,Z2236,(R u127 Z3253 127)⟩,⟨⟨Z542,Z4167,Z542,Z542⟩,(R (R Z1471 u31 31) u61 61),Z2375,Z3716⟩,⟨(R u79 Z761 79),Z1763,(R u55 Z2701 55),Z3911⟩,⟨Z1051,Z2051,Z2972,Z4012⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4114,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1363 u31 31) u59 59),Z2265,Z3434⟩,⟨Z571,Z1509,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3763⟩,⟨Z797,(R u98 Z1827 98),(R Z2752 u119 119),Z3930⟩,⟨(R u82 Z1109 82),Z2086,(R u127 Z3045 127),(R Z4031 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z4053 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u88 Z1222 88),(R u98 Z2154 98),(R Z3119 u128 128)⟩,⟨⟨(R u1 Z426 1),Z4135,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1404,(R Z2326 u111 111),Z3578⟩,⟨(R u79 Z648 79),Z1548,(R u55 Z2606 55),Z3848⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1912 34),(R u63 (R u55 Z2823 55) 63),Z3955⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4072,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1264,(R Z2217 u111 111),Z3196⟩,⟨⟨Z498,Z4155,Z498,Z498⟩,Z1437,Z2357,Z3635⟩,⟨Z695,(R u34 (R u1 Z1669 1) 34),Z2670,Z3881⟩,⟨(R u18 Z985 18),(R u55 Z1970 55),Z2944,Z3995⟩⟩,⟨⟨⟨Z261,Z4101,Z261,Z261⟩,(R u82 Z1316 82),Z2243,Z3323⟩,⟨Z546,Z1481,Z2379,Z3724⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1782,Z2710,Z3915⟩,⟨Z1064,Z2055,Z2994,(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R Z349 u103 103),Z4118,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1369,Z2269,Z3458⟩,⟨Z589,Z1527,Z2525,Z3774⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),Z2781,Z3935⟩,⟨(R u82 Z1119 82),Z2094,(R u127 Z3055 127),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4058,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u88 Z1226 88),(R u98 Z2161 98),(R u127 Z3151 127)⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1421,Z2333,Z3593⟩,⟨Z653,Z1552,Z2624,Z3860⟩,⟨Z948,(R u34 Z1924 34),(R u55 Z2865 55),Z3959⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4076,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1273,(R Z2222 u111 111),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z515,Z4159,Z515,Z515⟩,Z1442,Z2363,Z3644⟩,⟨Z707,(R u98 Z1736 98),Z2681,(R Z3900 u23 23)⟩,⟨(R u82 Z1000 82),Z2013,Z2961,Z4000⟩⟩,⟨⟨⟨Z282,(R Z4106 u103 103),Z282,Z282⟩,(R u82 Z1328 82),Z2254,Z3333⟩,⟨(R u79 Z551 79),(R Z1495 u95 95),(R (R Z2456 u47 47) u64 64),Z3739⟩,⟨Z789,Z1799,Z2733,Z3921⟩,⟨Z1072,(R Z2060 u103 103),Z3004,(R Z4023 u23 23)⟩⟩,⟨⟨⟨Z383,Z4122,Z383,Z383⟩,Z1381,Z2276,Z3498⟩,⟨(R Z612 u80 80),Z1532,(R u34 (R u18 Z2551 18) 34),Z3799⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z2788,Z3939⟩,⟨(R u88 Z1161 88),Z2106,(R u127 Z3062 127),Z4040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
