import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2394387 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 126457662455886) (lf 141838208024582) (lf 141838208024582)) (lf 56628540137479) (lf 13758980235) (lf 132506990543024)) (node (lf 17043571204103) (lf 96768768688294) (lf 132505178546321) (lf 3482023)) (node (lf 14161436819) (lf 31339772796967) (lf 103972048106303450790821912) (lf 3490135)) (node (lf 87421711769747) (lf 4228309023) (lf 15101296856) (lf 126453501706256))) (node (node (lf 13355835527) (lf 7046766631) (lf 14832738445) (lf 16443408564)) (node (lf 96217938927759) (lf 62126769446953) (lf 1744981) (lf 3473695)) (node (lf 30238650327059) (lf 1515577) (lf 136903761928345) (lf 3211625)) (node (lf 846763051944411276) (lf 12953518256) (lf 15503769766) (lf 1277980))) (node (node (lf 1138699) (lf 3154485291) (lf 114363102478478) (lf 1121530463204868280)) (node (lf 44532435656719) (lf 106114751733905) (lf 1761367) (lf 3309875)) (node (lf 118208171532435) (lf 106115288719541) (lf 120960373571738) (lf 3424627)) (node (lf 87421510402190) (lf 127007486189767) (lf 136904835915945) (lf 131951999451166))) (node (node (lf 13624500363) (lf 12685025453) (lf 62128917192721) (lf 8658034801)) (node (lf 936845489248256136) (lf 4094074931) (lf 1777753) (lf 3227973)) (node (lf 84122774184073) (lf 1548349) (lf 123709890863261) (lf 3383707)) (node (lf 53330676293661) (lf 7047094345) (lf 892973) (lf 136351656640566)))) (node (node (node (node (lf 9799024774) (lf 126458199326806) (lf 9799024774) (lf 9799024774)) (lf 100616656707719) (lf 6241755211) (lf 7852417075)) (node (lf 43433863553039) (lf 1450033) (lf 8855378520966094717072) (lf 3244303)) (node (lf 99516339658901) (lf 11437260579666835947542) (lf 123709622509769) (lf 3318163)) (node (lf 10537361547) (lf 35738222010417) (lf 843875) (lf 86871619387416))) (node (node (lf 7305658333200028598407) (lf 7046897705) (lf 44535523106831) (lf 66528305946681)) (node (lf 113810124955787) (lf 106114751783085) (lf 6241853525) (lf 3195173)) (node (lf 47830836371463) (lf 35737953558553) (lf 9150562459341049888920) (lf 3391851)) (node (lf 8117414155484147122316) (lf 1745101) (lf 62129454243881) (lf 123155772080156))) (node (node (lf 2885902347) (lf 11678351531) (lf 53331750412365) (lf 1711438234930479196)) (node (lf 82209907429036952849072136) (lf 7084346957107568115856) (lf 12617996333166656897046) (lf 3424567)) (node (lf 118209782210711) (lf 106115288719513) (lf 6510321741) (lf 3408249)) (node (lf 53328528793629) (lf 127008023109831) (lf 1117024664621465768) (lf 105564793733166))) (node (node (lf 86321394720907) (lf 15906349229) (lf 114912858316945) (lf 8657969217)) (node (lf 1812127763) (lf 12416622771) (lf 66526963769431) (lf 3342663)) (node (lf 101715094446217) (lf 4094074909) (lf 6376054863) (lf 3506559)) (node (lf 53330676293649) (lf 15638012103) (lf 16108069036) (lf 1835104)))) (node (node (node (node (lf 4764852231) (lf 131956428636256) (lf 4764852231) (lf 4764852231)) (lf 127005338427527) (lf 14027432139) (lf 203416228479026)) (node (lf 43432789794823) (lf 62125695688745) (lf 1728595) (lf 3522833)) (node (lf 954862087250813074) (lf 101717107957911) (lf 119311441666201) (lf 3473761)) (node (lf 1286173) (lf 96718788228421268288241696) (lf 1612345848116297766) (lf 105563317338136))) (node (node (lf 84122371432583) (lf 12416589993) (lf 12322848423588720623630) (lf 13872528070710125068344)) (node (lf 113811198697607) (lf 97318524493969) (lf 14295916693) (lf 3162407)) (node (lf 118207768879251) (lf 66524279136281) (lf 1810643) (lf 3408241)) (node (lf 86441664369572614550798358) (lf 56630687899719) (lf 66528037642281) (lf 95668115193886))) (node (node (lf 10403029131) (lf 4094009387) (lf 53331750412305) (lf 1056863)) (node (lf 114910844559503) (lf 3691421747) (lf 119311441748119) (lf 3375425)) (node (lf 7896026202252887867526) (lf 136901614297241) (lf 6241755165) (lf 3539321)) (node (lf 35736342749201) (lf 963883583378350214) (lf 7315480619) (lf 131953073193006))) (node (node (lf 112710479093899) (lf 34637770743847) (lf 132506252353743) (lf 3195139)) (node (lf 10134659219) (lf 12685090997) (lf 66526426882073) (lf 3490127)) (node (lf 972878684850667668) (lf 105565801316524) (lf 53332555800609) (lf 86871082516496)) (node (lf 1482925) (lf 14027399305) (lf 13577380161132188991568) (lf 113262583201856)))) (node (node (node (node (lf 11208302727) (lf 136355548954736) (lf 11208302727) (lf 11208302727)) (lf 1035927981128999046) (lf 14832771277) (lf 8121131061)) (node (lf 96216999387275) (lf 35737416605713) (lf 14430150867) (lf 3244315)) (node (lf 17044108140551) (lf 101167352135846) (lf 136903762026649) (lf 3359079)) (node (lf 103914386186389) (lf 106115490054320) (lf 15571148998) (lf 126454038577176))) (node (node (lf 110512261243017) (lf 15637881001) (lf 114912858267791) (lf 136905574121688)) (node (lf 7600842263877932630150) (lf 132503030849681) (lf 16443482325) (lf 3178801)) (node (lf 100615582834823) (lf 66524816023593) (lf 1810587) (lf 3506545)) (node (lf 87421510402190) (lf 56630687883271) (lf 136905372803303) (lf 113260301500446))) (node (node (lf 11476787339) (lf 11879686315) (lf 62127843418129) (lf 1056889)) (node (lf 792713258540826760) (lf 12081062034) (lf 972895731106496662) (lf 3522881)) (node (lf 48929945346057) (lf 136902151184553) (lf 15101304989) (lf 3391869)) (node (lf 35736342732825) (lf 5436416071) (lf 1941613) (lf 117659958689846))) (node (node (lf 918828891648401546) (lf 11142112670088899641358) (lf 123709085556881) (lf 3326211)) (node (lf 12013723795) (lf 16443220149) (lf 66526963769417) (lf 3277139)) (node (lf 1269787) (lf 4362592311) (lf 106390194929471084095471648) (lf 105562780467216)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 132507057856689) (lf 131954281152576))))) (node (node (node (node (node (lf 1138823) (lf 131955220676686) (lf 1138823) (lf 1138823)) (lf 10846928735012546469894) (lf 13893197963) (lf 132506722107568)) (node (lf 43431850270727) (lf 96768768688270) (lf 132506252353681) (lf 3514795)) (node (lf 7748434236364146507923) (lf 31339772796951) (lf 123709622509781) (lf 3539287)) (node (lf 87421711769739) (lf 4228243487) (lf 15101296848) (lf 131951059927056))) (node (node (lf 11208417415) (lf 3825606697) (lf 8707854109071898132620) (lf 2039929)) (node (lf 113810124972175) (lf 62126769446929) (lf 5973385299) (lf 3490079)) (node (lf 47830836371475) (lf 35737953558581) (lf 9150593986187843240136) (lf 3309929)) (node (lf 990878240020267148) (lf 178126521466952) (lf 1908841) (lf 105563585773596))) (node (node (lf 1812045835) (lf 3154468875) (lf 114363102445710) (lf 7852630109)) (node (lf 44533509529617) (lf 132504104607913) (lf 48934106587207) (lf 3326259)) (node (lf 118209782145171) (lf 101717107974297) (lf 1810525) (lf 3506547)) (node (lf 18144022470681) (lf 113812943986823) (lf 128108608430249) (lf 136350046027806))) (node (node (lf 7453250302387237781643) (lf 11879686285) (lf 101553901283135817486237712) (lf 8658034785)) (node (lf 936845489248239752) (lf 4094107701) (lf 53332287348821) (lf 3293509)) (node (lf 101715094462613) (lf 4362575925) (lf 6510338135) (lf 3408255)) (node (lf 35736342700049) (lf 7047159881) (lf 7584194637) (lf 1572928)))) (node (node (node (node (lf 1006706695) (lf 131955757547606) (lf 1006706695) (lf 1006706695)) (lf 127005875314855) (lf 6241787981) (lf 203417436569682)) (node (lf 25840603750411) (lf 35737416622125) (lf 8855446076609906966672) (lf 3375377)) (node (lf 117108525703317) (lf 11437260579666835849238) (lf 136904298930391) (lf 3375457)) (node (lf 10671579283) (lf 35738221944865) (lf 1892455) (lf 95667712540696))) (node (node (lf 13745036271623) (lf 11879653543) (lf 52232104534087) (lf 66527500640313)) (node (lf 113811198697611) (lf 97318524526737) (lf 14564368595) (lf 3260709)) (node (lf 47832447049751) (lf 66524816023607) (lf 9150593986187843141784) (lf 3457387)) (node (lf 990895282651824268) (lf 14228750536) (lf 66527500755017) (lf 126454307012636))) (node (node (lf 5033385995) (lf 11544125578) (lf 53331750412361) (lf 1711438234930479164)) (node (lf 82209907429036952849055752) (lf 8855234388183685070992) (lf 12617996333166656798742) (lf 3522871)) (node (lf 118209782145159) (lf 136902151184567) (lf 53332555702301) (lf 3424633)) (node (lf 18144022437905) (lf 118211393151111) (lf 1080992019110232232) (lf 113261375242286))) (node (node (lf 95117487743115) (lf 15906218125) (lf 123709085573321) (lf 8657838145)) (node (lf 3422773267) (lf 12685058227) (lf 53332287348761) (lf 3359055)) (node (lf 119309428007061) (lf 4094009373) (lf 6376054815) (lf 3539327)) (node (lf 160532187676712) (lf 13490512009) (lf 15906472108) (lf 1884262)))) (node (node (node (node (lf 2617434119) (lf 136354475212896) (lf 2617434119) (lf 2617434119)) (lf 127005875298439) (lf 14832738507) (lf 2007157)) (node (lf 43433863667727) (lf 35737416622097) (lf 5839167571) (lf 3424537)) (node (lf 954862087519248530) (lf 101717107859607) (lf 136903762043033) (lf 3490145)) (node (lf 33537051025421) (lf 96718788228421268288176160) (lf 1612345848116068390) (lf 113259898847256))) (node (node (lf 92919001325703) (lf 11879653513) (lf 12322848423588720590862) (lf 13872528070709319761976)) (node (lf 113811198828687) (lf 132503030849705) (lf 14832836821) (lf 3162411)) (node (lf 87421443301511) (lf 35737953542169) (lf 14832787611) (lf 3441009)) (node (lf 86441664369572614550798350) (lf 56630687948871) (lf 13282160193960348811304) (lf 100066161770526))) (node (node (lf 11476770955) (lf 4094042157) (lf 62127843434513) (lf 1056831)) (node (lf 97316510998665) (lf 3691405331) (lf 119311441649815) (lf 3440961)) (node (lf 7896026205551422750854) (lf 106115288703129) (lf 12839366271999003951132) (lf 3187075)) (node (lf 53328528793617) (lf 1035941177416278150) (lf 199018853187658) (lf 1490998))) (node (node (lf 95118293082253) (lf 25841409253391) (lf 123709085573265) (lf 3227907)) (node (lf 10403094675) (lf 12416622741) (lf 66526963769429) (lf 3539279)) (node (lf 7969822186296669536392) (lf 105565801316508) (lf 53332555735073) (lf 95667175669776)) (node (lf 12081004712) (lf 15638143177) (lf 13577380161132188991536) (lf 117660629778496)))) (node (node (node (lf 13355786375) (lf 1035927981531652230) (lf 15906513101) (lf 136905641074869)) (node (lf 113809185431691) (lf 62126769446957) (lf 118211795902611) (lf 3326235)) (node (lf 30238650343447) (lf 101167352135830) (lf 136904298930377) (lf 3424615)) (node (lf 121506572230805) (lf 106115490054320) (lf 15571148966) (lf 131951596797976))) (node (node (lf 756688309946753158) (lf 15637749897) (lf 113813078204559) (lf 136905574121656)) (node (lf 7600842271574581174410) (lf 106114751766673) (lf 14832803989) (lf 3211569)) (node (lf 118207768879239) (lf 66524816023577) (lf 1728715) (lf 3539313)) (node (lf 10671571094) (lf 12027664488512367419398) (lf 132506789404873) (lf 117658348077086))) (node (node (lf 13624270987) (lf 12684992683) (lf 62128917192777) (lf 1056881)) (node (lf 936828446616682632) (lf 12215279762) (lf 118761685926038) (lf 3547567)) (node (lf 84628054144109948558278664) (lf 136902151184537) (lf 14832803997) (lf 3416479)) (node (lf 53328528777241) (lf 5973286983) (lf 925805) (lf 123157516910646))) (node (node (lf 918828892453732493) (lf 11142112669538808283150) (lf 132505178579089) (lf 3350935)) (node (lf 14161207443) (lf 16443154581) (lf 53332287234073) (lf 3342675)) (node (lf 17044376608787) (lf 4362592303) (lf 106390194929471083827036192) (lf 113259361976336)) (node (lf 30239724199943) (lf 1663051) (lf 132506789224625) (lf 136352327729216))))) (node (node (node (node (node (lf 1204359) (lf 136353267253326) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 113263389532298) (lf 1085497268139327664)) (node (lf 25840603766799) (lf 96768768655502) (lf 8855446076609906966728) (lf 3547567)) (node (lf 86321931657363) (lf 31339772698647) (lf 136903762043093) (lf 3211609)) (node (lf 10671595675) (lf 1581121) (lf 15101264080) (lf 136349106503696))) (node (node (lf 13355901063) (lf 3288670217) (lf 1695823) (lf 66528306077785)) (node (lf 113811198713999) (lf 91880723694654925561987088) (lf 6241820755) (lf 3522847)) (node (lf 47832446984211) (lf 66524279136309) (lf 8265118743802991411352) (lf 3342697)) (node (lf 990895282651873428) (lf 1679561) (lf 66528037642343) (lf 113260167282716))) (node (node (lf 1812062219) (lf 1342097980676988938) (lf 113813011087502) (lf 7852499005)) (node (lf 82208726765350394861289480) (lf 132503030800529) (lf 48934106488855) (lf 3359031)) (node (lf 100615985488007) (lf 136901614297269) (lf 6510321749) (lf 3252619)) (node (lf 18144022470673) (lf 127008023060679) (lf 136905372803273) (lf 100067235512366))) (node (node (lf 15944059559947) (lf 15906250925) (lf 123709085573325) (lf 8658034753)) (node (lf 1204243) (lf 7852204085) (lf 66526426882133) (lf 3342661)) (node (lf 119307280507029) (lf 4362575917) (lf 6510338127) (lf 3441023)) (node (lf 53328528744465) (lf 14027399367) (lf 7584194605) (lf 1687630)))) (node (node (node (node (lf 1543626759) (lf 136353804124246) (lf 1543626759) (lf 1543626759)) (lf 100617059360903) (lf 7315529805) (lf 203417436569650)) (node (lf 43432789794827) (lf 26941189365777) (lf 8855446076609906933904) (lf 3457297)) (node (lf 117110136316053) (lf 11437260579116744491030) (lf 123709622509721) (lf 3408225)) (node (lf 10671579275) (lf 35737953509409) (lf 57731273252903) (lf 100065759117336))) (node (node (lf 22541666230281) (lf 12416524455) (lf 43435743043599) (lf 13872528070710125199448)) (node (lf 96217938911367) (lf 132503030849709) (lf 14832804051) (lf 3309861)) (node (lf 87421443301523) (lf 31339772715033) (lf 9150593986187708924056) (lf 3285391)) (node (lf 1302559) (lf 1630279) (lf 66527500754985) (lf 131951865233436))) (node (node (lf 5033517067) (lf 1417261) (lf 62127843434569) (lf 1711438234930348092)) (node (lf 114908697059469) (lf 8855301943827363070096) (lf 12617996332616565440534) (lf 3326265)) (node (lf 6715326495144419672198) (lf 101717107875993) (lf 6510321693) (lf 3449251)) (node (lf 35736342749209) (lf 127007486173319) (lf 1117020816129196200) (lf 117659421818926))) (node (node (lf 112709673787531) (lf 1433647) (lf 132505178595529) (lf 3162371)) (node (lf 5570256915) (lf 12148170901) (lf 66526426882121) (lf 3440975)) (node (lf 828746454143238280) (lf 106115557138589) (lf 6375989279) (lf 83572547584016)) (node (lf 1417385) (lf 14564335817) (lf 1974385) (lf 1966192)))) (node (node (node (node (lf 4765048839) (lf 131956831289446) (lf 4765048839) (lf 4765048839)) (lf 819750800968704134) (lf 15906480331) (lf 991349)) (node (lf 81605370723237347941498886) (lf 62126769446959) (lf 5839151123) (lf 3490073)) (node (lf 1237015) (lf 100617327796375) (lf 136904298930389) (lf 3514795)) (node (lf 51131384569883) (lf 96718788228421268019740704) (lf 1612345298024710182) (lf 117657945423896))) (node (node (lf 110511187370119) (lf 15637815465) (lf 12322848423038629232654) (lf 136905641238745)) (node (lf 6420178585566483398790) (lf 106114751783057) (lf 16443449557) (lf 3457327)) (node (lf 100615985504407) (lf 66524816023605) (lf 1810635) (lf 3457393)) (node (lf 86441664369572614550765582) (lf 47834057990151) (lf 13282196222757367775272) (lf 1294366))) (node (node (lf 13624254603) (lf 7315267629) (lf 62128917192781) (lf 778303)) (node (lf 114910844559501) (lf 1378131176279400466) (lf 118211661586583) (lf 3473729)) (node (lf 1253401) (lf 136902151184565) (lf 15101305045) (lf 3219847)) (node (lf 53330676293663) (lf 1035945575462789254) (lf 199018853187626) (lf 105565330604086))) (node (node (lf 112710479126669) (lf 11142112670088899674150) (lf 132505178595473) (lf 3260675)) (node (lf 12013707411) (lf 16443187381) (lf 53332287332377) (lf 3260753)) (node (lf 972878684850667656) (lf 105565801250972) (lf 106390194929471084095537232) (lf 100065222246416)) (node (lf 1368103) (lf 14564270217) (lf 13577380161132188794928) (lf 123158187999296)))) (node (node (node (lf 10134610055) (lf 3288670247) (lf 14027432077) (lf 16645005524)) (node (lf 87420906365063) (lf 62125695672337) (lf 14430134419) (lf 3359007)) (node (lf 47830836387863) (lf 101167352037526) (lf 123709622395033) (lf 3457383)) (node (lf 103914386137229) (lf 12953551032) (lf 127558852591782) (lf 136349643374616))) (node (node (lf 900812294115631238) (lf 8560118009301034123400) (lf 114363102478534) (lf 136905573990584)) (node (lf 7600842271574581174406) (lf 132504104607917) (lf 16443416725) (lf 3162419)) (node (lf 118209782161559) (lf 66524279021593) (lf 1728667) (lf 3359091)) (node (lf 10671571086) (lf 12027736550504451858438) (lf 132506789404841) (lf 123155906297886))) (node (node (lf 11476885643) (lf 11611234445) (lf 53331750363153) (lf 1056865)) (node (lf 7674638247921714299016) (lf 1482805) (lf 118761685827734) (lf 3178821)) (node (lf 84628054252200188107210772) (lf 9150418326558640242840) (lf 14832738461) (lf 3441021)) (node (lf 35736342732817) (lf 7047028807) (lf 7584194605) (lf 126456051843126))) (node (node (lf 1171471) (lf 97318524510375) (lf 132506252353737) (lf 3416479)) (node (lf 12013756563) (lf 9002857885867424759956) (lf 66526963769369) (lf 3359063)) (node (lf 17044376608779) (lf 4362592287) (lf 123709890961617) (lf 117657408552976)) (node (lf 56628540203047) (lf 5302214667) (lf 132506990739664) (lf 117661569302606))))) (node (node (node (node (node (lf 1204363) (lf 123159664394326) (lf 1204363) (lf 1204363)) (lf 127005338443943) (lf 5436448843) (lf 7852548179)) (node (lf 43432789811215) (lf 96218677297294) (lf 8265082710607389065360) (lf 3383707)) (node (lf 117108257235091) (lf 30239992635415) (lf 119311441764505) (lf 3244381)) (node (lf 10537361555) (lf 35738356260921) (lf 123709823844560) (lf 85772107743256))) (node (node (lf 13356032135) (lf 7046832169) (lf 44535523139655) (lf 66528306077753)) (node (lf 96217938911371) (lf 91882494649641645356941328) (lf 7852433491) (lf 3178789)) (node (lf 30238650327047) (lf 35737953558569) (lf 9150593986187843240088) (lf 3359083)) (node (lf 990895282651873420) (lf 1745097) (lf 62129454243913) (lf 117658213859356))) (node (node (lf 5033287691) (lf 96218878664843) (lf 1712209) (lf 7315628093)) (node (lf 82209907429036952849072140) (lf 132504104607889) (lf 12617996333166656897094) (lf 3408183)) (node (lf 118208171532423) (lf 106115288719529) (lf 53332555767837) (lf 3375481)) (node (lf 35736342749213) (lf 118210990497927) (lf 136905372803241) (lf 1425454))) (node (node (lf 24740957921293) (lf 12684992653) (lf 132505178595533) (lf 8657969249)) (node (lf 1812111379) (lf 4094074901) (lf 53332287348809) (lf 3211591)) (node (lf 101715094462601) (lf 4362575901) (lf 6510338079) (lf 3473791)) (node (lf 53330676293657) (lf 14564270279) (lf 132507057627309) (lf 1753174)))) (node (node (node (node (lf 2617368583) (lf 126458870415456) (lf 2617368583) (lf 2617368583)) (lf 127005875364007) (lf 7315628109) (lf 203417436438578)) (node (lf 25840603750407) (lf 35737416622121) (lf 8855446076609772716176) (lf 3490065)) (node (lf 117110136348821) (lf 101717107957927) (lf 136903762043081) (lf 3440993)) (node (lf 711654513434574986) (lf 96718788228421268288241712) (lf 1612345848116297798) (lf 1245208))) (node (node (lf 40133852274697) (lf 15637749927) (lf 12322848423588720623686) (lf 13872528070710125199416)) (node (lf 113810124955783) (lf 106114751783081) (lf 16443416787) (lf 3326245)) (node (lf 100615582834835) (lf 66524279136297) (lf 14832787659) (lf 3375473)) (node (lf 17044242358287) (lf 47834058006599) (lf 66528037642313) (lf 136349911810076))) (node (node (lf 9597722763) (lf 3288703019) (lf 62128917192783) (lf 1711438234393477180)) (node (lf 97316511015049) (lf 1466419) (lf 119311441748167) (lf 3350935)) (node (lf 7895918115861830975622) (lf 136901614297257) (lf 6241820701) (lf 3473785)) (node (lf 53328528793625) (lf 127008023044231) (lf 1117024664621220008) (lf 123156980039726))) (node (node (lf 95118293049483) (lf 26941189349415) (lf 114912858284177) (lf 3187075)) (node (lf 5570453523) (lf 16443154611) (lf 48934106505241) (lf 3457359)) (node (lf 972861642219094152) (lf 106115557073053) (lf 1843297) (lf 85771570872336)) (node (lf 1482921) (lf 15638077641) (lf 62129454063665) (lf 2031736)))) (node (node (node (node (lf 9597689991) (lf 136354877866086) (lf 9597689991) (lf 9597689991)) (lf 1035923583082487942) (lf 13758980237) (lf 8121131093)) (node (lf 87420906365067) (lf 62125695688721) (lf 1522263958689046546) (lf 3522841)) (node (lf 17044108140563) (lf 828762948696850582) (lf 123709622493337) (lf 3539297)) (node (lf 33537050976269) (lf 106115557171377) (lf 128108608413863) (lf 123155503644696))) (node (node (lf 92919001391241) (lf 12416524425) (lf 114912858300615) (lf 136904835801273)) (node (lf 7600770206283894702214) (lf 132504104607919) (lf 14564368533) (lf 3522863)) (node (lf 118208171548823) (lf 66524279119897) (lf 14832722075) (lf 3482023)) (node (lf 86441664369572064459407374) (lf 56630151012359) (lf 13282196226605859799080) (lf 105563719991326))) (node (node (lf 10403045515) (lf 7315365933) (lf 53331750395921) (lf 210015311609918)) (node (lf 114910844559497) (lf 100617462112403) (lf 118761685926086) (lf 3506497)) (node (lf 31337759301641) (lf 106115288604825) (lf 15101305037) (lf 3375485)) (node (lf 18143888220177) (lf 1646665) (lf 199018181902378) (lf 113261912113206))) (node (node (lf 112711552966797) (lf 11142112670088899674126) (lf 132506252353741) (lf 3293443)) (node (lf 10403111059) (lf 12685058197) (lf 66526426865689) (lf 3162451)) (node (lf 972878684850651272) (lf 103915929829532) (lf 106390194929471084095537184) (lf 1179664)) (node (lf 56628003282983) (lf 15638012041) (lf 13577380161131920359472) (lf 126456722931776)))) (node (node (node (lf 11208351879) (lf 3825541159) (lf 15906611405) (lf 16645005492)) (node (lf 113809185431687) (lf 35737416572945) (lf 117661972979858) (lf 3440927)) (node (lf 47832447000599) (lf 100617260679318) (lf 136904298930329) (lf 3178857)) (node (lf 121508719730837) (lf 12953551024) (lf 127558852591782) (lf 86871887822876))) (node (node (lf 900812294652502150) (lf 1400875) (lf 936862535504150670) (lf 136904768684216)) (node (lf 7600842271574514024582) (lf 132503030833297) (lf 9003002018649834406036) (lf 3277107)) (node (lf 100615985488019) (lf 94300641405253634983526424) (lf 1663131) (lf 3391859)) (node (lf 10671538318) (lf 118211393167559) (lf 136904835915977) (lf 126454441230366))) (node (node (lf 13624369291) (lf 15906218155) (lf 62127843385361) (lf 1056833)) (node (lf 936845489248256140) (lf 3825639475) (lf 118211594469526) (lf 3195205)) (node (lf 84628054252200188107210760) (lf 9150449853405299277976) (lf 123709890928797) (lf 3359103)) (node (lf 53328528777233) (lf 5973352521) (lf 893005) (lf 131953610063926))) (node (node (lf 17043571204107) (lf 97318524477583) (lf 123709085524113) (lf 3449251)) (node (lf 14161240211) (lf 1499191) (lf 66526426767385) (lf 3424599)) (node (lf 1270030489893355530) (lf 4228309039) (lf 123709823844560) (lf 123154966773776)) (node (lf 56628003266567) (lf 13893214411) (lf 132506990739632) (lf 123159127523406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f3e3bf82970f9d 0x1f2614b82a30f91 0x1f243b982950ef1 0x113c2b2842e8ee7) (w 0x206e1f683aa8f93 0x207622283e50881 0x1c6240fc08504ed 0x1d8434e48218ec2)) (q (w 0x203c2d288128d3b 0x209627e87989047 0x1e6a413c7610da1 0x20a640c881109fa) (w 0x20ae05284690881 0x203a36cc6850db1 0x1d2a40bc817104a 0x1b4e36988258e9a))) (q (q (w 0x1cce3a5874d0e65 0xa8c1ca482d8bee 0x20c628883aa905f 0x20ce3a5874d0e1d) (w 0x20de31888358af6 0x20e60ea85670af5 0x1c2a41dc5a50c59 0x20fe0da883d8d3a)) (q (w 0x1a1e343875f0cad 0x1c2a420c7610e8d 0x1d843af48438ec2 0x211e32b870b108b) (w 0x20843a348498af6 0x212e2d2883b0b1e 0x213640a84610f01 0x213e3e084610ee1)))) (q (q (q (w 0x165438ec6810e39 0x2116422874690a3 0x210436248538cae 0x210611785ce8d8b) (w 0x206a42ac01d0885 0x216622188578822 0x1d7c42dc7610e5d 0x11a423783aa90bb)) (q (w 0x11be34286a488d3 0x9d2347c7150d1d 0x20b441d485f83fa 0x20b62d282a308c2) (w 0x195a430c2950729 0x1a143b548638ed2 0x1a82352c6a50cae 0x110a432c6b50e6e))) (q (q (w 0x4cc0df4867875a 0x11840f2857a90d3 0x21b609d84dc90d7 0x1112437c3790fa5) (w 0x7443bf485990b2 0xdec3e3487183aa 0x1fbc274884890e7 0x17da43ac7e70fd2)) (q (w 0xe542bd88778c56 0x21e6368870b0e5e 0x1af243dc4730885 0x5240e046bd8ea6) (w 0xfa42cb85cc90fb 0x180c20d85fe90ff 0xa442d885f29103 0xf941f684dc9107))))) (q (q (q (q (w 0x9c1e28216910b 0x1c6642d8718910f 0xe040e7811b0369 0x222e2dc85fe9113) (w 0x1b82446c4ab10ad 0x154c1d187070e8a 0x1b86107859a8aa7 0x7ca383c5130c7d)) (q (w 0x1d6c386488f86a6 0x11c42c248918eb2 0x225609b81ba9127 0x6f244bc137037d) (w 0x29c00448998166 0x5b23e2c7c51137 0x1c54389489d869a 0x1bbe39b86ee913f))) (q (q (w 0x1612450c2c30741 0x1c5437848a388fa 0x1b2633f86c88de3 0x22960c381890011) (w 0x604453c1830011 0x22ae13083769153 0x1b92456c39d0742 0x22be35783a30cf6)) (q (w 0x10f2458c46b0755 0x155c45848b38792 0x1d963b28656916b 0x20c2447c357111d) (w 0x83c14048318a0e 0x22e634086b4916f 0xeaa45dc3210615 0x15ac3fe48bd88ca)))) (q (q (q (w 0x15a43dd48bf8f72 0x2245fc8bf0ada 0x230e0c588c1831a 0x1bfa462c6d30c61) (w 0x1d8437e46ff8e9a 0x1ad439b87668dfb 0x231e13c86b58cae 0x23261a4813502d9)) (q (w 0x9e4342c6850d6d 0x232e12382828d6f 0xc7a466c2a9073d 0x13a43f048cf841e) (w 0x1c2a468c7db0fb2 0x1d6c3ac48d38dfa 0x1a0e34186a291ab 0x702351c5130c79))) (q (q (w 0x15541d548d78166 0x236e05481bc91b3 0xe8a46ec2a903e5 0x19ec35748df8dba) (w 0x1cfc307467b83d6 0x29c0de46af8cfa 0x238e09681ba91c3 0x1f9a46ec2af11b9)) (q (w 0x136a472c7e90ac6 0x2a400448e7893a 0x23ae05381c091d3 0x6ea476c2b70735) (w 0x23c609f88ef8316 0x1baa479c18b0011 0x10cc38588f58ec2 0x197c32c87fa91ef)))))) (q (q (q (q (q (w 0x23ee1e4844291f3 0x23f632e86591025 0x23fe33086671025 0x18fc17c823503e5) (w 0xe7a480c2610c7a 0x147c4804903857a 0x24061a4839d0742 0xbdc25d819f0225)) (q (w 0x1ec42b587cc920b 0x10f402d80b4920f 0x104c1d549098886 0xc62485c583087a) (w 0x1194485490d85d6 0x16040788904921f 0x1ed2488c17702ea 0x24563e389138706))) (q (q (w 0x2436107890d11b9 0xbdc07981990225 0x232448881bb096e 0x23261a4839d026a) (w 0x1ec63e5856d0f61 0x184488c20f050d 0x2ac221844107aa 0xe4c413875e922f)) (q (w 0x24661b388278cae 0xab4300825f0501 0x16942c9491b88e2 0x1f0c2b688048b27) (w 0x1f0c2b5880c923b 0x12ec0cd8112923f 0xbb4089419b81e6 0x24862ae81a285db)))) (q (q (q (w 0xe0c13c88650369 0x126e24d84da90cb 0x18042ff83ef0b99 0x249617782d89247) (w 0x6d23b4c7150ed1 0x198c40c49278d4a 0x180a47fc8ff1022 0x123a494c3ed07e6)) (q (w 0x110c22283ed0822 0x1a0634087349257 0x16ec1fc47358bee 0xea4247492d88da) (w 0x1d84393492f874e 0x2302498c7470e4f 0x6f4499c133025a 0xf342214935837e))) (q (q (w 0x7b40f8835c926f 0x1d063a687409273 0x17fa39ec7610e79 0x106c2f547618bb2) (w 0x8e449dc6030bfe 0x24fe24c84d8927b 0x1d644a0c6150c99 0x8c4164467d8cfa)) (q (w 0x250e05780088593 0x1b1a4a2c73d0e5d 0xfe2363c73f0eb6 0xbc41bb49478472) (w 0x252e3a386329293 0x1d2c326867f0eb9 0x1d2e22384428cff 0x19b24a6c8d50e91))))) (q (q (q (q (w 0x4353894f8ea6 0x904121895183d6 0x1ed4051877692a7 0x13f431849558fca) (w 0x256630a87c292af 0x1d1a39fc75b0e7d 0xf24adc60d0e7a 0xfec2e9495d87ea)) (q (w 0x2586167831692bf 0x19b6337866d0001 0x6f2337c3e507a9 0x23543984963830a) (w 0x259601284428e63 0x18ca4b3c6150c1d 0x1102362c30b0d8a 0x100c337c4450cde))) (q (q (w 0x25ae12c824a92d3 0x25b6194832b0f39 0xb0c4b7c3770735 0x11124b8c1ed03de) (w 0x11b41d5497387fe 0x255e198895692eb 0x6fa4bbc1fd0b29 0x15343244979815e)) (q (w 0x25f6195839492f7 0x25fe23082970bed 0x1caa375c85b0dd5 0x984141472b8e6e) (w 0x8ac141485b84b6 0x1ca63ad87289303 0x22d237bc7530ded 0x16042c288b58aaa)))) (q (q (q (w 0x2616238857e9307 0x21a249ac9431269 0x168c3194869815e 0xfd407149878c06) (w 0x1954328882e9313 0x1f441498782905f 0x262e13682950fa3 0x193a3e8c7730fa1)) (q (w 0xcc43fd498d8bb6 0x2bc01181c0931f 0x264e09f81ba9323 0x224cac3ff0755) (w 0xf9c1e949978806 0x266e26f84db1333 0x5244cec8c30375 0x268629e81c0933f))) (q (q (w 0x1c6a4d1c5db0be9 0xf24222471b8e9a 0x269e1df83aa934b 0x160a4d4c5570755) (w 0x9c26f49ab8aae 0x12cc1d549ad8046 0x26c61df843c935f 0xb324d9c18b0381)) (q (w 0x223426e49b583e2 0x180411a85cc911b 0x14241d549b78bfa 0xf2c26f49b98a06) (w 0x26f628d83aa9377 0x18824dfc5571371 0x270631c863f05ea 0x136a4e1c5551351))))))) (q (q (q (q (q (q (w 0x13c431849c58a62 0x6340de49c78c2a 0x272e4dc85809393 0x172a4e6c5a30c7d) (w 0x273e31c863d0472 0x22f24e8c0251185 0x28c21f48bd88d6 0x2cc22249d388e6)) (q (w 0x275e238843c93ab 0xc7c18d822d042d 0x276e14483a093b3 0x27761d082f1073d) (w 0x37c160803f01b5 0x253c36e49df812e 0xe7236ec3a30002 0xdbc0d0494f85d6))) (q (q (w 0x12b42c049e180de 0x11f41d549e389b6 0x279e04b81bc93cb 0x27a62c284190b01) (w 0x7aa4f5c0f7037d 0x9841ce48af915e 0xfb42c049ed8742 0x12ac24f49ef8b06)) (q (w 0x1df42b4877a93e3 0x1f2c2b487cc93e7 0x202c2b488028f97 0x27d61f383d08f9b) (w 0x1ce24fbc4610af5 0x20c443647398e2a 0x18e411c863c90db 0x106421080dc93f3)))) (q (q (q (w 0x15ac08e81b093f7 0x27fe16b831a93fb 0x18c2500c4790b05 0x1854422c657108a) (w 0x281642385769407 0xb6016833d02bd 0x281e1f783e50b3d 0xe42504c50b09b5)) (q (w 0x17aa462c665118a 0x176c2e94a0b883e 0x6c1f5803e941b 0x28462dc8602941f) (w 0x234e26588d30af5 0x284e28e85170755 0x27924dec5151379 0x99450549e588ee))) (q (q (w 0x7ca50ac6030bfa 0x8441038009048e 0x17fc2f383aa942f 0x20f42bd4a199252) (w 0x13f441a8632907b 0x7143c348358b4a 0x5c01f4a1b8eda 0x137a50ec0e301be)) (q (w 0x26041434a1f8792 0x110c00f89089303 0x8de11b803c9443 0x6c2389c7390e25) (w 0x113c2f84739907a 0x288e225857a907b 0xe82512c4fd0aed 0x8ac10b4a278582))))) (q (q (q (q (w 0x195c3b487009453 0x1d8c32b47698996 0x28b62a68a049457 0x195c3ac875b0ec5) (w 0xe8a3adc6490eb3 0xc40b646e58dca 0x28be3ab864a8ec7 0x1d7e3af88430ae9)) (q (w 0x1c662f887190b1d 0x1da2380c7150e01 0x1b2a3b4c12b0702 0xc243b586cb8db6) (w 0x111c2f848438cae 0x135c01284da9463 0x1104010843c9467 0x28de19083a0946b))) (q (q (w 0x28e651983d309ad 0xf5251dc4e109ad 0x15fa51ec43d146a 0x214c41d4a3f8a16) (w 0xc6c01182169483 0x4ac0d84a438632 0x217642e8656948b 0xc6a523c5a50b1d)) (q (w 0x8b431f4a4981f6 0x166a525c5c10b36 0x293e2e08a4d8416 0x29462f887310c91) (w 0x16642cd802707a1 0x29561e685a094a7 0x21062cc88410b41 0x110a52bc5b90c71)))) (q (q (q (w 0xfec51e4a59803e 0x297611785ca94b7 0x18b2371c6e30745 0x8842db4a5f9066) (w 0x195a110c58f0b2a 0x274004475f8ebe 0x23de47b857a94c3 0x1612531c12b0611)) (q (w 0x1f22532c5830966 0x168c31647c98766 0x29a61e484d694cf 0x1642535c5b90bf9) (w 0x21c0d94a6d83ea 0x29c61a5863c94df 0x1f42176c0f505d9 0x2a44a147d1870a))) (q (q (w 0x20ee330883a9287 0x1f4a41cc66b1071 0x159c4444a738692 0x24b61e0892c9113) (w 0x21aa4abc66312ad 0x1984441486b8cce 0x212e330884a9107 0x29124fbc66713ed)) (q (w 0x19944164a458702 0xe5e1cb890c905b 0x1ce2469c56311a5 0xe9448747398ace) (w 0x243e32f8918921b 0x21e241ac6631069 0x19dc00048798cca 0x19e633c80008cef)))))) (q (q (q (q (q (w 0x2338c6710001 0x19d400046738ce6 0x19d635381ea8003 0x7aa353c6a903d5) (w 0x1ab40f546a98d56 0xe8e36f83a283d7 0x195a355c76b0cad 0x1d3434946578ece)) (q (w 0x1a3639b868c8d27 0x1a4234ac7150d29 0x1b6c34b46918db6 0x1ab63a986b08d2f) (w 0x19c2358c7530d65 0x1d5435346718eaa 0xe8e3aa83a28d4f 0x1bd2339c7450ce5))) (q (q (w 0x1cb400046b38e5a 0x1aa639686a88003 0x1b8a33bc7090ced 0x1b3c34d46db8e12) (w 0x1b0e36786c28d37 0x19e2366c6cf0d99 0x8bc43f46798d9e 0x1b7e2b58a448d9f)) (q (w 0x1da2371c003122d 0x239443a46f58ad6 0x13b427286da8e13 0x7b42e686028e2b) (w 0x26dc396c5eb04ca 0x192c1c4862e8e6f 0x1a0446a87470be6 0xe2632b8a2b0d0e)))) (q (q (q (w 0x22ba3a2c5430b05 0x16b445743df87be 0x3ec4ec474d8b56 0x1a1c3684753800a) (w 0x1d9e42e85f48eab 0x17aa3b4c3ff1479 0x1dae2fe860304ca 0xe7a43ac3650cf5)) (q (w 0x1d541ca487f86de 0x3c417b81108eab 0x245e0dd81a3034e 0x192a48cc5611401) (w 0x18ca522c5f50e62 0x7ca369c3950da6 0xd5c1a98a75857a 0x1d9a53bc39d073e))) (q (q (w 0x8ac18c47678bb6 0x29ee1ff844094f3 0x6c253ec3cf09bd 0xe7a53fc8630d06) (w 0x10ca540c28906c2 0xe721dbc083076e 0xd640f94a838642 0x45426e4a8586aa)) (q (w 0x2a2600f8008950f 0x182a33fc67f0c61 0x1b6c3914a8b8c26 0x1a9c39085b2951b) (w 0x2a3e02d80088d4f 0x2832548c09d037d 0x18542c4883b1262 0x2a4e24c8a389263))))) (q (q (q (q (w 0x2a56265807d10cd 0x6fa54bc6a514dd 0xdb40f94a99828a 0xe7415e82c31537) (w 0x178c4574a9d8742 0x9841654a9f8bca 0x17c2550c3a1073a 0x176c2f84aa390ba)) (q (w 0x2a9e08e8926954b 0x1602554c5b914a5 0xd2c31f4aab8a2a 0x1d4e0808752955b) (w 0x6ac0d380f30221 0x2abe01084de81e7 0x1d7a558c0910db9 0x8a42d9475f889e))) (q (q (w 0x2ad60f383909567 0x166255bc5db0c91 0xe7a55cc3c50b76 0xf142cc4abb858e) (w 0xfa41f285fc957b 0x2b061638602957f 0x10ba561c13d09b9 0x19e2562c40b0812)) (q (w 0x10cc2178047001a 0x11e20a8404801b 0x10be3168ab30c61 0x2ace2fa82530c95) (w 0x183430580ef092d 0x2b2616383a0958f 0x29f220bc41701b5 0x12740044a7d8296)))) (q (q (q (w 0x2b361d684dc9597 0x2b3e20784090ba5 0x15da568c67b0e49 0x2ada569c64d1122) (w 0xfa42cd4ab78c2a 0xf3c26e4ad58b42 0x2b661e383aa95af 0xc6a56dc6d10729)) (q (w 0x27942c14add81fa 0x1daa570c3a915bf 0x17643024ae387e6 0x2b9e2f185f095cb) (w 0x2ba656f85030b01 0x2bae1d285bb0ed5 0x2bb62ae855b0755 0x2b5a577c6130c75))) (q (q (w 0xfa44e04af1828e 0x2bd6423857895e7 0xe6a546ca8d0b69 0x22443274af78696) (w 0x166401382149123 0xba416c4af98b36 0x84c57dc31f063a 0x143c26e4afd828a)) (q (w 0x48c2664aff878a 0x17141d54123892a 0x143c28283aa9603 0x2c162df85989607) (w 0x2b5a55ec5bf1579 0x138c2ba4b078296 0xf9c5294b098a8a 0x14641d54b0b8b32)))))))) (q (q (q (q (q (q (q (w 0xd6c1d045218a42 0x2c3e25c89c0961b 0x206a588c5b914ae 0x270240dc4b30832) (w 0x2702589c3a70b8a 0xd6c31f4b158b7e 0x3240ac81b4962f 0xe9c1f789c082b3)) (q (w 0x19d435882449633 0x1d943a0860a848b 0x2c6e2d185988d63 0x18fa58ec2f90c41) (w 0xdc0ba4b1f869e 0x172c0f78620806f 0x292e5258af89643 0x18f2591c3ed15d5))) (q (q (w 0x113c5524b2586a2 0x2ca603980d8964f 0x1662595c0a30379 0xf9c51e4b2d8792) (w 0x186c31e4a3d887a 0xf2c42a84dc965f 0x171c2dc821690ab 0x18fc1a88a4a9663)) (q (w 0x11840ef85789497 0x215454784429667 0x1906309864090ab 0x1102547c7130be9) (w 0x20cc2bb4b3580b2 0x2cde1d186e69067 0x2ce614d82a10cf5 0x16b62d681f90b21)))) (q (q (q (w 0x85259dc12b0369 0xd2c1ce4b3d803e 0x104e20989ae967f 0x25d25a0c4150bf9) (w 0x17143b5497588ce 0x26c25a1c3ab08da 0x105439649b188da 0x2d16134839e8e5b)) (q (w 0x26da5a0cb410ed5 0x13a42bd472d8e5a 0x163c2d1876a968f 0x110c22083ad07fe) (w 0x137c21d85409693 0x2d2e067803c8877 0x287a5a6c21314a9 0x210207fc0ff01ee))) (q (q (w 0x15ea5a7c59907e6 0xf045824a5f94be 0x2d462238848960b 0x15ec31985ef0729) (w 0x1a1c44f88250da2 0x17da2f7c8630eca 0x18ce23089f70e26 0xdbc0f983571539)) (q (w 0x6e253bca7706da 0xd5c1ce4a9d8302 0x231630a88c496a7 0xf9c5aac5350879) (w 0x2d6624f854096af 0xeaa5aac3c116a9 0x107c2fe4b5b8972 0x16e42cc4b5d8756))))) (q (q (q (q (w 0x26ae4d589bc96bf 0x18fa5b0c4651379 0x25c4e44b6386b2 0x1534448857696cb) (w 0x15dc33e870c9123 0x2d9e25a86208cfb 0x2a3c4fb4b698c76 0xbe431d4a8f88c2)) (q (w 0x2b4e2a68ad296d7 0x22ba5b6c6531489 0x4d40df48af86d6 0x194c30a867e96df) (w 0x2dc605181be8cff 0x186630c8617153d 0x1c3446a8653156d 0x8c07d800896e7))) (q (q (w 0x2dde1e584dc96eb 0x1f825bcc50d09b9 0x1740044b7b8676 0x1374255885896fb) (w 0x2a7a5bfc9bb0796 0x28122d8c5af0b62 0xd8c1c84b8189fa 0xb943264b83866a)) (q (w 0xeaa326c3630722 0x7aa5c2c5610abe 0x299a5c3c28b051e 0xae41414a678c2a) (w 0x62c09681c09713 0x2e3605584449717 0x2e3e4c08219050d 0x26a25c8c027050d)))) (q (q (q (w 0x25ac14349a98966 0x2cc2214b93850a 0x2e5e37e894a972b 0x14aa5ccc9ef0a51) (w 0x160a293c527074e 0xd5c1d0452b88e6 0xe725cec2c11737 0x21fa5cfc36d06a6)) (q (w 0xdb41ce4ba18576 0xdf433588629747 0x2e9e1b78a9a974b 0x1b4e14a85a50da5) (w 0x1e25d4c22f0431 0x2eae0d181a504ce 0xeaa5d6c35703e5 0x77c3cf4baf8782))) (q (q (w 0xf2c04f843e9763 0x2ed60fa82789767 0x111440d80570a81 0x18e25dbc403087a) (w 0x2c844e74b0f961e 0x2c40044b219382 0x1a145da4bb98156 0x182c363830a976b)) (q (w 0x18e431f86130642 0x2eee1e485a08d8f 0x16842d181f50d89 0x159c3f446c58b32) (w 0xab44914bbd8f6a 0x17ec1414bbf83da 0x2f0e34282769783 0x24477c14111dd)))))) (q (q (q (q (q (w 0x26ce0a089b2978b 0x27525e3c0f90011 0x2f265c980270a7e 0x2f2e143805d1725) (w 0x2302446c88d0885 0x2f360df81bd028e 0x12744cd49b39366 0x2f461288950979f)) (q (w 0x2e4a202c4050a81 0x83c18e4bd3841a 0x62c5e4800897ab 0x168411782149793) (w 0x12ac26e42158b32 0x20ba5ebc3cb1376 0x230c0de482f83c6 0x2bc54c4bd98872))) (q (q (w 0x2f6e05789369533 0xc7c18e834105b1 0x5060a081ba97bb 0x8525efc3c50755) (w 0x23bc4a14be18792 0x15943f28bbd11ca 0x23944778bcd0fd2 0xb6418d48e5977a)) (q (w 0x2bec10b81ef045a 0x7fc0fb89509287 0x7fe2c4860a83ef 0x2c825dec2970eed) (w 0x2cdc1dd4bcd877e 0x2f8e20c848e966f 0x287a13ac68504e9 0x22361e489a5111a)))) (q (q (q (w 0x2f9625584cf10b1 0x2f9e1f983e909b9 0x137c26d80211331 0x2fa600f8afa9333) (w 0x13845664beb9286 0x7c01085a0959b 0x2fbe30a862e97db 0x2fc60a2813f0011)) (q (w 0x546001800702a1 0xc7418c8145178d 0x25364a6864a97e7 0x110a5fac1fd101d) (w 0x11b6236876b07d2 0x25ba3b5c5b90b35 0x85c0f781ed0456 0x25be18d8319028a))) (q (q (w 0x16042c2855f1179 0x2fe645e858497ef 0x16045fdcb610b05 0xfa41ea4bfd91ca) (w 0x300617582d897ff 0x6f2601c3e707a9 0x19c4a84c058306 0x1624306406580ca)) (q (w 0x224049877080cf 0x1ee4042877a980f 0x142c45f4c07980e 0xecc2194c0991ca) (w 0x303622985f69817 0x1f6a607c093124d 0x4ac2644bf597ea 0x1edc0e987789823))))) (q (q (q (q (w 0x196c2f84c138fea 0x305e2278430982b 0x1fba41ec6671079 0x1f4c3f187e91202) (w 0x4cc44d4c198f1e 0x6fa44dc1bb037a 0x30760998c1b815a 0x238a60fc89b1182)) (q (w 0xdfc3e34c218316 0x1d0a539ca731847 0x15c5444743913e 0x1f4a544c2830502) (w 0x238c3da4c258702 0x30943da889b184a 0x309460f87b49137 0x226c0c5834914e6))) (q (q (w 0xd2461287b514e6 0x29ce61287b49137 0x18ba4adc95b0c5d 0x1694613c653129a) (w 0xdf43f14c298bb6 0x30b644d8c2b8f6a 0x1362617c0ad0011 0x29c6174c31893a)) (q (w 0x226e44d87e29867 0xf42419c8330c61 0x3f44c943d195aa 0x8b41404c35863e) (w 0xf442d04c378462 0x30e601a816e87a3 0x70261dc1bb1859 0x1f140de4c3d815a)))) (q (q (q (w 0x30ec09a8133025a 0x226c1bc837b185a 0x30ee437889a8f8b 0x30fe22884611005) (w 0x230c61d820d050d 0x1f12620cc2d0f8a 0x29c0048c2d0316 0x31066168c41015a)) (q (w 0x21ca4ccca7d1331 0x2bea53ec89b1882 0x144398c41841a 0x30b444d8c3b026a) (w 0x1f1402e88f29137 0x1f1644d8a7d185a 0x226e3c781db0f41 0x29f63d784fd0f0d))) (q (q (w 0x1732616c8730fc5 0x114447b4c3b97ce 0xb6247bc6550ca6 0x127450f4c438202) (w 0x20d62308834988b 0xc7a57ec00515f9 0x30b41af820d05d2 0x2b4142435f8f8a)) (q (w 0xd1c118822d185a 0x20d60f28834988f 0x2f72624c36f03e5 0x267c623835f000a) (w 0x26844d6435f8292 0x267c0a4835f003e 0xd2c6208c2c86bf 0x5244cf800506be))))))) (q (q (q (q (q (q (w 0x2f7643787e286bf 0x2b4623c22d0431 0x30ca625c2830502 0x6040a04c4d91de) (w 0x26ce62689b28283 0xd7e1af87d31846 0x15842c1841d0355 0x30f60a38c3c9847)) (q (w 0x20ca530c09714c1 0x1f72419c6550ca6 0xecc47b4c4d8b12 0x313e1ac83a091ef) (w 0x31462a184e10b01 0x314e23c847f0755 0x315600e80230509 0x18ec31e83f314b9))) (q (q (w 0xe9c52e863e98af 0x316662b8621096a 0x88c171840b07bd 0x192c32485f104a6) (w 0x12321efc65b0be6 0x121a245c48b074a 0x113c2bc448d8752 0xa1402c824a98b7)) (q (w 0x8b40f68c3718bb 0x16942f94c378462 0xe9c4f28aea98bf 0x318e4f2857e98c3) (w 0x2f1a632c4810755 0xc6418e80ab0162 0x176c5514c67850a 0xfcc2e74aa38cb6)))) (q (q (q (w 0x166a634c6370472 0x2942204c6b8b82 0x18fc3e14c6d88e6 0xdd2637c4e109d2) (w 0x1fd21b9c37303e2 0xc621bac65d0cbe 0x214432b4c718696 0x13c43c748518b12)) (q (w 0xbe41bb4c738fde 0x31de1f785ce98eb 0x1e5a63cc53109ad 0x204a63dc4e909e2) (w 0x31ee63d879d09d6 0x31f640384fd0f29 0xe8263fc4fd0f11 0x320e1578c81868e))) (q (q (w 0x2d6a61ac13f1869 0x16144f4858107de 0x310e1778c4296b7 0x2f061f78bc10b95) (w 0x32161d383a90911 0x31ee63d8c7d1019 0x31f63c984eb0ff9 0x17c2643c2ef0631)) (q (w 0x10042a04c898e5e 0xfa451c4c8b8aae 0x29c5654c8d89ae 0x52443e8c3d09b6) (w 0x323e02c82809597 0xc7418c80f905b1 0x324e1f8803c9923 0xa1264ac13d0f75))))) (q (q (q (q (w 0x284c4514c8f991e 0x120c6034c97874a 0x8bc1424c9988e2 0x2f042214c9b846a) (w 0xe942364bc197fe 0x32762e3893a88db 0x31ea469c3b311a5 0x2a3264fc4e10c7e)) (q (w 0x7a43de4a8d875e 0x29d2438c8710ee2 0xb040f94ca18586 0x140c45e4ca38576) (w 0x26e42c24ca58b06 0x279462982ca994f 0x15a44df87d89953 0x21c46094cab91ca))) (q (q (w 0x268e32d89a290e3 0x2632609c6591281 0x15ac6084cad8cb6 0x32be0998a909823) (w 0x29ba658cc3314e5 0x158c5844a6f8ada 0x48e2b581229613 0x2cea5c1c6591705)) (q (w 0x159c5d24b3b8ad6 0x2e963338c5a8acf 0x243255ac66b1569 0x199c593490d8752) (w 0x266600e8998964f 0x2a3262dc1ed1939 0x19845204a8d8766 0x277e00189de9483)))) (q (q (q (w 0x2942501c6591405 0xe943b44a518cb6 0x1d7e333875e8ed3 0x1932547c667151d) (w 0x198c52f464d8cbe 0x1b4e1bd86d294bf 0xe22384c8ff0e11 0xc05e43898cb2)) (q (w 0x197458440bb8176 0x23fe1c08b3a817b 0x2e92584c565182d 0x198455b4b3b8aca) (w 0x1d7e2b2875e956f 0x2f02369c6690da5 0x2242194ba59302 0x2f062b183b308a2))) (q (q (w 0x25633986890129 0x63a344c01d155d 0xe720c7c003000a 0x1642557c35516d6) (w 0x1844b54c178b12 0x165c5d4496b850e 0x194c4484c9d804e 0x296c2e948918caa)) (q (w 0x1dbc22887a494b7 0x323c12f824a9967 0xd041cd4cb58502 0x32e65ff843c996f) (w 0xd1c65dc34103e5 0x32fe4de8a70997b 0x1612660c3a50bd5 0x4fc4ff4cc3937a)))))) (q (q (q (q (q (w 0xb640028216998b 0x33261758cc79922 0xe7a665c34b0741 0x22dc5df4ccd84b6) (w 0xc5a45bc26904b6 0x2efe002801d1802 0x173262ecc5d0501 0x194c5694cc19982)) (q (w 0x6044c94ad38caa 0x33461078c56999f 0xc7418c80f91801 0x33560f78c9099a7) (w 0x1e8a66bccd10639 0x1745444cd983b6 0x166c56a85ce9513 0x336e17583988b9f))) (q (q (w 0xecc2d28b970995 0x234a5cbc6550ca6 0x7ca469c44f0ca6 0x2b744c94cdd998a) (w 0x29c6024cdf827e 0x3386461887c980b 0xea425684890afd 0x50c5e74ce3874e)) (q (w 0x339609a81ba979f 0x305a673c20b1921 0x20c0644ce983ea 0x2b4656885b48107) (w 0x7bc675c22b1921 0x1444ef4ced8596 0x33c62dc863a99df 0x33ce5f9820d0011)))) (q (q (q (w 0x33d63bf84530ffd 0xc6267bc0a1037d 0xbbc18d4cf985ae 0x2e9c1ce4cfb8c76) (w 0x33fe10785ce99fb 0x340611882a91975 0x2b72681c14515f5 0x293c1664add827e)) (q (w 0x341e09f81c09a0b 0x2f4a684c35f0635 0x2da685c003015a 0x34361428c8f003a) (w 0x1802687c36111d9 0xd2c45b4cb5996a 0xe841cf8c25197a 0xfa65ec7b5056e))) (q (q (w 0x2da45564d1187ee 0x344e09e831a96d3 0x20ca64acc950f11 0x245268ac4fd0a9a) (w 0x12bc3104cbd997a 0x18344a285f29a2f 0x251632985890b4a 0x291a68cc2510489)) (q (w 0x16943174d1b8b12 0x347e01384429a3b 0x5ee0be817b0cf1 0x1872690c1190cf1) (w 0x194c599461d896a 0x1cc44d14b338caa 0x1a044d14731995a 0x34965b985769a47))))) (q (q (q (q (w 0x268a693c0250639 0x194c4ad4d298e26 0x19543298a2492b7 0x7c00e831c944b) (w 0xfbc1f6863e9a57 0x34be14b87709a5b 0xc6a660ccc11275 0x83c18c4d318286)) (q (w 0x19643ac8c129a67 0x16242d285908eb3 0x34de1d987b89a6b 0x2d9e31d8b670c7d) (w 0x2a7c2d884ed0c59 0x5245ea4d398cb2 0x3ec42a843c9a77 0x1ada42ac4dd09ae))) (q (q (w 0x17cc3c6873b03fa 0x16942ed8993052e 0x1e2c3cd80090eda 0x100c03e80af0146) (w 0x110c5ca8a150a6e 0x195432c8799147a 0x15a43c9856b0f12 0x22d447245378f2a)) (q (w 0x1e2e5aa83aa8d6f 0x239435b85550aae 0x34f62c288e496ab 0xf9c1f985370f39) (w 0xeac5aa8d3d137a 0x14de47285570aaa 0x14dc1df89b910a9 0x23942ab85550756)))) (q (q (q (w 0x135a29bc8e5116a 0xf9429887951372 0x23942ab85550756 0x34f429b87930ad2) (w 0x1e5447285571372 0x14de29b87930ad2 0x215640081fd0fad 0x1f4a57cc5b915f1)) (q (w 0x46c3ca4b5586fe 0x198c57a4d3f8256 0x1e3c3318b809a83 0x1db25c0c8e50fd2) (w 0x1e26a1c1df03b6 0x1e60d581a500a2 0xa0a6a2c6631091 0x351e001801f0496))) (q (q (w 0x1e3c3da811d0fcd 0x1e3408e87d89a93 0x73c3bf47d99a7e 0x9d43554d3f8396) (w 0x352e23a860284eb 0x6ea6a6c12b0615 0xa541c94d4f803a 0x87c17281ea9aa3)) (q (w 0x2d8e2e08b629aa7 0x1ed26aac09310c9 0x2d6c31f4d5786fa 0x1fe25adc51f0c7a) (w 0x1efa4c5c98b0ee6 0x1d526acc799039a 0xad41cf47558656 0x35760508b889ab7))))))))) (q (q (q (q (q (q (q (q (w 0x357e32d84530ecd 0x1eea6b0c0850365 0x214c3174d63810a 0x35962a286da90a7) (w 0x192a55ac33b1569 0xd8c43a4d678c2a 0x35a630a883a90eb 0x2b9a6b5c6151481)) (q (w 0x9741254ae788aa 0x15242a286e484bb 0x35be43a864a9adb 0x3592511c4f91445) (w 0x4e418e4d658a92 0x359e2ed8d669ae3 0x173a52ac21114a9 0x19ea6b9c59b1936))) (q (q (w 0x192a6bac32f064a 0x238a313c5f30c4e 0x27c49b48e38302 0x35de05081bc926f) (w 0x175267cccf91921 0x2ac1414d798e56 0x1d0e3a1860c9af7 0x279a6bec20d0509)) (q (w 0x100c5ba4d7f8306 0x360637b8ac696eb 0x360e04d84030881 0x18f2448c1db1121) (w 0x81c6354d858a3e 0x222c12f893a98d7 0x1d862d187609b0f 0x314a6c4c4730b09)))) (q (q (q (w 0x16146c5c5810abe 0x30326c6c9191426 0x4b454e4d8f8546 0x15342288af4953b) (w 0xdbc5d64d918f4e 0x2eb65cf839f0742 0x23726c9c4650ed1 0x2bd25d6cbad173e)) (q (w 0x239440384610a9a 0xd545d148078cb6 0x365e62985849b2b 0x284a6ccc1270cd9) (w 0x98c0d04d9b88ca 0x5b400c895c9b3b 0x367e17882f702e2 0x15fa6d0c01f1751))) (q (q (w 0x1ab433a4da3917a 0x2aae5558ade8d5b 0x16042c1851718a5 0x20745f184409b4b) (w 0x18fc25a8a1897c7 0x16da6d3ccf11276 0x16de2c8859507ba 0x1804494841f0755)) (q (w 0x36a62aa89e4883f 0x36626d5c2c71a95 0x155c4de4d998242 0x36be2ac8bfc9b5b) (w 0x6ea6d8c2910c31 0x22f46614db3830a 0x26f2661c55f0ac2 0x36d62c185850ac2))))) (q (q (q (q (w 0x19da6dbc28904f1 0x160a6dcc08f0116 0x1f643dd4dbb8906 0x107e259841e9b7b) (w 0x14026dfc4710c05 0x2c02280c3a30e0a 0x1c1630086030bce 0x1c1423dc47b18c9)) (q (w 0x31966b287229603 0xc646478c55178d 0x31626e0c20f17aa 0x371662b8dc385de) (w 0x29326e3c12f0011 0x120430142398472 0x1ca42eb44818b76 0x3242526c5891456))) (q (q (w 0x1c942db4dc9840a 0xc626e6c67b1b97 0x160a6e7c2eb05e2 0x127c6454dd18ab2) (w 0x37564de85809ba7 0x36d26ebc58308f2 0x1b526ecc55f13ca 0x367c18b46d59a46)) (q (w 0x290a18bc2eb03de 0x348e1a585b9056e 0x20124bec29312f9 0x15dc2bc84e908a2) (w 0x376e2de8d4a9b3f 0x19ce339869902fd 0xe5234cc2850f8d 0x3776193829f853e)))) (q (q (q (w 0x19ca6efc3b312ed 0x222a6f0c08d0122 0x249a6f1c26904c2 0x2144934de5810e) (w 0x15dc27487849bcf 0x32cc5a34d9f9b3e 0x2d1e6cf854d0f5e 0x1e0a1fbc3f70079)) (q (w 0x30fe61f877b089e 0x15dc23084e91031 0x2dcc5994d9f8af2 0x196c4084b738a9a) (w 0x25b45bd878c9bd3 0x25b44c787908f1b 0x1f6408f878892db 0xa54413498f8982))) (q (q (w 0x37ae0bd86e496f7 0x21426f6c1fd118d 0x21226f7c1fd0766 0x30fc4244df1889e) (w 0x11e03080469be7 0x37d63f880890ef1 0x1c4e59d87131079 0x1b9241ec419090d)) (q (w 0xc722a3c54b0a8e 0x303c3f2454b976a 0x1aac08a854a976b 0xc8418e454b924e) (w 0x37de13c839503ea 0x35b26fcc5b90c7d 0x42c0d14dfb90ea 0x4240b6455b8ab6)))))) (q (q (q (q (q (w 0xde1a680369bfb 0x1d521a6c6b504f5 0x376a35ac665052a 0x16c42fb42c5858a) (w 0x2dee3348b7a9bb7 0x37fe0f081e90edd 0x380625984bb02dd 0x68a2cac3b30b29)) (q (w 0x42c0b84e039036 0x111c4c34e058a32 0x381e24986dc930f 0x17fa704c1c90f45) (w 0x9640f94e0b84d2 0x383e0e487a09c1b 0x1df2708c1fd182d 0xd6c3834d919b22))) (q (q (w 0x1fb468e87ee8e0f 0x74c3b74d1d8fd6 0x34bc3e04e138392 0x36466c887fc9a5f) (w 0xb2e0f781f10595 0x2ec67098bb10ee1 0x384e3f280930f69 0x1dea70acbbd0fd9)) (q (w 0x1f1a70bc803052e 0x74c3bd4b5596aa 0x201c3be4e198f72 0x1ea2403c80b0f4e) (w 0x33ac1d04e1b838a 0x387e11a8b689c3b 0x38860ea81cf0f21 0x388e0ea81e70f11)))) (q (q (q (w 0x1e1a712cde70ef9 0x1e7a713c1cf0392 0x389e713878903b6 0x38a63c984fd1009) (w 0x1db2715c4fd0fdd 0x38a4228878509fa 0x562716c5770af2 0x1dba0acc46f0d22)) (q (w 0x350e6a1878703ca 0x1e3a717c0850eed 0x15343d74e319c56 0x38d62a687a49c67) (w 0x1eb271bc0850369 0xaec0f94e398a9a 0x38de08e8e369c77 0x6cc4fe80850ed9))) (q (q (w 0x1df46b087ba9c7b 0x38fe1608c4e9ac3 0x387e1a381ef1c3d 0x15e4714844f1051) (w 0x1e22720c56f0aee 0x1db2721c1d303ca 0x390e7218771039e 0x2032450c3471141)) (q (w 0x12ec08849419282 0x53a722c1a1034e 0x290c18c831b0426 0x392615d83989c8f) (w 0x2a52433c8670995 0x111c3b289270dfe 0x31942d94a959092 0x18b4016857b07c2))))) (q (q (q (q (w 0x1a7441286930e16 0x73c04281b50d3e 0x1a4e4898bb4805b 0x2a5408e81cf1769) (w 0x47427581cf1226 0x137c013899a8d3b 0x24c3f24bb5863a 0x31ec6f84c65836a)) (q (w 0x1ff62b787fd1016 0x7b40f783770739 0x374133839a9c97 0xdbc6ce4e4d8576) (w 0x39261b78e489b3b 0x1662727c26d1541 0xe6a31ac4d70c6a 0x2202728c2bd1c16))) (q (q (w 0x14b41d584dd0b2e 0xe72440cab9057a 0x39267248e539536 0x20fa72acb4f09b9) (w 0x134c556483f80fa 0x1f9272bc5b916be 0x5e439c4d559aaa 0x108e2118541088e)) (q (w 0x150c4fd883f0aed 0x2c0c200806d0846 0xbe453884e109a2 0x4540f885e9196e) (w 0x1a0459387ec83e3 0x1f9404981b50d42 0xa240f88b690b46 0x395c0048e4f1aaa)))) (q (q (q (w 0x1f9c6988abd007e 0xd2c1368a431226 0x454638802303ea 0x108e1a58aa083e3) (w 0x24201809b1349 0x1f9c6988e570846 0x31c4521802303e2 0x1a740e7815504da)) (q (w 0xbac59f41f18696 0x7c407c86a185b2 0x301c4ed886483e3 0x20fe4898c648e73) (w 0x4540e78ac90e71 0x18540168a048e73 0x15bc4068c7b0efa 0xe82016c1cf02aa))) (q (q (w 0xf2459689090bf6 0x1a74489826d005a 0x17b42c58023022a 0x17ac1ff843c805b) (w 0x18041cd859704d2 0xb423a82c71b56 0xb60fa81f10e72 0x45439cc1cf0d25)) (q (w 0x31dc29d88b290cb 0xf245968b4f09ae 0x290c01688650fce 0x7c434e826d0632) (w 0x2145018784805b 0x244c71586a5036a 0x372352c115039e 0x2124223843f141e))))))) (q (q (q (q (q (q (w 0x24201809b00d6 0x38c448981f30576 0x1f9c0a1814b0e72 0xb419083410d4a) (w 0x45434e81cf02aa 0x6242a0402d83e2 0x3766e7839c80d7 0x3e4188831505b2)) (q (w 0x33ec5b4402d805a 0x301c46341f18696 0xa2416385fb1442 0x9c16c82eb15ee) (w 0x244c1368b31000a 0x404350431183ea 0x1f9c1a5831b09be 0x7c41888dc50b2e))) (q (q (w 0xc461a5831b063a 0xbac65b8289118d 0xc740fa831b1226 0x39440f946a1980e) (w 0x127410b84df0b2e 0x1a8416c87e7000a 0xc7418d869d04da 0x17ec59646a1805a)) (q (w 0x84c00484031166 0x85c5f58b7e8d4b 0xb5c65b87e70d4a 0x85a352c26d05d6) (w 0x1f9c002849d143e 0xc7413686a505b2 0x2b2435047398636 0x1a8634e802d0e72)))) (q (q (q (w 0x288426e84ab12e9 0x280a39cca1f0792 0x1012432c80d18f6 0x10dc2a044059776) (w 0x10144cd8c3b0c06 0x12cc1d481f3057a 0x137c26d83e70a5a 0x1400380fd0202)) (q (w 0x180a202cafb063e 0x126424384df0b2e 0x7cc15e88810752 0x5542b7826d0e72) (w 0x2d4456044879572 0x137c26d859709c2 0x15bc0f988810932 0x101424381551226))) (q (q (w 0x121e2b781550682 0xaf426e84ab1431 0x30ec0f98027135a 0x21942028487042e) (w 0x9b435083210682 0xb418889130ade 0x10160aa81cf0d3a 0xea40f984851c99)) (q (w 0x136c50788870a5a 0x1c08080bf09be 0xc6a242c31b05b2 0x38ca243c341129e) (w 0x37ca296c5771406 0xb418884051c56 0x1a8648981cf0d3a 0xc7410984870909))))) (q (q (q (q (w 0x101413687fd0ade 0x73c34e802d0622 0x38ca242c91302aa 0x211c720852d09fa) (w 0xc841a081f31742 0xb41888913090a 0x10140aa81cf0d3a 0xf2472a44858d42)) (q (w 0x10143f38485090f 0x121634e802d0622 0x2a841908a030fdd 0xb418889131c56) (w 0x101613684050d3a 0x85c002894f05b1 0x1a86136831b063a 0x2e844238e310a59))) (q (q (w 0x1a84190834103e6 0xb41888485080a 0x1a740e781551226 0xc466078802805b) (w 0x31dc5348b751165 0x173c1e48b2d169e 0x2fac68f8942880b 0x9c4a1448595f6)) (q (w 0x14b626e875315f6 0x7bc673469d89b6 0x8bc5a886028d43 0x7bc0e789131922) (w 0x1ce601683470586 0x227c3bb89f70fd9 0x73c4898a2710c6 0x1ce601683470e72)))) (q (q (q (w 0x4544a1875309b5 0x2ab43c28085124e 0x3244104822f193e 0xd1c35081ef04da) (w 0xd1c4898a2709c2 0x15bc016873909fa 0xe6a016c1cf02aa 0x31a42ce47399b6e)) (q (w 0x1ff650188188b3b 0x1e144268d690f05 0x21361a386a0908f 0x252a432c3c909b9) (w 0x221e2d288818d0e 0x1fac3f688350eed 0x8ac1cd48358fde 0x1672463c3191486))) (q (q (w 0x1694400459d89a6 0x1a1c3218c889297 0x113c2d28a410ebe 0x290c664839c929f) (w 0xb601687b493b7 0x7b416185bd1275 0x176c54787768b7b 0x283e5cf8c4893f7)) (q (w 0x7ca4fdcbbd13f5 0x2a543494a19973e 0xbe459f4a219226 0x2e7c624839c951f) (w 0x28142a687a0952b 0x2a545d88a95157b 0xb4489878f1592 0x2edc0044b318d42)))))) (q (q (q (q (q (w 0x454097849f1aaa 0xc6c68985190b2e 0x7d41098a710c76 0xddc6e782f905d6) (w 0x27ec1d082890576 0x1e3c54a8b3f0fda 0x383c350802d1662 0xb4350878f152a)) (q (w 0x27ee4fd87ec96a3 0x344c3f381151441 0xaec1bb82eb0636 0x2a544fd839d0742) (w 0x1a840168b310f1e 0x1d642b9876693f7 0x1eb43d783610512 0x27ec0e4839d0742))) (q (q (w 0x2cc43c78b51152a 0x27ee350802d1226 0x17d24ffc12f13fd 0x16e45564a219bb6) (w 0x2d46016878e9663 0x2dd63f784e90fcd 0x2ede16582f915ed 0x2c3459f826118e9)) (q (w 0x5c425882ec977b 0xbb609e8d1309b6 0x18f43c78a951779 0x27ec270802d16c6) (w 0x30ee1768b74977b 0x1e3c61d86a11529 0xb44fd84e1177a 0xa5c42e8c0c93f7)))) (q (q (q (w 0x2ef662c8c9090bb 0x85a4bfc5a512fd 0x331c5214c3b804e 0x19e30a806698cb) (w 0x387263acd671029 0x2a565a88a9503de 0x27ec1368e4b13b5 0x11844d149db952a)) (q (w 0x276e4ed87b493f7 0x1e3a481c36f1205 0xb601689db0692 0x1d6a4edc2970c65) (w 0x2142a54a958bb6 0x214e30a885296a3 0x1a1c3858b471b21 0x211c2308e38968f))) (q (q (w 0x1a1c3a38a051092 0x211c2748806908f 0x1492403c6230ade 0x2c8c0f884b509a6) (w 0x2cc42dc8cf116be 0x265c474844083e3 0x12fc4ca85408a4b 0xc6c30f80f50202)) (q (w 0x14940c5813f198a 0x281449684470a86 0x31ec2938b471092 0x33f46a18afd0076) (w 0x15bc0f8802d109a 0x1a1417587388077 0x1c38b82d901eb 0x1f413680b91c5a))))) (q (q (q (q (w 0x1a9424e82d8897f 0x149e260884d143e 0x1c16c80f50d55 0x70403e85270172) (w 0xc6c18e81f51186 0x2bf4136803b0292 0x4540ad403b805a 0x32c03e81970382)) (q (w 0xbc22e88c30192 0xe6c3928289085e 0x1a4434b88250cf6 0xcf419b836106d6) (w 0x345456987170e1e 0x38c42a68615144a 0x1e3c3bb87a10fde 0x33f46a181f10076))) (q (q (w 0x15bc2c58afd109a 0x3192017c5ed005a 0xee5d183a10586 0x1492064c54d1965) (w 0x2122065c485028a 0x268207aca050192 0x56e0a48bb517d6 0x1f9c3f2808911ed)) (q (w 0x56c07a87770fd6 0x18ec27085fb0196 0xe6c1778cc514e2 0x25bc4b88c6505d6) (w 0x56e016826d0076 0x38b40cbc54d14f9 0x1a1c3858d4301ea 0x2bd40cb884881eb)))) (q (q (q (w 0x350c07a80cb088e 0x18543a18a248197 0x1e843f785890a9a 0x56c065878f0fd6) (w 0x25c41678c65198a 0x9b401d8d4312de 0x1eb2017c02f005a 0x1f9a01dc76f08c2)) (q (w 0x1e9a065c78f09d6 0x2a8207ac78709d6 0x9b45d183a119d6 0xb2c66d415b805e) (w 0x1db20cbcbbd12de 0x20a434084fd12fe 0x2edc31d41f1902e 0x2dcc3f742d996d2))) (q (q (w 0x1a042fb85a305b2 0x118414b8b330e22 0x1ddc3d087ed0a9a 0x276c3d6436b84da) (w 0x32a242ca2d0ede 0x18842cb84af0c6a 0x138431e8bb71922 0x9b416c85a3090a)) (q (w 0xbc0ad836b1a86 0x21242a6803a85b3 0x12166a1803b940a 0x7d41e484bf19c1) (w 0x52418d831d09ba 0x138453e8c7b0a9a 0x15bc57e82d9090a 0x56c1b58d43005a)))))))) (q (q (q (q (q (q (q (w 0x7c432b42d9805e 0xb640cb88470fde 0xbc0ad8d4306d6 0xbe016856f04da) (w 0x2fca0adcd2b0011 0x2a420cbc0090426 0x2d9400441f1828a 0xb40178cdf03e2)) (q (w 0x29840a481be805f 0x6fc02b815a85b3 0xdae66781350376 0x56e02b8cdf02b5) (w 0x22aa242c1bb037e 0xdac1ce83a1062e 0x337c004436b826a 0x6ec0df84bf80ae))) (q (q (w 0xbc09a836b195e 0x20d43c7402f805a 0xaf4705839e86d7 0x2e407f80088a4b) (w 0x85c61a40ff80ae 0xfc401f4527800a 0x38ca01fc0d901be 0x28144248747130e)) (q (w 0x185468a40df8d0e 0x187e3c787ef0f42 0xd1c1a0890303e5 0x7cc15e80de8c6b) (w 0xd1c1a0856f18f6 0xd241a58d430c3e 0x6fa06fc02f0642 0x3fe0a481bb01fe)))) (q (q (q (w 0x37e017863501bd 0x9b40168afd01fe 0x13c6248e448c6b 0x333c0048183037a) (w 0x350c30f803a8d4b 0x3fc63d86350d4a 0xb42b7826d15fa 0xd2c1a483410642)) (q (w 0x6fa01dc02f068e 0x524293863597d6 0x149c06f836a8a4f 0xc84016826d0076) (w 0xbc1a3834b0692 0x37e44d861e8077 0xfa1b5c8f10059 0x25c0de80511c76))) (q (q (w 0xec0f8836b0012 0xd240168341068e 0x2a40e0402d805e 0xee11d8d10805f) (w 0x262a028c1491a11 0xbfc4c7436b84da 0x1a962b48c0a8c3f 0x33ea387c6691b1d)) (q (w 0x7c5df4717868a 0x1d0e33488608e73 0x288a41ac65b15cd 0x19744bd45658aca) (w 0x21862e38d22908f 0x377244dc66118bd 0x19844bf48ab86f2 0x24b62558ce291ef))))) (q (q (q (q (w 0x25f218bc2f1062d 0xdfc6f6496f86f6 0x1ad61bf86b492f7 0x18ca41bc663106d) (w 0xde43aa46338cce 0x25f66d788e48eab 0x367a4bfc56d181d 0x15a46f745638ac6)) (q (w 0x262e1a58b68930f 0x5624c7c56d152d 0x196451041598396 0x276e1c08d4c9343) (w 0x15923a1c37b0e85 0xe0453145658cc6 0x28861f68b18943f 0x1d524b7c66512dd))) (q (q (w 0x196c3b347558cca 0xafe15f8b008ecf 0x261a1c1c38312fd 0x1144352497f86fe) (w 0x12361d3848c930f 0x18ca511c25f03e5 0x7943c746338b4a 0xb046404a258eee)) (q (w 0x2fac1a38cde94c3 0x149e0a481bf0a4e 0x7aa242c1490909 0x1bac3524a638bba) (w 0x1b046dc81b4952f 0xb7c18d82d5022a 0x1ac43068495059e 0x1d04355846f05fe)))) (q (q (q (w 0xb52569c3210eca 0x38dc3e0436986d2 0x2b9e489879b0f06 0x192c2a8854f115d) (w 0x1e7c2ed8ab7066e 0x214553454f8f12 0x2a9e3b78787115f 0x176c55b81950c95)) (q (w 0x153c71e8aa7032b 0x18b41148ae70b5e 0x1d5c2378615108a 0x244c34386ab0e8e) (w 0x1e0445787988a9f 0xcf403280c4954f 0x55c08c8117066e 0x1a1c7128a030d16))) (q (q (w 0x1df44058085052e 0x153c3ca87a70f76 0x22bc406454f9226 0x244c3e187850f3a) (w 0x35822a7c54f0d17 0x11bc08c84591bd6 0xa5c3558e2502b2 0x202c27b84ff010a)) (q (w 0x1e543d387bb0efa 0x244c345854f18e6 0xa240d7827882b3 0x7d41d6893b0996) (w 0x2a9c2cd85991ca2 0x1bfc32b88b90b12 0x1aac2378e3d0eca 0x168c3da832115a6)))))) (q (q (q (q (q (w 0x18543a388450c5a 0x31cc0ac89130d0e 0xa340be895082b3 0x1a0c03280c51ac2) (w 0x46408b81570d1e 0x249c4318337067a 0x1df404289131406 0xda44a040658f76)) (q (w 0x1b0424b85510c1e 0x5ec33b86fb0dca 0x13dc27f8d6102fa 0x45c34187570e82) (w 0x1a1c3b280650232 0x1df4042892710c6 0x1e5430a87a70f76 0x19648982ff02b2))) (q (q (w 0x1db2062cd370f7d 0x1f9208cc78509e2 0x2a5c60641578766 0x1754138859082b3) (w 0x208439386870b12 0x9c62ed889b0e5e 0x2a820cbccdf032d 0xb43f4428d8d42)) (q (w 0xcf604b8008866f 0x230c0f881bd1326 0x1694138436983e2 0x1614532852884e3) (w 0x13de6288a0288b3 0x1fbc70a82710fd5 0x31cc3f342718fda 0x19fe3ac867f0a9f)))) (q (q (q (w 0xd1c0dd83130b9d 0xa3457e88f11182 0xe82138c27104da 0xd2446481bf019e) (w 0x23c400440cf826a 0x9c61b482708d1f 0x6fc00b80cf0079 0x228409a8c971192)) (q (w 0x51439c81be819f 0x11641f98a148df7 0x1e562c287398b06 0x16c3d3c4ab0a81) (w 0x6342aa81bd0b02 0x1502457c00913ca 0x240c681bd00b6 0x160429484ab1183))) (q (q (w 0x1bec3ca847d1b52 0x1bee47880cf073a 0x161430283f308b1 0x13de27b867e88b3) (w 0x1162302c7a70b01 0x2bf431a467f915e 0xe7c134867f028a 0x1bec1a081f3057a)) (q (w 0x9c445080cf11e2 0x1a2a067c26d066e 0x1e143ce87c30396 0x19fe0e5876e84e3) (w 0x7ca345cc731405 0x286c3c446fb868e 0x1f040e187ac8f2b 0xe7c1a08e3a915f))))) (q (q (q (q (w 0x1f9a464ca61073a 0x244c1ce83210d16 0xb2c675468b84e2 0x9b44a0c3a11542) (w 0x2a5e19084f69437 0x9c434583611436 0x1a2e06783371226 0x286e3dd8d390f81)) (q (w 0x47441f81c30aa5 0x1e6c0498433075e 0x154e20785b11006 0x286c2a989a11015) (w 0x128411481f305ba 0x111c27085290c5a 0x160c2c089ef0a56 0x13dc3ac864b0a86))) (q (q (w 0x1d5c3a3872f0c2a 0x1a0c32b86ef0d0e 0xa241b0891310c6 0x2a5c1d044f784c2) (w 0xb4464836109ee 0x298406783371226 0x204227bc7ef0d16 0x1a1c3ab802d1ace)) (q (w 0x14a61ce83611226 0x154e1d0826119d9 0x3692345c3491281 0xd843ab8c130a86) (w 0x23265098584907f 0x36942aa855718a6 0x14a441f868a9283 0x33c489868704da)))) (q (q (q (w 0x14a627b8349073a 0x14a440989410d15 0x13de27b802d04da 0xe741cf82bd1975) (w 0x75c03245299142 0x1e243b88ba70f3e 0x1a2e27b88a1019e 0x19fe3ca81c30cfd)) (q (w 0x2a6c032c0cf00ca 0xb1c13088a10d16 0x72c6f3483f89ee 0x1e743e18785023a) (w 0x14a4163883f101a 0x20fe067891309ee 0x120c13880650d15 0x1bec481826908b2))) (q (q (w 0x14a441f89dd0742 0x13dc067802d0fd2 0x160428b8ade80cb 0x145c4d48ade819f) (w 0xc5c09c803d02ee 0x325c564837705ee 0x1fa445083a104c2 0x1941a4839d005a)) (q (w 0xe841308a1909ee 0x22840328349073a 0x39241bb406589ee 0x314c03689de84d3) (w 0x14544808009197e 0xcdc66f834b0c7a 0x18ec6e785bf0426 0x9a41758a4305f2))))))) (q (q (q (q (q (q (w 0x387c59f82611542 0x194136834b0742 0x243405f80da80db 0x32fc6298a010842) (w 0x18ec01d8e47000e 0xd2c31e85151202 0x18ec109859700da 0xbac17c8dcf1486)) (q (w 0x9b419b8aa104d2 0xe8470f8b3f04c2 0x18ea01dc0650696 0xd2c17582f910c2) (w 0x262c2dc8c6480db 0xe8470f803b00da 0x9b4032834b167e 0x19622986a48077))) (q (q (w 0x1694044845302b1 0x1fb43bb87eb0fca 0x287205fc7e70fde 0x20ea0acc5851312) (w 0x20ea134c89b0e66 0x11846944271929a 0x203440c87850ac6 0x185413444599026)) (q (w 0x13de408880f0bb6 0x1fac3bb86330fd1 0x13a43f445178fda 0x145e28b85298fce) (w 0x1fa43bb8b730f41 0x201c3f445638fda 0x185413845638ac6 0x1fb43f585db18e6)))) (q (q (q (w 0x9c63f783610fce 0x248a06fc0df0fd1 0x350c27b46339982 0x116227bcc7b0ac6) (w 0x38cc3d7879d03b6 0xad414484f71026 0x158e1578cfe89ef 0x2ec43bf8e1b0f79)) (q (w 0x204c71984588d17 0xc5c09a868b0a2e 0x13dc1a4839d06ee 0xa2415a82a90ac6) (w 0x204c719898c88b3 0x1a1c3fe87571406 0xd2463d80df06c2 0x11641cf83a10642))) (q (q (w 0x37c6808e5281bf 0x1bea22cc2a9055e 0x27741cf83a106de 0xec3e380df08b2) (w 0x3404138839c81bf 0x116601d87c70ac6 0xee41d885510db9 0x132c6098493092a)) (q (w 0x1d2437e88d50992 0x1854020883b0e8e 0x1f9c3f687a10012 0x161464981768763) (w 0x13841d887ea8927 0x45409781390926 0xabc1bb82f7062e 0xe741b082a9056a))))) (q (q (q (q (w 0xabc06f8a0f0692 0xe7401d87c70ac6 0x55460c84590692 0x15bc1c282ff08b2) (w 0x9c41cf40df81be 0x33fc06f83a10692 0x1f1c06f83a1068e 0x27740f940df8076)) (q (w 0x55645087c7056e 0xaf41cf88b70f8d 0xee01d80df02aa 0x317206fc36f1199) (w 0x24ec3198271845e 0x1e045a887be862f 0x29b418c43b19226 0xc6639782cf1042))) (q (q (w 0x160222cc8af0f35 0x70c3d444938ab2 0x1bee0e5878489ef 0x1cce3ac85430b01) (w 0x3192403c3ad150d 0x226a41fcc910456 0x16942ed89450632 0x1fb43f586150b12)) (q (w 0x1ba637483ba8633 0x31d43f685db1135 0x1cbc3ab839d06c2 0x1fbc14483190d0e) (w 0xd7c48a43198742 0x22be2d28bee90c3 0x1a1c3a387eb0fda 0xc64190803b10c2)))) (q (q (q (w 0x8740268244916f 0x16442e985d51136 0xb8441087270d02 0x34744ad87470e9e) (w 0x176c2c48c29049a 0x1fac0f986150b4a 0x1694429421d8fda 0xd1c45b826d043a)) (q (w 0x1fb418c83210682 0x245210ec7ef0fd6 0x36c42f8424d890a 0xb862d2862f0bee) (w 0x297a18cc5430eb1 0x18542d284fd08c2 0x1fac3c787e90eee 0x226e0f78dc890a7))) (q (q (w 0x101245bca9f07bd 0x2cb45dd8487045e 0x1dc46af87b8845f 0x6543b744059a5e) (w 0x38543f28d5f0c2a 0x101423787570366 0x8bc60386ab0d0e 0x384c0e1854a832b)) (q (w 0x8bc3da87a10f1e 0xddc1758d130f8e 0xe841448261049a 0x87401d8485073a) (w 0x101620287c0849b 0x27a42c288850911 0x1ff418884e1022a 0x62c16c43119022)))))) (q (q (q (q (q (w 0x2bf40a481bb01fe 0x19fc0ca831081ff 0x278a0cac22f080a 0xb6623c8c531372) (w 0xb64189859d0e65 0xd844a4826702b2 0xd241a08e3b073e 0x3fc0ca8861068e)) (q (w 0xd24190821d0fd2 0xb401d824d10c2 0x96c4a441598f8e 0x158c1d0839f0502) (w 0x56610e8159041e 0x52466788a70375 0x357c3f2419595fa 0x93670a89130eee))) (q (q (w 0x1e6c3c181cb0621 0x99c12687c684cf 0x244c016822f080a 0x1f1c01d8159032a) (w 0x87414683490642 0x93665d8e52832b 0x6545d0821d109a 0xabc6e0415982b2)) (q (w 0x87467f8195868e 0x1434176415982b2 0x5643f7421d8692 0x28ac39f806682b3) (w 0xbac1cd82890762 0x25c45218c65059e 0x180a033ccbd0f8e 0x1a72133c1b51932)))) (q (q (q (w 0x168c3da8267022a 0x1854501862f09c2 0x218c34186870e8e 0xd045d142678f8e) (w 0xb66481824c851b 0xc841a08a7504cd 0x19e33f8cbd00ce 0x120c1b083190b05)) (q (w 0x87445080671576 0x5642938cbd0f6a 0x19e3e3803b066e 0x56448188a10499) (w 0x301a033c7ef00ce 0x93603e8c9911f6 0x3942133c3370f8d 0x12441bb84df0b2e))) (q (q (w 0xb3c1cd860f05d6 0x152c18d831d0512 0x249c08a8a2b0e7e 0x13844e2858085db) (w 0x185417683211406 0x93433f8927022a 0x93665e87b5043a 0x2874300826b1291)) (q (w 0xb1c24084830742 0x99c10e824d1576 0xec03380ff109a 0x19c42682d902b2) (w 0x31841d540ff82b2 0x2ba410ec5550aae 0x56401688130076 0xee03387c701fe))))) (q (q (q (q (w 0x320c4918b4502a9 0x56401d82b704da 0x3fe66681f280cf 0xa040ca8dc10682) (w 0xec15b8067041e 0x29e4521403b82b2 0x1e7c0eb877080cf 0x1fba0aac67f0f2a)) (q (w 0xabc1d041598a52 0x9360fa8b92832b 0x1212133c54d1a49 0x214c3f6426b86be) (w 0x35ac3f542d98fde 0x1d1c45742ed8fda 0x280c34388171052 0xc660a188e68623))) (q (q (w 0x1b4a19bc44f0d49 0x388c3db43498676 0x7943bc439b9c42 0x1fdc6b587f88763) (w 0x1e6c6b58798880b 0x280c23cc4050676 0x15bc63d803b185a 0x1bf40528866890b)) (q (w 0x111c23087470ef2 0x18543f88a5f1076 0x1fe408e88d30b4a 0xdf43f987910fee) (w 0x1e6c6b48798823b 0x333c00444878e8e 0x1e842a5cd7f0a4f 0x1fb416c87b504ce)))) (q (q (q (w 0x15bc63d803b023a 0xcec243411d890a 0x15bc63d83110d0e 0x15bc63d811d080a) (w 0x79c3c7411d8076 0xec08e82678fc6 0x15bc23c8310823b 0x20a42ed83de85b3)) (q (w 0x1d5c315862909e6 0x1a1c18882d90e5e 0x9ac3da42d98ade 0xb6401d87e306fa) (w 0x69a08ec11d0076 0x2e1c413426b80d2 0x28146b68d6510ea 0xec61682ec85b3))) (q (q (w 0x1f9c09e869c8623 0x47418884e109d2 0x230c2708aca8623 0x7a4151882d0a2e) (w 0x1ed409a8cf70eee 0x1fb43f5837d0c2a 0xbb41efc56f0fc6 0xbb601d811d0622)) (q (w 0x101618f810115f5 0x1d9438d85930fd5 0x10140fa84dd075a 0x1f9c09e84e109b6) (w 0xbb408e83df09d2 0x205223cc3110076 0x10140fa847910a2 0x4f426d84dd075a)))))))))) (q (q (q (q (q (q (w 0xbb427084e90fce 0x47401d831107be 0x25e04b81c0823b 0x279c176c3b10f21) (w 0x4140b6431199ca 0x4d40ed87908763 0x15c0c181bf0f46 0x11e670487b687bf)) (q (w 0x138427484db0fcd 0x60c09a8786890b 0x45453f8c94890f 0x7840ea879e8a2f) (w 0x7543dc447988f2 0x7543df45638fe2 0x25740b6459d8fee 0x29c43e460f82e2))) (q (q (w 0x47608e87ee8c53 0x2cd203dc46700f5 0x2645c4467f80c2 0xce42d582d88133) (w 0x18545018b830c5a 0x1a1c3688765104a 0xa7e19c829e85b3 0x20221c3c3871065)) (q (w 0x211216cc4c905b2 0x281419d8ab50c8a 0x4f43c786870da2 0x1b4e0ff87ea8d3b) (w 0x1d943a087338c2a 0x45434e82d88e7f 0x150424887531286 0x150c43187010f8e)))) (q (q (q (w 0x299c5a042d9940a 0x1f8c424844705b2 0x30b43438747023a 0x4f471842d98076) (w 0x1f9c18c89430d3b 0xb6616c84e109d2 0xe1e30a83870cf9 0x2ffc2c78b9502ad)) (q (w 0x1445a087e70b46 0x183424882cf0a82 0x111c410873d0c16 0xcec31888370e8e) (w 0x16242a18ce50f1e 0x1fac3da8615070e 0x35ba028c7e306fa 0xf842fe8d6d0bb2))) (q (q (w 0x280c31683390b46 0x1d1c22387570c2a 0x55e4248a050d0e 0x1f8a167c1011491) (w 0x47416c805102ae 0x1a7424240518076 0x13a43f387330922 0xe1e2c487ea82af)) (q (w 0x355c3b2874102ad 0x138418c80090c52 0x1f8c02884e90fce 0x250a028c03b05b2) (w 0x25d421e41578ea6 0x182e2a687a285b3 0x6340c48c2b1579 0x1a764798c2a8cfb))))) (q (q (q (q (w 0x1a7400481871579 0x124439f467d8cfa 0x13f40bc8517090a 0x63401d8c2b09d2) (w 0x13a43f383190012 0x14401d867d09c2 0x17c02b866e80a3 0x7a40f3876c8a2f)) (q (w 0xc4409a89e70cfb 0xc464c981bb0012 0x6fc0f081e7090d 0xc44004805707be) (w 0xec3f1431191e2 0x121e0ea87b487bf 0xec028831107be 0x1e8c0ef877880a3))) (q (q (w 0x125470343119bfe 0x1a7623a8d8287bf 0x1cce472850b160d 0x1cfe3f385690fc9) (w 0x63a3cac733169a 0x14fc222418f92fa 0x2bc0028afb004e 0x18d20c7c18f028a)) (q (w 0x22fc0a28795000a 0x22fc0a28c41031e 0x23920c7c005031e 0x14f426d46359306) (w 0x63c0a5850b0f2b 0x2fa40e0418f91ca 0x63e0c78005028a 0x18d23f9c3ff1379)))) (q (q (q (w 0x364c47288bf137a 0x2d34472818f117e 0x2c820c7c18f117e 0xf1c1d5855718c6) (w 0x1ccc26d84dd0932 0x23940c7814b0a16 0x2bec00f81be831f 0x127a399c145000a)) (q (w 0x15ac3da47fd925a 0x1cce39988178fce 0x10fa134c5db04d1 0x2392414c3ff17d6) (w 0x1194414482d9372 0x13744728005105a 0x20a6399814b0796 0x20a410680b11725))) (q (q (w 0x126456c48298006 0x23944dc8a3309ba 0x1efc2b68800905b 0x185470b82689067) (w 0x28043da856d1006 0x28ca134c8e509c2 0x24740a582690a5a 0x31043d88833031e)) (q (w 0x2394414882d0aae 0x63e399814b000a 0x9a63e0856d1005 0x52c296c0051881) (w 0x26b429e887c8f63 0x1457d8beb1053 0x63c39987b10296 0x20b42ab8ae0831f)))))) (q (q (q (q (w 0x63c39988e50296 0x84c1e785a0831f 0xba0c7c733031e 0x22f421e402f831a) (w 0x1cce472850309a6 0x7ca416c05b0885 0x6a241bc8dd1196 0x15ac3df41118222)) (q (w 0x15ac3e041a99012 0x124451d48099016 0x291c0ff862d075a 0x1d74410873d104a) (w 0x16942c486510eae 0x12440ff480b956e 0x20865498b2083ff 0x135a405c6151015))) (q (q (w 0x1a0451841ff83fe 0x20ec1fd874f147a 0x176c32884e11262 0x247c30a86350b4a) (w 0x6a645f81a91012 0x14244d48ca511c9 0x1f1a31ac1a911ca 0x269c26b484d8506)) (q (w 0x23942ab85550a62 0x6a431a88e50b02 0x24c421587e48c6b 0x18542c484e11096) (w 0xeb439e81fe8857 0x111c2f887190e5e 0x176c2a1842b0afe 0x16942c486151016)))) (w 0x18d44198269123a 0x6a647286510352 0x1ff97fa 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,1012735900909727103666564030482),(22,7121267441558950232111),(23,113810125013131),(27,7969817691493336531089),(29,1116998822741934174),(31,53198934853679317580349574),(35,130305953980587),(40,614087779472288341232139903070),(50,100949475365900790123339790),(51,8486331036855090684078),(53,990907380299702411),(54,75264524470952838343073969),(60,66498447197157976588845200),(61,72845492303143909704466573),(65,673463562802440916150167601159),(74,23575750664013640577925126),(75,716157013214765195),(76,1085463728873414795),(93,927837191354318991),(94,1585320400987529296),(95,5030631862445602009796291798106159),(98,8486430102296889712670),(100,7600761199081552584785),(101,117657945514073),(103,132506252443801),(110,869295895434666150),(111,106114617548957),(121,66498742345067553988214924),(122,7895909108658951888924),(127,869293695941566632),(136,4462655056206179551408873255616652),(140,9150269686874108518416),(142,614090803521052000414520320094),(145,1540278906014392339),(160,118208171581587),(168,963870386017198219),(170,711654513233231905),(171,8486452634044761030790),(172,136354475982937),(173,828762947421692047),(189,1841989291971141638),(199,12282028127),(202,106115221545129),(203,1040432681274564746),(205,121508115734677),(212,1117024664419549279),(245,222104838832168),(248,100615985438855),(251,31131758528153741401669642),(255,8855473104255051874399),(266,1040440377788973190),(270,132506655138013),(272,891425031574052344718489616454),(279,1117024664487125199),(283,900821639964467334),(284,127006009647273),(290,1918668573440794230794),(294,96216798019623),(302,11476770954),(307,105563317608481),(309,8117414155484147097739),(312,1049435481946030249),(314,38689094494803559316799526),(326,106115154485405),(335,792320315233275877970132860945),(351,1121528812594897041),(354,1085494517682217105),(356,7084382987553988771984),(357,1080963428250927248),(359,116010826260627),(364,1085484072322023622),(368,62481180045574414073723712733635346479),(374,7084234350619175419937),(392,864776900026572833),(395,9150670554525783679148),(396,118761685704851),(411,100949475365906288218857486),(414,716152614832693382),(420,299615645461891771488432029721),(422,38689094494803009225408526),(431,118209916428351),(436,12282224785),(437,1080969473349263407),(441,12886450332),(442,15033958529),(449,4722722293080878473238),(451,1884259),(452,299616552525281457370682630206),(459,8523265060698026549423),(461,864778000075071521),(465,216059672625224),(472,6789108968389319221384),(475,100949106390483070995275783),(488,1040449175492542598),(495,3210107309380807507974),(507,1049431081818857606),(514,116010759012502),(521,121510599155912),(523,7674768884196946591880),(527,1085489020795486384),(529,75264487577461391785001104),(535,7627077366491404415415201427030088),(541,66498853124626031253307535),(556,8855148809893817745441),(564,116562259992721),(566,132505044328590),(567,3547423),(572,864778000343506977),(573,132505379938449),(576,1085494517279621265),(578,945838393240854617),(579,86867928686625),(581,1080987069898670224),(582,1008923428546789520),(585,15101264029),(589,972895731307430035),(607,6789226065278501249158),(635,8264843959342521901081),(640,36271058496239748084465688),(651,8486466158036507517062),(656,136903761952921),(658,132506721984685),(659,824246153520431238),(660,123159664599129),(661,123709823770769),(662,100617059221639),(667,121506236194840),(675,1837521980522823709),(677,824246153520488582),(679,136353804386393),(681,72542670471371699294421136),(685,959353042628714636),(689,7600923336364719194145),(690,12987052816778052313120),(691,235301998436383),(713,13208413754460270542886),(714,13208332681419566997542),(718,8486367051903113371681),(726,13208413748962376736809),(728,4464621032526035189812),(731,891425031574052344718489354278),(734,132506654875817),(743,1117024664486740134),(759,21270102383924464616588045829473239072),(770,1013430876733259930),(773,864776896872423488),(775,55616786497414924738887814),(780,4464639049123836264488),(782,16645005529),(783,711652309847171095),(787,7708226811946639649682388093968432),(788,7932924206644854997131),(793,9150670554525783654568),(800,1121523865061097589),(806,114859759193963849717293088),(811,233105055793214),(822,213856219643910),(823,8486466158039661658246),(824,216055242899462),(825,126115634181390342),(826,213308745809960),(827,222652312666118),(828,224851335921670),(829,224853617901608),(830,684626314707607585),(831,114363102224523),(832,3481969),(833,3514655),(834,3547439),(835,227057741840446),(836,118211594018951),(837,1008893188419747873),(838,3481873),(839,100615985381510),(840,3547409),(841,510079053478241298186129104918),(842,3514649),(843,3547417),(844,96768164479022),(845,3350811),(846,132505043869835),(848,127005942538409),(849,1121530462063755417),(850,12322888959833724805134),(851,33853797224871843798024232),(852,220455571390504),(853,237503102304318),(854,162181455118376),(855,229255959691314),(856,4722888954308798857278),(857,3285329),(858,36574175430877293685628960),(859,121510062317663),(862,3186995),(865,3350835),(866,4685726881389183614605502229962774),(867,5050894460773104542368099266248726),(868,3449143),(869,3547447),(870,3350841),(871,136355079839911),(873,203425087127634),(874,176479200215088),(876,3547457),(877,222656742391880),(878,3099395317538511470598),(879,10551929453568162258970),(880,127558852468911),(881,64685206127272410331078795),(882,224306009833544),(884,15052930516600733884422),(885,3023183),(887,3481935),(888,3514703),(890,4722762847470307696671),(891,3187027),(893,9150233644879191466009),(894,3383639),(895,3449175),(896,3514711),(898,9187564032779745624237),(899,1121523864994062489),(900,74962256262186359060938784),(903,13577312602188029632529),(905,34156139369260889183739936),(906,1824024375511933004),(907,1121523862846480534),(909,3449191),(910,3481959),(915,3383659),(916,3416427),(917,3481963),(918,9150670554527931392200),(920,508957340796944432),(921,8006855315722840760415),(922,15680308985534809243696),(923,9150670554527931400392),(924,74962293160179764368638104),(927,14362984543),(928,3449203),(929,11806425149669892284448),(930,15101198429),(933,113812742193233),(934,36573880323514957748928556),(937,1035943925054292115),(938,4464535439940503601184),(940,544987238132858940),(941,4722888959806357078078),(943,4169401060405654708286),(944,132502963200105),(945,6789090952341408063623),(946,230906032537662),(947,508958440308588592),(948,1035945575999725773),(949,136905372786854),(953,864786795631353905),(965,8523391174133654610124),(966,1116992773347090489),(970,118761685475478),(979,990911229328965786),(984,118209782341767),(994,12416393279),(996,100949475365906288218857546),(997,963883581632667694),(998,1080981572138434655),(999,8264925050529462878257),(1000,1080959577744744497),(1004,963870386016215063),(1017,1121520016837697739),(1022,72543851175597252340236432),(1027,118761684787223),(1028,1080981568917209183),(1035,14362591327),(1037,14832836817),(1038,113813011112078),(1039,91276186993368266130579473),(1040,75264487744112722691342536),(1041,9150621011627119288416),(1042,3449209),(1043,38689094508322055652769824),(1044,7932924202246808387719),(1045,932357836364963985),(1046,936862535571259531),(1047,96718234961208694821560337),(1048,119311441690777),(1050,1657386792259428429),(1051,7121253956603356496011),(1052,12986944725439260139551),(1053,13872496542763753201752),(1054,8265136755452319170704),(1055,8486331036855224901806),(1056,1117024664487002310),(1057,38689094494807957900247062),(1058,38690090862203211029659704),(1059,1711431637323751453),(1060,38689205319405182097276960),(1062,96768432914478),(1063,8855148803293056737310),(1064,4722830405313009008678),(1066,8486430115490425069607),(1067,119311240405195),(1068,977397681265098894),(1069,103915594293390),(1070,316946806048807612779791245329),(1071,91277699689437103546294314),(1073,235304079048766),(1074,1040450275608486038),(1076,113810125037703),(1077,106389641527148872540037137),(1078,968386083359498375),(1079,12214345791),(1080,1008911880251637793),(1081,11677474879),(1082,224854490456104),(1083,911162559004888571988586995760),(1084,68457696234288978104637167672406442016),(1085,1013423728900579470),(1086,968374535870169230),(1087,106114684657821),(1088,38690090808160015501213752),(1089,13577348635934796931113),(1091,316949224232528776009641082936),(1092,10551974489564368805902),(1093,1121528814205984944),(1094,1040449725315334286),(1095,106115288629401),(1096,32644576194296693221728281),(1097,132506252411087),(1098,118208171557017),(1099,118208171548814),(1100,113811198828698),(1101,101167352111273),(1102,6752269523437428572296),(1103,3514721),(1104,132504104657065),(1105,132506252411081),(1106,10537361542),(1108,87421711769734),(1109,96718788228417418722279441),(1110,106115221586076),(1112,1013426478418354380),(1113,1040449725382910154),(1114,123709890896079),(1115,517290344560671890502310452308502714417192),(1116,3481903),(1117,11437814525719537303574),(1118,123709286916303),(1119,117661569892447),(1120,990907377413931142),(1121,10671579270),(1122,36573252963067570082480160),(1123,69520355917831526730317998),(1124,123709018439833),(1127,1040432131183337622),(1128,9150593984536427307062),(1130,3416445),(1131,932341340804694166),(1132,123709890855112),(1133,113810125045899),(1134,106114953126063),(1135,213310893555784),(1136,96217939001483),(1137,87421711753363),(1138,1835103),(1140,932332543839166598),(1141,788217356300238987),(1142,1085473625686343855),(1143,14429708435),(1144,12282224787),(1146,3383631),(1147,111225640025575111036100625),(1148,16644571265),(1150,16644833409),(1151,10551929453568162258958),(1152,1121520015226888345),(1153,132504104575133),(1154,121508719665298),(1155,963865988372881454),(1156,62871780463815627174445190),(1157,8301989710653403234502),(1159,3468280653921256734749),(1160,1040432130981970062),(1161,10603716655),(1162,11678236735),(1163,66498742214450520209424524),(1164,123708816728209),(1165,8892344067255361183910),(1168,923324245609709708),(1170,16443138194),(1171,38689094494794762149871630),(1172,132505715417264),(1173,72543814295617704243101838),(1175,1080987070167130256),(1177,87421577535639),(1178,932332544308953226),(1179,1040445877024596103),(1180,1116994424628682904),(1181,132506721845420),(1182,1085469226834428073),(1183,972895731307823254),(1184,15100747921),(1185,8486326528305781686406),(1187,65289669010057027776749704),(1188,103916265373852),(1189,8486430081957669707854),(1191,2596448044912875746585078913425470),(1192,1918659564040838266886),(1193,1918673076490464280582),(1194,78620316123152),(1195,13872496542762679066649),(1196,136350046003230),(1199,199025228611682),(1200,828762947891413043),(1201,10671595662),(1202,936862532081139847),(1203,203417771982898),(1204,8486466158035635101830),(1205,914328042880680078),(1206,1116998270905163831),(1207,96718529974000387191210001),(1208,1085473625417785500),(1209,113813212414094),(1210,132505379938511),(1211,13208332681418425950255),(1212,113810125013127),(1213,38689426680315922522431502),(1215,4722830401465322233903),(1216,96218677321870),(1217,15101264079),(1218,1085491220020134095),(1219,100949106403997718168084494),(1223,38688541092472550863355921),(1224,932336942758183047),(1225,100615985512595),(1226,116562125742280),(1227,113813077770374),(1228,7933045820878834753671),(1229,8486470663288824971398),(1230,10671538310),(1231,118209782210694),(1233,202317723467824),(1234,1040449725315760270),(1236,123709890961608),(1237,136904298930384),(1239,121510599164104),(1240,1085485721589465289),(1241,14429839519),(1242,8855301946026721869968),(1243,9150670557827942711496),(1244,123709622509772),(1245,968389382498336903),(1246,136904298930380),(1247,123709890961623),(1248,136904768684244),(1249,15101305032),(1251,13872528070708178649113),(1252,10671472779),(1253,123709823836364),(1254,136903694680169),(1255,9187577558973267247304),(1256,109412078542999),(1257,8301967189356127182993),(1258,932356186829086879),(1259,1085491219147604166),(1260,8486326530506415587462),(1261,11437373169657520111647),(1262,12953493680),(1263,515043509754858294182025461899),(1264,7121222421509420777611),(1266,132506252378321),(1267,87421510361227),(1268,15101264077),(1269,87421577486478),(1270,12953518253),(1271,15101296841),(1272,119311374639250),(1273,963883579619401744),(1274,977398780709625990),(1275,106389641527148872540094481),(1276,136905573990569),(1277,1657386791789264913),(1278,86441406115155582617075737),(1279,828762948898070675),(1280,123709823754385),(1281,544987237864423480),(1282,38689205319407381657403424),(1283,127007620407462),(1284,1121520016703504534),(1285,15906611372),(1286,199019188731978),(1288,1121528813870252208),(1289,123709622419609),(1290,132506722214096),(1291,8523206506205483950226),(1292,869289297358069913),(1295,11437373169657520209951),(1296,16711819465),(1297,130304208887976),(1298,83572548182049),(1299,106115221495953),(1300,1035925232752582790),(1301,228707009282110),(1302,38689205319405180889071645),(1303,1855553423006335036),(1305,118761685926023),(1306,114363102478471),(1307,12953452601),(1308,8486475169637500305608),(1310,8486479672687237652682),(1311,1121520017039089872),(1312,36574286196931022201487422),(1313,8486331036855090659496),(1314,38689906381259371096539184),(1317,9187523510828996608153),(1318,4722830405313277444138),(1319,136904701305001),(1320,4280153591239116816464),(1321,1044962121505947848),(1322,127007485976711),(1323,1121530463808970968),(1324,936862535235461255),(1325,896338109573386486287568830562),(1326,1080992019110232231),(1328,106115154387089),(1329,1819516379179941928),(1330,15101239504),(1332,1040450275608510671),(1333,1121528814205984976),(1335,86441110967250403264249873),(1336,1121530462130938039),(1337,12215107647),(1338,1085473625149415592),(1339,132504104444057),(1341,114363102503054),(1342,9150287705671201398812),(1343,38689094494794762149904406),(1344,12952510513),(1345,12953550905),(1346,136902151184556),(1348,792729752087707787),(1349,203426093613138),(1350,297137346941367964621597106216),(1351,1121531010343166133),(1352,87421241925767),(1353,8486475169637701632200),(1354,4722888962555136147518),(1356,113811735699591),(1358,716158662683549838),(1360,8855306451275415355536),(1361,508963938806399038),(1362,1657395039200673872),(1364,9187564043225508987080),(1365,136905372737756),(1366,1121523865061171383),(1367,136904768495797),(1368,207997805689110650529914150922),(1369,940945655755182517363482951725),(1371,208915330375772),(1372,132506655056073),(1375,132506990485703),(1376,1085495067505336465),(1377,972895730301067417),(1378,12322848430735546228806),(1379,13652112894997371207764),(1380,132504104665233),(1382,118207567044679),(1383,199018182058061),(1384,36271648864101102147436584),(1386,15503794342),(1387,1040450275608019079),(1389,124524082079557739037982752),(1390,828762947421692051),(1391,132506252443860),(1393,1085486821168218313),(1394,1085495067505197165),(1396,132506252443863),(1397,132506654998729),(1398,14832697501),(1399,136904768422005),(1400,1040450275608092807),(1401,1121515068699779271),(1402,38689205319407381120532512),(1403,1121502422705299632),(1404,9187564043223361241256),(1405,100616455241874),(1406,127005875232903),(1407,1121523315238314134),(1409,136903762043084),(1410,136904701501641),(1411,1040450275608289415),(1412,12322934001327489499150),(1413,1044962121707339982),(1414,136902151110809),(1415,136904768725208),(1416,1121528813870358744),(1417,136905372664009),(1418,1121523315305513161),(1419,1121523865061171353),(1421,15503769705),(1422,16443408573),(1423,1121523865061089449),(1424,9187559539076260069576),(1426,1121530462130856089),(1427,1657386792259428431),(1428,6494033123002691993736),(1429,113810125045905),(1430,127558852731087),(1431,1121515068766748853),(1435,25995004526041467670028294),(1436,1842034374364004401),(1437,12987016787981905813536),(1438,819750800968704143),(1439,136902151209143),(1440,132506722107595),(1441,1121528812595175628),(1444,108207753123015370616922210),(1445,7379494858986439647366),(1446,127007486042247),(1447,1117024664487141574),(1449,106115489931417),(1450,12215238719),(1451,995414828620832969),(1452,8117531279314249793682),(1453,136904298659993),(1454,8892375600151817486536),(1455,136905372786886),(1456,1121520016837714127),(1457,1121523315305357481),(1458,10671497355),(1459,136904768422068),(1461,1121523863249158325),(1462,35063018219417648874618928),(1463,100615985504398),(1464,113810125013137),(1466,136353803935833),(1467,972895730904776839),(1468,1013428126947156118),(1469,34155622684767196247613472),(1470,94018647244934),(1471,968387729405624455),(1472,8264825958691867443232),(1473,11806461178467313950752),(1474,123709890822301),(1477,87421443268750),(1478,932356186829086859),(1479,8486322025257252274310),(1480,896312544523829383),(1481,96218408665226),(1482,936862535235526815),(1483,2454451367623817491130021256298518),(1484,74961702841851407526166680),(1485,106114684625049),(1486,106114214731921),(1487,106115020071065),(1488,106114483200145),(1489,106115221594269),(1490,576949579437753854169768378502),(1491,106115557032093),(1492,1049465169229701254),(1493,66498447057536491931697290),(1494,106114617417881),(1495,1040448076048335047),(1497,7933036814230610911367),(1500,113811198722191),(1501,127008023109798),(1502,9187559539074112348340),(1504,100949106403997718168330257),(1505,15975159617400802197518),(1506,118208171425926),(1507,98416425255046),(1508,7637740263872121651338),(1509,96218408771726),(1510,616566683599771424287880765639),(1511,8486470661088258187398),(1512,18438037404183536125165574),(1513,824254948606820487),(1514,1040432681274695830),(1515,968391031765778567),(1516,941366134929875078),(1517,1040445877024710791),(1518,12886392895),(1519,1040449725651321031),(1520,8523364149785366216838),(1521,72543814313632103021019278),(1522,977399330801049742),(1523,128107534688406),(1525,8486326528305781686415),(1526,15503319175),(1528,100615985488010),(1530,8486511180284925698087),(1531,123709555335325),(1532,123709555376335),(1533,1121520017039106255),(1534,136903963304031),(1535,1049465171377447046),(1536,12685041810),(1537,1035947225669755014),(1538,96217939026059),(1539,927828394320977935),(1540,1121515618052587615),(1542,111225898279992691517685777),(1544,12617969311018801094687),(1546,1657386792527921232),(1547,196819561537574),(1549,96217938968711),(1550,96217938993287),(1551,96217938993298),(1552,10671562899),(1553,1013422628717961364),(1554,12214329375),(1555,36574286174413571739844664),(1557,12886196287),(1559,788217355763310730),(1560,972895730300797075),(1561,96217938935951),(1562,100616455315603),(1563,12416573609),(1564,7969898747490334834823),(1565,1035937327380496551),(1566,968370137823658119),(1567,1080977169931051089),(1569,16443400371),(1570,1040449725315334291),(1571,1035929631335964806),(1573,69520060742900351029821599),(1574,126456051818550),(1575,136902151110825),(1576,15100256345),(1577,123709286916241),(1578,96768768532615),(1579,9187577558973266985127),(1580,9187559539074112323751),(1581,136905372336297),(1582,96768768704678),(1584,132506655137993),(1586,8486331036855224877224),(1587,7637780809464317075622),(1588,131957033476281),(1589,136904701239465),(1590,1013423729169260689),(1591,70124486651089690659840030),(1592,1121502422369714342),(1593,136349643120727),(1595,1117024664621293736),(1596,121510532145350),(1597,1117015867252736089),(1598,7896134288640320413774),(1599,5829855740962542395422),(1601,106115154436265),(1602,1080981022584717456),(1603,1103483076057931942),(1605,1013425378637856907),(1606,8597218685024632193230),(1607,96768768655499),(1608,101167352152230),(1611,132506252288153),(1613,128104850071694),(1614,128106460790951),(1616,132504104632497),(1617,106114953126033),(1618,1013430877001801935),(1619,123709488234700),(1620,68009899714159784504950952),(1621,8154438261760695328822),(1622,208914793332796),(1623,87421443252359),(1624,819751349247926335),(1626,1085481871218172070),(1628,70428415458710739180142726),(1630,132504104452159),(1631,9187577550725185020087),(1633,1121520017106133149),(1634,828762948898119827),(1636,69520208325863988520140968),(1637,136902151168176),(1639,100615985537171),(1640,75264635363083714307678375),(1641,103916198355110),(1642,101167352062118),(1643,75264635363083714307678358),(1644,7084252339176946802713),(1646,6789226072426199376019),(1650,100615985512601),(1652,196823789404263),(1655,515043509754858295831762706571),(1657,6789226074074862731402),(1658,8265069165717538734161),(1659,96217938968721),(1660,101167352037523),(1662,106115221487773),(1663,9150666051476381884584),(1665,824250001945411719),(1666,616566683636556808449707835536),(1667,824246153319178382),(1669,100617059295367),(1670,62266173752288553118916752),(1671,1085473625417834557),(1673,968375087236792473),(1675,16443400372),(1676,2250736989464842010634),(1677,1612355194636263494),(1678,113648177709826065356980280),(1680,15089576277628300705802),(1683,896317493198766215),(1685,101167351849095),(1686,136903225057464),(1687,8855148803289835233310),(1688,968375087236792467),(1689,1040432681274720431),(1690,1612355194636263462),(1693,8523364137141049614495),(1694,14497218655),(1695,1008885483583037465),(1696,36573585135081780064796704),(1698,36573585135079581041541152),(1699,792729753228730503),(1700,117658348617751),(1701,1085495067438088337),(1703,87421510344839),(1704,792320314938127972792055226400),(1705,1819518574713471015),(1708,8486213926217247629345),(1709,106115489980561),(1710,1085463728873529489),(1713,7895918079570966880271),(1714,222657614946376),(1718,224306882388040),(1720,828762947891437703),(1721,9150666051475844939918),(1722,1842038771873669164),(1723,96217939001489),(1724,233653469462570),(1725,932341891634380939),(1726,824255500577259655),(1727,87421711687819),(1728,14353233284986410025044),(1730,1121530462734844057),(1731,9187564043776405405867),(1732,123709555335313),(1733,1013428677441200273),(1734,123705595469969),(1737,1035951623716331725),(1738,136902151151773),(1739,123709555376273),(1740,1751930493697449994),(1741,1013429227197423769),(1742,7121240444704224657556),(1744,1049465169229701263),(1745,1013430876934668495),(1746,123709823328401),(1747,9187564043776405471408),(1748,132506252452049),(1749,1085495067438227601),(1750,136904298963161),(1753,10671595670),(1754,136904298856605),(1757,132506252443793),(1758,7896026205551489368087),(1759,1085495068646301872),(1760,1040432681274704047),(1761,75264672256597150561362087),(1762,9187559539074112315559),(1763,824242854582894726),(1765,1010267275345448851108805279782),(1766,7261399777570449922909246547361830),(1767,103916131229862),(1768,15101198493),(1769,68009973514662270045667467),(1770,136904298954956),(1771,136904298954897),(1772,1121528813467705501),(1775,108202661326189092844003375),(1776,2914725190629532516367),(1777,1121528813870096557),(1778,316941062728683098577054122001),(1780,131956428775520),(1784,316946805790553200696800821280),(1786,7600923328665922953231),(1787,435611611727694491975387501541289779003406),(1788,1121528813870317752),(1789,3579087224651779645480),(1790,6789217056979600720008),(1792,995412625906122888),(1793,8006828266634064593036),(1794,9187437916593593720982),(1798,98967926169768),(1799,85768416796703),(1800,1612345848115945519),(1801,113260301246479),(1802,131951059410991),(1803,8855364976073895190575),(1804,7600770206280807202849),(1807,1121502422369706153),(1808,864774697848676383),(1811,711654513232846881),(1812,9150512885652569923662),(1815,79167991570447),(1816,136349643186265),(1817,1116978477548707933),(1818,927827291655610446),(1820,1080949679992873053),(1823,136902151053457),(1825,711652313672720417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394387,get4 s2394387 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394387 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f44de8cb91381 0x2f3426b426991ca 0x14c429a82690a16 0x23940ff85570aaa) (w 0x32320ffc1a9031e 0x28844e0857f0a62 0x22fc6048821074e 0x6a647281a903fe)) (q (w 0x7fe40685691009 0x25a2134c8f10351 0x63c13480090152 0x6a40c7899f0352) (w 0x17c63fe88e48857 0x9a400489c90351 0xa5c05f4635831e 0x27cc31a80a70f96))) (q (q (w 0x9a4004818d13ce 0x6a40c786510f9a 0x6a40c7899f0856 0x2fe5108488814f) (w 0x17c464589bd0b0a 0x2394004818d13ce 0x29c0d4818f11e2 0x2bcc1e942698856)) (q (w 0x142c4cd84dd0932 0x29c21582690292 0x29e0d4818f11ca 0x224c2c18ae31351) (w 0x23940d4c4710ed2 0x9fc18b4269814e 0x2407e89d9063e 0x133c2f3843b00ae)))) (q (q (q (w 0x275c2208733136e 0x142439b872d0aae 0x2394238818f0a16 0xeaa18bc269014e) (w 0x155c2aa85351362 0x29c4728317130a 0x63c4ce426984d2 0xfcc39b43178292)) (q (w 0x23942c18557142a 0x3374156883e87a7 0x18dc0048601198a 0x2d0420084150b8e) (w 0x9a445f83d3031e 0x9fc3014415814e 0x2e416784050c6e 0x4fc0c581c10a82))) (q (q (w 0x10546dd818f0012 0xf4c28d85150756 0x23940538269117e 0x1c0c68dd28173) (w 0x145428d83ab0172 0x29c13488bf07a6 0xf4c28d89a911ca 0x23942c288e5014e)) (q (w 0x12ac47888c08173 0x23942aa88bf031e 0x27942aa8581059f 0x9a447280a70172) (w 0xf4e2c188e48173 0x26e42988c8d1429 0x239405383d30aae 0x2a4a20ac0b904d2))))) (q (q (q (q (w 0x2e413489e51372 0x29c20a847708fa 0x155c3c580a791ca 0x2e61e988e50aaa) (w 0x29c2c289f5169d 0x2e6472818f0172 0xeac05c851b1629 0x23941e985570aaa)) (q (w 0x8742c140b9814e 0x29c47280b904d3 0x1ed42b687e48173 0xeac1e28c78882b) (w 0xf4c2ab85551372 0x2e605c80a711ca 0xeac2aa89cb117d 0x2394238847708fa))) (q (q (w 0x126445e442b8172 0x8bc2858a690adb 0x29c21580b911ca 0x15ac3be45e7882a) (w 0x15ae40482971a5e 0x1f9c3da89fd0f1d 0x15ac4d1873b08de 0x24440aa856b920e)) (q (w 0x29c32a805d0312 0x239420a8473088e 0x5e421588090172 0xc7c107856a8be3) (w 0x61c07b80fd02aa 0x15040bc85f10012 0x2d3c2558439086e 0x63c32a8b611426)))) (q (q (q (w 0x119423980a7088e 0x2e445e842b1012 0x179c2c0841511ca 0x1adc05c40f791ca) (w 0xc5c07bc0f7082a 0x240c68540862f 0xb3c4788857093e 0xc5c07b80b9031e)) (q (w 0xc5e2c088e4859f 0xf942cc42cf859e 0x15541d583ef063f 0x29c47282cf0aae) (w 0x2f6442042cf8172 0x11c40c783ab0a2a 0xb3c232846b014e 0x29e07b88e50172))) (q (q (w 0x160207bc2390d41 0x11ac46c88e5014e 0x239405c82cf08ca 0x140c45e88e4814f) (w 0x10541e9881711ca 0x36f205cc8e50b02 0x26e469e418f8c3e 0x8e605c88e50aae)) (q (w 0xeac1f2857d18f1 0x2e4167c5550aae 0x2e640b823911ca 0x284c31883310a6d) (w 0x8e6472865109c2 0x1db21e9c52f087d 0x51c548441583ba 0x29c65587d68857)))))) (q (q (q (q (q (w 0x14de09b8cf68a5f 0x160a299c5330375 0x78c3b7456b9386 0x10543c3457d83b2) (w 0x23944d48582882b 0x14242c245e79a7a 0x14ba2f8c5e711ca 0x1f3211cc3a50472)) (q (w 0x19242ec85fd156e 0x185411c874911aa 0x34f44f783f30a86 0x7fc2f388e50ca2) (w 0xd9c65642398be2 0x179c5ab8d3c8a5f 0x8e647285830472 0x316a2f3c5b91615))) (q (q (w 0x2be42dc859b0456 0x8e44d585848be3 0x1b54417423991ca 0x17f611c84470546) (w 0x239230fc50d0b01 0x1dda167c239059e 0x1d3c34089a30546 0x111c32886150c62)) (q (w 0x17f43ce46358472 0x29c3c686350f0a 0x192c54089a2814f 0x1d243a788d50d02) (w 0x176c11c84470ca2 0xa241b08a448bfb 0x18c419083a1073a 0x111c32885db0bfa)))) (q (q (q (w 0x6fa2fec6150472 0x63400481470d12 0x18d605c88ef0a82 0x18d429e84d10375) (w 0xb3c18b850310ae 0x2e611c80b911ca 0xe841cf89391291 0xc5e35b8238859f)) (q (w 0x294231aca211385 0x166430a85691296 0x270c1f283ef0fce 0x15544f287cd0bb6) (w 0x111c2a188e50172 0x22c405c81ff0472 0x8e420c88e50aaa 0x2e605c873e83ff))) (q (q (w 0x8e447284710fd9 0x11cc05343ef8172 0xfbc11c88e50172 0x8e46cd80b8814f) (w 0x29c0ff88e50b02 0x7fc472858109c2 0x1f8c2fe83ee814f 0x23942c084e1014e)) (q (w 0x30dc1ae40a783fe 0x29e05387ee83ff 0x29c05c831717f9 0x2e605781c0814f) (w 0x5bc0ba82f30225 0xc5e2be84148473 0xfbe3c781d90f41 0x1f5220ac0a70d0d))))) (q (q (q (q (w 0x98c166456992da 0x8400e84dc8afb 0x196432d88188bfb 0x7440e3876e8ca3) (w 0x1e5c69f87bc8cab 0x158c3ff46879c86 0x1a865408cac8ac7 0x176c39787570bea)) (q (w 0x1e440e187b68d6f 0x7343c346d58f46 0x1a8635089a28e33 0x19f43cb81e30efd) (w 0x1cb61618c4e8cfb 0xd3605381fd0699 0x344a399c5c7163d 0x197c3fc473786a2))) (q (q (w 0x176c3e0465f8cb6 0x1c660e387188e7b 0x1c3a0cac3570329 0x11fc2c2470f8b4a) (w 0x1dbe1e3886c8e7f 0x1fd43d481c70f79 0xbb43fa447988f2 0x356c34342ed8cfa)) (q (w 0x1e240ec879e8cfb 0x354236ac6d50e32 0x7f43ba471986f6 0x4ec56b47878f02) (w 0xf3c10885a08f17 0xa9635d82a48f97 0x1aee40a81fd0fbd 0x273a3e6c65d1bd1)))) (q (q (q (w 0x58c0d047fd8972 0x1e7c0ee87709013 0x204c0ea87c29017 0x195632a880a901b) (w 0x6d20d8c0a70361 0x29c26341b5814e 0x15ee053857a898f 0x6ca2bbc0a70aed)) (q (w 0x29c0db41b3814e 0x202e053886a836f 0x15d22bcc0a70af1 0x29c2654575814e) (w 0x133605384cc8997 0x21e2264c0a70991 0x29c2184815814e 0x10ce05384328863))) (q (q (w 0x249a21ac0a70869 0x29c4874817814e 0x20ce0538a04905f 0x280a41fc0a713ed) (w 0x29c4214841814e 0x211605388449087 0x1aaa1c4c0a70711 0x29c3b246ab814e)) (q (w 0x212e0538a2a8ecb 0x195a429c0a710c5 0x29c0064657814e 0x215e0538a7e801b) (w 0x2b121dbc0a7076d 0x29c4244861814e 0x218e0538aa29093 0x1ac2428c0a710a1))))))) (q (q (q (q (q (q (w 0x29c57a46b1814e 0x21ae0538a4090cf 0x1d623adc0a70eb5 0x29c3aa4759814e) (w 0x21e60538d448eab 0x1d9a442c0a71a81 0x29c4134767814e 0x229e0538a4c904f)) (q (w 0x25ea13ac0a704e9 0x29c6f248af814e 0x1ad605386b49163 0xb245fc0a716f5) (w 0x29c443402d814e 0x23060538a94910f 0x2172465c0a7129d 0x29c440485d814e))) (q (q (w 0x1a4e05386929103 0xea466c0a71459 0x29c028403b814e 0x476053811c80a3) (w 0x17ba469c0a71be1 0xd5459740a7814e 0x236638084ca8bdf 0x63e3ec818f0f65)) (q (w 0x142c23887f31479 0x23960138d268fb3 0x15fa473ccc91485 0x7c10c48f19386) (w 0x11dc4e18dd491e7 0x2c4c478447d88fa 0x11f623e89ab11f7 0xa0a483c9c30b01)))) (q (q (q (w 0x1df2486c2811b42 0x21c0da490f9ac6 0x247e1ff88b2923b 0x345a403c8070865) (w 0x248e52b8df905ea 0x1b92493c0690345 0x1f1a27ac4f509f6 0xe4419082891b82)) (q (w 0x341238cc3930e32 0x321c31e425984b2 0x15c0cb492d868a 0x323c12c89109263) (w 0x26c2214259841e 0x251620f85849273 0x126a16bc2d71a61 0x103c2fa449b8286))) (q (q (w 0x1154385872f0af2 0x11560a58b76881f 0xb324a4c0930865 0x134c31f494b81aa) (w 0x253e5f385ca929b 0x10c46b6804b0cf1 0x8c444d495b8af2 0xc003814e92bb)) (q (w 0x129407686dc92d3 0x4c10f8bd081db 0x9e413b80e90092 0x11bc34281b50366) (w 0x994508401385c6 0x1d4c4cd426594d6 0x8a456844a5800a 0xe5400983928dbb))))) (q (q (q (q (w 0x39c0d840138db2 0x37da073c11702ba 0x15d23a9c6d90d0a 0x198c2748853113e) (w 0x35606a81aa8aeb 0x6dc4b6c46f0d55 0x25ee556803a836f 0x66e2c0819b02dd)) (q (w 0x1aaa4bec0071511 0xdec45f49898db2 0x244c14b881e917f 0x72c3c8481f835a) (w 0x1bae37584329227 0x1ee220807b00c5 0x16824c5c3a9093d 0xeb44a4498d841e))) (q (q (w 0xdd46d688f89337 0x23e44de84770b06 0xdd223bc3750cbe 0x23e432f847711f6) (w 0x197c6d4837491f3 0x23ee13c87c68cbf 0xdd423b865f0b01 0x96c0f9437591f2)) (q (w 0x18f417889f908ef 0x15a63c685688cbf 0x2b6a47ccc530b05 0x2140d9499d882a) (w 0x1fac45787d2933f 0x26264c483909343 0x1cba4d3c0051a05 0x294a4d5c5f7082a)))) (q (q (q (w 0xa8c2fa431f863e 0x26743408876935b 0x1c0426648778cae 0x272614a899c938b) (w 0x167a357c6af1095 0x11d430049cb875a 0x325c5c280ce93b3 0xcc09c889c93c7)) (q (w 0x3360668e02913b 0x2daa089c4bb0225 0x1cac32b42f185e2 0x196c20a8a2e93cb) (w 0x23cc14049e78bb6 0xffc5d742818506 0x23ce23484410886 0x1cfa4f9c4610af1))) (q (q (w 0x19a44e449f58a3a 0x27de227857a9393 0x1a9a4fcc2a313f5 0xcc442246a7844e) (w 0x10e021867293f7 0x5ea4fec0a30885 0x5ee0d981b5024e 0x9e20bfc0eb02fd)) (q (w 0x139c3724a039c2a 0x8c47064a0589c6 0x25b64b681b2941f 0x286e32e854d10cd) (w 0xecc46cc8d910a5 0x94c1738950943b 0x39c0ae82250016 0x5760da815f072a)))))) (q (q (q (q (q (w 0x104a112c6150eb5 0xb9e220844307ce 0x16144e1851b0ca1 0x27b41ba43e78b06) (w 0x254628d85848eb7 0x212a0aec15d0721 0x3342515c3751856 0x3622516cbbd151e)) (q (w 0x27942eb4a2f85ce 0x1fbc19587e28baf 0x9e434286aa93cb 0x36944fa89a89463) (w 0x71c3d749a99b12 0x38843fa4a3b8ff6 0x1db41988784947b 0x123e1f6848e9483))) (q (q (w 0x7bc522c3f30b95 0x1ed2523cbbd0c76 0x104420b4a498702 0x105e09c8dc68823) (w 0x26ba2e1c5c307f1 0xfd60b6817107ea 0x1d9a4d7c81b083d 0x73451e4a4d889e)) (q (w 0xe6e1cd87970f7a 0x1db2528c589101d 0xa544d14a5f89d6 0x2e1448c8dd494cf) (w 0x1f0439e85f294d7 0x29b61bd87e28e7b 0x1df63c08a1d0ef9 0x29e61ba8a6d10a5)))) (q (q (q (w 0x29fe61f8cf51021 0x2a9215dc2bb0741 0x114c2194a8186ea 0x2a261f086dc950f) (w 0x18fa548c4731b69 0xe82549c3510a3e 0x29240db4a95856a 0x27440df41b7835a)) (q (w 0x27464ea80b31132 0x13ac524c11f0995 0x27464e887b4952f 0x2646004853f1321) (w 0x8c0044a9b8806 0x2cc54d896a953f 0x2cc4f5889892d7 0x2e4a4b5c96b13d7))) (q (q (w 0xa1254dc403153e 0x25ac14180611322 0x1ed44e889eb0166 0x25ae1bf87c70fca) (w 0xec0df834b02b5 0x165c4e9415b8ca6 0x1b417882170596 0x17c45681ef1b9e)) (q (w 0xe843f280090306 0x56c0a287e9167e 0x194c01d834b15ba 0x56e46d800880bf) (w 0x17c0a2813f0fca 0x194c016805f0376 0x1ed43e387d314da 0x25ac3e9405f92d6))))) (q (q (q (q (w 0x3dc12c85ce8597 0x26f431f4259841e 0x2646001851692d7 0x145a4e8c0b3037d) (w 0x2fc444c805d1222 0x274405981450292 0x1f94165805f0f6a 0x23746e78b3e80bf)) (q (w 0xd2c48a87e518ce 0x6b461586530076 0x9fc54d42cb80be 0xd2c66882f915ee) (w 0x194c615803b197a 0x300c4bd4517922a 0x110c28b8143174a 0x9f410780230882))) (q (q (w 0x334417c8af704fe 0x30ac01d8cbd0696 0x300a28bc9150ca6 0x22f4590892b09a6) (w 0x9fc15a85171a5a 0x8c30d82f915ee 0xec1a58cd1041e 0x30ac65e89150ca6)) (q (w 0xd2c165820f177a 0x24543f28cbd0076 0x17c0d686531856 0xb2e02f83810fa6) (w 0xc6a28bcc2500bd 0x335c5ea831d1b86 0x145c48a803b0696 0x6b46158cbd0596)))) (q (q (q (w 0x28b202fc65300be 0xb2e01d834b041e 0xb2c28bccd3167d 0x2cfa165c03b0696) (w 0xec11581f304c2 0x25ee665803a8ca7 0xec1a586530741 0x7bc211803a8ca7)) (q (w 0x110c22389aa8847 0xbc414485a30b2e 0x274601d8b3f13ba 0x274e2398a2f0a55) (w 0x85c21189d11022 0x1f1c016865303de 0xd2c5de44238046 0xd2c1058aa08ca7))) (q (q (w 0x315c17c865293a3 0xc541a589d1118e 0x1ea40e18816862b 0x4bc2c187970f7a) (w 0x34421e80090826 0x29c41f9859713ba 0x85c17c82f106da 0x4543e3802d03de)) (q (w 0x26c051807d0046 0xec2118315167e 0xdb613081f281a3 0x344211ca610742) (w 0xec1a58315167e 0xc561a5851681a3 0x25ea068c0d10076 0x371410581f304c2)))))))) (q (q (q (q (q (q (q (w 0xc6c18e8b3f05d6 0x346068803b0696 0x145e1d0822b1541 0x231e2398a651215) (w 0xe8453082eb06d9 0x2cfa1b6c34b167e 0xec165834b0aa6 0x32fc2ab8a008aa7)) (q (w 0x298413081f305f2 0x1ffc2a98b3f0742 0xb2c3e3802d01a2 0x34602f803b0696) (w 0x231a165c65b1005 0x19c28d82f10b2e 0x2cfc1d08d890846 0x1f34638834b152a))) (q (q (w 0x19441b680d10596 0x81428b406781a2 0xd1c0338cd5068e 0x34632880d0840b) (w 0xb2e1a58a8f18ad 0x31c449682ef148d 0xb2e1a586530596 0xb2c6e08397167d)) (q (w 0x3441a58aa10696 0x372033c067040a 0xaf40f980d18682 0x11c44498583083e) (w 0x376033831511fa 0xd2c0688a750741 0x37603380dd0076 0x2bdc0f98de311cd)))) (q (q (q (w 0xe82102ca750696 0xd2c1028b3f00da 0x7c10e8a28840b 0x11c4449858305ce) (w 0xb2e102803b11fa 0x110c00f8269042d 0x11c41658dbf0d9e 0x374102803b11fa)) (q (w 0x30ec52c40dd80ce 0x4644874205842e 0x228406e4119810a 0x196440240dd80ce) (w 0x1b453a42178076 0xd2c4508b3f0742 0x37410bc067042e 0x14d4494898481bb))) (q (q (w 0x1b3c10789d70b9a 0x7cc1a58dbf1236 0x23f415b8341068e 0x85c1d0834b0076) (w 0x19e03380dd056e 0x25e206ec59714b9 0x85e001887117e2 0x25ca165c9a30f81)) (q (w 0x15da1a0c0b10796 0x64c021434789d2 0x247406380e90252 0x180a021ca6f010e) (w 0x24e448440c78b8e 0x64e14a87ec81d3 0xb0616083570731 0x1e8c3db81c50ef1))))) (q (q (q (q (w 0x11ac4a8436d8caa 0x107e1a189fe872f 0x217a211c005179d 0x199c4f9451786fe) (w 0x154e33389f68a37 0x1dba028c66300a1 0x19644e34597874a 0x103e333840e8b8f)) (q (w 0x17a14fc665053d 0x40426d4651972e 0x194e02f86aa8203 0x3a208cc1ad0231) (w 0x196c46040e98006 0x199632e88cc8cc7 0x5ea334c6690e31 0x199c465417b8702))) (q (q (w 0x29e33580a68703 0x4a335c65b0d6d 0xdec3a9401386fa 0xb8632c82e086f7) (w 0xe4a1bec65d12b5 0x14235bc38506ea 0x198444340518c46 0xd361bf834c8cc3)) (q (w 0x89207cc0f90201 0x199c46941018cb2 0xdfe0a184a4844b 0x1296339804511fd) (w 0xec32cc6590fdd 0xaa442d839e8077 0x3761f480dc8ccf 0x334428a8ca907cd)))) (q (q (q (w 0x7bc06882f914e2 0xe843ad87cd115a 0xec1a58191167e 0x1b3e32d87ac87cf) (w 0x1d6c11581f3051a 0xf9c01d834b0742 0x1b3c1468c908e33 0xec1a5871907ce)) (q (w 0x195c2148734851b 0x32a467743e791b2 0xf9c3dd81bd032e 0x2404146807d0126) (w 0xfcc03385a30512 0x1384175831b022a 0x2a843e385150a16 0xbc40688c5719a2))) (q (q (w 0x9840f982f914e2 0xec59f834b0742 0xbe466887c71462 0x9840f980d103ea) (w 0xd2c1d08289167e 0x277a033c28d0076 0x65c65489bd0842 0xfcc480891511f2)) (q (w 0xbe4538851505e2 0xd2c1d0826103e6 0x1fb2175c03b167e 0x334455082eb00ce) (w 0x7cc06882f918ae 0x2cfc1a583a104c2 0xd2c1d08e1f0076 0x34ac5c940678076)))))) (q (q (q (q (q (w 0x1f1c01687e881a3 0xbae033828d005b 0x34cc5ea80d1178d 0x34601d834b041e) (w 0xbbc4968a450c75 0x3441a58bbd1906 0xbc601d8c7105d6 0xd2c62b8a8f18b1)) (q (w 0xbac178803b01a2 0x212450d80f481a3 0xbae18a803a81eb 0x9fc11582f9106d) (w 0xc540018c571452 0xec1a58b3f0742 0x83c01640d181a2 0x19c14680d105d6))) (q (q (w 0x19e665803a805b 0xb0c0f9806d167d 0x19c01d802d057a 0xee15b83a0805b) (w 0x19e42480c91065 0x1fa2036c5430a81 0x13dc3cb40c984ce 0xcec3f740d19c4e)) (q (w 0x1c05b422b8f1e 0x114443340b7800a 0x69c23c426783a6 0xa3640687fa84ff) (w 0x29ca15ec9e50fa5 0xec2175cc2b005a 0x38a41a442f18262 0x20044018793100a)))) (q (q (q (w 0xc5603e888885f3 0x131a1a4c3670f41 0x2e7c345434b8766 0x2d721f3c6870763) (w 0x1dfa210c4b31036 0xc443d487f503ba 0x1fe422787f08623 0x145625987fc89ef)) (q (w 0x6fa367c44f0fd9 0x31a38cc133002e 0x1f4441340c78566 0x15ec2258d6c8e6b) (w 0x95433a45778aee 0xe44111864f0c9a 0x20b44d842238726 0x279a12ac3bf12ea))) (q (q (w 0x11fc535464d8c2a 0x27d420947539b6a 0x1d6e6368d891b4a 0x362a3b7c9f50ad5) (w 0x1e5e48c8ca71372 0x2c423ddc7d911e1 0x36223e6c5b90842 0x1ff632a86d50a3e)) (q (w 0x346a401c3511b09 0x176c60a480d8766 0x1a343418042905b 0x10e32b8853104e) (w 0x1a360ba82f302dd 0x1eb241bc4470b0d 0x26b20e3c7c1038e 0x139c2a3485b88a6))))) (q (q (q (q (w 0x174a41cc5791072 0x1642203c407081a 0x284210fc229043e 0x1ea2114c88b0836) (w 0x13a4424440d83b2 0x16465c285828837 0x357460e812d16f9 0x10d2096ccf71aee)) (q (w 0x258c43844358de2 0x8ec1fb47a98622 0x1e0c0e887c08477 0x278c48943f78ff2) (w 0x278c3b6485f8ef2 0x217e42f81cd03a2 0x221e22881e51091 0x22260c28d4f12c5))) (q (q (w 0x222e0168a990735 0x2e2450c02d0fc5 0x21400940b9828a 0x12ac0b748c18526) (w 0x17341f98892918f 0xb410b43f38b92 0x1e0c04287c0842f 0x232e3e8899c8b9b)) (q (w 0x23363ce81cd0f85 0x234e058800317a5 0x35c2473c8c10d55 0x12f41d548f186a2) (w 0x14840b98d2d0c7a 0xd4409c820512e6 0x824109801f11a6 0x9e4788019004e)))) (q (q (q (w 0xb41ba81931339 0x110a102c3210f8e 0x1ddc04f88e591ca 0x32c424880b088e) (w 0xdd43f6878f0fd2 0x1f1c53c889f004e 0xb4212805f11a6 0x212422388e49017)) (q (w 0xb41ba842500be 0x2284102880a91cb 0x816212805f11a6 0x1ed440b808b02b9) (w 0x1e3c3f480cb1a92 0x159c34a86ab0db2 0xb41ba87e90f6a 0x17c46987c71142))) (q (q (w 0x1322045c027084a 0x1f4472415d8e02 0x32c6a487b5036a 0x9c212805f0fd2) (w 0x1152045c08b0642 0x35f43e846958a16 0x1dbc36a480b8512 0x17c1a483750726)) (q (w 0x11cc6e88473084a 0x15fc3f98a348edf 0x22d42328dd491cb 0xd2432a839291e3) (w 0x1dbc47888e50ab2 0x228454c86ab0db2 0x109402f802d06ea 0x160c29a8a348727))))))) (q (q (q (q (q (q (w 0x202c05887d08cab 0x22841c9865508e6 0x364c2aa8b428727 0x1a541c987d9130a) (w 0x744b24393969a 0x214c341808a8cab 0x9c445802d06ea 0x22e212805f0726)) (q (w 0x28d4045853f0171 0x28d41ff8b028117 0x1152045c08b08aa 0x2e604584671606) (w 0x1fa234ac0cb0fd1 0x9c44586951092 0x17c04584470172 0xe4c0168375084a))) (q (q (w 0x111c4ca8a348117 0x1154287814b17ae 0x21240458393040a 0xb41ba842500be) (w 0xe4c102845509c2 0xffc5d940b98116 0x2c0c0a58bd708d2 0x22c49543ff88aa)) (q (w 0xffc1c984550796 0xdd421286528d2b 0x2bc3de88c1005a 0xdd41ff877f0d2a) (w 0x1f1c1c980b9005a 0x22c1c9820511a6 0x9c445408b9142 0x2eca013c3930116)))) (q (q (q (w 0xf2c43684690822 0x4e45eb8031013e 0x2e61a18dfc8117 0x42c0b784b301a9) (w 0x1cc13080db08d2 0xf0c29140d59652 0x227401b80290216 0x2e406a81f30412)) (q (w 0xc40458a9908f2 0x9c0168217013e 0x12c446340298272 0x22e0a589ba806f) (w 0x323a014c0291115 0x92c49d80031752 0xadc62d828104b6 0x26a423c409f91da))) (q (q (w 0xb405cc36d0daa 0x52e4fa890681ab 0x26d2021c2a30085 0x21dc43c420583de) (w 0x82614a838514da 0x85e2a284f30ebd 0x185c42284a90c91 0x1b441c788750dca)) (q (w 0x17cc2d784150eae 0x22da1a1c4150e5e 0xcd619a83390c56 0x35d21bac1390a59) (w 0x85c6b685b11566 0x1cbc192844f0ebe 0x1d1c31685af0eae 0x366c2c04217882a))))) (q (q (q (q (w 0x218c3e0438f8b06 0xf0e4b983aa8727 0xf0a1ffc50b0b09 0x2bf41e843c38792) (w 0x238461743d1841e 0x12ce4c98411837a 0x365463580df03e5 0x96c6f1890c8a47)) (q (w 0xae01580828a5b 0x20e5748da9194d 0x33e64b89c3019d 0x24922d8c1851129) (w 0x37e4521863d01f2 0x18ae4a2858281f3 0x19261d984e90995 0xc2a329c27d1275))) (q (q (w 0x113c50d46958662 0x13c62788a488edf 0x9c2173c2e70b09 0x1314219427183da) (w 0x9942dc831e8fa3 0xba617488ce9017 0x21d44f382e51311 0x16e46c342e59672)) (q (w 0x1b6c279883290db 0x117422b81eb1aca 0x1b445c1829f0532 0x3274221429f882a) (w 0x166222bc603050a 0x21de50885b90872 0x21e64d788a31709 0x1db20d8c4a50361)))) (q (q (q (w 0x2c4c3dd44a58526 0x21c403891c8f77 0x2fe20c80be900f 0x184220cc73f1385) (w 0x504004473f81d6 0x152a0a0cd7f0856 0x10ac5e2488b83e2 0x74c409489d96ca)) (q (w 0x205a451c7c30f0a 0x19743f448b79c5e 0x196c23e87ec8cbb 0x16da32cc65d0cb2) (w 0x46c3c7465b8e3e 0x230662184da8cbb 0x1602463c4710881 0x375a467c585017e))) (q (q (w 0x21c03248e59b5a 0x187630e82fc80cb 0x22020a5c51f0295 0x16bc22685f7071a) (w 0x113632c84150e5e 0x23b632c809312d9 0x6b451e80df01a1 0x23e615a8b0c91e3)) (q (w 0x23f63f28a4d0fd9 0x24063c081d10fed 0x26aa429c65910a5 0x7343b649098cb2) (w 0x7443c4490b8ee2 0x263a3c4c90b03c6 0x1964021490b8cb2 0x100c576806a8087)))))) (q (q (q (q (q (w 0x1e1c044885480d7 0x243e63f87c2921b 0x15ea1cac6590729 0x1964318457b8cb2) (w 0x18b632c862c8c63 0x17d2317c6590c5d 0x196432745f58cb2 0x17ce32c85f28c9f)) (q (w 0x15e2325c6590c95 0x19641c845798cb2 0x17de32c85f68723 0x20ca40bc659102d) (w 0x196442148338cb2 0x1bd632c86f49087 0x211220ac6590829 0x196421748458cb2))) (q (q (w 0x1aae32c86aa885f 0x212a3b2c6590ec9 0x196432b484b8cb2 0x215e32c88568caf) (w 0x1b12424c6591091 0x196442846c58cb2 0x1ac632c86b090a3 0x219a489c6591819)) (q (w 0x196441348678cb2 0x229e32c88a6904f 0x22ba13ac65904e9 0x19641c148af8cb2) (w 0x22ae32c88aa8707 0x25fa458c6591161 0x196468e49158cb2 0x217632c885c9233)))) (q (q (q (w 0x1a4a440c6591101 0x196408e46938cb2 0xd3632c834c823b 0x2672009c6590025) (w 0x19641bd491b8cb2 0x249632c89a086f7 0x175a494c6591439 0x19641a345d78cb2)) (q (w 0x6de32c81b6868f 0x1df246cc65911b1 0x196407a477d8cb2 0x1cf632c873c81eb) (w 0x1aba033c65900cd 0x196439a46af8cb2 0x24ae32c89888e6b 0x27ea42dc65910b5))) (q (q (w 0x19642bb49398cb2 0x20e632c88388aef 0x239a111c6590445 0x196446548e78cb2) (w 0x99e32c82669197 0xd0a104c6590411 0x196410b43438cb2 0x221e32c8886842f)) (q (w 0xa7a172c65905c9 0x196420d429f8cb2 0x189e32c86268837 0x23ea32cc659116d) (w 0x301c50147738ee6 0x4f428988c0916f 0x1cde1a886a30e6e 0x6ec05181810621))))) (q (q (q (q (w 0xde43f14181837e 0x7b60f6893c86f3 0x35dc460c50b119d 0x23ee194892a919f) (w 0x7ca49ec4150e8d 0x15e24a2c2b10556 0x23ac0044951888e 0x16246bc48eb987a)) (q (w 0xadc319495b8cae 0x2f74602809f12e2 0x27e175835f0c52 0xadc6478ba91275) (w 0x1752314c003005a 0x27c32b872b070e 0x1742a083a9093e 0x282c2f585e9000e))) (q (q (w 0x8fc2ec824b0492 0x150204fc04704be 0x97c50585eb1316 0x33fa2eac05d000e) (w 0x134c51185f9125a 0x263407b828515f6 0x164003820f0dc2 0x343a269c25f0492)) (q (w 0x9f443645eb8642 0x24f431745f98ed6 0x1cae1c282bc8c67 0x18ca329c6530b35) (w 0x21bc3f786150e56 0x18bc2f5864a8c67 0x105430a88250eae 0x17ae3f787e30eca)))) (q (q (q (w 0x18cc2f581bd05d5 0x134c2fc86530b46 0x11c2ec85e90baa 0x92402c805d013e) (w 0x11e12f824b04be 0x1faa02cc8510f55 0xe7c1b5409f90a2 0x2a242f9424b8512)) (q (w 0x8d4138425f8bea 0x1f43a542718b96 0x1fac70887d289a7 0xd7e1af82ea8bab) (w 0x1fb43f482250fc9 0x17ae05687c68bd3 0x18ce1d5841d122d 0x12dc0a880cd1755))) (q (q (w 0x6ec31983a90a06 0x15644f78583037a 0x2e9c1cf40cd830a 0xac4050828482a3) (w 0x7400442b1840e 0xdc613083708e57 0x21b60f98ca11735 0x21a40adc8a902b5)) (q (w 0x32942c0486f91c6 0x15842358ca6922f 0x2fda2b0c917170a 0x22ba48bcdb516c2) (w 0x7843f4492d8112 0x22ba0f0c7e30f42 0x276c3da493d810a 0x25b61238d7a92cb))))))))) (q (q (q (q (q (q (q (q (w 0x1f8a4b9c28f1b99 0x227c2bc497b9256 0x1fec40983950dae 0x5c411b8e008daf) (w 0xf9c438497f8976 0x2626274866087cf 0x262e0018bdf0429 0x10324c7ca250fd1)) (q (w 0x33643fa41e783ce 0x1ef20f3c78f03ce 0x77c3bb440d9c4e 0x1c8c21741df8f42) (w 0x168c577864a9327 0x1c443408b270bb6 0x7ca386c70d11aa 0xcc0b647119936))) (q (q (w 0x1fa406585e88067 0x267652f877e932b 0x37e452b82f503e5 0xe424d0c2b3055a) (w 0x271442949a98656 0x2aa42f38b129357 0x26d66108410935b 0x212a4ddcc1d1185)) (q (w 0x256a4e2ccad11aa 0x234c02849c78bb6 0x277e1908c9093a3 0x24f24f2c7b10239) (w 0x23240aa4297852e 0x27ae04d8008927b 0x11a421f49f390e2 0x27ac22249f58136)))) (q (q (q (w 0x27ae268845501f6 0x205a4fbc4470be9 0x21c24fdc42500be 0xb408a89fb17f2) (w 0x1f43da89eb09a2 0x1ed408a89fa93ff 0x68c1b649fb80fa 0xb402b804f13f6)) (q (w 0x27fc25684b113d6 0x134422a80fb0012 0x27ee042881693d7 0x11544cb89eb0889) (w 0x31ea22ac0fb09a2 0x1bfc264811908e6 0x234c3e388170eca 0x53c01386550fce))) (q (q (w 0x124408a842500be 0x105c22a87b501f6 0x53e1e9857e8233 0x1e241e9c4731ba1) (w 0x2220bc39b0daa 0x228408c84170272 0xe3a08cc02d01f6 0x27cc22241398ab2)) (q (w 0xb420180d50272 0x1f422244178006 0x454212805f102e 0x100c3da8969082e) (w 0x46622a80fb0232 0x109402f89ab0fcd 0x13541d68491022a 0x14ec22241198232))))) (q (q (q (q (w 0x3ec0a9801d004a 0x38443c044178232 0xd243f144558eea 0xe4c23087bc8693) (w 0x1e3a1c9c7710f82 0x1caa32ac7b5039e 0x168c363472b81f6 0x135439584448d8f)) (q (w 0x1b1c3e1472b882e 0x23dc484858903fa 0x1f044278d2f0f7e 0x1b1e3d987710f7a) (w 0x168c35886410f09 0xa5c22a85891a6a 0xa5e0fe87650e36 0x20442e681d30369))) (q (q (w 0x22ec14b45cd8f06 0xa5e35586cb03fa 0x1e0440781d313f5 0x190414b87d28c83) (w 0x1cbc34186c70b9a 0x1f1c5f0841510a6 0x1cac00189f5171a 0x454212805f05b2)) (q (w 0x135426881190922 0x46629d84170932 0x110a14bc0fb1771 0x105c26a82970ada) (w 0x22f40a742978232 0x362405a414f8932 0x134414b814f003a 0x2d608c841709aa)))) (q (q (q (w 0xe3c2c284ad1179 0x2d426a80e8852f 0x46420b856d082e 0x12b4055814e895b) (w 0x134426a8119016a 0x257416640b5882e 0x135426687e68233 0x53e2488115075a)) (q (w 0x53c222801d11d1 0x109402f88530e02 0x7629d80b501f6 0xe7205acba11431) (w 0x144426b40fb9012 0x54c00e806b077e 0x53e0168003029a 0x62441880711241))) (q (q (w 0xc0a6815302ca 0x8cc1d04165805a 0x8ca20bc1770467 0xb4001814d02ce) (w 0xc0a6816719fa 0x27844474167805a 0xc0a6816702ee 0x24920b3c165005a)) (q (w 0x3ea256c7c71316 0x1c4256405580aa 0x3ee124806280e3 0xa24085805500e2) (w 0xe6408481f3055e 0x9e202ac02d02c6 0x1bc4342843310aa 0x152038c8530d56)))))) (q (q (q (q (q (w 0xabc3e380bb180e 0xe644f681f30582 0x4240b1814f02a6 0xb4001814d02ce) (w 0xfe41d6807080ab 0x8d60168289046a 0x92635d826f103d 0x22dc492839308aa)) (q (w 0x1a143b2871b180e 0x8f42d182eb0d56 0xc016821b046a 0xbac3e38c07174e) (w 0x86e2c08a7f0916 0x2e9c10d83c50b85 0x3ea10dc5810916 0x2ec10d83ab0802))) (q (q (w 0x53c0a9819506de 0x42c0b0816302ca 0x2e9c0168003029a 0x59c02a819d033e) (w 0x58c02a8ba7144e 0xb4001814d02ce 0x664447841680ab 0x1ed205dc36f174e)) (q (w 0x1540bc8115036e 0xe7207dc02d0fa6 0x58614182a9111e 0x5843e38c0701f5) (w 0x15c02e814f0176 0xc0a6816500aa 0x2ec5a980b5005a 0xc0a6816500aa)))) (q (q (q (w 0xc0a68a77005a 0x24345e14055805a 0x68205ac2750d56 0x47c34a40bb8212) (w 0xe8461b81f281f7 0x53e481814d93ba 0xe7414483610c4d 0x18ba0b0c3210742)) (q (w 0x14744e14163860a 0x59e2678c0282cb 0x21920a6c0df0299 0x6920ccca69003a) (w 0x246a0c3caed030e 0x2afc4db419d83a2 0x86e2858198833f 0xa1211ac1351b65))) (q (q (w 0x206c459423d8566 0x140c42c426f8332 0x348213ac3c90332 0x81c11e4117822e) (w 0xb0623d8600847b 0x161a0cec2a30339 0x72c3db43058ab2 0xe4e3c487910ef2)) (q (w 0xeb41e486f50fcd 0x1aac04980128733 0x23b40248d988127 0x163c1ed862c8803) (w 0x1f1401d44178b56 0xe8423e81fe8077 0x7fe15b802d13ba 0x7cc1ae852d0a49))))) (q (q (q (q (w 0xe7c4ee83a103da 0x2d5401d802d056e 0xb45aa403b805a 0x225c6108cb086bb) (w 0x1dda22ac02d14e6 0x17c14482b51226 0x1a041d0803b0fda 0x1694198862f0e9e)) (q (w 0xec3f687ef0c2a 0x1fac3c7802d0fa6 0x126425a8a388917 0x9c2256cb1d074e) (w 0x12b431e863b0a1e 0x9c61af805f084a 0x1c342a681db0af1 0x1e8446787e9089e))) (q (q (w 0x9c43e585231186 0xec3f6805f084a 0x1e3c1af802d14e6 0x9c61b0835d08aa) (w 0xf143f484e1120d 0x20942cc89570c62 0x192c613875d0b46 0x1fbc24586150662)) (q (w 0x1fb41b085db04e2 0xd7c01687d30076 0xe741ae84550f1e 0x23745aa427186be) (w 0xff41ef435d805a 0x132c30383af141a 0xac2c084e10992 0x1a4437e87270fd2)))) (q (q (q (w 0x1cbc2a185510a9a 0x268c3988b6d0e76 0x9c43f3811f0bb6 0x17c229802d0fa6) (w 0x1e840eb803b0fda 0xad41ae87771746 0xe741d083610512 0xae016878f16aa)) (q (w 0x16042d18b270fd1 0xeb42a18b4f0b32 0x235434084f1156e 0x1d243a787eb0dfa) (w 0x153c2e386510e8e 0xec3f6805f0fde 0x9c43f3878f023e 0xac190802d0fa6))) (q (q (w 0x16fc634890686bf 0x2c2c587858688ab 0x224222ac455063e 0xa02245c78f0196) (w 0x1e8424587e908aa 0xe7c1b7825b06c2 0xd541ac835d03e6 0x17c21285db06be)) (q (w 0xb401d87ed16aa 0x26d2015c02b04e2 0xb45aa802b1376 0x342c461402b85d6) (w 0xde43e98c2b0966 0xae01587e310e6 0x267201dc34f1135 0xac07a806708a2))))))) (q (q (q (q (q (q (w 0xac20d880480bf 0x9c6015885284b7 0x1052175c02b0d55 0x13ac2bd434f8056) (w 0xd7e015884886bb 0x135c04d89b9091d 0x20421bcc445087a 0x1f041fb81d51b1a)) (q (w 0x144c11743f78ff2 0x25043c144158332 0x11640e481c51022 0x210a22ac7ad0f82) (w 0x10a442444598056 0x286a245c02b11b2 0x80433b448f8056 0x4ac50f830d1aa6))) (q (q (w 0x7343cd44ad8056 0x12d6015884a8967 0x133e1ce8195174d 0x23ea1fbc3f70965) (w 0xac41944b38056 0xac0fe80fa89a3 0x140e015870889e3 0x9da13cc02b04f1)) (q (w 0xac13d42778056 0xe56015839484f7 0x6d228ec02b0d6d 0xac0d941b58056) (w 0xc2601583088367 0xe42185c02b0615 0xac40a43918056 0xc36015830c8a47)))) (q (q (q (w 0x20ba296c02b102d 0xac42045518056 0x16ae01588448b0f 0x1d7a1c4c02b0711) (w 0xac3b245bf8056 0x171e01586568b87 0x2e0a2e6c02b10ad 0xac46246078056)) (q (w 0x190601586c48c4f 0x2142328c02b10c5 0xac35846578056 0x1a5601588668d23) (w 0x2e02355c02b10d5 0xac3ac46b18056 0x1aee01588848d6f 0x209a362c02b0ecd))) (q (q (w 0xac48546c78056 0x1c2601588a68dfb 0x1982386c02b1161 0xac33146618056) (w 0xe0601583808cc7 0x2202393c02b10b9 0xac332472b8056 0x89601582248ccb)) (q (w 0x2472053c02b014d 0xac33447318056 0x15d601585748cd3 0x39a3a4c02b1235) (w 0xac50140e78056 0x40601581008e9f 0x279a3acc02b1251 0xac2eb475d8056))))) (q (q (q (q (w 0x1d7e01588d88baf 0x3d23b2c02b0ef9 0xac03340f58056 0x1abe01586ae80cf) (w 0x24aa39ac02b0e69 0xac49c47678056 0x88e01582228efb 0x27223cdc02b11cd)) (q (w 0xac46547ad8056 0x99e01582668f8b 0x24223e5c02b133d 0xac1a148098056) (w 0x85e01582168687 0x1dba40ac02b110d 0xac526476f8056 0x19660158658902f))) (q (q (w 0xa7a413c02b11f9 0xac476429f8056 0x6c601581b0905f 0x1dca172c02b05c9) (w 0xac20d47738056 0x10e01580428837 0x1932403c02b100d 0xac226464d8056)) (q (w 0x1660158058889b 0x1c205ac02b0169 0xac4ca40718056 0x210601589a89067) (w 0x271a421c02b1311 0xac4d548458056 0x1b5e01586d69093 0x27122f4c02b0bd1)))) (q (q (q (w 0xac4ad484b8056 0x27e015809e90a3 0x3ea429c02b12f5 0xac0ce40fb8056) (w 0x24e0158092833b 0x342015c02b0801 0x1c02a40d1835a 0x346068840c80ab)) (q (w 0x352045c08b1331 0x376455540d5835a 0x10366a38c5c8803 0xb3a42ac1ad0d25) (w 0xf0407442cf805a 0x1ed446188da90af 0xb43f1800303a2 0x207400e806a90bb))) (q (q (w 0x1e843da80a9005e 0x1f1c14985510f36 0x217401687e30806 0x323c2fd8440805f) (w 0x217610780ab0dc2 0x217434e802f0eed 0x1244424402f8806 0x1a540da87bc90bb)) (q (w 0x275c21e89f3088e 0x9c4341807d005a 0xf541f48a1490c7 0x15042a188630872) (w 0x2ac4a18115003a 0x13044c8866f0152 0xfa620180070006 0x217e438885f06d9)))))) (q (q (q (q (q (w 0x217c0da811517d5 0x2ac13886830f6a 0xb4003807d0152 0x1fa2431c02f0d3a) (w 0x3e22bdc4e10af6 0x1ccc144832112fa 0x38cc2a086c70722 0x14434a85430c16)) (q (w 0xbac36c802d0006 0x9c444f857b0fd2 0xc4401683490932 0x111c4ba849900d6) (w 0x1a7401688c70882 0xbc1f487e71362 0x1f8a017c8630806 0x25f414480f98d8e))) (q (q (w 0x22fc3f643e9805a 0xd241f487c7005e 0x2e401687e3005a 0x1f0a05cc02d031a) (w 0xdb436a814b0c9a 0xb40de845508f2 0x2a41b643e981aa 0xbc01683e90136)) (q (w 0xb445f87e287d3 0xbc05587c70fda 0xb41a480b907d2 0x110422386c48af7) (w 0x2196016886386d6 0x46212cc02d04b1 0xd144a64119805a 0x7d404f48678e2e)))) (q (q (q (w 0x91c08c886b991e 0x15f46bd4873875a 0x96443980631302 0x9660168403171a) (w 0x1f1c43287350ff1 0xfa4017840304b2 0x2e42bd802d0692 0x22fc305869484b3)) (q (w 0x1fb422384730fd2 0xd241f484030882 0xbc3e38259005a 0x19ba2bec0b90af6) (w 0x1fa2432c4030006 0x150428a8873823a 0x100c00188650932 0xa2436345158756))) (q (q (w 0x1454450820f191e 0x15f44158c6d103a 0x2e41f4857b04b2 0xbc01684030692) (w 0x368c59088728173 0x83c43281670932 0x1ac576801d080a 0xc0558b8d103a)) (q (w 0x59e05c802f0806 0x1ac1d283bf06f1 0x740ab42598806 0x6d20abc00304b2) (w 0x4543da813913e6 0x2a45f5868312d2 0x55c432827100fa 0x55e01680070006))))) (q (q (q (q (w 0x2c1421e8c770b31 0x26c3a743798782 0x218c3e343a580fa 0x12c40fa83a5124e) (w 0x2bb400e849f080a 0xbac342837900d6 0x100c00380f70fda 0x55c3e38189005a)) (q (w 0xde601780b902ce 0x31a418d8c01034d 0x964027801d165a 0xde44d2819904de) (w 0x2e40c4816702ae 0xbe0178403000e 0x11e41b6875b0da9 0xbc02e8b8e8173))) (q (q (w 0x2ac0018403134a 0xc8435b86d682af 0x12e425d8b0f05fa 0xd241b985431036) (w 0x12640f9806b0a82 0xacc2fd86290f52 0x111c40e869d12ea 0x91c00382db0882)) (q (w 0x26940178157171e 0xa2405580030806 0x9661a486c682cf 0xd3c39789a30fd9) (w 0x100c220844702ce 0x15020b3c2890156 0x20744e188bd0932 0xace20180ab0882)))) (q (q (q (w 0x55c159816710d5 0x100c4d28b8d075a 0x8dc0b841578156 0xde25584b1006e) (w 0x2e407cc34901f1 0x25f4144818d0312 0x173439782ca82cf 0x1b7c3e94237869e)) (q (w 0x9c41af868318de 0x63c447838f0fd2 0x55211bc7e7046e 0x237411b83e7071e) (w 0x59c15b82b50552 0x25f41438289193a 0x1740c4818d0a72 0x111c5c6802f02f2))) (q (q (w 0x55c20180ab0882 0x270c30288bc82cf 0x100c0b38441103a 0x5341bb42378156) (w 0x53615a8d5b13ba 0x1c4978be316b1 0x55c20180ab0882 0x25b40a642b382ce)) (q (w 0x2172165c2b3056a 0xe3c0de8541031e 0xeb440e82cb1386 0x2ac2018167171a) (w 0xb2e01781570fce 0x25b417ecc9d1275 0xbc16582b7191e 0x323a165c403171a)))))))) (q (q (q (q (q (q (q (w 0x276c3ea42fd85fa 0x1b6436583950f6a 0x1c0c0ac84c68637 0x5cc2b443738fce) (w 0x248c1b9831b0642 0x124400e84ab11ae 0x1ec0fa806b021e 0xa242fd86530b36)) (q (w 0x2e341d681f305fa 0x11044ba802f0fce 0x55c337823d007a 0x231c3d48003103a) (w 0x100c0b3869d0596 0xab44b6403d8156 0x98c031403d807a 0x26044a5407b848e))) (q (q (w 0x8f6055807b00c6 0x3e2131c81b0f4d 0x1a3417981a10daa 0x54c131865f0c7a) (w 0x11a406b861b037a 0x35cc2e08711059a 0x8f4029827d0b36 0x1104003828900f6)) (q (w 0xbc0ab80030cde 0xb2c05581670806 0x156c23c407b807a 0x249a07cc1bd007e) (w 0x5c2087caed021e 0x23840a9803f021a 0xd243f187670642 0x11a413180f9021e)))) (q (q (q (w 0xb2c220881d18da 0x323c50b8207005e 0xc0ab866f000e 0x59c03d828300a6) (w 0xaca01fc0ab0806 0xf601e803f046e 0xfe20185550c09 0x100c01f88bd0881)) (q (w 0x14e34a87e8807f 0x256430a881f1031 0x1ec30a878480f7 0x1efc47b87c280f7) (w 0x268a07cc7c10ee2 0x74c3e08d2f109e 0x63c42487e6821f 0x15041c784990922))) (q (q (w 0x207401789c3117a 0x100c22283ad0882 0x8fc03d86d282af 0x1074342874100c6) (w 0xeac17585c31642 0x269424c8be512ea 0x2074220803d0f8e 0x63a031c4910806)) (q (w 0x1f9c2488849006e 0xc00e8063093e 0x207422283ad000e 0x14a01bc02f0806) (w 0x150403585430d16 0x11042238157006e 0xde0de8403103a 0x19ac22a405396ca))))) (q (q (q (q (w 0xd3c3f4869508f2 0x150c4e18441088e 0x1a74201854100d6 0x14c4031c053006e) (w 0x11e42b8866a80f7 0x4ac49387c10f7a 0x12643f384cd098e 0xeb422384690962)) (q (w 0x1c0403d84450882 0x100c3e98271069e 0x14c01b869d005e 0x2a0203dc0630922) (w 0x292c31e85a306b6 0x1a5420d8e391c66 0x1ef20abc34f0e5e 0x249c0ab87db0256))) (q (q (w 0x1f9c43284cd031e 0x12bc25884990e02 0x111c234827104c6 0x100c2228441075a) (w 0xf401b869d005e 0x14c4031849100a6 0x207401f806300f6 0x1c24f40378806)) (q (w 0xfe00183d5074e 0x2492029c23902a9 0x15044828a150496 0xc14343803f02de) (w 0x300c1d383eb00a6 0x100c21c83d517fe 0x26c03e803d0f8e 0xbc001800702a6)))) (q (q (q (w 0x1fa201fc0370152 0x2bb41fc84470aea 0xdbc2e481a70a86 0xd6c44783571146) (w 0xbc3f3815302ea 0xb64003800313e6 0x26c343868b0ab6 0x100c01b804f0152)) (q (w 0x5a41ce4053807e 0xe601c8ba70342 0x18e003849f00d5 0xe402983ed01d1) (w 0x1a1c345855b00c6 0xf4003800313e6 0xdc054804f0136 0x12c45cc403f807e))) (q (q (w 0x15040d18581122e 0x13c20181390ab2 0x2322029c03f006e 0x5541c788b50aae) (w 0x2a404d803f00a6 0x22d442b403f806e 0x1602029c03d1386 0x1c029854113e2)) (q (w 0x14e01b80a90806 0x5d41ab8b3d140d 0xf0421e803907da 0x1a1c345855b00c6) (w 0x54c01f805313e6 0xbc20180070006 0x2a4027809b007a 0xc5f04039806e)))))) (q (q (q (q (q (w 0x223a01fc03d005e 0x69c1d0805386de 0xe940878bf480c7 0x18c57682550eee) (w 0x1a1439789250512 0x156c01f82eb069e 0xc4f986870d16 0x1f401e87c7000e)) (q (w 0xdc054804f0136 0x24f2003c02f0072 0xfe2ac88b50aae 0xfc2a0856d0b05) (w 0x26c2018039000e 0x1752003c0370152 0x1e1a01cc5c30e36 0x26c1d28d2f0492))) (q (q (w 0x168c01c40638152 0xa2403189750c06 0x2f841758685124a 0x1f1c01780030932) (w 0xe601b807d007a 0x136c08a81b50f69 0x24941448063135e 0x9c417586830d0a)) (q (w 0x100c01c854104de 0x1f401e87c7005e 0xe600380370152 0x1f4a031c1ed12e1) (w 0x9c43da868311fe 0x1f9c00380a900fa 0x1e01b802f0072 0xde3de848f0f3d)))) (q (q (q (w 0x1f2c3c386570f01 0x111c1388683006e 0x231c3458441075a 0xbc201869d088a) (w 0x63402b818902f2 0xde01e87c7000e 0x9c434187cb0eed 0x1ba432b40398f8e)) (q (w 0x17540fe86790b4e 0x1a035c7ed0fd6 0xb4c186407b9322 0x1fac04781fd00d6) (w 0x1c6c17586cb036e 0x49c035409b8b86 0x1ec260809b0242 0x1ed43e985c30e36))) (q (q (w 0xbc0208425006e 0x6340bc803d0f8e 0x11cc3f44037800e 0x2143d087770392) (w 0x6242208179036e 0x1f4c095803d0f8e 0x100c01b89a50fce 0x1ed4017800700ae)) (q (w 0x1ed201ec007031a 0x1732035c007031a 0xf40bc87d30256 0xdc4d287e700d6) (w 0xbc00380570806 0x33e42d18ce8800f 0x2b34219402f8c7e 0xf60588b7e806f))))) (q (q (q (q (w 0x1ae149808904ed 0x1ee60b871d0b8d 0x131400688611409 0x18240ae400d824a) (w 0x47c3be845904e2 0x102c076409b8662 0x182418440b187b2 0x14b2074c32b0c62)) (q (w 0xce433a411f8916 0x181c363874906ca 0x9e2092c34f0da2 0x48c6f041538512) (w 0xfdc0e341578766 0x19ca0aec7f90f82 0x1140af80e70016 0x201419887928017))) (q (q (w 0x1e0c0e987c081cf 0x59e24387e282bf 0xa120b4c5db0e25 0xb415a8a95188e) (w 0xecc21a82708313 0xb8c1f186dc831f 0x1c2c28e83950aa6 0x2c0c52b41a38da2)) (q (w 0x16e46d341c78452 0x8a45818df883db 0x81c17a81c6840f 0x8de1748bd4840f) (w 0x68a11ec6a70c5d 0x68e2fb85f504ae 0xa2415c80930f8d 0x92e00982ea8493)))) (q (q (q (w 0x95615582a910e1 0x9be09d80310d19 0x1f0a13ece0f0f69 0x161a155c79d039e) (w 0xb43e982b38662 0x73e0e782ab121e 0x1e1430a84fd0ef9 0x79401687d30282)) (q (w 0xacc3d741cf839e 0x1f4c0ed81cf14fa 0x38fc67e41cf805a 0x15bc44e898e83cb) (w 0x2e8454281e48557 0x73c15586871c4e 0x1fa40e7c78f0ade 0xaae15987ee83cb))) (q (q (w 0xace3bb81d70f41 0x104c16188b307e5 0x18ac284850b0842 0xb0e238889315d2) (w 0xaca165c3310cc1 0x332159c78f113a 0xacc166c493005a 0x13842c342b383ca)) (q (w 0x1ebc0eb878485b3 0x142c20c8dd685d3 0xbce3cb82b5059e 0xe8411680df18b9) (w 0x1dda116cba7055e 0x1ed4179878f0396 0x73e0e787e90566 0x79217ac6130c95))))))) (q (q (q (q (q (q (w 0x270c50041e58f2e 0x160217ec5091372 0x34417e83058832 0x5520f2c2b303ca) (w 0xacc0f286870ab2 0xc6e37d87c285fb 0x12c1b9c6710dcd 0x19842d781fb077a)) (q (w 0xc2c07584330862 0x6dc3bd87830612 0xcc439581cb0236 0xbac36582710de2) (w 0x1efc0fa859e83f7 0x2a1c3308279075a 0x1dc43e08d2f0f72 0x168c378868503f6))) (q (q (w 0x1304395827105d6 0x111c18d8331180e 0x160c57484e10a16 0x1a1c2b082fd0b02) (w 0x73c3e381e502aa 0xb43e9878f0566 0x7962868492839f 0x7143c286150cc5)) (q (w 0x115431a87a10f6a 0x14342c085430b0a 0x16120fdc1cf03ca 0x14342c081fb1b52) (w 0x384c0db41fb839e 0x73c4a081fa836f 0xace02a800883f7 0x2e740e742fd8276)))) (q (q (q (w 0x1d8a0a8c1510613 0x3f430e431b8276 0x5c406985130342 0x34e084813105e2) (w 0x5c428982db0c39 0xc6c069800900aa 0x328c01683530212 0xc245d38151039e)) (q (w 0x7ec13e87e880ab 0x7ec1d8805580aa 0xcc0f940d3839e 0xaca019c13b111e) (w 0x15434581cf0262 0x14c34540fd83f6 0x4c6452868a80a7 0x14c307823302d9))) (q (q (w 0x73c1b7803301fa 0x34c0fd80550d16 0x6c49f83aa82a3 0x1dc418816f006a) (w 0x6ac098813b0066 0x1a2c0e78151034a 0xce06981fb00aa 0xd6288813b1871)) (q (w 0x14c1cf8d9d111d 0xd407e813107ea 0x1a2c0e78aed0aba 0xce01981fb00aa) (w 0x21fc069886d039d 0x15434580d31942 0x6c11d403583f6 0x2c5c17e817509ba))))) (q (q (q (q (w 0xcc082851306b6 0x7ec02a868b039e 0x73c09d80fc8037 0x34c4f681f280ef) (w 0x1fa4087877681fb 0x6543e3834f0e5e 0x73c0fd8055006a 0x74c07c40fd81fa)) (q (w 0x17f400440f98f02 0x385a087cc8f050a 0x9c403886f10866 0x2b5c1e58a7f180e) (w 0x15401681fb006a 0x3f40b584dd075a 0x1c603b81cf0066 0xeac2ae88a5034d))) (q (q (w 0xb8407c41318d16 0x1bb447a88250e5e 0x29fc6038e190866 0x4c41eb83bf078a) (w 0x1c41d6800900de 0x6c451810b09ba 0x5ac029832100ee 0x37c3e3803502be)) (q (w 0x41407e835703e6 0x1a2c06981cf0066 0x1b1200dc1fb00aa 0x6c40880df0f9e) (w 0xd4069835703e6 0x3f40fd80550d16 0x9540874053839e 0x203c10c88af0f8e)))) (q (q (q (w 0x30406181990796 0x1dfc01687d314fe 0xd5c0f9801b09ba 0x1a2c01a80d3020a) (w 0x3f40b581fb00aa 0x14c03b81cf0066 0x144438c8b4a8037 0xe7417b817102da)) (q (w 0x6c09b889713ba 0xce0e7835303de 0x15c00488ef0035 0x73c00d8895112e) (w 0xc8416c85fc806b 0x66a029c8ad0fde 0xd6c02940558a1a 0x225c44a8185115a))) (q (q (w 0x73c00d8033006a 0xc440a38db28037 0xc42019c01b013a 0x27400d80551b66) (w 0xd60a381bb002e 0xd4346850d0065 0x36200bc017028e 0x6fa019c0e1083a)) (q (w 0x1e1200bc147002e 0x15a439587fb03c6 0x167c3c7850b0b46 0x6fc04e801f05da) (w 0x2bc427080170036 0xd657e8147079e 0x51c26c85330b01 0x2494202808a80a7)))))) (q (q (q (w 0x1f1c00f807d028e 0x270c574836b015a 0x14c05687c70a12 0x5c04e82ed0042) (w 0x1e8a00bc0350036 0x8618b877903ae 0x5e0a38017037d 0x2bb201acb930f8d)) (q (w 0x6c1cd84790b2e 0x26fc2c24053802e 0x1562c1805380a6 0x1d406d853d0d11) (w 0xe6c01884791062 0x6c00b805510e2 0x69c084837080af 0x38c02b892100df))) (q (q (w 0x11e4029883100ea 0x1541cd88710062 0x251a029c01b002e 0x1cc1d581f3078e) (w 0x17f406d405780ea 0x5bc0ba810b00ae 0x4ec018805304de 0x1541cd847910e2)) (w 0x29c0170036 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(3,1695883),(5,389329552522396778335949525212437502148623),(6,6774564996098088503714114320130071),(9,130868618266211813188427790),(11,118208171401249),(13,14429986849),(14,14161666199),(16,7084252369418885275673),(19,136903090692231),(20,1008920128266493985),(21,963141228878316783729903919127),(22,1581239),(23,108208048306936705356816487),(25,923334690366144648),(26,91268995694638),(27,100953238713362108937527310),(28,783705502147403802),(29,136901480013993),(30,968387731083411591),(31,8302030242497004961825),(33,279800745966907432212118102033),(35,15906488491),(40,1035928528602734689),(41,118211459735585),(44,1035913680900112412),(47,37222724827711275799777736282075684896),(49,1085473624880914588),(50,100949475365900790123454481),(51,7600761199081552543776),(53,11142189240628413808657),(54,115462278168669),(55,544751652255763375063343210636),(60,66498447197157976588845200),(61,6980165670),(65,132506252402892),(73,2914878324013321682975),(74,23575750664013640577925126),(75,716157013214765195),(76,1085463728873414795),(77,544983939262373913),(79,15435612198),(83,36574175444400737622622240),(88,28110587830386968389304326),(90,69520835506133846121111594),(91,927828394523099279),(92,7637816833862081413153),(93,6936791009569344266380),(94,1585320400987529296),(95,9187559534127987933328),(98,8486430102296889712670),(99,1121528812326477993),(100,123158188458017),(101,117657945514073),(102,8302012214354667348120),(103,16175079577),(104,1008893188419813409),(106,932345738648887327),(110,131957033328807),(111,106114617548957),(115,9150512885651294593079),(116,931024605758134528724196319254),(118,28110587807869520008265734),(121,66498742345067553988214924),(122,7895909108658951815200),(123,15503646889),(125,11437526309087280939033),(127,869293695941566632),(128,8121057372),(136,4462655056206179551408873255616652),(137,995394484165582994),(139,1841989291702673418),(140,8855261411430918094992),(142,9150666050926625734753),(143,29319698144468330805977110),(145,1540278906014392339),(146,1747463180235702304),(150,1085463728135282833),(156,123708950945945),(160,118208171581585),(165,136904298406033),(166,106114617540753),(167,1085473624880963741),(169,1360184397399375886),(170,711654513233231905),(171,846782119921144454972583403535),(172,136354475982937),(173,932332544577388678),(174,1080969474289303585),(176,114861530536289277947248697),(177,113643491678315715204800535),(178,123709890961561),(179,105563720261665),(180,4169432588352093806624),(189,123623216840921568749264910),(191,1270043134344257546),(192,67707483715244299234992161),(195,900823290104414355),(196,8486371564851475628166),(199,463918595677175822),(201,131945757810735),(203,1040432681274564746),(204,127008090284239),(206,508942495779119121),(207,9150670557827942711495),(209,4594454426482128090202614201080816715860148256),(212,1085493969134731471),(216,5800984564835124148365597966745606),(217,1288047087694594062),(218,1288047087694561294),(219,62265509129004514824896534),(227,9187577559523090161840),(239,85771571437601),(240,123158188490785),(242,123709487816857),(243,1008911880117485601),(245,222104838832168),(246,1121528813870055600),(248,100615985438855),(251,31131758528153741401669642),(255,1085491218207858840),(258,1080969475833340048),(259,9187564043225575891120),(260,36574175444396339576037408),(266,1040440377788973190),(267,299616552525231908977681834039),(269,1121523315909517519),(270,132506655138013),(271,1612345298024603689),(272,891425031574052344718489616454),(273,117279825469317511861731360),(274,508960090113040416),(276,1121528813870227632),(277,136349642924089),(278,106115557089437),(279,1117024664487125199),(282,100615985537177),(283,1040432131384664214),(284,65289816381322892860866696),(285,128102769434758),(286,62476170260689030679217743843805241388),(290,1918668573440794230794),(292,72844311432248881997676575),(293,2398292928205026484238),(294,96216798019623),(298,8264938578374802260001),(300,864776894724571168),(301,74961001311562375147143200),(302,11476770954),(303,7464223873909382567510261274902572),(305,977398231155163290),(306,1121528813870252205),(307,436899746691670033),(308,132506655138000),(309,8117414155484147097739),(311,7969961813278482112647),(312,428),(314,1040455223410811022),(315,1360113478899417102),(316,1360113478899384334),(317,1360112928808026126),(318,86871888371745),(319,554663635604325655665584472097),(320,8486322025807343861928),(326,9150593972440189042721),(331,1013428677575827609),(335,36573585076520139421384721),(338,118477091726176767405522960),(341,136345347874841),(344,1040427732532715665),(349,106115221528721),(350,136352328237113),(351,1121528812594897041),(352,1085497266796888209),(353,1085491219684516033),(354,1085494517682217105),(356,7084382987553988771984),(357,4464621029226359218201),(358,1013416029702037656),(359,1116998822272401560),(363,968375087236817043),(370,15089945594789722652704),(371,1013431426153570446),(372,9150287701274697932825),(373,432),(374,1008911879848984609),(377,8302003213203800260753),(378,208923651833916),(380,41210936217151951820151936521968410656),(386,15101264017),(389,1396146674501730326),(390,1396146124410372118),(392,1008911880117420065),(394,10552181678238582693913),(395,702645114417717281),(396,118761685704851),(399,1044962121505972430),(410,63145794026134200302842725932959539257),(411,100949475365906288218857486),(414,716152614832693382),(416,968387733096882311),(417,299615645646305169030603210792),(419,12987052816778924843040),(420,12886179901),(421,12618036865563303231567),(422,463901001343385614),(423,413),(430,12986944724889504055321),(431,53332220182560),(436,12282224785),(437,1080969473349263407),(438,864778000343892001),(441,179771359182854),(442,100617059246215),(445,1072111387911702669827462397966),(446,479173069861097202633564285841136647520262),(447,8486470661088258408595),(448,4464621029226963468367),(449,355810211233259542),(451,1884259),(452,4464634545524142047297),(455,123709823770777),(456,1441187618913452064),(457,864778000075456545),(458,1441187618644951072),(459,136904298848457),(460,8523328116583991533599),(461,1008911880251703329),(465,216059672625224),(475,12322888955985366491143),(481,8523364152535823220878),(488,8523359645636050149535),(489,123708950945937),(495,3210107309380807507974),(499,1008905832937685025),(503,85772108046369),(511,136904298914000),(512,136905372737693),(514,116010759012502),(515,199018181959757),(518,96768768704647),(519,15200626076826045120544),(520,96217939001490),(522,1080990918592028825),(523,113652235457531251960594505),(525,544988887064903712),(527,100617461899411),(529,1035946125621125267),(533,118208171483271),(535,931039717331005828323848421448),(536,1504246261309063182),(537,1504246261309030414),(541,66498853124626031253307535),(550,36574175403863393710907425),(555,72845455409661261185933454),(556,30790016974870),(564,116562259992721),(566,132505044328590),(567,3547423),(571,103915929821352),(572,1008911880251736097),(573,132505379938449),(574,16712081633),(576,1085494517279621265),(578,945838393240854617),(582,1008923428546789520),(583,53331682918429),(589,972895731307700371),(594,5608458752491461664792),(598,51509958133631061579194132508788801546),(601,292766964819165209),(602,416),(607,6789226065278501249158),(612,1540279456911474710),(613,1540279456911376406),(615,869295894897598617),(616,53332488683552),(617,113812741693455),(632,93696215596118192817561625),(634,1837521980254421017),(635,8855365002463449587776),(640,36271058496239748084465688),(641,9150666047630170783776),(651,11142297321521979711530),(653,12987016787981905428497),(656,136903761952921),(657,1020099166546597742856454406176),(658,132506721984685),(659,824246153520431238),(660,123159664599129),(661,123709823770769),(662,17594266599438),(663,1711429986982305821),(667,968370137823649937),(675,1837521980522823709),(677,824246153520488582),(679,136353804386393),(680,35737349390365),(685,959353042628714636),(689,8265069192108837552161),(690,12987052816778052313120),(691,235301998436383),(692,1116998272919207993),(693,15101198536),(698,544988887400505424),(699,15054128484548048707616),(700,1585320401323032608),(707,8120893496),(712,123709018407069),(713,13208413754460270542886),(714,13208332681419566997542),(715,118210990121095),(718,8486367051903113371681),(725,66528238829624),(726,13208413748962376736809),(728,118208171581593),(731,891425031574052344718489354278),(734,132506654875817),(735,508960090381549647),(737,420),(739,424),(742,17594266632214),(743,1117024664486740134),(746,1612415122650497071),(747,6577274922),(755,9187564043225710379214),(756,1080987069696376864),(757,87420772081710),(759,1121515068766822581),(760,1121528813870039214),(761,1657386792527921200),(763,1657386792259289136),(764,1121528813869981867),(766,118761685377159),(771,1441218405574549536),(773,864776896872423488),(780,4464639049123836264488),(783,123709823836313),(787,4464508418343074988064),(789,132506252345520),(790,1693419988130267224),(791,1693419988130267192),(792,1693419988130136120),(793,544757698065646726459652522136),(800,69822771538381961003720726),(804,103367622153040725921095702),(805,208914994790460),(806,8121098300),(807,208914457788476),(808,7584153680),(810,86871619936289),(811,6912786470),(812,648544187012341782),(813,960749673774033640112840310822),(814,83566574952471),(816,544997684231733304),(817,7785554012),(818,53332219789341),(819,106114617548942),(820,96722588789153246367678496),(822,213856219643910),(823,8486466158039661658246),(824,216055242899462),(825,126115634181390342),(826,213308745809960),(827,222652312666118),(828,224851335921670),(829,224853617901608),(830,67706967188404633487999009),(831,114363102224523),(832,3481969),(833,3514655),(834,3547439),(838,972877035583225992),(839,100615985381510),(840,7785431122),(841,7600770152950130794518),(842,53332488618016),(843,3547417),(844,96768164479022),(845,3350811),(848,14021182926792587706448),(849,1121530462063755417),(850,12322888959833724805134),(851,33853797224871843798065196),(852,220455571390504),(853,544999334170386520),(854,162181455118376),(855,7785300018),(856,1008889887535628320),(857,3285329),(858,4464621008333423632416),(859,8120926268),(861,544988887400448032),(862,3186995),(865,3350835),(866,7583957040),(867,35738154827808),(868,3449143),(869,3547447),(870,3350841),(871,131947905556559),(874,864778000343957537),(876,3547457),(877,222656742391880),(879,10551929453568162258970),(880,127558852468911),(881,64685206127272410331078795),(882,224306009833544),(885,1661872248266997774),(887,3481935),(888,3514703),(890,396364600662482975),(891,3187027),(894,355801964828901393),(895,3449175),(896,3514711),(898,9187564032779745624237),(899,1121523864994062489),(900,6912819242),(902,355801964828868625),(903,111225640025575109828288529),(906,1824024375511933004),(907,1121523862846480534),(909,3449191),(910,3481959),(915,508963937799495697),(916,3416427),(917,66527433523256),(918,136905372475561),(920,10551893412126692392977),(921,1121528812863414441),(922,8855220860884947009568),(923,136903627563161),(924,74962293160179764368638104),(926,13577884589029197217822),(927,1666385743699992595),(928,3449203),(929,11806425149669892284448),(930,15101198429),(932,35737886392352),(933,113812742193233),(934,36573880323514957748928556),(935,11142914363599129722894),(937,136904298438801),(938,544971292731113504),(940,463919145969901590),(942,7785553980),(943,48384350666774),(944,132502963200105),(946,69521130482871455388450832),(947,35738154893344),(948,1035945575999725773),(949,136905372786854),(951,508960089508675613),(953,91280983714334314741415950),(958,544999332492271641),(964,711652313672458273),(965,1040450275608043655),(966,1116992773347090489),(970,118761685475478),(971,123709487816849),(973,292759816450072593),(982,508942495779250208),(984,118209782341767),(989,75264524637605817979896015),(994,8855220860884946976800),(996,100949475365906288218857546),(998,1121528813870358728),(1000,100948589850123809736286222),(1004,9187564042676491460815),(1017,1121520016837697739),(1022,616562149279289524306938699809),(1025,1121530462734835865),(1027,6775032974612055878588697816588305),(1028,62129386946608),(1029,9187564043225508987053),(1030,13208413754460270682191),(1034,436897547668365329),(1035,62128917176368),(1040,75264487744112722691342536),(1041,9150621011627119288416),(1042,3449209),(1043,131955220553776),(1044,7932924202246808387719),(1046,202317723664464),(1047,355810211233259546),(1048,119311441690777),(1049,8855446079358685610016),(1050,1657386792259428429),(1051,123709823844433),(1052,8276094657397199660131296922034205),(1053,13872496542763753201752),(1054,8265136755452319170704),(1055,12987016787981636993041),(1056,11806461178467179749408),(1057,4464621029226963460152),(1058,7584145450),(1059,1711431637323751453),(1060,47834259308566),(1061,7584055356),(1062,96768432914478),(1064,7248601130),(1065,105557143257120),(1066,927767363909312534),(1068,977397681265098894),(1069,13577312604387052888081),(1071,8892195421527541555231),(1072,1504253408134668358),(1075,9187523502031762809013),(1076,113810125037703),(1079,113810125070489),(1080,1008911880251637793),(1082,224854490456104),(1083,9187564043225038979215),(1084,1085491220086915229),(1085,1013423728900579470),(1086,968374535870169230),(1089,13577348635934796931113),(1092,10671595655),(1093,100615985537169),(1094,1040449725315334286),(1097,132506252411087),(1098,118208171557017),(1100,113811198828698),(1103,3514721),(1104,1499200),(1106,10537361542),(1108,87421711769734),(1109,11806208971389213605905),(1111,463901001410535438),(1114,123709890896079),(1116,3481903),(1118,123709286916303),(1119,508942496047685664),(1120,9187559536327413842064),(1121,10671579270),(1123,1085491219147604110),(1126,9150296712871999447073),(1128,9150593984536427307062),(1129,113811735830663),(1130,3416445),(1131,932341340804694166),(1134,106114953126063),(1135,213310893555784),(1136,96217939001483),(1137,87421711753363),(1138,136904298930321),(1141,7932888169051407433874),(1143,14429708435),(1144,67706303038051334840655903),(1145,1040448076047851662),(1148,1121502421832638609),(1151,10551929453568162258958),(1152,8486367044206531452959),(1160,1040432130981970062),(1161,13577312602188029493265),(1162,463918595677020207),(1163,136904298848413),(1164,13873068568094002020408),(1167,1040449725382910157),(1169,1121528813870317779),(1170,1035927973074952206),(1171,8117274542246028517515),(1174,3800385093794521276433),(1176,8523224525001234538639),(1177,87421577535639),(1178,932332544308953226),(1179,1040445877024596103),(1181,132506721845420),(1184,15100747921),(1185,8486326528305781686406),(1186,98967926202513),(1188,12322785372643577421855),(1191,8855486620552029077654),(1192,1585381974309830688),(1193,1918673076490464280582),(1194,78620316123152),(1195,13872496542762679066649),(1199,199025228611682),(1200,828762947891413043),(1201,10671595662),(1202,11437692942273560895526),(1203,203417771982898),(1204,963857191877664907),(1205,1121523865665241272),(1207,96718529974000387191210001),(1209,487304290122605574295806762269036482232358),(1210,132505379938511),(1211,13208332681418425950255),(1212,113810125013127),(1215,547234787217611050929297162374),(1217,15101264079),(1218,1085491220020134095),(1219,100949106403997718168084494),(1222,127006882062511),(1223,123155504037921),(1224,1035945575932190859),(1225,1000369195234265582234898202696),(1227,113813077770374),(1229,12323321301549594304543),(1230,8264825971336050040848),(1232,9187564043225642967215),(1233,202317723467824),(1235,100616455315591),(1238,1121528813870301390),(1241,14429839519),(1244,123709622509772),(1246,136904298930380),(1248,136904768684244),(1249,15101305032),(1253,127558852329543),(1254,136903694680169),(1255,9187577558973267247304),(1256,8486434619646318420065),(1257,123708950847630),(1258,932356186829086879),(1260,1085497266461343889),(1262,12953493680),(1263,100617394896953),(1265,132506251927705),(1266,74962256289208513494114401),(1268,15101264077),(1271,15101296841),(1275,1657439569421631536),(1276,1657386791789404177),(1278,936862535235395729),(1282,1837521980254511180),(1284,1121520016703504534),(1286,199019188731978),(1287,101716906614955),(1288,1121528813870252208),(1289,123709622419609),(1296,16711819465),(1301,27918860446),(1305,118761685926023),(1307,12953452601),(1308,8486475169637500305608),(1309,9150449837458353037343),(1311,1121520017039089872),(1312,9150269686871960772624),(1313,8486331036855090659496),(1319,136904701305001),(1320,126458870390880),(1321,1044962121505947848),(1322,127007485976711),(1325,896338109573386486287568830562),(1329,1819516379179941928),(1331,1657386790648553519),(1340,28724166703),(1341,114363102503054),(1343,1080987069696835665),(1345,12953550905),(1346,136902151184556),(1347,12322933991431280402446),(1349,203426093613138),(1350,297137346941367964621597106216),(1352,1121520016166199441),(1353,1121523865665069209),(1354,106115221545105),(1355,12618009843414642122777),(1356,113811735699591),(1358,716158662683549838),(1364,9187564043225508987080),(1365,136905372737756),(1367,136904768495797),(1368,207997805689110650529914150922),(1371,208915330375772),(1372,132506655056073),(1376,1085495067505336465),(1377,972895730301067417),(1379,13652112894997371207764),(1380,132504104665233),(1383,199018182058061),(1386,15503794342),(1391,132506252443860),(1394,1085495067505197165),(1396,132506252443863),(1397,132506654998729),(1398,14832697501),(1400,1040450275608092807),(1405,100616455241874),(1406,127005875232903),(1407,1121523315238314134),(1409,136903762043084),(1410,136904701501641),(1411,1040450275608289415),(1412,12322934001327489499150),(1414,136902151110809),(1416,1121528813870358744),(1417,136905372664009),(1421,15503769705),(1426,1121530462130856089),(1427,1657386792259428431),(1429,113810125045905),(1435,25995004526041467670028294),(1437,12987016787981905813536),(1440,132506722107595),(1441,1121528812595175628),(1444,108207753123015370616922210),(1453,136904298659993),(1455,136905372786886),(1457,1121523315305357481),(1458,10671497355),(1459,136904768422068),(1463,100615985504398),(1464,113810125013137),(1466,136353803935833),(1468,1013428126947156118),(1474,123709890822301),(1477,87421443268750),(1479,8486322025257252274310),(1480,896312544523829383),(1481,96218408665226),(1482,936862535235526815),(1489,106115221594269),(1491,106115557032093),(1493,66498447057536491931697290),(1494,106114617417881),(1500,113811198722191),(1501,127008023109798),(1504,100949106403997718168330257),(1508,7637740263872121651338),(1509,96218408771726),(1514,1040432681274695830),(1517,1040445877024710791),(1519,1040449725651321031),(1522,977399330801049742),(1525,8486326528305781686415),(1526,15503319175),(1528,100615985488010),(1533,1121520017039106255),(1538,96217939026059),(1544,12617969311018801094687),(1546,1657386792527921232),(1547,196819561537574),(1549,96217938968711),(1550,96217938993287),(1551,96217938993298),(1552,10671562899),(1553,1013422628717961364),(1560,972895730300797075),(1561,96217938935951),(1562,100616455315603),(1563,12416573609),(1570,1040449725315334291),(1573,69520060742900351029821599),(1574,126456051818550),(1576,15100256345),(1577,123709286916241),(1578,96768768532615),(1581,136905372336297),(1584,132506655137993),(1586,8486331036855224877224),(1590,1013423729169260689),(1593,136349643120727),(1598,7896134288640320413774),(1602,1080981022584717456),(1605,1013425378637856907),(1607,96768768655499),(1608,101167352152230),(1623,87421443252359),(1626,1085481871218172070),(1633,1121520017106133149),(1639,100615985537171),(1650,100615985512601),(1657,6789226074074862731402),(1659,96217938968721),(1660,101167352037523),(1663,9150666051476381884584),(1667,824246153319178382),(1670,62266173752288553118916752),(1675,16443400372),(1676,2250736989464842010634),(1686,136903225057464),(1690,1612355194636263462),(1693,8523364137141049614495),(1700,117658348617751),(1701,1085495067438088337),(1708,8486213926217247629345),(1710,1085463728873529489),(1714,222657614946376),(1718,224306882388040),(1723,96217939001489),(1727,87421711687819),(1728,14353233284986410025044),(1730,1121530462734844057),(1732,123709555335313),(1734,123705595469969),(1737,1035951623716331725),(1739,123709555376273),(1740,1751930493697449994),(1745,1013430876934668495),(1746,123709823328401),(1749,1085495067438227601),(1753,10671595670),(1754,136904298856605),(1757,132506252443793),(1760,1040432681274704047),(1765,1010267275345448851108805279782),(1766,7261399777570449922909246547361830),(1767,103916131229862),(1768,15101198493),(1775,108202661326189092844003375),(1776,2914725190629532516367),(1777,1121528813870096557),(1786,7600923328665922953231),(1788,1121528813870317752),(1789,3579087224651779645480),(1794,9187437916593593720982),(1798,98967926169768),(1801,113260301246479),(1802,131951059410991),(1816,136349643186265),(1818,927827291655610446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394387 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa202ac59d101d 0x1e5c1c9405782ce 0x1602039c6d500e3 0x21c41b6850d170a) (w 0xfc400b801b0726 0x1e5c36a407580a6 0x6c03a80310736 0x6c0394031802e)) (q (w 0x283c1434073802e 0x7940394075850a 0x1dc089858080ef 0x4ec286868d02de) (w 0x16018800500e6 0x1074519853d04fd 0x5d411881f304c2 0x165c1d5803304de))) (q (q (w 0x4ec0b7810b0bfa 0x14c23c839b0062 0x5c002801b10e2 0x42c2cb83ab0aba) (w 0xe6c018813b02de 0x6c00b800508f2 0x20241c687f48063 0xce2d283810cc2)) (q (w 0xf3c2cf82130579 0xcc31680550b46 0xd3c3a385870c2a 0x11ec234856302ba) (w 0x13842898507051a 0x141cd88710062 0x6c00b8053088e 0x5e00d8056800b)))) (q (q (q (w 0xc6034806f124d 0x6c03881e5002d 0x25041b64033802e 0xcc00d80538daa) (w 0x3342c04017802e 0x1adc17440338ab2 0x20c45a8c53017e 0x27a42c285430aaa)) (q (w 0x22037c78f0b02 0x1403789b91916 0x4dc0a4803311de 0x52401983490376) (w 0x230c00d81bb026e 0x144614033800a 0x23bc002800880df 0x22545b2831680e3))) (q (q (w 0x2d943bc407380e2 0x2444a878f03ae 0x1400d80730f46 0x18cc2c8407391de) (w 0x1cc44a855913de 0xce019849900de 0xbb2037c071002d 0x6c03785b116ca)) (q (w 0x6e2037c0170066 0x79c1888137067a 0x23bc002801b00de 0x5c46180170066) (w 0x78c3f14005800a 0x35743e340178eee 0xce05287c68037 0x2bea037c8cd0ff5))))) (q (q (q (q (w 0x2b0c1a8863f01ba 0xae43e34071827a 0x13dc01b822480e7 0x1bc400287f50fe2) (w 0xa54125403784e2 0x13745f284de80ef 0x15cc129864e8107 0x1b6c60a85f303d6)) (q (w 0x22e30b88350c32 0x116c2ba86431829 0xcbc192862d0116 0x1cac46a872f0e8e) (w 0x22e27484b5069e 0x2c3414489cd0bed 0x934186409d86b6 0xbac29686cb00fa))) (q (q (w 0x17e443b8282815b 0x1c8c2d940bf856e 0x4432b40c18db6 0x12c2eb40c3801e) (w 0xab43e340cd8092 0x1b7c00588fe81a7 0x1bfc07484c88017 0x161a06cc8250d92)) (q (w 0x3340d940db842e 0x1344058835e81bb 0x173429680450022 0x132c13887010992) (w 0x9c43ac87010ffe 0x200408f880e8163 0x37ec25940b18162 0x111c1448a1081c3)))) (q (q (q (w 0x3a62a184d081c7 0x2c605880c50ebd 0x63a062c44706bd 0xf7c04681b30096) (w 0x1bbc430844b0696 0xd7c094846f0dfe 0xbac2e185c709a2 0x33fa07cc3b30eb2)) (q (w 0x3e43eb40fd81ee 0xc840ce41098256 0x2c608480b08217 0x48c1fe8ab10d49) (w 0xecc3e4844f10c2 0x19b438f41099676 0x10e2298042821f 0x17a2089c5a30c59))) (q (q (w 0xf7c424411f82b2 0x1d603a8bd48253 0x3702045c5a50115 0x64c13c413186a2) (w 0x83c11b80748277 0x6cc08a807d00eb 0x54613886830b9a 0x1f9a0aec3650479)) (q (w 0x1a9a0afc7770f2e 0x161c317836509fe 0x1e3c11587670e92 0x1fbc30a834f0e8e) (w 0x2de05b8afa82cf 0x5ae3f782bd0b0d 0x1f1a0b6c13918e5 0x148a0a8c82f02a2)))))) (q (q (q (q (q (w 0x5620b7c2a308c2 0x32420b8c4e10332 0xc841078dc1040a 0x1ddc3cd819d0f8e) (w 0x29c3f4418f8fda 0x64e0b887ef057a 0x29e3ed88d1014d 0x1a44b48dcf0175)) (q (w 0x244403a894500ba 0x29410782851726 0x83c05b807480d3 0x11242a48578816f) (w 0x19ec27a85768177 0x1ada0cac0bb0666 0x66e3d083490a9a 0x686270831902b1))) (q (q (w 0x11bc37884e1100d 0x69e175827106be 0x1d1c27c836302b9 0xaf41a7816b0ece) (w 0x8220aec7ef0c2a 0x3f43e341ab889e 0x73e6b289928373 0x1d9a06cc12b01b1)) (q (w 0xb4c6f041d78692 0x6b46dd885e83c7 0x1fbc0cd87e883df 0xd2435b87ee83f7) (w 0x1fb422786ba8427 0x85e3f287ef0fd2 0x8663f783470fd1 0x2ae43f3834f0e16)))) (q (q (q (w 0x8ce4c687c68463 0x7ec5768231042d 0x8c60d680570a86 0xd84583826b0011) (w 0x1adc27081a10eee 0x5e43f484d104ce 0x259a11bc7ef02a2 0x24248804102fe)) (q (w 0x13840d08485160e 0x359434d8723085e 0x162c09e82371ada 0x54430a87e90322) (w 0x170c3a0834f0e8e 0x44c529417f8fde 0x15940b3817f02b2 0x1b6444f87470c0e))) (q (q (w 0xbac2b38615069e 0x162c3f287ef0fd2 0x135420241138bda 0x24440308b9282cf) (w 0x8c408981fa80c3 0x16ec18f8aea8227 0x1d52089c1131572 0x5763f487d302ba)) (q (w 0x1fba0bfc451034d 0x44c2f6858b02ba 0x1fa40d587ec8227 0x3f43e387ef0fca) (w 0xa846fd415d8226 0x85c2b287551082 0x1f943f487ed0fa6 0x1fbc1a7870b0da2))))) (q (q (q (q (w 0x6b402b811302ba 0x1b9427985768227 0x1f8a0aec0bb0aca 0xf8406041138226) (w 0x161c2a2862d0672 0x13441af840b0c2a 0x17b42c587e902e2 0x44c3f7834f0e8e)) (q (w 0x86422d8dfa8183 0x1c2c3f387e90a06 0x22fc3f78339069e 0x44c11787ed0f5a) (w 0x68606080fd0f8e 0x3040d081930fd9 0x33e400440c18226 0x19743204113841e))) (q (q (w 0x247c0cc83c91062 0x6b402b80c08327 0x49c0da40c18fc6 0x150c2ac82128343) (w 0x1f4438641a78182 0x1bc43f28777010e 0x15fc223848304e2 0x185431641ab89c2)) (q (w 0x168c1a787470356 0x69c57487e714a6 0x69e06087ef18c2 0x6b43f68e1300ed) (w 0x69c07e87c70357 0x8740f741a78fc6 0x384c14a82788427 0xbac34281ad0fda)))) (q (q (q (w 0x7d407b85ce842f 0x1f8c07e87c7042e 0x69e0d380c10426 0x30410bc47104d1) (w 0xf4c0c7421d834e 0x1fb406088bf0692 0x8740d380fd0f8e 0x111c533421d8fc6)) (q (w 0x1fb406a85590b06 0x1f8c1a7872f0426 0x87410980fd0f8e 0x1d9a07ec1a70182) (w 0x69e1a480fd057a 0x14b42e681e30fc9 0x19740f1c19108b2 0x69c3e989e30ad2))) (q (q (w 0x1fba0d3c0fd0182 0x1f9a109c3490c9a 0x78c095865d0c3e 0x15643e987ef0656) (w 0x3040d387ed0426 0x23ca0d3c7e301fa 0x1a5c0054213814a 0x278c3a8869f0f1e)) (q (w 0xd9c31880d90256 0x189c30a87e70692 0x11c43f782bd0326 0x270c4c287d309c2) (w 0x3f406081a718c2 0x1fbc32687ec8017 0x5aa0c9c34901b3 0x8bc3f380c102da))))))) (q (q (q (q (q (q (w 0x3f40058193034e 0x25043c7400b8fc6 0x2c0e881cd0eee 0xe4a005c7e30182) (w 0x2cda060c1390a56 0x1aec25084f9159e 0x111c234835f0836 0xcd431740fd884a)) (q (w 0x1d1c3ab84f309f2 0x18541a786ab0e5e 0x1fbc3f687eb0b4a 0x177c14f846282db) (w 0x57409281010d2a 0x1b0c35e86b31aca 0x1a52092c6bf0d82 0x37ec279874d080e))) (q (q (w 0x16b40b5862f06ca 0xb5417f832b1082 0x105c30680ef024a 0x1c6c3a087290c0e) (w 0x17b436c889f0e8e 0x1a441a785c31456 0x5b4175861504e2 0x4963f787eb070e)) (q (w 0x4920b6c9d10f8d 0x4963f4800b035a 0x1afc32585e10d51 0xce44f182d50692) (w 0x4020c9c22b0656 0x128c3a685df159e 0x1d9c2c3862f06ca 0x181c30680ef0326)))) (q (q (q (w 0x1d1c3ab87410e52 0x170c51586910da2 0x18543f58387069e 0x6b400581250fde) (w 0x259c0fa896081df 0x136c1d684910b26 0x1c543f3813d1586 0xce42f185e503d6)) (q (w 0x181c19082bd0456 0x1c6c3a0862f0712 0x169427086d10e8e 0x1fb4355834f0b86) (w 0x4963f786150fd6 0x3be3f1800b01de 0x1f1a01ec03d0f8d 0x3ac6f0413d91a6))) (q (q (w 0x35620c9c4590a5a 0x139419a41a79b1a 0x1f9c276844c839b 0x7543f4421d800a) (w 0x36343c241d581de 0x7440d68a3b00de 0x2402037c1d501de 0x7540d68053034e)) (q (w 0x1aaa0d3c00b01de 0x1fb448c821d039a 0xd3c3ab87470e5e 0x15640f780050fce) (w 0x3bc0ea81ad00a6 0x69c03786150016 0x14ac3bb400b8fca 0x75400580530ab2))))) (q (q (q (q (w 0x1f8c07781d1035a 0x37e44d082c88017 0xc7c40585e71422 0xa841ca40538b72) (w 0x3be2d1882c80df 0x20b20d3c6cf0fc9 0x1ba0e6c3a307c6 0x2440d0406f864e)) (q (w 0x7461a282d68343 0x4263f384e70211 0x71c5818d1709b5 0xa2400941c78452) (w 0x111c4a486f3038e 0x2d9c0f9831304ca 0x1f1c527876b10ce 0x16e42cc83ad0dc2))) (q (q (w 0x1b843e38e13135a 0x2c2dc87e5035a 0x3bc1d686ea83ab 0x1cea077c6e1131a) (w 0x1f1c14a8a670026 0x1b40b440ef81de 0x2e4c2d1816700ba 0x1b844c6891100c2)) (q (w 0x1f470987c7041e 0x1fb43f281ad01de 0x44a02ec1d5034e 0xdd409883490062) (w 0x32c3e3866906a2 0x6ac36881790a86 0x5440c7869506be 0x1f94005805d069e)))) (q (q (q (w 0xc60ea81a70fda 0x1ea02ec1670b41 0x91c0fa893b0b46 0xae40048099191e) (w 0x45c6e5406d8f62 0x1cdc57d878f03ea 0x4541478387019a 0x384c41783830026)) (q (w 0x5fc3bb806d0f8e 0x17b431181ad0846 0x1fac2e1871b05d6 0x1c842c4822080db) (w 0xecc27184e70746 0x2ec03687e701f2 0xd3c2e1870b0e36 0x2c2f686230fd6))) (q (q (w 0x12642828a3880db 0x3be2878b128133 0x19e2036c03100d9 0x173404880ed0e7e) (w 0x2b3c27a8117036a 0x1e3c02084fb070e 0x108c3d880710012 0x69c1af84e10d2a)) (q (w 0x170c3a082710d06 0x1bc438087290212 0x28ac3e384a90e16 0x1a541af834f04e2) (w 0x1fac3f681a70356 0xc4036800b035a 0x1732018c7e90fca 0xc8408a848f0326)))))) (q (q (q (q (q (w 0x7b410381c7088e 0x5fc3bb82491422 0x2c4d687d30fca 0xf7c224883880db) (w 0x212404681570cf2 0x1b7c0d084e70246 0x2c41d9812b11fe 0x6b43f587e50fa6)) (q (w 0x1c04341834f0e16 0x93c363407184e2 0xff40fc8d19048a 0xb7442885d300f6) (w 0x180c0f985d90b46 0xae406382c1057e 0x196a03dc47b04da 0x24c1c1828f0056))) (q (q (w 0x1f1c70981fd069a 0x5fc3bb838700f6 0x6b43f587e50fa6 0x170c38d85ed0c46) (w 0x1f9a03dc0ef0132 0x1ca403d807180e2 0x2c0d6806d1456 0x68c363406d8062)) (q (w 0x2a2a03dc34f0e5e 0x24e51c89cf0922 0x16d2058c0310fa5 0x734390865107c6) (w 0x2ec0378b3b0a8a 0x188c2f487ed034e 0x1cbc38586d10b16 0x2c4005806d069e)))) (q (q (q (w 0x38428040b18fca 0xf5c41040c78952 0x13840378b3b018e 0x188c2f487ed0176) (w 0x13041a7870b0da2 0x2c403887e50fa6 0xc6018800b00da 0x2de42c083c51385)) (q (w 0xbca038c1150cba 0x1f1c04387771282 0x2c63f288550a5a 0x1974058407180e2) (w 0x532038c0710a1a 0x1f9439887770cce 0x23fc03e88550f8e 0x1a0c03887e70256))) (q (q (w 0x1c601687d304e2 0x2eb43d040b18fd2 0x19e4046817b0177 0x168c0b140c782ba) (w 0x69c0248ac104f6 0x18541be8679088e 0x384c417856502ba 0x1a143bb80c70f8e)) (q (w 0x1c2c3a386830de2 0xd3c13882eb02fe 0x1fbc0938121035a 0x2c409587e70f1e) (w 0x12645ef40498236 0x572063c4db09ba 0x7d418682d30cf2 0x1f1c3bb82b5050a))))) (q (q (q (q (w 0x1f404680870122 0x14b41c1870b0d92 0x1243f7834f0b86 0x266a024c7e50162) (w 0x37e426e87c7034e 0x1ddc1ad851311f2 0x1f9c3f4817f0f1e 0x1c408a812b0236)) (q (w 0x21e02482710de2 0x7b43f6876f1bc1 0xc2c186832105a6 0x1ddc15a828503ea) (w 0x1cc403e87c70fd2 0x21c29685cd0706 0x1b24138868300e2 0x1f4c3f280490b86))) (q (q (w 0x2fb40044049805a 0x1f9c4468007188a 0x1c602481150256 0x9d422180c50fd1) (w 0x13841e4852d00fa 0x134c1af40878332 0x21c02440b18a5a 0xe3c45a82e6810f)) (q (w 0x7d43f780fb0f1e 0x1b2403e87e91726 0x1f9c00385c30a5a 0x2c61cc80b0818b) (w 0x124062856f02e2 0x260a062c071010e 0x21ec3bb40e189c2 0x2143f480e10732)))) (q (q (q (w 0x1c4024852d00fa 0x2c2062c0c50f8e 0x1c4043804916ea 0x14141e14087818a) (w 0x117c2da40c58332 0x19d414e89a30be6 0x20433c866d0e4a 0x1ddc4b285db065a)) (q (w 0xb4c0fa87ed0f1e 0x2b45c980bf05a2 0x14ac1c786590f8e 0x188c2c581ad1386) (w 0x170c364834f0e5e 0x3143f38045000e 0x14b403e85cd160a 0x386024808700e2))) (q (q (w 0x133c30988470f41 0xd6c27080cb0c7a 0x2fc3f680cb0bb6 0x2c14062834f0eae) (w 0x1f407087e90162 0x12404380710a5a 0x17bc15d81f2817f 0x32c3bb835b11e6)) (q (w 0x2d8c05f87c7010a 0x3843f480b109c2 0x14b403e8b05018a 0x1f4c024808700e2) (w 0x2a0c2c34049805a 0x1fbc0b880d906c2 0x1df41c7878e80e3 0x2adc30a84e10a86)))))))) (q (q (q (q (q (q (q (w 0x1c43f787ed1306 0xb43e9834f0eae 0x2d8c5d381a480e3 0xe6400484e1020a) (w 0x21e01687d3079a 0x7c702885902e9 0x168410a80230032 0xf3445280868033)) (q (w 0xb45828aed0032 0x195413e835b000e 0x6602481ad0fd2 0x7e4c189c317f5) (w 0x7a00cc01900e1 0x1c400c8023872e 0xaa41f381f28033 0x1c61d082af056a))) (q (q (w 0x2942ad825d0505 0x1ddc4528213056a 0x195413e81d314aa 0x6402481ad0fd2) (w 0x5842c34019800e 0xd3c39787570bb6 0x1fbc3f6898309c2 0x7a05fc019010f)) (q (w 0x6600c80bf160a 0x3b200fc0a513a5 0xebc1da8c110812 0x9c438086f50b7e) (w 0x184c35740bf8096 0xd6c339863d05a6 0x13840ac84c3076a 0x2c2402580bf1292)))) (q (q (q (w 0x19540db82710de2 0x384c3f4844f0392 0x4ac0d687e50fda 0x143f3802d0fa6) (w 0x36a025c0190092 0x1fa43f781590c2a 0x1f4c00287e50fda 0x2fe00c802d0092)) (q (w 0xd641aa88f103e5 0xe1405f807106b6 0x12c3e38049035a 0x26e04d878e8097) (w 0x1f9c182894109c2 0x2fe01687d3000a 0x2a1c0fa85a31395 0x1ddc06dc2791226))) (q (q (w 0x12c05f80e19c2a 0x6b470987ed0fca 0x9c4378834f0e5e 0x6402482eb0d0a) (w 0x239418240ed8fde 0x38607087ec81f3 0x1cbc378868501f2 0x3b41a7827105d6)) (q (w 0x640d687e51c26 0x27bc24440198096 0x2ec3c740ed8b06 0x1fba05dc1cb038a) (w 0x2ec3bb80bf01f2 0x12402580190f8e 0x4145d381868033 0x11d416289370012))))) (q (q (q (q (w 0x12e1638481000e 0x1fbc0ac8a370b0d 0x12c16384811552 0x195400281d30eee) (w 0x12400c87e904fa 0x120c6e8404b835a 0x72c0e187770f42 0x12c05dc0cf0f1e)) (q (w 0x2e3a00cc0490032 0x125a024c4451722 0x12e308860d094e 0x22e002808b0fcd) (w 0x115a05fc76110a1 0xa02052c475014a 0xe7c4ee8c3708ee 0x6b401682b700e2))) (q (q (w 0xf6c2a340fb8032 0x17a459d86730866 0x1c2c3f487e5034e 0x1fb413886f1069e) (w 0x4840938679035e 0x4161c380cd0fa6 0x27c60b83dd0775 0xc1c02541098fd6)) (q (w 0x1b9c08284250212 0x48400086710df2 0x1c6c3e9812b024e 0xe1c06685c30e82) (w 0x93c2d482a48003 0x209c4228b27039a 0x1f943f6834f0e5e 0x1c342548acf034e)))) (q (q (q (w 0xe143f285e91676 0x1ca41a7870b0fd2 0x1fac1c387ed096a 0xf742a3404b8032) (w 0x19cc04f8c170a36 0xb4c0fa80950cf2 0x1c2c00380ad1726 0x9b42e1871b069e)) (q (w 0x30c03e8387019a 0x41621287eb0a5a 0x1fa43e980010096 0x9b43f68019005a) (w 0x237c2b287ee8003 0x12a45678d9911f2 0x1bf459d808d0eee 0x1c2c3f487e50bd2))) (q (q (w 0x1fb425a8729069e 0x1e3c13886830366 0x1f4c00085cd0236 0x12e00c8387005a) (w 0x20e04f83ad0105 0xb74428867714c5 0x2e4c46e823f0082 0x7d40fc8285050e)) (q (w 0x1fb43f5804b0106 0x17340908127022a 0x1f43e986df0fce 0x9c434180010366) (w 0xeea000c019005a 0x4ac093812106e6 0xb4c16889528083 0x1b24296830d011e)))))) (q (q (q (q (q (w 0x1c1c3c7404b8b86 0x12c095811b0fce 0x168c2d487ef108a 0x170c38d85d51a6a) (w 0x1fac01687d303fa 0x1fb400087c70032 0x21141dc89528003 0x27c2d482d305a2)) (q (w 0x1fac0fe85d5061a 0x170c38d86c90fa6 0x23e404587ee8097 0x4ac3bb804b0f8e) (w 0x143f381d30caa 0x1fac0d687ed0002 0x643f4802d0fa6 0x10406680388003))) (q (q (w 0x9b41c384251b56 0x7f404f83dd0b46 0x1c6c2ea87eb0fa6 0xe600c802d0b86) (w 0x1ae4153854704cd 0xac11386730cf2 0xd3445780cd0482 0xe43f28e13105e)) (q (w 0x7f42ea809f07ba 0x1fa43f581ad070a 0x42f685c30e36 0x4840938019070e) (w 0x123a015c02d0fa6 0x19e201cccb5088e 0x21442e98547009a 0x17fc22385d90d2a)))) (q (q (q (w 0x305c1ee85a30c06 0x1e8401c81f5013e 0xac3e382b7175a 0x49c08d81210f1e) (w 0x1c6c3f487d30fd6 0xb425a87290b86 0xae00c83870002 0x2142d18dab0eed)) (q (w 0x6b401685d51c26 0x2fc60b40398032 0xa1414181f5047e 0x1f401c87c7056e) (w 0x1c6c3f5802b0a5a 0xae00080190b86 0xb1c0fe8a370615 0x3ec09587770f8e))) (q (q (w 0xac00287e703a6 0x1fac2e186c90002 0x1fa401687d30032 0xae1e5897e8003) (w 0x19743f3850d1305 0x136201cc0010256 0xa5c23588bd0056 0x7c28685850b02)) (q (w 0x4095865d0fce 0x30c411c402b822a 0x321424483f107ca 0x14340f2858513d2) (w 0x4ac32e87e71282 0x1dda020c1150002 0x194025c4e1060a 0x1fac3f687e50eb2))))) (q (q (q (q (w 0x1f4c3f3812b0002 0xb400282710de2 0x5e45d540658032 0xac23284b70b9a) (w 0x160445e8007003e 0x20e00085590b06 0x104398875902bd 0x160427080830fca)) (q (w 0x413886830ab2 0xb43e980190fd6 0x11142ee895e8107 0x27c10f83ad03d6) (w 0x1ddc0408677070e 0xc2c19082df152a 0x5f403e8b9303ea 0x2b42e6852d01d6))) (q (q (w 0xbac36580070056 0x12d439485c30e36 0xb43e980190fd6 0x624333840c8057) (w 0x14b43bb807d056a 0xac3f280410e62 0x1f4c3f680830f42 0xb400c82710d06)) (q (w 0x12dc11680788057 0x160c0aa88bd01be 0x260c6c9803f1426 0x19400281ad003e) (w 0x7e00c80010056 0x14b432c807d13a5 0xe43e9402b8002 0x7c3e3802d0056)))) (q (q (q (w 0x1fac278878e8057 0x364c50989bd0fde 0x143f387d31306 0x417586cb0056) (w 0x7c3e38019005a 0x6b402086928033 0x1f4c00c801f0f8e 0x6600c8065005a)) (q (w 0xb0c4c1847d0e71 0x6400fc471019e 0x1c34073402b8002 0x36ec05d81e31482) (w 0x1f4c2ac84010cba 0x400c80cf005a 0xb1c16740398056 0x10615b82ce807f))) (q (q (w 0x1f1c42a865d0fa5 0x64067847d0082 0xe4000802d0056 0x55423e803e8057) (w 0x6406780390056 0x1fba000c001035a 0x1fac3f6878f0596 0xae27080e88033)) (q (w 0x199201cc0010f69 0x1e84099842b0196 0x258c5b887e91186 0x10601c8b2b0146) (w 0x19644c80b31791 0x1e3c3f3874b06b9 0x25e40578025028e 0x1da2012c8c310d2))))))) (q (q (q (q (q (q (w 0x1e843f68bab0be2 0x199441f84470a86 0x1f9c155835d09a2 0x23bc078878f0196) (w 0x6f405780091842 0xb43bb80250376 0x1c0328271113e 0x1f4c02080390fd2)) (q (w 0x13842fe4025805a 0x51c21581bf00ce 0x38c42f440419112 0x6ec60d88c280cf) (w 0x159430a81ce80f3 0x1f943f7821902b2 0x1d1c138889f0fce 0x2abc0f94081869e))) (q (q (w 0x20e39685b90a4a 0x4dc0fe80790f8d 0x1fb43f780671a6a 0x1ed42e1871b0fd6) (w 0x216012811f0002 0x22e31c85a30ca1 0x1bdc0458613158d 0x2b3c04983d711be)) (q (w 0x69c59d84e10952 0x227c3f683870bd2 0x1ca42e1874104e2 0x1f94045c4c1096a) (w 0x4a2042c025010a 0x3443083fd0186 0x1f2419b8b3b09ce 0x1fb42f481a70766)))) (q (q (q (w 0x9c444f86f10fd6 0x2143f387e5001b 0x230a042c7e9004a 0x47c27088950f16) (w 0x43da85e900ce 0x1f1a033c025010a 0x10445b2807d01c2 0x23bc4618009037a)) (q (w 0x1a1413886f115e2 0x1f941a7872f05d6 0x23404e8832811b 0x1fb42f481a709c2) (w 0xd3c39780010f6a 0x1fa4042802500ce 0x2b3c6c088de80cf 0xd7c34a84a90c4a))) (q (q (w 0x12d439485c30e82 0x174c1638ae4810b 0x111c22884270eee 0x17544bb85a3010a) (w 0x1c6c01689b30f8e 0x1fac25a87290b86 0x9c444f8565070e 0x312c1d040858982)) (q (w 0x1fa2046c02d056e 0x1fbc3f28039010a 0x1f1c08a8078810b 0x2143f389150c92) (w 0x1c043f287eb0fde 0x21601c87e904e2 0xadc04689dd01fd 0x1e3c40a8776811b))))) (q (q (q (q (w 0x270444a8b6509c2 0x23bc04c88c30012 0x168c07787e50082 0x1fac48a85d50fce) (w 0x1f1c38d802d0fca 0x1cb42e18039011a 0x2252042c0850fd2 0x255c3c780411186)) (q (w 0x17b43f780810c2a 0x20c01c87e90b16 0x941a78747010a 0x9601687d300ce) (w 0x1063d08e310cc9 0x1ddc3f28e311029 0x114424740678f1e 0x2063bb87a10fca))) (q (q (w 0x1fac3f785a50ba9 0x170c38d802d0fda 0x662a78018810b 0x1854393804b1075) (w 0x1fbc3f287c70b4a 0x12e3f689b30fd6 0x1ed403280850f8d 0x1f1a04cc0070002)) (q (w 0x1ed46108085183e 0x1d1c02540858002 0x404c87b5069e 0x26615a87c68097) (w 0x66042804b0031 0x1f943bb8e151259 0x160427087588097 0x1e42a187e7022a)))) (q (q (q (w 0x114c3e386a11366 0x1fb43f287770096 0x1d5c01c80f90046 0x12e3f5834f0e5e) (w 0x45418583310f1d 0x1fbc03e8273037e 0xfc14480b5124a 0x7fc16687c7059e)) (q (w 0x7c17586cb019e 0x1eea01fc02d0072 0x1fba03cc4710fb2 0x2163f3854f0136) (w 0x1f1a04dc20d0f8d 0xadc3e3409d8422 0x2be14387c6815b 0x1f1a05ac20f0f8d))) (q (q (w 0x2ac3e340a18142 0x2ce05987c68157 0x1f1a05dc2470f8d 0x27543e340bf8dc6) (w 0x37e5c787c6819b 0x2faa070c26d1285 0x30743e340e784da 0x3ae63687c681d3)) (q (w 0x1f1a078cc8f0f8d 0x235c3e340fb9772 0x42667987c681ff 0x1f1a08bcc550f8d) (w 0x24443e3411b972a 0x48667b87c6823f 0x1f1a093c6e10f8d 0x9b452141299a76)))))) (q (q (q (q (q (w 0x4ce1368c648263 0x17c209bc8e10f8d 0x19f43e3414784da 0x5466bb87c6829b) (w 0x1f1a0aac26d06fd 0xa043e3415d9132 0x58e29b87c682bf 0x1f1a0b3c6670f8d)) (q (w 0x9b439a41698682 0x5d613687c482e3 0x1f1a0bdc3d10f8d 0x30143e3412d825a) (w 0x5fe22b87c682fb 0x1f1a0c3c26d0ee5 0x29543e3418991d6 0x66615887c68327))) (q (q (w 0x1f1a0d1cc330f8d 0x2f2c3e3414f829e 0x46608c87c6834b 0x1f1a05cc0b90f8d) (w 0x4143e341ad84aa 0x6be4f287c6820b 0x1f1a052c0a50f8d 0xec3e340b7816e)) (q (w 0x18603087c68077 0x1f1a0dbcd0d0f8d 0x44c3e3407580ea 0x19603287c68227) (w 0x1f1a024c0490f8d 0x1c43e341bb8f62 0x23604687c680e3 0x1f9a034c0690f8d)))) (q (q (q (w 0x24cc3c741c3800a 0x1f454b81bd037e 0x1fb43f283370766 0x1c03241c58fd2) (w 0x1bc40e287ea8393 0xe40e482710e02 0x18a0e2c0250386 0x714056808d029e)) (q (w 0x24543f540638072 0x308449a408d8fca 0x1bc45e08776815b 0x76c3c7414f84e2) (w 0x1fa446187a110d2 0x28c5958963038b 0x18c04680250072 0x263a046c0250386))) (q (q (w 0x1faa056c007015a 0x53e0e187e5029e 0x53c4c7886f03bd 0xe4012808d0fd2) (w 0x13a42c3406380c6 0xdbc0a6408d8386 0x1f0c1ad8a8501a2 0x1ef40388321011a)) (q (w 0x7ca000c0250002 0x26405089dd02ce 0x5f400440718332 0x26607488e3011b) (w 0x1c43f4898f03be 0x603180250002 0x2b240f98ba303bd 0xd8413080d90b7a))))) (q (q (q (q (w 0x161c190839d0742 0x140ac87e90fde 0x2b2038c02500c6 0x2b601280391656) (w 0x10cc14884091519 0x2c9c58480bd0d42 0x1fb43f281a7104e 0x18c04186230fd2)) (q (w 0xd3c3ab872f0e16 0x70c03882710de2 0x1f405680250002 0x601c8963030a) (w 0x9401c81c50159 0x153435040258002 0x1fa43f681a70f42 0x18c0418001004a))) (q (q (w 0x1c41a787570e5e 0x21c000c02d0fa6 0x40118001003e 0x401f8018803f) (w 0x40462885868033 0x1fbc3f685db02c2 0x41a787570e5e 0xe60678000804b)) (q (w 0xe44e18ae90109 0x4012801918c2 0x9628f89e88033 0x168c350831f0e89) (w 0xd3c328872f0eae 0x114c00080191182 0x7c3f287ed0eee 0x400c804b01f2)))) (q (q (q (w 0xe63e68aaa803f 0x64000847d003d 0x1fb2000c02d0fa6 0x663f487eb1086) (w 0x38c435a81630eed 0x19840e187e702de 0x1fac3f48019069e 0xaf43f187ef0fda)) (q (w 0xc4200cc00105fe 0x45c454401f91c6 0xb63bb812102a2 0xfe3bb88791b75) (w 0x1e3a025c6151231 0x4540904063819e 0x1a643bb81f50616 0x1b2c3a482890546))) (q (q (w 0x2843bb407185d6 0x1c63a480710546 0x1f8a041c1410eed 0x542038c00100e2) (w 0x7a407487771152 0x1fa43f180c903c2 0x330c06040878002 0x7746c48776815b)) (q (w 0x2f61f787a10a3e 0x1ed2052c0730149 0x43f487e300da 0x36cc090808080db) (w 0x1fac6ef87e48183 0x2504259878e81a3 0x1cc40d8877706ce 0x11bc09581a10246))))))))) (q (q (q (q (q (q (q (q (w 0x406138870105d6 0xa24151802d0691 0x1fb43aa802d8ece 0xbfc00087ef057a) (w 0x225407488a8822f 0xa2401f834881d3 0x48623a89fc807f 0x1ed2042c0cf0109)) (q (w 0x43f187e90062 0x3fe0c580fe8063 0x53600080570061 0x21e000808700ad) (w 0xc841948b5b0f1d 0x2f20a7c0010fc6 0x2f600087e3122e 0x2e20b0c0010fc5))) (q (q (w 0x25043bb40b9815a 0x53c016874882c7 0x1224012878e805b 0x36d43a98a21002e) (w 0x2c3da40178002 0x41436f40258002 0x1fb43f487b50256 0x4163f382eb08de)) (q (w 0x5a400e8b0309ad 0x37a00ec03d0796 0x27e411f87770066 0x1f8c3f687e9108a) (w 0x1cbc17f80010fd6 0x414012801d069e 0x1f9a00ec087029a 0x1fa43f2800d0116)))) (q (q (q (w 0x8fc1fd80a10092 0x27e44228a0d0eee 0x1f8c00c87ed0fd2 0xbfc00087eb070e) (w 0x12d4394834f0e5e 0x3462006c087003a 0xa6c122401986c6 0x6442986c70646)) (q (w 0x1bc4228a0d009a 0x1fac1c387e30fda 0x1ca41a786d10002 0xaf40254019896a) (w 0xfba00ec0010fde 0x216c3bb814b0ea6 0x176c00e80bd0fca 0xbfc00087e30fda))) (q (q (w 0x341a787470e5e 0x10fc3f2400d8032 0xfec216844700fa 0x2834533813b075a) (w 0xe1c3f681fd12ee 0x1a141a7872f0fd6 0x1ca42e1871b05d6 0x360b0800d096a)) (q (w 0x105406283150f1d 0x11bc00687b50062 0xbb200cc7e905d6 0x7605081a3003e) (w 0x18243318dfb0eb9 0x3c008830d1092 0x1c00480e5012a 0x1b7c058804509ce))))) (q (q (q (q (w 0x643f3812b11fe 0x27e42128b050326 0x11bc39787e9029a 0x1fb403782eb0d96) (w 0x2c3f1834f0da2 0x3e00680010f6a 0x150c2af83491095 0xffc2c0877718a6)) (q (w 0x86c28587e510b6 0x176c3f1834f0e5e 0xbd2008c0010016 0x1e3c09c8d850692) (w 0x43f183210652 0x75c54887768033 0xd3c3ab8019033a 0x400585db0fc6))) (q (q (w 0x2c6c32840198fda 0x1f940808429075a 0x443f388ff0032 0x1f8c3f687b5001e) (w 0xbac237800d0002 0x32bc4618150801f 0x27e419487770f1e 0xd3c39787e900e2)) (q (w 0x1fb400087e3001e 0x1f8c08b800e8023 0x1fb4008802d0002 0x3e00780010fc6) (w 0x13842a188370d89 0x3640b58ab70716 0x1d5c17f80010fde 0x5840078087069e)))) (q (q (q (w 0x58c1f740118fda 0x2f43f2801710b6 0x1cbc3f685db0022 0x5840078087069e) (w 0x176c1b2825e801f 0x22fc35a83230023 0x1f8c3f682950e86 0x1b44006858b0002)) (q (w 0x5e007834f0e5e 0x2a7400cc0070011 0x209c3bb80a317b6 0x1fa406481e103d2) (w 0x5c006800100ae 0x58414a8a67088e 0x1fb4007834f0e5e 0xfbc28f8584801b))) (q (q (w 0x102c1a1401f9b6a 0x1fbc15e8ab71106 0x176c223800d003e 0x43f6829514ce) (w 0xd3c3ab872f05fe 0x360078161002e 0x22422985d10861 0x22007c06b10b6)) (q (w 0x2cc0038b8b0326 0x1ddc1d68120802f 0xe1c0f4897701a2 0xa2c28b401f8fd6) (w 0x38c3a4402d8482 0xa240bf403d86be 0x3a40cd4049888e 0x5ac3f481591c62)))))) (q (q (q (q (q (w 0x1ed417f80010fde 0x66a025c0010016 0x1fa44b781590106 0x43f187ef02d6) (w 0x2c3da804b05fe 0x12e1a786d10002 0xbac237807f01b9 0x36641698458809b)) (q (w 0x1c942db82010cee 0xd9443a81eb0cea 0xd3c368839106c6 0x1542035c5c30e36) (w 0x30c0d884ad0532 0x1f9c09588ff092a 0x183430886130d46 0x1d0417586cb08de))) (q (q (w 0x43a037c04d0b86 0xc040da85b70186 0x1e3c03782d30606 0x13403583210652) (w 0x1b405287771156 0x1b442f682ff0f6a 0x1c6c175846f069e 0x3402586230b86)) (q (w 0x1fac1c380010fc6 0x191c4a88600809b 0x57c11f88510bb2 0xe443a4828918b6) (w 0x1ae1a7870b0da2 0x1b1c0598049091d 0x2641a480810f42 0x1ac194878f025a)))) (q (q (q (w 0x1f8c3f487eb009a 0x3402582ff0002 0x1d241b189728093 0x1c6c1a786d10722) (w 0xc9c6e6404d8b86 0x7f4016804d0646 0x43f183870fd6 0xbac342800d0bda)) (q (w 0x188c02485c30e36 0x7c02b402d8096 0x43f187e9010e 0x1c6c01681c3001a) (w 0x21e42c0401f8b86 0x1d5427083490512 0x43f7816b1082 0x18a016c00d05fe))) (q (q (w 0xb420083490966 0xd3c368801f0002 0x212024c161001a 0x124002800d08fa) (w 0x34c382401f803e 0x1ac432285aa8093 0x21041a480991c62 0x1b4417f87ef057a)) (q (w 0x1fa400087e3069e 0x25d43b48b42809b 0x120c039862a80c7 0x1b44016804c80d7) (w 0xb60b08025069e 0x21043aa896f007d 0xd3c36880010fde 0x12c0b0802d001a))))) (q (q (q (q (w 0xbfc294816a805b 0x1fbc01680050002 0x14042800c807f 0xc7a016c03f005a) (w 0x8a40638541086e 0x248c58888a51422 0x13841a48289022a 0xf43b387490616)) (q (w 0x16e42cc81610002 0x1dac0fa82eb0d96 0xf6016801f001a 0x1b1c3bb845d1bf5) (w 0xa24039835f09a2 0xc9c6fc81ed09c2 0x5843f4803d0642 0xb4006876b013a))) (q (q (w 0x340a38087003e 0xf601682ff003e 0xf463080390059 0x1ef2006c00d003e) (w 0x343d987c302da 0x46a00fc0010016 0x1dd400a83ad01fa 0x5bc69a85a50b1e)) (q (w 0x1f6c3f087dd189a 0x3400087d50fbe 0x1ca42e1871b069e 0x33200ac01f096a) (w 0x7d41d680350806 0x29444118d350b1e 0x474408880f1026 0x7c0598015027a)))) (q (q (q (w 0x1e3200ac5c30e36 0x1f843d980a7002e 0x6e411787d50fbe 0x54000800b001a) (w 0x5e00687d2802b 0x2134220828913ed 0x8fc1fd87770066 0x176c4228a0d13f2)) (q (w 0x1fb43f587e9070e 0xd3c39780010fc6 0x10ea016c4b50e52 0xae24e83190056) (w 0x1c5f880ff0011 0x40c787b48073 0x35c28c8176807b 0x4642348351021a))) (q (q (w 0x2ec33f89691c1a 0x1d408f80350d32 0xfe05a8bbb0076 0x228401f80330079) (w 0x5600a802d002e 0x2d401ec1a502b9 0xb400a80b3002e 0x12e4c88136802b)) (q (w 0x213420f81ad03e5 0xfec384823f132e 0xe6c02a80330cde 0xa6014800510e2) (w 0x12e002804b00c9 0x14438806908f1 0x136000800d0fa6 0x2d4026801d0079))))))) (q (q (q (q (q (q (w 0x400a87d3005a 0x12745044015801a 0xc4c081401d8286 0x273c4b584bd061e) (w 0x15fc6d18a210b96 0x1fcc29f853b0a6a 0x2400e866f1b26 0xec09e8007006a)) (q (w 0x42c017402d802a 0x1f8c3f587b50eee 0x26f42e1871b0002 0x1fb407d801d1b26) (w 0x54012802d0066 0x5c09e8039002e 0x740dc8016803b 0x44c31b8584805b))) (q (q (w 0x8cc09380ab0872 0xb400b813d007e 0x462016c01d002a 0x1a6403080bb01d6) (w 0xb405980af006a 0x7400a8017016a 0x2c0c24d83aa802b 0x41c0b9401d81de)) (q (w 0x4bc5b386210476 0xd442908b25083e 0x174c2ec819e805b 0x11c4463844307f6) (w 0x1fa4065835e805f 0x110c2238475005a 0x24236801d07aa 0x4f400a8025000e)))) (q (q (q (w 0x119c53d4039802e 0x14b201cc0150072 0xb400e87b51a92 0x1240e881f2803b) (w 0x741d4846700c6 0xe403e803301f6 0x54012803b027a 0x540128079002e)) (q (w 0x17ec05f401d8392 0x2cc012402d81e2 0x2eec56a802d006a 0x7405a8015024e) (w 0x2d400a876b002e 0x1e2200ec017003a 0x1ac449858302ca 0x12c00f87b708e2))) (q (q (w 0x4005801d002a 0x10e42b5804c803f 0x2b54016803500ca 0x7c05a8233024e) (w 0x743e98005002a 0x2e4014401f801a 0x7c01d80010096 0x76006801d0fa6)) (q (w 0x7c00e80b50ed5 0x5600687d3002a 0x6200ec0e503ed 0x9400b81bf027e) (w 0x1fac00e8008803f 0x5c417182510486 0xdac13b816102ea 0x1f405180a90e9e))))) (q (q (q (q (w 0x1a140128001003e 0x5a00ec01505d6 0x76012801d1532 0x1efc14a85a50e79) (w 0x1cbc3e087c30f6e 0x22a41f7401f869e 0x7c0b08b6f037a 0x7400080150016)) (q (w 0x333c3d04029802e 0x2a43bb800903ba 0x7400f80290146 0x400a800b002e) (w 0x5c00f8a9902c2 0x76000800b002a 0x7e00e8387005d 0x2554293829304b1))) (q (q (w 0x1443f4801f0152 0x400584250fde 0x12d43948161004a 0x92005c017002a) (w 0x2e00580171532 0x2a64004813f0301 0x2a44c881bc803f 0xa40d4801e8053)) (q (w 0x2c00287d3004a 0x2e0068001003a 0x1a1403e80a30e9d 0xbac0fa88c31a0e) (w 0x2bf400a85cf0012 0x1c005802501ee 0x7e1498776803b 0x341c03e80a306f6)))) (q (q (q (w 0x24014c13f0316 0x2bf400a816105d6 0x1c00b80250016 0x79c09a8b70805b) (w 0x333c0ad402f8622 0x1f4a017ca99005e 0xbc10b800d003a 0x2c012802d0fa6)) (q (w 0x1ff2005c00d0002 0x254a00ec161015a 0x87c42280e5011e 0x1fac1c3800900ee) (w 0x22fc17185c30e36 0x5843da80150f5a 0x5c00580270fda 0xb8c008402d800e))) (q (q (w 0x1fb433482950f5a 0x1cbc368858b0c46 0x5840058015069e 0x15c008c017005a) (w 0x406a80ad0002 0x1ed4008800b002e 0x17142ec8a5a8023 0x5e46a589d90056)) (q (w 0x4c0d981150512 0x11d45a4807d0a5a 0xe1c004879b0eee 0x9c3f187eb0fd2) (w 0xbac0038011002e 0x1a0c0008a2b0e52 0x2c2e1871b04e2 0x1f40094007802a)))))) (q (q (q (q (q (w 0x352c5a082890882 0xbac3cd877708ea 0x16e400a80010fc6 0x1ed400880070016) (w 0x1e005801108fa 0x74003800100ad 0x1e0058001000e 0x5c00580270031)) (q (w 0x5417581610052 0x2d6a008c007002e 0x8c017401386a2 0x2c00380110fa6) (w 0xc4003c00d0002 0x460dc81ae8017 0xc04d85eb0069 0x1c0bd811d0007))) (q (q (w 0x4600580170022 0x5663e82351c69 0x62200cc007034d 0x1c0a484231186) (w 0x5c005801d8376 0x17431b84da8047 0x8c05a8129024e 0x4400b800b0292)) (q (w 0xd7c00a86948023 0x5c0058019000e 0xa8417240158022 0x2cec27388171ada) (w 0xd3c3858015044a 0x1fb40b080110fce 0x1e5443e40118fd2 0xdc112807d09c2)))) (q (q (q (w 0x5c00581490fe2 0xd2200ac0070002 0x1f443e8001030a 0x5414a88bf06f6) (w 0x5c0a4801105d6 0x36cc30540158016 0x1a542758791026a 0x43f884f7044a)) (q (w 0x1f9c0058017000e 0x32bc53f4019802a 0x1c008825b05f2 0x6400a87e70016) (w 0x892005c017023a 0x2e00a800b02b2 0x1ea011c0070fc9 0x8c22782950412))) (q (q (w 0x64008800b0b16 0x16a4366833e8017 0x20241ae807b140a 0xb8c207844f044a) (w 0xa541a787ad117e 0x188c53c889f0046 0x543f380190016 0x1fb4008800d0002)) (q (w 0x68c03a400b8fd2 0x560c680968023 0x1fec2e3871d1019 0x1c00087f10fee) (w 0x409240198fce 0x5c012801d0032 0x1fac3878776804f 0xa600387ef0fca))))) (q (q (q (q (w 0x2702013c0270fd9 0x142c504894f0932 0x28fc2a1852e8057 0x1e5c04987a108fe) (w 0x1f943988777070e 0xbac237850b0f6a 0x170c3a0834f0eae 0xec015811502c2)) (q (w 0x2c0038027002e 0x21841a482228057 0x13bc1ef81910cda 0x21240ab80450122) (w 0x1e3c2e6852d0eb2 0x1ddc09189411a92 0x1ed43f280430766 0x1bbc3f380070002))) (q (q (w 0x1d5c17586d90b8e 0x5841388701069e 0x1fb43f5800b0056 0x3400e87d28057) (w 0xccc356402d8056 0x1d24363820304ae 0xa8c22983b710b6 0x2a4c0a8878f0eee)) (q (w 0x269c2d185a91186 0x27c1c381f50b1e 0x1f4c3f187e50766 0x1a04003800d0002) (w 0xbe2e3871d0dde 0x160c67283a90c65 0x15640c280ed13de 0xac017800a8063)))) (q (q (q (w 0x1fac013802d0fce 0xc00440278fda 0x1ed2001cccf02fa 0xae0b080070356) (w 0x1634543402d804e 0x1de46fa8727030e 0x1fe43f887f706d2 0xd22017c0070002)) (q (w 0xbc1b481710062 0x42e388b90dde 0xb401380070016 0xd2445f4027802e) (w 0x18ea016c7530002 0x308c20e80f305f6 0x20241d58b850b46 0x2d6c2238c851a5a))) (q (q (w 0x6e4013402f9b6a 0x1d4c1a44033802e 0x1d2201ac00b0002 0x6dc144820513be) (w 0x2d40038001016e 0xd401380171142 0x22841a786d10cd2 0x1fb40138033002e)) (q (w 0x269c667808c8067 0x19a40008349016a 0xcc450834f0da2 0xce3f68027002e) (w 0xd63bc8df501b5 0xde00b836906d6 0x1bc43f88027004a 0x22e4340800114f2)))))))) (q (q (q (q (q (w 0xe600380330b8e 0x8ac672893116dd 0x9c01287ad0642 0x1fb40198039002e) (w 0xae01580328073 0x29e43788037004d 0xcc2e388b90d02 0x400387f10056)) (q (w 0x3e0078776804f 0xc84016802f0691 0xa5445f87ad06c2 0xe4000800b004e) (w 0x2e3f680070066 0x3e003800f0fc9 0x9400683690fa5 0x171c3408028804f))) (q (q (w 0x9c00580050032 0xc5c09a8010800b 0x2d44508003186a 0x401a87f08023) (w 0x22e4377800f000e 0x441b585c70d02 0x343e98025000a 0x1fb400080270016)) (q (w 0x369425c8d96800b 0x1d4c36a851f1006 0x34b44f483aa801f 0x36d428f8351190a) (w 0x4438836d0726 0x2c3e98005000e 0x15c0054011801a 0x4008800f0002)))) (q (q (q (w 0x3400587d3000a 0x339425f8b6e801f 0x222c0f3401186a2 0x39a00cc1f10022) (w 0x4d45b78109032e 0x333c672818306a2 0x400c831105da 0x3e400cc00d0fa6)) (q (w 0x9e0058005001e 0x6400687d30062 0x14003800b001e 0xc5c01087908053) (w 0x9c00980290043 0x4002800f0032 0x16006800b0fa6 0x5a005c0070299))) (q (q (w 0x3e00285b9024e 0x94002847d0015 0x1fbc0f880508017 0x66c11a80668027) (w 0x702012c0070002 0x1fba013c18501ce 0x5c3f48013004a 0x5434740138016)) (q (w 0x1043f44015826a 0x5c57e854b002a 0x5a009c0130016 0x4c00587ef004a) (w 0xda400540138fd2 0x98a00ac00d0fa6 0x1604444800900b6 0x333c4b1858315be))))) (q (q (q (w 0x20a457d4025830a 0xa60a480e101ce 0x41a4822b0ecd 0x33c00b800302c2) (w 0xae0058013000a 0x2c00285590049 0x1b1c19d84a4804b 0x5400083490ece)) (q (w 0x5c015802502c2 0x1fbc0098005019e 0x9467282ec8027 0x222c00088891186) (w 0x4c005800d0fa6 0x3400081fa801b 0x540678004802b 0x150c1a486b6804b))) (q (w 0x8400280011b76 0x340098001004a 0x33c3ce4021802a 0x843fd87af03b2) (w 0x4009800d002a 0xd800a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,193),(1,100615985537070),(2,240),(3,207),(5,158),(6,248),(7,16711999534),(8,1121496923200757894),(11,182),(12,136904231346209),(13,1085460979356147758),(14,1035946124077424686),(15,79169199677487),(17,78),(19,69519986852330817723711535),(20,8486470648442263846959),(35,15906488491),(41,75264524642103369622093968),(44,1035913680900112412),(47,37222724827711275799777736282075684896),(57,132503030603822),(96,7600774713178969194528),(112,8486326515111373619247),(122,7895909108658951815200),(124,16711950481),(136,4462655056206179551408873255616652),(152,8486331036855090610223),(153,8486331036855224827951),(160,118208171581585),(169,1360184397399375886),(170,8486470661088258187311),(176,64),(202,7139648364731692623850642025480217),(227,75264524642103917632946326),(306,1121528813870252205),(373,432),(420,12886179901),(423,413),(430,12986944724889504055321),(512,136905372737693),(574,16712081633),(582,1008923428546789520),(714,13208332681419566997542),(739,424),(818,53332219789341),(834,3547439),(867,35738154827808),(887,3481935),(907,1121523862846480534),(910,3481959),(921,1121528812863414441),(940,463919145969901590),(946,69521130482871455388450832),(947,35738154893344),(949,136905372786854),(1054,8265136755452319170704),(1075,9187523502031762809013),(1086,968374535870169230),(1121,10671579270),(1219,100949106403997718168084494),(1230,8264825971336050040848),(1238,1121528813870301390),(1320,126458870390880),(1405,100616455241874),(1406,127005875232903),(1407,1121523315238314134),(1453,136904298659993),(1455,136905372786886),(1639,100615985537171),(1727,87421711687819),(1777,1121528813870096557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394387 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0xe0058003002d 0x1e4c3b689870f31 0x123441e81108027 0x13c0f982651bc6) (w 0x2bfc10581c10e2e 0x38457d81830b72 0x140a081490012 0x1d9200ac007199e)) (q (w 0xd740094021933a 0x8c010808908a2 0xd3c38580091afe 0x1f9c00385c70dde) (w 0x333c07081150fd2 0x35fc0294013802a 0x4400a80130012 0x1420080190002))) (q (q (w 0x1c00b8ccf001a 0x9a004c0030016 0x333c0048afd028a 0xe0058003002e) (w 0x6409a80070181 0x2c00b835116b6 0xd445ad87e9001a 0x1802004c00d002e)) (q (w 0x111c00d8073008e 0x1400380f500be 0x7401187e70ade 0xc00b856f0032) (w 0x1fa4004800d0016 0x3423e80048013 0x26006800f0012 0x18f409882ef0265)))) (q (q (q (w 0xa2007c0050e66 0x24005801702aa 0x29442ca4011800e 0x19943d24013901e) (w 0x65440740158ffe 0x45409a87590f32 0x16200dc321063a 0x4a00ec7ab0766)) (q (w 0x6c0fa801d0cca 0xc8400784e1002a 0x1b1c3b3828f0516 0x400887e70692) (w 0x171c38e834f0e16 0x2400b8161000e 0x3e005800d0006 0x5841a4801f0d8d))) (q (q (w 0x3c001800101f2 0x62000c009001a 0x34005800108fa 0x1f40a94001800a) (w 0x524342887d038e 0xbac0fa88c310ce 0x1c3b58b5f135a 0x3457e85b90012)) (w 0x5c002800b0002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h55 h57 h59 h61 h80 h95 h97 h109 h111 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u53 := (R (R (R Z4060 u29 29) u93 93) u117 117)
  have u62 := (R (R (R Z4064 u29 29) u93 93) u126 126)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394387 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4108,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z937,(R u109 Z1887 109),(R (R Z2909 u119 119) u128 128)⟩,⟨Z305,(R (R Z1177 u95 95) u119 119),Z2056,Z3335⟩,⟨(R u65 Z452 65),Z1343,Z2247,Z3722⟩,⟨Z645,(R u63 Z1572 63),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3912⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z974 18),(R u98 Z1949 98),(R (R (R Z3016 u114 114) u121 121) u126 126)⟩,⟨Z334,Z1200,Z2117,Z3464⟩,⟨Z524,Z1394,Z2269,Z3794⟩,⟨(R Z718 u80 80),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z2646 u113 113) u119 119) u123 123),(R (R Z3945 u29 29) u93 93)⟩⟩,⟨⟨Z194,(R u53 Z1027 53),(R (R Z2008 u111 111) u119 119),(R Z3123 u128 128)⟩,⟨Z362,Z1225,Z2170,Z3560⟩,⟨Z551,Z1421,(R (R u109 Z2324 109) u111 111),Z3837⟩,⟨(R (R Z776 u95 95) u111 111),Z1778,Z2682,Z3977⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1113 82),Z2031,(R u63 Z3269 63)⟩,⟨(R Z404 u80 80),(R u18 Z1293 18),Z2223,Z3635⟩,⟨Z593,Z1500,Z2370,Z3881⟩,⟨Z793,(R u34 Z1811 34),(R u62 (R u53 Z2762 53) 62),Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4118,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z951,(R u34 Z1910 34),(R u57 Z2922 57)⟩,⟨Z310,Z1182,Z2060,Z3385⟩,⟨Z497,(R Z1364 u59 59),Z2254,Z3756⟩,⟨(R u109 Z653 109),Z1617,(R u57 (R u53 Z2499 53) 57),Z3919⟩⟩,⟨⟨Z139,(R u18 Z985 18),Z1965,Z3087⟩,⟨Z341,Z1210,(R u34 Z2128 34),Z3489⟩,⟨Z530,Z1400,Z2273,Z3803⟩,⟨Z722,(R u98 Z1739 98),Z2654,Z3952⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1071 u81 81) u93 93) u117 117),Z2013,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z378,Z1229,(R Z2193 u59 59),Z3575⟩,⟨Z557,Z1426,(R u62 Z2343 62),Z3859⟩,⟨Z781,Z1789,(R Z2695 u114 114),Z4019⟩⟩,⟨⟨Z275,(R u82 Z1120 82),Z2041,(R u63 Z3273 63)⟩,⟨(R u1 Z417 1),(R u82 Z1316 82),Z2229,Z3651⟩,⟨Z605,(R u62 Z1519 62),(R u63 Z2399 63),Z3885⟩,⟨Z797,(R u98 Z1828 98),(R (R (R Z2801 u114 114) u117 117) u126 126),(R (R Z4056 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4137,(R u1 Z101 1),(R u1 Z101 1)⟩,Z962,(R u98 Z1932 98),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨Z318,Z1189,Z2064,Z3399⟩,⟨(R Z509 u66 66),Z1370,Z2258,Z3761⟩,⟨Z671,Z1629,(R (R Z2616 u55 55) u59 59),Z3925⟩⟩,⟨⟨Z172,(R u82 Z1007 82),(R Z1982 u55 55),(R Z3094 u59 59)⟩,⟨Z345,Z1214,(R u98 Z2152 98),Z3498⟩,⟨Z542,Z1404,(R u125 (R u109 Z2308 109) 125),Z3827⟩,⟨Z747,Z1754,Z2665,Z3963⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1081 18),Z2020,(R u63 Z3235 63)⟩,⟨Z389,(R u57 Z1239 57),Z2200,Z3614⟩,⟨Z562,Z1430,(R u62 Z2349 62),Z3864⟩,⟨Z785,(R Z1794 u97 97),(R u53 Z2710 53),Z4030⟩⟩,⟨⟨Z282,Z1140,Z2045,Z3319⟩,⟨(R u65 Z434 65),(R u82 Z1325 82),Z2233,Z3686⟩,⟨(R Z614 u80 80),(R (R Z1548 u93 93) u126 126),Z2448,Z3897⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),(R Z2880 u55 55),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4163,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z967 u81 81),(R u98 Z1942 98),(R u62 Z2978 62)⟩,⟨Z329,Z1196,(R u109 Z2091 109),Z3445⟩,⟨Z517,(R (R Z1389 u95 95) u123 123),Z2265,Z3784⟩,⟨Z703,(R (R Z1653 u80 80) u95 95),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3934⟩⟩,⟨⟨Z187,(R u82 Z1011 82),Z1991,(R (R Z3118 u123 123) u128 128)⟩,⟨Z349,Z1218,(R u98 Z2160 98),Z3545⟩,⟨Z546,Z1412,(R u125 (R u109 Z2312 109) 125),Z3831⟩,⟨(R (R Z772 u80 80) u111 111),Z1766,Z2678,Z3969⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1103 82),Z2027,(R u63 (R u62 Z3265 62) 63)⟩,⟨(R Z400 u80 80),(R (R (R Z1286 u81 81) u93 93) u121 121),(R Z2218 u111 111),Z3619⟩,⟨Z574,Z1438,(R u109 Z2359 109),Z3874⟩,⟨Z789,(R u34 Z1800 34),Z2753,Z4039⟩⟩,⟨⟨(R Z296 u66 66),(R Z1154 u55 55),Z2052,Z3327⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),Z2240,Z3703⟩,⟨Z618,(R u63 Z1560 63),Z2459,Z3903⟩,⟨Z926,Z1850,Z2898,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4110,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z938 u17 17),(R u109 Z1893 109),(R (R Z2910 u119 119) u128 128)⟩,⟨Z307,(R (R Z1179 u95 95) u119 119),Z2057,Z3337⟩,⟨Z455,Z1344,Z2250,Z3724⟩,⟨Z646,(R u63 Z1573 63),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3914⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z981 18),Z1955,Z3071⟩,⟨Z335,Z1202,(R u34 Z2119 34),Z3465⟩,⟨Z525,Z1395,Z2270,Z3799⟩,⟨(R Z719 u80 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2647,Z3946⟩⟩,⟨⟨(R u1 Z199 1),(R u53 Z1039 53),(R (R Z2009 u111 111) u119 119),(R u62 Z3194 62)⟩,⟨Z373,Z1226,Z2172,Z3561⟩,⟨Z554,Z1423,Z2329,Z3840⟩,⟨Z778,Z1779,Z2683,Z3979⟩⟩,⟨⟨Z244,(R u82 Z1114 82),Z2034,(R u63 Z3270 63)⟩,⟨(R Z405 u80 80),(R u18 Z1299 18),Z2224,Z3639⟩,⟨Z594,(R u62 Z1513 62),(R u63 Z2388 63),Z3882⟩,⟨Z794,(R u34 Z1813 34),(R u62 Z2767 62),(R (R Z4050 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4120,(R u1 Z89 1),(R u1 Z89 1)⟩,Z952,(R u34 Z1916 34),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨Z314,Z1184,Z2061,Z3392⟩,⟨Z498,(R Z1366 u59 59),Z2255,Z3758⟩,⟨(R u109 Z657 109),Z1620,Z2594,Z3922⟩⟩,⟨⟨Z146,(R u82 Z997 82),Z1969,Z3091⟩,⟨Z342,Z1211,(R u98 Z2145 98),Z3493⟩,⟨Z531,Z1401,Z2274,Z3806⟩,⟨(R Z723 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2655,Z3955⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1074 u81 81) u93 93) u117 117),Z2016,(R u62 (R Z3199 u61 61) 62)⟩,⟨Z379,Z1231,(R Z2195 u59 59),Z3579⟩,⟨Z558,Z1427,Z2344,Z3860⟩,⟨Z782,Z1790,(R Z2696 u114 114),Z4022⟩⟩,⟨⟨Z276,(R u82 Z1121 82),Z2042,(R u63 Z3274 63)⟩,⟨(R u1 Z423 1),(R u82 Z1319 82),Z2230,Z3680⟩,⟨Z607,(R u62 Z1520 62),(R u63 Z2401 63),Z3886⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1829 98),(R (R (R Z2804 u114 114) u117 117) u126 126),(R (R Z4059 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4139,(R u1 Z102 1),(R u1 Z102 1)⟩,Z963,(R u98 Z1936 98),Z2965⟩,⟨Z320,Z1190,(R u57 Z2067 57),Z3434⟩,⟨(R Z510 u66 66),Z1375,Z2259,Z3762⟩,⟨Z679,Z1630,(R (R Z2619 u55 55) u59 59),Z3928⟩⟩,⟨⟨Z175,(R u82 Z1008 82),(R Z1983 u55 55),(R Z3096 u59 59)⟩,⟨Z346,Z1215,(R u98 Z2154 98),Z3517⟩,⟨Z543,Z1406,(R u109 Z2309 109),Z3828⟩,⟨Z748,Z1763,(R Z2670 u50 50),Z3964⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1087 18),Z2021,(R u63 Z3236 63)⟩,⟨Z391,(R u57 Z1251 57),Z2205,Z3616⟩,⟨Z564,Z1432,(R Z2351 u45 45),Z3866⟩,⟨Z786,(R Z1795 u97 97),(R (R (R u53 Z2721 53) u55 55) u61 61),(R (R Z4034 u29 29) u93 93)⟩⟩,⟨⟨Z287,Z1141,Z2046,Z3321⟩,⟨(R u65 Z437 65),(R u82 Z1328 82),Z2235,Z3688⟩,⟨Z615,(R (R Z1549 u93 93) u126 126),Z2450,Z3900⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1839 98),(R Z2881 u55 55),Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z969 u81 81),(R u98 Z1943 98),Z3007⟩,⟨Z330,Z1197,Z2094,Z3449⟩,⟨Z518,(R (R Z1390 u95 95) u123 123),Z2266,Z3787⟩,⟨Z704,(R (R Z1654 u95 95) u128 128),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3936⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1012 82),Z1997,(R (R Z3119 u123 123) u128 128)⟩,⟨Z350,Z1222,(R u98 Z2161 98),Z3546⟩,⟨Z547,Z1413,(R u125 (R u109 Z2319 109) 125),Z3832⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z1768 u33 33),Z2679,Z3970⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1107 82),Z2028,(R u63 (R u62 Z3266 62) 63)⟩,⟨(R Z401 u80 80),(R (R (R Z1287 u81 81) u93 93) u121 121),(R (R Z2219 u111 111) u123 123),Z3620⟩,⟨Z587,Z1439,(R u109 Z2362 109),Z3875⟩,⟨Z790,(R u34 Z1801 34),(R u62 (R u53 Z2755 53) 62),Z4041⟩⟩,⟨⟨(R Z299 u66 66),(R Z1155 u55 55),Z2053,Z3328⟩,⟨(R u65 Z447 65),(R u82 Z1334 82),Z2241,Z3706⟩,⟨Z619,(R u63 Z1562 63),Z2460,Z3906⟩,⟨Z934,Z1852,Z2904,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,(R (R Z1901 u97 97) u117 117),(R Z2911 u128 128)⟩,⟨Z308,(R (R Z1180 u95 95) u119 119),Z2058,Z3339⟩,⟨Z486,Z1349,Z2252,Z3726⟩,⟨(R u109 Z648 109),Z1606,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3916⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z982 18),Z1958,Z3085⟩,⟨Z336,Z1203,(R u34 Z2122 34),Z3467⟩,⟨Z528,Z1398,Z2271,Z3800⟩,⟨(R Z720 u80 80),(R u98 Z1735 98),Z2652,Z3949⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1044 u17 17) u29 29),(R (R Z2010 u111 111) u119 119),(R u62 Z3196 62)⟩,⟨Z374,Z1227,Z2179,Z3572⟩,⟨Z555,Z1424,(R u62 Z2341 62),Z3854⟩,⟨Z779,Z1780,Z2690,Z4017⟩⟩,⟨⟨Z249,(R u82 Z1115 82),Z2039,(R u63 Z3271 63)⟩,⟨Z406,(R u18 Z1303 18),Z2226,Z3641⟩,⟨Z595,(R u62 Z1515 62),(R u63 Z2390 63),Z3883⟩,⟨Z795,(R u98 Z1826 98),(R u62 Z2768 62),(R (R Z4053 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4122,(R u1 Z99 1),(R u1 Z99 1)⟩,Z960,(R u34 Z1917 34),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨Z315,Z1185,Z2062,Z3395⟩,⟨Z501,(R Z1367 u59 59),Z2256,Z3759⟩,⟨(R u109 Z659 109),Z1623,Z2604,Z3923⟩⟩,⟨⟨Z158,(R u82 Z998 82),Z1971,(R Z3092 u59 59)⟩,⟨Z343,Z1212,(R u98 Z2148 98),Z3495⟩,⟨Z539,Z1402,Z2275,Z3823⟩,⟨Z724,Z1746,Z2656,Z3957⟩⟩,⟨⟨(R u1 Z213 1),Z1076,Z2017,(R u62 (R Z3200 u61 61) 62)⟩,⟨Z383,Z1234,(R Z2196 u59 59),Z3587⟩,⟨Z559,Z1428,(R u62 Z2345 62),Z3861⟩,⟨Z783,Z1791,(R Z2697 u114 114),Z4023⟩⟩,⟨⟨Z277,Z1129,Z2043,Z3317⟩,⟨(R u1 Z424 1),(R u82 Z1322 82),Z2231,Z3683⟩,⟨(R Z612 u80 80),Z1538,(R u63 Z2402 63),Z3895⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z2859,(R (R Z4061 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4154,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z964 u81 81),(R u98 Z1937 98),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z323,Z1191,(R u57 Z2080 57),Z3437⟩,⟨Z512,Z1381,Z2261,Z3763⟩,⟨Z681,Z1631,(R (R Z2620 u55 55) u59 59),Z3929⟩⟩,⟨⟨Z176,(R u82 Z1009 82),(R Z1984 u55 55),Z3111⟩,⟨Z347,Z1216,(R u98 Z2157 98),Z3540⟩,⟨Z544,Z1407,(R u125 (R u109 Z2310 109) 125),Z3829⟩,⟨Z749,Z1764,(R Z2671 u50 50),(R (R Z3965 u29 29) u93 93)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1089 18),Z2025,(R u63 Z3246 63)⟩,⟨Z395,(R (R Z1256 u17 17) u29 29),Z2211,Z3617⟩,⟨Z565,Z1433,(R u109 Z2356 109),Z3868⟩,⟨Z787,(R Z1796 u97 97),(R (R (R u53 Z2722 53) u55 55) u61 61),Z4035⟩⟩,⟨⟨Z288,(R Z1151 u55 55),Z2047,Z3323⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),Z2236,Z3692⟩,⟨(R Z616 u80 80),(R (R Z1550 u93 93) u126 126),Z2456,Z3901⟩,⟨Z917,(R u98 Z1840 98),(R Z2883 u55 55),Z4070⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z971 18),(R u98 Z1944 98),(R (R (R Z3012 u114 114) u121 121) u126 126)⟩,⟨Z331,Z1198,(R u109 Z2103 109),Z3460⟩,⟨Z519,(R (R Z1392 u95 95) u123 123),Z2267,Z3789⟩,⟨Z714,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2644 u113 113) u123 123),Z3938⟩⟩,⟨⟨(R Z190 u66 66),Z1021,(R (R Z2005 u111 111) u119 119),(R (R Z3120 u123 123) u128 128)⟩,⟨Z351,Z1223,(R u98 Z2163 98),Z3553⟩,⟨Z548,Z1414,(R u125 (R u109 Z2321 109) 125),Z3833⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R Z1770 u33 33),Z2680,Z3972⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1108 82),Z2029,(R u63 (R u62 Z3267 62) 63)⟩,⟨Z402,Z1288,(R (R Z2221 u111 111) u123 123),Z3632⟩,⟨Z588,Z1444,(R u109 Z2364 109),Z3876⟩,⟨Z791,(R u34 Z1802 34),(R u53 Z2757 53),Z4044⟩⟩,⟨⟨Z300,Z1156,Z2054,Z3331⟩,⟨(R u65 Z449 65),Z1337,Z2242,Z3716⟩,⟨Z620,(R u63 Z1563 63),Z2472,Z3907⟩,⟨Z935,(R u53 Z1868 53),(R (R Z2906 u119 119) u128 128),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4115,(R u65 Z28 65),(R u65 Z28 65)⟩,Z950,(R u34 Z1906 34),(R u57 Z2920 57)⟩,⟨Z309,(R (R Z1181 u95 95) u119 119),Z2059,Z3341⟩,⟨Z489,Z1355,Z2253,Z3745⟩,⟨(R u109 Z651 109),Z1607,(R (R Z2487 u80 80) u128 128),Z3918⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z983 18),Z1959,Z3086⟩,⟨Z340,Z1208,(R u34 Z2125 34),Z3488⟩,⟨Z529,Z1399,Z2272,Z3801⟩,⟨(R Z721 u80 80),(R u98 Z1736 98),Z2653,Z3950⟩⟩,⟨⟨(R u1 Z207 1),Z1052,Z2011,(R u62 Z3197 62)⟩,⟨Z377,Z1228,(R Z2191 u59 59),Z3574⟩,⟨Z556,Z1425,Z2342,Z3858⟩,⟨Z780,Z1781,Z2691,(R (R Z4018 u29 29) u93 93)⟩⟩,⟨⟨Z261,(R u82 Z1119 82),Z2040,(R u63 Z3272 63)⟩,⟨(R u1 Z411 1),(R u18 Z1305 18),Z2228,Z3644⟩,⟨Z599,(R u62 Z1516 62),(R u63 Z2392 63),Z3884⟩,⟨Z796,(R u98 Z1827 98),Z2795,(R (R Z4054 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4135,(R u1 Z100 1),(R u1 Z100 1)⟩,Z961,(R u34 Z1922 34),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨Z317,Z1187,Z2063,Z3397⟩,⟨Z504,Z1369,Z2257,Z3760⟩,⟨(R Z665 u93 93),Z1628,(R (R Z2615 u55 55) u59 59),(R (R Z3924 u29 29) u93 93)⟩⟩,⟨⟨Z159,(R u82 Z1000 82),(R Z1979 u55 55),(R Z3093 u59 59)⟩,⟨Z344,Z1213,(R u98 Z2151 98),Z3496⟩,⟨Z541,Z1403,(R u109 Z2307 109),Z3826⟩,⟨Z735,Z1751,Z2664,Z3959⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1077 18),Z2019,(R u62 (R Z3201 u61 61) 62)⟩,⟨Z385,Z1235,Z2198,Z3613⟩,⟨Z560,Z1429,(R u62 Z2348 62),Z3862⟩,⟨Z784,Z1792,(R Z2699 u114 114),Z4025⟩⟩,⟨⟨Z281,Z1130,Z2044,Z3318⟩,⟨(R u1 Z426 1),(R u82 Z1323 82),Z2232,Z3684⟩,⟨(R Z613 u80 80),Z1540,Z2435,Z3896⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),Z2878,(R (R Z4063 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z966 u81 81),(R u98 Z1938 98),(R u62 Z2977 62)⟩,⟨Z328,Z1192,(R (R Z2086 u33 33) u45 45),Z3439⟩,⟨Z513,(R Z1388 u95 95),Z2262,Z3764⟩,⟨Z688,Z1643,Z2630,Z3931⟩⟩,⟨⟨Z184,(R u82 Z1010 82),Z1985,Z3117⟩,⟨Z348,Z1217,(R u98 Z2158 98),Z3543⟩,⟨Z545,Z1410,(R u109 Z2311 109),Z3830⟩,⟨Z750,Z1765,(R Z2673 u50 50),Z3966⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1094 18),Z2026,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z398,Z1264,(R (R Z2217 u111 111) u123 123),Z3618⟩,⟨Z573,Z1437,(R u109 Z2357 109),Z3873⟩,⟨Z788,Z1799,(R (R (R u53 Z2726 53) u55 55) u61 61),Z4038⟩⟩,⟨⟨Z293,(R Z1153 u55 55),Z2051,Z3325⟩,⟨(R u65 Z443 65),(R u82 Z1331 82),Z2239,Z3697⟩,⟨(R Z617 u80 80),(R (R Z1551 u93 93) u126 126),Z2458,(R (R Z3902 u29 29) u93 93)⟩,⟨Z924,(R u98 Z1841 98),(R Z2884 u55 55),Z4073⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z972 18),(R u98 Z1948 98),(R (R (R Z3013 u114 114) u121 121) u126 126)⟩,⟨Z333,Z1199,(R (R Z2114 u97 97) u121 121),Z3463⟩,⟨Z522,(R (R Z1393 u95 95) u123 123),Z2268,Z3793⟩,⟨Z716,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2645 u119 119) u123 123),Z3940⟩⟩,⟨⟨(R Z191 u66 66),Z1023,(R Z2006 u111 111),(R (R Z3122 u123 123) u128 128)⟩,⟨Z352,Z1224,Z2166,Z3559⟩,⟨Z550,Z1418,(R u125 (R u109 Z2322 109) 125),Z3835⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1777,Z2681,Z3975⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1109 82),Z2030,(R u63 (R u62 Z3268 62) 63)⟩,⟨(R Z403 u80 80),(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3633⟩,⟨Z590,Z1446,Z2368,Z3880⟩,⟨Z792,(R u34 Z1810 34),(R u62 (R u53 Z2761 53) 62),Z4046⟩⟩,⟨⟨Z302,Z1161,Z2055,Z3333⟩,⟨(R u65 Z450 65),Z1341,Z2243,Z3719⟩,⟨(R (R Z643 u29 29) u45 45),(R u63 Z1571 63),(R (R Z2482 u111 111) u128 128),Z3909⟩,⟨Z936,(R u109 Z1880 109),(R (R Z2907 u119 119) u128 128),Z4105⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
