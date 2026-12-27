import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2486547 : Store4 := (node (node (node (node (node (lf 155653) (lf 12416606375) (lf 7181492323) (lf 3506473)) (node (lf 5704425491) (lf 112713432342661) (lf 7315742763) (lf 3244397)) (node (lf 8117414157133615939732) (lf 14027432081) (lf 958563) (lf 8117414157133615939732)) (node (lf 2617548809) (lf 977398781112287384) (lf 9445872513899808129212) (lf 2617548809))) (node (node (lf 1122313) (lf 9224227824150620029098) (lf 107598678076773038304280612) (lf 3522881)) (node (lf 702645114753925252) (lf 15436792007) (lf 13429734148749317144652) (lf 3187075)) (node (lf 12819095703) (lf 14430134419) (lf 2007251) (lf 12819095703)) (node (lf 1053944579064422562) (lf 68725718556749) (lf 2105585) (lf 1053944579064422562))) (node (node (lf 112710479126669) (lf 139100906021021) (lf 108203214782563847118798918) (lf 3178833)) (node (lf 10330573011789929414664) (lf 8560262142083443769540) (lf 16980484301) (lf 1736788)) (node (lf 10805813393) (lf 119311307415701) (lf 16980549845) (lf 10805813393)) (node (lf 7449600047) (lf 16980353181) (lf 3244301) (lf 7449600047))) (node (node (lf 10805715081) (lf 8657444897) (lf 7047274569) (lf 3244383)) (node (lf 102814874558611) (lf 7315496973) (lf 111225898279995991999184944) (lf 102814874558611)) (node (lf 6778298403) (lf 999917878962077846) (lf 2056411) (lf 6778298403)) (node (lf 16174686353) (lf 14967038111) (lf 3375389) (lf 16174686353)))) (node (node (node (lf 10872832132) (lf 12819259543) (lf 15504023779) (lf 3391797)) (node (lf 5704458261) (lf 125908377247941) (lf 15906726115) (lf 3342703)) (node (lf 2214846491) (lf 132505178546321) (lf 974947) (lf 2214846491)) (node (lf 1333122667527847944) (lf 104576584825608357357961242) (lf 16846282943) (lf 1333122667527847944))) (node (node (lf 4899086345) (lf 1548349) (lf 107598678076773038304034852) (lf 3211591)) (node (lf 1252017190694215698) (lf 48933703852041) (lf 139104127639781) (lf 3416479)) (node (lf 1318945) (lf 51132995625029) (lf 2056371) (lf 1318945)) (node (lf 12685025445) (lf 12839492372788972978204) (lf 3227907) (lf 12685025445))) (node (node (lf 148437157003280) (lf 4228341807) (lf 131407277777095) (lf 3391829)) (node (lf 88520954912905) (lf 8560262142083443753096) (lf 62129856897071) (lf 1966192)) (node (lf 2617548835) (lf 9002984002601856041108) (lf 205616661184598) (lf 2617548835)) (node (lf 16040452267) (lf 139103053652125) (lf 3260687) (lf 16040452267))) (node (node (lf 7674638256168252833928) (lf 1441222253529661472) (lf 7584161865) (lf 3228003)) (node (lf 120409073901723) (lf 15906480325) (lf 111225898279994892218925104) (lf 120409073901723)) (node (lf 6778298373) (lf 48934106603545) (lf 2072701) (lf 6778298373)) (node (lf 417811) (lf 14967054545) (lf 3522845) (lf 417811)))) (node (node (node (lf 4630585349) (lf 101167016493206) (lf 15504007331) (lf 3522869)) (node (lf 5704425477) (lf 1026937276964839556) (lf 1941613) (lf 3482023)) (node (lf 4228112407) (lf 6107603027) (lf 1007699) (lf 4228112407)) (node (lf 1342130966160039970) (lf 16846151899) (lf 140754267390142) (lf 1342130966160039970))) (node (node (lf 110510650499205) (lf 8389107771) (lf 9003074085041039229092) (lf 3457353)) (node (lf 14429659287) (lf 99135754527527676485861384) (lf 132507057823949) (lf 3383707)) (node (lf 2214830105) (lf 102762089264516544363790356) (lf 2007157) (lf 2214830105)) (node (lf 1062952877562298508) (lf 139103053766869) (lf 3350935) (lf 1062952877562298508))) (node (node (lf 11678236816) (lf 12819325087) (lf 1044962122311188646) (lf 3359063)) (node (lf 7969822190145161560200) (lf 1794253) (lf 16175194347) (lf 7969822190145161560200)) (node (lf 11476967587) (lf 65426780905495) (lf 8389615675) (lf 11476967587)) (node (lf 1450033) (lf 192420910940190) (lf 3277079) (lf 1450033))) (node (node (lf 10134659219) (lf 46734143692805) (lf 132506789388489) (lf 3457381)) (node (lf 85837127663781805736280084) (lf 1712209) (lf 132507192074417) (lf 85837127663781805736280084)) (node (lf 1368103) (lf 119311441764553) (lf 114852675792889672658288700) (lf 1368103)) (node (lf 1466515) (lf 1153043565163249824) (lf 3326241) (lf 1466515)))) (node (node (node (lf 4630814725) (lf 1531963) (lf 59930162520133) (lf 3350935)) (node (lf 86321931657349) (lf 179227241136199) (lf 68727060930661) (lf 3211639)) (node (lf 12819112095) (lf 14430150867) (lf 679987) (lf 12819112095)) (node (lf 12550758563) (lf 1810525) (lf 8658067569) (lf 12550758563))) (node (node (lf 109961364447364) (lf 8389107741) (lf 9003074085041038983332) (lf 3244363)) (node (lf 1253401) (lf 128107132035271) (lf 16175177933) (lf 138548935098396)) (node (lf 10805829789) (lf 102762974726248130400518164) (lf 7852564565) (lf 10805829789)) (node (lf 4228259887) (lf 16980353237) (lf 3547567) (lf 4228259887))) (node (node (lf 3288473609) (lf 1564847) (lf 57731273498697) (lf 3359067)) (node (lf 50031738724379) (lf 1679437) (lf 16040943791) (lf 50031738724379)) (node (lf 15235113123) (lf 103367511432038389123694614) (lf 16980599019) (lf 15235113123)) (node (lf 401425) (lf 1827031) (lf 3473689) (lf 401425))) (node (node (lf 1220629) (lf 11953940561512800755716) (lf 131957033566408) (lf 3408231)) (node (lf 121508719730843) (lf 1513271052884082704) (lf 9445818464106941382832) (lf 121508719730843)) (node (lf 11745419427) (lf 14564368585) (lf 139104664395965) (lf 11745419427)) (node (lf 1387172460931465252) (lf 1859683) (lf 3375401) (lf 1387172460931465252))))) (node (node (node (node (lf 141839281831940) (lf 12819308711) (lf 6913024035) (lf 3522857)) (node (lf 1946361877) (lf 125908377215173) (lf 7449960547) (lf 3309933)) (node (lf 8117414155484147122316) (lf 132505178579089) (lf 958547) (lf 8117414155484147122316)) (node (lf 1333091880531165192) (lf 1794139) (lf 9335178535360133824700) (lf 1333091880531165192))) (node (node (lf 1677795333) (lf 9224227824150620029082) (lf 107598382910851810972958756) (lf 3547567)) (node (lf 1237015) (lf 1646665) (lf 132507057873125) (lf 3219847)) (node (lf 14966579351) (lf 14698569875) (lf 2007219) (lf 14966579351)) (node (lf 12685025451) (lf 68725718556701) (lf 17249050865) (lf 12685025451))) (node (node (lf 10537246853) (lf 16980091037) (lf 108203214782563847118798886) (lf 3244369)) (node (lf 10330573015638421454856) (lf 7969930299079227113608) (lf 1957999) (lf 1753174)) (node (lf 10805780625) (lf 9003002018649834406084) (lf 16443547861) (lf 10805780625)) (node (lf 12819243183) (lf 139103053717709) (lf 3162383) (lf 12819243183))) (node (node (lf 11879456905) (lf 1441185969645944864) (lf 62129454227529) (lf 3277151)) (node (lf 120407060603027) (lf 14027432133) (lf 111225344864161882050265136) (lf 120407060603027)) (node (lf 6778298403) (lf 999917328870719638) (lf 2056379) (lf 6778298403)) (node (lf 1466419) (lf 14967087321) (lf 3391773) (lf 1466419)))) (node (node (node (lf 1089541) (lf 12819161239) (lf 15772459235) (lf 3424565)) (node (lf 1946329093) (lf 117111747289221) (lf 16040943843) (lf 3408241)) (node (lf 4228128799) (lf 16174948497) (lf 974931) (lf 4228128799)) (node (lf 1333122667527831560) (lf 14832853203) (lf 16040845503) (lf 1333122667527831560))) (node (node (lf 4899151881) (lf 499771) (lf 130307497681093) (lf 3342663)) (node (lf 1252047977422446610) (lf 99135754527527676485877828) (lf 15906726117) (lf 3441021)) (node (lf 18144022470681) (lf 51133264076869) (lf 1859795) (lf 18144022470681)) (node (lf 12684927117) (lf 14832853205) (lf 3252619) (lf 12684927117))) (node (node (lf 1302673) (lf 4228341791) (lf 131407143526599) (lf 3424597)) (node (lf 101715631349897) (lf 745549) (lf 1648379043718709294) (lf 2064508)) (node (lf 3422855203) (lf 9003002017000365523092) (lf 2056315) (lf 3422855203)) (node (lf 12819226791) (lf 9298154428528259072156) (lf 3326223) (lf 12819226791))) (node (node (lf 1204243) (lf 1613893) (lf 132506789404901) (lf 3375461)) (node (lf 837756402579759250) (lf 15906611405) (lf 132507192107241) (lf 837756402579759250)) (node (lf 6778298373) (lf 48934106505241) (lf 70926889607261) (lf 6778298373)) (node (lf 3959840803) (lf 14967054497) (lf 3178785) (lf 3959840803)))) (node (node (node (lf 4630618117) (lf 104465954029718) (lf 15772442787) (lf 3359035)) (node (lf 86321931657363) (lf 1630279) (lf 62129722712165) (lf 3359091)) (node (lf 6375596055) (lf 5704933395) (lf 1007667) (lf 6375596055)) (node (lf 11745452195) (lf 14698569883) (lf 140753462083774) (lf 11745452195))) (node (node (lf 110511187370117) (lf 68723570860061) (lf 8707908163813707907236) (lf 3490121)) (node (lf 14429642899) (lf 114912455614661) (lf 16175177957) (lf 3211649)) (node (lf 2214830097) (lf 102762974726248130400632852) (lf 8389566565) (lf 2214830097)) (node (lf 1062952877964951692) (lf 121510733455517) (lf 3449251) (lf 1062952877964951692))) (node (node (lf 1187857) (lf 1564859) (lf 1071983720075411622) (lf 3408215)) (node (lf 1269787) (lf 1925325) (lf 16175194343) (lf 1269787)) (node (lf 15235063971) (lf 103367511432038939215151174) (lf 8255266875) (lf 15235063971)) (node (lf 401455) (lf 192420910907422) (lf 3375385) (lf 401455))) (node (node (lf 10403111059) (lf 55531042086981) (lf 131957033582820) (lf 3506533)) (node (lf 85837127663780156267462668) (lf 62127843418185) (lf 9445818464107210014928) (lf 85837127663780156267462668)) (node (lf 6912532515) (lf 14564384969) (lf 114852675792889672121417788) (lf 6912532515)) (node (lf 12550824099) (lf 1153043565163184288) (lf 3211559) (lf 12550824099)))) (node (node (node (lf 10000343173) (lf 94905178124558541550665770) (lf 64328745918501) (lf 3375425)) (node (lf 117108525703317) (lf 127008023060679) (lf 62129722662989) (lf 3228023)) (node (lf 14966595743) (lf 14698586323) (lf 111830139851395718072385586) (lf 14966595743)) (node (lf 15771984035) (lf 68725718605909) (lf 211114890592368) (lf 15771984035))) (node (node (lf 1155085) (lf 8389107741) (lf 1892455) (lf 3260747)) (node (lf 48930482233353) (lf 128107668906183) (lf 139104127590605) (lf 1523770)) (node (lf 10805829785) (lf 119311307530437) (lf 958565) (lf 10805829785)) (node (lf 3154468903) (lf 14832803997) (lf 3211529) (lf 3154468903))) (node (node (lf 3288604689) (lf 1564831) (lf 7047274597) (lf 3277149)) (node (lf 10404368998033204142098) (lf 5436448837) (lf 16040911023) (lf 10404368998033204142098)) (node (lf 8338730055520019054755) (lf 999917878962176198) (lf 16980599003) (lf 8338730055520019054755)) (node (lf 925745) (lf 14967038111) (lf 3490073) (lf 925745))) (node (node (lf 1677893651) (lf 11953940565911115702276) (lf 1925227) (lf 3457383)) (node (lf 121506840682637) (lf 14027432137) (lf 9445818463007429755056) (lf 121506840682637)) (node (lf 15503515811) (lf 14564368537) (lf 9445872513900345131228) (lf 15503515811)) (node (lf 1387172460931465236) (lf 6913040483) (lf 3408169) (lf 1387172460931465236))))) (node (node (node (node (lf 1335429) (lf 12416508055) (lf 7181459491) (lf 3309867)) (node (lf 46731190542357) (lf 117111478853765) (lf 7181459499) (lf 3211631)) (node (lf 8117414157133615890572) (lf 16174948553) (lf 958515) (lf 8117414157133615890572)) (node (lf 1333122667527847972) (lf 6376104027) (lf 9445872510601273245884) (lf 1333122667527847972))) (node (node (lf 4899020805) (lf 9224218816401005428890) (lf 107598678058756990325784612) (lf 3178821)) (node (lf 47830433718291) (lf 44535120437257) (lf 139104396091627) (lf 3375485)) (node (lf 14966841503) (lf 981902380739747986) (lf 2056419) (lf 14966841503)) (node (lf 15906201765) (lf 68725718491165) (lf 3187075) (lf 15906201765))) (node (node (lf 13758603405) (lf 138551150198940) (lf 108203214755541699262988326) (lf 3293521)) (node (lf 10330573015638421438472) (lf 8560262138234951729288) (lf 62129856929895) (lf 1867876)) (node (lf 725166411895472272) (lf 8117540287063797563540) (lf 138554908639444) (lf 725166411895472272)) (node (lf 16040468655) (lf 121510330736797) (lf 3211535) (lf 16040468655))) (node (node (lf 11879587985) (lf 1441222253663977520) (lf 7584161893) (lf 3318163)) (node (lf 120409073885339) (lf 14832771277) (lf 111225898279995991998988336) (lf 120409073885339)) (node (lf 303109) (lf 1777753) (lf 16846250171) (lf 303109)) (node (lf 483379) (lf 14967087313) (lf 3440925) (lf 483379)))) (node (node (node (lf 872488965) (lf 104465954128038) (lf 15369789603) (lf 3473717)) (node (lf 46731190509573) (lf 125908377182341) (lf 16040943787) (lf 3441009)) (node (lf 2080595991) (lf 1728595) (lf 974899) (lf 2080595991)) (node (lf 1400875) (lf 16846135515) (lf 140754267521246) (lf 1400875))) (node (node (lf 9740205143287027277828) (lf 4094124061) (lf 130307766132933) (lf 3375433)) (node (lf 10268893331) (lf 99135754527523827993837576) (lf 16980484331) (lf 3473789)) (node (lf 2214846493) (lf 51132995510293) (lf 1728691) (lf 2214846493)) (node (lf 1062946280492531852) (lf 16980353243) (lf 3285391) (lf 1062946280492531852))) (node (node (lf 1433745) (lf 1432179320012783646) (lf 1071984270166999238) (lf 3490133)) (node (lf 7969714099905612644488) (lf 876635) (lf 1648378493627318318) (lf 7969714099905612644488)) (node (lf 6644129827) (lf 9003002018649834291348) (lf 8389615723) (lf 6644129827)) (node (lf 16040452263) (lf 1826911) (lf 3211543) (lf 16040452263))) (node (node (lf 1543675923) (lf 42336097181701) (lf 128108608659657) (lf 3391845)) (node (lf 981871590655615122) (lf 14832738445) (lf 141303419363561) (lf 981871590655615122)) (node (lf 15369281699) (lf 48933972287513) (lf 114852675792889672658419804) (lf 15369281699)) (node (lf 1532083) (lf 1153043565163249872) (lf 3211553) (lf 1532083)))) (node (node (node (lf 2483200005) (lf 104465551376534) (lf 1053968771944571042) (lf 3244351)) (node (lf 117108257235091) (lf 56630687899719) (lf 68727060930667) (lf 3391859)) (node (lf 6375858207) (lf 6107619411) (lf 811091) (lf 6375858207)) (node (lf 12550791339) (lf 16846119067) (lf 137454927200446) (lf 12550791339))) (node (node (lf 110511187435657) (lf 499741) (lf 9003056068993060733092) (lf 3162443)) (node (lf 14429708439) (lf 128106595147973) (lf 139104396091597) (lf 1245208)) (node (lf 2214797329) (lf 102762974708232082422267924) (lf 8389566549) (lf 2214797329)) (node (lf 1433647) (lf 139103053766813) (lf 3482023) (lf 1433647))) (node (node (lf 1140957193) (lf 12819325103) (lf 1908841) (lf 3473751)) (node (lf 32437673631771) (lf 1925339) (lf 16175194287) (lf 32437673631771)) (node (lf 11476983971) (lf 103367511432038939215151126) (lf 8255135803) (lf 11476983971)) (node (lf 7583703087) (lf 14967070935) (lf 3408153) (lf 7583703087))) (node (node (lf 14161240211) (lf 55531042021381) (lf 128108541542600) (lf 3539301)) (node (lf 85837127663781805736230924) (lf 62127843385361) (lf 9445818464107210014896) (lf 85837127663781805736230924)) (node (lf 6912598055) (lf 14564384921) (lf 114852565098911132447113276) (lf 6912598055)) (node (lf 12550824083) (lf 1153043564894748832) (lf 3309863) (lf 12550824083)))) (node (node (node (lf 11074084997) (lf 94905178124558541550665754) (lf 59930162274341) (lf 3408193)) (node (lf 117108257235077) (lf 14362935495) (lf 68727060930637) (lf 3252619)) (node (lf 10671579287) (lf 14295916691) (lf 2056437) (lf 10671579287)) (node (lf 15772115115) (lf 51133398294557) (lf 17249050865) (lf 15772115115))) (node (node (lf 1207006482650996740) (lf 12685107357) (lf 57731273482311) (lf 3293515)) (node (lf 10330320810210796666888) (lf 128106595147913) (lf 16980484325) (lf 138550948364346)) (node (lf 88521223381137) (lf 121510330785989) (lf 958549) (lf 88521223381137)) (node (lf 4228243495) (lf 16980353229) (lf 3178765) (lf 4228243495))) (node (node (lf 5436088337) (lf 8657559601) (lf 62129454243913) (lf 3342685)) (node (lf 87421711769747) (lf 6241755205) (lf 1080995317913796782) (lf 87421711769747)) (node (lf 1351717) (lf 999917878962176150) (lf 16980598971) (lf 1351717)) (node (lf 7583703057) (lf 1826975) (lf 3522841) (lf 7583703057))) (node (node (lf 46730922074131) (lf 117111747322053) (lf 7449976939) (lf 3506535)) (node (lf 121508719763613) (lf 114912724066449) (lf 974965) (lf 121508719763613)) (node (lf 15503581351) (lf 119311307448473) (lf 9445872513900345131196) (lf 15503581351)) (node (lf 1387172460260261908) (lf 7181475939) (lf 3424553) (lf 1387172460260261908))))) (node (node (node (node (lf 1335443) (lf 12819259559) (lf 13060772241828668530722) (lf 3375413)) (node (lf 1677893637) (lf 125907571875973) (lf 16040960235) (lf 3285391)) (node (lf 1302559) (lf 14027399313) (lf 1007735) (lf 1302559)) (node (lf 1333122666856742920) (lf 6241869851) (lf 17249034479) (lf 1333122666856742920))) (node (node (lf 1677860873) (lf 9224227823600260169882) (lf 107598678076771388835266596) (lf 3227973)) (node (lf 47830836387863) (lf 48933166948361) (lf 16175177963) (lf 3391869)) (node (lf 8191210140627843104918) (lf 1744981) (lf 2056403) (lf 8191210140627843104918)) (node (lf 12684976269) (lf 12839352759550854397980) (lf 3195139) (lf 12684976269))) (node (node (lf 385041) (lf 1564735) (lf 108203214782563847118569510) (lf 3375445)) (node (lf 101715094462613) (lf 8560262142083443769480) (lf 62129856929839) (lf 1884262)) (node (lf 1335331) (lf 9003002018649834406036) (lf 7986798679) (lf 1335331)) (node (lf 12819226795) (lf 139103053717661) (lf 3244303) (lf 12819226795))) (node (node (lf 14027071633) (lf 1441222253663977504) (lf 7047258185) (lf 3514795)) (node (lf 102815008776339) (lf 14832738501) (lf 111225898279995991730552880) (lf 102815008776339)) (node (lf 827429) (lf 48934106603593) (lf 16846119099) (lf 827429)) (node (lf 417827) (lf 14967087265) (lf 3490077) (lf 417827)))) (node (node (node (lf 2483101701) (lf 104465954128022) (lf 15772475619) (lf 3506485)) (node (lf 5704491029) (lf 954875284611965060) (lf 9224444023324234498218) (lf 3457393)) (node (lf 4228112411) (lf 5839167571) (lf 1007715) (lf 4228112411)) (node (lf 58827831894059) (lf 14967070931) (lf 140754267521214) (lf 58827831894059))) (node (node (lf 84122371432581) (lf 8389107771) (lf 9003074085041039229124) (lf 3408201)) (node (lf 10671562903) (lf 99135754527527676485877768) (lf 139104396091621) (lf 3539325)) (node (lf 2214846489) (lf 102762974726248130400632900) (lf 1126034062429536434) (lf 2214846489)) (node (lf 1062952877965000844) (lf 14832853149) (lf 3326211) (lf 1062952877965000844))) (node (node (lf 1433759) (lf 12819325103) (lf 1071984270166999206) (lf 3539285)) (node (lf 7969822190145161576584) (lf 181426532859980) (lf 132507192090855) (lf 7969822190145161576584)) (node (lf 11208532131) (lf 1761367) (lf 8389615707) (lf 11208532131)) (node (lf 16040583343) (lf 52232909938719) (lf 3227927) (lf 16040583343))) (node (node (lf 1812127763) (lf 55531042054213) (lf 132506789404873) (lf 3424613)) (node (lf 1286173) (lf 8707854109071898083468) (lf 132507192074449) (lf 1286173)) (node (lf 15369281669) (lf 14564384981) (lf 114852675792889672658419772) (lf 15369281669)) (node (lf 1466531) (lf 999920078052524192) (lf 3277089) (lf 1466531)))) (node (node (node (lf 4630683653) (lf 1515672) (lf 1876069) (lf 3277119)) (node (lf 117108525670547) (lf 179227241021511) (lf 68726792478821) (lf 3506547)) (node (lf 10805829783) (lf 5839151123) (lf 811059) (lf 10805829783)) (node (lf 15772016811) (lf 9224371956933029675162) (lf 2105473) (lf 15772016811))) (node (node (lf 83572548509828) (lf 1024061) (lf 9003074083391570215076) (lf 3195211)) (node (lf 963857191877664914) (lf 110514274869385) (lf 16980517101) (lf 1277980)) (node (lf 10625473221738958618640) (lf 102762974726246480931749908) (lf 1024117) (lf 10625473221738958618640)) (node (lf 3288719403) (lf 14832804045) (lf 3514795) (lf 3288719403))) (node (node (lf 2214731785) (lf 12819325087) (lf 62129454243941) (lf 3490135)) (node (lf 32437539397651) (lf 15705260236) (lf 16040943847) (lf 32437539397651)) (node (lf 15235080355) (lf 103367511405016791359471638) (lf 2072827) (lf 15235080355)) (node (lf 7583703087) (lf 1827035) (lf 3424537) (lf 7583703087))) (node (node (lf 7748434236364146507923) (lf 11953868503918762827780) (lf 131957033582792) (lf 3359079)) (node (lf 103914654638235) (lf 1513254010118275088) (lf 9445818464107209818288) (lf 103914654638235)) (node (lf 1324114368627269666) (lf 119311441666201) (lf 114852675792886373586534460) (lf 1324114368627269666)) (node (lf 1387141673934684180) (lf 1153042465383121056) (lf 3326247) (lf 1387141673934684180)))) (node (node (node (lf 7231862348606289805445) (lf 94905178115550791936065562) (lf 107598678076773038304280644) (lf 3440961)) (node (lf 117108525670533) (lf 15436677319) (lf 68726792429645) (lf 3449251)) (node (lf 12819095707) (lf 14698602707) (lf 2007267) (lf 12819095707)) (node (lf 129205167055019) (lf 68725718605853) (lf 2105597) (lf 129205167055019))) (node (node (lf 10537279629) (lf 16980091067) (lf 61029808365607) (lf 3342667)) (node (lf 10330573015638421454868) (lf 128107668906181) (lf 15906676941) (lf 1638472)) (node (lf 10805813401) (lf 117112149942421) (lf 16980549861) (lf 10805813401)) (node (lf 7449468967) (lf 14832738461) (lf 3195149) (lf 7449468967))) (node (node (lf 10805715085) (lf 8657559585) (lf 7584161895) (lf 3211615)) (node (lf 102815008792731) (lf 7315628109) (lf 1974385) (lf 102815008792731)) (node (lf 303139) (lf 972895731106496662) (lf 2056427) (lf 303139)) (node (lf 16174686383) (lf 14967070935) (lf 3326235) (lf 16174686383))) (node (node (lf 1946329107) (lf 125907840344261) (lf 7315742819) (lf 3539303)) (node (lf 8117288054694580748428) (lf 16174948557) (lf 1007733) (lf 8117288054694580748428)) (node (lf 126455515504802) (lf 14564270233) (lf 9445872513900345000124) (lf 126455515504802)) (node (lf 1387172460931350548) (lf 6778806307) (lf 3457321) (lf 1387172460931350548))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce2366c2830685 0x142198c3310a06 0x182219cc1410272 0x15442b745038d52) (w 0x1b462d9860a8d9f 0x15ea1e5c2d50795 0x1a7431c46d38772 0x1b5600182cf0b52)) (q (w 0x1b5e1d683bd05ad 0x188236cc6a90c91 0x1a4433846218b72 0x108436ec60d0db7) (w 0xc2d585a88dbf 0xf406b85c10b53 0x17122d5c0f501e2 0xc02485a70d46))) (q (q (w 0x1b8634f861e8b83 0x19da0a9c1530829 0x19ae33586778d62 0x1a9a371c30b07e5) (w 0x1b9630e86a78d52 0x6cc0d781510341 0x6860f281fa82a3 0x1aaa0d7c5b70c99)) (q (w 0x16c42e541b38da2 0x18ae31585cb8092 0x142349c6930a35 0xe8c2b846e78286) (w 0x25418e83468dd3 0x1bb60d7860e8dd7 0x1824377c6a90ba9 0x18462dc86108c13)))) (q (q (q (w 0x9a2378c3c70b05 0x1a9c34546f38262 0xf1e1e3857e8deb 0x2da37bc3bb068d) (w 0x1be610682110242 0xb3c2e286a30c6d 0x1a7c33746fb8092 0x1bf618283f68cdf)) (q (w 0x187237fc23504c5 0x1c0e0fb87018a06 0xcd237fc2350dfe 0x1aa43364705861e) (w 0x17a62dc85e88cdb 0x142383c5b50c19 0x1ab2384c1c30232 0x14442b8470b8d22))) (q (q (w 0x15442b8470d866e 0xd7e14d835e8e1f 0x163a113c563044d 0x155c2bd471189a6) (w 0x9a438081fe8e27 0x178e35485e28e2b 0x9a238bc409085d 0x71c02847198e02)) (q (w 0x1c7629e86c08e37 0xfda38fc6ed0669 0xb5a390c30506fe 0x1c962ac87238ab6) (w 0x83a393c52b068d 0x46438d472984a6 0x18fa08cc223044a 0x4fc06645b18b62))))) (q (q (q (q (w 0x1c6e293835c819b 0x167c395c3d90b21 0x95412b80508e5b 0x9a4282870284ab) (w 0x16dc2f347038e2a 0x93e12782208bcf 0xcda31bc637059d 0x10ba38ac3110736)) (q (w 0x654127472f8506 0x37c1288222832b 0x9460ca8051049f 0x332398c5130ae1) (w 0x14742c240cd86fe 0x193438645818b02 0x183c2d985b70d56 0x1a7c32545858c16))) (q (q (w 0x1b122dbc6ab0b67 0x1b740fc464b82ce 0x144c386c4250c9b 0x146419a47338a1e) (w 0x1cd6044836d03f6 0x107a39bc30f06a9 0x1c8a23ec47d0906 0x16042bf84a5096a)) (q (w 0x1c8e34f86aa8907 0x7e239cc6a30b4d 0xb3a39dc1e50456 0x1422d2c5a50c6a) (w 0x1c420e2c065038a 0x102c21746358aae 0xc6c1a147118946 0x1cfe1eb858c8e7b)))) (q (q (q (w 0x1d061ea831f06b5 0x1024141846d0869 0x1d1614483428e87 0x1d1e08d806500a1) (w 0x9342e486870c2d 0x1ac432847498092 0x14f404481fe8ca3 0x15f417387248e97)) (q (w 0x143c2b744838906 0x11b422847258842 0x1b9a3a6c4090536 0x1b842eb413b8276) (w 0x91c05f82630dcf 0x1d3e108820d0146 0x149420586d70af5 0x199c2ed47518a7e))) (q (q (w 0xb3c2d6863a8bb7 0x10da31dc65b0b5b 0x22419a47538512 0xdb401580c48eab) (w 0x1d6613787048eaf 0x1d6e21285150669 0x1d7613784630851 0x1762324c6ef0c91)) (q (w 0x62c06285ff0d22 0x99a377c1db0056 0x18e4167475f8262 0x1d7e116875e8c73) (w 0x10c2370c6e10bf9 0x1a7c2fe476188d6 0x1b86370818a8bfb 0x3122dac5b50bfd)))))) (q (q (q (q (q (w 0x171402447638c12 0x16e62dc85dc8b8b 0x19c22ebc69f0bad 0xa5422245dd8e16) (w 0x15bc37a84e88ce3 0x16de2db83328d3f 0x17fa385c5350aea 0x146419945ff8e0e)) (q (w 0x68611881a08e0f 0x1b523b2c5110665 0x10823b3c4010806 0x14841a645dd8bba) (w 0x8bc3674345868a 0x1b3e118870e869b 0x1c3e1dd83790689 0x7ea3aac53d0ea9))) (q (q (w 0x7ea3b4c1e50456 0x8523b5c0c50c12 0x11940c5476d82e2 0x182405e476f82ce) (w 0x1414398477183f6 0x18fe31f82ce8e63 0xcca3b9c0830ed5 0x1dde0fd87758dda)) (q (w 0xda2fcc6770bf1 0x326030801b0192 0xd5a3bcc4d30899 0x1a74313477b8146) (w 0xfc09e81048c4f 0x182c39185708efb 0x1c8e20487788c17 0x1dda305c60b03f5)))) (q (q (q (w 0x10ba3bfc50d0a16 0xc3c1ab478188e2 0x10e428f84328f07 0xf2e16983ca8867) (w 0xfd221cc07903f5 0x96c0284785860e 0xd523c4c2590f0f 0x121c16b478b8146)) (q (w 0x1e3627c84fb05d6 0x6123c7c30f0665 0xd6a3c8c1fd0bfe 0x1c6c2c847938536) (w 0x13da38dc3d906e6 0x13e23cac4d1094e 0x13da3cbc46f09a6 0x1a1c2e447998972))) (q (q (w 0x1a1e14d83608b93 0x14dc11d808f0c15 0x1e7626b858e8f37 0x1242e186a10bd5) (w 0xb3c2d885f08bd7 0x1e8618584f68f3f 0x1e8e17282eb09ed 0x8823d2c4d10b1d)) (q (w 0x8f43d3c565033a 0x2c41b047a983da 0x16de2db85708f57 0x7fa3d6c3d90b29) (w 0x7ea3d7c5710366 0x14a42c847b18e0e 0x1ed618383ee8f67 0x8823dbc19b02b5))))) (q (q (q (q (w 0x77c02847b98332 0x1ac434947bb83c2 0x1ef61b983ec8d27 0x83a3dfc3d9060a) (w 0x145c21047c18166 0x1f16206815a8f87 0x184a384c0650e11 0x16c42fb46138d62)) (q (w 0x169c00145b1859e 0x79c0b285a88b4f 0x130c2ca47c783d2 0x1e6e1d1879a8f93) (w 0x173600187390b99 0x1422e4c5c90091 0x150c3a14739860e 0x1c5629a87148e87))) (q (q (w 0x1b3a0d0c5370341 0x14e43ae46cf8a6e 0x161629a85848ebb 0x1dfa399c4ff0e65) (w 0x7b4128477f89fa 0x1cd629e873484a3 0x1bba3adc5390eb5 0x16bc00146ef88d2)) (q (w 0x16be2e380488007 0xb3a024c5c30091 0x19641c442cf8c7a 0x101e33484068713) (w 0x146a2e1c6950a35 0x1a642a4451b8d2e 0x152634d85488b8f 0x18c21c4c6b10711)))) (q (q (q (w 0x1a4433d46318d22 0x1966348868e8c7b 0x195a319c6670c65 0x1aa42e146578cce) (w 0x180e31186028b87 0x16fa024c6a10091 0x1a8c2d345bf8d46 0x188e35186368b4f)) (q (w 0x101a2e7c69d0b9d 0x1a742a444078d3a 0x18de33286448a93 0x177a167c665059d) (w 0x18642f845df8c32 0x17de30c85f68be3 0x942001c6190005 0x129c16b4251847a))) (q (q (w 0x148c296834a8c33 0x19962a184368c8b 0x7b412985630441 0x79c0f485a88ccf) (w 0x19a62a186cc83cf 0x19ee0fa81f30011 0x89e0f68253044d 0x150c347c40b0a5d)) (q (w 0x1a562b383968d23 0x1a5e0fa87a705ad 0x123a34cc51f0e4d 0x1bea34dc4d7081e) (w 0xfda34ec1d7092a 0xd1a350c30b0b42 0x1132351c51d0a4e 0x1b9c06246a989ae))))))) (q (q (q (q (q (q (w 0x1b3624884208d63 0xb5a14cc62b0531 0x15642ad862b8982 0x17622adc57f0b02) (w 0x2240fd45d98c62 0xc4c19946e78a7a 0xac234818a8e4f 0x1f2e25b85808f4f)) (q (w 0x10923e6c53f0d89 0x9ac21247cf84de 0x1f4e32885d28fa3 0x13723eac071016d) (w 0x19b431747d7890e 0x10823ecc2ad084a 0x1c623edc3fb08b6 0x85238cc7690456))) (q (q (w 0x1d523eec1710146 0x18440d781fd0a32 0x19ce21286750ce6 0x1afa3efc70103f1) (w 0x11b421747e18056 0x9fc3c047e384fe 0x1e440df81768f03 0x7f4306865909c2)) (q (w 0x124c1fe8420837f 0xbdc31b85f48f23 0x9cc1fd83ff037e 0x10a421084e9004e) (w 0x1b6c32c876f0f4e 0x11940fe860d0b6a 0x156c29f86c50c96 0x79404485810922)))) (q (q (q (w 0x17d612186b6837f 0x76c38c8131037e 0x1ad436080890e3a 0xd9435041bf8b3e) (w 0x28c09180bf00a2 0x16442c7820f09aa 0x148c098875f048e 0x12dc121857b0d6e)) (q (w 0x140c2ed861d042e 0x1f2c11481fb0c1e 0x167c0df86c90aae 0x1aec38e808903ca) (w 0x48e36586c10d6a 0x1e4421482730c45 0x18de0448768837f 0x1f2e18883850665))) (q (q (w 0x160e25e853f0b05 0x1f960e9824904c9 0x1f9e097824b04cd 0xea62d6865b0751) (w 0xb7619982dd0669 0x196e01180190315 0x16a42e284c70c71 0x3c0c444c78b4e)) (q (w 0xb741d447e9830a 0x1fae3e583330753 0x1fb601381350189 0x10823b6c2470ed9) (w 0x79c31c47ef82c2 0x1fce0f286e68fe3 0xfca3fac30507e5 0x1f419a47f785fe))))) (q (q (q (q (w 0x107431f80030626 0x188a001c49b0926 0x6fe3c881bf0936 0xbba20ec7dd0311) (w 0x5dc0c44493808a 0x62c0a481888f23 0x155416e863e8293 0x62a3fcc5110aa6)) (q (w 0x164a3fdc02302d2 0x1ff61ec86e30f12 0x10da147c471051d 0x4d42d747ff881a) (w 0x200e18f852e9003 0x2016204846d0861 0x9e23f7c3ff0fdd 0x12742b648078cb6))) (q (q (w 0x18ec1d3456d8742 0x202609a82688c77 0xb3c341480b83b2 0x57c2d346838942) (w 0x203e0158278901b 0xe8409781c10df5 0x9a4132854d0a9e 0x2046405856f0aee)) (q (w 0x204e208817b089d 0x157c2c6481588de 0x42410e481789a2 0x154411986e88213) (w 0x92c08482668467 0x76c40884e08213 0x1ff62d087fc9023 0x206635585b3065d)))) (q (q (q (w 0x3c240dc521085d 0x1e3a06ac0d50256 0x76c379412b86d2 0x1c161b487048de7) (w 0xd7e059832106bd 0xc441cd88190ae1 0x1454197478f8a6a 0x6cc367481d883e)) (q (w 0x7e240fc2310fe6 0x59c410c56f0366 0x1102411c5370932 0x1aac40848258986) (w 0x140c36886590c3a 0x12640b3874b0c1a 0x1bd427048118a6a 0x147c2958348904f))) (q (q (w 0x168412987a49053 0xc0c3cc47a58aca 0x2942e0482b83c2 0xf3c2d745c1814e) (w 0x7c400443cf8c72 0xf7439c482d83de 0xb2239cc3f107ee 0x59c339482f860a)) (q (w 0x16fc2e246738a72 0x3c407a810f007a 0x20c638f81fc821f 0x59c33985170a2a) (w 0x1b6439a46738a72 0x2fc2ea87358a06 0xdb40428131046a 0x7d407082229067)))))) (q (q (q (q (q (w 0x1ee60f987b8906b 0x4600780111061 0x20c629d816b03f9 0x1b640fe80190ea9) (w 0x4406285d50a06 0x3c3584011810e 0x3e043870304d2 0x1ac60e581cd0b1d)) (q (w 0x1c0e13387010fe5 0x22370c6e104d1 0x16323f9c16d02de 0x76c3d34825904a) (w 0x120c292842e8f4f 0xd5a241c4af0afa 0x1f4c05f48378fa6 0x1a4c30347d386aa))) (q (q (w 0xccc32480be9073 0x22433946498262 0xd4c36c86528ce7 0x111241dc30f0666) (w 0x18f421282ad0302 0x194c32a866d0c62 0x111638081fa8303 0x602318c2950881)) (q (w 0x1f6a0c0c45907f6 0x1454220463d82ce 0xc641a1465586a6 0x1f6e18783528e03) (w 0x20f60f7817b0429 0xaba3d9c7b3041d 0x2a222ec45d052a 0x1f1c0fd406d80da)))) (q (q (q (w 0x15342b740a983fe 0x75c34e86fb0f8f 0x1f1e24a87c68d3b 0x20fe22f84c909cd) (w 0x612420c71f03fd 0x2042421c46502ce 0x19ca408c59908ca 0x79c349484584de)) (q (w 0x1dd2423c7670cc2 0x1cc42b886e70a22 0x16cc3d847758112 0x1dd435786ab0c22) (w 0x46c3d947758112 0x1f0c0fc4117822e 0x79c03d81fa8f67 0x1f0e2e285af0b4e))) (q (q (w 0x7fc0fc808703cd 0x4c43b181fe9093 0xf34412484b8106 0x21362a78570904b) (w 0x163a32fc65f07a1 0x496269858d024a 0x1632397c5430e5d 0x1c8a427c3d90b42)) (q (w 0x14fc241472388d6 0x133c207844e8907 0x214e0b3842890a3 0x2156204853f085d) (w 0x145c212485788d6 0x1fc0fd485983f2 0x18d62ce863480ff 0x2132369c5410da5))))) (q (q (q (q (w 0x145420f439f873e 0x1bf219ac335083f 0x14f43bb46fd86f2 0x200e2b088028eef) (w 0xb5a426c56705ad 0xb5a42dc4b5094a 0x99242ec4a90976 0x218611b885f83b6)) (q (w 0x2112381c22b0e05 0x114a422c36d08ce 0x1642431c40f099e 0x16ba432c3d70ac2) (w 0x2da0c7c639031e 0x14d4119411d823a 0x1e2e1e6878a8467 0x16da148c2e90521))) (q (q (w 0x1cc08e45b78a6a 0x15dc27f857280e7 0xaae14a82aa823b 0x20722b9c073044d) (w 0x15d435585b30cde 0x146e32b851a8aef 0x20762b182530b1d 0x1092433c66b0881)) (q (w 0x19c2434c26f0a72 0xd8a338c45907f6 0xd72435c3210166 0x2215dc3630576) (w 0x16c272486d813e 0x14140ff405b80ba 0x116421041f783ee 0xc64361450587f6)))) (q (q (q (w 0x5041e5486f8d82 0xa7c18383f507da 0x12b42be43cb89ba 0x21ce0ce822490e3) (w 0x7e22ecc5d90185 0xe8c32445ff8bfe 0x117c0ed81848c93 0x21362b2884c90eb)) (q (w 0x1a6a354c40f0d51 0x12b4315469b8abe 0x215e257885690ef 0x1f8a3c0c4b10f01) (w 0x10243b047e38812 0x18de29e86368ec3 0x1e3a2b6c5350ad9 0x96c08b478f8a9e))) (q (q (w 0x7560ea883e822f 0x1fe241fc2351095 0x14f400847f989fe 0x1dd629a87748023) (w 0x6fa19ac5390669 0x14d42bb41bf8a72 0x192629a86488aef 0x1a72001c41b0005)) (q (w 0x14ec31e441b83ba 0x192604286488c7b 0x106a1e5c04d0795 0xec42bd441b8b32) (w 0x206a34ec5570a82 0x39434a481b8a56 0x212e25c86188d2b 0x21e6098822d04c5)))))))) (q (q (q (q (q (q (q (w 0xfc22f5c5eb026d 0x57c2d4487b86ea 0x14dc424487d82ca 0x17440554849846e) (w 0xb9c14745d18b92 0xd8a147c4370862 0xa34322487f853e 0x220e1e0855a9103)) (q (w 0xcca03ec07d0e4d 0x22c0f347278112 0x1a9c39881fa8117 0x1b22442c5370a06) (w 0x141c2b748878b42 0x12fc16b488989fa 0x223625682d69117 0x1d4a445c4ab1115))) (q (q (w 0xa823a9c16d097e 0xf1a447c2b9089e 0xbba1e3c55d0a82 0x158c3dc42ef878a) (w 0x1b23dcc23d04a6 0x1b604880810b9a 0xda2e6c0890d69 0x15c37d406380c6)) (q (w 0x182630480be9123 0x5ec41e80c70419 0x1b6c3558724818f 0x622392c60d0da2) (w 0x44405f48938c06 0x18f436e873a912b 0x5d40c4489782ce 0x22e04581f69133)))) (q (q (q (w 0x47244dc2390de5 0x4721d2c49d074a 0xa541a9411d893a 0x227e1378754913b) (w 0x1b2c35b83c70d75 0x8a411b82350456 0x22862e780aa878f 0x1b12451c2830689)) (q (w 0x1b1c36186bf0e9a 0x143411b8822914b 0x1f7c13448a78a0e 0x1bca3efc50d09fa) (w 0x13f40418235088a 0x17fc0c544458a1a 0x160a2ffc50d09fa 0x8a411586bb0aba))) (q (q (w 0x1dce09887728de7 0x192c03c8543068d 0x143427e81f903f6 0x5740e881829153) (w 0x214421984f502e2 0x133e23584a3099e 0xeb416b855910e1 0x215227ac55b077a)) (q (w 0xd7c004885d050e 0xdcc236817b0e82 0x1b1c35f88a50536 0x10821afc6c50d86) (w 0x1244362855988ca 0x13f42ad85810a7e 0xa2416b455b8a12 0x21561b8866890a3))))) (q (q (q (q (w 0x1ada1c8c3910a5d 0x1e404186f78dee 0xa0417e82c890e3 0x1b7c0fc40318062) (w 0x1024259872e8503 0xeec18c885485fb 0x22ae3e386fa8dbf 0x1dca456c4910861)) (q (w 0x6223b9c50d09fa 0x16940de8625101e 0x142c3aa86fb0cb6 0x16341e587888cb7) (w 0x227a1e5c3d90e56 0x134c227480f86da 0x14342cc8822913f 0x1cc11148238a0e))) (q (q (w 0x22b60ae88ac915f 0x203a376c6ed101d 0xce439c48b1835e 0x22d626a80509167) (w 0x1e242c8858f07c2 0x160e121858287c3 0x1cbc0ae84911041 0x13f423684090e86)) (q (w 0x182a410c5070a1a 0xd24305c39900f2 0x1b0c437837110aa 0xa0c41086c70a8e) (w 0x141c28684fd0a86 0x27c1a24371864e 0x5743324285850a 0x158c0f6852e9043)))) (q (q (q (w 0x1de6237877890ab 0xb5c45bc19d0ccd 0x1aec1e483b51173 0x8ac37986b70793) (w 0x1b4a379c229046a 0x22ee2cf8557097a 0x1dfc1cc84bd0e25 0x1b04044853f0b3e)) (q (w 0xd7a45ec6f31176 0xf042bd435f8876 0x137443c84a90d6e 0x21e629f84df03b6) (w 0x13ec3a881a90861 0xc1425784710906 0x94c35d88790d92 0x163412381cf06be))) (q (q (w 0x1b0c35f83d90e56 0x187c45e836906da 0x22ec36086e70da2 0x143420b853f0de6) (w 0x216a1afc59f0aae 0x1afc36483790e7a 0x109c233846504d6 0x124430686db0842)) (q (w 0xee41e386d303f2 0x142428684fd0a82 0x12dc2ad86c8878f 0x1d3a241c2290b02) (w 0x90c29186b70262 0x5c4248855b0af6 0x76c23288430842 0x16d405c82170a12)))))) (q (q (q (q (q (w 0x6bc39383990906 0x183436d850b0c1e 0xf1c360808903fa 0x143427e85570d8a) (w 0x156e2cf835f0c96 0x163427983d710b5 0x115422d86c709a6 0x13ca3a7c59f0aae)) (q (w 0x1ef23a8c4d308de 0x1b1c2a386c307b2 0x108424887510f7b 0x1b24182874f1087) (w 0x142439383990ab6 0x6bc42286bf0a16 0x7f430686db0c1e 0x1b141e386c10112))) (q (q (w 0xd7c32585570b3e 0x120a2adc50d09fa 0x1bfc13186b70782 0x16d40ed876f0176) (w 0x1b4430f860d0db6 0x2ee28684fd03fa 0xc1426886d707d9 0x163412380bb0d92)) (q (w 0xda436183d90e56 0x211435f855b06ca 0x192c1e386c10112 0x155c2cf835f0d8a) (w 0x42403d84c68177 0x196435d81fb09c2 0x1a5430986210c22 0xbd41c1831b07ae)))) (q (q (q (w 0x1a9435786ad05e6 0x12ac2b7869f05ae 0x143427e8491097e 0x16641b886bf0a0e) (w 0xa620fec3bb046e 0x6244308351037a 0x16d430f80c1055a 0x4d409785db0c66)) (q (w 0x1dac307860d0da2 0x8dc28684fd03f6 0x11a401581db0b32 0x42c0de85ae8533) (w 0x624430880b04d2 0x183436885b50c3e 0xbce0ed8599046e 0x1b0c437836f10e1))) (q (q (w 0x5ec37c42f58d82 0x20b4297831d0012 0xa3414c82f5069e 0x10ec204866504d6) (w 0x17fc0ae85430172 0x1afc23481db0056 0x1b0411b859906e2 0xf641b7835a8533)) (q (w 0xa7c2a386c310de 0x21421a8c6c10d8e 0x120e2af835f8ac2 0xd4420482990cca) (w 0x5740b2815f03fa 0x1afc01584690bfe 0x76c22283710d6e 0x7f636082370b32))))) (q (q (q (q (w 0xeec38780c90df9 0x20bc01087730d6e 0x1daa14cc3790506 0xeec17a83f10252) (w 0x1adc1a783d906de 0xac3918773053a 0x143427e86bf06a2 0xa6217ac6c10a86)) (q (w 0x1b2444382f508e2 0x2e410b86c103fa 0x7f605d86cb046e 0x9e40ae80230305) (w 0x11542348433037a 0x196c24885c50c4a 0x222408586230b4a 0x76c43087c704d2))) (q (q (w 0xe8420b84fd0b32 0x18342da877f0736 0x1fb436886ab0c3e 0x1d5413580890bb6) (w 0x8dc373860f035e 0x1d42011c50b0a1a 0xc143de83050966 0xbd617f82d68533)) (q (w 0xf6442783f30ac2 0x134c39184cf053a 0x11843ab86c70252 0x131e14c86bf0056) (w 0x13cc14982f1055d 0x133e269846b0e46 0x1b8c1b1852707c1 0xa7c2a386c307b2)))) (q (q (q (w 0x28c25984cf0d8e 0xac3ab80c10252 0x221c26382990d7e 0x1d5413580230d92) (w 0x176c31981af0b6a 0x1dfc307860d0732 0x14340fe80890dce 0x2ec36582370a16)) (q (w 0xd1406482c88047 0x109c1cc826b0dfa 0x1b1c3a884910aea 0x141c27e845508b6) (w 0x32618283790a12 0xeac3dd879505ad 0xfd41f68117076e 0x1b1c2a386c307b2))) (q (q (w 0x32421084910ea2 0x142427e8379060a 0x1cfc16b41fd8d82 0xa4c22988630a4a) (w 0x13dc17882ff055e 0x10840e881710922 0x119c26985ff030e 0x7f435f83510056)) (q (w 0x1b2405c82170a12 0x18cc3628823110e 0x183436d85b50c1e 0x192c0fc86d10d56) (w 0x8dc27e850d0046 0x164a14cc0bb0d96 0x1eea213c7f50e12 0x134c3cb842707ba))))))) (q (q (q (q (q (q (w 0x210c182845b0d8e 0x1dfc35f8399060a 0x1b6c14c8089108a 0x7e436488870c1a) (w 0x8c362864b1046 0x8dc284850d09fa 0xbca011c0bb0d96 0x10ec43788a90a92)) (q (w 0xd44015846906d6 0x1adc1b883bb0d7e 0x166441184450d8a 0xa663608365046e) (w 0x1d0c3cb801d00c5 0x6c03880a0803b 0xf6436f834906ba 0xb0400e82a10632))) (q (q (w 0xa0c18284710592 0x82c2c9401b8a86 0x21bc22783d906ba 0x1024269846b0d86) (w 0x6c35f835106d6 0x6e36083650172 0x157c2b082f509ed 0x1b0c42781d10922)) (q (w 0xdac26985ff0842 0x1afc1a8802b08ce 0x1b4436d86ab03fa 0x1b1432581f90c1a) (w 0xa6436488870036 0x85c284850d09fa 0x2ec36582370172 0x7542a4401b8046)))) (q (q (q (w 0x1bec31c83ef05e2 0x42c1cc839b0252 0x1f1c405857104d2 0x16640ed856d10c2) (w 0x183432c850709fa 0x1b9c36886ab0c3e 0x13ca00ec50d046e 0x542031c4fb038a)) (q (w 0x542038c0fd01f6 0x1c4122814500be 0x73c26884f104a6 0x542038c84f0e56) (w 0xefc26a80a1848a 0xb5c3dd82ed0f46 0x1c42b1855f0ac2 0x15d4248811700c6))) (q (q (w 0xc141f683f50732 0xf6400e86c9110e 0x1b4436186bf0d56 0x6c373836906da) (w 0x1b2c11b802306ca 0x141c28684fd0176 0x7e200dc0b9042e 0xdcc3c9401d8e4a)) (q (w 0x1c618287508047 0x213a05dc1ed0e51 0x69433340fb89a6 0x8a4118872f0d76) (w 0xdc4204874308da 0x45e206852e81fb 0x14fc1de84bb0e25 0x7161b983f4834b))))) (q (q (q (q (w 0x1a420eac56105ad 0x22b42b741fd8abe 0x151c363423183f2 0x12a421b42998d86) (w 0x8dc11586bc8583 0x135c207845285e7 0xd4604b886c85eb 0x1b221b8c4d705ad)) (q (w 0x167c2c644278b32 0x219416b44458aae 0x20b43e080088953 0xc601882d6898f) (w 0x1f3a267c77d04a1 0x13c628484fd08ce 0x1526132876d0305 0x3422adc8270add))) (q (q (w 0xd402840d1827a 0x34601a80d0827b 0x83c0be80af00a1 0x1c3232dc789041a) (w 0x199e284850d09fa 0x7e400a80811019 0x5628684fd03f6 0xd12348c69110a1)) (q (w 0xb5c428809d076e 0x14bc18d831d0012 0x5ec100858706f6 0xa743548451089a) (w 0x165c00d86b501fa 0x80636582990812 0x4dc05680570a91 0x5b42f8882d0012)))) (q (q (q (w 0x201431f828702ba 0x42c248839b0e2e 0x15bc2b687c70ae2 0x187c355886104d2) (w 0x13f430686d10b6a 0x1e6c11b801b0d6a 0x161e0ed85070a1a 0xacc004817b08a1)) (q (w 0xebc29783ef0646 0xb5c416856107ae 0x10c4255828704fe 0x161c0fc815d086a) (w 0x8dc20484fd06fe 0x14343cd86b7027e 0xc8e00d86b50a0e 0x19640c288ad09c1))) (q (q (w 0x183411845878b6a 0x5c426185870d5a 0xa742348451089a 0x221c0ed83230d7e) (w 0x1b2c11b82010d82 0x141c28684fd0b3e 0x80614c84090b2e 0x2bc22784db00a1)) (q (w 0x60e0c1854902e2 0x56c07f81a70201 0x24069817b018e 0x6440358287043e) (w 0x5740af887d0866 0x14c02b824d0306 0x185c3028137008e 0x16b416786390bde)))))) (q (q (q (q (q (w 0x42c24883990736 0x15b43e38571048e 0x1aac43082690ade 0x1b4430985b50c3e) (w 0x102427e86070c1a 0x1e6c35b813f046e 0x6c35a85070a1a 0x1f24272406b83b6)) (q (w 0xfbc43082f1048e 0x1abc1eb83af0c42 0x12fc255856f05ae 0x8dc28384fd0922) (w 0x76c00d86b5027e 0x56e1eb82d6818f 0x130c266859508f6 0x42c09b804700b6))) (q (q (w 0x18844308269048e 0x141c27e856f0d5e 0x17b40ed82370036 0x814066405b8d0a) (w 0x135c354844f056e 0x125431c838305ae 0x10cc13f805b093a 0x1adc204843b018e)) (q (w 0x31e00d86b506fe 0x1f1c2b8839b0c71 0x1a2c35381918ada 0x2040ae887d018e) (w 0x7ec0fc801500f2 0x1e6c11b84fd00d6 0x4da063c5070a1a 0xa4085839b0f3e)))) (q (q (q (w 0x9a42b687c70ae2 0x187c355818910c2 0x13f430686d10b6a 0x14343cd82370036) (w 0x81623481db0a0e 0x1254152878f0c71 0x62427084e7093a 0x8c623485b50cb2)) (q (w 0x21f411886ad0321 0x8140fd81f90102 0x114422681710986 0x31c35f829d06ce) (w 0x1b0411b888703b6 0x147429f85430d96 0x13f420482010a46 0x1b0c14c85070a1a))) (q (q (w 0x133c35d41918b2e 0x22100c2290456 0x26404982318f72 0x80611582010d76) (w 0x9fe2b1823d099d 0x167c36588a7110d 0xbd2152c5970d8a 0xc7416b800902f6)) (q (w 0xa24416852f0636 0x4da144c409051a 0x172437d85ef073e 0x1f1c0de810b093a) (w 0x1aac0c288610ade 0x1b4401485b50c3e 0x7e42ff87df0c1a 0x6c283850d09fa))))) (q (q (q (q (w 0x1cf215bc23703b6 0x12fc25582d70756 0xa22167c543086e 0xdec16782898906) (w 0x5da241c4090a86 0x15b40de839b0b62 0x1aac43087c70ae2 0x13f436882050c3e)) (q (w 0x16a102c2370a0e 0x124425f856f0dea 0x16e11b850709fa 0x13f43e3856d0c71) (w 0x15c0c444cf8a0e 0x1f9408481770b8a 0x184c2f985070a1a 0x188413486030d4a))) (q (q (w 0x9fc35d44e58d5e 0x16cc19784e50732 0x13f43c784cf0d56 0x16a197c1db0a16) (w 0x16e25f84ab03aa 0x9440858053026d 0x1aec43082690ac6 0x15c435784e50c42)) (q (w 0x17b443e832f065a 0x7ec00a80790102 0x1e6c1b386b7040a 0x5740af84830d82) (w 0x167c3658237056e 0x1afc14e86c903b6 0x64422a846d08d6 0x1ad4283850d09fa)))) (q (q (q (w 0x165c21d86c30036 0xb3a0c8c299054a 0x11a415b828902ba 0xdec07e86bf053a) (w 0x102400d86b50a86 0x5bc21840fd8532 0x17fc291882d08aa 0x4dc02980570cb6)) (q (w 0x12441cd85ad0bde 0x1f1c2b8856d0216 0x187c35588610ade 0x13f43ef81f90da2) (w 0x76c204801b0d6a 0x141c286879b046e 0x1ac21c80d083ab 0xc8c1bf85230cb6))) (q (q (w 0x8dc00d86b509fa 0x141c286879b0d6e 0x10cc135832e80d7 0x1e4040805b10fa) (w 0xd9c10281fb002a 0x13f403586bf08d2 0x10ec361801b0d6a 0x14343cd86b7046e)) (q (w 0x7540af815d0a0e 0x34614c80fd0d82 0x2184134810b026d 0x1abc32d862100a6) (w 0xcb421b85710a46 0x16c43e832f04d6 0x5403c80810bda 0x1afc1b3820503f6))))))))) (q (q (q (q (q (q (q (q (w 0x57c068845508da 0x1e6c35b81d502ba 0x1b2c11b80fd0d82 0x644443859f03b6) (w 0x13f42cb82a50812 0x6c35a85070a1a 0x34614c843b0d86 0x215c14e82b30ea1)) (q (w 0x3f20c8c723095e 0xbf414e40fd8b32 0x3f4364846b0e46 0x3f614c88bb0d96) (w 0x75643283710b1d 0x2174144c69b05ad 0x138c23486be856f 0x124417883070986))) (q (q (w 0xf5c38983f3088a 0x86c0c682b7075a 0x181c30686130cb2 0x91c29f85070a1a) (w 0xade2ab81a503aa 0x1da404785f509e9 0x1e2435d813b056e 0x76c0ea825304b2)) (q (w 0x14fc0d281910d92 0x1ad427e85570de6 0xc8a0c8c2990036 0x11a40c186bf0a46) (w 0x14c02b85ff08aa 0xe6c31f85f1026e 0x15c42b687c70216 0x16d430f86ab10be)))) (q (q (q (w 0x7e43ef860d0da2 0x102400d86b509fa 0x16643cd81db046e 0x31a09bc5070a1a) (w 0xc8c03585230a3a 0x752035c59908da 0x1aec129827f077e 0x10dc2b8851d09ca)) (q (w 0x16a4197826b065a 0x5403c808100b6 0xd9c102846903f6 0x5940af806b0d7e) (w 0x1e6c35b813702ba 0x143427e81db0b32 0x10ec00d86b50a0e 0x56a02dc2370812))) (q (q (w 0x1d441fa84b10946 0x5f41bf83050276 0x11ac391844f053a 0x1b2c02d86c909a6) (w 0x102407e86c10322 0x1b0c14c801b0d6a 0x8ac1e4820080b7 0x1adc035c5570452)) (q (w 0x1e240ea40c7846a 0xa2207ec2fb060e 0x1ce410d83bd031a 0x94c12c86bb0276) (w 0x11142c783d7048e 0x3f416182c90892 0x1afc210837f0922 0x17fc135826f0042))))) (q (q (q (q (w 0x141c0ed84650cce 0x155c1e386c10a12 0x183436d86070c26 0x6c35a80c703f2) (w 0x1d4207ec4fd0a1a 0x1afc182874f0d9a 0x1b6c07e84f10d92 0x1b0406381f90c1a)) (q (w 0x143427e8557078e 0xa6400d86b50a12 0x31e02d864b0d8a 0x13f406486cd00e1) (w 0x1e843c440c98a12 0x134c092858f0f76 0xd0c1db82d681fb 0x1474293855f0ac2))) (q (q (w 0x1084135849101fa 0x32435f84670cce 0x6c35a850906f6 0x1b44355860d0db6) (w 0x32627e850d03f2 0x1c8407ec13f0d6d 0x12442ba83990746 0x1b0427886bf00e2)) (q (w 0x1b4436d86ab0192 0x208c0fc86c90c1a 0x192c06386cb046e 0xa64068805b0d8a) (w 0x1ad4283850d09fa 0x57c102405b8036 0x1afc4378137002a 0xf641ba868706ba)))) (q (q (q (w 0x167c3658237110e 0x1ad40588597054a 0xd3c21d85c70036 0xc041fa401580b6) (w 0x1e2426b813b05ae 0xc7c395858d04b2 0xf641ba835d0a4e 0x1ad402d80b1002a)) (q (w 0x4ec3c240158036 0xd8412c8789053e 0x167c1ec83750e56 0x6c35a80b10aae) (w 0x5d40858890818f 0x15b41cd82690316 0x1f1c22f887510be 0x165c443857103b6))) (q (q (w 0x187c30685b50a0e 0x14340fc86d10d56 0xfd2064c4fd046e 0xf2c1f083050286) (w 0xa7c1ae83190a4e 0x2c41ba83d906c2 0xfbc30580cc81a3 0x143427e8307006a)) (q (w 0x10c2066c13f0a0e 0x13742438437056a 0x1e242ca8215039a 0x57432586b7019a) (w 0x165c2d080c90f36 0x149c437829f01a2 0xd84295852d0a42 0x8dc1ec837506ba)))))) (q (q (q (q (q (w 0x5436380c70d96 0x143402d834f0162 0x5600d86b50a0e 0xb5a00dc23f0af9) (w 0x199202dc4b10946 0x1652063c28d02de 0x15ba064c56107be 0x157c3ce40cd8bba)) (q (w 0x4960de818881a3 0x7209bc23503ed 0x9bc420401d8a6e 0x7e20adc53d02ce) (w 0x1ffa045c87d0116 0x15c2f54183897a 0x140c36c87b080af 0x157400d418d8a7a))) (q (q (w 0x60613781808037 0x6020c8c8390e75 0xfec36241818a72 0x4664268118834b) (w 0x1fe04581e900fd 0x1cea045c3930649 0x143c14041d58a76 0x642100c53b0a26)) (q (w 0x274004419183ca 0x9fe29c8758840b 0x6420c1c53f0305 0x9d421242818aa2) (w 0xa9625e801a8513 0x1afa02ec05d0bd5 0xade36382b588c2 0x1dda144c1690511)))) (q (q (q (w 0x21cc16b42cf8626 0x3b217ec1f501c2 0x14dc365411f823e 0x88408f82248603) (w 0xc8e29d8852823f 0xcb621185010851 0xb3a197c0911061 0x1c7c19742cf8102)) (q (w 0xb02197c09104ea 0x79c0fc42c18816 0xb3e0f482ce8687 0x10c21e3c30f0d25) (w 0xe6c3f843c98816 0xf2e281888503f6 0x110a1efc1e90d25 0x13fc3b24423837a))) (q (q (w 0x2cc1ae43a98752 0xe6c2b843218642 0xc3c1b3889c8853 0x14d411c86e88873) (w 0x107e20f83368473 0xb5c224c3bd0af5 0x1b9411c448390b6 0x1a9c3e383ca8473)) (q (w 0x1cd413883cb8a6a 0xdb43ba83a10112 0xbf42b282d6895f 0x133e00c81e685fb) (w 0x18442d986e70e2a 0xe6c2b886af0d56 0xe6c3d780890a6a 0x2f2272c0890a6a))))) (q (q (q (q (w 0x187c2eb85fd083a 0x9e09a880b004e 0x200205ec1490f21 0xbc034441d825e) (w 0x9fe1b3827e805f 0xea2244c4890829 0x21405f43a98a22 0x4cc13444f18262)) (q (w 0x14227ac1dd0267 0x7a40fd44fd816a 0x145419b40818102 0xb0629f82c083d3) (w 0x1d4a152c53f0549 0x16840384501881a 0xbf611e82fc80e3 0x93a283c5470ce1))) (q (q (w 0x151c21c424f83da 0x20629e80808873 0xa72284c59910c1 0x14e4144450b911e) (w 0xcbe29c832e8513 0x642140c5370501 0x8dc4084191802a 0xea627f83a88a1b)) (q (w 0x60a27fc5430a01 0x14ec44b418382da 0xa0600a82808a03 0x107e139849b083d) (w 0xb0a24dc05d09d1 0x1d40454511827a 0x22e1b9829e80eb 0x1742289c3730d0d)))) (q (q (q (w 0x1102037c10d00de 0x43622a8471034a 0x1a220d2c3af05ad 0xecc17e45158bee) (w 0x2741a242fd878a 0x25410243b3851a 0xbfc25c8492812b 0xf1625c84fa840b)) (q (w 0x2a204fc09f0209 0x8dc424887d00f6 0x159c29744938a6e 0x15b6258842e8a93) (w 0xbe6024864105f1 0x161e1cd83110b6d 0x7522d6c76303ed 0x1bb431b41d582ce))) (q (q (w 0x1f4416245b1861e 0x93e12780b68b6f 0x1c122e2c16703fd 0x4da2e3c74b0032) (w 0x20e40d04137811e 0xfc08c45d183ca 0x4660818101008a 0x1d2a2eec56510e5)) (q (w 0x153c21444cf899e 0x4761d0811c8853 0x1b0a214c5350851 0x17be44385ed8e56) (w 0x3fa2f8c7ad0d85 0xce41df80418082 0x1cc3ea86490d6e 0x3fe02880b90146))))))) (q (q (q (q (q (q (w 0x47437d841b1011 0xf7445a45f78f8e 0x17f62d085910b1e 0xf64293871b10fd) (w 0xce41df86e28bff 0xfcc26a83388c0b 0x7443cc460b8b26 0xcc4009810e8c2f)) (q (w 0x17542f186d901ea 0x4e1d1808509e2 0x17a430187fb021d 0x1784078410f8d5e) (w 0x1bec18880d90712 0x1b140878575092e 0x1943c6878108aa 0xdb41fa83ed0d7e))) (q (q (w 0xe8c1e9801306ca 0x172435b8663010a 0x28c27e80530c0a 0x164c26a84d30bfe) (w 0x14d4123834f07b2 0x8bc2a5851d0a4a 0xbfc16c824b0492 0x4e2b0855f05ae)) (q (w 0xf6417f83bf0c15 0xb6437d410f8b42 0xf2c30e422f85ae 0x774007c00f04d2) (w 0x1dd41d08089026a 0x4443e943318b32 0x22400741118216 0x3e2cc87750742)))) (q (q (q (w 0x16cc37384cf0e09 0x22435786ab0c22 0x84c0f7817e8713 0xb5c07f8217041e) (w 0xf7439588650172 0x134426984d50b22 0xda4109c5a10b1e 0x1b2412385ef061e)) (q (w 0x1aac09788aa87a7 0x1b9c05186d1017e 0x14d4186851906c6 0x1dd41d0839b0112) (w 0x10042e845c9846e 0x8bc3a485e18a9a 0x182e16982d1002a 0x1bea320c10b1129))) (q (q (w 0x14d42e487490bc2 0xe841cd8331002a 0x12bc2ea86410eea 0x1786044836d046e) (w 0x92426e87a90d75 0x1b1c14f85e1036a 0x1adc15184df048e 0x8dc1b687750746)) (q (w 0x1b44355841a8bc3 0x154431b871909ca 0x22429a85af0e92 0x94435d44e5846e) (w 0x4a427281dd0e32 0x22429a83bf07de 0x77438c425185b2 0x4c411384e50d76))))) (q (q (q (q (w 0x14d412886b701da 0xb6416883d30112 0x3e407b83ee83bb 0x7b4110822701da) (w 0x7240ee824b0d76 0x13740da804d009e 0x91c16882d305f6 0x17da027c3d309be)) (q (w 0x8dc29a861f0d56 0x3e43da80508393 0x187207bc0f701be 0x4c41d18269110a) (w 0x88411380f70d6e 0x6e412486bb03da 0x3de11b8089048e 0x1aec368824b0391))) (q (q (w 0x8340f181ed0dce 0x13741c181b5039a 0x137c11b824705ae 0x1d240f6802681f3) (w 0x722013c2470d76 0x18dc40f86d10736 0x76c11b8089004e 0x89c3d480ec804f)) (q (w 0x9c083824b0d76 0xb5426c848d01ee 0xdcc190804f01f2 0x1b1c2f0845f0d7e) (w 0x85c1ec83d3048e 0x4bc013404f8172 0x8dc1b68469001e 0xc4263400f83b6)))) (q (q (q (w 0xa6c0bd84fd0e82 0x22941b9851308da 0x10ec36286c30d7e 0x3c2fd8124804f) (w 0x9c25784690056 0x76c02784d709b6 0x17c41ec82170a1a 0xf4c11b80b90d86)) (q (w 0x1d442a400f848e 0x9e246848b044e 0x1d240e486d10c6d 0x13e08a81108063) (w 0x88a076c2170175 0x3b407bc073047a 0xc412486bb03da 0x91c05c86b70662))) (q (q (w 0xe8c1cd834f07a6 0xda402782370eea 0x54044800f061e 0x1adc08782d6801f) (w 0x157c2b086c90d86 0x1aac21486828063 0x106411b86370da2 0xc3c38285d108fe)) (q (w 0x543cd80890062 0xe8430781af03ca 0x1b44355856f0ae2 0x8dc2b186bb0c6e) (w 0x72207cc5350a96 0x41e11b86ab0852 0x92c31b86d101f2 0x3c2b186bb0492)))))) (q (q (q (q (q (w 0xe6c3bb400f848e 0x14d43a4860b03ca 0x92407686ba81f3 0x14c36382d701f2) (w 0x1b242fe84d309a2 0x13c2c788650172 0xda418787d30146 0x97c11b85990bde)) (q (w 0x16441e680150112 0x3e6123800f0b2e 0x165c36480130d85 0x1aec12e825f0b32) (w 0x4e00780f90ac6 0x28c087c217041d 0x176c0098369017e 0x158c35d86370c1e))) (q (q (w 0x3c12f80f90a52 0x3e12380b90112 0x4e18181e10789 0x3e62ab85630d79) (w 0x220a088c3bf0d71 0xe3c19241158b3e 0x5fc00381570a5e 0x4962c882150d62)) (q (w 0x1cb20abc00f0d95 0x1b0c12381570aae 0x77639686c28393 0x28c076c0b901d9) (w 0x7241b48089017e 0x1bec1c3821e83c3 0x1fe43498405029a 0x6bc2e085cb05ba)))) (q (q (q (w 0x443bb80590c26 0x79438c86070c1e 0x78435d82490c6e 0x13c29e80bf018a) (w 0x7241b48015061e 0x185412640bf8112 0x1c1413484cf0372 0x1b6430f86e70c6e)) (q (w 0x2fc2ea85d70a06 0x54187804f0a7a 0x13e0e4808906d2 0x148c38984870c55) (w 0x1ddc1cc8865021e 0x28c07686bb03ca 0x16442c783cd0fa6 0x91c05c804f0b2e))) (q (q (w 0x5418781570aae 0x13e0e4808906d2 0x1aec41a824f01d9 0xd3c2ab80b90d6e) (w 0x13c11482350456 0x13e0e48157048e 0x90441a80b701d9 0xf74091834f0172)) (q (w 0x1adc2cf83c10b22 0x3c12383270172 0x4a40e481570aae 0x3e027825f0262) (w 0x13e1de84c10e25 0x3c407a805500dd 0x4c42dc85e909e2 0x2142dc80c5010a))))) (q (q (q (q (w 0x4c404280f080ab 0x2fe0f28776816f 0x106a091c5d709e1 0x1fda0abc11d0852) (w 0x163426882d7077e 0xc62cc80308373 0xebc16b855f0371 0x72619c86e30c0a)) (q (w 0xc62cb80310e55 0xc412c81c90f11 0x165c35b86c307b2 0x13da0e4c5990d92) (w 0x7860e886170c32 0x6e60dc83af0dc5 0xab210fc2530419 0xce40dc42218bb2))) (q (q (w 0x16342c884d504aa 0x89e2cc885e8373 0x6e2120c11307a1 0x11fc1ef41b98ac6) (w 0xac42b780ab0652 0x176c31986ab0182 0x1534303860f0da2 0x173c15b802b0926)) (q (w 0x5429a85af0df6 0x1dd41d0839b0112 0x134416b40ab86da 0xd8c293831f109e) (w 0xbfc05581b509fa 0xe6437183f305e2 0x168414f836d0eea 0x99c09a812907b2)))) (q (q (q (w 0x6e435d40ab801e 0x187428186b70c6e 0x4bc05541b98b42 0x1afc0e481b904ce) (w 0x2ae361800f07b2 0xb5c3c4855f0bf9 0x1a841eb82ff0493 0x4a4126c3f107ee)) (q (w 0x3c3ba82670732 0xd3c1c083690b42 0x93e19380b90156 0x84e2b182530425) (w 0x211a128c6370d76 0xf4405282710ad6 0x1d5409582dd0f96 0x19440d7835306ae))) (q (q (w 0xa5412886070c1e 0x14d412786c70d7e 0x2240558369061e 0xf3421c424f802a) (w 0x19440dc86c70d7e 0x9420dcc0ab0c36 0x93c09780a70c12 0x2ac18783690372)) (q (w 0x133c37340ab8112 0x107430885b30eaa 0x1abc35585d50b92 0x55c1ec84af03ae) (w 0x99429a86c30d92 0x109c1338135025e 0x10720dcc36d001e 0x1b240eb81570712)))))))) (q (q (q (q (q (q (q (w 0x55e09784270a6a 0x99c13286bf0372 0x6e6213829f001e 0x1cd400c83cb0d91) (w 0x22141d085030e96 0x1afc127c0890c3a 0x2ae05584270372 0x168418283d90389)) (q (w 0x12e415f84fa8373 0x1adc3ca82d7040a 0xc141fb826503a2 0x4a42d087f507ae) (w 0x1dd41cc800f04ce 0x4a40dc86c306d2 0x1efa0e2c00f04ce 0xda410942058b42))) (q (q (w 0x146410286c30d76 0x221437386370732 0x2240e2861d0a06 0x6e40a08788838b) (w 0xc635b86c30062 0x4008812f01b5 0x16942ef862504f2 0x8741fd84010c7e)) (q (w 0x84c35d81e50ba2 0x1c1416e839b0ad6 0x183c30981af0256 0xc3c1b482510c0e) (w 0x2240e286c70062 0xa8c29a800f002a 0x2c11840018156 0x52c2d486bb0017)))) (q (q (q (w 0x212404086e70c6e 0x75c083841d0da2 0x3c1338265025e 0x1aec00583ca8023) (w 0x140c3538637023a 0xdcc19080110c3a 0x2e04486c307b2 0x3c133815704c9)) (q (w 0x171c1e54011884e 0x4430e85030db2 0x2c1b487750742 0x109c29a86b70d92) (w 0x2ac000800b8112 0x1ff41c0824c8003 0x158c2fe40118b42 0x50438187890d76))) (q (q (w 0x1dd41cc80110252 0x2e435b86bf06da 0x134c0e2800f064e 0x22c436240118002) (w 0xa7412887230c1e 0xc3c1a786bf06da 0xc600080110392 0xd4c1fc82930ef1)) (q (w 0xfcc35d83cd0ba2 0xe642b581290426 0x187c0e8812b04c6 0x1b443cb8651035e) (w 0x94418286070c1e 0x724187803106d2 0x168400a80890022 0x60008535001e))))) (q (q (q (q (w 0x2c35f824f044d 0x2e213800f0d92 0x1e2c09240018002 0x15442e840118b22) (w 0x158c0f680108063 0x600086ca8023 0x2ae2a985550751 0x1adc00082430229)) (q (w 0x36e11c82668003 0x10ac14880050911 0x22e045835c800b 0x15da083c4b50891) (w 0x12c4362826f08b2 0x1c2402f80a10922 0x3bc10286e30d7e 0x9641ec88170746))) (q (q (w 0x15441f080fb0d8e 0x1b2c39582530d76 0xc44450818e8143 0x13c436c833300fa) (w 0x178c2eb821b01aa 0x186c30e861f0c26 0xe8c29a8085001e 0x7440a8407d8aa2)) (q (w 0xd8c15d829e824b 0x98c12281248297 0x28417582ed00fa 0x409880ef001e) (w 0x9641ec8817069e 0x94c35d83e100a6 0x28616c86cb0e56 0x31407a800d0b55)))) (q (q (q (w 0xccc32785b90bd2 0xb64050851903d6 0xe8c29a80850262 0xf8402980010d96) (w 0x28639582530d76 0x3d405181230bc9 0x49427d803b0296 0xe8c042813103a2)) (q (w 0x3d417085748077 0x187403e85e30d4e 0xe8c29a80850262 0x91401d407d8aa2) (w 0x86a01dc6cb01de 0x1abc3098055036e 0xec24885750d4a 0x4c4007807d04c6))) (q (q (w 0x14c1a783a30a6a 0xee36586bb0aa2 0x28c02ac08b06c5 0xc7c01d85190c92) (w 0x1b2c00080a105ae 0x96407d83d9102e 0xf84185872b04a6 0x36424b822e8077)) (q (w 0x35405b857503a6 0x18842f486a704c6 0x1b14086867f0cf2 0x1e3416184710526) (w 0x4c400782d105ce 0x15441d18535010a 0x54c0ac81ac8117 0x28627d8471082a)))))) (q (q (q (q (q (w 0x2842758005105d 0xc7c1ae82091006 0x18402f808b05ae 0xfd41f686bf0e12) (w 0x1aec01d836506da 0x130c36380530616 0x213c07d83e104a6 0x1b2c00083270e56)) (q (w 0x8ba002c3d9102e 0x3542ba81b70902 0x178c35382630436 0x1754029807d0c26) (w 0x14428c83110ba6 0x2d426a864909e2 0x3c2ff85930146 0xe8c29a80850262))) (q (q (w 0x152c1ec8817069e 0xee2b186bb0ac2 0x187403e86d90e0d 0x1624415405f84c6) (w 0x4365803b0f12 0xf6440b856105ae 0x185c029805e8077 0xec26985930f12)) (q (w 0x14d40428131001e 0xd3c00086cb0746 0xb5c17f85630d76 0xee1ec88170ac2) (w 0x1943d184c30115 0x51436382bd00a6 0xbac05a829b00c6 0xfb41ae835b0d7e)))) (q (q (q (w 0xec1b2836d07ea 0x158435d82d705fe 0x2e400285270ac6 0x205c365800101de) (w 0x42002c01507b2 0xc3c1b4832704a6 0x1b0c09586470ca2 0x1b2c1d180850a6a)) (q (w 0x1b2400282990002 0x1a4c0f585aa8023 0x154406c803b8ece 0x191c16c80110d76) (w 0x2dc1878649014a 0x3c310826300b2 0xda42dc80c5001a 0x4ac32785e901ea))) (q (q (w 0xe8c04285350d86 0xa6400081310d96 0x4636386c9000a 0x17e3d282530951) (w 0x36438582e10075 0x4402f86bb0aa2 0x29432382990d8e 0x16405b830f0c92)) (q (w 0x34007862104c6 0x3d41b485b9018a 0x1b0c095864f0bd2 0x21429a86c9000a) (w 0x409886cb0746 0x13dc248870a8023 0x1e2435d830b0aa2 0x44269858f04a6))))) (q (q (q (q (w 0x98c0e88369061e 0x1b0c095864f0c42 0x21429a86c9000a 0x409886cb0746) (w 0x6dc0244011801e 0xf40f585bd0436 0x1c2c35d82e10b56 0x34008854b0ac6)) (q (w 0x98c06280f500b2 0x184c31085b90bd2 0x1924323864f014e 0x1b0c18783690256) (w 0x1b2c29a83a3000a 0x40428131001e 0x12dc38940058d92 0x1eec27b400d875a))) (q (q (w 0x1344025830b0023 0x41c42d84830492 0x1b24002800d0aae 0x363c485fc800b) (w 0x7c4435844b1005 0xee18f839701d6 0x1443c484db0b1d 0x4ac12985ec8093)) (q (w 0x152c2a886d90d76 0x166413380db0c3a 0x3c36585350746 0x1ba02cc0850262) (w 0x98c27880b703ae 0x183c30e85d50bce 0x4c40078637031a 0x121c2bd8399010a)))) (q (q (q (w 0x1e2426e86bb00a6 0x1cb42c6825904a6 0x155c26f834f07b2 0x17e000800500b2) (w 0x18e432804f05ad 0x15ec037c399017d 0x18c01384870d76 0x155c04283270b1e)) (q (w 0xc3c000800500b2 0x162013c05f0d86 0x18e0008005009e 0x163203ec3d71119) (w 0x1c4c031807d0fae 0x1402c855709be 0x1bc01382590002 0xc3c01382530d76))) (q (q (w 0x4042805f0d86 0x18742818636804f 0x94c35d81db04c6 0x9c1b481dd00bf) (w 0x1642ab8131001e 0xb5a013c001000a 0x94c12d804f0076 0xf642c684d70e5a)) (q (w 0xf642c684d70dae 0xf5c031888c8077 0x400280590e26 0x13c02f8590809f) (w 0x4c400280590aae 0x1aea027c00f0002 0xb5c0688253017e 0x13c1cc83bd075a))))))) (q (q (q (w 0x3bc01d86c3061e 0x1402c8557010a 0xdc201dc0270002 0x1d041f6858d077a) (w 0x1e2414d830707b2 0xda40ee86bf0d86 0x9c01d836506da 0x400280590aae)) (q (w 0x1b2c1d18884800b 0x4c4133861d0b3e 0x9e042800f0b2e 0x8a000c0050002) (w 0x69437140058a42 0x34011c3390c0a 0x168440b851d0d6e 0x148402a403b8002))) (q (q (w 0x120417086fa809f 0x98c2ba80d9036e 0x87410d80f501aa 0x184c2f3861f0d56) (w 0x794303860f0da2 0x94c35d85510c6e 0x4c41d1805100a6 0x14c400780890076)) (w 0x135402781210002 0xf6407d884f0e56 0x156000851d0b42 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,134146123333657),(1,462802796568949510136939906520152126201860),(2,1103508917198708937),(5,8855000152067277029401),(6,16779190416),(7,5704769561),(8,9445818464107209818270),(9,1153054011328929937),(10,119),(13,1153060609204256955),(14,316950432973885457347759194148),(17,77380144839944165458682001),(19,1157471837505167385),(23,62870636594534725597626501),(24,37783285817029995511898132),(29,72845971769823203250372633),(32,66498483964537087903039633),(36,1153058959063761040),(39,1103508367442894998),(42,8892298986173070016537),(43,1697249090063535636489),(44,77380550123302907959025689),(45,132507057823962),(46,2988579723667761758232),(53,139098758258749),(54,3136099631412239589397),(56,132506990731465),(57,117658147291287),(58,117661972979867),(63,1788098384641884189),(64,169330495422483),(74,117108861247637),(79,66498779238544706290942085),(84,1788098384641884180),(85,841836707952762046068782497812),(93,12550865046),(94,89471357805428339705757704),(95,27808540860944496229572628),(99,1062975421309165701),(100,130856582308030),(102,21270183535851542844630667506773098532),(104,140753260830910),(118,12550586393),(123,619034704184644539117428998295),(124,16845340730),(125,137455128600791),(126,10805780508),(127,35561007212066140005280570164231421977),(132,792376530542399079339147018271),(135,104465551261846),(136,1135028615890567196),(138,139104597016733),(139,9224471041072029909155),(140,66497856896847316790755476),(142,114852675792884722775466044),(143,619035913036677177452637946002),(153,11806492700914986754065),(155,169330495225885),(157,11678261401),(158,905319193217540233),(164,1333122667527823368),(173,30528623955077412745084948),(192,849262534061933691272201576518),(193,139103590449315),(199,119686976898087566174306320),(200,4501528025423478743076),(202,1126003273486450863),(208,169333179768852),(215,3514709),(217,3121461),(223,973128469445687188618243383332),(234,20670357563),(240,9445818464106001858609),(243,26642636804),(244,102762974757775526815367188),(251,169328817504276),(254,1058471820809355442),(256,4538385488073688842276),(258,132505916858569),(271,102816686686374),(272,2109588498292167009418566680363016),(275,1441220607819104316),(281,14020102025496744124445),(288,192420910940183),(319,12544240881519320178708),(320,563003834994483236),(322,8117540287063193264261),(324,13134550210374361849861),(327,4949504701725016120719537022992516),(332,15436791927),(338,140754468774075),(341,812120101642945084477869203524),(346,13422633063),(352,1139539913710534820),(359,414379549934452755),(366,102762974708232082422341652),(375,71334482607099957166186636),(377,16912957501),(378,129208120033446),(380,4132435505865285681168),(382,995412628187881619),(384,2064501),(400,122060287959187),(401,1603340847951945796),(406,13134568226422339960868),(407,3726638666391285547013),(410,7221379650771543236786418746949652),(412,11678261405),(417,14648101966986315333636),(418,990910679573102740),(422,14020102025498824900667),(424,117108861280405),(431,1130532164700119237),(456,9003029044096291979442),(463,114852675792886372445421597),(466,114852675792884722238455837),(473,8449599696438547390597),(483,1022575349041176426090643234866),(484,9003074086690508021924),(487,119687567279481713177509904),(515,14647192232167689969698),(525,7707625169460474244519336627019806),(526,217706389577753),(527,59157542118930243018153574775885766676),(529,886400735498763035597200678959),(531,16107184253),(532,14020102025497146990652),(537,1062977070777794724),(540,12618036868861838139465),(546,16980492510),(548,9445872513900345131213),(558,812122821726039217393512292360),(574,107598678090285486655184964),(589,500916914047733688567020687693106372640792),(634,11806492730052850196497),(639,125908377247907),(640,59380540940347),(641,3416373),(642,107598678076772488548261924),(643,13208332683068834390054),(644,175930249977918),(645,8781668110263303856294),(648,534852968530387177594783252633),(650,3006759),(653,103669890568996971143118898),(676,9003029041896664555698),(684,107598678099293235464388644),(685,21270183535851543029125133690326188080),(694,73753367372096930460573892),(697,963873136004235415),(704,1153060608667254972),(705,1139548160047939741),(706,765085634516693074348163432468),(707,316950433490335737471323045908),(723,216056316706820),(724,218255339962372),(726,26598581802957867438997512),(727,217706389553168),(728,3726634162791054270489),(729,3449173),(730,3481897),(731,484600642488792320663559293617633093238820),(735,3219725),(736,26295833830209098598187012),(737,126035018231867610875183154),(738,1387172463683010580),(741,224853215133712),(742,10201243669),(749,3514649),(750,1058449279075893402),(755,3514653),(757,1697249090063535636496),(762,16980090908),(764,2941225),(769,3547433),(776,3547445),(777,3383611),(784,3547457),(785,216061149134924),(787,3252549),(792,886400735498763035597200875593),(793,3514697),(794,139104396042430),(795,169330495414297),(796,217710416576588),(797,3911128627875431415836),(798,195720318345317),(802,990909029164671124),(805,1867813),(806,1607848842672619556),(808,3383639),(810,59489889687646532752506192862141669446),(811,3514711),(812,3481969),(815,215510655123486),(818,8707894651364685938852),(820,8449599696438547857609),(821,2941285),(822,3416421),(823,3449189),(825,3837377679278167588889),(827,3383655),(829,12550824068),(833,4132561623151150841932),(835,8523395679932774949014),(839,9224471044371840123058),(840,75566313316601913243377842),(841,124826092412252981700476978),(843,8043699254927570722963),(844,1022438076189417620),(845,129758144553130),(846,1153060608667246805),(849,1130524467246309524),(851,3416445),(852,129208187412678),(856,140754267005095),(871,1711438235534327867),(872,3449141),(873,1153060609606910165),(874,3911115109376611991556),(875,16980459741),(877,3481957),(878,2924853),(880,38689463420677833514811400),(881,9445818455310042661009),(885,9003002018649833939091),(887,34155401359852813221568532),(888,76473782561670215822180509),(891,9002984002601855647772),(892,7896035223746800451730),(893,3911115109377417396240),(894,9445818454210061607072),(896,9003002018649968648388),(900,12819243169),(904,9003096604688644874436),(905,1153060609204256988),(907,9003074085041173471428),(910,1736821),(913,132506655170758),(917,140754267332798),(918,139104999891134),(919,8707908163813708046537),(920,14020102025497213894707),(921,4538367472023697326116),(923,103367511432038939215175702),(925,169332575789092),(926,9003002020299303198916),(930,73752924596188818204934349),(931,122607426191521),(932,283758665448800272),(934,1040457422434017446),(938,12544182333624451366937),(941,7221379649562506678158901750562836),(942,107598567396306945705582628),(943,11806492702015236579353),(944,9003096605238333579428),(947,3800475185030400983044),(948,169332575789076),(949,287228687696074232038819004424),(952,287220224846320979518620336136),(955,27808540860944496229498900),(957,103368729025234195102449734),(961,103367511405016791560798230),(962,9445732883617312669841),(963,12819218576),(964,1564816),(970,1153054011530281136),(971,9445818460257040015536),(973,4722929499898980483101),(979,1333127617007878169),(981,999917878962077849),(985,881506399539432153216383942692),(987,8670987626026951278755),(988,12550693021),(989,16174686366),(993,6247269378149413246612630575120388),(994,8449410519962276364451),(995,114852675792886373922201660),(998,16980549732),(1001,2393557092557860895820887300947988),(1002,963857191877664917),(1004,19275915559573569796012425065751937032),(1005,103367511432038939215175750),(1006,104465550336023),(1008,13421977609),(1009,9003074084491283243209),(1010,1441222253529751599),(1011,11806492700915724967961),(1012,1333122667527847941),(1013,56494705126883906559250118477571391508),(1014,1261056275853246481),(1015,13134604257418583777315),(1017,15369281682),(1021,10920940921525859721221),(1023,9003074083389556687011),(1025,1099002568590942386),(1027,6572233603522159163589908880556057),(1029,1441222253529473041),(1031,12544240880419607224345),(1033,130857454854307),(1034,1085498367583789219),(1035,140753663516894),(1036,115154464377298079441371204),(1037,1062977070777917636),(1038,17181819067),(1040,8707894651364685938725),(1042,7261736538969629752420575858122822),(1044,1022435876964696212),(1046,1466500),(1049,3136275292688763527190),(1051,84931392655893696445202454),(1053,2393611563733162676467502080901140),(1054,127006345027734),(1055,4280040961660980240392),(1058,55531042054169),(1060,1788098385245667353),(1061,16175177946),(1063,137455128658135),(1064,1053968221517553861),(1068,881506399539414137166392426532),(1069,139104396091610),(1070,139104127590618),(1071,1441222257086545980),(1074,17181663422),(1075,107900983327660189825122374),(1076,107598235323386772274618404),(1079,14160674900),(1083,16980484314),(1085,9445732885817275449497),(1086,26642522130),(1088,8449599694786998206597),(1091,2105456),(1093,15906676954),(1097,1950115816477605896),(1100,10920940922625371529224),(1101,11806492736653476732953),(1103,1085495069049110694),(1105,8449599696438547783828),(1111,619034704184649047666267979927),(1113,9445723876418058043549),(1115,15772123323),(1116,119860459176123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2486547,get4 s2486547 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2486547 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b24005802700b1 0x9e02a800b8ad2 0x81435f826f1065 0x14fc36b86b70d8a) (w 0x28c40b86cb0046 0x48442784d500a2 0x3ec02785a10e56 0x9c00083d90a3a)) (q (w 0x13e3e686ca8047 0xdcc35f864b0f4d 0x16d4220829306b6 0x18dc303860d0cee) (w 0x130c35d83fb08ae 0x111412986c90d8e 0x148428e86cb0e5a 0xf640278417002a))) (q (q (w 0x58c0b5800280ab 0x203c3ad83350622 0x183c30681af0db6 0xdb413784630c6e) (w 0x94c36486bf0d76 0x15400286cb0e5a 0x224011851d07b2 0xe0138001009e)) (q (w 0x5240c481750b81 0xb5c07f810e800b 0x2e4432858f09a2 0x1b0c1b4830f0b42) (w 0x8e006804b009a 0x189c21c843d100d 0x63a013c4010c72 0x9c0a68485080e)))) (q (q (q (w 0xd543ed80a703c2 0x1d541e683d70b16 0x6bc2da803b0436 0xe8c1d086130ca2) (w 0x181c307860d0736 0x18dc0f28031017e 0x8c12986bb0aa2 0x105c029804d0616)) (q (w 0x1514006830f06d2 0x14c400783270d86 0xc000851d0a46 0x16842b48089002a) (w 0xd543ee8442801b 0x2a011c6510cee 0x148c011400b801a 0x16442c783cd0986))) (q (q (w 0x1acc2cd400d8a3a 0x155405586230ebe 0x94c35d81910aa6 0x9cc0d7861f001a) (w 0x19cc303860f0da2 0xfec325845b0b8a 0x22400a85310d8e 0x3c000804f082e)) (q (w 0x2c365859d09be 0xc3618369061e 0x16c403886be8047 0x94c1eb86bb10b6) (w 0x8c2698635088a 0x2c3658001009e 0x22ba011c0030d86 0x18dc35d80ed047e))))) (q (q (q (q (w 0xfec22b800d0c0e 0xc3c00a85230172 0x3628e86c306d2 0x4a409880410d6d) (w 0x28c03987d50fa6 0xb5c08786c30172 0x1b1c06880490dae 0x16441e683dd001a)) (q (w 0x147429180b910ca 0xda41878089002a 0x98a006c59f0d86 0x3c055813103b6) (w 0x35c3f58736804f 0xff41c386d5014a 0x9c349821d07fe 0x19440d7861f05ba))) (q (q (w 0x183c368832f0c26 0x18dc0f280bf0c0e 0x14c400682530d76 0x40278089002a) (w 0x1b2400586cb001e 0x1b0c1b4830f0046 0x1b2c11b80018006 0xc11481148007)) (q (w 0x73c459400b8002 0x167c222872d0782 0x1afc2ab83d906e6 0x15a4005804f108a) (w 0x94c457400d8006 0x2c291800d0176 0x2e411582170d76 0xc2ab80010452)))) (q (q (q (w 0xc11a86b68007 0x222c21b40018002 0x2e07380088007 0x3636781b30341) (w 0x2ea007c8510ad9 0x158c0f6825301ee 0x9e25583c88047 0x14ba018c1670315)) (q (w 0xee1a581fd06be 0x114422984d308f1 0x12e2ae857e8083 0x138427484c900b9) (w 0x1560858056809b 0x18f202cc6270c85 0x541fd845b10ce 0x141c2fc818680bf))) (q (q (w 0x134c40e406388c2 0x163c0e3848e80df 0x13240ba844680e3 0xc343bd821080fb) (w 0x145c06640858a5a 0x76299801d0402 0x4ca044c27d05ad 0xe7c1d286fb0836)) (q (w 0x10c33d408b8f8e 0x28607281030232 0x2ae283866b0a09 0x2d608581bd00ad) (w 0x188413281850316 0x14ac00140b78c06 0x222c3ff40038a86 0x27e021809e819b)))))) (q (q (q (q (q (w 0xe18d833f0005 0x1bc2068c59d0e25 0xbf408040d58a82 0x36e2a7858681af) (w 0x1332073c16f086d 0x10ec23b40eb8a2a 0x3de23586c681db 0x11ca07dc43b053d)) (q (w 0x10ec15040ff8876 0x41e20486c68207 0x1b1a086c40f0d8d 0x1134363410f89a6) (w 0x46622786c6822b 0x1372090c4530d8d 0x10ec0bf41238876 0x4ae23786c6824b))) (q (q (w 0x11d2099c46d0d8d 0x1044363414b8876 0x54626b86c6829b 0x1b1a0a9c4db0d8d) (w 0x5ec36341578536 0x58e0be86c682b3 0x1b1a0b5c74d0d8d 0x1aa4363417b8f2e)) (q (w 0x5fe34d86c682fb 0x1b1a0c6c8130d8d 0x1f8c363418f902a 0x69639186c68323) (w 0x1b1a0d6c7610d8d 0x1a1c36341b3907a 0x6e617a86c6836f 0xa620e2c7170d8d)))) (q (q (q (w 0x12436341c78876 0x72644f86c68093 0x1b1a020c0410d8d 0x148c37c406f80de) (w 0x77614582ee83af 0x1c0cc87b9023d 0x92c0968266800f 0x5340f7852e823f)) (q (w 0x786087858c825b 0x14ba0f5c5370699 0x43c2c741fd820e 0x81620680088403) (w 0xbda109c1ed043d 0x16616d827700b2 0x6760ce84ab0361 0x56a06bc0e101ad))) (q (q (w 0x2441a1415b861e 0x72054c0a910fa 0x166424c846502ce 0x1f622f807c8363) (w 0x3a08fc22d023d 0x14ec42c400f85a2 0x22e2cc808a843f 0x205a116c3b90afd)) (q (w 0x19c1f6422f87b2 0x41c397406787e2 0xedc1f642318266 0xc1c163423985fe) (w 0xddc1ed8051027a 0x9163a383ec8487 0x9261ec837506b5 0x92e1c983950a5d))))) (q (q (q (q (w 0xfda126c38f0721 0x53c092424f85fe 0x9462e686c0829f 0x95618783670665) (w 0x19a212ec55f0d1d 0x90a12fc31b0756 0x5ac0ab836102c6 0xd6a0abc37f0162)) (q (w 0x17e4283416b87b2 0xfd2131c1850487 0x782132c3f105ca 0xb8c27941e187ae) (w 0xf740084267885e 0x1e22138c4d1102e 0x13a2139c58f0616 0x196436d832d00b2))) (q (q (w 0x14a40b1820c80b3 0x7da024c04900a2 0xa2200bc019002e 0x66046827503d2) (w 0xa601481d90061 0x15fa046c30509e5 0x50c3c241e98a82 0x9d63c48590841b)) (q (w 0x1e22116c5410459 0x9de1ba872b00ce 0xea13cc31d0011 0x150c04b831d03e2) (w 0xdbc18c816a8077 0x5ae04a86c0812f 0x9f61fd845910d1 0x33a144c37b0689)))) (q (q (q (w 0x143c10e40cf8286 0x188c32f428b8a2e 0x14409e80ce8523 0x482067c20b0396) (w 0x15cc05d41cb853a 0x82e1d8873c8177 0xa662a684c50ab5 0x8020fec53f03f9)) (q (w 0xdfc06742018b42 0xa6e2d0817a819f 0x1c02100c5630401 0x202c3e1429f86de) (w 0x1fc3e386388543 0xa8e1d2823b073e 0x7f208bc1ef022d 0x5442ca41ef8aae))) (q (q (w 0x97e1bc825e83fb 0x712158c5a1045d 0x72a0e2c2830266 0x5360a68159031e) (w 0x63e2ab83c10b05 0x163a0e5c1c10845 0x135427c81c38386 0x9cc2538270856f)) (q (w 0x74c002427189a2 0x2942d480a70b5e 0x140ba8242800b 0x11840b081690b82) (w 0x209421c40a78056 0x151c14a86510cee 0x9ce09d83f48487 0xaee18285a107d9))))))) (q (q (q (q (q (q (w 0x44616b83bd0221 0xd4404f80d70011 0xebc088409f8f72 0x15041e180d081af) (w 0x9de1ec82768223 0xb22139c30504e5 0x164a01ac309006a 0x99a15ec5a107b2)) (q (w 0x150410542678962 0x9e40f8852e8417 0x7340aa8124857f 0x736109881d0176) (w 0xa8a109c51b06a5 0x11c427d42a38d4e 0xf641ae42d1860a 0xdbc1ae42dd86de))) (q (q (w 0xb9620987b685c7 0x10c2091c1cf0245 0x11f426542ed9116 0x169c02384410d0a) (w 0x5a405386770cda 0x18b431780a502c2 0x151c15682210fb2 0x11e14a836b07f6)) (q (w 0x1fba052c5330849 0x66c24740a78922 0xf3c1a941618826 0x109428c81e7054e) (w 0x1844336865703f2 0x74c24f8497004a 0x19fc33c867d03b2 0x141c13180ab00c6)))) (q (q (q (w 0xa540b383fb002a 0x18e2308630804b 0x194163810302f5 0x140435d40ab80c2) (w 0x44416b41698922 0x1b7405241118d3a 0xfec0b381d5014b 0x3360b680cc82f7)) (q (w 0x1f40ba88930cfd 0xb6c00b827a80fb 0x140c319845d055a 0x30200bc5fb0c02) (w 0x170403d8317106e 0x1e9c0a4816510fa 0x4bc2d78627002e 0x1f41b58001026a))) (q (q (w 0x5e0ed80150056 0xa4203dc1cf0275 0x74c44c407d8226 0x1f1c0548638826b) (w 0x2a60408429023a 0x1b4a08ec4b30359 0x1f9c15041758b3e 0x1cec0b2815f0fca)) (q (w 0x63e0c786b68337 0x8ec29b85030545 0x5e40c987c4835b 0x64e35380a882f3) (w 0x1fa0e7c3bb0d6d 0x22c2d786af0c22 0x22e04d86b680ff 0x14f430386a50151))))) (q (q (q (q (w 0x2a6182829a8137 0x1c206bc0ef01ad 0xc2c06880510a3e 0x12942ab85a307ca) (w 0x168c1ee801107ba 0x13442c684a509a2 0x1b02038c5570b46 0x1c42d184b70222)) (q (w 0x50c36b83f281df 0x1c407780010d6a 0x168c2c887890b46 0xc2c13a40ef8aae) (w 0x3be2ab85a301de 0x1afc14a81810871 0x71c1bf83cd06ca 0x5d436080ef07b2))) (q (q (w 0x3442b4804f0aae 0xf6436180ef07c6 0x43c00840d181de 0x168c1f483dd01a2) (w 0x436040d181de 0x5d406880ef8d6a 0x9d2068c4b70aae 0xf5c1d6806780ce)) (q (w 0x44606885570b46 0x50e26a81c309ed 0x6060b3826f043d 0x1c6088807105ad) (w 0x93c0a1813b01dd 0x5d403883bd05fe 0x155c2d180d1096e 0xbfc122824e80e3)))) (q (q (q (w 0x4462b081e081a3 0x9dc1fd83c70d85 0x15440f285610222 0x5403886cb0a66) (w 0x1b0a0a1c0010d6a 0x11641fd81c38486 0x1aec2b3811104ee 0x50e00086b50286)) (q (w 0x11641fd82490385 0xe2c1c6811101f6 0x1afc0a180010d6a 0xdd4058835c8287) (w 0x1ad20e1c31f07aa 0x9fc36181c30002 0x21ea0e1c6470d7e 0x116415541c787aa))) (q (q (w 0xf5c1f982f10222 0xebc0e386c306ce 0x94404786b7027e 0xc9c0a1862d0386) (w 0x221a09fc6bf04de 0x1584033414389be 0xd2a033c3ab07ae 0x5c4071826b03ae)) (q (w 0x9435b82170fb2 0x1ad4041802b02ce 0x1e4033836506f6 0x11641fd82370a66) (w 0xeac2b0831b072e 0x70e361829507ae 0x16b409486e304e9 0x1ad41b5802b02ce)))))) (q (q (q (q (q (w 0xeac1eb8561046e 0x3ec04b81c30d86 0x44435f813f0d82 0x70e03886cb0286) (w 0x1b040e1837b00cd 0x9d2033c143027e 0xf5c2b0837f041a 0xde415d413f8286)) (q (w 0x1ad400086c10756 0x19e1eb8067027e 0x5ec35d819f0175 0x40c161826b0112) (w 0x1ad400086c108b6 0xb242af80888177 0xdc05d812b056e 0x1b040a28051050a))) (q (q (w 0xde10b86b50002 0xb0c0ff826b0149 0x1adc1fd81030106 0x50403080a908aa) (w 0x46c01b80650156 0xde437e83ed07b2 0x8dc2998143060a 0x1b040b380710d96)) (q (w 0xfda01bc6b50002 0x102030c30b0282 0xd1413580470d62 0x16b403c86a30d32) (w 0xac0b3841709be 0x5fa020c36b08ce 0xabc14a84a7032e 0xb5c178860f0c66)))) (q (q (q (w 0x107412783f71092 0x1440da80410252 0x1b0411b814300c2 0xa741ee84670002) (w 0x1b0c1b5883f0d6e 0x1b2c299816707b2 0xdc35f802b00e2 0x72020c6b500ce)) (q (w 0x62c13080110922 0x1074424860d0b6a 0x119c0158167046e 0x17040538010803b) (w 0x16d436d80c30052 0xac307860d0bb6 0x1aea023c36b08ce 0x21c02381d5103a))) (q (q (w 0x6d426a801d0b5a 0xac0b382370a66 0x1aea00ec6b506d6 0x1860ea80238046) (w 0x17040238173021d 0xdac2d680870186 0x74c0c3860f0bb6 0x59c30685b50316)) (q (w 0x772023c02b08ce 0x1a416b80390972 0x62c0e8803f0f2a 0x144030860d0b6a) (w 0x1041f483eb003a 0x1b0c1b5883f0d6e 0x14cc0a183d907ba 0x1b040b380710d96))))) (q (q (q (q (w 0x1ad401582170002 0x19c01b86bf08ce 0xfcc0948046803b 0x1b2c11b85330286) (w 0xa400e86b500e2 0x1afc233860d0b6a 0x6e2014c067006e 0xbfc15782d7052a)) (q (w 0x4e4014403985e2 0x20fc35b803907e6 0x50c14e86c306d6 0x7403886cb0a66) (w 0x61c0b8860f0c66 0x59c233860d0b6a 0x19c01b86bf0056 0x8e416b40298d6a))) (q (q (w 0xe60a182b106de 0xdac030883f0d6d 0x7401c86c30052 0x14cc01b86bf0056) (w 0x59c03380710d96 0x85c35a80010d82 0xa62af8270803b 0x1b0400e83b705ae)) (q (w 0x19c0a186b50002 0x157c0a18270803b 0x77c1db80d0806f 0x124418784f70d82) (w 0x207435d85010502 0x1b0c0a180710d96 0x19c01b82d705fe 0x144201cc3fb02ce)))) (q (q (q (w 0x9cc12783dd05ce 0xdfc01c84d50276 0xb5c17f801d0286 0xe60818067006e) (w 0x1e240f180af0429 0x13ec00981f90f76 0x17c33f84910c22 0x59c00a853300c6)) (q (w 0x13ca009c29507f6 0x4c261881d02d2 0x1afc0a5802502e2 0x105c0a1845b0072) (w 0x1c436582370a66 0xb5c17f86c3003a 0xa22009c067006e 0x9bc1cc86c102d6))) (q (q (w 0x14cc191857504d6 0x96c2c9402588ce 0x50c008403987ba 0x122020c10f05fe) (w 0xb2401a87090196 0xdfc09580a9049e 0xbac17480250d7e 0x1aac01c80410922)) (q (w 0x75430686d10db6 0x1bc0a686bb0aa2 0xb5c17f8013021e 0x1b2c11b8143006e) (w 0x4e00e806700e2 0x135427b87090579 0xfd41f6813b05d6 0xdd41ec82d705fe)))))))) (q (q (q (q (q (q (q (w 0x19c00e80130562 0xa1c07340138286 0xd60b18118804b 0xde2a183b70e89) (w 0x97407d820903f9 0xf6404b82e30abe 0x1b4a01cc5430632 0x7b42a4404190ba)) (q (w 0x12606b86b6808f 0x93403b83410641 0x17e05983190496 0x18635f84690d91) (w 0xb22031c4ab018d 0x41435b4065860e 0xdec1d5834680cf 0xb7c31d406f8636))) (q (q (w 0x8f404f407783d6 0x14ac01b40878776 0x11c438882d7001e 0x150c12f83790506) (w 0xb2c16684a08113 0x2960d6861c813f 0x3a053c23d0d6d 0x322007c54305a6)) (q (w 0xb5a054c803040e 0x3c14e80a90562 0x41c0e4810f034a 0x2242a18455056a) (w 0x150c44581c48153 0x2a403086c908be 0x186054806104be 0x1ac054c2370d95)))) (q (q (q (w 0x3ba035c2350d6e 0xd4405040ab81aa 0xed407786bb0f72 0x2ac25684c105ae) (w 0x8dc115822901f2 0x1ac05482350d6e 0x286256817480d7 0x28416b84c102e9)) (q (w 0x1e9c3fd80588143 0x202c2da81db08ca 0x1834368861f0d92 0xc9c03581d502ce) (w 0x1ad436284b70922 0x12f43624059897a 0x91c14585588153 0xe5c2c886c901a6))) (q (q (w 0x184c36d831b07ae 0x7540b386070c1a 0x1642cb80a90a76 0x124405083b100d6) (w 0x167c0254059896e 0x150402c86bb047e 0x155c0ba80a10762 0x12e00086c10172)) (q (w 0x166295833b0cc9 0x208203bc0770d9d 0xc6c29586ef1116 0x5a050c0010d82) (w 0x29444d4017852a 0x68401140a58b32 0x1da011c0b9042e 0x1ee406686bb0706))))) (q (q (q (q (w 0x8c36886ab0f8e 0x1adc1dd8351053e 0x16643628543014a 0x4360806b0362) (w 0xbe2011c0790a6e 0x4bc15682af04da 0x1fb414a8135000a 0xdac0d280c50182)) (q (w 0x1b0c35f829d0056 0x1b1414f80610112 0x1b0405c801d0776 0x18cc2ed86c90002) (w 0x1da430685b50c1e 0x51c01180790a6e 0x1600086c106a2 0xd4400287b90d75))) (q (q (w 0x1b12002c0010d82 0x142a18077803a 0x1b2400086c10172 0x2e403b40058046) (w 0x80439581cc80ef 0x94c2d080b90ac6 0x1b0c43782dc8153 0x1dac3b8836b0146)) (q (w 0xac05486bb03ca 0x4c403b80890d7e 0x85c36480050d6e 0x436080b900d6) (w 0x1601180790a6e 0x2e410b80a90d91 0x28409480868047 0xd2c1b283790d7e)))) (q (q (q (w 0x1b141dd8543068a 0x8c05281b10d6e 0x1400086c100d6 0x65419c40238d76) (w 0x19142b1823d010e 0x1400086c10776 0x8c04186b70d76 0x28c123820e8047)) (q (w 0xe141c38355043a 0xd3416f83a7062a 0x184c32886ab0d9e 0x172c30386d10cba) (w 0xdbc10b86c30336 0xeec1a2864506ca 0x1b0405c80150d6e 0x79400285370002))) (q (q (w 0x1f943f3880b0aa2 0x1daa03bc02300d6 0xd141b283790fc2 0x20c098800d0732) (w 0x14dc00086c100d6 0x21e01181e5000a 0x2862a180590695 0xd340ae864b0922)) (q (w 0xd1428186a70e76 0x1adc03b83bb0c3a 0x14dc00086c1010e 0x28203bc023000a) (w 0xd14213864b0966 0x20c0ae86b70776 0x436081a10e76 0x1dc01180050a6e)))))) (q (q (q (q (q (w 0x1ac40a78058810f 0x149c18d808500b6 0x150c0d2834b052a 0xa74361801d0d8a) (w 0xdbc10b84270d7e 0x541a2836506f2 0x1400086c10172 0x181c32880770b2e)) (q (w 0x743414005810e 0x166407880d9084e 0xedc16b847b00ee 0x3d417083ab0172) (w 0xeec35b80830262 0xe642ba860f0bce 0x21c36886ab000a 0x1ac01185510a6e))) (q (q (w 0x842002c0010d82 0x163441684d5024a 0x3ec04b8073022e 0xf5c2b083970222) (w 0x150c05c831b0756 0x2142011c089051a 0x8e36280230052 0x165c10b8427003a)) (q (w 0x1400086c10172 0x168410b80228053 0x436080b9003a 0xec004401d800a) (w 0x5f4216817f02aa 0x8e205828d0372 0x5c370815d004d 0x1b0c14e802301da)))) (q (q (q (w 0x1b240ed806b0072 0xac1dd80610a86 0x1b0436282830d7e 0x45c00440178002) (w 0xf5c2b0839701c6 0xeec00b88510636 0x1b1435b8543051a 0x1ac36481b1014a)) (q (w 0xa400280010d82 0x5da002c6cb003a 0x12c00240178376 0x14dc2818192800b) (w 0x15f425686d6803b 0x102c03140238afe 0xa603581b0804f 0x1a015c37f0419))) (q (q (w 0x5b40bc400783e6 0xee035885e8073 0x33a025c13302ad 0x5b417640598406) (w 0x1861bf827280b7 0x107a020c5570081 0x14e400c40638a72 0x1ce29d87b28033)) (q (w 0x17a03bc4950531 0x167c1fb405f83e2 0x21607086b68107 0x1ada043c0dd0d6d) (w 0x39435b408981be 0x11602286b6812f 0x1ada049c0930d6d 0x10c35b40998132))))) (q (q (q (q (w 0xfe01f86b68087 0x1ada050c3af0d6d 0xf0435b40a5877e 0x2ae08086b68153) (w 0x2ce28e825b0b21 0x2ee2c681230b21 0x94c2b183cd0b21 0x4841ec829c8183)) (q (w 0x30e08681510b1a 0x29c062c0750445 0x31429740c98a5e 0x32e04285dc818b) (w 0x158c0f682530189 0x163a062c22905e6 0x10c00f40cf8986 0x1c04b8224803f))) (q (q (w 0xd12068c0a70332 0x2ea069c08b039e 0x193419140bb87ae 0x22c37b40d582ce) (w 0x4ac04640d786f6 0x15842af82d6811b 0x37e1ec858c81bb 0x1ca070c2590b1d)) (q (w 0xa72039c6d10cde 0x1fca071c11501be 0x102c0b680c7057e 0xa34416869081cb) (w 0x22411140e7867a 0x158c0ca4089814e 0x158c12b808881df 0x3c628581208113)))) (q (q (q (w 0x1eaa07ac1f301a1 0xf7403040f987b2 0x33a030c1df0f76 0x130c06f40cf848e) (w 0x4c01486c88203 0x9a2088c6c5020b 0x3d205bc621016e 0x1344008411b8ac6)) (q (w 0xec05a82688243 0x16d430f818b030a 0x76c035860d0da2 0x2d40c086be816b) (w 0x1ac05c80b70cea 0x2de0ed846502ce 0xfc03388b70091 0x22403c812380a2))) (q (q (w 0x1aec0fb80a701de 0x19d40f181e50c22 0x14ec137875d01aa 0x48a095c46502ce) (w 0x1aec0f180ef0112 0x7dc39d81f900f2 0x1e60b3806b0a76 0x1b2a044c55f0185)) (q (w 0x5c404480490b02 0x16d436d818504fa 0x11940b380790c1a 0x1afc095849103b6) (w 0x1ac36480b70b2e 0x17d4365404981fa 0x1aea024c6c50092 0x14ec39d8079014e))))))) (q (q (q (q (q (q (w 0x2a4365407982ce 0x138c26180f08153 0xfdc1f882f107b2 0x108431e83f90152) (w 0x2de23281670a76 0x2a436585f50b01 0x1241bf80b70922 0x2d42cb86590db6)) (q (w 0x16d40c281710172 0x76c07e80790c1a 0x1b14364846502ce 0x1b2c2fa81e88093) (w 0x73c045837b0d46 0x2d42cb80490d82 0x2e40b3846500f2 0x1b1400986c901fa))) (q (q (w 0x119436440498222 0x1435a40798d8a 0x382024c0490117 0x54c07040a989b2) (w 0xfc403d8590816b 0x167c2ab83d901be 0x1afc047815a80f7 0x2de1b2837f0d86)) (q (w 0x1440d181a700d1 0x4340a880a9091e 0x15ec1f283e70dae 0x8c1ee83d710ee) (w 0x54c3c340c38aae 0xae2c685910056 0xf435d80d901e5 0x15e42df81bf116e)))) (q (q (q (w 0xb404185bb0dae 0x4ec0288053060e 0xf7406180b5011e 0xb601085570056) (w 0xb408180ff0589 0x64031833704d6 0x23c36281670a72 0x86a00cc0210d92)) (q (w 0xffc12386bb002e 0x109410a823f0a2e 0xcac05185810e66 0x1f6c1ac88770a46) (w 0xa5c1e683d70186 0xc3c00a85390056 0x5e1cc81710aae 0xfec08180ff0b6d))) (q (q (w 0x6fc31485f3002e 0x6140108019073a 0x1b2c36481db0062 0x1ac00085390d7e) (w 0x179c30386510c26 0x1b6c361827f061e 0x4c03c860d0b6a 0x4dc30781af011e)) (q (w 0x2dc02486c502ce 0x5e02486c500d6 0x5a00cc167026d 0x5e36086c5020a) (w 0xcdc365839900f5 0x2c4137835d061a 0xdd41ec85390d7e 0x6430781af011e))))) (q (q (q (q (w 0xfec08084408043 0xd740db82930a4e 0xdd41ec80b10f56 0x1e430386770042) (w 0x1b1400a80130032 0x1b0400b81110092 0x1b2c0148886802f 0x1ad436280170b3e)) (q (w 0x1b2200bc6c10002 0x33c27040138026 0x1cc30f868d0076 0x155c2cf86d30922) (w 0x76c0b3806b0d96 0x158c11f822c8033 0x82c13580d48043 0x130435d82d703ca))) (q (q (w 0x14ec1bd8021095a 0x1b2c2ab86d30922 0x44403580190b2e 0x5e3628465002e) (w 0x22c00b80130d89 0x5e1ee80b28027 0x49a00cc8190ae9 0x5442c7402187ba)) (q (w 0x4f403440298abe 0x25c111402b80a2 0x24c004402d84a6 0x7d406540318132) (w 0x4340a881188077 0x242b28006807b 0x10c042809705ae 0xc403380ab008a)))) (q (q (q (w 0x105c009400781ea 0x150c18d80468063 0x150c00940458026 0x12629f8012808f) (w 0x4a031c4b30025 0x10cc00940678816 0x1ce21b801280d3 0x4a03cc42f0025)) (q (w 0x12ec009407b851a 0x21625f80128107 0x4a049c0310941 0x10d40094097850e) (w 0x2ae25180128147 0x4a059c81b0025 0xa3c00940b589fe 0x30e4288012816f))) (q (q (w 0x4a065c1830025 0xecc00940cf8582 0x13e018804e81ab 0x4a06cc6910025) (w 0x33400940e18322 0x3be07b8012819b 0x4a078c8a30025 0xc00940f38266)) (q (w 0x3d608380128007 0x4a07bc19d0025 0x99c009404b8096 0x406118801281ff) (w 0x4a081c1ef0025 0x5b40094105822e 0x16e02d8012820f 0x4a086c2a50025)))))) (q (q (q (q (q (w 0xb4400940c7818e 0x45e44580128223 0x4a08cc4bd0025 0x5bc00941238fe6) (w 0xe601c8012824f 0x4a08ec11d0025 0x94009412b9102 0xc6018809e804b)) (q (w 0x4a013c0270025 0xdc00940418082 0x3e0078012806f 0x4a04fc18f0025) (w 0x81400940e581ca 0x4e0738012825f 0x1e414e805f0185 0x17e02380f50202))) (q (q (w 0x56408382e505ad 0x1e618d8279016a 0xf604480f30079 0x9c063808505ad) (w 0x1142b1852f00f2 0x9e02380f503da 0x31c072805f0011 0x4740c6811501ba)) (q (w 0x43c077800f00c6 0x1e2007c04701ea 0x34c06b807b105a 0x116045837b008e) (w 0x13d43f2811f00fd 0x1aec21381ad0c3a 0x3c02286cb0d92 0x3e180802705e6)))) (q (q (q (w 0x7c4004809d0255 0xc6c1d8812d0206 0x9e2ab808b008e 0x3c013859f0081) (w 0x9e04280e0801f 0x3d408785a101c5 0x168407f80dc8083 0x10428e80f5021e)) (q (w 0x116031808c8083 0x10202fc10f0b42 0x43c07785a1008a 0x12404184488083) (w 0x2841f840458aae 0x29c003407987ae 0x25c0938068800f 0x7c4091807280d3))) (q (q (w 0x54c01a407f8a46 0x49c00f403581ea 0x7e04b80330132 0x28a019c2410f05) (w 0x322041c097024e 0x82042c00f01ea 0x1f9435d4021815e 0x1cc2042c0850bd6)) (q (w 0xcdc0fd85b30d56 0x23c1d180898b0a 0xc1c164826b010a 0x8409e805100a6) (w 0x142413482470216 0x4ec0ed801d0c3a 0xd406286c9084e 0x20b4297807500be))))) (q (q (q (q (w 0x1b2c38e80f50106 0xc3c1bf80b901e6 0x1b04045804b0d86 0x29434b4075801e) (w 0x29c0038009005a 0x21c004402d81a2 0x14405780210366 0x1aec3f285eb00a6)) (q (w 0x7c09d80b9005a 0x76c13480f3006a 0x2a00fc05f0d92 0x2e05780210366) (w 0xdfc09e806500a1 0x3a408b8068805b 0x9ac01680210016 0xe8c00686bb0112))) (q (q (w 0x91c085801f011e 0x7430e850904d2 0x1b24213813b03b6 0x148c02f8035046e) (w 0x12c361830f00ea 0x1b2c007871d0d82 0x372005c08b01e6 0x2e005851d004e)) (q (w 0x29c05080a51171 0x3aa00fc563000e 0x126c05e84e7092a 0x1aec3f2805700ba) (w 0x3c3608001003e 0x109c134812908d2 0x10436481db046e 0x36c16786d48003)))) (q (q (q (w 0x125424e82a902be 0x139c3f48189030a 0x1d240e081bd09c2 0x23c1d184f5001a) (w 0x9a4284810b0002 0x7430e85fb0d16 0x1b24213846903b6 0x1b040458041046e)) (q (w 0x2c35f86cb001e 0x1b0c12a86be8003 0x37c12d8059035e 0x544014803d0c1e) (w 0x1aec1cc86d70ed2 0x23c2cf801b0af6 0x1b0408c809f0116 0x155c024800f0e3a))) (q (q (w 0x12401140018002 0xc1c015400b8aae 0xb5a006c13b00a2 0x394039400f80ce) (w 0x7434584e68037 0x1f6a00fc00108be 0x19dc32a40218066 0x2ea011c0010ca2)) (q (w 0x1d22013c00105aa 0x428785510396 0x1ec41480c68053 0xb606c83488057) (w 0xce045837d01e1 0x1a64076805b0011 0xdec01986eb01aa 0x22c000804700de))))))))) (q (q (q (q (q (q (w 0x13b427783f68067 0xe402d81610276 0x22c055837b008e 0x33416b80dd0026) (w 0x11c004812f016a 0x3740164035905a 0x20b401a831d006e 0x1b24425837b0056)) (q (w 0xae045804700de 0xb5c00780130035 0x45c01983b701ba 0x137c045804700de) (w 0x37408240138056 0x11c08380b50006 0xe0458013012a 0xdd407c40138d82))) (q (q (w 0x184088401b8116 0xae04585a100c6 0x29c02180f705ad 0xce0478012805b) (w 0x201ac3a30025 0x3ec0004037852a 0xf622f80008073 0x4a020c3370025)) (q (w 0xd9c00940438122 0x126056808a808f 0x2025c0b10115 0xc3c0094053887e) (w 0x166188801280af 0x4a02dc3130025 0xe84009405f8736 0x196201800080c3)))) (q (q (q (w 0x1c72033c4010001 0x1d9c00040698006 0x1d63cd801280df 0x4a03dc2330025) (w 0x1ddc00940839076 0xe00180b6810b 0x21e00084390025 0x172044c2cf0025)) (q (w 0x204009405d800a 0x23605f80128103 0x136002804d0001 0x202ac00500a9) (w 0x494000408f856a 0x4c002806c8123 0x1b61ba808a800b 0x204ac2550025))) (q (q (w 0x72c000407780ee 0x25e09d808a8003 0x4a04cc09b0025 0x3f4045401d803a) (w 0xbe017808a8137 0x22a00cc0190025 0x340454007800e 0x7e00f8012801b)) (q (w 0x2009c0210025 0x99416b40018a2e 0x1b41ec822f00f2 0x8604d86c9110e) (w 0xec091802d0011 0x1c05080a505ae 0x158c04d811b014e 0x170c3298012800f))))) (q (q (q (q (w 0x10c43e806f0cc2 0x1a404081fb03f2 0x4e02b806b002a 0x21c1ab806700f9) (w 0x4c30386510d26 0x54034806100be 0xb601b804700ae 0x19c16c80930ae9)) (q (w 0x8c10982d70d4a 0x164426183cd07ae 0x1ac00a80690b1e 0x11c02b808f110e) (w 0xac35f802d006e 0x154401086c30d92 0x1b2c00386bb03ca 0x162c0084023813e))) (q (q (w 0x96c028830b07e6 0x1b24031888704b2 0x163c26880228023 0xa011c8870d92) (w 0xc2c01f802f001e 0x1eec02880a1014a 0x26c12c825b0022 0x62001c6c900c6)) (q (w 0xb6413580130062 0x8c29280dd00e6 0xdc02b80630006 0x7e443e868102ba) (w 0x1544016808900d2 0x1b2c00386bb03ca 0x1b0c023806b013e 0x1b2401586bf0042)))) (q (q (q (w 0xc2c09082d68007 0x4402880a1014a 0x147400b802304b2 0x7e443e86810006) (w 0x18c443809b00d2 0x7942a8802d0112 0x27c36580070d76 0x84361804700d6)) (q (w 0xe364802b0d7e 0xd5c03281130009 0x181c3288693010e 0xdc01680850006) (w 0x1b0c35f8057008e 0x1a436480210056 0x15440f2806b002a 0x27c36580070d76))) (q (q (w 0x16c02c86d48007 0x12740b280530d26 0x7c0c581890292 0x42402e8055009a) (w 0x184c11387e504d2 0x1dc30e85fb0d16 0xf40ed801d0132 0x7942a880030b32)) (q (w 0x27c00386cb0d76 0xe035801500d2 0x23404180c10d75 0x1b0c02b8047006e) (w 0xe435f80350036 0x221c038802b0d96 0x1ac00a80690d92 0x1d2002c0030066)))))) (q (q (q (w 0x42c01487490002 0x19e411384f504d2 0x542cc801d0c3a 0x76c01e800300d6) (w 0x167c0864001800a 0x610c80010d96 0x2ca003c59900f5 0xd7401c82b30572)) (q (w 0x12c1ec801b07ea 0x2a404b811900da 0x137c013804505ae 0x1c36585570b3e) (w 0x1a43b486d10d56 0x1400086bb0066 0x96c10a40118006 0x6a40d58049001a))) (q (q (w 0x33c03f80910012 0x1afc13580250196 0x1b0c02b80950082 0xb5c1cc80a90022) (w 0x1142bd8027001e 0x155c2cf81190016 0x1aac003804f0d96 0x1da430786d1035e)) (q (w 0x1426f80010d76 0x3480030066 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h22 h26 h32 h48 h60 h63 h90 h91 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u32 (R u26 (R u20 Z1405 20) 26) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u86 := (R (R (R Z4014 u22 22) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u112 := (R (R (R Z4150 u48 48) u60 60) u124 124)
  have u127 := (R (R (R Z4166 u60 60) u63 63) u124 124)
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have good : Claims4 f s2486547 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u91 Z1369 91),(R u57 Z2499 57),Z3514⟩,⟨(R u26 Z450 26),Z1751,(R u37 Z2710 37),Z3813⟩,⟨Z701,(R u112 Z2052 112),(R u57 Z2916 57),Z701⟩,⟨(R u20 Z973 20),(R Z2273 u124 124),Z3208,(R u20 Z973 20)⟩⟩,⟨⟨Z141,Z1495,Z2563,Z3619⟩,⟨(R Z487 u90 90),(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2776 u22 22),Z3866⟩,⟨(R u71 Z748 71),(R u121 Z2106 121),(R u121 Z2933 121),(R u71 Z748 71)⟩,⟨(R Z1075 u69 69),Z2346,(R u127 (R u112 Z3298 112) 127),(R Z1075 u69 69)⟩⟩,⟨⟨Z288,Z1536,Z2615,Z3689⟩,⟨(R Z570 u28 28),Z1865,(R u86 Z2799 86),(R (R Z4137 u60 60) u124 124)⟩,⟨(R u112 Z799 112),Z2158,(R u121 Z2978 121),(R u112 Z799 112)⟩,⟨(R u7 Z1149 7),(R u112 Z2371 112),Z3375,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z365 71),(R u32 Z1626 32),(R u20 Z2657 20),Z3753⟩,⟨Z631,(R u37 Z1915 37),Z2881,Z631⟩,⟨(R u20 Z868 20),(R Z2221 u123 123),(R u127 (R u121 Z3143 121) 127),(R u20 Z868 20)⟩,⟨(R u86 Z1224 86),(R u127 Z2427 127),Z3451,(R u86 Z1224 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u91 Z1379 91),(R u121 Z2516 121),Z3564⟩,⟨(R u26 Z456 26),Z1755,(R u101 Z2732 101),Z3825⟩,⟨(R u7 Z707 7),Z2056,(R u57 Z2920 57),(R u7 Z707 7)⟩,⟨(R (R u20 Z995 20) u28 28),Z2299,(R u127 Z3252 127),(R (R u20 Z995 20) u28 28)⟩⟩,⟨⟨(R u20 Z160 20),Z1500,Z2567,Z3644⟩,⟨(R (R Z514 u3 3) u27 27),Z1836,Z2784,Z3875⟩,⟨Z758,Z2122,(R u121 Z2941 121),Z758⟩,⟨(R u86 Z1113 86),(R Z2353 u48 48),Z3321,(R u86 Z1113 86)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u32 Z1555 32),Z2626,Z3708⟩,⟨Z583,Z1870,Z2813,(R (R Z4162 u60 60) u124 124)⟩,⟨(R u1 Z814 1),Z2167,(R (R (R Z3024 u27 27) u60 60) u63 63),(R u1 Z814 1)⟩,⟨(R u71 Z1171 71),Z2375,Z3386,(R u71 Z1171 71)⟩⟩,⟨⟨Z386,(R u32 (R Z1632 u28 28) 32),(R u20 Z2666 20),Z3769⟩,⟨Z641,(R u101 Z1937 101),Z2885,Z641⟩,⟨(R u20 Z880 20),Z2227,Z3158,(R u20 Z880 20)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u112 Z2466 112),Z3458,(R u57 (R u26 Z1245 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u91 Z1391 91) u123 123),(R u121 Z2529 121),Z3570⟩,⟨(R u26 Z460 26),(R Z1763 u97 97),Z2753,Z3830⟩,⟨(R u7 Z722 7),(R u57 Z2070 57),(R u57 Z2924 57),(R u7 Z722 7)⟩,⟨(R (R Z1046 u5 5) u22 22),(R u101 Z2316 101),(R u127 (R Z3260 u123 123) 127),(R (R Z1046 u5 5) u22 22)⟩⟩,⟨⟨Z180,(R u26 Z1507 26),Z2589,Z3656⟩,⟨(R u91 Z529 91),Z1844,Z2791,Z3881⟩,⟨(R u32 Z770 32),Z2139,Z2946,(R u32 Z770 32)⟩,⟨(R u86 Z1127 86),Z2361,Z3328,(R u86 Z1127 86)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u91 Z1591 91),(R Z2644 u123 123),Z3716⟩,⟨Z598,(R u101 Z1891 101),(R u127 Z2834 127),Z598⟩,⟨(R u65 Z843 65),Z2190,(R u57 Z3112 57),(R u65 Z843 65)⟩,⟨Z1182,(R (R (R Z2406 u39 39) u48 48) u63 63),Z3427,Z1182⟩⟩,⟨⟨(R u65 Z415 65),Z1727,Z2685,Z3780⟩,⟨Z675,Z2011,Z2892,Z675⟩,⟨Z917,Z2251,Z3181,Z917⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u112 Z2484 112),Z3475,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1447,Z2547,Z3613⟩,⟨Z477,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2764,Z3852⟩,⟨(R u71 Z739 71),(R u121 Z2093 121),(R u57 Z2928 57),(R u71 Z739 71)⟩,⟨(R u86 Z1054 86),Z2329,(R u32 Z3279 32),(R u86 Z1054 86)⟩⟩,⟨⟨(R (R Z191 u67 67) u84 84),(R u32 Z1516 32),Z2593,Z3665⟩,⟨Z546,Z1850,(R u86 Z2795 86),Z3978⟩,⟨(R u112 Z788 112),Z2143,(R u57 Z2954 57),(R u112 Z788 112)⟩,⟨(R u7 Z1137 7),(R u112 Z2367 112),Z3339,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z340 7),(R u127 (R u91 Z1597 91) 127),Z2650,Z3733⟩,⟨Z609,Z1905,(R u127 Z2847 127),Z609⟩,⟨(R u65 Z856 65),Z2196,(R u121 Z3136 121),(R u65 Z856 65)⟩,⟨(R u32 (R u20 Z1199 20) 32),(R u127 (R u112 Z2414 112) 127),Z3436,(R u32 (R u20 Z1199 20) 32)⟩⟩,⟨⟨Z440,(R Z1735 u33 33),(R (R Z2699 u84 84) u124 124),Z3786⟩,⟨Z688,(R (R Z2035 u39 39) u48 48),Z2910,Z688⟩,⟨(R u91 Z954 91),(R u112 Z2260 112),Z3203,(R u91 Z954 91)⟩,⟨(R (R u26 Z1310 26) u28 28),Z2488,Z3508,(R (R u26 Z1310 26) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u91 Z1372 91),(R u57 Z2503 57),Z3515⟩,⟨(R u26 Z452 26),Z1752,(R u37 Z2712 37),Z3816⟩,⟨Z703,Z2053,(R u57 Z2917 57),Z703⟩,⟨(R (R u20 Z991 20) u28 28),Z2276,Z3209,(R (R u20 Z991 20) u28 28)⟩⟩,⟨⟨(R u20 Z155 20),Z1496,Z2564,Z3620⟩,⟨Z493,Z1818,Z2780,Z3868⟩,⟨(R u71 Z749 71),(R u121 Z2109 121),(R u121 Z2934 121),(R u71 Z749 71)⟩,⟨(R u86 Z1104 86),Z2348,(R u112 Z3304 112),(R u86 Z1104 86)⟩⟩,⟨⟨(R u86 Z290 86),(R u86 Z1546 86),Z2616,Z3691⟩,⟨(R Z571 u28 28),Z1866,Z2806,(R (R Z4144 u60 60) u124 124)⟩,⟨(R u112 Z802 112),Z2164,(R u121 Z2980 121),(R u112 Z802 112)⟩,⟨(R u71 Z1163 71),Z2372,Z3382,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z366 71),(R u32 (R Z1627 u28 28) 32),Z2659,Z3754⟩,⟨Z632,(R u101 Z1932 101),Z2882,Z632⟩,⟨(R u26 Z873 26),(R Z2222 u123 123),(R u127 (R u121 Z3144 121) 127),(R u26 Z873 26)⟩,⟨Z1235,(R u112 Z2462 112),Z3452,Z1235⟩⟩⟩,⟨⟨⟨Z35,(R u91 Z1384 91),(R u121 Z2519 121),Z3566⟩,⟨(R u26 Z457 26),Z1756,(R u101 Z2738 101),Z3827⟩,⟨(R u7 Z713 7),(R u112 Z2057 112),(R u57 Z2921 57),(R u7 Z713 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R u101 Z2307 101),(R u127 Z3257 127),(R (R u20 Z996 20) u28 28)⟩⟩,⟨⟨(R u20 Z161 20),(R u32 (R u26 Z1501 26) 32),Z2573,Z3651⟩,⟨(R (R Z519 u3 3) u27 27),Z1839,(R u86 Z2786 86),Z3876⟩,⟨Z759,Z2128,(R u121 Z2942 121),Z759⟩,⟨(R u86 Z1119 86),(R u112 Z2356 112),Z3322,(R u86 Z1119 86)⟩⟩,⟨⟨(R u71 Z320 71),(R u32 Z1556 32),Z2632,Z3710⟩,⟨Z589,(R u37 Z1875 37),(R (R Z2830 u39 39) u63 63),(R (R Z4165 u60 60) u124 124)⟩,⟨(R u1 Z819 1),Z2168,Z3105,(R u1 Z819 1)⟩,⟨(R u71 Z1172 71),Z2380,Z3390,(R u71 Z1172 71)⟩⟩,⟨⟨Z387,Z1712,Z2674,Z3775⟩,⟨(R Z646 u69 69),(R u101 Z1939 101),Z2886,(R Z646 u69 69)⟩,⟨(R u26 Z884 26),Z2232,Z3161,(R u26 Z884 26)⟩,⟨(R u57 Z1253 57),(R u112 Z2468 112),Z3469,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u91 Z1392 91) u123 123),(R u121 Z2532 121),Z3589⟩,⟨Z467,Z1765,Z2754,Z3833⟩,⟨(R u7 Z723 7),(R u57 Z2074 57),(R u57 Z2925 57),(R u7 Z723 7)⟩,⟨(R u86 Z1050 86),(R u101 Z2320 101),(R u127 (R Z3262 u123 123) 127),(R u86 Z1050 86)⟩⟩,⟨⟨Z182,Z1510,Z2590,Z3658⟩,⟨(R u91 Z535 91),Z1845,(R u86 Z2792 86),Z3888⟩,⟨(R u32 Z772 32),Z2140,(R u57 Z2951 57),(R u32 Z772 32)⟩,⟨(R u86 Z1128 86),Z2362,Z3333,(R u86 Z1128 86)⟩⟩,⟨⟨Z334,(R u127 (R u91 Z1592 91) 127),(R Z2646 u123 123),Z3718⟩,⟨Z599,(R u101 Z1892 101),(R u127 Z2837 127),Z599⟩,⟨(R u65 Z847 65),Z2191,(R u57 Z3123 57),(R u65 Z847 65)⟩,⟨(R u32 (R u20 Z1187 20) 32),(R (R (R Z2407 u39 39) u48 48) u63 63),Z3432,(R u32 (R u20 Z1187 20) 32)⟩⟩,⟨⟨(R u65 Z424 65),Z1729,(R (R Z2695 u84 84) u124 124),Z3782⟩,⟨Z677,Z2023,Z2906,Z677⟩,⟨(R u20 Z921 20),(R u112 Z2254 112),Z3182,(R u20 Z921 20)⟩,⟨(R u121 Z1279 121),(R u112 Z2485 112),Z3500,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1469,Z2559,Z3614⟩,⟨Z479,Z1799,Z2765,Z3853⟩,⟨(R u71 Z740 71),(R u121 Z2096 121),(R u57 Z2929 57),(R u71 Z740 71)⟩,⟨(R u86 Z1056 86),Z2335,(R (R (R Z3285 u48 48) u60 60) u63 63),(R u86 Z1056 86)⟩⟩,⟨⟨Z247,(R u26 Z1519 26),Z2594,Z3666⟩,⟨Z564,Z1852,Z2796,(R (R Z4062 u60 60) u124 124)⟩,⟨(R u112 Z791 112),Z2145,(R u57 (R u26 Z2955 26) 57),(R u112 Z791 112)⟩,⟨(R u7 Z1141 7),(R u112 Z2368 112),Z3352,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z342 7),(R u127 (R u91 Z1598 91) 127),(R u20 Z2651 20),Z3746⟩,⟨(R Z621 u5 5),(R u37 Z1906 37),(R u127 Z2850 127),(R Z621 u5 5)⟩,⟨Z859,(R Z2217 u123 123),(R u121 Z3137 121),Z859⟩,⟨(R u32 (R u20 Z1200 20) 32),(R u112 Z2415 112),Z3437,(R u32 (R u20 Z1200 20) 32)⟩⟩,⟨⟨(R u26 Z443 26),(R Z1737 u33 33),Z2700,Z3789⟩,⟨Z693,(R u112 Z2048 112),Z2911,Z693⟩,⟨(R u91 Z958 91),(R u112 Z2262 112),Z3205,(R u91 Z958 91)⟩,⟨(R (R u26 Z1311 26) u28 28),(R u57 Z2490 57),Z3509,(R (R u26 Z1311 26) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u91 Z1375 91),(R u57 Z2506 57),Z3524⟩,⟨Z453,Z1753,(R u37 Z2719 37),Z3820⟩,⟨Z704,(R u112 Z2054 112),(R u57 Z2918 57),Z704⟩,⟨(R (R u20 Z992 20) u28 28),(R u37 Z2278 37),Z3210,(R (R u20 Z992 20) u28 28)⟩⟩,⟨⟨(R u20 Z157 20),Z1498,Z2565,Z3632⟩,⟨Z497,Z1831,Z2781,Z3873⟩,⟨(R u71 Z751 71),(R Z2112 u97 97),(R u121 Z2939 121),(R u71 Z751 71)⟩,⟨(R u86 Z1109 86),Z2349,Z3318,(R u86 Z1109 86)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1549 u90 90) u96 96),Z2618,Z3694⟩,⟨(R Z572 u28 28),Z1868,Z2807,(R (R Z4155 u60 60) u124 124)⟩,⟨(R Z805 u96 96),Z2165,(R (R Z2998 u90 90) u124 124),(R Z805 u96 96)⟩,⟨(R u71 Z1165 71),Z2373,Z3384,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z368 71),(R u32 (R Z1628 u28 28) 32),(R u20 Z2660 20),Z3756⟩,⟨Z635,(R u101 Z1933 101),Z2883,Z635⟩,⟨(R u26 (R u20 Z878 20) 26),Z2223,(R u121 Z3149 121),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u112 Z2463 112),Z3454,(R u57 (R u26 Z1242 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u91 Z1389 91) u123 123),(R u121 Z2523 121),Z3568⟩,⟨Z458,Z1758,(R u101 Z2742 101),Z3828⟩,⟨(R u7 Z716 7),Z2064,(R u57 Z2922 57),(R u7 Z716 7)⟩,⟨Z1023,(R u101 Z2310 101),(R u127 (R Z3258 u123 123) 127),Z1023⟩⟩,⟨⟨(R Z163 u3 3),(R u32 Z1503 32),Z2579,Z3652⟩,⟨(R u91 Z522 91),Z1842,(R u86 Z2788 86),Z3877⟩,⟨(R u32 Z761 32),Z2135,(R u121 Z2944 121),(R u32 Z761 32)⟩,⟨(R u86 Z1125 86),(R u112 Z2358 112),Z3324,(R u86 Z1125 86)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1579 u27 27) u63 63),(R Z2641 u123 123),Z3713⟩,⟨Z594,(R u37 Z1885 37),(R (R Z2832 u39 39) u63 63),Z594⟩,⟨(R u1 Z830 1),Z2169,(R u57 Z3110 57),(R u1 Z830 1)⟩,⟨(R u71 Z1174 71),Z2382,Z3424,(R u71 Z1174 71)⟩⟩,⟨⟨(R u1 Z389 1),Z1725,Z2676,Z3776⟩,⟨(R Z647 u69 69),(R u101 Z1940 101),Z2890,(R Z647 u69 69)⟩,⟨(R u86 Z897 86),Z2238,Z3179,(R u86 Z897 86)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u112 Z2482 112),Z3470,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u91 Z1393 91) u123 123),(R Z2537 u97 97),Z3609⟩,⟨Z470,Z1773,Z2755,Z3835⟩,⟨(R u7 Z725 7),(R u57 Z2076 57),(R u57 Z2926 57),(R u7 Z725 7)⟩,⟨(R u86 Z1051 86),(R u101 Z2322 101),(R u127 (R Z3263 u123 123) 127),(R u86 Z1051 86)⟩⟩,⟨⟨Z185,(R u32 (R u26 Z1512 26) 32),Z2591,Z3661⟩,⟨(R u91 Z538 91),Z1847,Z2793,(R (R Z3957 u60 60) u124 124)⟩,⟨(R u32 Z775 32),Z2141,(R u57 Z2952 57),(R u32 Z775 32)⟩,⟨Z1129,Z2365,Z3335,Z1129⟩⟩,⟨⟨(R u7 Z335 7),(R u127 Z1594 127),Z2647,Z3721⟩,⟨Z602,(R u101 Z1901 101),(R u127 Z2841 127),Z602⟩,⟨(R u65 Z849 65),Z2193,(R u57 Z3124 57),(R u65 Z849 65)⟩,⟨(R u20 Z1189 20),(R u112 Z2409 112),Z3433,(R u20 Z1189 20)⟩⟩,⟨⟨(R u65 Z431 65),Z1732,(R (R Z2697 u84 84) u124 124),Z3783⟩,⟨Z678,Z2030,Z2907,Z678⟩,⟨(R u20 Z924 20),(R u112 Z2256 112),Z3183,(R u20 Z924 20)⟩,⟨(R u121 Z1280 121),(R u112 Z2486 112),Z3505,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1470,Z2560,Z3615⟩,⟨Z481,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2767,Z3854⟩,⟨(R u71 Z742 71),(R u121 Z2100 121),(R u121 Z2931 121),(R u71 Z742 71)⟩,⟨(R u86 Z1058 86),Z2336,(R u127 Z3292 127),(R u86 Z1058 86)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u86 Z1534 86),Z2597,Z3668⟩,⟨(R Z567 u28 28),Z1854,(R u86 Z2797 86),Z4063⟩,⟨Z795,Z2148,(R u57 (R u26 Z2956 26) 57),Z795⟩,⟨(R u7 Z1146 7),(R u112 Z2369 112),Z3372,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z343 7),(R u32 Z1615 32),Z2653,Z3749⟩,⟨Z626,(R u37 Z1910 37),(R Z2855 u103 103),Z626⟩,⟨Z864,(R Z2219 u123 123),(R u121 Z3138 121),Z864⟩,⟨(R u32 Z1202 32),(R u127 (R u112 Z2418 112) 127),Z3439,(R u32 Z1202 32)⟩⟩,⟨⟨Z444,Z1749,(R u37 Z2703 37),Z3791⟩,⟨Z694,Z2050,(R u57 Z2914 57),Z694⟩,⟨(R u91 Z961 91),Z2264,Z3206,(R u91 Z961 91)⟩,⟨(R (R u26 Z1312 26) u28 28),(R u57 Z2493 57),Z3510,(R (R u26 Z1312 26) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u91 Z1378 91),(R Z2511 u33 33),Z3563⟩,⟨(R u26 Z454 26),Z1754,(R u101 Z2729 101),Z3823⟩,⟨Z705,(R u112 Z2055 112),(R u57 Z2919 57),Z705⟩,⟨(R (R u20 Z994 20) u28 28),(R u37 Z2285 37),(R u127 Z3239 127),(R (R u20 Z994 20) u28 28)⟩⟩,⟨⟨(R u20 Z158 20),Z1499,Z2566,Z3635⟩,⟨Z500,Z1833,(R u86 Z2783 86),Z3874⟩,⟨Z754,Z2117,(R u121 Z2940 121),Z754⟩,⟨(R u86 Z1110 86),(R Z2351 u48 48),Z3319,(R u86 Z1110 86)⟩⟩,⟨⟨(R u7 Z305 7),Z1553,Z2619,Z3707⟩,⟨Z575,Z1869,Z2810,(R (R Z4159 u60 60) u124 124)⟩,⟨Z811,Z2166,(R u57 Z3013 57),Z811⟩,⟨(R u71 Z1169 71),Z2374,Z3385,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z369 71),(R u32 (R Z1629 u28 28) 32),(R u20 Z2663 20),Z3763⟩,⟨Z637,(R u101 Z1936 101),Z2884,Z637⟩,⟨(R u26 (R u20 Z879 20) 26),Z2225,(R u121 Z3150 121),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u112 Z2465 112),Z3456,(R u57 (R u26 Z1244 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u91 Z1390 91) u123 123),(R u121 Z2525 121),Z3569⟩,⟨(R u26 Z459 26),(R Z1760 u97 97),Z2748,Z3829⟩,⟨(R u7 Z719 7),(R u57 Z2067 57),(R u57 Z2923 57),(R u7 Z719 7)⟩,⟨Z1038,(R u101 Z2313 101),(R u127 (R Z3259 u123 123) 127),Z1038⟩⟩,⟨⟨Z178,(R u32 Z1504 32),Z2588,Z3653⟩,⟨(R u91 Z525 91),Z1843,Z2790,Z3879⟩,⟨(R u32 Z764 32),Z2138,(R (R u121 Z2945 121) u123 123),(R u32 Z764 32)⟩,⟨(R u86 Z1126 86),(R u112 Z2359 112),Z3327,(R u86 Z1126 86)⟩⟩,⟨⟨(R u71 Z330 71),(R u91 Z1590 91),(R Z2642 u123 123),Z3715⟩,⟨Z597,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2833,Z597⟩,⟨(R u65 Z840 65),Z2170,(R u57 Z3111 57),(R u65 Z840 65)⟩,⟨(R u71 Z1175 71),Z2395,Z3425,(R u71 Z1175 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1726,Z2679,Z3778⟩,⟨Z652,Z1957,Z2891,Z652⟩,⟨(R u86 Z909 86),(R u112 Z2250 112),Z3180,(R u86 Z909 86)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u112 Z2483 112),Z3472,(R u121 (R u91 Z1276 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z2541,Z3610⟩,⟨Z473,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2758,Z3840⟩,⟨(R u71 Z736 71),(R u57 Z2080 57),(R u57 Z2927 57),(R u71 Z736 71)⟩,⟨(R u86 Z1053 86),Z2325,Z3264,(R u86 Z1053 86)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),(R u32 (R u26 Z1513 26) 32),Z2592,Z3663⟩,⟨(R Z541 u67 67),Z1848,(R u86 Z2794 86),(R (R Z3977 u60 60) u124 124)⟩,⟨(R Z780 u48 48),Z2142,(R u57 (R u26 Z2953 26) 57),(R Z780 u48 48)⟩,⟨(R u7 Z1132 7),(R u112 Z2366 112),Z3337,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z339 7),(R u127 Z1595 127),Z2648,Z3722⟩,⟨Z605,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u127 Z2843 127),Z605⟩,⟨(R u65 Z853 65),Z2194,(R u127 (R u121 Z3132 121) 127),(R u65 Z853 65)⟩,⟨(R u32 Z1191 32),(R u127 (R u112 Z2411 112) 127),Z3434,(R u32 Z1191 32)⟩⟩,⟨⟨Z436,(R Z1734 u33 33),(R (R Z2698 u84 84) u124 124),Z3784⟩,⟨Z681,(R (R Z2033 u39 39) u48 48),Z2909,Z681⟩,⟨(R (R Z943 u3 3) u27 27),Z2258,Z3184,(R (R Z943 u3 3) u27 27)⟩,⟨(R (R u26 Z1309 26) u28 28),(R u112 Z2487 112),Z3506,(R (R u26 Z1309 26) u28 28)⟩⟩⟩,⟨⟨⟨Z87,Z1472,Z2562,Z3616⟩,⟨Z484,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2770,Z3861⟩,⟨(R u71 Z745 71),(R u121 Z2102 121),(R u121 Z2932 121),(R u71 Z745 71)⟩,⟨Z1064,Z2339,(R u127 (R u112 Z3293 112) 127),Z1064⟩⟩,⟨⟨(R u86 Z287 86),(R u86 Z1535 86),Z2607,Z3670⟩,⟨(R Z569 u28 28),Z1858,(R u86 Z2798 86),(R (R Z4111 u60 60) u124 124)⟩,⟨(R u112 Z797 112),Z2152,(R u121 Z2977 121),(R u112 Z797 112)⟩,⟨(R u7 Z1148 7),(R u112 Z2370 112),Z3373,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z362 71),(R u32 Z1616 32),(R u20 Z2654 20),Z3752⟩,⟨Z628,(R u37 Z1913 37),Z2859,Z628⟩,⟨(R u26 (R u20 Z866 20) 26),(R Z2220 u123 123),(R u127 (R u121 Z3142 121) 127),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u86 Z1212 86),(R u127 Z2420 127),Z3449,(R u86 Z1212 86)⟩⟩,⟨⟨(R u26 Z446 26),Z1750,(R u37 Z2706 37),Z3792⟩,⟨Z700,(R u112 Z2051 112),(R u57 Z2915 57),Z700⟩,⟨(R (R Z966 u67 67) u84 84),(R u112 Z2267 112),Z3207,(R (R Z966 u67 67) u84 84)⟩,⟨(R (R u26 Z1314 26) u28 28),(R u57 Z2497 57),Z3512,(R (R u26 Z1314 26) u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
