import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2474121 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227941) (lf 286725) (lf 286725)) (node (lf 11879686309) (lf 131954818023496) (lf 11879686309) (lf 11879686309)) (lf 128106595147973) (lf 16712016103)) (node (node (lf 270353) (lf 3211601) (lf 270353) (lf 270353)) (lf 93089501971846011145191444) (lf 6375989319) (lf 139104396091565)) (node (node (lf 12684861595) (lf 3539321) (lf 12684861595) (lf 12684861595)) (lf 105015911276699) (lf 990910679573102740) (lf 9445818464107210014928)) (node (node (lf 127005338427555) (lf 11274616849) (lf 127005338427555) (lf 127005338427555)) (lf 1153025970829459632) (lf 1135028616763703452) (lf 141304358756543))) (node (node (node (lf 172037) (lf 3309867) (lf 172037) (lf 172037)) (node (lf 7449468967) (lf 136354072559706) (lf 7449468967) (lf 7449468967)) (lf 50033081278531) (lf 136905372803241)) (node (node (lf 46732801187861) (lf 3490139) (lf 46732801187861) (lf 46732801187861)) (lf 12416606375) (lf 62127843434573) (lf 61030076833839)) (node (node (lf 1318945) (lf 3539327) (lf 1318945) (lf 1318945)) (lf 11658617006051033448476) (lf 12765570287955625001034) (lf 2040055)) (node (node (lf 92919941079177) (lf 15704342545) (lf 92919941079177) (lf 92919941079177)) (lf 14161584323) (lf 140202699612319) (lf 17249050873))) (node (node (node (lf 630801) (lf 3244349) (lf 630801) (lf 630801)) (node (lf 11215841098488869093392) (lf 138554169589866) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 981897982156300482) (lf 131407546245323)) (node (node (lf 3825475593) (lf 3457383) (lf 3825475593) (lf 3825475593)) (lf 1515701) (lf 1728595) (lf 131407411994831)) (node (node (lf 11476983971) (lf 14228168788) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 999920078253867162) (lf 141303956054201)) (node (node (lf 58827831861283) (lf 126455112319016) (lf 58827831861283) (lf 58827831861283)) (lf 117111747322053) (lf 6913024067) (lf 3482023))) (node (node (node (lf 385041) (lf 3227975) (lf 385041) (lf 385041)) (lf 3959840803) (lf 15906480331) (lf 13429734148749316948012)) (node (node (lf 837756402579759250) (lf 3482023) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064422427) (lf 1531274456545771588) (lf 1657386792662171696)) (node (node (lf 12148088997) (lf 17046741118) (lf 12148088997) (lf 12148088997)) (lf 12819325087) (lf 53332555767837) (lf 139104127525053)) (node (node (lf 1053944579064422562) (lf 139650057355316) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007083520195) (lf 56631493189671) (lf 3227925)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 15906218149) (lf 119860995244116) (lf 15906218149) (lf 15906218149)) (lf 128107132035269) (lf 132506789404873)) (node (node (lf 1319057) (lf 3424597) (lf 1319057) (lf 1319057)) (lf 11363464594523139899412) (lf 14027448523) (lf 1957999)) (node (node (lf 14832378013) (lf 3391869) (lf 14832378013) (lf 14832378013)) (lf 855787295844221082) (lf 136903762026697) (lf 9445818464106941382832)) (node (node (lf 1384489) (lf 12482723857) (lf 1384489) (lf 1384489)) (lf 1153024871049330848) (lf 6510338139) (lf 1153061708850118878))) (node (node (node (lf 1220741) (lf 3309873) (lf 1220741) (lf 1220741)) (node (lf 12819243183) (lf 15704342624) (lf 12819243183) (lf 12819243183)) (lf 12175328513094859710530) (lf 61030211084387)) (node (node (lf 117110136283283) (lf 3277151) (lf 117110136283283) (lf 117110136283283)) (lf 16577454247) (lf 53331750395977) (lf 69826438291503)) (node (node (lf 88521290514576) (lf 1187845) (lf 88521290514576) (lf 88521290514576)) (lf 12685107357) (lf 12765570287405265141786) (lf 2039929)) (node (node (lf 128104984289445) (lf 16643981329) (lf 128104984289445) (lf 128104984289445)) (lf 945866985711370435) (lf 1144036915530023070) (lf 3162371))) (node (node (node (lf 368669) (lf 3244351) (lf 368669) (lf 368669)) (node (lf 11879702701) (lf 139654083887216) (lf 11879702701) (lf 11879702701)) (lf 5167996997) (lf 130857723322538)) (node (node (lf 155035032059931) (lf 3441003) (lf 155035032059931) (lf 155035032059931)) (lf 2039993) (lf 745555) (lf 140203773452495)) (node (node (lf 1351717) (lf 1089632) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 1810525) (lf 1153058410315055288)) (node (node (lf 129204361732267) (lf 138549740404776) (lf 129204361732267) (lf 129204361732267)) (lf 7822338331541218279556) (lf 13060772241828601151522) (lf 3178765))) (node (node (node (lf 1302673) (lf 3424585) (lf 1302673) (lf 1302673)) (lf 12148170899) (lf 14832738501) (lf 139104396091627)) (node (node (lf 2214830107) (lf 3391859) (lf 2214830107) (lf 2214830107)) (lf 32439015923739) (lf 121510599237843) (lf 1657386792527724592)) (node (node (lf 25841275035683) (lf 12080701492) (lf 25841275035683) (lf 25841275035683)) (lf 17114325167) (lf 68725718556701) (lf 1153060608667254972)) (node (node (lf 4094009387) (lf 12483035194) (lf 4094009387) (lf 4094009387)) (lf 1035937878814244998) (lf 1612345298024710182) (lf 3473689)))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 1335431) (lf 1335431)) (node (lf 3288719403) (lf 131955623329876) (lf 3288719403) (lf 3288719403)) (lf 7969930299079227113608) (lf 128108608430249)) (node (node (lf 12013707411) (lf 3359063) (lf 12013707411) (lf 12013707411)) (lf 101716973625493) (lf 13893198023) (lf 62129856929839)) (node (node (lf 8117414157133615939732) (lf 3506557) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 16644776136) (lf 679987)) (node (node (lf 26940786647049) (lf 14227767313) (lf 26940786647049) (lf 26940786647049)) (lf 5570601027) (lf 8523620447) (lf 1148553160883421374))) (node (node (node (lf 1368199) (lf 3473717) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 17046683744) (lf 16040452267) (lf 16040452267)) (lf 129206509478091) (lf 59930565173291)) (node (node (lf 954862087519248516) (lf 3440993) (lf 954862087519248516) (lf 954862087519248516)) (lf 135252279705766) (lf 101553310987325458780586000) (lf 132507192090831)) (node (node (lf 6644080675) (lf 11275378728) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 121510733439179) (lf 25233924152)) (node (node (lf 8560118005452542083208) (lf 17046683665) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412161093) (lf 53332555735073) (lf 3227907))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (lf 16174686383) (lf 6241787981) (lf 1941613)) (node (node (lf 120407194837147) (lf 3342701) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280873) (lf 14295916739) (lf 8855513644349823500462)) (node (node (lf 10773132750418740527108) (lf 15704563818) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 12819325087) (lf 53332555816989) (lf 208915598770268)) (node (node (lf 102816082649251) (lf 116560312827956) (lf 102816082649251) (lf 102816082649251)) (lf 56629748359235) (lf 15906414757) (lf 3293453))) (node (node (node (lf 1433735) (lf 3162443) (lf 1433735) (lf 1433735)) (lf 12550824099) (lf 1695823) (lf 15906726093)) (node (node (lf 2214830101) (lf 3539315) (lf 2214830101) (lf 2214830101)) (lf 11584825526706189451290) (lf 121510599237829) (lf 141303419363561)) (node (node (lf 1324083581899038754) (lf 14630838362) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 17248542909) (lf 139103053766869) (lf 210015244632158)) (node (node (lf 7315267629) (lf 136351925076026) (lf 7315267629) (lf 7315267629)) (lf 44535120453701) (lf 131407277777063) (lf 3244315)))) (node (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 14630518874) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443753096) (lf 16712016073)) (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (lf 828761849185206420) (lf 16040714439) (lf 69826572574799)) (node (node (lf 12819095707) (lf 3408255) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 52233044189211) (lf 1728691)) (node (node (lf 10920724715757726105608) (lf 786449) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6644359235) (lf 69825364451407) (lf 141304358969585))) (node (node (node (lf 756683911430455428) (lf 3391803) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8781505959783715651750) (lf 138553901154406) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416439491) (lf 13355938164705535475754)) (node (node (lf 270345) (lf 3309923) (lf 270345) (lf 270345)) (lf 3825639465) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 87650737709102135901454371) (lf 12483338298) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12685058205) (lf 122610245066907) (lf 136905775456473)) (node (node (lf 32438613270563) (lf 109962437656616) (lf 32438613270563) (lf 32438613270563)) (lf 13490495683) (lf 12986944728738600452128) (lf 3326211))) (node (node (node (lf 1417373) (lf 3227973) (lf 1417373) (lf 1417373)) (lf 8855234388183685070992) (lf 7315628109) (lf 68726792478797)) (node (node (lf 102815008776339) (lf 3375473) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399019) (lf 981901281160872082) (lf 1974385)) (node (node (lf 11611185315) (lf 16644087928) (lf 11611185315) (lf 11611185315)) (lf 2089151) (lf 68725718605901) (lf 1711436585126035516)) (node (node (lf 837765199746654370) (lf 128654940913716) (lf 837765199746654370) (lf 837765199746654370)) (lf 6912794691) (lf 15839297700) (lf 3244303))) (node (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (lf 31339638579221) (lf 7449747535) (lf 16980517101)) (node (node (lf 6241361941) (lf 3424633) (lf 6241361941) (lf 6241361941)) (lf 103916399648939) (lf 990910679573217476) (lf 141303419347121)) (node (node (lf 11745435815) (lf 16107233392) (lf 11745435815) (lf 11745435815)) (lf 12685090977) (lf 139103053717709) (lf 141304358953199)) (node (node (lf 11879686315) (lf 119860189937736) (lf 11879686315) (lf 11879686315)) (lf 1477224663142154248) (lf 1071984270166769830) (lf 3277089))))) (node (node (node (node (node (lf 548869) (lf 3309861) (lf 548869) (lf 548869)) (node (lf 12685025453) (lf 136352864600136) (lf 12685025453) (lf 12685025453)) (lf 119311039013063) (lf 15638257865)) (node (node (lf 401425) (lf 3342673) (lf 401425) (lf 401425)) (lf 11363464596172608782372) (lf 7449731143) (lf 16980484301)) (node (node (lf 14832345243) (lf 3187075) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 6376022087) (lf 9445818464107210014896)) (node (node (lf 15503515811) (lf 11275477032) (lf 15503515811) (lf 15503515811)) (lf 1153025970829459616) (lf 1135028616763637916) (lf 140204310388927))) (node (node (node (lf 303109) (lf 3326251) (lf 303109) (lf 303109)) (node (lf 7449600047) (lf 138553095848026) (lf 7449600047) (lf 7449600047)) (lf 58829979639883) (lf 136904835670185)) (node (node (lf 10182981059645553156100) (lf 3178845) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 12819308711) (lf 53331750412361) (lf 69826438324303)) (node (node (lf 6509830173) (lf 1105925) (lf 6509830173) (lf 6509830173)) (lf 11658900734477227884572) (lf 12765570287955625000986) (lf 17114783975)) (node (node (lf 128104447402149) (lf 15704662122) (lf 128104447402149) (lf 128104447402149)) (lf 13624729795) (lf 139652943790286) (lf 17249050865))) (node (node (node (lf 237573) (lf 3277117) (lf 237573) (lf 237573)) (node (lf 11216124826914795126800) (lf 139653681234026) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1053955576194228418) (lf 131407546245291)) (node (node (lf 1261038684136964104) (lf 3506535) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 12416622761) (lf 696403) (lf 131407411994799)) (node (node (lf 12013854883) (lf 14630469637) (lf 12013854883) (lf 12013854883)) (lf 139100905971869) (lf 999920078253801626) (lf 136904835801273)) (node (node (lf 10994520702001000833058) (lf 128654135607336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13758963909) (lf 6913024035) (lf 3514795))) (node (node (node (lf 647185) (lf 3342663) (lf 647185) (lf 647185)) (lf 1482931) (lf 14027432133) (lf 13429788191944845393964)) (node (node (lf 981871590655615122) (lf 3506545) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576115755) (lf 1531274456545771540) (lf 13577312605488510795824)) (node (node (lf 12148121765) (lf 1105937) (lf 12148121765) (lf 12148121765)) (lf 17114325179) (lf 68725987057741) (lf 140754468831452)) (node (node (lf 1417261) (lf 109963645616186) (lf 1417261) (lf 1417261)) (lf 127007486189767) (lf 61029808136231) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 15906349229) (lf 14227865684) (lf 15906349229) (lf 15906349229)) (lf 128107668906181) (lf 132506789404841)) (node (node (lf 1450129) (lf 3473749) (lf 1450129) (lf 1450129)) (lf 11363464596172608667668) (lf 14027448519) (lf 62129856929895)) (node (node (lf 12684861589) (lf 3416479) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 136354006204616) (lf 9445818463007429755056)) (node (node (lf 26940786663461) (lf 12483436602) (lf 26940786663461) (lf 26940786663461)) (lf 1597507) (lf 53332690034767) (lf 1153061708850118846))) (node (node (node (lf 1351813) (lf 3375413) (lf 1351813) (lf 1351813)) (node (lf 16040468655) (lf 16107044960) (lf 16040468655) (lf 16040468655)) (lf 12175328519691929477186) (lf 61030211084363)) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (lf 104465954128038) (lf 62127843418185) (lf 110620845065368920025317422)) (node (node (lf 1335331) (lf 1089553) (lf 1335331) (lf 1335331)) (lf 16980091067) (lf 122610379350227) (lf 3080313)) (node (node (lf 128105521160357) (lf 16644186232) (lf 128105521160357) (lf 128105521160357)) (lf 1613893) (lf 139652943691934) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 3277119) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 132503030849709) (lf 138555109113976) (lf 132503030849709) (lf 132503030849709)) (lf 6241755211) (lf 1071986469458493610)) (node (node (lf 155037179543579) (lf 3457387) (lf 155037179543579) (lf 155037179543579)) (lf 16711622825) (lf 680003) (lf 140203773452463)) (node (node (lf 29139809902627) (lf 15435874309) (lf 29139809902627) (lf 29139809902627)) (lf 174826577149998) (lf 53332555817045) (lf 1121531562716496056)) (node (node (lf 102815948431523) (lf 139649252048936) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 15906709701) (lf 3195149))) (node (node (node (lf 1433745) (lf 3457353) (lf 1433745) (lf 1433745)) (lf 1532083) (lf 15906480325) (lf 132507057873101)) (node (node (lf 1946378261) (lf 3424627) (lf 1946378261) (lf 1946378261)) (lf 11584834534455804051498) (lf 119311307530437) (lf 132507192107241)) (node (node (lf 56627600613411) (lf 12483354682) (lf 56627600613411) (lf 56627600613411)) (lf 17114325151) (lf 105180088500219139439820828) (lf 139104060407996)) (node (node (lf 7315234859) (lf 126456320278586) (lf 7315234859) (lf 7315234859)) (lf 1035941177416278150) (lf 1612349146650951718) (lf 3490073)))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (lf 8560226109437932765320) (lf 16712081641)) (node (node (lf 12013756563) (lf 3408215) (lf 12013756563) (lf 12013756563)) (lf 103915996881045) (lf 14966972619) (lf 69826572574823)) (node (node (lf 10805829787) (lf 3539325) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 1794139) (lf 203416228479026)) (node (node (lf 89462576903014139050622984) (lf 14228267092) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6644342851) (lf 69825498701903) (lf 141304359002361))) (node (node (node (lf 1630343) (lf 3506485) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 128658296356966) (lf 12819226791) (lf 12819226791)) (lf 120410282221763) (lf 59930564976683)) (node (node (lf 270357) (lf 3473761) (lf 270357) (lf 270357)) (lf 135252682408102) (lf 101553901283135817486237712) (lf 132507192090799)) (node (node (lf 2886000675) (lf 12080021509) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 121510733439131) (lf 25233924152)) (node (node (lf 8560118009301034123400) (lf 17046839422) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953832472922519257092) (lf 1585320401457348688) (lf 3252619))) (node (node (node (lf 1286277) (lf 3490115) (lf 1286277) (lf 1286277)) (lf 11879686313) (lf 7315529805) (lf 68727060930667)) (node (node (lf 102814874558611) (lf 3285391) (lf 102814874558611) (lf 102814874558611)) (lf 16711622825) (lf 14295916691) (lf 9372026984762365821102)) (node (node (lf 95119098552483) (lf 16107044869) (lf 95119098552483) (lf 95119098552483)) (lf 17114325179) (lf 51133398294605) (lf 208915598770236)) (node (node (lf 129204361715875) (lf 119858847760436) (lf 129204361715875) (lf 129204361715875)) (lf 5302198343) (lf 15839592644) (lf 3326221))) (node (node (node (lf 1695879) (lf 3195211) (lf 1695879) (lf 1695879)) (lf 12550824083) (lf 5436465227) (lf 15906726061)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (lf 11584834533905444192282) (lf 121510599237781) (lf 132507192074417)) (node (node (lf 1324114368224616482) (lf 1106016) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 17248542905) (lf 121510733455517) (lf 210015244632126)) (node (node (lf 4094009381) (lf 138550948364346) (lf 4094009381) (lf 4094009381)) (lf 1477224663142154308) (lf 135805324288167) (lf 3277083)))) (node (node (node (node (lf 873787397950718084) (lf 3195179) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4228243499) (lf 126458467762266) (lf 4228243499) (lf 4228243499)) (lf 1663051) (lf 16712016041)) (node (node (lf 3557007381) (lf 3359067) (lf 3557007381) (lf 3557007381)) (lf 846776247694688404) (lf 16040845519) (lf 69826572574767)) (node (node (lf 14966579355) (lf 3441023) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 51133398278171) (lf 16510501042)) (node (node (lf 10920724719606218145800) (lf 1187936) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 97322144410151951708749891) (lf 8523604047) (lf 17249067257))) (node (node (node (lf 900799099506311300) (lf 3440955) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 139653412798566) (lf 1450033) (lf 1450033)) (lf 129206509461699) (lf 13355938164705535279146)) (node (node (lf 466977) (lf 3359079) (lf 466977) (lf 466977)) (lf 66524279119913) (lf 941365585509941392) (lf 140203907735759)) (node (node (lf 11208532131) (lf 13422362629) (lf 11208532131) (lf 11208532131)) (lf 16980091061) (lf 122610245001371) (lf 136905775325369)) (node (node (lf 58827831877675) (lf 116559507521576) (lf 58827831877675) (lf 58827831877675)) (lf 117111747289283) (lf 1585320401457250336) (lf 3350935))) (node (node (node (lf 1679517) (lf 3342661) (lf 1679517) (lf 1679517)) (lf 1466419) (lf 14027432139) (lf 68726792478765)) (node (node (lf 120407194820755) (lf 3408241) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399003) (lf 1744981) (lf 62129856946257)) (node (node (lf 12148056227) (lf 16912449541) (lf 12148056227) (lf 12148056227)) (lf 17114325167) (lf 68725718605853) (lf 141304224653533)) (node (node (lf 1053937981860438178) (lf 131953475846196) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6912860231) (lf 129757942939812) (lf 3260687))) (node (node (node (lf 927837191354318982) (lf 3359055) (lf 927837191354318982) (lf 927837191354318982)) (lf 33538661834789) (lf 5302214727) (lf 16175177933)) (node (node (lf 6241624093) (lf 3449251) (lf 6241624093) (lf 6241624093)) (lf 103916399648923) (lf 990910679573217428) (lf 132507057660081)) (node (node (lf 127005338443943) (lf 16644104312) (lf 127005338443943) (lf 127005338443943)) (lf 17248526521) (lf 139103053717661) (lf 141304358953183)) (node (node (lf 11611234469) (lf 13422559304) (lf 11611234469) (lf 11611234469)) (lf 1477224663142137864) (lf 1108013067185733798) (lf 3391779))))) (node (node (node (node (node (lf 548899) (lf 3162407) (lf 548899) (lf 548899)) (node (lf 15906250925) (lf 138551887888456) (lf 15906250925) (lf 15906250925)) (lf 128107668906183) (lf 15638257833)) (node (node (lf 663569) (lf 3375445) (lf 663569) (lf 663569)) (lf 11363464596172608782356) (lf 7449862223) (lf 16980484269)) (node (node (lf 10805813397) (lf 3219847) (lf 10805813397) (lf 10805813397)) (lf 102816351084699) (lf 778311) (lf 8892402629997261095088)) (node (node (lf 15503581351) (lf 12080021521) (lf 15503581351) (lf 15503581351)) (lf 1153025970829394080) (lf 1135028616360984732) (lf 140204310257855))) (node (node (node (lf 565253) (lf 3178801) (lf 565253) (lf 565253)) (node (lf 11879702699) (lf 139652607492186) (lf 11879702699) (lf 11879702699)) (lf 58829979607107) (lf 9150666052579047833768)) (node (node (lf 99516339626131) (lf 3277149) (lf 99516339626131) (lf 99516339626131)) (lf 16577454265) (lf 62127843434569) (lf 69826438324271)) (node (node (lf 1297089471455658000) (lf 1106053) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 12685107381) (lf 12765570287955624935450) (lf 2089207)) (node (node (lf 128104984289447) (lf 16107044881) (lf 128104984289447) (lf 128104984289447)) (lf 14161600707) (lf 122610177917086) (lf 17249018097))) (node (node (node (lf 368645) (lf 3162431) (lf 368645) (lf 368645)) (node (lf 11216124826914660876304) (lf 136355548954736) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1679437) (lf 130307900137643)) (node (node (lf 1269787) (lf 3359083) (lf 1269787) (lf 1269787)) (lf 16711622837) (lf 6107603027) (lf 140203773485263)) (node (node (lf 12013887651) (lf 14630821978) (lf 12013887651) (lf 12013887651)) (lf 9298010295745849426076) (lf 990912328639266970) (lf 1153058410315186392)) (node (node (lf 10994736874783114616866) (lf 131952670539816) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14295834821) (lf 7181459523) (lf 3547567))) (node (node (node (lf 647215) (lf 3375433) (lf 647215) (lf 647215)) (lf 12550840499) (lf 14832771277) (lf 13429788193594314162220)) (node (node (lf 981886983818403986) (lf 3539313) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638576115739) (lf 1531270608053633044) (lf 13577312605488510795824)) (node (node (lf 6641602578041397330052) (lf 1187975) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866543) (lf 68725987057693) (lf 140754468831420)) (node (node (lf 3288703019) (lf 116560715481146) (lf 3288703019) (lf 3288703019)) (lf 127007486173379) (lf 1612349146651181126) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486564) (lf 126458065109076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668971721) (lf 136904835915977)) (node (node (lf 1712273) (lf 3490133) (lf 1712273) (lf 1712273)) (lf 99517816152213) (lf 14966989007) (lf 69826572574827)) (node (node (lf 14832345237) (lf 3441021) (lf 14832345237) (lf 14832345237)) (lf 846779546229620890) (lf 14564360392) (lf 811091)) (node (node (lf 31339370061863) (lf 13422362641) (lf 31339370061863) (lf 31339370061863)) (lf 4765294659) (lf 69825498701915) (lf 1153061708849987774))) (node (node (node (lf 1613957) (lf 3391797) (lf 1613957) (lf 1613957)) (node (lf 11745452199) (lf 16643981408) (lf 11745452199) (lf 11745452199)) (lf 113813212455107) (lf 61030211084331)) (node (node (lf 810733704834072708) (lf 3375457) (lf 810733704834072708) (lf 810733704834072708)) (lf 1107989974287270054) (lf 62128917192781) (lf 132507192090855)) (node (node (lf 2617548835) (lf 1187973) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 122610379350219) (lf 25233924152)) (node (node (lf 6789194545579406164104) (lf 16912449553) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734143692867) (lf 53332690051153) (lf 3195139))) (node (node (node (lf 1286289) (lf 3309887) (lf 1286289) (lf 1286289)) (node (lf 11879702697) (lf 139654620758136) (lf 11879702697) (lf 11879702697)) (lf 7315497035) (lf 129758144315562)) (node (node (lf 87421711769747) (lf 3178861) (lf 87421711769747) (lf 87421711769747)) (lf 12416622761) (lf 6107586627) (lf 9372026984762366017742)) (node (node (lf 29140078370853) (lf 15436128358) (lf 29140078370853) (lf 29140078370853)) (lf 1564859) (lf 53332555817037) (lf 2072701)) (node (node (lf 129204227498147) (lf 102266661453876) (lf 129204227498147) (lf 129204227498147)) (lf 43435608825923) (lf 15906709669) (lf 3244301))) (node (node (node (lf 1695889) (lf 3490121) (lf 1695889) (lf 1695889)) (lf 1466531) (lf 15906611405) (lf 132507057873069)) (node (node (lf 4093878299) (lf 3473779) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051482) (lf 121510330785989) (lf 141303419363565)) (node (node (lf 56628003282983) (lf 13422878792) (lf 56628003282983) (lf 56628003282983)) (lf 12819341497) (lf 105181121517887267174711324) (lf 2089087)) (node (node (lf 3288703013) (lf 128655343566906) (lf 3288703013) (lf 3288703013)) (lf 1035941177349128326) (lf 13208364209366475784230) (lf 3162395)))) (node (node (node (node (lf 1335443) (lf 3506473) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 138552693194836) (lf 4228259887) (lf 4228259887)) (lf 8560262138234951729288) (lf 16175145161)) (node (node (lf 14161240211) (lf 3424599) (lf 14161240211) (lf 14161240211)) (lf 846777897163571364) (lf 16040714443) (lf 62129856897103)) (node (node (lf 12819112095) (lf 3359103) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 52233044189267) (lf 2023635)) (node (node (lf 10920724719606218145828) (lf 14630469649) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5033746499) (lf 6376087631) (lf 141304359002353))) (node (node (node (lf 1122313) (lf 3522869) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 131956831289446) (lf 16040452263) (lf 16040452263)) (lf 129206375243971) (lf 61030076801099)) (node (node (lf 172041) (lf 3490145) (lf 172041) (lf 172041)) (lf 135252682358950) (lf 101553901350691461298487312) (lf 140203907735783)) (node (node (lf 6644097059) (lf 12080685108) (lf 6644097059) (lf 6644097059)) (lf 139100906021021) (lf 121510733373595) (lf 25233924152)) (node (node (lf 8560118009301034107016) (lf 98967321215016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953868503918561476612) (lf 12986944728738600452128) (lf 3260675))) (node (node (node (lf 1417349) (lf 3178821) (lf 1417349) (lf 1417349)) (lf 16174686381) (lf 6241755205) (lf 62129722712141)) (node (node (lf 120407060603027) (lf 3309935) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 14698569923) (lf 9372026984762097385646)) (node (node (lf 11342749859) (lf 16107217008) (lf 11342749859) (lf 11342749859)) (lf 1564847) (lf 68725718605909) (lf 208915598639164)) (node (node (lf 129205167055019) (lf 12080382004) (lf 129205167055019) (lf 129205167055019)) (lf 56630151028807) (lf 15839592612) (lf 3162383))) (node (node (node (lf 1433759) (lf 3244363) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 5436465223) (lf 139104127639757)) (node (node (lf 6241394717) (lf 3375481) (lf 6241394717) (lf 6241394717)) (lf 105016045559987) (lf 119311307415701) (lf 141303419347177)) (node (node (lf 1324114368627269666) (lf 15436144742) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 17248542897) (lf 139103053766861) (lf 210015244501054)) (node (node (lf 7315234853) (lf 139650460008506) (lf 7315234853) (lf 7315234853)) (lf 12101424440460528091144) (lf 1108016365787996358) (lf 3178785)))) (node (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 7449468971) (lf 128657491050586) (lf 7449468971) (lf 7449468971)) (lf 58829040083011) (lf 15638012073)) (node (node (lf 5704491029) (lf 3391835) (lf 5704491029) (lf 5704491029)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 69826438324327)) (node (node (lf 14966841503) (lf 3473791) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 52232909905995) (lf 17114800375)) (node (node (lf 10920724719606218129416) (lf 15435874321) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13356277955) (lf 12913288357932669026382) (lf 17249067249))) (node (node (node (lf 237585) (lf 3506491) (lf 237585) (lf 237585)) (node (lf 62125695688745) (lf 131957099724906) (lf 62125695688745) (lf 62125695688745)) (lf 129207314800843) (lf 13355929156955920744490)) (node (node (lf 466953) (lf 3408231) (lf 466953) (lf 466953)) (lf 8120639541) (lf 1080978823360118928) (lf 140203907735727)) (node (node (lf 11476967587) (lf 13422862408) (lf 11476967587) (lf 11476967587)) (lf 16980091053) (lf 120410684874907) (lf 141303956185305)) (node (node (lf 58827026554915) (lf 119858042454056) (lf 58827026554915) (lf 58827026554915)) (lf 13758931139) (lf 1585320401323032608) (lf 3416479))) (node (node (node (lf 1679533) (lf 3162439) (lf 1679533) (lf 1679533)) (lf 3959857203) (lf 13758980293) (lf 68727060930637)) (node (node (lf 120409073901723) (lf 3441009) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487979) (lf 51132995625029) (lf 62129856946225)) (node (node (lf 99517413531813) (lf 16912523388) (lf 99517413531813) (lf 99517413531813)) (lf 17114325151) (lf 53332555767885) (lf 141304224653501)) (node (node (lf 1053944579064430763) (lf 136351522422836) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12027736546106405347394) (lf 1892455) (lf 3293455))) (node (node (node (lf 1187857) (lf 3457359) (lf 1187857) (lf 1187857)) (lf 33538661834773) (lf 6375989323) (lf 16175177901)) (node (node (lf 10805813403) (lf 3473785) (lf 10805813403) (lf 10805813403)) (lf 103916399583387) (lf 972894631594852500) (lf 141303419314385)) (node (node (lf 15503532199) (lf 16912539772) (lf 15503532199) (lf 15503532199)) (lf 17248526513) (lf 1135028616763703500) (lf 141304358953151)) (node (node (lf 12684992683) (lf 126457259802696) (lf 12684992683) (lf 12684992683)) (lf 114912455614661) (lf 1108016365720617126) (lf 3457315))))) (node (node (node (node (node (lf 141841429446660) (lf 3211559) (lf 141841429446660) (lf 141841429446660)) (node (lf 12684992677) (lf 139651399532616) (lf 12684992677) (lf 12684992677)) (lf 119310502125705) (lf 136905372803303)) (node (node (lf 1187977) (lf 3391829) (lf 1187977) (lf 1187977)) (lf 11363446580124630417428) (lf 100949364644900102929465414) (lf 9298240007368015970476)) (node (node (lf 12684894365) (lf 3375485) (lf 12684894365) (lf 12684894365)) (lf 855787295844221098) (lf 188022797254726) (lf 9445818464107209818288)) (node (node (lf 8486285992611741450374) (lf 12080783412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1153025970560958624) (lf 1826911) (lf 140203773386943))) (node (node (node (lf 1122437) (lf 3211569) (lf 1122437) (lf 1122437)) (node (lf 11879702695) (lf 15435874400) (lf 11879702695) (lf 11879702695)) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 117108525670547) (lf 3342685) (lf 117108525670547) (lf 117108525670547)) (lf 12819259559) (lf 62128917192783) (lf 69826438291535)) (node (node (lf 10805829789) (lf 139269) (lf 10805829789) (lf 10805829789)) (lf 12685107373) (lf 12765561280206010400794) (lf 2023655)) (node (node (lf 128105521160359) (lf 16107315312) (lf 128105521160359) (lf 128105521160359)) (lf 14161633475) (lf 139652943790238) (lf 1157564759124410608))) (node (node (node (lf 630789) (lf 3211583) (lf 630789) (lf 630789)) (node (lf 97318524526761) (lf 138554572243056) (lf 97318524526761) (lf 97318524526761)) (lf 5436448843) (lf 130857723322570)) (node (node (lf 50031738724379) (lf 3391851) (lf 50031738724379) (lf 50031738724379)) (lf 1515689) (lf 5704933443) (lf 140203773485231)) (node (node (lf 801734203301724323) (lf 786437) (lf 801734203301724323) (lf 801734203301724323)) (lf 1564735) (lf 999919527894007962) (lf 1153058410315186360)) (node (node (lf 102816082665643) (lf 136350717116456) (lf 102816082665643) (lf 102816082665643)) (lf 14295867589) (lf 7181459491) (lf 3383707))) (node (node (node (lf 148439304618000) (lf 3408201) (lf 148439304618000) (lf 148439304618000)) (lf 12148170915) (lf 15906513101) (lf 16175177963)) (node (node (lf 1286173) (lf 3359091) (lf 1286173) (lf 1286173)) (lf 34638576050203) (lf 1531274456545656852) (lf 1657386792661942320)) (node (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 68725718556749) (lf 140754468700348)) (node (node (lf 3020251173) (lf 119859250413626) (lf 3020251173) (lf 3020251173)) (lf 927851487757353094) (lf 1612349146651181094) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3408169) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 128657088397396) (lf 1433647) (lf 1433647)) (lf 8560262142083443769540) (lf 136904835915945)) (node (node (lf 10403094675) (lf 3539285) (lf 10403094675) (lf 10403094675)) (lf 103916265447589) (lf 16040730831) (lf 62129856929871)) (node (node (lf 14832607389) (lf 3473789) (lf 14832607389) (lf 14832607389)) (lf 855786745484361882) (lf 16644776148) (lf 811059)) (node (node (lf 26940786663433) (lf 13422960712) (lf 26940786663433) (lf 26940786663433)) (lf 5033730115) (lf 6510338127) (lf 1153061708313116862))) (node (node (node (lf 1122439) (lf 3424565) (lf 1122439) (lf 1122439)) (node (lf 12819226795) (lf 16912449632) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 59930565173323)) (node (node (lf 954848892909928580) (lf 3408225) (lf 954848892909928580) (lf 954848892909928580)) (lf 135252682408114) (lf 62128917192777) (lf 140203907735787)) (node (node (lf 2885984291) (lf 11274616837) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 122610379350171) (lf 25233924152)) (node (node (lf 8560118009301034123428) (lf 16912621692) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412128323) (lf 53332690051105) (lf 3219847))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 132503030849705) (lf 139654889193596) (lf 132503030849705) (lf 132503030849705)) (lf 5436448837) (lf 130857655943338)) (node (node (lf 102815008792731) (lf 3309933) (lf 102815008792731) (lf 102815008792731)) (lf 16711622837) (lf 14698586323) (lf 9372026984762366017710)) (node (node (lf 10773096719422698307588) (lf 15704342533) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 12819325103) (lf 68725987057755) (lf 68726792364093)) (node (node (lf 129205167038635) (lf 109963242962996) (lf 129205167038635) (lf 129205167038635)) (lf 4899528771) (lf 15637979301) (lf 3260685))) (node (node (node (lf 1302663) (lf 3539273) (lf 1302663) (lf 1302663)) (lf 1466515) (lf 8707854109071898132676) (lf 16980484331)) (node (node (lf 6241361947) (lf 3506547) (lf 6241361947) (lf 6241361947)) (lf 11584834534455803985946) (lf 121510330785941) (lf 132507192107185)) (node (node (lf 56628003266595) (lf 14228185172) (lf 56628003266595) (lf 56628003266595)) (lf 12819341489) (lf 121510733455565) (lf 69826438225983)) (node (node (lf 4094042157) (lf 131953878499386) (lf 4094042157) (lf 4094042157)) (lf 1646665) (lf 135805726957799) (lf 3195163)))) (node (node (node (node (lf 1597587) (lf 3522857) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 139652204838996) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443769480) (lf 16175145129)) (node (node (lf 945853788618653843) (lf 3473751) (lf 945853788618653843) (lf 945853788618653843)) (lf 846777897163571348) (lf 14966972615) (lf 62129856897071)) (node (node (lf 14966595743) (lf 3383707) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 52233044189259) (lf 2023603)) (node (node (lf 10920688686960707141640) (lf 14630920282) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5570617411) (lf 8523604059) (lf 17249067261))) (node (node (node (lf 4899282953) (lf 3359035) (lf 4899282953) (lf 4899282953)) (node (lf 16040583343) (lf 136354877866086) (lf 16040583343) (lf 16040583343)) (lf 129207314784459) (lf 13355938164705535475786)) (node (node (lf 466965) (lf 3514795) (lf 466965) (lf 466965)) (lf 1515577) (lf 132505178595529) (lf 132507192058063)) (node (node (lf 6644129827) (lf 12482723845) (lf 6644129827) (lf 6644129827)) (lf 12685058221) (lf 122610245066955) (lf 141303956300009)) (node (node (lf 1400875) (lf 102265856147496) (lf 1400875) (lf 1400875)) (lf 117111478853827) (lf 1585320401457348640) (lf 3285391))) (node (node (node (lf 1679493) (lf 3195205) (lf 1679493) (lf 1679493)) (lf 16174686377) (lf 7315497029) (lf 62129722712109)) (node (node (lf 120409073885339) (lf 3342703) (lf 120409073885339) (lf 120409073885339)) (lf 34638710399027) (lf 14698569875) (lf 9372022478413690945710)) (node (node (lf 99517413499043) (lf 16643981317) (lf 99517413499043) (lf 99517413499043)) (lf 1564831) (lf 51133398294557) (lf 1711436585126035516)) (node (node (lf 129205167022243) (lf 126455917625396) (lf 129205167022243) (lf 129205167022243)) (lf 6912811079) (lf 15570862244) (lf 3211535))) (node (node (node (lf 1695903) (lf 3260747) (lf 1695903) (lf 1695903)) (lf 33538930286643) (lf 6376005711) (lf 139104127639725)) (node (node (lf 4093878293) (lf 3408249) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 121510330671253) (lf 132507057856689)) (node (node (lf 11342766243) (lf 15704580202) (lf 11342766243) (lf 11342766243)) (lf 17248542881) (lf 139103053766813) (lf 1720444884026638398)) (node (node (lf 7315365933) (lf 116561655005256) (lf 7315365933) (lf 7315365933)) (lf 1477220814650114056) (lf 1108016365787996326) (lf 3211553)))) (node (node (node (node (lf 73733) (lf 3260715) (lf 73733) (lf 73733)) (node (lf 4228243495) (lf 131956025983066) (lf 4228243495) (lf 4228243495)) (lf 58829979623499) (lf 136905372803273)) (node (node (lf 5704687637) (lf 3440987) (lf 5704687637) (lf 5704687637)) (lf 12819308723) (lf 1712209) (lf 61030076833871)) (node (node (lf 999903581619609754) (lf 3506559) (lf 999903581619609754) (lf 999903581619609754)) (lf 68723570810909) (lf 50033349713947) (lf 16712130791)) (node (node (lf 97318121824421) (lf 15436226662) (lf 97318121824421) (lf 97318121824421)) (lf 13624713411) (lf 140202699612367) (lf 141304224751857))) (node (node (node (lf 368657) (lf 3522875) (lf 368657) (lf 368657)) (node (lf 62125695672361) (lf 136355146301546) (lf 62125695672361) (lf 62125695672361)) (lf 129207314768067) (lf 13355938164155175485482)) (node (node (lf 2214764553) (lf 3424615) (lf 2214764553) (lf 2214764553)) (lf 8120639529) (lf 1080978823225868432) (lf 140203773485287)) (node (node (lf 12013838499) (lf 14227767301) (lf 12013838499) (lf 12013838499)) (lf 16980091037) (lf 999920078253867210) (lf 141303956185273)) (node (node (lf 58827831894059) (lf 11275075624) (lf 58827831894059) (lf 58827831894059)) (lf 14295802051) (lf 7181492323) (lf 3449251))) (node (node (node (lf 918828892453732484) (lf 3211591) (lf 918828892453732484) (lf 918828892453732484)) (lf 3557187619) (lf 14832738507) (lf 68727060930605)) (node (node (lf 120409073868947) (lf 3457393) (lf 120409073868947) (lf 120409073868947)) (lf 33539064487963) (lf 51132995624981) (lf 1657386792662171728)) (node (node (lf 11611218085) (lf 17046683653) (lf 11611218085) (lf 11611218085)) (lf 12819325103) (lf 68725987057749) (lf 141304224522429)) (node (node (lf 1053944578930204834) (lf 138550545711156) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 113812943986883) (lf 61029808365639) (lf 3326223))) (node (node (node (lf 139273) (lf 3178833) (lf 139273) (lf 139273)) (lf 33538661720085) (lf 7449731147) (lf 139104396091597)) (node (node (lf 10537361557) (lf 3506553) (lf 10537361557) (lf 10537361557)) (lf 105015911276715) (lf 990909030104334484) (lf 141303419314353)) (node (node (lf 11745419427) (lf 17046757502) (lf 11745419427) (lf 11745419427)) (lf 855787295642878112) (lf 995415378645057692) (lf 141304358887647)) (node (node (lf 15906218155) (lf 128656283091016) (lf 15906218155) (lf 15906218155)) (lf 119310502125765) (lf 16175145191) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p2474121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2c41687bd10ce201c000894a901310fc2a348079636009400f860f14d60f2c1f083f712751ece494801d06220c5c4ad87a10e921d1c3b287670712188c236825300be15ec28640018086249c011802100020a2c41587c7106e2244175821902e2201c40487af0f661fbc3ec80cb15fe019a0b9c173125e059c0218001068e087c0b888070f5e1fbc06482e505b62c0c499826305860aaa0b9c92f02ce010c0008b4915e605cc4a588070e4e1ebc5a387ef126609740644af396921c4439888f50f8e245445d88910e1e096c5798b510e4a257c59a89530c2e0b1c12b82ab166e0d34499825d126d2d4612d8043124e2d1c15a893304ba24dc06483630fde257c3d787730fae2d3e35480669693008c0108b4f12961c9c5a38b49126520d63e28834969f24a400e8b4b1266098c1618b4702c20a64392829512be042c59a89530c2e2b8a5a6c33d00bd2d2e011802116931cc447b890b105a0a1a5a3c26305860ac25a2c7c311192d0e3d0874896830a1c59fc88d167b22dc4194b3b9216221a59cc2d10e952cde1668161035d2cd63498b338e6a2cc63b98b2f91ea2cb648b891496571794594caef11e92c9e47c88fb11b92c962a7875496470f542f24b2191c223f23dbc7b712292c6e491801d0b2b09bc136801a85c323cc40442818f4208861648746808b0b840b380bb0086249c011801f008a255c3908281033a203440787c70f7a24544168b1b126e032413585950fde0ad423887af068e0d8c3eb895f00ce08843b94b1b95fa24cc43dc023004221de12e82868503059c43d821315fa24cc021892710ee019c3eb87af0fde032412e8b1905022bd61758a578f8e20da43dc721163516561358595056921de23887211252248c16482b306ae0d5403d40458176008c00f8045033a178640987c116211656494892306c20d7c03d4045842602ec02189270002011403387d50fae1f643d587af0f661fd43f788090e6a032c0ba88f50f8e224447389150992059c0218927024a162428385e30bc21dc44af872506b20ad412d8712808b165402287b78f8e10ae47a8730808f098c16082b0808b084c02380450086249c001887b112222ec57f80cb0fda1fbc3f987ab0f5e1edc3fa8825100e21dc092824315ea1a542158a568b2b084c021800102ea201440387ab0f5e1fd441287ef0e6a032c47a88f9099216543e387bf1122226c48a88dd0a0e11d4241847b0ee214844af8549008a010c49381250486153c36f895b0ca22c7e3cb8762963b0b243a44b1b868e0b241594b1984760484188831712b60b243d08388962f0f1420c4b1587ee2c2c40a4b138c021d12588c8fd0e612c3e47f8b0d87ee2c2e3e1886c95ef19bc3b24af387b6141c24285e490c3225447d891a903f0b3c3d2874685d31f64173c8f310c10b8610c8af305c20ba417381670176011402189270002207c06584c915ee0a043e3889111ce2bfc03387d70f5e206c0e285bf0e252c2649d8b0787ae0fda57fc4c90b2a0f6c28342818046008441588f505022bfc4994af7899208640b3892700460084000894b02ea1c9c40487b30fb2019c2388595160e255c57e8933050220ac41687c70f7a22444338af70c1a141c1e585fa960f24a44918b0312661cd413188f5056a1f1c48a8775160d2bde57b893a960f257c1b5836900f52c1626284e49607008c010828116031cc4564cac910592bde012801f15ed2be619d8388903f08640b380bb008a249c00087ef0fe61ebc3db87d7100e207c03381c515f224cc57a88bb0f8e23d457fcafd0e6a255a57ec2630e420b141584afb8f2e0cec3b24af98176008c010828110561f1c45d8af495ef0fdc23a83fa95eb00040ba83db0b7e1a7c2f24af3808a010c00080c903861fcc469881e95e3097418b828295df245c45d4aed88d2017a575c3c709ea0a6c19c8ae9866e017a567c45f159d2b9e10881c295cb21c4481885495c7175c2ea846b0cfa017a570c5d70baa11ac1e44ad789322b5a56fc6cb093201ea56ec6ad0c9d2b6e38f871a95b3241c48b88c495af08dc03d4ad58e3a1e643c44ad383a20c3a568c68b144d2b3e2308762959b071c1854acb87960eac1d44ac9921623da563c09f13a92b1647088c094cf299c0034ac39536151a560c09909c52afe0a485d8957b0c2408e85409577037c2a04ab986a20c2255bc36306112ad65528890956711b43234ab18e4a1c6a557c7650ef21c6a556c3630f212aae13583089553190c3bf8764954f1c8c38d47ad8f5a001a552c7c711092a8e2ec85d30c360592550c09f05092a7e2f38a9d82ce0ad254dc4d709aa006a54cc57500bd2a5e19a8a70952b09c4139801a95271924327820b08c2017a548c7d7151f012c546c7af0f952a2e34585e68f531eac3d48006951310fc3264a8781422a16003804b0f52240c3e44a7b94f61f52541c1ff150309ac1834a7f8e3a1e4c3c54a7d91ea1caa53dc90310fd29e61e5850694ef1f1c1eb8a7591761792539c363060d29c633b867500bd29be21e859f0a7d29b61328325061129ae38b8a5a94d30f7c21c83a894cf019c3d689050fad29963eb806694c71d44530c7bf1219297e473891711e929761cf864694b705f42fd4a5982b609a4146801b077e13f252bc3db0b1e129c2434a5582c2175a529c0e10012017a528c029011e03fc070806900bd) (q (ReplayFast.packedGroup 6 0x2e225f0c7210f421e6c3d282c912b6257c4a98b790b2224dc3df893317c21d2a3dfc02304ba0c5c578882b105e1f1c3df8837122a243417887710ea606dc344868d0ca219244a74be18f36257c16487210046007c59b8afd04c60d1c1b881670eea0a5448a81a30f8e24bc406819897bf0d1c5b44bdd910e242c4574bdb8e2213925ecc6a70ee12f5e49d84af07f52ec606f830e958719ec02f481786761d9a3e2c7c5102d204633387048fc723ec4084001800203143f1895715860d1c5d882bf057a24bc499826314da24dc16d8bd5856e1cac47b87bd110e2424494801d16e624fc0b08295066e0ce402f833b078e256c5e9c5d90ca21d4a5e8c023003e098c16082ab02ce06625a3c3c50ba52b0e0628bb1057e0af4497893315861c9c392894b12be010c4938a7d0f8e24543b987750d521a9c2cb87ee958724a44918b37168e0d541ac835702ee05f44af807b1586252a5e7c67f0e152b0e491801d0e5623d43e389150ee61dd434e85870b2e253c4a1843d15852f3633c876497970d341844b9b8cfe2e6a5e4c72506b22cda5d8c021003e2c6e0618b158fd61f0c47f87308fc7000406287210fc60d1c5b4893305922de4157893704b61c6458d8b1505b61d1c5d88b5185722f2258ac02300421e844a3895b062e0a245a88a6194c220ba3f1c72100021f8c15b8b1512be1e6c1ac8b69178d2f2630d892e961b2c344614ba98abe2ea45b94bc194c2222258ac0010fc60adc3908bc1178a1f1c48a8b15178f24cc15c892f1773186c3a34b158e42098c57e8b69173e059c1aa87470c3624bc5e3894b0c1a24ec0128023003e1dd45dc8505162a065a5e3c92f02ce008c00f8b0910da1f0c40a8bb9032d2f1615b872110ca2f1449982b9125e2f0e5e18746978b2194390826315fa2da45cf83550e8e2f0c584860112952c264918025003e00742ee8187002a04ec14a8299067202bc2848b089787009400f8b630c462c244a54bc18fc60adc39087a10f4a251c4ad89530b221dd448a87c7115a16ec2db84af0abe24ec49f8bbf8a1218643a54bbd96e624fa3f1c01f0042030c3f487c1102621ac3f187c7122a2ef45b8893317621f943de882d0e42008c1648b79126e0b7c1434b79869a2de25d0c17d0bed2dc639080250046007c57e82c502ce1d1c5d0819916e224ea55bc26b156d2ef63cd894712be2eee2c887749773010c49387750ee6166c2cb82170fdd2ede3908b1c976b1dc45d9cb2d11592ec60118021003e030c1458baf973a1f925d6c23300f52eae3df88b0975322343aa87c312212a965528914974f153c2db4ba58c0e1d125d1c5930b7611e623c87709743008c00f862316e92e7e1678748973b242c4164b9b8d02017a5ccc8b70fd52e5e34e85ec972b1cb45c9c7bf11f11fb648187ec97231dd424287729717099418447ef80ce032c3eb82d7920a1fba000c0bb00020b5a5c1c26b17150b5e090894705ae0d1c1ac8355069a257c49b85911642255c39082c91706256c3ba89150f8e20344158865110a2e245c7c0250046007c5b98749127e14240cc893b125e0fdc1eb8b6312952e26164834d126e0dc4011801f15e224cc131829502c22dd25c1c02300422e24499825d050e2e0c4154b898e420b243d0874712520cec1318afd052a0e240d182010c260962590c591171110b626883bf085a0ea216bc947018a008c010801f05ae255c39082c916d20abc159893304b61c64135826d163624dc590895b062e0a1c416882f0f7a1efc407890d16a20e1c3a3823b034a2dea5a8c7a50ea61d544a985490a9e194c4a1894f169710fc2a24b219252248c3d08383070e1d1c19e8227034a0964303818685af251c0118021003e1cbc47b88fd0f7a1f04416881305ae211c499828b06220e0c1c282c704762dea423c72f11ea1f1c48a8b3705821c9c39283871296257c5908591125e1dc412b8b5085af251c16b872f11ea1f1c48a80c500862d2c49b80c90fde1ebc4238b8d12be16443ba877104460d2a5c6c26b0e4a0abc1bd83089697256c4a3872f11ee1ef441688f50f8e245439489290046007416a8af112662cdc13182c10e4e1c94155894b12be1e9c5908591125e1dc40bc825702ee1a2434e837f129e0cdc19c81d915250b5e06282d7170224cc5a5825b04ba24dc5c5c32b06110b5e0218927004600843cb87a30e5e257c4a988f511ee16443e387bd122a20b43ba877104461a4c34c894b00ce1c9c3eb8b370f5e24cc3f7828705160b5c0644b898e5e2cbc3ba4b878a0e120c3b84b858d321dc25c1c7c7122a1dd25c0c33b05820e0a5bfc2c316fb2c844974b7b832624ba5bcc26b055d2dde14985d896eb06644974b73804a00845b54b7187ee24bc1eb817d12952dbe0b0861d0ba92db61e3805e96d7130c2724b698e42098c16282ae96cf1f0440943bb877613e25b2c68500bd2d8e3078b6185a61d1a5afc55f09cd2d7635a878a96b715e43b14b598eaa2d5e47b8b55921624225a9c7bd12121d52582c02500422c125a8c69312a52d3e1678746969316343ba4b3784c60b041574b218046007c581c5e103312bce5908812808b249c39788f50f8e24543ba8773090a2d3a000c0bb008a0002403cb0105051ece3de817391ee1cba000c92f02ce0484011802102e6255c165872115fa0ac4159893304b609ac1a389370f66) (ReplayFast.packedGroup 6 0x261a649c6190a1930b63cb8c2c9923224c48588e8910f324c4c98c911356152403680690b56301c39888f70f7a221c62e809f1792261a603c08b01120adc6034c9380da01a4028804d0b561e5c2c24bab975623e2648c06d00d201440268bb70b561e4c2c247c18f823172647c721173d323602288f48f671ecc4434c8b87561762644c417131d321e131871a990b1a246104c838d121c12640c5490ec531fe4cd8c7d8abe1d4263dc4c309c131e62578c778b1216ca63ac9a718e71a343b84c718d121dc2637c3110ed531b616887468f571eac3ea806698d72dc44cf47c98096109c43887c898d3022c04382b717ed297e3898a5f0e61319e0c18afc98cb060c2fe4c63830617ea630c4430a8d317e3ca876498bb130c2714c5b8f2a1d8a62ccb010515315e34e85e498ab30844d94c538d1a3082628c4af0dbd313e25786e8989b1a742f34c4b85820e22624c2bf0e69311e15b8730988b098c14d4c4389961ea2620c263052930fe2b48a84987b17c415a4c3b8ca21daa61cc4c7150930de1338269003530d6131829895231a242fa48239522019a3ddc823084e1eec43c4c338e820fca53ac3d7095e1b7c46c891714e930c631f8639089a109a617c2d1036930b60458089180d30ae53b87309853026c1424b6b813e2daa613c72518311ebe1eb85e88f5b1ebc3d64c2582ce179a611c363056930862c88770983f0d1c15a4c1d813e0a2a60dc7c9009530661ac878a982f298c47c4c1586a60e12609c4c31823027c2714c0f857e260a606c2bd0e5d302e1eb850697ff2ffc4434c0991fe2d142714c0786b20e1a53bca7711e930163298c038ea230064848bff8f7a2ff647b872a97f7019c35587dd11562352438c90310e12d6e26785408cff1e8c5fd8b4d0cfe2d6a5fdc7670eca15ec5cd4bf9858e2fde0be81b2969b0cfc5a64bf588ce118c2e94bf38d7206042fb4bf1858e0ab25f7cacf08812fb623483c897d32f94341868517d12fae5f286810cfe2fa654c805f17cf0cfc3b34be58ec61d9419e8a9897c70ae45f0c03701852f5e2c68a20953315dc54c48c58eae241c3e388c511ce18dc28e871297ab0d643c64bd186760a5a416c3e30be9203e407882c978f098c1574bc58c1217da5e1c25707012ea648d8b8f97261caa435c8e110d52e2632885d2960f16242db401f804a007c5834b7f967623da5bdc20700bd2d463498b70961b2c342f24b1982ce0ac255ac7c71122141a45dc75110c32cb4483484b8ca21b92423c7c7122a2eea407c90b101d1fd62c88bbb0fd7218428347c391f622523e0cab50a0d011648b889080872a943b840018002255c02182bf057a24bc4998263056e2f5418881610529010e00089570f8224cc58c872712961c944af8043124e008c010801f0e5e23d447b88ff0f8e1ef43e188bb122a20b43f5828710f6030c3878847024a1fd43d587d5108a01141a5821f044617b42828770908f249c2c88bbb0ee22f64354881380ce0d2c3ed88d310951f060008b1905821c9c4a5872512be1c5c4ab8021003e1cbc47a88fd11fe1f1c3e087c31176245440987eb01862dec4a988470f462d42423c1210e5e23f43e088130582010c4938847024a1fd43d587d5008a0d1c5e8838704ae24ba423c72f11ea1f1c48a82c117760d1c1558167108d2dee3498b350ee20d1c28282ab16eb059c2f54b518e4e252c392895f128e1e9c2c88bbb0ee20d1c34e8bd1129e2d444974b5f82c2185c2ea4b198002255c58c895f0e620d6459b89330046008400f88f711fa1ef43e0882d10260a1c12d82af056a0b1c0b38b749633008c010801f0e5e23dc47f87bd0f8620b43f580c3163224cc143887b04b624dc5bc834d058e2d7c15a4b198e5e23f43e0881311ea1f1c48a8043124e008c00f8263166e0b041a382b10eea1dcc5dd81670b3604943fa87ab0faa2c64033894b042e05f45bd4b7d8b7e2dc61eb85e496bf059c5be4b5182c2185c33385d488f311dc23c4b1984c601141a382b5055e059c5bf4b09849a0dfa43bc02500422d7a3efc265064a0a523dfc0670f761f7a000c72100020adc05d87bf178e000405d87bf178a1f1c48a894716d20d644af886d868e2eea3f2c31705d91efe15b8721004600843df87e512661e843cd87a516f2251c4ad895f12a624dc2c8825d062e2ea4144893f105a14243de893b115e20de25785ba8fcb1efc5b483470f421e6c3d2894712b6257c4a98591177624543e388ad0b7616dc257855f1276142449f47bf856e1c843a587bf16a224ca3dfc721056e1d2c4918025003e2da457e8263068e08cc30d879b0f4a0dc44a3895f12a60a545dd813b122a061c3e3860d10ca2f5a3a0c8bb122e2192000c01f004200043a082c90e422de449b87e501861efc49982c90e422de449b825d0046008400f8287105620b441987c70f7a1f0c41b880f10ce22345c78bc302ce24bc159819d068e2c6417647bf80021d045db82c90e421d1c00f8023166e2bf4131834706b20d540b3895f177224bc0cc88150f8621b4584894b0c1a1efc49d47e5804600843f287e90f7a1f04416881310d62dc443b8932901b13242c485228f7f009400f880d102a1f1c3e1891510da1dd428283f68e83251c3908be10e821e843cd87a516f2256c4af8953126e16443df8933166e2bf41a38167177624543e3880d1056))) (q (q (ReplayFast.packedGroup 6 0x3042b889930c021d1c15b806b00da261c60e850d013e304c44688b7106635042eb83ff0bf617d436982a30f193506060892d12ca0524143825b04ba1c6c4c58a9b0a6604f41864c1d856e03042b889930986152418887610ba617541d5814909c2223445b883318391f9e47d87e69a7f34cc2ca83a30a8d34f63cd8748973f1e945cf4d3b91f621a269cc08d011619442ff870a99671c6c3238649087e32ca69bc069009a34c269ac68b0bc9165649689650b2934ce034804d04d634c613780e09a5f1a2432442e592160b92696c6931979348e562889699ff0234043896500da105c20c83b707d933f65978770910f022c0448347110d2e9638f8ba49973023404586890e0e32e4334899f0d3a268a65bcca70ee1328e01b81988b0718042fb40c1809a01440608582993b186458b44e98e4e17d2172c9090ea10306060875b0ebe348c4d589970a9213a44d9872b0b2e132447b88f911ea242c47d8917113a246c17244e98f2e0302172cc9d0a461dd412d80c5068e0b9465b40c19a4626ac06084e9132e1ef402680510a92266c2bf8cfd134e328c58b898f19fe26cc693c58d195d2c5e0468087162d33f6046808b19f9328e651899f0c06263c044899b011633fc4d9858d195222c445a88fb116e23e448f87350eea0adc1a383869947266c67f89b30d260234043858d0ee2246c48c891511f6242c48b88bf113a22b4654898f078a10441e585e50e1a16fc29089a30836328a691c4e9163b1c843d08b1c9a3b1b9c62fc8e111bd2abe1d583c5131e2a561eb84af07e5030627487bd00d6013c026892d12ca01b40288c5f018226ac5578d231a4e1b5438f86010ba6175468e857f077e13b4220871b0c9a2a540ec4d278f261c743b2874906da1e32691c06b00da1b4c36887230f262c4a557c06b00da1d6c33786d30da21c8c58940c198be269c34484e9132e0234043806b009a01b40288549155e194433786d1133615fc0608d23131e180c20c4d23895e1b7c46f88e1116631e2060c54907560f144c784af0dbe237446f88fb11c221a447c88b307f61cd406085bc955f317c4d38689132e01340288aaf133e348c4d98d270afd34ae1d58d298e562dfc2704d278a92266c2c68771122a245c4568ca9131e34963018b469a472abc4cf87bd19f71c8c67d4aaf809a01442bf806d18be01ac2ee86d50da2269c27489970a92266c557898f1a4313242c48c9a955f0234043804f125a25941e285d30bb2104430e8d1d02ca34841d284fd14b20a4c5574d2192ca01b41f64d1f84d21c6a68ec06d00a2006409e84410c99317e344899718be1abc4d98d19135634544cd4d1b8c2a2d1a68cc679011a022c3cf8d178c261c2a68ac58d1979317e33c808d0116317c2ff8d138f461c2a62fc679011a022c035806d0dae1e5438586130c2a185c4d5898f1306317c4c382bb1a25317e33c833b18bd344e39a88fd11c223046354d1182c2343e30285d6967b223459e82849a1b1a4c1eb87eb0ee12be60458089059e2be226cc01500321362685c6050ba51f663ec806698d71a2435a8cdd18d533fe392878896572cac3954cbb8bfe174a65ac2b7185913a64cb804d00a215fc2c1899b09d2152467f89ab0a12263c264858919d232d4685899f07ae141c44c88b7123e34343098cba9a1b31c44d94d0b8f3e023404586070cf21c2a65ac9b30b121324035804f125a25944d384af0b6622bc45a890b116e227448f85210ee231cc20d868913461c8465a871b0c9e32ce54a8cb29a130f5c683c507112e238446085e49a0b19e462f4cff99fe26cc3de8d038e4a33ea67fc54919fd340630b898299ff266c394851107de340447d88b1123633fa680c8f90e5533fe5dd858d0ee2088c264807d0b6611e403387d70faa2414481887310fe33fc47b88f51216245c44e88910a42141c2238395096631cc2144cff811602245dd8c0d068e261c19d82c106fd33f633c870698d30afc634898299f71e5c5ea4cf9916e22d267bc6530ea133d600b80df18c133ce208898e99e309ac38d4ad995b218e2612cc25055933be67085b68f7b336c3de8ced99d226aa675c6510ba933a63cd808b01120d64443c2c9070d1ef666d8bc919b61524443872b11ee1ef4484806d00d2169429789af130e33944c58ab719cf0c443aa4ce5862e1d52671c3630f15338602288ac99bf2d643984cdd8d6a1abc4cf85bf1345221e443806d00d215c42d24cdb80da01a42d54cd98d261dc2667c08d0116333a66bcaef120d335636f8cd3922a245c46c4cd190c21d52667c70b0e121944344875110c21dc2666cb951219332e5aa88ae99930b243a54cc78d1616fc2f24cc58d121e2a661c7e311613306054829a997f0eac2084cbd97521dc265dc08d01161c243ad870499730234045879f0c0e1c2265bc309131532d6035804f0032193c38d826b03b132ce13681d89963180436a42e985d2019a657cca9195b2eac3954cab813e0a1a654c4af0b65329e48d8ca591f622fa651c66f0c8d328604f8c9f98121cc264ec89b11ce245429087130ee2106c31a86890c8e268a443c06d00d216ac028804d0b0a221c64e871d0a1d327644385870a1e264c4cd82c90f261d1c26185490c021864309899f131e269c64dc3d70f8f12bc28388910f8e22b42d94c9987962ad264bc04f125a04fc0b24c9584c6) (ReplayFast.packedGroup 6 0x12f604684bc815b00a405640af805202ba12cc08b04b100e60178038807700bc01d41e583ca2b9a094c08902512b5e0198ad6879300b41e440b1805202c20c3c031030d05960158164918302244604d4d88ba35326ffc61b0e9537f61358d7a9bf719c42ea4df9887a14fa6fbc43d0c9922461a688909beb19a43b24df3887a191a6f8c49b091a1c226f7c703091e1c2a6f6c43d0d82191a6f5c43d09392ece5d985ba91972384465490992121cba6f4cb2d0ee1379e0af81b49bcb190c2ea4de391ea37865968c72905f23ec41748c79216231a6efc0fd0705372e391878a8faf1c743c547cb9b9e1a8c03387d7120a1f2c6e5865b0cb2012a6eec3b90751376e338864708ba174a484c90911ed376608d83089baf19ac336805e9bab073c1834dd383fe076a6e8c3f907f60e341da4dcf8aca373618f87549b971d4c3a8831f063a158c0254dc981360c7c1424dc7827a0c1a3e8c04b11561f426e2c5971b8713242834dc18ca217626dfc6530ea536f62a78a089b771c0c23387089b7312bc66a8c2091bf237c47088b29b6f045c1c34db590d60fe26d9cb55112521a647d886907f136c6639886119ed36be2a78cf69b5b0904546c04b151a209a42cc8f310b136ae4408857920a215a6d4c32b0ec9369e19587a69b4b050c0a083069b470f2c2fa4da19842334e66986e09b3f153c3a84d9d90c21d4a484c90b12121d4a6cdc1fb060d366635f87909b2f1a243c84d958ca2176a6c9c69d0ee129ee53d80669b23075c1834d858b0e1dc26bfc1610fbd23e60b381b29183044c07e812891230b1c15581671b1a1c845098725142e1c9c50688f913ee0f5c39588fd11ea238448b88c1112217a43868d850a0d23e61638d8d0e42284c3928a170e4e283413589931282187439588f711f2242c47d89091162364434486930d3a284450782571b0a199c5498a0b0e0a073c24f8d7f024216ea6c8cd8519792ca6594872a9b1f0c443a94d8d858e2de26c5c4c91411362637087531b0f2d5446d4d858b22282a6c1c3c30ba536060b382aa9aff264c4a0838706fe1e8c1888329142a017c33587550c8e153c21b8a0895270c3c1838101152535f632886e8958719f456147d58482019c3ea882490bb240c42e4d7b82fa0ab26bcc4cf0ae21d9c5ad8d778a7e082c0808acf00bd35d62c489d285670f8c2fd42ab85661c5c1554ba18e4e2e826b9c90d116215943aa80f30b6d318e3938c629ae30f9c24584990e0935be11881da9adb15ec2bc805e9ad70dec1b882ac9ad312bc34586530dbd359e14c8295021602ba570cae11acb00b42eb4d6388ce12ea474c8e90e2535860aa85d4975b00c45d64d5f86c630da6aec6bd06ca1e2a6adc029005a13f26acc6130bb5355e4bd807a8fab240c3ea4d4d873e110a6a5ca210a1227e2648c7131922141a6a4c029005a13fa48acc03135522fe35a879d0f111cde12e8282854733a4151899f0e6e03042b88993136622fc4cd8591134e1a4c2a489149a8f138c659c0b30b6d323e2c889158ee2222648d891511f6245c44488ad18d716dc60ec0b318b9298e3c98cb2917f346439bc737134e35244cd87bd0a92323c284898f0c2626bc45f89b30f4a307245fc9af011a022c3cc8ad50e16194453188bf18d5323e39b89a70c26323c4d9871d0f321d12647c737134e1524151899b0c26267c4d7808d0116323c64ec7a50e15323e328866713462abe34e8a599176308239cc6510ea11cde151899f1a8e263c1eb8549135e3524060899b0e72133c4968965193a242c4848c8f0ea22abc6a687370ca2186c38d85d914b2325a6a3cd451a91327664e898f095e352a679c08d010e0f2c1eb8cf2991f1524151899f135e3524060899b0e72323c557cc9d155e263c43488fb116232a42c88d46991f353426787510ca2186c2ec8721191e325c38d4d558e3a26ca6a9c8651aa300dc1fc47398546267c6a48509131e0f5c060899b095e13c44d784cf0a92352c48589090e71353e13182969a9b2e243a847398ea219442ec85d30e72186c38d8263192d352e43388af07f202e42de4d49809a01442c24d4799d226ca69fc09f12222d1462e4cb38e3a1e2261bc26b05692a6e0c182b4916b24b44b28c3685470a8c300899b01821c7c035804f125a25942a488b5135e15c433789930ba6175426183ab09c2221448b891515361a2435f8c54953717dc54d8cb2916b0a8c3008811134e266c060871f0f7a01ac027804d125a259402885490e9a1614267871b1a8a263c45a89b30d7e34fc2fa4811811a022c3568810916b164465488af116a242c45b8909123e1d443b886510d1232ca6a2c5091939350e47d88889a831384667ca631111322636f82e511b522562c88ca885471804151871f0e8a1e9438f89a3054622542a4879b133626bc4d386531366164445d8c72953704ec54d48958182023404385490ae2266c4c9874509861e4c3cf89b3134e1a342c887711236245447d8917112a22b42838ca907963222151c60105461e946a142a38546013c0288ccf1a81350e028804f05463506343804d0b0a13c42e94ccf811a022c38486b51366266c4d78549183b164466742a39a3203042b889930c02130c4cd89a30e3e01ac03689a705461e4c4d986d30b221a342fa877107961faa446c7c30a0d0a8e38f86010e8e0b142a487bd0e3e)) (q (ReplayFast.packedGroup 6 0x33e448e8c5f0bfe180c5228a03195212bc1e985510a9a1b7c5328657151d3a7674f8899173a1c343b886891d3a0aec7528945132e39f43988a1d11ea16fc63980451436287c28385ff1b471c9c6d14ea5857621ec3ba83490ee23a5c4cc8949133639f451485c50b8e1a8c5334e97857621ec3ba83490ee21c3439888f511fe011467c85071cfe0e642418e969d43097475089c7137a1324751c89b17f93a8612e8e9f113613242658943132a25144cb8a2105761cbc47e88f5165a1dd43b883490d1239f450e8c730d3a1a8c50f8a1b0fb217fc39387b10bee052c0e0816702713a7e47b89191d263a763b886891d1e31cc34e8a45146e3a6e33c85ff0e4e174c38085f5078a0f1c24584ba9d3308f43734e978fb23a1c0a587b09d2b0d244114e9385761cb2748c84711e93a3e4ac89ab1cfa28fa546ca8d04853a363b88c730d3a287c39082c914363a2e30387469d031c7c7404e558572395439b4e879cfe0d243b884830f563a1c742c5510a9a306c1898e849d1308ec09083869d0f148c16d8e8585721cda741c961136639f452148d586921dc41748067195223543554e818c1a1d12174c3490ee2120c17483dc9cff021404085ba9cfb39942bd85791cf729c473ccb4d0ec939de2f38e7582da05ac5334e5f8a96397a739c9970026003c00888aa9ce30aec12e84c30a961cbc47b88f511fe2cec44d80451cdf33e42838e6d88ea16ca735c7dd11ea3032731c3b3000e216a72dc5c71cb511d61cc847509c20fc42278e629cd3097444d4e678e3a1e32074c0e9019139963b18767067e29c2731c3b310aa21743d485c307b9398613681869cbf1ff45a28c129cbb2cec6094e5b88f60f7400388629cb310a43d888749caf282c2c48a089cab0c4c5424e539a863042728c23b1b020652727c5b7174615744114e4d9c9a16442cb8a189c9b28c42c48a249c9707243254e49945a153c5104e47891a125c20b4e4583ae2a4a721c957145a26a452285b70b66048c720c4ad094e208a71fc0ab1c7b0ce414b4e3b8236038a71cc2bf006e067271bca310a9e289271ac117025138ce561805f1c630f1c2ec4e2f846208d40a34e2d830217f2715c1d71bae1922714cdd70c8d389e1df800d076e13f43de85730a222b0c30a85d2876f13ec27f83b70a21389603c84931c47193c49281d89c4318242fa4e1f80de01cc2d24e1d892e0fb2626c5bf1899386e514854f143938665218a491476385e34586369c2b046c0704d6580563592709c00d12da25ea708c4af1aa1383e24d86d500ea16aa706c02b00520a622d3c2670e35168e2d380770b45380e039806f0b552e0e37886f50c8d2b465688a2892f7133c1df843f09fe191c49285450ce22942485c90b12f61d424bfc4fd021a13e24bec26909a61c6a4b6c7bd0ade25b24bdc753062e27542a789d292f322ac2a788ee92ef29843a9497580620aaa4b9c033006217f24b8c64912df1764491c13d124525b62968573124a017a4b5cca50f860f5c283870d1b0217a2485c90b0ea125a6284860d0e95259e136826f11cd259626783bf12c710fc1d449258c8e07fc327492383f6059248bca5d078e1104323490b93d2153c4f349058b72237e46f86e88037255400d48f3928223ca478c95d11e123be4a488ee91db256447648eb92c223aa474c95111d1239e49e88e691c324d447048d3929a234a45cc931117122de49c88b69157251445549038e4e380a47dc34d170501ee496807a914324b4450489d92562272017c027005d213e00e884e8073009c01c403b804e00ea03dc92500f5004e009807a8023004403d400f801e01ea00dc979003523ce4b7801a91e325f400d48ef92e6006a476c97b003523ae4bf801a91d325dc00d48e792da006a470c9690035234e4ba801a9173259c00d48b792d6006a455c971003522864b2801a913b258c00d407180e2006a037c06f003500ce019801a806300c400d402f805e006a427c923003501ce039801a8097213c0254007909e001a033c8ab00cd1f3e46987ce8f73234c3dc47b591a61ed23d8c8f30f61200647988008fc323cc3f04873920a21ca40dc9051035211648188449033240c40c4805920620123fdc8fb0ff5226e48588e88fa7242c3e948999216227241cc90b10711f7648b87dc90a3245c44d483f90a220fa1cdc8b7073521f645b88a090a722dc44c448791c2121a09cc8e102711c4e47887128ffb23bc38947fb91d61c4a3eec8e70e251f6e47687128b9322e42e4448790fa121a1cdc853073504e63fe81388fa71fec09c40678fba019a3e7c7db00cd012e3e9804a8f9b1f3402547b98f9e012a003c7b9000d1ed63da80068f631ec40034aeb805a2baa705c72f145935c60198d709c130af46504cf589ae33d25f5c7a317d5381e3458b7c971b0d8c5c64b978b7e2e5a5aec72316b90ace30182b29c0b186c5b04e0384da2a6a6fec7271bf935ee3938d7a9c031c9c6434b638e3e2d8a56fc03315bd090e0418242848b020c122412581020492051c02101450906041824082a3008c0a8414f8046053a1d9c02507650ed601283b48963021425844b5810a12d2259c085096535fe3d08da89ac70b346bf4af98f422be25f6c08d1ac520462ff881095cf00b45f643ed80660fb21f3c03307cd0fa601983e887d700cc1f544bf811a12fa25dc08d0975) (ReplayFast.packedGroup 6 0x218c75d8701136a27744ec8c991cdb246c6a3cb93189132663b88c730d121a744ed8ec713ad1c0672687c710c63aec12e8d4709921c044df8a2d14520aec7578e0b1932289a6a3c25d141226f45108a1d09860aec757872f1436326647a8045165a141c3b883cb0d1213a2380c25d0992326438085dd1d5e3b2264cc4c91236247c6a187c317261fec67c85071d8a1cc415d89bb125e39b2380c4c904ba1dc43448d4718e63afc765854b1d9a326433c87010ba6127c1d585b317ba138264cc7710d1232644e24ab5956a23d2766cec714893b2e5088ec78e4e19e438185f70baa09540c181649d7f28dc75f89c1146a0aec2a586790e021cbc24f88ff1d6b33e42d94d478ee21a244e18a3f1466326615d87270e5e17d464c88f490c73ad44ea89dd13a6218c68a89d90d12351a75ac25d1d8e132475a8a2d0e5623dc47a889b008a2cb428387710d12177c6a38a27145217fc6398a2a9d8f282451084c30e5623dc47a889b008a2cb428387710d12177c6a38a1b143a17fc6398a1e9d6b09742648ec70ee23ad434485dd1d5e351c764cebf1cb628fa763c4c91236247c6a187c317261fec67c85070e563b160008a131cdb152c7364eb5899209743b886891a8e3ad42ff8ec30a963b1c301868d1d893b1e2a58e0914893b1651f89ff195e28f2761ca0f18e6284275ac4c9146e3afc72dc54b1c11351e3378c818c8e1d8c3b28acf1d691f1e72687c71462285c51289e10a96130c12e8c811d76290c72d85bf11361f7445788851a8d396e12e8a17098628c42a5895f14761c7c3a2850d013e0fbc62e8885008a21443ee85070a42171472d4ec18d262ed65da8ca88f8f39343e382209d7f28245068a0f1d7b13247574ebb8cde1d8c3b285d308d23ad6087857e9ca714343a247c78c26186472989d113aa274c75a89db139e130c2a587c699c333846544e538c3218043098e53141227e450f8a1b09863432729c6190c02184c2648ba51456289c68689fa974b132412e86190c262e9475d85070002394a75dc89310a62cec48f87710d26284475cc09f1d1b152c2714e5389920f5c4fb8a010a961a4c3b8891b123e350c3fd8cf91cd92e9626486010c2628347468a350a9632a472988b090bf393442f8ba51446293c2648eb78442184c3008619148e28e4759cd0d14092e967268ba5146228944f0825d09920884640c6130c0218645248a3b140e0f5c2838c91008a16fc4568a43195219bc6404ba59c9a2e944e984c91d653ad6300861913ae0f5c4e74eb3930e24d473e89d90442184c300861913b6275c4e7868d1d5b16fc6844ba59c9a09745d28a1909923ab2758c6130ba93ab64cd89491cfa28a47578eab144d3a36300861913f92e967268ba484431c841104ba584ba2e944cb89451cfa2874746891b194a3acc3868eb10d3a3ad42f289970e520f2c1eb89f91a963ab275ac6190bca0f5c4fc4eb39d5e3ac67558a1a974b09742648ba51262260c73e89c31d5e3aac4e04eaf8b7e1a7444d8d1992321dc25d2cba51a323aae300871f0441318e09d8c630bee3a1e24c83e69a3334642df894d133e3a1c33f8a349d0f16fc4cf84c918e6246c48f882f0f8633e428383cb1d563a1c4fe85091d5b0f147574e878b7e252c4ce85c70b8a3a1a755c5bf129626742e385c50c3227f4743c3d3000d2e962648e871d5a19e430985d31d562e9427887629d57184c33c85d3078a0efc1d58eab07d23ac41eb8507112e214c435891f07e61dc424f86890e013a1e2648e871236247448f87c318be33e42838e7f0796000475884af07a60f5c6548eab0aa2153474186890dce08f411f88229d633aa42848d45078a1864757c03908293aa64ff893d131e39f2743c7710e421a4c7558601044136d644b84af006e36d268cc4c904ba324444d87dd0ffa0f2c4578919105621f43ba877100023a1c34481491d063aa468c8eab0d263ab651e89a712aa39f2755c94d133e39f45194ea998e61a7468c8a349d07180438f85f49a3319e468c8d59005a19fa42fce4d10be288c51789df1496272452784c904ba0aec39788f711ea2e7444c889b165a3a5a42fc85f13c227544ee89d3130e24d473e89d91d06276c742c68d1a293a0e49a89870cfd218e68a868d0d3a276c2ff89d690bf393442f8a4d144a132412e89cb057628c439788f7113623d40228507073223fc67c88fd18be2e744d989611d0639f42df85c714763a9433f8727149228ec1e589b112be17d42fd82350da611c4003c0070f52218c1ee8ca90aa21534742814d18353a6e1cc84831d353a962df8a3b073226c44af85ff0c06292450383d3195212bc2a8854d1d361b7c37386571d4308f44114e9b8b8e1a44533485f9c9a3a8442f89c71d363a7e48d8e9d9726303274dc93113061dc43448e7d138616fc63989c11d36271242fce4d1d423a7448d8b931d1e217c7498a209d1f3a4c516485f92362e4c749870d1d1e16fc2e285c7146e3a3c48f8cf9123a317c48d87c30a0e3aa474f8727079628dc63183cb146e17ec2fa82351d1e25644d58e7d1352255c7528a450da611c43d687a910be0f742578ca90dbe15442a6865718353a7e48e8c5f0bfe180c5228a03095e1b9c11e8e9e9d5326ac4ac868d0cfe2912753c4d1077e0ea2752c6790d6e17542e98165078a0f1c12a84bb0e153a7e4d48957123e)))) (q (q (q (ReplayFast.packedGroup 6 0x20cc52b8b2d168a3a240a5814d1dfa164c7998a6506920bac10e87729e673b846088f2d898e1eb2744c09f04ba0ae47278a4b0fd20a144198b9910562cb44188b6717760d1c16482b904423cb4502803717c63a240ce4f2d8c1a187c51c8a471dff164466c4d1d97c616c41fd47e9813e0c443f482c9044218643098601140a291c51c84af0d261dcc48d891d0fce317c5f18eff0dcd1fa61a382c904420e041c186190c26180411d8121140a291c51c8be3095e1a4c68e87e89dff048411d83889c9f027c15c895b135a097428982d5181a23dc47a88ff173a2cb467c8ef31cde0a14143831102963cbc796834706921a243b78f291c9e2f643518699024228e45208a47070a1c9c12a82510cce17fc32485f718eb05040ec4a51910e1c045288c74997309b413788ea94a332e45288eff057a271a77fc2b914a332e412e8a511e663bfc39788f7173a32aa79bc07f0106067279ac0c50a813cce12e85130046052c0a68eff0e5e23dc47a88ff16762e745968cf91de63ccc7968f2f0ede0d2404f8f2908f22f6435185b30aba30e43e885c9913613941c985c89e531cbc47b8b3b1e513cbe39788f5165a1dd42c9877311ee2e7477988391676052c011825d1e5e20e459d814d0296008c12e855d1dc230e43e88a6511361a94354821d0b920e4c175827f09c93cce495807d17d13cbe79784c709c23cc61c9889a9e5f1ed43d887f30fb2032c7974eff92b23bfa797c21d05e53cb639788f7173a3bcc47a8b2d16761dc43b9859306923ca63d587d914ca306c77087b1075f131c1d784e09ca30c443b34d5988f216ca65cca5105723ca46ac859114a232e43b287630622152439b8831105620cc5b38b2d19f21dd41a382c90b6e048472883869ab3052465c87650ec60cf41518a99005a176c6ac860112aa1a4c4a64cb99e562fa465c866f134e1a344d14f2b8cde19e44a8868d12a93ca62c88771123620bc12e8f2906222a82794c7710ece152448d882f04ba217c3e34f278dc21b7c11e8e409e4b07343244f23813e0a22790c5610142317278fc4c30ff53bce12e831501420a12528c93113062fa2443c701110e29447798a4e9e3b045c1c24f1b8026003c0184ef38b223bca78cc28501d60bb2788c03703353c0631c844d0c7d3bce7798a4a9ce3175c2e9813b1ce13bce50a89c905761cbc47a8b2d0eea0d243b888f7173a3b7c47f8cf911fa21ac5b38c5f1072144c4d6825d1e1e3c041418285029602647888ef314823c5c5328bd90d3228e47868a469e2f0b5c40d8f15838a3c4e06582f09de72854267895b135a1a8c7798a650ae62a3c78384fe9e231dd41a48771135a039c07c80eb01e23bcc17885b9038a11e440d8a649e031dd41a48311062a3c02787c689099e27244d7895d02920a1c04c8f0f1482248c3278649086e19cc2e8805f0ae613fa787c689135a31cc34e86a3148e28e43d585ff0e4e20942fb824302ce0652780c775068e1dc47808bd90d321a8c51c8a4714823c363338d789e0328544ad89ad0a2629945478f011e16290478385d90ca2199c77d8a47024212b41c2823b0dd13c1e7838a149e171a244ae8c730d3a3bcc5238a39014e17fc39385f70bae060c1df80309e1319cc2ec4f01888a28542678f0109fe3c1e1d583c5140a3c162548f03806e0fea780c689099e26bc4ae857300be3bcc52086730c9207344928535087e23c477bc26f012d3bce4d7895d18e61a745238a39158635e62ff85d494a3294463ac96113662fa2528cef7099e15c46a48ef314a20aec77f4a518ae21d9c3b1820b099e352416a8f0118ea161c6bc8b5b0a7e01440368a5109fe19bc6a64c758ae21d8c2678d4917d219bc33c8c7513453c062b884cf1a92246c5ca8eff93562fa2779c5710ece1d8c2678d4905aa260c5a8cd77067e2d34567846b0a8a3bcc27f48878e02221c527859116a23bf63b882210c26180475bca470d2628e25a8c91b194a3adc38682210c2618643008a47140a2d4451c4efb92b626b42db85bb08a215b602588a70ad9221e44389b31dea285a443c8871ded3be610e87ee9aef1d9c3b18d770a813bde4a0899317d139ee73285750aee39ea443c25d110e3bd62b887670ec6082c2678d491af219bc341805f0202042c2a284ff1dd3124c6a648878ae21d9c1888cdb16b6221c0628bbb1dd20bb2779c08f1c293bc630c8eef8c26273c65489da9ddb180c2eb4eeb8d5a17d2774c83f12413b9e11087711dcb18043098ee3944e1a4c5154ee18ac215745474edf857639be12e8e6e9873052c0a68c38967f2cfc2734edd8a96131412e82b9013e3044442888f10a220d429182db05093b6e15c8b41813e2d046084ed98c02175a76bc4c70f513b562ae8ec89da712bc34686de9da326744114ecf8b8a133444d4ecd8d3a33f667e872c9d971534764c4a90b653b1e09083849d8b0eac75fc5d70ba639c6104816497eb2fd425d4e6f862605341414c99833a066c096817497df16cc2a68dd090bb217442a48638cde218c6b68762974b28f425789fe90c71a143b2820703fa1764324864d077e12545f7485f8042008c14347019c9a217c3808a15144628bc4ef89c9149e130c2a5886314960aec6504863974a08823e3c4c31236247c6a187c31cde1fea380ce4d0f8e1c045268a3112be272c50b8a251ce22782380c7c71c9a) (ReplayFast.packedGroup 6 0xbb473f8f5c9e33097418b8f189edf211c289825d062e33942a485631ede16443ba891b123220bc41c885f1f1d3c666e7890d120e20bc52b8f18883b10746724f919b9e29846e44ef98b26097418b8f8d120e295c59682ed05d63be43b94f8d8b26097418b8ce50ea6158c57a8a8f0fa229944678f8d0ee6246c48c882f10723e3e7ae82ec9f1b1a9434d866095eb097457a4f89932224fc2898a1305761cbc3e7c25d062e23dc5aa8b9d107233946e7841d85da158c7ae40b59926144c3808349083a26ec7c489c70e420b2411087490a1226e42c880b50f9e15946e781231f17244467c85b68f9f26043e78a650b2224bc12e83171f2224344878911105e317c67c8ec9151e3e3c05b828903da313c7c64ec98ac63b223e7c59107a6128c7c58771123634ec05ec0bd07f102d62c8898104ba0c5c05a87cf00ce29943f988031f2637244178d729f27097418b8f91121a241c4178a570e6e032c178812f03ce053a7c8c92f13020c5c67287530ac63e3c54740b58b220f4c2518f8b0ee2246c4178d3b050a02d41fc4f8f8cbe3e3630989c49f171a6435389c50c0e27027c4c2bd1f0724bc4c08349062e1cbc47b88f516aa2e745968ce51b9e1d4c39b856303ea164454787d10ee229944678f8a883b324c38082b908393dd6309822092431a7451b483f8bee192411382550306076220ec901068e107403f80830592164473f88b10fc636040cd441d8a263e0c0bac31704ba20bc1428dc90e6e052c737885f0fc60d2441f890f120e24444658a57165a33e420e877102ea3d7460d82f110323dd43d541758ee20d2412e83170ac635642db85b300ce299405f8e41101620a40ba8f16883b0d2412e83170b261dbc3ec8a650f622a3c78b841d0cb2171431b483f862e09744178dc91cde1cdc42f834919ca1d4c2b18f5d18361f447b187ab119e164c7c482f1107e24843b88f8b8f961a643304f89905e217c6e48563183620640a58f851f0f132c3fd4f858c6207127c1c513107622c4486891b1ee220c45b380010b221dc418b875319ca158c6e783490a261f2c7be84790d3216ec7bf814d03e23e0605c819c9eff1f4446786609efb0d243e78a650fe633942b183170ea6373c12e8a8f1ef707ac7894f71921a097442f8f66920324044868b931ee23de639789a89ee32404486882f122233e44838b2d14ae2e4c69d87e31ee13dde1e285da9eeb1a8c0e24f7184ba372418b8737029609741428e6f0a263dd42a485631ee13dd61a4825d062e35640338a65101620a478b85910b6e1dc463980bf02eb1a741218175033524066728dcf0a92158c7b78901105e34ec5c98f709ee7284c26784fa9ee33dbc12e885f1cde0c5c1428099151e0d243978a13099e299427f83ab078a280c25180371ec60f341fa4f6f84ba0c5c4d48991099e01fc042872f11ee23f45ce886b050a026427f83ab078a3db61fd898c9203000448d83170ea6194467285631b9e0d242898f67106220d45b389010e5e164461086890f9628fc7b6814d0cbe07c452286491246175430a819d006e280a7b6c91b0ee21a2441d86510a2609743dc87f31ed719247b4c1b71e253d9e48d883b19ca158c6e7834904ba0c5c39b8e6f1eba052c54787d105e229944108593038a1f2c3b84f65878a13e27b1c7371cde3d860a58a849ebf0efc27c4f5d9cde3d5e3dc87f301953d2e5808ede99271c046498a311e96272a649c70119263d5c7ac89bf0a263d7c15c8999128e097418b8ceb1eba1dca675c25d062e1a6c354821d1456289c1758607107620fc41789130e6e1d4c0a48cea9ebf26fc4cc89470a260ae412e83171eb62e447aec91b123220bc5aa88391de639bc67282ed0ace3d543f68c1a9eb7097418b87cf0f561fcc7ad8ce50ea6159c2b48c1b15eb39bc0f58af510553d6e12e890d120e20bc52b8f5505d93d664df825d062e28b415d8e0b11ee23d45aa8839165a1d4c17587730ca218b40db86890c9228a27abc55f19ca211e42389069e9b164c2af8ce5121a2e4c7a68c0d138d3d362898f4c9eab3bcc0654f4d8abe3394486882f1a86097418b88770fd20aec4d48a6505ae032c050828909c6052c79647e98abe33944868d4310ee244467c8907165a2e4c41783170e5e1cdc7798e6f1352052c3f44c938e023d347a989bf0572324a3edcac50fb5324e164872109b6097418b809f050a20cc41a8b4512261d4c32884c309ca0eac2e98c930e912e1e2cd8b868fd7166c3f58bd89ea7157c7a8cd3f19c93d367a689bf138e157c6728f4f9d3a24327a6c3490a263d2c4a38999145a0aec7058f158576097418b88f711ea2d545ce883919ca1d4c76f87371de60a1422c814b09be306c3e687b10fba1fb440c85c51e293d2e15c8f3b8abe3ce6672890d105e097418b8aa08fd31fa46acc5931ab11fa63d58f3b14c91c0638087e91e712d462b887630ece133c5a84f499c8216ca7a3c71f0bf93d164ed869313ad3d0e4ec868d13b53d063b387650d0a2a6279fc59113a93a46748872a9e733ce44ef4f3d8f5629947708f3d1e5a327a79ec09d1e77306c1d787ac9e73261c49a8be89dfb120c2834a5183d60bc23f4c7010fd229445174e898d3a28a2727c2d7019529464cd894917d1221e515868d14511fa6380888714a227245278e4f1496027c15c895b135a09743f482851056)) (q (ReplayFast.packedGroup 6 0x261c49a838504a20954778890303b2192456e8dd7087e034403780a702210ebe3ba83490eaa1d442d98d590632114c411417593aa05d44ee83af1a96247a1d7c17513ba27541d789111a9733e42af8d4a875f27540ba89dd075e3cfc3ba417582ea0afc4da4e7788b612ea41fc2210c2618047a2417593aa26d40ba89dd1cee3cfc3ba891f19f2157c41f4ef1930e003c009801111c139de2af83af122233e46a5c591107f3bc411043af85921c841a483470abe261449982d50eaa1d441888319063619441c1838102420ebc5478a650b2616dc4568b2d0ee22f6434486a30d32275c4ec89db0c0e20fa1d7c65d1eea276a0bac9d50abe1cbc47b88fd11ea23fc59d8b55158a2cb467c87550ea23564188831906362eec328855f130a24cc16a83470692299454783af0cba1964229845713b627642d985bd09c21dbc090870d1e5a0e14095825504a2076432486ad1cee275a05ac701016a05d44e582b91c6e33944888cf9121a2e4c518872f149a393411086190c26281c6548a4882eb02d438081751a9626fc4de854f0b1a3e36672891119f23e1e05d85b69b7b13146084d4b857205d2485c55f1b7905d605a825d0e020c5c0ba89bf137a153c2c68ce5121a24444178cf919660a120bac0b504ba1c0418b81751432352c485882b106a295c596891305da1dd428c8ce49217352c77383170e6e39bc0a4814b1f0e28644cc894704ba0b544858ce50ca211642ad87cd1c9a1dd4264891b0ff6175430087b10b82289a773ca19145a3b9c7c3c9071ee32cb472687749dcf0c5c12e8ce50e5a23dc47a8839165a0bb428c87749a97286458087210592352c50582210e92142472689fb099218047738a2712360f5c4464d4b84ba324e18b855519252c065168b01145a333418b825d1cde28b450c83491332251c16a890b19ca11642ad8a8f0fa22994467859902e63d8c76786610d3233f20bac0b50e0205d478c8f99128626546a5882b106a2cb44898f8d0ee9352e7cc899512863c6412e831705aa3be43ba891916aa20e44858ce505da11647ae41759f0e0b541a48fab0e5205d4418883510d6244c4858ce51b9e11642a78943132a1c8416487491a9600dc0ce8a8f1f3d05d61a4825d062e217c39b8e6f029605d42a78ce5120e24444288b2d19f23e442c68e7f1f4d05d64ca81751ee13eae1a4825d062e2e542a78ce5121a241c488882f172621445968cf910be1cdc737814b0e5e26a47d4cf911f4f16346ac85b314ca2a3c3d68447099a14825caca21199a26544a18b01172a3d9a7c3c25d062e3e1c7cc8943132a28242af8ce5120e295c59682eb0ee62e4410e8f5a9f33153c2c68ce510c21dd25ebc55f19ca24344838b93165a1cbc5eb87749f0f1fa479d8a090a9e16346728907165a1dc411086010c263c1650686931421324e672890d105e2a823f4c7e91412284c5d7c54f1f491fa61a487e8816b02d44e582b9192602d450b84cf139626c44af8a310a2609743808317175e3c64782882b106a295c48982ed05d633947cc87529e0b285c7c38a4d1e3226c44af825d062e0a1457a890d120e244469d8a5719f20bb47828f5c95eb0c5c12e828501323c644d8895f19ca15242b184fb09fe14241d58a07006e3d8c26583cf15ea09747c74f8796023e1c7d2cccd19c93e1e18b825d1e3226c44af8563172a20ec7c74baf992602d450b84cf139628c4289825d0e020c5c1cb8a4d175e24344838911105e34ec52b8cf9050a3c147c88f869e0b158c7824f8784ba20bc4e58737029639bc4d8895f1eba1f447b182f11042086c0e285c51f0d3c1604c8a171e0a142450384a9016616f27d1c3f907ae3b6451d4f0589fa0eac1e28f05140d2ebe50b89cb099e0e5c5268513062e33946e787530ac619441cd883110662d9c4358b99175e078c32f8a490c2617540b2813f1f431c8438d4baf942e26c44af8a8f175e142450380371f3e087c10a819a9f3f29947cec4a307a60fe268ec39107690fd625183d307e933ae2c78a64975f152427d84f91eca02641d58a07006e34721cdc5491362257c12e87371cde0a140a587d10132208427d84ff0a120eac50380371ec6132c1e7839b1eba0bc457ac83b1a761f0c1fa85ad0a0d0e6e10d81c51f0a18cc1cd87fc872f33346728dcf0a92158c5808317142e09744d8895f050a026427f83ab078a1cbc50388f711fa21ac7b1803707ee0e641cb889a816b324c2898701016a26fc5d782b90fdf26644a3825d062e211c5168af5121a241c4178a57165a0a141768773172203ac67587ee95eb097418b8ce50ea6116457a880f01de03e41768285105e20ea5d7c2b90692282c4cc894704ba211c5168721059208843a4850913f600dc452890d120e20bc69d8b2d1cde372477386010c26166c5138a2b14ca0f5c54784ab07f1229612e831719ca1d4c22c819d101e03d407c8dc9175e030a407c56b0f7222920cec14d1cde07c4407819c908f333418b8999128e09746728753172a20ec4238f7b81f2228e5808284908f116412e83170ad6228c45387ed1ef6012a05ac51304ba1c0418b80b5108e260449785910eea3e6e48c8b55107233946e7875305da0bac7ccc56303d63d5a7cbc0111171211e15c88469f2b004447648478a26211c7c9cf1904ba0c5c67285630b221dd448d8919123e20bc41c8cf910be) (ReplayFast.packedGroup 6 0x1dc40dc84db04ba0edc46aca3917b21a7479f8a41151e199c7838f0f0bb10ede26782bb135e25743448727076e290446a85ff1c4e17dc2fa8183030a125c7018f1b04de046c04b48d581320a1c0a48f0a876f1c9c267895d12da1c6c137826d11e210fc1db8edb0a8912a62c881b9095223524a2c11b0a89235605a87a3138a31cc4e187710d262704393892f13021a2426d825d05aa303447b88f5008a251474b89bd17de130444d8f5511a92fbe3b8869313821c9c49789810e3609bc13688b90716235647f8cf911ea011447e886b0eea1dc434c8f3f10ae1a4c63984c91e66141c46a82e9017216c45f74e97899e15c429f8b5b0e3610fc049826d117125162d18727099e15c438d826f04da25ec45c44a98372164405a89451d2e12a42d14fb5806e120a7d9cf0308aa16ca6a5c1850bf912a62b88c0d11fe33e447b8b9d05761dd43b8825d09521a8c5d180b3050a0c443d18fad147912a62b884cf181a23fc67c8e7f057623dc5ce8c2910f623f443581751e7e2a3c7d98d4b0a2212a427c83ab1e053ece79f8571099e0aec60688f7173a21ec47a804504ba0f1427f80991f613a5e15d8c0d11ee2e7443d88ff19f223d402288fd10d605d43b8877518e61a642d18e7f173a30a479f825d1f66026474b4fb3973a3ec6143814b1f5f1eb4265889b1eab0e642834e979cfe3cfc5478445099e15c46a48f5509fd25162c881b91f6202d44a289970f46287a4cbcc0d11ee22645ce825d09923a5c44d49458576303447b8b9d185221ec47f8cf902ea1dc43ba8c730d3239fc1a48e411e7e16cc54785490a9a11144a289971f5e28727d8c2bb04ba0b54267857116b6303447b8b9d1e962b227aac3ab1cfe0d247208f03078a263c7d789fe9e973b6c777c4ff1dbb0f142884edb81fe023c0564a5184ba0c4c11f8e6f106220ac62f8a5714a21b82761cb4d0ed5396e36f86e703e209026a5c7a314012b2626785711a9213e427d8b5b0a7e026407f808f01c20e7c22e828500ee01a4188844314e21daa0dcc0b5037228bc4a389991292266c4df8a2d14160aec6a587750ee21e8c5158c730e5a1a6451488f71e7e2e7476f8ef3151e11145a6809f159215247d64d4b937e0aec505825d016a027c38081751d2623dc47e8b9d18be0a1418887a314562b242a48999128e3eb43b58a290ca21a343b986df08ee0b5a564ce9311ee2cec62e42d79e7e3bbc2288a8e837302d416b8ac9037226f44e389bb0b93131472d41b98eea0d243b882b90372285449f89911426282460687a302ea23dc47f8a11173a33e434c8c291e7e2a3c720854d0b6506e63ba8edd037228842b0855d0b912b262c68995137a28246a58a2085af02d42898edb0b221dd43b883491d8627244c0892f138e26ec3d189c50d32299416b8ee1057a30345648f4a9e671dc4349877511ee23d447f889b008a3cca7a5c31304ba1cbc39b8f5511ee079c41c82f09d871dd41a487710a920ae47a58a151326250449f8991142630340ba87a311ee28447618b9d0d3230a45328a8f088a3ebe5a68fad8cde1daa7a5c2b90eea0d243b8851304ba15842ae85c91496255c4d487a3148a31cc34c8a3f14ca0b5c77083131cde20ac52b8f130d1206dc33786488b93027c15c877506921dc412e8c0d02ea23dc47f8b3b173a33e443d82871cfe052c56e87d117b21a8c61c85c89e7b1dc43498775105620cc02287dd1e6733e428385bb073212bc1744eef8ede3cfc36f8459151d352e2c98add0692352a76dc51304ba02d42c8877506923b6c4e48981125e271c4dd82bd181a027c3d188f711fe27145ce8cf91de60a142d983131c813b6e3ba8349057206e450a893f1322284c60681750f4623dc47f8a11173a33e46148f4883730ae43ba83490ee2097404f8bab1dde292c4ab87a3148a1a6479f82d71e660c4c0a68e6f1db620ac7968a5703720bc402480ca9e67255c15c809f1756390c4588d43105e3ccc797c14b050d3bbe15c809f1756303456e88ff19f23562736c66f0bb130a612e83151851352e04f82b904ba303447b8b9d1e5e0a1a5d5c085010201fc2de80c30fce22c256ec09f05720974606817511ee2cec5ce887b050e052c79e483f91fa2b142f5470185761cbc5648ef282eb0aec7a540b58e0202d44f089d502ea274456e89d30a9e2eac41f891f19f23bba41fc9d513a6163441f4bab936a27745d489dd1756351c4864bab93aa274c2c689dd0a9e2614499875506360afc3968bab075d2b7605a870113c205d44e889d5136a2b746a5891b1232247448f8d3b16aa317c67c8eef0ac615947364fab86321d4c0f582ea9cdb27444c289330e420b243a387490a12273c01b8f9d1cda2a3c532861313b612bc7cfc69b1d313cfe1a48a649cdb0c643a9865f1cd93bbe2c8872104420b243a485091ddd39b630989da9a9702d44f08d4b15b9120e23c848307f1352e79f883f907e1dc256ec0b5136a277473680b513ba1c0416a89e102ea27444c2893313aa26d415f872f11ee23f447f8b9316aa2d9c67c85910eea1dc46b983490d120ebc2a4856315ba299454783190ea6194432d865f03e207d44ec89db1c7219244e789230c2a175256ec9e10ee21a243ba834713aa1d342388ba317b21a8c34c812113ae27644ed8add06221d4c328864903fa0d140808b5b0b5601d448181d895bb))) (q (q (ReplayFast.packedGroup 6 0xae43b886991e7e06744178d3b17ae0ec4781419d895e22c446e8ca91dc208fc0ce86e8843b08745808a23000e2d2c05a49698e3e25a25d7c85111592d2e3d28a470b1a256c4d682b9175e246c4178c291cde3a7c5a58a049d3f0b24747c721177d2ebe3d28a470b1a256c4d684db0eea1dc416483490d121a6434987210f7e3cfc51c885b12d2281401b84af175e2f5c418886b1ba12f5e15c8c291cde2a3a5d7c0371d9622c469d895d87f20f2c74148959d96208a174c4190ba61054233848b0979087600380b5043a2c045dd891b123a247c4178d3b18be33e43d284cf0a260ae46148e6f12ba291c4ad89ad09b61c8416488950a120ba450248958e962ebc2a48bbf112a28125d7c4f9075618645caca05159712bc781495d948e1a243468693148228e4267871f0e36291c4ae82c904de09b44b48973140a10fc01b84af1e062b2c1fc4b01800e1e8405a42e98b2212bc65482e90dbd087615c80b5000e087448f8cf9123a317c48d8d3b105e1e843d282c9148e164428989ad1cde097442f834909b630a47208b011e4e0ba42d94b01935a0d2472087210d321a4c79f8a39151e25a47d98a04928b14247b2421d85aa164426787710d1208742b782a30ae615c44ae805f0f4a1c845238c7314821c6c492826f04da10fc478421d8ee21a2426787a50f42291c639872114821c6c137826d12f623c209ac9450a7d001e0038135138e0ae410e49018c2a1f3e33385d2843b28b44e3831704ba24043e78a1317ae157c672890714ae2cb417682eb0ee608743ba49019352255c51689c704ba2ebc5108e491f3233941a4890d120e24444178851165a33e45788e6f02963ea2423c7ad1e7d04d60038135128e26644df82bb1202144c4238a0b1c163d641a48f1492032c04773484789b60aec2898846826b0af409a421d843a3d3209ac7b7000e04d47c18bba826b001c3f481350f9e3e647c48a088fd3157c7d247cf8fd23cec4804135800e04d42c68baf172a1cbc4a189950f9d2ebe26d89011e32136c4808f6e826b136c3ba8901175e2e52003c13512362e4c0038e8f137d001e09a8e9f138e0ae40034ec38bb2248c3264ca392461752003c135000e02d474f8a4b0b22271c50987a3148a246c4178ef304ba328c51b89a912ae247c67c891b105e350c04f8285050e0c442548e4318223abc2a48fad147d390e61c84dd095a16ca651c9c714261e8c522891b105e3bcc12e89a912ae247462f891b105e350c04f8287029212a41d585d70bb2180c328866f14063b4c51f44a989ce13942ae8c388373135c137871a800f164409a81b90952001c52548d58bfe19e42ea44878ca2322a210c55111a902ce5478c1b14ca1ea434c8421090d001e51089c7123620bc12e80b5057230a473787a3148a001c51b8693148a26a44ab891d18be2464264889b0b86170405987a9047a306c25686e6800f271c51085dd000d2d2e26d891f19f2246c69d8997806e12bc765856d8f9a21646e84007948a246c41782b91cde30a44d48957123e33e43e187e312320974264889b0a0e0e640598065047a001c0a58169032902ce52282b91352255c48f8cf9123620bc7218e410a9a16ec60d80b31e5e1ea2254ce9f026906e609a891b172606e44e48e93149503d62578ca901ea16ea174c4590ad906e605a81351d3e144c4e382b90f46246c4178c29099e15c46a4891f19f2247462f8919107206e41748a368373291473789a91356255c12e869303723c9c328876b06222d3417684451eb90ba65228513138e246c4178e6f135226ac4ab84cf0ae2352448f8cf9123a317c0dc82e9132e28fc3468b4a85d329144d48957138e15c428982d505d212a451f8b4b923620bc737891d18be246441c825d1e4e194432a876b06223e3a254c727099e15c46a484a90e361b04137826d0b5623b408d8b4a85d3291426785711a921a2434684a9147d06e652289a91356255c26d83491c8615b42228459169a3c9c3b5868d0cde28fa09ac1b905d228bc65181349d2f12ac32a86de932f15c4267853f132e10dc3208ec29947161c6518e4c9c4f09b438d4ca3899e15c42a08edb05cf3bbc27d4135945a26fc15d8999016a1dd43b883490d121e8c5158c730d321a4c3968a291e7e1f6447b88fd11ea0b9c5b38045026923560638522876f148c2258528826b26fc513894904ba0b5446a8997143228b415d89470992141c44d83991f5e0f740a5813519450ba60dc8591076e292c16a8771016a1e8c5228693146e31cc51f8959138e1a2446a899714420ae452289a904ba132471382e9029a08fc73788311e7a2d9c7c04e2784ba048c79e8c2885d313243ba89a90ee2291434c8f3f0d26255c1a48e41151e153472188b1115e34ec3e187fb1132141c290839905d2112478149978e4e133c2b8871b0a7e09bc136843f12e523562d184a98e4e133c38d826f04da384c4b943b78952272405a87a70b2206e41db88d5132e288a46ac9c90576303447b8b9d1852136c47f8cf902ea144c77d88f5008a23f44358b6712b626b43ba83490ee2097446a82bb173a26bc4ad895d135a1a2412e8e2714821a8c79f80b31f61389e39384cf0e3609bc1368973087e14fc2b98e28876f0edc2d14bef806e0fda1dbc4a913920aec60688f7173a30a447e886b16ce05d42c880b50f4e256c4d687750692) (ReplayFast.packedGroup 6 0x1e8c5248e431c1215242ae8fad0f9a290c42c876b0fba19442e283b3095e1b7c347869115b908760038a4f016a1e8c10e43cf879e217a10ec007149e08740038a31149a272c15d8a490e5a23f443588f7173a293c12e80b507ea1284188875d157e0a0a250c0071462272c5248a4d05761cb447e886b136600e447b8b9d18523b7c62f8a4f04ba12844af89b109b623f443588ff19f223dc5ce8c29132e281c1fa825d0a3215242d984a7095a012c43c88ff19f216cc24f88f5008a23f462f88f71132132428387dd0a420f2c1cc84131d4a10a228cc95f136223f443583f511ea011462f88f7173a09747d68a431d9e132428385190fba05242e38e551d361954793456d806e15b228cc8ff19f223d402288fd18be132428387dd1d4a175a250ca31139629341fa8a4f05762894267857109f213fc7d6876b0132290c32882870292175c4e589b112be28c4793868b1476180c28843f587560f145658a06843b001c52689cb05761cb447b8b9d1c9a25ac2c389cb149a0aec12e82d50ae22b247a58540833b133c2b884fa8167171c3d84007816a001c3d2819d016a001c3d08a2f137e26644a38a2b0166087450583f517221dcc34d831704ba0ae45508835122633942aa8f5a87eb282c18b8999128e097448c8b55107233941768fab0aaa159c2b48f56826f04dc7c2421d8572087426d87ef0a26393210ec4db062e26644a3825d0eea246c48c882f16aa20e467287531f560bb417586510cba03bc4078c1b0a361fec09b87a90b82289c30085d502920ae457840b3816a001c0ce87a1145628bc4df80b31416087418b8999128e09745508835122633943a985670ad2197c2cd8e94843b06745058007016a1e845178317137e26644a3825d043a2a821e6c25d062e2a8210ec317105620d459689130ee233943a986990ace15a432f8e94816702d4003819d0f420b245158a2f137e02cc10e8ce5121a243c4178c5f0ede1c844cc894704ba0ae46e48e6f177e27ec2cd8e9509560b5e32e86de843b1dbc3908999128e0ae45df89fb043a166428c855b0ab23cfc5288a8e843b00dc15c876f09b626644a3825d114a2434487882f18be3724737880f05ae128422c86de8167001c26d80b5033a1e841648721145628bc18b89bf1332251c10e891b123224744178b5519ca1d4c32e865f177e27ec1a4825d05722f5c6e48af11e7e203c3e6814b094a1ec41e680b2843b0d1c39087710d26289c3448ee51d0617dc0c18ebf073a3b9c477419d800e02d40ce821d07ea26ec2af8ce5121a241c48887c3165a33e439087a5138a16443b88ca90d121a4c4dc89c10c1a3c2c2fa43f5843a06741fa8f99177624bc4c0831704ba3e6a1fac21d000e02d43d2819d0b2227141648721062e0fd4672890712222cb467c877119521a4c4dc896913810fd64e28349068e24bc4c082d50a92158c2b2854f137a0fd448c891d16aa317c3a9865f1d2a211c3e886991052090437343f5899e2714498877118e61a244e1871b04de09b44bd8974843b067400380b5043a20f41fa441d8baa176430c83c887eb3e6418b825d07ea1dd477d841c94af2984672441d8572295c12e8f911f3224fc77c43f58572295c12e8f91062e246c48c882f16aa20e41fa841c9df7157c672890d105e2a8615c8aa0907b1e942c8883c975729841424a579322157c04f8baa907b0d2418b825d05723e4441e890d120e24444178a5710a22cb467c83f515e20a1473787710296027c4c88a1118e61a6479f8e951e2e15647d3483d84ba0ae47c88349062e33943a985630abe153c49f89911422194c32f8e950fa21a64410877112362464417883915e23d7441e496b899e393242fc4cb0a0d08762c8821c890708fc32f86e087eb00840118288843b067400380b5043a1e9418b825d05723e444b583f51236246441787c316aa217c67285630a9e26547b184cb1eaa1fea1fac7750ee231cc34c834904ba0ae47c883f5105e000473788470906153c75acce5199616ca241c995090525ae12e82b91f22254c4d28a1f0a9e3e646728349121a241c488882f10a22cb467c8af11cde052c7d34847810a390241ec2f10296071210ec513033a0c5c12e82b91f22087448d8919123e20bc5aa883919f22bc442f8e6f19ca3e4c3a9814b0ac60d2473f8f5d18360bc440c8f851136132c7b1421d8a26001c05a87a5033a1c8416487750ee22efc344821d18e61a6434983f5105e34ec0008483010a01fc4ce895d1319120e15c8af1029639bc18b825d06923e4479f8e4117ae3c5c2b18eb510790fd61a4825d05723e4418b88b1121a39fc67287530f56158c32f80011835087615c87750ee22efc344834712a626945008037090608744178d3b0f8625ac5788a350292052c74185d707960eac28383f50996211a10ec9a512a60872241c9a512a61dd41a38771043a25ac3008a34843b20ec4868f67106221ac2418f7c833b067405a80070f4227220cec007016a08743d08a150f4a291c77d819c9e170f2c783c4c30a0d3bee48e8c5f123620bc6a1895b135a097415c809f18520a1c0a484a9075617642eb86510c3218045028a391ddf12bc34986de833b16443d28a4712b626b43ba8771068e0b24344869314723bbc0ce8a049ddf1c8430685f50bee0f840c188f11dcf09bc1574b4b8eb614fa0cec4af006e)) (q (ReplayFast.packedGroup 6 0x299a7d3c3410686017a576c7650ec60d041a18aec96f71d943b185d5021e2dea7d2c30903fa0c3a7d1c6df1f372c9c3964f99843204cc0e14f9382c217527c8c70f05053e3e0b086730ce20a5414c810b00bd3e2e4cd8011001e23ba7c4c2c505593e162408a64836305f416581b09eeb1e947ba4b6d89f613f40878b6c95d338fc5744a8b8b7e2a2a7c1c59917b13e0616482ae9efb0eac27c4f6f878e32ea7b6c08500fe3db27b3c6790ec53d762cc87709eb7166c5ec4f59898a148a7abc2550e0d3d5612181949e9b027c45141e7825e079c0e24f4b95e202de05b82889e9304c40a74f3d8b821fea79dc5590ab63a52799c90710a2148255ac4c315693c665a287fc9e2f0c4439b4b138e3e2c4a78ac3a309220f9a787cca50f86328a728ce5115413bee3b88c730d2628ca77ccc5f0dbd3bb604280830dcd3b9e1a48ee58d361dca5b2c68316c93b861d883f29dab19bc015802d0bb13a96015802d1e56176274dc68d0ee539562df889a9c870c441c14d1d91ee3a4a250c4a1141905d605a87ef0f4a05d2651c3d712631794386850682eb05d44f089d50b2224c2635cac915ba306c60ec5630cba1d4256ec56506361d52498c39702ea276c3f789e1130a24cc4ea89b5126212bc56e87751236246448e891f1a762d5462f8cf9159231ac36f865d183931ae4ed877512322d54564891f19f22754498869b0d3226144998ba381ea3b244114add82ea27844da89d5072e1fbc4ed8931095e26144998add0ee2246c48c891d123e34ec5aa8c5f19f22b2436f865d1745307625780371e0632a41fc838d0aca157c5ebc3b510b21f325d1c0f51d2a00dc7ce4add82ea27844da89d5072e1fbc4ed89310d3212bc4c2893315ba243c4888c5f19f203d47648e950cbe2bd611f86e895bb0d244c286990f5624cc5648acb1a761a4c4eb8689095e00dc4ae4acb916235cc7648c1a95930c64546c65f0ea524c64e789310eea246c48f8cf90e420b245df89d114c3157c528c5b7132f350c60e497b8ba60eac63d4931930a24cc1a383490e420b2449887711232247448f8b5518be33e4241897b0abe2efc4e8497b8eaa0c6c7a449318e4224d4344869313ae18342fb85f503060f8477380309227350c452ccf918d520f666587508fdf0e5c3a6817513c2275405a87a70b221fbc3ba891b172622944da47ef93aa164436c89dd13aa26d43f78933130a1cac47f8cf9172635cc47a8b2d11ee2d541d7855f1d921dc402288fd10d600dc7da8f3f107a215c1eb85071a3a0fda3f7c9b5114a23d459687ef0ee1229662489dc8fdf277415f87ee907b1cac47b88ff17262d5467c8d73075e158c41e47ef939e27744ea872d11fe33e447b8b55172626144998d73075e158c2af89d10fde1a9c74a83190ea6194468d47ef9266261439688ff19f22e4c6b988f716aa0ebc2b188fd16ce1a241a486d913ae1824393883d17461fbc2fb8167017206640f68a8c907b0d243df8e9511ae0c6435588318cb61d4a3f7c689174617dc0b380b903350e5e0ba80b513be1e841cb44a98c0217521cbc17513be278405a8397095227744ea89d1136a261449987a313b61644257872b11fe33e447a8b2d11fa2d9c62f8ed519521dd43b885610d323a5411f8e3903ea1ba2254c17513ba26d415f817513ba27544e789e1016a277c3d189db0b2212a22d7c5c302d6179a254c72f11ea2cb43b88c730d121a4c4ec89d7094319bc301839b994619221cbc17513ba26d415f817513ba27844da80b507360e5c4e789d50e5e23f443589e10f46276c2578caf1e06161c2c6896b0756274c2b8854107eb3b6c27f439b82ea27744da839b01690e5e4ee89d50f6e0e5a1cdc54909b627844c289d50e5e23f447a88ff10d62cb45cc8397139e00dc3d189db095e0fe4781838d075611541da8857073613fc04c80c30b5e1dd43b88fb51e7d0e6e4f0898513aa25ac3ba8f9d1e7d0e5e2c887710f46276c639869313b2275c3378d2482eb02d400389cb02ea0ae44e58397149a0c5c1cd8831106a21ac4898ce50ea6272c71b8a310abe285c26786510a921e9452484a10e7a0fd42e944a187ea13e21cdc9cb062e097425087ef139625ac1cb8a4d15e205242548a0714621e9452484af0b12163c01b839b19ca243469d83f51f450e6e12e8dc915e2052418b8285013212a450389b112be15242b184ff17ae0fd45328867161608f45aa88e3189e0e6c57a47ef8fde272a415cf8b19c91fbe1cb8a4d0f4a29241cb8a4d15e2052418b825d050a02642548a07146212bc4d8895f1d6a152471b85630aca133c27f83f510ca3d8c02283ce895318641e285d6872f0aec7d28a3105761fa450b8e37099e0e5a0bac007016a293c3d0817489432a8450b421d87ae0fca0bac007149e02d43d18007149e08742508a311396293474988fd18be23dc4638b9d1676285c12e80b502ea15243ad89cb0576027c2544701895a115c36f44a9850e139c0a48c8a82eb293c4e5870102ea0aec12e84a9013e31bc14244a993960974328866f013e290c52489b112be0a1c0a484a907561fbc271870d18720ec42248a071dda38623f7c5ad1dc21b7c242869114c9128600384a10169146626284e0894328c44e58a4d142e3a4c47a88f716762e7447e8c5f11fe33e43808175057626c44af825d013e2a8414383110952) (ReplayFast.packedGroup 6 0xa6a421c38f084d0c863dc884306413cae2d0853e9c3b0cac1834e0d86760a6a49ace0d12692506192830685430adc0d6407b854215244a48fbd11fe33e470e807b00aa00b401589410f2e340c1ac8f2b0b0e16dc0908fd91fb63f541c24fdb845609627ecc9491f7a23fc67c82a10a9238744a08d030b0e16dc09083590f2e00b401582c707063f563b085d8928325044a48fbd11ea2cb4610896092831a24795894112c13cae70e87171a931e5c60c494180120034005826b127201ec00d82630eda05d43448693129a3f545d042a18e3235244a08fbd11ee2e74006800b00120a84476826311c209ac49c8e1d04b60af404f8c29050e0a1418881f30ed61d9c3cb896100120034005826b127201ec00d89491f7a23d45968ee70ca20a844768e1d003a211c7958fa29faf0af47a64fbd801a002c00482a111da3ef439a4fd59c3a0034005800900f6006c016802b0bb2181433788d30d1625427e9c44f08a231ea7e8c0fb01ee31727e7c2f903b13f163cb87649c3b0034005800911e23f14006800b00120a844768fbd199a356c70e87529f9b0c5c4844fbd8016002400682631f7a23827e5c17906aa0aaa6adc02d0056370203dc00d0016002403d8d5b0f4623c26adc949001a002c00482a111da1cac6ad88f716aa1d5413589391c3b0c5c70e4e6b83aa19226adc719016b003400580090a92157c6a488f280f702d403d8960816b02d438c802d0056356c6a489410bb200340058009054223b415b872f11ea2cb447e8ac511ee096c495802d003a00ac2eb86670c2e17fc4a888b911a631342df869d0bca05b40b5889b0ee23cb47c24d5b8a9202d415b8d5b11ee2d54016800d0016002401585d90ca219e43a888f09ab70034005800905421cbc47646f79b821d4205ac00d0016002415088ed0e3200b4014826311c21bdc47984ff0a9202d4478872b11ee2d546728fc4816b002c006800904c61bdc479807b12c20a84476802d00521c6427f85491ab6252439588f511fe2cb467c87750b6e0d1c09083870706095c19580b5127101ee1ac8009001a002c15088ed04c6238438b825b0f161e3435a86bd0d761abc469807b12a216fc2d088ab099239aa013c617004d1bde6b2861700160024006826311c23f2c47b8b55005a00ac37b83110bb2194433c8b758ea623c237bc00b0012003413188e11f96359445c86f711fe2e641c48121013e2f8c30a88e68def00b401586f70bb1009e013802b16e93f2e006800b00120a84476872d001a002c0048fbd85420af44764fb9823a046c1854d5b8e3200b4014800d0016002427f8571115616344a44b7584ae06d259ec6670bb125de59e84e6925b1a4c6c446eb92ee0a12150c717001a002c0048fbd11e22dd45a182a112c20024005800d1f7a23c4375892c99371834529c7a10e8d24b64a48a53125a3592580c4c319351bae5ba82a112c22524004800b001a3ef44788a530dd615242b88509115624f42648b011ab6234c60588930f862264458891b0a42106c006800b001232a43b889550d121a7447486690c8d356e3008a530e2e003400580090e8e17d43cf8689176a006a580c009001a002c7de88f105422584013802b07d2098c13588e1127218040d88b0096eb0a844b08009001600347de88f10dd61c645ba8fcb1ab52dd6016802b16ea1d6c2ec4b759f962dd270ec26312692dd64a48a530e2e1d14496c9410986003402b802b083a18647dc893c85431bac004800b001a3ef4478892d0f261c5c38c805300ae0d643c5849b16ea1b2c03d85a10afe356c28483e705421d1c2f882aa85431c5c15087430bf52dd6004800b001a3ef447887930e2e0d643c586890dd624b44a48a530e32014c02b88d31c3a1684455857f0992356c284893d1816225c56283d71f962dd41554fcb8e86359270ec00d0012002c46986eb1f7a23c44968e1d0f261c5c1ac878b09362524529825b005a009c02b807b0b4a1af436382350ae212f44a889410b7e130c64883d711ce104c208874305553f2630683e6925b1e4c38b8a630f1a08dc49686c91f9124b613587170f261e3453182371292294c2a4871900a6003400580570012234c49688ab0afe13246ad8509127a302c3e188b11952255435d8fc986d601ea529c7170e32003400580090b0e16442c4896111561e4c531878d046e24b41b383011f9201ea496ca630e2e1e4c3c682370e3224b402a805300ae0dac03d8a531f9312542a34fc786a61e6c3c64fbd92921bac2a4805300ae1d3438c85851ab614247de4fc584d622da7decfbd12793f0e41e8ca89f8339d42f44fbf86d21e2a7dec717005a003400580090056175c2ec86010c36184c39e865111a622e400d83d7006e12bc1fc886b1a7622cc46e8ca90dbe161c2c886890f122582375c9490e2e1c64016800d001600240158d4912821bac478855f04c609ac47089391eea175c30c861b003624f425781751d6a1e6c1ac85870f193eee3ee89068dd71c646a4800b0012003413188e104d624e437589610f4208845db850d0c46001a7dcc00d0016002479586010cde234c75689509f6f16fc6834fb589261512375c7191a921c5c3c987631a060d641108bb70f161bac164805500a638d428682ab070e188c11a82589f6719cc338805e9f630c4414d4d239a4617a27d7c3a509160fb27d4c3d907b6))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc341844311422d9473c871909f6387e07f85451c3d405e0048e791c821a0c33c801b00e619bc22188e90e2e1c6401880330a7e22ac264901911ce1cac47e8ac51c0e234c2fd85cb202d4066004825b006600bc03983c5097a104c395860311ee3954469501789f2404e3948510a01b165c3b84e798012390445086851ad939060048e7911da403400d901311de1cac47f8cf911ea2cb42b888ab114235b40f18549113a213c2c48e1f0b6e16cc0918e4104d6340c45b8ee711d539e680988a10af200243d08e78a0271d8c809876aa02b11742204fcf83fa3f3a701c0091c05404e004837106f625d2808c10101c1403e5d48774a01b0024450867e9db307841064c4b801200c462587a10f2e23b44758ed911dd402e0fd81d89f0300247c04c4b858200246258bcd067601c445088170eca0814236825900be04340b0829c98970024625833b00de0b04094838898970cec6259009867604243b35007820a0e12802c10902512f363d1833b1799400e15b82aa9fff1c9c2fe4fef8e4617f27c0c6890d2625cc4694ed98e5623d459682c110da0aaa76ac5910b653a96163834d1bf938ee004803104b6097445b8c238e4a308a6e0c3591acb0b1c1554b7f96fe1392666cccd0ea1295e52b8af09ab71b0c7354d0f8d7e1e2a61ec59718e52ee63d1876496eb0f5c59ec4c90b12141a4b0c187046a3fba4acc38306fe1bfc3d349558d3a1dca4a8c479096925361a382ae9293165c3ba49398f2a1e3249ac55f18f506c6358864680f7183c0d840578abe1d5202ac53f005b126c32340298d8a167c3c8401d8f221bc43c6400d8abe3042005c09f1ff5002600e895900121c840058a53003a0b244ac400b803a2564164800b003a2564014800d0c3600ac390807b056100ae1198186805300b40158ed8801b00744ac872100f63e02004c00b0012003400e895900521c8403d8055005a015c01589351272359430d860102ea22dc164834d055a061c03c8235045a1764343871b0c9e0c3c29e8440927300747ba8958926b0d64005801d12b2359430080270e4201ec164879b055a1e2c495c235030d00a603d80290056014e1628298804f1c84165879b17710076006800b001224ac0298fff001a002c0048027117224d400e894d005600b42eb873511ea2cb476a895100a60d1c2ff8e9b0035014e016802b003a25342eb872700f630f4006800b001224ac00e894d0056014c49c8727004e01ec014895502ea252414c49558f2e1e2a4a4c2c102e924f60c282b480a7014c016802b003a25342eb86030e4e01ec02a800d00160c3c49e81db00f208b41f385fc927b003400580091daa24ae478893d005a00ac2ec8651001a002c0048027117224d44844053927a00b4015801d129a176432885d70bfe1c9c006800b0012009c45c893500f61c6c5ba892b0f221cb447b8b5500a6255402a805706561a1a029c00b00120154029805712720394070853d00ea07643278687067605d2495c00b0012003403d802900560a6c49e802d003a25342ec86510bae17fc00d8727004e22e449a805516ea1e444b081750e5a22dc47b88fd11ea0c1c5aa8c5f165a1d4c4788ed51d4a076c36f820f125524f600e894d005600b42eb8603127a003400580090bfe17643938027117224d4394807b00aa00a4188829b11c225244748ed511e20c5c45b834d0e360c1c18481d50c86096459e8b750f221e9a5bac053001214e471d4b3d8e5a23f447f8b6717322dd24a4c00b00120034328801b0e4e24d402a80570c4e1a1c39a88fd18be2cf436f84af12912dd6188807b070a048401b80c304fe2a740cc4b3d8d121a346a4896092ab3b545ba40b5830e0ad200ec00d0016002401388b9126a4014470872d11fa2b1468785af016a255447b88c716aa00b401585d90bae2cf432886790c2a2544478893d0b7e1d4448485e50c6e0c7418f83d108960072687c0b512aa00b401586890bb2175c59e86f512a21a746138960953f1e7460c40b5801a002c0048027117224d439688f716aa00b401580b50d16400a05acdc1001a002c0048027117224d439688fd158a0d6447b8b551a1e356c54f85bf11d23b5405a88f0953f01ec54f4dc1801a002c0048027117224d4802872d11ea2cb447e8c5f005a00ac4b0869302ea401c4958dc11f45401e006800b0012009c45c802d005608f46e086e09a1f002c004800d200a009c45c8935005a00ac39285d912c21944349873511ea2cb47d181751a1d401603d802900560b0414c493580f60adc15d89349a1f1a4c495823d0dc22e3c46e492b92561dcc23c8812804f00b4006800b001200ac68788d3004e006c39588f711fa2d545628d650c3a24f4703900391d23b542ec88f10ca202d2800c5490ea102d605a8750804f0b1c0134fff86b2258200ec92b003a2a12687c02d0056343a59ec02d00562cf27fec5550ea93fee262855509c53fe625786e69fef157c6724ff58f9a3fce400814e9fe312042f24fef845a19227f6c1d506ca0c3a7b0c14d1ec13fae2cd83d30a0d3fa66468c0a9fcf161c3c44fe58c1e1d2a05ac949001a002c00480b512f13f8e35187aa9fc311e42584a8d863a2a327efccd718993f7626784fe9fb316343ba8523068e3f56062830897871e8c5e14fbd8ace1d4205ac00d001600242af80b5099e23ca1b6c29906da) (q (ReplayFast.packedGroup 6 0x42be2618d28a15b15a43aa50ab8ace0ec42704e61855e398415550a98ba617640d58624a14f14843a8841b0ca2191a852c72517a9428e3008746a14318644c74efd858e35ea242c4851df92e1e0228b2d170d2aee26b8abaa13f17043d8509d82b60a6a293c0c9071e149a84dc69b1045426648d89191a862d5427090978ea242561d58b8897832f047fd4d378a821c6c1328d36833305240cc5093815e0a6a23bc477090a1b7a848c4d7015d423e21f853ea11b269c4d187b718e5296e3028a5a9e9b2ea43b943a7874e110426b88a097b70af47a6809f17b5422e61689b2a1131d8c1b8876aa10f0ad40d382ae818315c40605085811a021c1e28412a1072ca47035081875631ec4c9507f8a2213f283ec0df061941ee2ac8750a0f305ac3d850778e5623f447a8ac5008a328a83ac51109f1305e60b8c489103220425950738abe3502838c9af20df1e843b14d418ca63502679ccf30dbd41b66798d68a0d715543a850698b2232da145c3110515419e2af8cf694b3157c52c4f5f81be1512679c8dd194a381a64ccd690abe236c5aa8cf6982b2cb46104b1799f232a2280c08b01123052255c2bd0e6d05a61a68306813733cc4cf8b17131e06743028983057e1cd447f88530136418c1e7409b833a33cc4cf860513060afc39a8b93123623d447e886b16ce17fc4d38b17131e01f40358069125201b48368099006e418c834906b05c23d7c3d88ef102d2026c04f87ab1932264c11f90670a02306c1d584ab1e0541ae679899f033a18144c182bf0e6a23d4831906aa0db0674679899f0c0a260c15f873511ea418c0ce8cf3133e18144c182bf0e6a23dc5ce806b00d224a40368b2d20d63d7c7788f2f0f613d7e7af899e82d308f40b4819a9e5f097c797506b99e6267c0ce860513060afc58b898f19e6267c0ce85ff134e41a45968605130601f439a88fd16ce00dc3ec869b047a1ddc10f819aa0d32cb45c24f5f8e4e31a63ba8a91868e2cda0cecb1719e6267c634872f11ea2cb4022819d20c61dc43448a911326130c6d1850695232a44637c4d11ebd2a4603683e709d106760ce89af162e263c679899f18d21cbc47a8b2d11ee2d54046808b0a921d4432890630ee21a243829067134d0676679899f18d21cbc47a8b2d033a19bc33c89a3134e418c639419d962e33cc4cf8c690e5e23d459688fd16ce23dc5ce8b3b00d601a403685d30baa0eac0a490691de22dac4c983bf07ce067404c84f718de0a2a0cec06b00d201b40ce8e730182165c27d87710e2a2a42834c5d50292174c634898f00a23e4c0ad898320d20f241ce803703321c9c0b385faa0d30efc45084d3015213ec0ce80c0a0cf15244cd90658b2232ba680c7270e352c5e679899f011a021c3018b17082e264c1e5906510a623fc68050658986418c2834d0198d21cba679c08d010e418c39588fd11ea2b14596804519fe263c67989930986141c1e584170c2a33644d34cff808a0234045807d12520f5c60589310e1a132c34486930d3a1a9c2f489a71346199c73a8d010e0933ce2ee8cff0c2a0f144d38cf30d2624c2831c5911335418629f8e72a0bf019c405c80b02e141761a6905b01fe29b282dc2c1052d4166390862116c1343e3918d0e80570ac401582aea0af075c326505185320a540859050a0ab099414a832d865a0cbc02f505384ce0a6414a85d50bae042c23590518416017a827c1d5060e08dc3244ee5842a3b9259cc7210c1e2ce2826c7510eaa197418d8c1aa0971c5c184830f021e07f402f504995de011449885070d4e1c342658fc092632bbc0228930a08f00e4209504590fa247a821c46d021e017a820c4cd0f6140fe1998764a07b1d9c3b18335173540ee53883430ecd40e627f85d1053540de0bd85f6a06b0c5c18e88458696211460d50339d9216cc2db84a301e6208a7dfc7970d963efa818c79b16c540be7d184830dc23a5c2528ea0a05b1e8c12b870aa0571c9c2fb85f507c2060c0194fb5899e3ed45ad5029895a157476a50278e32409638a82b09f5f10647d78414a047042c05650218d16276280fc40b15cd217e1c6885ea03b1c942d3501b80d601a403684c1099e141c2c48e7295db1afc2fa400980122bb2574c00915d13e9e0048fa696cb00245b24fb380123eca73ec0091cf93e3e0048f8e96f700245bd4b6d80122db26bbc0091aed3d060048f409cf7002473d4be580122f9278dc0091e352d460048b509c6700247194e6580123992431c00910c538ae0048e2a9c8b00247224071801201c2714c0091c5125b6004896c80df00240374975801225d2039c00900e500c60048030806700240194973801225ca6b6c0091ad92b0e0048ac2952700245494dd78012375a6b3c0091acd2e6e0048b9a8cff002433f4be980122fa25a6c00916992fae0048bea9533002454c4ae380122b8a551c0091545017e004805e94e300245384a9780122a5a80cc25f1cc5215642a83b2a02f1c642a287bd0a8d404e087810306153be605684fe9cf33be447e4e4191fa1caa70fc68b1d5934d60048e790e32387c476894511ce390433788e90cf2006c4508b650e2e00c401988ef095e404c27f83ab0b9617ec4698c338b7e0f5c6198d34a027042c3d087669c3f00240398e410cde1a0c22188a116ca39e438c90172032404c1e28e1f09fd406600480731c82) (ReplayFast.packedGroup 6 0x76413283a70e35351e0a48983133612bc1f7806b00d2013c0368d471de2059415d8e93003204ec47b88fd11ea0f9c5ce8c5f165a314c4d987230bfa1a2436f8653135e0b9c3cb898b1e2e1d926a3c99b00d601a4036815b1a8e194c4d78c4911ea23fc5968cf918a626cc769858921e639ca769c99b1952152440b4d4781e2351c4d74d49885618144c185ff134e013c02885d90ca2426c4d186871a92261c6a3ced31a8e2372769c99b095e1b7c76986891366205c3cb87230f7a1e226a4c99b095e0aec7d186890d1a26cc3918d4898b7157c2618e088857267c21589a718b643345778e071346176484dc6510cde426a866c99b095e0f5c47a8865017a1cd262dc99b08561ca41f78625133e05840d181ab0e5623f447a8ac518b643344d9859119fd43360458089009e013465a8bd586b22f548664c5b933e10ac036806b00d21ca41f7862502c23bc439588f7173a06ac0d18149218a26cc5ea898b15e230b44d74bd58e4a09ac1b182ac885742f430b899f00d601a40368c0f218a26cc392842b1de21cc447b8b55173a17640a48c971246435c4d7879518b61ef45ea50d78e4a2bc44c58a730e360c4486887548857267c4cd8617217a303c86289b300d601a403685d902b643cc739858921ae10aa879c725219e321a86bc0450e4a302c2608c86a18b266c2c8873511fa23d45628cfea17b194433c909b81e226ba63fc99b1236305c03e89291ae6426c3b84c178b262e1248ac01701c1244e036806b00d23bc4280ce5d11ed0b9e3cb832b0a0103c617389931336157c48a90f30e4203c2434d099184103c643480f1131d21a663f82cf05ce264c4cd855f0c321d1c3cd90d713651d664868913122103c64cd82e71326157c25780f1116223746548ed50dbe161c4d98689182d03c64cd84af18fe30bc4c182cf05ce264c26188690abe01f44948d430f86138c8558099052e0c443ac890f1222317c67c8c4f0dbe16f411f8217090a03c441150a18c26207a7f3c09918b9325604580870c0a2fe263fcc951a8624341738c7f13253256036806b00d23bc417389931336157c6094b3f8abe3332434cb3f13563254173899304b60af404f88690dd70c5c3754b3f84c62cfa60bc79b0f112cfe862898313360b9c4c9855f00d601a40368ef1192e027c8508fe70bae0eac59f90c513060b9c4c9806d00d601a4778825b182e2a827f3c6130c3218044d3898f1fce267a850c2b9013e266c12d855f00fa24a46a1882f1822139c85e8dc918720eac1d890a10bad43361a2837ea18b0b9c4c9899b0abe022c043806b00d201b430d8c2f1de20b4c0da81490ea2243441790bd84b6027c1448c17862e21a6135898a85cf0b9c4d588690c360a8c85e90f909fe0efc86282cb0b2a43344508721182d431617389ab054642f443490f909fe13ec38e90c4a1f3186c26884d311420b4c86650bd80da01ac034886905ce26ac6178ef1009a02b400b85952179305e4cd89b300da01ac034886905ce26ac6178ef119b60abc1a38bbb12322d543a890f5182e262a617c61b0116021c61750bd85ce26ac0268275015a134c7d042e7933601ac034804d00da43e47788c0d21fa23dc47a8b55165a367c73982e7015a3b6c048875321ea0c444c590bd0612161c1a383530eea26ca173c06900d601b44cd90f91de2303447b8b551b3e39cc26790fd0e520b9a76ecedd09f543ee2c98bd8a1f321a40b090f9116a1cac47b8b550ea60c4487850f989a20efc394886921f613e487c81610bae187428850f9877e134487d84ff002e43e287ecf4f200143ee2a48c02a1f3013405650f787ce17ea617c161185d43d618b8752a1e30b3414a50178a22026a60bc99b00d601a403685490a9e42f47394869930621a44d58c17133e240487890169203266c39289b30b221cac47e88f5158a2cb467f8c21131e1a4c34e83c5134e24044d150178e3601ac034806d04d6098c4c58ef11a670aec7e64c1790d226ac4c1874d009e01448788c171a0216541368d3304c60efc80b81651d7e10fc2ec85ff0d0d43c68688c02982f266c035806900da39cc2a78c16a1d7133c6784869930621a44cf90f10796180438f85f50d1233a44d990eb21e543c687890f39eea269a878c98310d2267c38f8601133635144c7803700da12bc1fc8d3b11ba1b7c3448e8307ce00641df84d1190e3afa434c99b1a8a263c01b83d71eea269c25788691fcd43be390874a9fcf266c25788b111ba313c36f823d047e3f9a876c6010e3e1d2a7f3c689133601f449486930d2a26cc5d1871d0f363f9a875c99b1a8a36e44c750e986621daa873c1d70c9143960bb82aca1a3266c035806900da157c2a790d11325438e1928500a1c31cac47b8b5518f9437e34a87aa902f1e5c40b50cba1962d6a80dd01b13352f1639186b517894376195876aa1b7022c04482c7069a0dfa86cc2c912d1435e3a8890d122233e42c88a50982b1cac60a88f4a1ab0c3c869c141056943462678e729f13098c7c450cf89ae135445050cd8116021c0da813b0365432e034804d219600540eb80e0a19701ac02788a101be0762864c6690ec5431e34d86e6a18b13ac1df90c38b2a1c6a860c08d011619442ff8704a17f13242cb8c0aa17b037c5ad50bb8ab6156454750b980fa204a85bc1d9216b1b5432450b387ae267a858c3470ee5))) (q (q (ReplayFast.packedGroup 6 0x18544d38eff136525ee4d5819d131e25ec4d9809b130e0f142874987933616442e990bd213642324bdc9ab033a263c0468087009e01444bd84190ba642f484d8687102e0304287497b92f6205c4d787b3114125ee0ce898f078a0eac0268051180e161248bc099052d22860788651033a263c2e988a1078a264a450c99b01e2157c328897a902300540ad8d668daf0f5c5f745958b220f5c1f9893110c9142e138871a872f23f4435821c833b266c2ca819d0ca242f484d89a7134612bc5a5419d872e0234045819d0c2632720cec3970546269c0ce89a320e20a3632980f0833b06741cb8595051a01441f783c900da01ac28586d5054601b4324891719b6432a285c19d00a20fbc14683c9072e180438f85d50a16134c861450b8e3e180428588a0851b16541cb819d01160224035804f00da00641cf828d0dae20443d287a1134e26bc07886531346297432686d503b23f3c300826505fe17540b282d306fd0a360ce839d074216541cb82a3133601ac0368651217a426c4d389a30da612bc741828d133d20460ce83a10b2a0e5c035806d0dae1e943d089a7135e03c432989a314ba2b6c36a46d7803216541cb819d00d6013c03686d71022297436a86010e3e1d1c2ea82cf16c60592408c99b072e1b5c4d384af033a0e742ca83ab00d601b43698e83133e08742ca89b3134e21945968cd48daf02340458d168b2b33a41cbc19d0756266c03689ab072e261c36b8595135e03c43288811077e22d460c89a7095e194c4d1872b11fa21ac1f983d7133e1afc55384cf122d30661cb89870b2a26bc0788651133626ac36b808d011601f4494879d0e0e1c2c8718d390d12337435786171316267c4d189830cb2196c39588f711fa2d545628add0bca16bc60d83d10f5120462ca89af1336264c2af89ab033a0eac85745958dae16544d546d7935626cc60c89b3072e261c36b89a710222ee619d8bb8902326cc36b89a71356266c4d7872b11ea2cb440889a3184203c4344869d2182267a408c9b313561b5c4d38811133e1cac47a88fd158a418c67f4c7f8b1a153c2d946d79356266c1cb8987095e1cac47a88ff17262cb467c83a70dae26bc078865d0cbe164463f46d786763eb466a43a79336152476a4397935609d41d389af0b2a26cc60c8397134e351c3954397935e0234045806b00da1e8c383870b0c2e17fc1cb86d713160cac57b4d47933606741d588fd10d612bc1fd88ff19f226bc2ca89b30b2233ce05c85ba99ab266c65acc53134530664cd8651217a426c4d389a3095e1cac3468e788b2b266c0ce83ab196a301c58f90bd0b9616544d38689095e1cd447e886b07e60f2c84d89a30d16267c39185f4980f15240608731132623dc53bcb3b18f516564cd8651217a269c2578fa2874f26ac046808b01e219441d38595134e1e7460387071a721cd43448cdd14ee267a576cac516e116560788651133606741d583ef00da0144257865313461cac47e886b07e62bb4344864714ba0f2422084cf216616545534aed933612bc0ce83ab01e2194c4d1872b11fa21ac1f98ac518be2e4c32f865d00fa24a460c8caf0aca2b2c3e886e710522bb47818240983303c432989a30cbe19744cd84af0e5623dc47e8b5518be21ac56286e71b9e266c257819d07560fcc240807d1252306c3d58aed879608f410989831832267c302872315d9306649483d10bce170c3d443a7933626ac078807d125226cc39588f711fa23d45aa8c5f165a373c1d389a7095e197432f8c1718361eac46ccee5218d0e9e4cd89ab13661cac47a8b2d074e32144d589b313060aec0788651011a022c38285ff218a267a1d3c99b13661cac47a8b2d01e21944046808b0c2e3214382428d8b7e269c345899b00d601a403689b30dbe236c46c88c7165a18dc639841b0b0e1634830419d874e0fbc4cd804f00a230644cf85d30ca242f484d89a713461a1c257819d0e3e2d2c3c9828d1ca5142e0368019027643da146c04f00a2174c85e909b0d0e0a8c3c987670e3e175c28584ff0e36024414690229697269c66a899a833b266c1d385d3217a269c257909b1346194460c899f07de06745a58cd593661a3466a8c529697013c02885d3217a426c34380c10bae1c8c83a850b80da134c26883e7114204ec2fd419d933642f44d389ab009e014484d86870ca201ac034806d1326142c261872b033a23f447a89b318be011439186df0d1217d41e583e70a0e0e941d185870b121e245a58e72992f248c1834c19874e266c2e98651217a426c4d389a3085712bc3458cf2874f0e9c4d582a30c26186c30089a71306267c1eb842b13661c7460c8c970bb2056c69b8d470a0e1304261899309fe0a3438d4d4787ae36d44cd4d37933601ac034806d0b0e162473990cf1a6d325e027805121362be43434c19874e26ac30989a70c36260c300899f085626cc38e806b009e01b40288c970bb2426c34386d10f26306264bc613134e186c4c18601133e10ac4d9871d07ae266c03e89290b9a325c4918d471a922bbc0228e070a0e268c2c786490d1217946a9c5eb0b8239d26a4c99b0c02267c1eb8613134e186c4c184af1aa5351e260871a88570f5c4cd84af0b221a4c4988d52874f0fbc394842b0c0a17fc4d38d490b9a351c4d183a7202e26ca1d3c06b009e01b402887230d7e19243238923027a) (ReplayFast.packedGroup 6 0x175c4bf846d0412017a689c71f1fc933fe562891d1dfd33b62c88d0c99d31c7469e4cdd89220e8c2204cdb803210ec0ed4cd58e3e183c2fb4cbf8d961e4265ac5ff0bed327630185f6992b1a744ec4c75894e1b7a62bc6970dc131567cc88191835103e287840e98731aec3c44c2f86ba0d6c7784c2d821a025a60cc4891ced303e1f385f4980f06dc31c4aaf8abe2aba5eac69d18412eb65968c849697081c1834af9965a21443ba87710a42088c23f8bfa93670b2415649af88be110a4d5c4c3134f3eec3a849a38a8e14fc08180e0933f01642c2499b93b640844eb490b9216282c2aa8a189327263c2a3853f020611942c2498f8912116c25e47db8fb6331a4c5c369130f1b1c3c54983846e1b424bdc04d0022004c00788f0925308d4034c04d00d1244e01882b49203242c3a844758e1a11d23f7c27510591b3e0c487ee800f09d400346cd809a03fc02f45818d9a01e4367457d8afa016c2c048a1863e40d2416c18902e91fbe3b681748f7b09d40ba440b804630e2003c76d000d0e9e4a58ed0873719ec7b742e789363892151c5bf18ad0a3635f8fee85170b1c7e541eb84d629ca09bc1eb026d06761168c7481e305147e740c1827a402a05ac4150916106204dc04d0022003c00988d2811b20b4043408b86d60ad2043c04d001e004c008897280db271c0be8a3680d701345d6406980223c6a02bc55f19bd013e0b285d8809b01344d582c9009d01461958766809f013c02689ab00ae33a4390817516f2262a027c19d131e01344d58d45132618644cd84c3009e26cc7ba8221192a269c3d0899f135e1a4c2af8868809f33b4026c06d00d601a402b8ef1033a263c4cd804f00a201344c1861d010e264c1e290850136175c1e590bd2136052415e89a713461a1c39580c111ee23d45ce8b2d008a314c80d89b309fe1e5c04c828b0ecd021e036806b00d2015c77882bd009a260c05a89af00d201ac03680f10a9206744c7861d011a269c02b8ef10116021c64a82c7133e30b40da81b30e6a26cc0a4816711ee23f43498b9d158a31342f389a31f220c447d640f1833a263c30e80b5135e02344d3806d00d601a402b8ef10116021c4948c95058e267c61681b503661cd44d9814902ce23dc47e88ff0d262cec5ce8ac519f231342f385eb13461c347c8847521360c441d3876a816b266c2af80b511ee2d54036806b00d2015c7788ce51316339c86d40b580da01ac034805700fb3034778404d809a01f44d780b511ee2cec45040b580da01ac03480571d263bc204dc19d168e263a03ec04d00da01ac03480571de20aec0c4819d131e02344d3807d1316026c3cb80b5078a03042eb876702921cd418888f7173a1cda05ac06d00d601a402b8ef10576062404d879704ba264c39a88f7173a394402b85491225026e02b87290fdd0236046808b217a344a03ec2e71366266c19582d5009a01b4035806900ae3bc415d872d11ee23d459d8b2d00fa32d40ce898f21363eb42e98d250a92420203ec6d9136601340c4805700d601b44cf86d500fa268c84d839a80fb1a4c036806b00d2015c77882bb0e5a23d459688fd158a266c3b98c4d182e05b485c404d80da01ac03480571de20aec0c4819d131e1854301872d11ea2cb402689b30daa06744c7899b0c2a269c02b8c530136268c205909b12e10136026819d131e18544d3806d00d601a402b8ef10576180c4cd872d11ee2e745aa818900fa24a41ac87250f7a26bc078828d0cbe373c151865d1346262c3e6826b12020dec18381d7016924060ce898f00da01ac03480571de20aec301899f0e5a23f456289290f161a242d787b1116b17041ec85e48f7b1c941ac819d131e180c30a806b00da340c3cb87bd0ec61e2c84d86d0854701b4035806900ae3bc412e819d131e266c18b8ce50fd20a142a490d113260264044c3c509fd01360ce898f0c06062402b808b011201ac027804d0546061c45a8c2d17a922d60ce898f0c2a015c0c487290fde262c1a6808b01120dfc6d38386854706744c78615134e01b4035806900ae3bc415d899b0e5a23d459680190546264c1e288b513460a34629908b135d22d6136819d131e180c30a806b00da426c2ec813d02760ac439290b4854706744c7806d00d601a402b8ef10576180c39688f71676136c036806b00d2015c7788729033a263c046808707da143c65f8b6a80af0a8c4d58057181e015c15b819d131e022c04381610c3a06d2151c19d131e266c151861915f226bc07888a10ca222142ea804502b624040ce898f1a8a264c02b82b7098630bc30c808d010e01ac4bd85070796104c1dc88b51022261a4bdc19d131e35144c98057056e130c30c899b0e3e1d1c57c879b135e26cc2af909918d1015e0ce898f1336015c6a28af90c320b3c4c989af1142130c4428b2d008a25ec2838b4b07961c7c2fa87470d121e6c62a4b4b833a263c02b8af9135e186407886510baa056c617806b130f061c57e497b833a263c02b861915f226bc07886510baa056c151899b120316446aa8d3680af25ec4d5873511ee23d4596898716aa24044c9899b011602241608359185a0dfc4d7831100ad24064bd89ab033a263c39a88f5165a261c301899f0c3a01ac1e28b4b135e03c432885d902b6061c131890117df0b041ac82ac9697030440b4987833a263c301899f1336)) (q (ReplayFast.packedGroup 6 0x45f48ae849b0c8e45fc30e83c32317461c8b09189969a1daa8b0d16102ea460a8c3d0d7230b0b0414a5183898627928bfc26d00320f24718917ea2bb460413685cf00f201dc00c80150756150c29f80e10982016c02c80ff020203f41e4829b0802102430e849d04b21a243b587a722ea0e2462d82b722ba292c59a8a46a2bb45743b98b351236284c4ee8d4316d5460613685cf00f200646f6860303060f248bfc14700ba07728bec077069a01e41ac826d0b9e006400a8347075618542ff8beb0792016c02e80e10a8615142c3849b098238a48ba81dd0eea051c48d81670f862e4c8b98cb7181627fa8bdc811228945e62cf8542a2ef0f5c1514921924228fa8baca4d149e285c8ad8a30a2e71cac51b4c5b9472289c51b8a0d18b6275a8b4ca0522d2291a8b8ca4f0b2228ba8b7c591144d45b65248591145545ae2f583d713fd45a65278a41145e28e48b2ccff1c0d3ede5248a35147a459434e8fb6a2cf292451a8cb71479459651a83d71401458e0a382a90e3541ce8398a44a2c345845238a4f14962904517872b165e314a8b0d15d20e61cac47b88f516762cb48af877317762b428afca31126a285a839ca3f142641cc516515d94222914515915b8abe34a28acd0570b0212728abc5911459454e0ab9152a2ab1a346dc5153828e17cc38d51519a52350451f514f8abe30128a6c33500bd452e23183c8a293099476d407d80b6004c0078103021a043c03e88f716aa45248a5900b116d01f638b872f056e0a5c03e514b8a92003c00980692292339415582c111c14526087810d0a92003c0098717054a0a5c7788ce5069a22da8a3cfd711e538a602f84371c51451602d805d0689450e2268f62a11f1354847514182c20b3414e513f862e27d289ec16d0d42179a7aac16b1ea9442600891088fb716fc3ed513b84ae182c0d95139899e3ed46a68544a26f438c14d513589fe02644514d979b2e1b7a899c71b04ce09a40194d1187563442898cc5f10d61b7c84a83f2a25f18142fb40c7818e2a12896c26f04da34d2895c6031a2d44a647b88fd16aa317c6e78a8d1e4d449e0dc806ea24b046c135830f1aaa07f40ed512384da01ba890cc1b01931fb4064511f818a2ada58fcb1f223b1d9c19f8b64a2370c5c6df5119807606b288bc179056944561b4836b002513f627e897f015929ae30883e114d5444e49485faa22300dc6e8510f9c6a0e12886c1050251442e20d83a8a213003c00988ea808f0d5c0358046a20f20043e651058d6a1e743c75103887e351a603cc07060d35ee13182c31af5440613182c321b543fe1008258a1fb056c14c50f982c63fbc2ec50f793ca283475289baa1e7093c38250e384d2099c4754fe3844e0962334c46d0f4219a41c2810900be07fc460830a8cd311b4102805f0206404c184822504e2096433481da9fa71a947f14ee19fa63b82756c69d1d59436e0be8db48dff1bfc37a820ca1af0ce419b805ea19f433c2a050d1899e2d6c867c53f01ae433621b805ea197193c492819ca18f135426b88d29bab0ccc6ea50c58c461424165874aa187409c0bb8030a18307f40ee50bd8e4e0da465f4c9b8e3e326a85dc1550bad32de34e8cb7189942e63d08e7c9d0f17dc74385faa1671944628509b878e42360ad85d8a117246c48c88c70ff6421616e86389e7723dc47a8b55165a3b9c8428f3b0d323d7279dcac91e761eac826508591ea2cb477388f716aa2b245c887ab14ca42ec82650818d760042838c0390821074e0e98010a0c716943c84a5f8b7e297a830c14103ba01e471790558bfa17dc30183e6a0a31b2c3c54e31830605dc31244ef89de0d041a18e3089df1c6414d905109de414e5b2876aa0a31c64055829aa0970ca4193805ea08f17641e384ed20871dac81ec3350666017a81dc41f104538c602f8b651c6140d63ca8fcea0471c543648791092e17f25fdc77317222fea810c0e300be0464199901b83960c1a80bc6470c9a08c43588dd8809b0134821500b809a412a7f7c04d20a13f9602690549f9f013481e4fcb809a414a004c04d00112ba60268ae89f4f01347d34b65809a2d927d9c04d1f6539f60268e7c9f1f01347c74b7b809a2dea5b6c04d16d935de0268d769e8301347a04ef5809a3bd273dc04d1cf52f960268be496a301345a84e33809a38ca732c04d1cc9218e02688629c5701347154e45809a3912714c04d1c5100460268010801f01340074013809a004a6b6c04d1ad92b0e0268ac2952701345494dd7809a375a5cdc04d173519fe026867e97d301345f44b4d809a2d325f5c04d17d52a660268a9895d701345754adf809a2b7a571c04d15c500e602680388077013401d4ad7809a2b5a02fc04d00bd29c60268a70952f013454b432183ee0c827cbc4c314bd3e5630486b707c617e27c8c04d00d2003c0098011006617e27b7c04d0ae615bc02f4f1b84120a6a78bc04d00263e526abc04d0b3e16846ab4eff8f163b4e49482b49da301340b08f930bae11ac82847b78f6e2522196c04d065939de2af8e089ca3013430690469c4b013453886489bb301340098f969b6b1c9c1584da786ca0c1c11887909aab04746ec44a387aa128c1fc4d498ade15126a3c64d0c8e08c40ec4d45809a00440078013116d34f611781d89a73013481d87629a6f01343d08e7a9a2f01341e28f650ba6) (ReplayFast.packedGroup 6 0x3c4738033113a213c03585870f021e1c1468649236a3e2c04d81d907ae078c0fc8707003612bc1f9886510d624c445986950d2e2e8a10cc4cf046e0d1c5ad853f1bf20314070843d116e039c02c81011a7a1dac32488f10d1208644758ae91de2463441c89190ee50bce3098cb084331a246fc88e7006200cc44e884f0a7e10f41a3828d0d5e1e0c04d801b0e360f5c12d8f8b095e0fcc43388651a7620e4577893111ba0bcc17685eb0b1e1b7c10c81e90f56197460d51f786de08dc11983ab23ee0474173801323e20f0c30c91fb231225ea8fdc11d23eb003c78b801323ea23ca8fbc36f046e08cc1d5908f23e20f0c30c91f91bf246248fb4df989ae37e400751f9823201bc26b8540a3ef23cc478807311da47d62618d290abe3e2a8f8d1e523e20f228f9cafd1de147c602e8d46a3df23ac2c3900f11d90dbe1a6836ea3d323b480788eaa1132aec8e0853e9ebf003c249842f89ae3d7a1b7d0890b9e0d641b783c5078e10bc30091d195d24592217c36f06b24744217511b93e228fc5258a4522362772217c3c7078a173c1a38ae923d2329c21791e6a3d30d1c30291dea3cf290c5038a49210628ea8efd1dd1a6605d439589ed13e627bc34691da9a6727d452789cb13c2472c69951d9a1ae33061348cc0a3a30d642ff861706de0f1c1e285cf068e47442c38ae9238a1dd448d8b93068e474e3958ca695d3098c1608ae905294746119835503c20dbc1e384cf0b9e14fc89c8d4d092a12248e080d500be3d5c12a837104192c3651f8a03146e271c2df869d07ae00dc5864b0f949a281c4e589e114760f5c6068037161d1b5e4ff89c30dae28ca8e1c7550abe283c6df8a109933290c5278a17140e292451d8c991461466e47b88f516aa2cb43ba916193ea4764527513f942628fc8e88a4a9bc337845274ead89863ab26f0ca43142e2934524914f14610dbe1ac919b0b9e0d1c1d5836f0e2a1c5c3908727054a378489f861d078618548c39160a27f47942a280c522c630d42c38ca70e5623dc47a8839165a1dd44fa8a4f231a27826f0d19b0b9e14fc8ef91e50c2a47a21b7c35506b208cc1b786010c3618640c38afd22c91f9625f849c86df0d642e783470756470c2c3836f0fca479c8b0861d194e1cac89f88f51482293c6f08a46a27f1cac8e988f523b62cb44cd8775227d45861a39160a3cf18148ee81750e56479c4f951ed8da6021a8f3c8f711ea2cec59691e68fcb0eac2e78359238608cc1b785870c2a185c2ff87e50982135426b90c711d623a475688e68fcb47942c383470e36096c2a280c502ea329c3f289f286df161c1a38263008e0b0414a849b091a30d4188836f06e20264383907323a628542618b7ea3a7474c39551c3a336173c11991c30e32135426b91df116e23b447988f111c20c5c8f5c25d1fad470e11991c2a3d30d1c1d591e50c3a45827a1cf4313c1479e8af8175177627a28f2c45d073e0f228f1ca4f1472292c52389df057a2cd28f0c9eb0d2627ba8efd1870582117461a91630a8547764f88a4d000e27728edc8f711ea2d54596877313ea47665218a49223627828ebd0d7053547565218a07149228ec1eb84c30b7e1a2c68351d391ee23d45aa8b2d0ea61dd48e551d1940628b451b8c991489473e0528096994f293451f8a03146e25541eb8ca7054547364f6865313dd472e52186531491472647888f311de456c476519b80ee35348cd51c78b7e3e5a8e2c17513e921ee43d8936a3871c6c2a0853f012647066a6839f00e5325664a89d69e1f3c3c48d51bfa2c646f628884faa37710048dcc39d07cd46de520869d147146d62048463097546ce007801aa3631c8467851af84c62f428d6c59f0a7e46ae26a84d700e546a6808876aa2c7023c8b150739426292c2619072a34f135426b8070a33f01d403c85aa885f2ea48ce4233885e08cc8cc8011045e01ac2e7919e8fcb1cac47b88f510722cb43ba89f50fca27828d2ca05148228e48418a46a333047408c8b5a846710bc00c91990b9e4684119801101ba04742a18d4d086e075c1e486490c06185436a423384e208cc8d1c1d1028d46861b283670021466621785cf2332353411b8357002146763ba877322da1a4c8b74237846e08bc3245199a332467408e801100d608bc8cfc26d028d46762a180d1002201ac11781470e3214fa8ccd1992337047408c8542a3330054008806b01c208bc2a28719028d465e1b583690021465613691870156055c02f516381fe0382217c077069a01e4136842f099e00542e791950926126c3239162a2cb184c30d9164a32b133c6fc84cf00ee01e4136801522c73ed4070805903ba458a8b2c17513c627d44f589ed13d245944f7519393ae27544f089db19fe462a8c8c17513e51ebe51d87af140d463e5278a41196e28e28c6c25d0fc930ce2578c32a317275c4ec8e07139d387e1368ab0885f0d3400c83470756173c70f842f087a10741e486030c3a18541ac826d2315460612e8a5e96ff2dfc395517b8b7e179a8b3c4c31421457650785bf141945462af9150a0df28445b589da9c3f173c1a6807900ee006400a835904da46048ae841d0592016c02e80e10a86161c24d864703ba051c0b3906f0c32186c309916722f60a540ba89e313d627b48c18e1ea2fb283c65b8a0ca2bb0d3403c8359230209b42e783470756)))) (q (q (q (ReplayFast.packedGroup 6 0x495621b9188a46b48d42a152538abe289a928c0e103a6126c2a1524f8c8e08c432650b7802242da725c6c71c95493650a8b6b13bd30563498c14a4970b840b8524980ea1b52923c9ef19ca276a922c6c703921922891c26f224537b66f692438e4636626f6cded1a1e16843bf828d0e4619241168086a47f1e44920853e82bb057414a5153a1ea27520abc26722a6055c91f5241892a353291fc1fd053548f64fa8a4f13c248ee18b82f0a473074c3245237839a1932917c0d101b648bc02f523581b60ad40a0806ea467164467e52318a7e48942a2522f9e4a01ba4bbca2d1426157c4bb522d8d5e2a7e3928a9ea45728e46058a04a4531c64913c7150569489608d9162a447068c1555221965a31c290fc7190e2a48760bf82b4a43709443835219801e038290bc8c10709485690a86930d1a28ca90aca350d3a28f2909c2cf052d484626a91b0a417133c8d852018a8e040c2c251fb89aa466e1358d00a233073c326501f893a004a6fcc68d0ca636e26fbca3f140628dc5228a4b19ee335c7034deb8b3e1b146f54b5984ca47ea10cc34d043117be11b81cf06df1924326843d0da90a9685788f2853f2a641998f408433086423485cf053e08dc1ac8b59054a107427b8f6f099e186c30982370e4217bc643871b1bee32e41b7826f116e001c7784b59803208cc173811d00250a961ac85cf043211a41d582a5099e2d62653c52d0c8e126c36a42a989e2407a152c359053e173c10c8ca7078a13dc7b78237054a37e430b85ef1bee0b1c129919b0e360aa488c51df895e16528cdc26f054e451e01781ac9bf30d1c0ba89e913e226dc4fa89cd05762c82152cc87054a30d2653c5cf08d20eac5accae70c3a1524907496793e233944ee478796b21caa119c4d504651d263d988f286031c6c2d3826900dd0bce3928c868467005c21f8232853f0864180852b053e0ee417987490c021c8464391648f0b1e845f4478193ee282c6548a108e930bcc14f83bf07720064180811d0432173c23483ab0e921e0454c85ab00f207845f48b4d06ea08323c0c0170a920d1c3c2878124151e1600b83470c2e48043c0c54904c6266c6fc474985e60a7c1df8219060215241d5860523fa14ac70042f3853e0bcc180429f8432173c8a383c509ee0a7c3a4860122ca0b1461a4749853e08648a38571078a0c042c385cf08d20d1c3a48ca715d24804395861723351d2614f8219228e15c4180852b068e17fc3028e0123bd0a7e10c91471ede13c41e283010a5615243c087850b3e1c6c8da87870e920a7c38d47878f0e1e047ab8966a39b48248e6875092cf04742c38369232e09bc4b38f8b1e2e32bc00d5147860208642e784690a920eac573841d0c3a18548a3920fa30e47f2906c72b23b947d62618a14a28f0474295854907561e043c2859f0e36096c8fa8f4100120c441378369232e30bc8a38f16a3eb41cc8cc872b11ee2cec5aa8263241231ec50a46f380e247d2180c2190602005c26a86f2a417329c600919923a2482667289db19ee2762902d1dd1a66466400390af13a125de4f889dd062e25da901c5bf04ba3c624bbca1313e2271c4ee809f057209744bb4df9994e02bc6fc51d1a15e28526fccc3505360adc39688f711ea2d545968ce7148228e44aa8a4e93370434087829a8603086423483011bf2480c4cd8601078a173c8e8499b8ae213dc1e285cf0a920d1c9028625240e266c6c35207858630d2902c6050ae20d1c8ef84cf1c01480e6fc82190602173c30b85ff0c260d1c900846915d148060ba89ed13d627c44db89f5139a1a7415d8b329bf3086418084cf1bf1361e51f8a4b145a280c51b8a452236361c6b4518ba316276a8ffca41140a28e47038a46a283435c8a04df986d21c946fc43018b9e0864234854907562b9c20e84010812180c30e861506b20c0454c8be9169a0dd41b9820d23fa0a54117826703c147f68ee91f982ea46664f291831a510c062348301021a02c48c3c263230d0db60a38070860316041aa835706021c64298919886030d542a4834706020dbc1b6899b23b947864f28a17000e27424cdd1e30e5623dc8ed8b5513361d4467291e1239546661b6849d1a8a3bc400391089def1e5c5f447b38f6631ea6fcc30115df0dbc38d45ef80ee01d4577826d1e4a17bc38d4df7839a37dc0084aef82323bdc0374783a1ae416a379c39f04650dbe136826f00e50c061808d4d001e08ce1198546860301dc08c8d4d0a8d0bfe3958c7b14250bce2cf91148467040c08c80e0843308cc1b782190b9e08dc17983bf23320bfc1808f5f00e616aa180c2ff099e08dc55d90d116b601cc0e782f706021924106871b0de617be2f786d485ff133c3c187870f0a192417f871a8f07133c8688b5b039e0c0432487830e350bce1b78237043208cc1a38df915de04747af82f30c320ee48f742f395de04741b782371bf208cc1a391e50c8e126c00982f319612bbe6fc836f046e173c10c8233068e423c55d8aef23f201cc475843723ca107430186151e2e026c00d86931e9947ee196829aa3ef32945b84df986c60862577c5430606193210cd1f7078e46248fb83bf04660f148cc836f046e0eac2e783c704320b9c0078d45068e23c457788eb15d23bc4658861b000d32c600791ee95df47dc8cc836f046e08cc1d585cf077e0f141e3821905ce) (ReplayFast.packedGroup 6 0xeac5f58a370d3a280c8ef8a44a4d707740d280570ed608649359280a50727b44f189eb15db23f434e85bf15d94a0605891e517d6479c90a86250e5623d459687710b0e14fc939c7150e32421a0d2c1a500ae1dac058821924e6133c896c727225a1c6a0d2c1dd00ae1dac05881a50c2e0db4935c3c71699202e03385c3101506963b580b117d61892058c3c31699015e0ee81a50bfe185c30a80570b9e02c41e391871fbf05d44f889ed13c627a44f589f50e560f5c2c8869d24d530ae15d8c2a816307740d285ff0c2a02c402b83ab23ca0f2402d917524fe161c2a18fdf01c149fe92891730e5628fc5018ead1425494647b88f516762cb43b8917f0d3a28e45068935144d45fe5208a29126a283a7efc4d70a7d2bbe03482aa843b194c37041a58432173c0ee8057016249445778605034a0f1c57490b7242a0eac6b281671fbe1cac47e88f510d62b14596877122de45b4626821d24d13f7e51f8a371fbe446a0d2c3c9058e47941458d6522fe069403491ab24621e9c9039145070149f626b906ea4f327bc00389daa3f327b400389d895df08640ee8057016249448fc8625099e1c9c93c8aef23d9481658588e2a3f3189439383ab166e47848c891f9240949e64818727030a01c413782b4a3f3157c0ba89e8816302c430b85ff03ba015c03b8d4d0c2a086493c91f88f5f29345218a3b0e5616fc47e8ac50f5d47e603b8d4d075647e438a8134a3f345d459b8b0d02ea47e493dc9f313d2157c4f25175967e45d2058c05700ee35340ee8219016249e62678134a44f23f44358f02a3e3455c52650b7a3ce29327dac31123852cfe2618a16816301dc6a680750b9e02c430e917f00de135c09a40b1a24601d42e78b3f0c4a0f248bf872700b601bc26b80db012e2cdc0584b3f8b9e0f0c8c391e1232247740ba89cd13da26dc4f489ef0576194c59f41d38fde3bc202bc1d3078e077402b85ff0c2e18542e7918702ea24dc4c489f113c626dc4f489eb13ea1cac2c883d7209223d241fca4d1476281c39583d7107d074e02b8615043247948f886470c9a050435881d3028a489c09a4055887a01520e4c1c904930924106405780ae077410c925124f218941b682c7078e1e9c4ac8381049a094c02f8ddf024e3ed485b5279a4a2077410c86050e4e49cc2678e01066d00b621e802ca4ef16444f45273920647c2878c26321e149460ee85cf07560f1430e83c3230e47848c8817513d2157c8fe434584060d121b6d1e5079247c4323864d249e016c00a925100ee1b5202bc1dd0432015c30186050e4e0db486b82630582117415685f10c8d0db68a283c9099e0cde93b871a80af07742e7821900ae18941638337228a0f24267927b24e60db421e86471c1e14fa1b6d27906d949ee03b80750daa19240fe819d0555015e18883c50c3a0f0c86b91e102ea47748c889b713d2273415d8056a4e709b493952798516003a19bd0d7066e098c903845d246219346a3871502822fc293bccb924bf09b413788b7000e23821b6c36d03a607f492f436d8c9224a41b686d4843b28cc4ff8ba5043949d62a085450b3e3532936c26f00e148d64f189e9152a27aa90fc9cf13aa2a544eb506f8e321c5415a8069243e00c2830c7912482150a0eecef703b907c637381f10dbd25de5058b6b13a9077610c81dd0b423cac830924324da1c5438c84cf12ee1e4254ec2f105da086c0e249778d12173c10c83ab246a18741e19187153a25dc5254a9d8e5623dc59d9187249a2a7439588fd158a317c47b8b9d16aa2cec922906f1dda49dc49a92750bd6283293bc9e914160c5c5ed5275926a279418b8add127e279450689bb19ca43d41ec82bf08b23d8a91ac21923ca48d4326526d8e4a49b2937c3d70bd549b60ee9265a2461c6a922c9d1126a2752830c5a100ea01dc2e78d4d0a7e1c5438c84cf09ae1e4403786d10c0617c41e4814700ba4182795c5a100ee086400e87151e56150422e8d4d0d5e48ba8ddc00f01aa491402f515b8d5e1e3a0eec72503b90e5e39584af072d077693281dd099e456c53783c504321c6c936926f0efe46ec91c8ded0c4a49ce1379271858e25d2937c4cf14de1e4492189291aca1892936cd0f0f1a1e2c2c386890d8e003c6ab8011013641dc473526b926223d2932c1dd099e456c53791b50b9e1abc91c864924d649945ad877b0e0e095412881d8a4cb1abc324923924c64994719526ba2b61abc10c879d0f15377e0808ddea47f06941bf51bf8efe0e128adc1dd078a133c8df913883bb08641d5923f09821c5426b81dd0052456c3639239234d456e78b80111f1625ec8ad88f283bb135c1d581dd0b3e1bcc90f8010a2a3283460589f683bb135c38c87150982173c1d58791003a1a2492090730a861cac8b180e111ee23f402d805916762d5456283c923ae180c93386d103ba46b40a3816722a228e492dd17b1481454683792692386454492d89e4a4d328a45458a26a4cf1c6471791a6a47f1c9491f50078216401a932d2452431498e02c80d524bf01c40ec523fa47e29bc92e861d24be1c6a5bfc09f16fd498673f8998a4bf321c136826f11c223c447988ef116e23b445c82bb0fd149768f291f1249e004291fc21907562ac438b923f0b3e35342a2809304da1bce2cf86f311e1496e18b89d0a4b33534920859f0f1d495e0438e2d12e5)) (q (ReplayFast.packedGroup 6 0x38bc368502f89ae1c6438a8912a047161c67e4de1a0ae244a6cdc07100e601bc8f640b189ae133c26082a9075649746cd9043099e180c1e4805d23ca18142ff85cf00ae08641d590572046133c38c84c120e61cac47b88fd167621ac8bf8f6d0f4e37840588311060e074412c8381056e40bc3468a1120c234a2817c72b11ea2cb43b8916d0e5623f462f88f716aa1644517894713f6282c4df8cf70ca615a481740b18e5623d459688f716aa02c48308dbf18a628ba830cb951421408e38c871520c245e46d29023234545e638c871522f20c3c0a385390be21e42795c8c70c71366e82184d7099e13041d591c9099e0aa48218d9b23ca130402b83ab20ae494430b8f2b22ea316c93f91f10e5623dc47a8b3b165a45fc246c69d18421232795c4cf1b360f2423185cf0e321c5402b82191e5600743ce859f2469494689f872b11ee23f459d886b22fe1d249288a0d1422420c4fb52518e5623dc59d8d29126a2e540d2908313f5410e86e80569b37133c02b83c32086173c02b8219080210241e1861509ae13041d591c90e320eac6cd91752502415c83991d50e56161c92851d58a86456406e91d4a5031c6429e8309061e07f4936c32900bd366e38c87151b3614dc29c9057061245e41874d9b8e321c545568d9b0a86499e06b805f20370c9c80d525d91da23cc5bf88e09fcb072c02f4d9b8e32490429e836d83ae0c3a154c057043209941b682a908d213dc7b7832d1b362d62154c2a906da3f9402b84f50b9e0f1c5ac4fe586da133c700805706da133c10c90e909f602ac054925d099e09942e783c5078e185c7198fe5065a078c15b83070396073c47688e7109e227447888ef2112234c45c88e90b0e1cd42df803711fa2e4c4358ac51596128c89e87aaa4bb09942e783c5078e3f94196805f056e0c1c0e781cb11da239c47888ef11a6006c47484af0d16194c7d1436d80ae099410c836d08d20cb42e78b8b0536266c92cc0df015d494e5258a4f14722bb65208a0515da1caa922c55f141d418606e85a120c148d600891a31c5e089c383521f9f520a8a1b6c21916d20db28bcc2fd03a241848bc921ea12728d45068a3320cb06946a04cd799ae36fa1b6c5cf00ae08641b6842f20ca180c84951a3a346004290fc5a1002141962e7805704320db421790650c2a424e1e4805b2125475600881d102fe051a849c265064a424a8a0c6af1c51419602b821906da10bc8328d630c4944de82b80732123191c92786d4a0cb173c1e1832d16b22e2c06b80ae86db099422e832d0b9e0c1c5c58b5901be1b340e781cb23810cde0c282ac855308645b44157a3aa285a02bc36d02ae015c30d82a9066d37b62679231227235346ccc07722c51cfe39f82ae866f133c390833686db08645b4805682af015c30c86010c26173c154841d15ce0db402d861915ce366430c91e502ae173c1678299212248c26ccc6010c324592154c0570c020aa25dbc2c919d10aa602b8d99099e086438e871b0f362edc3cd82a90e8637b40ab8ddf0a8940ce136826f00353d5e13688f09bdb1c7439e87430f1a1e2c92c85a10b3e1b1c5774d9980ae1c7410c85cf0c26186420e8ae723ca016c0ab871b0f361e343c585a10b3e499c92e86d09b2f06945064c2b8e860aba5caca470abe28aa0d2d2531471055e38c8545026a34c202bc5cf00ae055c2b88ae70c3a06942b88549075647f42349186834b3bdc0abc05708d2173c0d286030c0a2b9c27b81571eae055c0d285ff00ae180c57384f70c0a11a42a485cf172a05d48e289e313d241944f74b95a3b2435c8eb913704ce23bc47390650035055e0d285ff00ae180c57384f708d215242e782190e4636640ab89f1149629145018a2d185628fc88d84af13ba194c4878eb518be161c6cb41578432015c0d2860315ce36642ff8f6f09ee181423485490b9e055c39588f711fa2d544358b952412491c60289ec972b0eac4e48a47172a28ba6ccc7231b321afc4b641578e46133c2ff91d92266055c6f688f116a7006c2cacc0511d106960d2805708d2173c1d585950c2a185c57384f716a63d5e4f88175185747648eb826711d92d4e7b7854903c61cac47b88fd11ea23fc5aa886b165a33e47b6918702ea471449b89e313e627a44f587551842164435490328b2b069402b846907562d4c51b8a4d148a1a4c6158a03145a12bc5168595140530ae2e7861d230e4772246c9fb144e28a44df89d50b7e30aa0d2c21900ae06941e284f7099e11a42a483ab091a3d5c392801d0e36355c136926c9eaf28dc50183d7145a292c3128a45095e0fcc4338b552282259a246c21900ae06941e28f6f0ae615245a9872b11ee23f45aa8ac5091a1a243578f5719ce466651c8a0516fa29027abc2550f3a46641c2448d8f3a3d5c3c7848d2369466671a90a496a7015c0d283c509ee11a41d586250a92450439588f711fa2d544358749248e1d5490f831724691d2651c8a47145e2a5450241a588d215242e783ab0b0a06945258a1318f6350c48689671336099c0eec26911d90696087810d0a92466439591d111ee2cec5aa8ce5248a266c14e826704d20adc3a440b18e5634a447b8b531429015e0ee80570ed6069405885ff0c0a0cec8ee91c524d705d493c91f9136e27a44e6868d23bf0aec91940b183ba069402b876b016249ac5168a4d147e) (ReplayFast.packedGroup 6 0xbfc83980b11bc6467c1d5821908d2077c00c90b5077245d40f085cf153214ac2a48b4d041a094c31291799c0247f28baca990a5e2e0a566c333159941ce5f58de3a16a0bfc05885490756378c80dd07323a2406c39588f716762d5467b917e9bc742d417f81df0b0e45d42cf85a1236a378a8bac3ab077217fc8e450b5877e077a70ac52f1ede2e0e1358fa485ff077c00c80b10a5a11a42a483ab14ba2a24016924f0d12004c2d08e1505fe351c060805903fa16145c19091075618149074b8397061d9217fc5a10b0e15240e78a9922ea1dc448d8d4317260bfa70ac1df016214b4927802d0026168408b8a8904323dbc2b881fd03f238543d383849c2b077c058852d249e00b40098a891ede07e40fe811704322e0c1c24d3384e2072c18741df8162086402b826b08d214bc805852b0e3502c605884d5073e14fc058839f17b6077c10c8d331c2a42d28a0c71d0f360e147edcfdb0f15385626a9275002e1e6c1648e14a16b34cc058839f17b6077c10c919f1f13006430d8601030e0ee48b287211f114146132871aa02f49145144249a096092402f4f8184a20e1270acddf1c2934ce058921103bf02c41cf84d503be14fa123c2c7247e2fc20efc0b1073e135400b824703be151409a91a883bf091c058839f04322f6c6998f8103bd4046391905083bf13541cf81350b3e004c00c80170a8a385402c81df01fa404480b839d07720bec3125017834e09348df4f819a66167c8da80b109aa0e7c09a8de39562004a699c0b1073e091c5ed8d329a971c9c6a54de184ae0b1c1bf4d3389aa161c1d583b9077e37848ea86051bc629347008d329bc7380490692791bc647e20d3c24d06fe069c11c42fb8e461b2c6a54247848e0cac17d47079f0227fa17dc76b048f02c41cf8bdb09aa151406b8135202e167c00991b5073a0eac2e783b9077e0ef402f81c70e0e091c55387230d960bec2fe8227844e0832123d0730e5623dc59d917f16aa4944312874122ce091c6df831104191c1e0e385cf0d7a092c383820d0ef60bec38d5017816247ec80b5079865a0c1a832c7a7242d40d61938248a037284483090ae8493071c124501781620e7c5ed83ab07720efc8ea4f81941e28cc717c4c3181538a6825820c9bc30eac1dc83bf0bfe47526c8c91b0b7e47da5edc4d5026a0154927801295b333fc5b842a9a362015a058c057055202c48d846d7a28238a46389108872f09c46c842a997b61b5c56c80b100ae08641d585cf00aa0aa430b861d1bc240d422e90350a760db41cb810ba06a14ec1b680550b0e0be418781cf00be042c04b88ed11a6006c47590030d2633f217cc27305f201c485a4de1a02e1bcc1cbd01b11de23b4469801b072e239a379c587212214ec184871704e623b400d88eb20063782154c5cf17b61b5c05880570552086471786f31f02405e13881d71b4a051a7c0cf810b0e405c29d8aaaa02f10bc09a8647202e23b447088eb0d123eda7c0c6af0c8e14ec55b46f38dae38bc7d680b100aa173c5ed858715b2015c1548219075618941e286f3212214ec184836d0e2e3e02717cbdb0dae02c402b8219206a117413590350a7638ba81ac54505fa19321b6c27106d938be18781cf24d91bce2d0901b0de609c4717501b8b4209cc06f8fed1ebd38be7228e2f00212f6e02b86d70162433c0e7821915021b5c02b80b1064e433a587c177055a06ac0a34b0da42a1dc2558c6bd0f3a486a36bcad90162015c15483ab0b9e40d413890650c2e1854558901b0ed60c4419983351c6645e48f285870a8a0bf40a38167161e2c3439588f711fa2cec43586d7196e45f45ed89d6a0372b642e7903520ca2ac430a8057016209c410c90791dd2151480d80d7075638cc8eac587239349fc8ba507984e2406c8bc4ab180ae02c4558506580ae02c481a8ad90432419486e85cf075641e430e915922f2161c774854501ae017c1e3927f216d45e629f854108ba45a606b805ea2b309c47188c98a0f309c431283c320f23ba49338544a0f309c49338540a0cb015c0589035156309c455850358b9e2b640588057055208641d590890b0e3ba42178545026a23b447088d311d2035c80190650c2e185445c88e7206a3b34475503591da16fc44e884f0b0e40d471d88f111de1cbc1eb86f311fa23fc5c98c911c662b1467c8d730996078c2f48ec920f21f32832c05701624224774842f11da086480188e915b2234c2c39065003623ac3458cfca00700c480150658162015c8448ad9075649d42d080df01ae23b400d88d311d2420c47383c507861bcc676805ea08703741874f819f0209cc38d4f8191da238400d88eb11723e047dbc2bb19f937867c08cfc99a731cc3468cd299db0ccc3b54c998396051a56cc0570162466a3ebc71704e2366a058c4cf0162135c38c871500ae086430c91e51bc202c438c871504321f5c39f87628faf02c426785cf083a118c300861907d24794309805704320eac81787d7099e1c642608c9922d248548498ced20862b6406e83090a860c3c1888587036e1d247db4ced93fe28f46768a2895b32b6418884c1099e45a464c92150e32410c8ea85870a723edc18781b70e912b6638c83091b4a14e48ac91a28faf184c2e787190e2a1e6c3eb47498ca62b646df47418e921d048ff5043a2ba16fc51a906514711f5e3c687d70b3e))) (q (q (ReplayFast.packedGroup 6 0x341c88480dd06c20db40ef46d78432341c0d8861700ae2e0c36b8d9101ba04741b6818712de2e2c76c85d892df04740efc5d91246077c0b246d797060864683861700ae25bc13285d902c6056c0c386d7023a355476cc28f05551b5e2c38d070362004c00791ef068e1cac47a8b2d0dae035c1978b8a92df341c0d8896f1512192432686890a763b6408e826b061d3b662c38011001e3bc47db88b89707086468381b10c2e015c5c18d911db239de13285d902c6056c73b4ed98362341c6c885d901ba248c5448ed902ca0d841b64ed9840e0564186827311d936460078f169707086430a861700ae2e0c2ec816302b609946c88e779cee3ab626a84d700dd39de06e871b219e151c21b836120153646683818704ca06c436c809b12f6004c007889d1172239c1eb872b11ee23f447a8b3b10d62cb40228f5b1cee130438a84cf1816364447985910d523b843df888312a2354273bc0130e36433c03e8f8b0b221b5a5c1c2191a0e06c430b80570e562e0c2ec4d91983e2cc25c1c9230c9219343448b31068e36445c180dd0e320c3a5c1c4371246364406e8541170639ae80985849b23248c0088165040e2a02683c6b31cd52d2e5a58164836310f40d84c97869e3e02418c72b11fa23d45628b2d008a1dc45ec869d1342253c4ff89c3079e0f5c64b8c0a8a570c74418448d863a1d5210cc6150c2e015c295848d149a293c39588f716aa1ebc0b384cf20ea09ac2a48f6f0eaa0c441a682190569123629584cf0c2a185c02b848d20ea3dbc0b185d8891b123467aca37140628fc516869d197f3644610448da4a61cac47b88f516aa2cb4246899d129628cc4eb916f144e1dc43e5c6a50f95123639588f5008a2cb447e8ac5091a26844a789ff138628a42c883d71eb6302c1e78c978e1a3f0262dcfa51edd2e0e5ad830b040e3dba295c6150c2e14ac4cfc32504ca0d34160905d14da496414b4707845a0aaa295d2530a56285c5268a3113c22cfc73b452b98b61c1c29547418d3a341a383c72b11ea01142468a290b221c1a246c72b11ea2cb424646ff887201ca37ec439002517ce02e899e8a57284c5018a3f23e23ab224ec54708be0cb4204cb8b061a08bc0ed42a58e36176426a815b11d9086638b85d9069a058c64b41df840e0c2a058ca37054628fa02bc2490c020a940ef821904921c8c3c68797043209240ef82a524861c8c3c892410d92007465f80b10a920eac2048057077e406a204c60308d2152467a840115ce133c2a3871b01ba09c44bd8b531e2d100626a801301ba151a152c0b1054a15c4124840100ae13542a483ab0c0a45e2200c21901620a9454c840123360922154ca0714623fe452442a583be02c410c82a5099e3dbc1df8057055214d47c481cf17050aa605882a504920efc02b84cf1ede17fc2e781df0a92151c88c80df0fae1c6c2f98c9911e22d4c47642a58492181430180b108d215241d583c909aa47ec8bc4249854a14ac1528ef70492015c00b80b1054a15dc1cf84d503be151c070807500ee2a641dc80190b9e11a45f58b4d0c4a42441298ed8854b092402b839f09aa0aa40ef8741016109262e782a903be02c4234821904920a9430c841d1cce479426a879324010a961248ef70549100638c85331f490cce50584af13ed09262e782a9016211a412492110839092619985cf0552077c05884690a9208641528a990aee092424e840108120ee417c8581203e0ee41d58cf50dfd12768f283c9097e446426a839d0b02151c24e80dd00250a9615481df016211a42a4821907561bf402f80d7021e404c184871904e209cc2a391c1087e10f40ea806f0549407e24e85310a6a3e2237fc2a501ba34cc03742a59e2e004415246fd855202c4234899e8667173c15481df016211a430a91e5079213541ce85470206037402f907906663d0437e86f1203e1bfa83cc2a90c2a4794058846903be0f2426a87418a8e040c3a05073a2f645aa3a0c4690b090aa63a084cf055137de2c083e9093a4424008809b1f16485400d88e711d216fc56c4c0596b209940fd907894bb1abc52e4741816215c47b784cf03be11a42a4821907560f141df8057180a41cc3a08f891bee037c39588f716aa2d4c13881cb19ce0c1a839cf6f039e446429a8226980b086460281df1d9b1c9400e4c059d9a02c42b88f6f099e077c2a482190756173c1e283bf00ae0be48ac8f8901be006c4748df7180a1d0217cd119039e14d421e8d331f4a0be4185501f838e407a7c4c5471a663e9413991c09d9b02c47b784690432173c1df80571d9a38a25c1cf6f0c9a14d45c14e2984aa38a2766c3bf1ede133c23481cb039e33c480580df11da234c47488ef11d6400c701c5911d99378e0fe864c97cb0ae452b4227a0960c2a0efc1df0a56089a5eecbdd18f50bfe4f189e913ca2c044f54227816211a410c81df05fe42d42c2810f02120164113861b22810aa61df82a88a571e845f242ff844e077c058852d0a5611a410c86010c32383c8cf864705fe0f248d88f8885ff02c42978219077e3dbc02b8d331f4a09cc70142278c26077a0f0cba91619077e83980b11bc62a6485a82ff03be0e742c3854904320eac2e783b903c2167c2d08013215e1c8c36590110bfa1d7c1168226a15f42bc5168a13146e29145808a02a15f42bc5088a0f13ee282c6198a0c83c3) (ReplayFast.packedGroup 6 0x33dc1ec8c3e84230d34135853f0e2a0ad40b39157196d078603e853d04d60d342f7868708da118432882d50dae161c0f082108daf10bc1a6826b0a8614fc06e871509aa41bc8d582b502ce3694188872b11ee2d543a99171231d17be19381ff060d0c0e29e807d0c4a0d342f790b70d0e11842368467193209ac181853f0e2a1354587902e860710bc13585430a7e037438a84d50606445c6fb45ef83fe082c2f74211949e08444f045ef84d60c1c85b8347242a3be229ec07d0cf62b0c29bc0d7088f412c17bc26b17950bd67b78b5a847328140efc9f70abe27ea085c07d06c6015c2ec810b02b6058c17a861500fa0c941328409060e037c06b81db088e017c8d380710866077a085c0570bb2185c03e810b0f3a05944918363027609c418780dd047200442cf82f684731af41288238888f1bfc8d643358b3e30e217ac07d0f3a0bd217cc3d714090bde35d878e85eb015c2ec807d05ea058c0ad832504ca10242978353060e1e3c35e81da85eb185c03e89230216059413882f5021e017c1a98465061e2ac429780dd21021e3a17ac27114e5042e30b892300fa081c0f5407d80ae01f408585d9088e05a417a853b05ee2a647d6833500be10dc217913685ef081c2f782f91f590bd630b86f1053f248c3244169853e1d8a085c10b0a7a05a430e90b682d301f402b85d9088e248c13590dd1532081c0b4410b80fa015c2ec810b02be1bca085c2f500fa015c2ec84470a7a189449190dd1532081c0ac8537021623b217ac07d00ae176429e92150dae057c0d181ab15321dac15582f705ea1d242c38cbc8e9340942a046d780fa015c2ec853d0c4a1b5c0ac86f39532437236bc5d9088e248c90a8165040e14dc08588b911de477c470410b92460594103853709aa29a40858351069e004a29ecbeb00f914de139907c888f43a40b18a9883cb09ac18641df87d60ea2085c165040e248c540407d80ae077c0f284470a6e01f429d88eb09ae1d24016810b046e0474884453b89aa127229bc537005a042c11b811d1b21111e138905703ae111c21b843d0c92056402f86d501ae08dc1b645378a6e135426b88ec8a6f12743a488ec80fb07940ef80570a6e09942ec816102c6056c4b0853d093a01f42c3802d212210dc296853b065a413c6aa8b8b1ebe0d1c8f4453d89aa135c863913700361cac21b853d0d2623d41968b2d21622e2a03ec49d0e921c6c3dd90cf226e01cc03780711ede10dc03e85848a6f07940ef86d7005a424421f810b068e08dc08e80111961042e0169091087e14ec29b852d086e0db408586f28daf1b5c39547bb893a1d2489b88f1086e10f413881d70f76051a36bc1e503be015c47a8b2d0bb21b5c26a84d7226e10f429e88bb03ae0db432482370da922ee26a84d7226e10f438c871500e2234c00d86d50d2619243b98923068e421a36bc05703be07942ec88f5165a12743a491370dae10dc21e81d70f77056432490cf00be1b5411b90128e9309cc06f881b1576151c2f78437185a017a36bc057093a01cc038913711a6006c36a84370d2619243b981cf12460d1c867805f0356043c0848958893b10fc1d4864709324242223d05703ae051c21e8649046a1b520f2c1df03ca293c16a8a4d0422278402b85d902c2272c3958a431476292434585bf2396257c4d888f711fa2d544638c5f158a33dc6df8e190c72120c2f380fb08963152108ca431476292434585bf2396257c4d88bfd16aa231c67b8dbf151a386431c80fb08961f4441088291f322a2c5628ca511fa237439686e10576084412042a591761dca0f2c6d703be485416a80570a2617640b082a50b0e2c3448d8919123a32945c988c718be1cac51b89c7148a292c51f80b10b5e194c2df8cd30c6e18e436f81e508e6111c1ca87ba854b1b5c02b85d902b6058c13281df0e9229145258a3f0ca6127438a84d705491276525899f11da3c5c4cf88ed04ca152424e85350ea20ea448683cb194a02c23a4d2150e92244a7c0cf6f09fd267e13280df093a2aea489c15b04ca267c38a84d509ae244a4cfc1610c4a056c132881b14d2058c4cf85410a7e035c06e805f086601c40ed8307051e2bba4cfcf6f133d1d261a38f4c8daf1d2430e81df242a326436b83471df31dcc48d8b9323a532662c38b0d123632945c9872b146e280c5228e07147d1b5e13587490c3a077c02b86d7193217640aa8ef9157623b426a8f178a8214fc06b843300bd3be67b7913e9dc3400429f46d78e9218740ef8c990dae0554770830f060e037c06b831100be49c426a8ef923493b860ed91a70e363b842a0854708be402a77cc4330a7e15243c34ee183b60bf411290649cef29046638a4699331d2402b815f0bb1206e06f8abb1f4a0c242a38f6f021e117c2c24749869a1b5c02b81df19320594138812b002a248c90a82d5060e0c3c18881011db239dc4d48a37138e29145258a3f1b7e194c2df890d120e36243a48ca5165a08fc11e81c301622c3440d8f849cef0c4473b4ed9899e3dbc77c4e77a42a39dc4e489df057645c467e4e778e5623dc5aa8755238641846df8a289933248c1038b83869a2a02534ca6900e51b5e02b85d884330c9c6d28c9883bf015c30b861504321b5c51d8a4d140e077c2c3872b07ae23d4022893118161a242608b3f12df25b483a41df8362341c8848e770362)) (q (ReplayFast.packedGroup 6 0x19742ec8a8f02aa057c07390cd1a8d1b5e2a381031f650dbe0f082eb13e2001c4ee82c105d601240f089f1000e277413182d9049218b429d85d902c6056c6a388ed05df10dc26b87af00bd0b661758a370092291452581e1147e0b6430e8a031b0e058413182c3052a0c4466b8e0685b301241758a4b03c227c400389dd04c6271c5228a3f0ca628dc2df869305820b6448c8b55118e33dc6df86370a920c44845841b052e130491842d9948a28fc51b85bf0d2626a44ab87731dce3d6c16c88bd0b5e3ea405842d996aa231c16c8dbe838b27c45258a451352255c88d89dd12ce2b2431390f5231a1b5c22c865101de06dc324864d0fa210f441086d5041e0712175c2eb04c6012412482ef05861bc41b7872a8de305847c785d886df23f456288f716aa058487883110c3a09245e991fe85df0bbc17581e100921894395873904c609241b786890de214ec2ec86490c8e058c0ad80c1086e017c03880a50f050dbe47a8b2d0ee60d1c13182c10c5a0dbc155473991ea2cb447e8ac5242a08441a4883112b626b451c89c90e722902418c8f5165a2c341a4921507de20c441d88f716aa23f462f8eed11ea2cb43a886df08ee11442d68a7b1fc120ee3298591145120c690a88fd158a26944a989c5146a28f439cc5af243d0bbe0f0804905de187439c42ef83c201244db8c4913d627bc34982ee8de3173433891868c5b17343388fee893b11dc24088dd194a0a8a175c1e100920bac30e81750c3a12721b7c9610de205fc1b7449da4f227ac34989b7139a0aec39682ef91ea2cb461089e885d71cac0f0804905de189439c818905d60d1c3169273093918b647a8b2d135a28e45028a470d263d6c31642eb91ea2cb43b982eb04ba3d1224ec24903c2012417786250e7223d459688f7093a1dc47a282bd10ad12761a388f716aa06242c3876f093a20ec87a8ce510ae19442a482b70bb214fc2a0815502be10dc4188974907726144eb883b139d215e5ce8b5521ea2bc43288abe8e7306244f1872b13de27ac349898911fa23d45628b2d0ee61dc41eb8b710b3617ac2e1821f20bd1276847849d0a921ce241dc59b0c5920c606a805e85d723d459687731e8a3adc47b8b5517260c5c87a865105d50bbe0f0804905de18743dd872b0c3a485447b88fd16622d545628347231647fc87a8651034709242ec81a31ac9091e07e8246900f0bd47b783f48f77278c4f589ef210627b2177d19102ea47e493c8653242a24dc4c489eb136e27342df82bb0e5a3e8c47b88fd23b62d545628dbf19ee44f422888a08093078412480490cce0bbc40385d902c6056c6a38437087e017c87187bb11d5201e52789f50c2e199c12489e104ba0c5c2ec8a4d1396278415d8149100d0bbe024866703c2092417785d902c6056c6a38437087e017c41888ed09ae09a43d7483184920bbc02486670bb2058c0f0815b1a8e10dc02f843f0c2e098c41887bb117120c615f826302c6199c0ad8d47086e017c21f872d10622cc434486490182498c8d391cf00e120c613186671a8e10dc02f843f03620d1c3dd880b80de01c41608aee8f77135c3d7c0d5239d1d2626b8d1e8dff133c0558f8085df078430b82ef23b9090e3df8883048512d63da88a885d720ec48d82eb0ee606dc69742ef83c2012433386150c2e092417784b513821fbc4eb44b58e5623d459688f710722d5428984b5130227244dc89b5062e339412e8f5b0c5a1a2432481b70dae0bc479f80ef1c9d18b61eb88fd158a2cc45b885eb0692202a25ac72b096a18b2378c14112c11b5e18b825d05d518b647e88f5158a2cb43f789851266273c1eb8b711eb6354a177c9371312278c4f589b7139a0bbc25ac68912e10bbe15d872d11ea2cb47ad88fd158a0f5c6a98b7084870fdc1fc844f0969012636b81e10c2a185c36c80491362257c51d8a4d13ea293c52189cb140e1ebc0b6872b11ee23f45aa883916ce2b145be869f0de2090c3aa875308b2196c31682ef0de703bc411424384c60c4418c82c1052a05244d882428de30d1c0b382c10555012630a804914722bb4525456b96522df2024c6d703c218540248cf485b30c6418d82d91e023a52024c72b0c2a185c47e8ac5009227044e191771371012630a928311fe33e447a8045165a23f443588f710722d5430b86d9009227f4519856b0d461a9437887550ea6116432d862d0de60bbc07783a68de71a8c4a5899d0ede3cfc74a8fd3079e215c2b4856510fe0ed44a88f028de31bc48b787748de30c6c18c894b133a1dbc74a8ec9144d15ae8b7877080934a0c47a8b2d11fa2b1443588f710722d5428986f11342253c4ff83d71eb620c42c886ff0eaa1d4c22c86f30d521dbc3df8883114e23444a8866107e601247d5856b0e1e0eb47e046f385821bca37fc9ff134223f45b3826306220c64160829502921bcc354824380ce20a41218e388de723d459688fd158a1dcc83983471b011bc634e82a3189a1dc42408b7d07b224ec4c68e748493172c12446d783c2185c30a8fde83c301f40f085378ce214dc7d941e180fa17340f082c10fbd14f68b88b0c8607133c6434211a42a1dca0f0c53d00fa172c32883030c3a09ac1a685ef0d0e016c222846108da10bc76c81e112ae26a451b8a45149a292c51f89c7142608442c38efb19a632dc48d8919047e05ac6528b550162) (ReplayFast.packedGroup 6 0x141a11cd0610472365c7038f809bd71d4432885d902c24732470c1090206047a2e6d239237601c20d3c625049a092455985850212040c08781a706fe151c32290a886e70044007895111c101ae3c4879106ba0d6c1ba83731fbe01ac008800f0b9a451a25fc079087a2494327864703b219c400c83e9897e0fa46f54e178b7e385a800c54920023dba817c5731ede3ecc78481fb0c9140063a886510bb2058c8e64925887a24927d5c72512dd3e2626a927c956710dc5594f85858e448c1564f5f86b63d7a79ac25306fd3b6650a8c1313bd25be1ac87908217042c7d549138d7a0d6c3c746f586d63642085c04920023e242c3859f0b42042c39588f5008a244c37a8f84922718543338f3512263b62085c0490c2a0924267896f02162b0c288897e8deb1bd40854f89a0023e24024502586ce01bc40dc4d71035400602490010c2a16842cf85870e5623d402288fd158a2a7c34486bd001e026c00880131946239a4b7c4cf0d5e25ba800c04920023b32175c2eb16b5406e0b18f6f20e9400602490010492185439588fd158a406c392836b06d20cd43c4800f01360044009868911d22df4473501f9de20c5c6a2501b8d5e199c7ef50018f3a01227f0cb5b1fba04648b14fdf846e192406085d89f832a64340903e9e6b341c37a8dd701ae3cd27dbc27318b533d621e8cf49f5701247d58ecd1f16355a7d5c35900913e9e392836b06d20cd46c84f8f8f3a42927c5c6bd153d3ade1a98eb694f7267453d898c9dff1c9477f4f8986c63b327c2c3630e4a09ac77f4c5b8a5e316a7c0d01714812ab63928aac98c348640098c609ebf0dac4bd4f5b84ba44d27a5cc0121e93cd67f687171ab93c761b288eb00e13c5e392898a9e03133c2a0916309fd2f6e21f8bda8dff016437f4ed9801e004c76c4ef98e2e0a5a76cc09b11e638bc4734eb78e4a1e2a727c35d0b421e3a4b1c4d512c539165c788c89c3348c47ee4a9794e215dc54b87669bef130c6974d87931e12f424786469b031c446554d53857a2732697ce691a31347e2ba87628dab125436a4cf5924a22a266bc31121e132e618882f69963135426b90c2820b0414083829699330af44f04c5584c21ea261fc12f1e2530e6138830c985b0f6c3d54be9823a3c7245cc8b906112f2e1178308971709743ee4b3180263e2a594c9e904ba2752587c59113f52bb604280810b792afe1a38d64950309b48724a7b810a01fc1eb83f88f07412c3c14a738ea243d493d46cd9ede0bd429f84370d9a3f724cfc019220525c6267907492b327a467289d482a7054c0e6820c91c322dc67288e092a323cc2af88ee925b09cc04b49139a0e0042475c2711c89206e139881a91771a9c1ed85e491730d841af8d9091533dbc86848a7830e0aaa43fd04b069a09ac3c1483f801e376241dc7831baa4532418cfa70ed51f562ef85068f5f21fc259478386120c1c06b875d839e017a39cca99219d1bce22b87508de30c7c856453b86561da21fad13d0b5e3ea21eac047166d0b7615d872d10ae23da123c047055d02c602e90f880fb27ac34e89ec809302c40248249048e19bc03e85d9034614ec8e242478092091c058804917d6292451d8a430d1628c452689b105ba47140c4861d140e12bc39588fd18be2b1415481f1198e2a2c1ea82130fa907160548fdc8347068c0e240b18092092416e80b10cde17641fa853b13e20dbc0ba43f584920124058866f0bb20b741fa853b82aa057c6a38a9924a90fd61248049016219bc2ec82dd06de248c3268437231215242b891e102ea27348c18e0886df0cec0e2c16315323eb20d1c2070cde056c7d384371a8d02c616e81c50a2648540d18a37148a27c451f85bf145a0dbc0c4861d140612bc1fa891b1232247465288c718be02c46268e970dce07c41e883d504260904412880510e205c421381c10c7d0fd68f88b0c86df068c024824705ba47720d1c0490346091e13182c106760a542e6816315321daa0d1c36f038a01245d48be90c3a48541088b0d068e161c0d1865116ca1d6c3ae824708361cac47b88fd118e317c1fa86370b7e27f451a8c51144d091e29f85430e2a1c6412343f5947a28a45d286de86df071416e926a85df314c4f442eb899e0fd216ec04900fa2d9406b88fa83c3232c48e41c597d601261248049038a293416e861d03c2098c16186f123cd07860e282dd0c3a293c0f089f5009229245268a3b12be26c412489e105d6097439588f711ea2d5441c8ac921ea3394328865d0a9242a429d8cb905de1a2434b86950c9206dc379923c85df281c51d83d7107e24c40b3858705560ac41a387151e6a463216ec1c503c2012452682dd238a0b0413182490c5a14ec2ec816302b6351c17788ea85bb272c52789f5149228ec52191cb05d61a2c13182c106de2d546df8cf70622152416e829686df1a2c45e836f22f50b762df88c70c6e18e420d82dd2462130472a436f91b623dc10e818d0e650bae600916085b315a42b38c1a838b092416c836f038a098c0f6c2c30de10716175836f0c3a280c51b8049148a1a4c0f082c707ae07b448d8919194a2d5441c8b710bd6170c0b381c5068e0aaa0f6c2eb06de28dc1248049149607844f88a450d260b644ee81891352255c3b98ee71eb63cfc03388290e720c5c12e8753125a2434120882f03da3d2a39cc6510cbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x405c2df8fbb1b7d422e515895320c245b43e38c20a1030c5c5068a0b142e28442c886930ee224645aa91c319ca1b5c38d81b904da254283fca31142e3d4c4f0507d87b22e5a83cc6510dbd41c6286874a91cb1f14472506f82b62b82832d1e520bf493c81fc0c10c993c662e085c30f5231aa77ccb8b120d37de16290ee9b131c845a74d87949e45c46fb4d6784c6135c26a90270d9a359a057c08f01fe02ba6bbc25b0e222b0414b40b18672043477c403581621e1401a4d1f82ea27aa674cf1909c10dce00389d6816300d437b80b085ff05d44e640b1806a186c30c824901620bfc2679165238a417c390925f0e350bfe1b980b1006a186430d82fe984b0e0c1c4835504b12f9690283f885ff47140ba8b7d13d249ec2c882fe96fb49e45244b69948e1a4c5274ae980ee4922559c2cf19d1238690a868b148512d6460837e8163238401a82490c36098c16280b11ede071437f805f1566056c2ec846109692ace13182c50e4200aa4c9ca0f132627da543c0112365264e8368a0a91c300d430d88e09023098c40848e184c60b143908811902200aa3fac26710211bde3cd90a48b0b133c39085848d9b04ec018459d87ae1fd2123c263048d161616285a7097f098c01544b595d215bc2a180e102322da2208cc9513c10fb6507869d142d0dce30980348317133c2b88d7680d71a0c68f4035821600d40358a45147e41bc0c5861d1406292c51b868b16fa329446e8d691459062e085803500d641bc1248049207e0fd44e38a45146e0dcc780856f1ede062c0b18ae88317291451f8a4b0ca61a2c4f885bf22362774486825d062e20bc6528d890bce062c0c6828286e7271c51f8a4b0ca628dc34585bf142628dc516855f13561d442c2825b121a3294392835905823092180c25d0fb5069e13182b480d7092401a810b009201ac33782dd0bb2068c0d3862512462a24324864d0d8e10dc3928d9107da448c38d84cf1b0e0dca0d3c66f0bb2413c0aa8a99133e23b46a384d7086e264a035c249021600d402481a70e2a133c0358625207e1b1436384111b2101ae01a81a709aa135c47687191496092451b80490c3a055450185d907ae01ac34486c50d8e190c6c8814720ca059c4868ca50bd501ae12481a709aa187438a810b009212fc03541a7806a092402481a7211e29bc2a0853f086e40fc3638d9101b6034483841a7806a09240858049034e0c0431289f114961b144e384b50ded16164f88a371352255c4ee896704ba24344878d43194a3c7c62f8c7b18ba16bc2e084830e022a1a25ac5491ede3c240a4816317ca2772180c049006a069c36286c71b221a242a489f1149609240858a45146e255c3b685130c3a1b345018a1307d6130c1eb8963060227744b3858504ba243448384a5095e1fec498859d0b86170425a430183da1c5c1804585898627c44d4895713ba259c12e890d121e350c3fd8c5f18ba42ac2e185c103e22a1a0d3c24902162acc81781a70c4a161481786f68b0b10f490041a7806a09248178ab30216012430e84bf034e36441ae88e10b09069e124902f00920d6c0d3507191da017c0ac8f08a0df340c024500184c23ea2298ca990a6219dc91b46f586b61bd24d5c55f13553e2634281590bb10a8651a9167147a0a844ed4b7796ee1daa01ac0351dee012273dc5711e0137ce39283690f2137ae03b8017087203842a349939f5a1504103810100bd260e3cb8e7a87eb01dc03a86d085bb1b146f942a18b7e2e2a01ac2dd207e042c02483f513061b4411a80350e5623d41508a3913e6285452084c30b7e1c945c587dd13be096c16082ac854301d47c4872b11ee231c5aa82a105e64732150c54920c2365c7c0853f0ca63f7a01ad03f02160b741fa86d100ea00d434482a087eb042c01a862505ba40fc344824900ee123c24c837305430924780872b11ee23f45aa8ac52002291c4ad89ad147227245208cc70b7e0fd201ac2dd0492042c30e906f207e042c16e89930da208ac11a80750c3a092478085491ede057c6f58a47147228bc50291ff095e0f5c4618ac5161623f41fc8735006a0a826f5c72b11ee2d546f549938c3a0b74124810b132641be39588f711fa2d5456291ff047237aa4c9d03f092a01dc30e8249099e151c8b1907e8def264c36b83ed06e7143c83842dd80921c9481f83730dee187416e80490d8a1b1c4bd8249021610421b9c0490e4a0b7437b861d207e012436386c50492042c39588f716aa0dcc208c36b20de1c6426a84d707da01bc2878039082212f433885d902760ad2837c71b22461b5e84785f30dad0dce0098bc906e50b7681f80490d8e1b1412484cf20be0b744bd872524c90b760248249207e1bdc30e87250d8a1b1c16e905f099e499282fc4cf0dae19cc7848dd983f62a2216ecf011a8a003c7b78dd91e120b740b18ef08def0124124810b0c4a40fc36386c507d6258c37b897b06d6448c39290868def092402486c50d8e042c31286cd07d6258c39588f716aa1bdc83285d902aa01bc26b80db0a82152482f50658ca23ecc320875101a215242a1505f80920d74124810b0c4a413c3aa87510622194485485d902aa06a46a3837f086e049c02f46f78022003c1b9895102c21bda36bc43f211e1b5c4cf46cd899e1b34827c15f1e1140fe7d580489fbf106c70b4ceb8b82170c3d68fa919d6) (q (ReplayFast.packedGroup 6 0x3f2c0d28893123238bc3b8877517aa280c3498347147e0aac522866703ba258237ac043005a2f244ee43358abe2cec5aa9097126907760b0861d0bae3f2c76883b903b909263ce8249066a355c37a915684931e747d341a38cde068c85482490bb1010e016907f13261e1438680430b0e275c4e689d113aa25344ef85bf13b6157c4ec8b01139e186484c898713c23d1461049878e3a167c2d0879b185e261c7784993932641fc4eb4993a0fe010c2c389cd13aa25344ed899313c21a4c3b8891b123e33e43c289d114c2277a4c9c043139a25344ed89d113aa130c38e859f0b421e6c6178ef10f1624a436389d913261e144e889df0fba157c4838cf69327096c4d9494d929a05d43108992929b167c2d091591de1069659d8b5519ce226a016c1a513e228dc509904d15de16fc51f894d233e44943378beb005a42446539254929b28b426189f112ae161c13a8ef71496157c4b38eb5129a2432577c1a521f9254630d8220834b41340d2878512a228344f58d9714712546387858712a21e14577893713ca27a44fa927b0f8e1dc43498b459eea27ba577c70d12a216fc5778b451c1e467c2e185c10e1e161c5f64cb18e1a293c7598a4697db09d40ba82d317da28a439081b919621c6c1368e23087e23ba5f6c2751ea6256c5278a4716d234343b8891b0f8e350c2ae8e6324992d162c38a0b142e2844349877112322d547af4aef84ea45924c9c7a505a6095c6f885ab023a36da4a8c5bf0e3a167c2d0879b13261e144a8499393da262c6a249518e3a1e6c4c985bf12a20d6c3c586c714823e047a84951801e004c008897b12a23d424c9d15d1316451a4a6cd430f8611d428347138e122fb438141a5a09a161c4a68a27141a252c4f584c304ba1c4c51d8e690ff61ff44578919121a2d142b08993034a0ebc51c49939a6e2fac5198c5314691c4e506871313d52536826899322ee2bbc4fa878512992d863908b60929b27a4261927b12992bbe8bb899315de161c3c284c31b0e45ac51591031461361e5b48d86a2ef264c577858713ca28445058a170d261dc448c8b550f0a3d7e8bb8f5f0b5545de50a831721ea470c328802c9ebf285c2c38a110d261dc448c8b55023a1e1450589e504ea28548f083170eaa43d416591c30e420abc2a4865117b6448a4c9c5a10b3e2bbc4c98f5f13de35143cd871d06b61e2c363878513da27cc93d8653199e304a7afcaef0b3e16844c987138b42167c3c2879b0e3a1c4c7af8aa18f1624a416482aa8e27130c12e83170e2620d48b58b3115420a2c4df49938f361c748a3835b0f161b1c3c28a110f3628544c991758c320882577cbeb15de460c4f289e924f645d44fa894d9822221459687dd0e420b245dd825b129945d62cf85a122b23512577c27515de45928b5c4c3218d45963d2905902e92bbe2cf85a122b20b241ac8aeea2b31c741ad9158a28f003c0099146a2b31e648abc6bd0f15453600780130022239a8a3c01111e52d863118b60a2831e6482c513f88ce12f289ec01104da465c90e513789960f6464851179f561b1c6c84fa79f4e1e32826c043142627c451b803504ea445c2df8a3f224a1d3477b866f216241340ba85d30786057c54c9188a24b28b47a98a4aa22f010c87eca1321fa27c25e7c4b9179d1586050856109c543f651684c3146e431c52590fd1dee29348f891038d2634ba87eca2d0986431c5258beb148941368558a4a99d71c346755009959241326bfc76d2339039600a80e48faf09cc3eb4761823a1d82334c6691afd238636c88e0811709bc0454c658e4e3192197c32f20110ebe73f83aea1f339fc4114f279dda3c9a80dc4cf203524b606f892ca1171c9415a50218582422a072d02101c91fae1ed87ea88130994204421984e208623b0c075224919a63b086688d9f09d436750af8b8642ba7c2c3571f0929a68d58a689c530174714480b80e6202a602c05d180937b627b8deca1df09c48d14ebb8b7e44f263bc54b18ed1bae12e86ea90c7218c75d4f1d8d8e3c72470c5dd11c10cde3938336a1d3097491d42338466423a045c725011541762628eb89a93133c6a44f2f85763cba804c26320b90dde1bb900892271e7448950e5858246ba52dc72714b5434613390fca18b1c848624cdb80f2336a421c44910853efe3918fbea02b0e7c80a404d84160132866ca8f1836299485787a8a18f09742af8fbb19c942d638083b2a16319bc2ea50af8d2e05bc2f350ad8d2a29920d8c667036142ae33785d320cb41942ea50a98cde068c2ea404380861e8401a82209bdf1c2c6f784baa1170584878837d0369010e01a8043059e3f2c8454ce799ce35da83fc2cf20fd422e390822104c62cdc015837121030584878507f8e42359c6434fcb82b63f2a78ccb551e32226a7abc1611da2175c1dc90e2991f11a42e946d78e3a1e6c3a34043806a1c847ba82c904421e6c02189f31472256c50a8a2f13be4644527917116d209742618eaf0ee229043e38549037232c438d908f1ead010e01a82210f363dd402189d113aa27847a2855f191d010e01a82210f363dd436b89eb13ca27a493d918313ea27bc2c88c110d26010a36bc03504421e6c1648f750e4205d4658908120fe422c36b871b037209b44ba82a7005e0dd40d9508b9b2e097490a90a92115365e6cb8f50a153130c18b825d1ea2) (ReplayFast.packedGroup 6 0x15a821c8f711fa2d5462f8751148e28bc6288a048eff1dfc2ff8d9aa0371e747564d9b8e46167c2d08d9b219e0efc8214f47a15237b66f691bc96a7454c4f4477f88721c8c2cf85a11b36161c892877f0a9215c47a3901b1aae003c5a9501b8872161c3bf85490ae244942cf86cb1e8e0f9c6a54f47877e3d1c5018a3f145a29145258ca90ca620f27a3ce790e5623dc5aa8751239a194480d85d89cf3291c5178caf14091dfe391859f0b42366c7a3901316624534007801b11d212bc8ab84391aae167c2d086890efe3bd44bd86531cf21caa7a3c6cb0e46167c2d08439099e1c6c88983e71e8e495a889c4cf22253d1e04880931e8d455e391859f0b42021a7dbc3651f6e01c2892c4cf2335444e1df9074a1fb0efc28590fd0e352bbe3918aeea1fb09cc0184bf3940628b45228bf314952d4e5a9897aa19f16842cf872308723d7c2eb904320fe406c0b2901315be05ec89750a9887225c2821c59f0b4238b21d1c3a30be91e6638e87991d152b5635a8ad4927b0da449e503784da2b6a403c4cf100d404e2cf85a1002533d62cf86c519e940460078013005d3f2633985d49f8f142431187449e8f133c93a8fdc9d5b0d6c80844398e3a10e42678e2688731c740dc8ead0e3a133c7a3859f00e610e47e389a29e8f3ab43cd8aa18e3a0d645504e618e3a0d641648e609d5b1e6c2d0835d1ccd39ae36190369c5b0f9c83f4deb82fa0b2c6da4cd58e3e183c0be82cb19aa17ec56b82aa9b8f151c29f81031bd5010e6c3871f0086371c2d08fc69b8f010c6c3871f0f360d4c7e390110b3e2daa6cdc01900220f9c3658e2c99a309c400891a10d96410a60fc6cb00e20f842fa4aef8d920f942fa41e183c218fa021cd8700860de6303811d8f4a0882021c04315de037408e837906da3ab48d8466999a21dc21bcc04315de04746c3837900ea01dc369871f003209c43348fc920852fce2578c8895df361c3008d870e3e010c2d58973892e126c2fa480995de0c3a118c22d046217da3ebcc1f0ee51e0e87e8a108dfb304c50b466d839e19b4324466984e2006400a807506a21b4c7a343799b0e1c7c1bc90a88803280434689fe80870d34021430d83960c321bcc4d509ae366a08fc4d509ae00c2021c6690086206c6c386070e3e047c35b90250bea0f940c18072823f361c303871f0f4a10041388bf300220374184874706f2047a200c7a50086206c6c386070e3e1bf401884d50f0617cc200907f00260f8412886b90e2500c601880330bf51e0e29f854101ba41fc1d180328dfb206c0ee91570d5a375c043897301ae469c40446699b0e19a440d86fd0fae1e0a55dc3e31ca11f5e03c85f30e3e180481287d7179617542e9813b08d2076c73547d78e3e1b044758e8307ca25ca3c1c6fd1b0e19a42f9881b0f062f2c38f86010baa174c892839d08d21f5c019904b1b8d1e0e37e8d870cd21c7c30091570ce23ecc3c180d720261c6432285468cd319a43d08b628dfb361c38f8abb219e456437e916aa19f361c86784d50e3e2aec889916b9206366a889d0cf22d62aec6c381dd222613546c391778e3e00cc3009102a19f361c29f90cf22ee1f5c56d51778e3e0e8c3009124a19f2aec6c3871f211e433c1938397006200cc30085faa2d71e8402846fd80f201dc26a86fd0a7d456655d86c1211e23ac0395157903607746ad8013002200cc88151258bf617d411a86d2a22723ac3618010a207444c92b50fd8d1a283a443c8871461410e2fb81810282410c7c84f478e3e3d1c92b8141208542a68cd8d86931f263c2094dfd859637f283fc5fb125217d2826c3e10772258a589c50d162540661f3901915c1124624a84910be940962fb84990bf5406636685fa9fdb28d451e8fdf8b7e18e2534ca69077201ca5d8c273176136766ce87749f9f1c5480585409f83006475f4d078cce341a7d3c1cf1f6619327d2cf5f0ba6118402f4f5f8bae08242e941dd83ba037440d836d00dd077603a807703b93d060b1829a9e3b0d4c3c64df184a20d546f843ed87da2832759c94f1342208a5e5c46d0d0d188616987a50c421d1a200c07700ea0374037840103b6117c11346698f4219a40284179849e05e40d944bd97960c32231c417082a118c25e49af8a8e26bc2a04e118aee2a645b28a9782be17520b4ca9702d137c61c38381020e04a25d5cbab0ea936de2c88b0c9b2f157c2c88775154a31726c3c7290056357e3908d3785922de25efcbdf17751f0626187c099cf19ec6c14ca780b601643434c2f80b2058c5714c238c360b447684bed8bb2015c2ea4beb8f8e217c80c4b6b80d2357a577cfa503b529861658dfe930f304c4c38b6a93670f5c70842dd8ca2194c51481a305ba1bd459849938c261f3a4c3c55d1cc501ae7a0806b2079258609185b6929b09f462e4835906a32aa3eac26b18451bd61b386f48347068c13980df1fd91bd606e836d00ea168481281dd887e10020d1c6c703aa3c7421f864e80871e7c7e08fce805b1dd43b883470d1223aa015c02d0086284c51b89dd145a130c37a8a4d009247c401585bf147e068c525855f066a426444987d50ee100ae02186f5149a28dc01689dd23e2012451681dd17d60cec8548a45147e2c3448c88c704c60b0487282951f9605840b1802b15321c543b592310ca23f7a0eeca13098628dc525855f0582))) (q (q (ReplayFast.packedGroup 6 0x3bfa476c3c51fba3b6c02d844691a716842cf801f2026003c02d844291531c8c3018bf28f7716cc2db84558246211a1f4c52f1ede34cc7db420388aa113c2d9418b856e0d6c15740db93e62e2c4ef409387c20ea2045c0390825016e02d83c10159007e0c5808b0d5e024c00f87bb006a199c0d88bf50c92175438282250181022e21c82030f76024c00f80350316133c1f4807501b615cc7b78fb302b23d7c2ea83bf02be23b40c3808a81b7423c29f8541086e034406d805f1f66056447643e98f760fa421c8203003e445c0c54713899e0bca2e6ce1f00e112ee06e82088407007c0c5809308721c4c357810b1152234c101866703621f3c6178ddb0baa192452e82f50b9a0302101c4cf00ee23bc2b98f6f0ade375c79284bb0e0a07e410182011512330403748d383161c4c35780930872042c45488d291df423c29f8541086e03446eb922e91a7199c0d88bf50baa192438280c1049e248a454c18b003e1abc33688a89187058c78447138126062c00f87130f760fa446188d307d6133c3928e1f12ca449a469c689006a026c8a6800f00222cc4009801b07ae1cac257913111f90fa600f818b0126133c537843d1b8e15bc1f448c3803e3eaa056c0ad1fb91eee389801f031622a43dd835303ba33d410446f58dea08223ddc5710cee33b23cac7ab18d51c4e00f818b031f1b1c7d5401f8b3e024c21c801f1aae063c522810b11dd063e21c801f140628b42578093146e062c6ab81a313e20f5c1078233149626a44ab8587099e1c4c1f983ab20ea15247b7852d031e3f0a389c86710ca2d5449890df18d50f4e2e09136803f062c916801e84671e5c73e418f8ca2392a00fcbc907a61cac47f8cf911ea011447e8ac511ee2d542d0859f0b0e062c11983e7003e404c5988d45001e45340088ef112f63b2456e889d109e006c60583cf0e26328a00fc18b0d8e0f4c11983e70b0e024c289872b11ee23f45aa883910d629ec385801f127628044fd89cf13c631ac56e831704ba43d43f686511ed5007e2c383d3031608cc1f3820f01260d6c363801f205e42a200fc70b07560efc39588fd10d629ec3ca88ff19f223d40228ac518be23dc5aa801f07ae24c460583f30e1a17a43928167031e0ad436d9032831f2d4c87a87531d922b744ed8319095e313c1fc818f1b591e5639588ff19f223d402288fd158a23dc5aa89e9126e27bc4e68ec907ae24c460583cf01ea1c4e34a870d151a4332385c72b11fe33e447e886b145e281452383d7095e33cc1fc43d38872024c2d0859f0b0e062c26789fd144e28d404d8caf095e083c0d185490e560f9c4f588f711fa2e4c51c8b5510d635cc2b18ac920ea0eac1f983d3074d08ce2d0859f0433068c104c72516d5062e0c584390412024c11987250491062e1048219012610e40c58795140628dc5228a3f145a12bc2b884cf07ae381c4618b0b07e60eac83a448984a6379a104c7bb11a615bc86b85710e16024c10c80351ede15cc2a484cf12de244c3ce82551bde194410491d909121a2435d8c6106ba0e0415b873111ee23f45aa8ac50ea24662244c79d0e121c4c7278489134525be8d28c030ca225b60b185d491cf127c64147bb84323e3c469857101261c2c2a487bb234a3004904470b8872024c10c88d31ede15bc385857106a6206c19387251f5609ac0f584471b4e1b440e5853509323a9c039470b86a6042c3ce82550f1e1e3435d8717097617bc385415982b21752469c4cf043214fc85492411f5508662cf82190872024c2d0810b12da086404984390216167c4738f6f0b42161c3ce825511de234c38948e791ce10e42678ded20e9239e10c85a10b3e024c21c810b11ce25b66c888ef8d7a1e74128871291cf1c9410c85a10b3e161c049879d06a635743c588d38136453434490768eff24c453e41d184e200440e891a1060d086621c80930b3e0fac2c382190a923dbc2b785710a5a3a9c11988d31cf21c9411984cf0b96169c86b816319821dfa469c2190a5e3dbc2cf88d3234234ca469c0930b3e0fac10c852d1d4e15c42d0877f1f6e003a10cc439099e08647a3477b93ae0c5c51c42198b3e024c3bd90a91dd20efc1e39139085e035c02f877f02b2468410c477f91d2006c47788e711a641b44784233947e2914525865304651dee0498439099e3bd43bd850b12e20eac77483bf085e23a400d88ef11ce30cc46943e78f2e2d42119ca03147e28b4522842b146d024e049877f054e024c892877f248608cc35f8723099e29bc7f083e700ae17d23bfc093099e2a9c35f91250e46167c2d0896d1b36384c1f3925700ae02447ee42a78d7e1c8c9218f6f124a42f4043c35d010d024e39184cf0efe024c38d896f0e461ad43c882a70bed25be4b78723099e1c6c049877f224a2fcc29f85470ae63dbc6988f5f077e448a5f9c4911a9a174c6538fa492df024c3bf87230872133c2b8853f12e212446a645cb98024732049c77f224a1c8c21c84cf0bfe181438d825b00ae024c2a48f6f0ae2078c2e5868904c625bc32885d902922fcc51f8a450ca6292a5f9c72b11ee23f447f8b55173a317c67c91cd12b626b45238a2f140a29044e489df195212bc74b82bb050e0a0c2c786e701ee3a824b7d0430e562fca2e5c72312dd024e02b8723099e1c6c3bf91250a82024c7808fdd01a2380405640578b96) (ReplayFast.packedGroup 6 0x1cac47b88fd11ea2d54562804518d630b449f85070e1a310c2f4828b02d626ea085c01f01b6068c4c18a1502fe282c015835b0d8e161c3ce825102161c0c3848651093e0744395417f803e036c4c1835b0346161c0bf8a2d1426292c2af81850eb2259c1319229154d05fe17d80db0d8e161c6a583cb02fd0bee06d901b003e260c1ad86c70346161c49f89911416284450a89e50e5623dc47a8b55173a011463581851a960f2c2838c43080a0a2c15589d113760adc0a58af08497157c125417f956a1caa06dc01f01b603866c3879b1d59036e1ad859f003e038406d8a37005605fc15386bd0f3a094408582491b761c0c38b904b0bde45a445c42a7947e292c5098a2d148a419c5aa83e681b73e2c06d41d191ee23fc5aa8cf90ea616ec1888ec681b7038400f835b0b0e074477b80db1456418415340db81b628a47c082a78e56092e47b88ff1676229206dc72b11ee23f447a8b55158a08e406d85bf144e419c51c40db96aa130c5e480db20ce10e211ccb5509860a9c833824b147105fe3cb835b065605fc3b341d1803e144c49f89911416283c8ae8a11141a1a2c3bf83db07b23bdc50a872b0ca623dc47e8b9316aa231c62f8d7319ee36fc31b821d0ac607bc3e44181a34a1cac47b88fd16aa2b1411c8cf681c33efc80d87230b42167c2c380e1030228fc5228a2d1496194c2af8751121a24443e18cf919520744785907e83a3180c501418181c2161c17d872a81c33efc070801f2036083c2c38a13141e28444f28a1503a21cac329801f0d961c8c2d0859f11ee2d5487a818113a107463298a0b132224fc4fb83330e5623dc47e88ff16aa317c67c8ac908861b7a070cfbf20361c8c1ad85a10b3e161c07081d1097628fc5228a2d1496194c2af8751121a24446a18cf918ba32a404c8a030c0633444968c1e89771cac0e8858705f723d40228f0707960bea0e8c01f1f7e406c391835b041e16842cf85871426283c5088891142a26ec39588f716aa36fc18881d10976180c1188bb1183d12ee3958a0b11fe33e447e8c5f0ca6264449f89f70666313c36f823f08871a3c5d1443993aa2e2c4f4442f956a1cc2209c4c30e5623dc59d8b732002226a202c72304c624f20c0cc9d0c06060483f91a707c244ca1f3c8bd04950a9e51392690b7e226c0b3825b2115092e54581670e4a30da10cc333142107168dc8ebe82ff2a642978acc81c31c6429c8ad3234d016e5138a0b1c5e27ea00fc05b245a007a049c2010e09007e00f8f8f00b5007e04983c5003d024e049805b003e185410c8269038a02a47b780e102fd086600f809300b618542cf85a1001e1af410c85731ede2b0c125879d0e05086602d801f0c2a1af400b8015099e08647ee80a724622b0c22185db00ba12e487981648433005c02d801f085e110c25c8461156105fe0b185da81271c4c00f83c5012502b6392836902fe09b415a40938b42167c2c3805b003e10e426780931aae404c59880111de200cc80886150826127c25c8443181a23fc67c85b30a92151405680ff1fb9024e02d86bd003e10e426782190ae63dbc296824b0126042c3ce835b0e060134887409381262f140c080708433016c0568fdd0f3a09441ad900680b7007c1e2805a81c3013478d40918e4a06e202dc05b012203841538f6f080a016c04880e1043215c467a86f485d701dc21e89a28433063c02d40e18122016c2678a6f211e150410c86ff038a038425d8f01203a01ba070c0750346038210cc2eb0123016c10c80910a5a3dbc2b9902f1f663c24363903e8123086402d84cf01221bfc7ee9231086e230c02f409184320f9c2d0859f0872133c0488d5712f63514778901f04ba24c2048c725012113f630e90ba8123016c10c84cf1fba48c421f871b0122173222aca3913ae3f344f542198b42167c10c805a87cf08cc02dc01f078a11541f3805b09fa1bfc00f84cf0f7600d47d28f5f1ede14fa3ddc7231152180c2d3809312fa00c227ec45507ce016c26785710a8239ec27e8725023113f62678723190d115600f83c500b6007c1758f6f07ce0fa4202c0351ebd0fa63018f5e82330fd408c879087cf133c0c5c72519e1016e389843903160fa44f88d57041e28b452289570b0e277402d85491ede15c40f18a4b1d6a1154415405b887228fc522801f078a167c2678fdd2462106c02d8017088611841f38d251496446c51b8653121e232c70b405b803e167c77b805a87d3133c17984390316355c1b2801f078a133c4768c5b04e60fa20c5c4cf05e6062c7b781e30a5a15c42a485a10b3e161c20284fd001e083c39588f711fe2d5467c91cd148e256c3dd8a2e89fb16842cf801f099e13f4809801112f63bc400d88e9203e194c15e890889fb0f147af86030e5623dc47e8b55158a473451c8e770796387c7538070880b234c0c543e989fa14b47b7801f078a0d941f48f5f080a3a9a469c3631c29062e5e4801f078a3f7404c84cf0b3e3b6c2a28ef71152234c476805b0122062c4ec8a4113da097418b8931857a44d20c5c35b0e4a0ad40c581670e6223f4562893113b627bc4778f5a92632a2c51c89d713d6194c37548ef948e276c18b89ee8ef71dec4f5405b899e0f147ee8edb0a8a02b402d8059194e110c5a385d9003218740b248ed899e007c1e28fdd1db6151446985a10b3e0d944768273171a)) (q (ReplayFast.packedGroup 6 0xa82046c01f0052361c38e860101b62b5407081a3012240ac364808d01a20dac08f408d8c021c740468adf03a1068e06d8029003e361c56a81a30543007c6c386010e3a2bbc8128ae101221b320d1c01f0052361c300871d01c2068c06884d509ae4062068c01f0052361c38e8ef70c022fcc06d853f0a8e17cc5e580d1191e017a0d1c0131c59047e481811e830319f438241698bfe17d2014c0db003e06040b4802900560d64921402982d2060407080db03461b14150835900510a8621e8715124a193c175801503b1068e00f8ef702d2060407080db0e4a021c1ac82490f221a24150803505b2068c16e855f05f60a9c5fe855f09862cec5aa8b7319ca491c4c2872b201223f45628f19116a315217dc72b11ee2cec60982a713990b7639588f716aa0a9c4ac8b53165227543a78fd68347130c51789f312f6291c39588f711fa2cec5ce8ac503460a9c16e41a38b8616bc2f385e51392059c1e581a31f090b7626189df0ac2097462f895b135a3b642ae924d057a027c7eb8cab0756140418981491b2a3c9a16cca2714720cd45fe42a1927e26445058a1513ca2834508872b11ee23f45aa8b9d10722b1456e8c6b116a0a844e882a7990e0b046b342a18fda24fc289825d062e0af45788c3f0f510a2e56482d9201109263ce915a810f1c9492186bf010d068e84789630a9234aa0b4c18101c2036c0b4872506c600a40ee820882d3060407080db02d20d8c13580291baa20ec1048a99086e03742a141698e2a1c5c0b487390efa37520c0c01f1dee06045168a131496157c0d1802b13e215a47a889dc8347060477b80e101b6007c1a981a3146e0a9c124879d0e2a1e3c35d84731b21068e06d835301c21c8c3c8878d0d920d9a0c0c01f1dee038406d84130e4a0d6485287910f3a1b4424c848f05ba00d40c0872b003e036c852879d0346144c17d84c306b21c943c8868911ee23f447a8b3b16aa2b1414582a114523e048e191cd18ba0c441608263122d0a862df8443172a0a8416081a48517144c00f80db214a1e7417d80e106b21c943c886d10d1229048d2925b05160f9c0b38ebb17e227220c0c51305f6130c51c8a33212628d41d5840f03010b7620980db214a1e741ac87251dee1f5400f851305f6101439580db103603843c886d10986059c344801f11ee23f45aa82dd158a496c8398a691f6a3692202cc01080911ce06e8fcf135e10cc2a3441381c2036c8528fab0d920d9c2398413097614e42b4c3590e462cda29cc55f0872172a296c17d1b8112ee07080db214a0d9c1ac8723166e27a459489d5062e3f5a1b3c3670411042e009810a81671f342e280b288e7104c06d801f1dee03842898a2f214a3eac364897b06ce27cc25d847313bd12ee520895b135a0af412e87311f2e23dc2e285c7167620e425d8f210aba14b21b3c3590e4609ac06e83671012060c6b5452d8f521ec460d87f103760c4c789450191460a1c1898ff489771404398441381b6007c77b8a0b142a283c20989d108e70b046b38e008827007c21c8a110ca6104c7a589e48827177416a84131d2643da21cc723117d104e4c8893f0e460d4c44891050f2226ec50886890ca644a21b3c0dd06ce0c2217dca0b05f628521f3c26d04de29a21b2c1fb03b509463488e98847305f4897420f8cae08fc37041858762208a070c01f01c206120d1c9e513d227cc4f6914f13dd061606d801f1dee06141078a370056068c1b28913054d083e06d891301b6063c00f80db1dee061411c851307ce10e41078df30d120a2c20989ef04a21caa209c4c30e5623dc47e8b3b16aa317c2218a2922fe27b456e824b0e022b242094443918e2d542df90670ca639546df908513d10a2e5208a47051627ca21cc18f080a24345c9917287cf282c50a8913031e0bea11cc23901b6244a11cc01f1dee06140d1836507ce130c107872b11ee2cec5aa840505ba08e47c08a41147a1d443aa824b0cba197c7e884138b1e3aca11cc72b11ee2d542028b3b16e6130c16a8239134a291c5ca8e550eaa31743a88fd104fa196419042dd918e2d545178a2b05ba28a456884131fbe395418881b704b60c1a11cc72b11ee23f45628238882728bc51582dd0ea510165138a351472419c51943e79dee036c0d18185003e144c5058a1512260bea199cae302be017a17dca0f141a264449f8a110e56194c34588f711fa2d544638c5f158a33dc8e18e170dc21b7c45a85630aca07bc23987c884a301d403c801f04a223d2145c72b11fa2b1462f85bf0d16331c776841284a30a843928df306d2098c7694185a17a036e00f859f0b42036c809800f002200cc0c28d870e3a0746300907e830b16842cf80db0022404c0078b31003e451c6ab8ef712f608243928d4507aa0d6477890030fd1042e00780110b29036e06d810b003e361c38e86c7030a160a0bfc60f1cd5042e06d810b0346007c0bf802b0b0e0744128824b0e5509462c380db003e260c0bf81a30056042c0e884c30d8e2a7c51c895b13e61cac47b870b07de2f244ef825d11361cac47b8b3b11ea011478383d90b86261a0e8c6c7153e260c0d18a27128e266451789e914561cac47b88f516aa2e740228f0707b22f241458b5312b227544df865d0e9e15a415d8f628217036c0d1801f02fe00ac4c1820f0b0e24fc4c88a0b141a28544f2810b1422) (ReplayFast.packedGroup 6 0x463c982cf05b20cec40b80110706399c0848e3480230d741ad90050712081412c400f8022004c007806911e2052c884804901361c8c01991030c06453492b868903a6006c46188d30dee36446258797166212bc7d186510ec61d945a6833d08d2013a034c0490136004c0a591090e46003c00880332206180c8a692570d12074c00d8069051a023446188d3107e1bdc6c8889d109e1cac329810b1f46242447e80fb08a2129462f84831d4208720e9c14b22120044009800f0066012404d87230d6a05a20a6c6590ea1052e37b8d910e5623d459688a90d12012404d800f00d2004400980331ffd038610184e080931bdc6c888d3107e003c0098011009223c46258ef105761cc447a8b2d0296442459880e106961dc2070c1d30022004c007804911e2053445b832b02964424349883b01c10d2e0a585912211074e009800f0022053445b86f71b22234c41f804911e2312c77882bb0e6223d459688fd158a052c884808d0d3a3aec67e834b12a90536469800f0026004402488f11896074a024c14b22121bdc6c8872b11ea2cb4024882b1225012637b8d910296442439588f5165a01245dd8b3080930044009800f009223cc37b8d9111a620fc0a591090e5623d40228b2d11ee2e7444e884f068e05343b886a910163bc404f8f2f1f523c1a0a6c14b22121dbc0a6834b85aa004c008800f113a0d2c426859b00cd053637b8d9111a620fc39588fd158a16bc0a680110026003c427816d1093427c2f3414d8022004c007804911e61bdc6c888d3107e052c884872b11ea2cb447e8ac516ce23dc5aa889d109e22ac77882bb0de2244c16a88ed114a21240b682150bce0654386814d0f9a159c704484990920d2a452c14b22120044009800f113a1a9c45249139de2234c41f80130022003c48b48ab8dee36440a591090e5623d459680110026003c44e88ab002600440078347101523b60a5910900260044007889d115723b45c888a58d521f62024c6f71b22234c41f814b22121cac47a804511fa21ac2ee80130022003c4898925069a202c15f88a5229a42fc1eb803711560fdc0248ec4925b1c3c12f87b11cea1f6435485e6924b1bdc6c8814b22121cac47a8b2d124a20ae4158b30924b004c0078011116e234c0e9c83f0296074a489c013001e0044469883f0296442403483d51de2244c48bc6cf116d244e1a68c36918701a448942098cde3b0a0a5c0110026003c0a588f10dee364410488f30e5623dc59d801f1ce6004c008800f18963bc482e8b308413245c4bd814b8412007c73984c9003e39cc461855b0ab2004c0078011116e1bdc6c8872b11ee2e74469883f113a213c034891317923bc471d8e6f15e2226c3e6814b213d230e009800f002222dc37b8d910e5623dc5aa8ce51185245e009800f002234d43cb83591dfd244e15b88be91db1bdc7a68d9091a71bdc6c8872b11ea2cb459888d32212004c008800f10da49c2474ca710ed5234e0348dc08063132401846f7805e2cc2018c5971a1900be23986f711a64534008800f00263dd400d91090062026c349800f0022004c469914d006200bc04d40318e3e1834018402fa2121644469914d0ee2246c0178ca511d100be7ba80110026003c019802f098623cc284861908c523a645a859111a60044007801300d21dc448d89191a8623a457e87211de239a444d88b704b60d3415a48e9a29a3dd40088013001e00cc017884f00d2170c30c84630a1223cc4c391f291a7004400780131eea006c469809b11d21c4c88448e98022003c0098f750036234c04d84af08e6007c739858916ea225c3e18c5f116216cc2a4897911e21e4c53187630d1241e2469c011001e004c8bb48c397923bc245fc359055522e638f86071dd52296039806f00e21c9c04d88a500361a4c39a88f5165a01bc03980711153308459848a5878a18543e7808d0e622cc45978bd4914701640e78e2490771e8c6fa44cb8996171444d482b80260044007886d1015208e50b855f149d207e1318ed09037195c57a47f18b1a32a23e4c711057a0a123ddc7170e2a02ac81c477f8e4229823bec04d021e1764234839f1bc6017a3acc01f143e48b450e4747932a007c4d845cb8b9626ca389c6930e2616443868d0c8e7313246864713a0d22dc2385ca4f0b1a288a248c1831b690e8e1d18491181d1c2671b8a4e8e0734ec78146f58986282a368cb3f003e1b362618d8a8d7b181c38f881e8be7293c5b48770861b09c4186415d82ba017a2e6cb751449172e43285bb808a2dd22d5c16300bd169633c8d1a8b4315444b0459f9456289c66c8a308b2b242c5118a2f0a9628522c7c71f0c1e1d1a29cca17167e1392280cba114b60d5c56b44bb80be2d946c1448f942a288c2a58b0688e7169400f85aa888711b42bf4413803e0122202c4c3080a138a207cf3500bd09360bd824d03651016485854b14450f9e30185d286cf0b3c1318e3e85f70b3c71f42eb9c9a2c0216ec4c514490b6619d87a10ec90a9e31182d11ead0a864f886eb13b9074638b801f0c9e05147118d3d00f201d483141c39f6617640b1815b1a8e117c02f41a39bb2267a08fc20317ad03860098a8681b718147c940d19042070a048c7251e390236009800f002223a2043c65d1f7900a60ad8bec803f007c06d80e10052361c04686bf1d06021c00f8d8707c6)))) (q (q (q (ReplayFast.packedGroup 6 0x27344f486931aa630347d18cfd11ee16b4172477b803e3d2c4f089d513ae0d16499898503ff1cac69688f711ea164c5aa8b2d1dce1e5205eca4713de3d2c4ed401b8cce14dc33980bd148a361c26783370e4207fc0dc801a817b02f429b802a817b007c33786670a6e19cc7d986511ede0cdc05e87a7149629344f88a3723ba277434990f5120e2cb43b8877301ab161c1a38b5b058e03f41a240bd803e02f44f58a391476275c3bd916f000e36741a382d30e422a040dc806e817b133c4a2801f01aa47144fa8a4f1462278487a80bd121903562678945003e21fc06a867490ff1a4c5179171140a32c456c467593ea278c38989e881ab1a4c267894501aa246448e8b5518be43d45a98c51139d035626787710b0e2d6c06a81ff00dd169e2d3806e896b035403743b79f962d0c14b4337899e10fc1df874083ff1c8471341f989862e1a07fc4f71e823dba052c1f913b60cdc40b8a4904b60cec14a8bd1013228ac1db8a11096a23dc47a8b3b165a07fc2a58a1f0ed6056c7d68b6501fe029400d84d50a8238042c38b0c896b1cac52243b783f2276c19d825b17a202ac829833784b607e44ed833b052a0cdc0b18d6c866f284412d81f913b62f442a48099148a2ffc0ff4279857e27120ffc71109c507e6522825b04ba27bc195834d11f638740628cd50f2e28ac52481ff04f207e425a42798a921c4454c8d6d143e28442c68f59113e350c5c984e304f21cc20ffc25b04ba27bc66a8797149228ac47d80c5069a3874195825f148a1c444a9876b03fe189c33a8a7110fe0e5c0ea80cf01a6287c037800f0b1a0e2c23887b110ea2e3c44f8529076e10a20ffc1ff0ca206dc12d8337242a3fb474e88c899ab0d3419580510eca3346236838307020424102805e9997205c2368764845308a487f49af81e603ec2db467789a215e46b68677246e07344d7844099831c7c8514ca7944e3a245184bf797ee0dd46bd46d39b0e1c7c3108d870c1e007c66a8ba100ee01d43694c9b87120e0408a9004991f0b2c6894c898f4208820c2c23d030a3c0a641c7191bd531fe6658ffc98b7316c5144c6d8d8a1b1c0074c5b98b6283a630c58d1b25316e50e905d13b1315650d8a271d72275a625c423207530e61eb8d23181530ce2648a24812f025c0374c2d86ba0e1260fc9f504ba278216ec2dd142d1e7e33c86130f3e0cc216cc2d90ec5303e38e879b19c5300603a8df097fb185467343378e4e0cdc156818303b517be236804d0bdd2f5e56f878a936b0af44da425984d60964112830697830f0c01d426984ce09a2221c76708861d92566cd750b22007c4f0441d959a1072580c58916012ec68228522972b00648374b91877a017a0abce4d02ad2dee5bd8589143d2dee00f916c96d7186c6364b51859e326a0e1c6d904323e8a019c58d18e50026019866f1a722bdc004810f03852d0e052806e92db1a144b64b3f87fa452a598c5a121992bd67338aef8f162b861fa8adf893611ca56bc7a11c092b4e38b8c22873f1434876426984ca09a46a3839f00dd1df63338eb0883b19bc57b8763021e017c103877d08392b3633a8763156b2b3c2348208956300ec5fb42a98f4a416205ec90f18be2e4c6068a4d140e2924257803b099e2ac415b8721017a183c5fb817d047644bc34482a8817b34ec51d83d701792ac65c98c0d149a34ec41789f5062e097457882850292026427f83ab07e60f5c03d8a3a9553293c5188a250e12367c543cccb18f1142e2848d1684e7142c38d8ebf04e60efc03740a38146030a359d0250bf63a1c8dc8fc08d631ac4359800e94df28c43d091750e42281c537832b13ea0cec4f0825d0f0a28942c4854b098a136c3d08e05162628ec5ba88931676226472a84e10a42290c1d5841b041129be3c28a250b12136c3d08af714d22c4c7ba815694d31e848ba4a619e661d4252ec71f1d1526be32484950c99268e324864f08c21102175cd8705d6152c512499f99c22dd24cdc7a116c1261e8808d8693071a4c806497b95523ee24bcc8b10f862dd24b8c5731b0d17be18485ef0206017a053c0a700dd17ce2f98a3892df285c5058a09043231fa4b2c2c51f96058425fc721097d258e5e0906a92c3098c49ec5d70baa11ac7f74931820a04a2492c1d71871245e35483490ee50d6e2a78f331b3d01261ae835b0091244e26984d100de13f61e284fc91e717542e98163078e017a455c46119ba22aa478c751149d0d461a88306845f34f41178351001d23b60d48388918717dc81286d2916f135c26a806e82bb1e845a740718d1a2912023c26300e611ac2368071059a011c00c90c31a0101c605484d309fd011e131807308d6118403784d107520f9439380471af501be037807080e70b3471f90d702b901c60398071001d22ae32085f488b7116c32348a99426155451048a58d721adc007489d949619a4526434587060e1c6ef8344909f1e6c110484d83f2096241fd23122921512415c4c5134d202e0ce864e8c5f18bc29047419ede3862252c77104461dd2231c61b0dad114630e8b46881312bc2a78c88874b165c3a0434b8cde0cc63b185d305b311a45bd41d386d6003a0a5c2cf1685042e23584f8813729245218a3b0856281a046ce4708c501a659688511fb100ce13283310eca1d9c57b8b650d0a040c4cd815b0811004e74383a50bf5) (ReplayFast.packedGroup 6 0x226436247498a962c0233acb45085627ac33a86f98a1a2eda215c9eb085626dc1648f7513d23a3c4f786f913c51d0e30c8b468e7744fc5a346f98e7619d2215c61b13d61dfc16590c512a2278c01d89e907ae009c4fa85910e8602a41df85d30ca208a44f68d930856246c4f78ca50df223e45cb474393d227d42c889eb13c60f5c390874313da06e42e984eb0e351d0e6c9891b194a2c645cb47418a9e1cfe2c48cef16e91cf62848bb68e77007c2e589e684870f5c433889315fe090a39cc78513cd1c2e44284e28dff2dd44f146f38ae24622375c13508e51b7e2628d288d8b24dc262854b09c61d5407b84e10ea2115c4c4852303ee4482259c3b31b5612ca33bc359058e0e02277c4ef02b6038a339c09d193d159e39888f716aa159c37987b28c83354c4f8462d9f6623ca2f9c06f09fd011e0238f928b5b033404b45a787e213822cfc1830a6f038c38d4531945e12bc523450b90fe293a202c4db0809135e05482b4874b16fc1d244d3899e1d02008c79f0021046608d811889a31c6441f443b916e4222172c2e50ced0ea635f864685cb14c445b426f94d602a2071c4d104dd02a613680e280df02a403740d381a601ba066c0cd00dd036606c806e81bf037c0374095812a01ba137c4d300dd023e047806e81c709bc0374017802e038a00ac01501c506be0aa81ad035e187401d41a18cde00ac21d8a2f0cce08a45258a230992291c51c89ad12b63ecc073865107d623dc47e88f516762e7462f8b2d008a0b9459e922b07962f243928359031e277c15e905d142a06844e483a9056a061c0958fa9047a315a1d4c95b04b609ac4f98e6f0fba177c79341a1878a0d6439282c7122618746e08a81055e175c13789750342263c1d443eb8e56292a0c7c07900ea11cc0c74229805619bc3338651045203f40dc83ea8877288c2c48a2e87d70b4c2318e4d0b2a10ec3a88907165a0fac5088a1719b2283221dced9154a17ca1f5ce4d121a265c1f542e58e1617ca0dcc0fd218a186c015866f0cce194442781b905ca292451a8a1f140228ac85f8db31b3d0b9672682e504b2153c6cf890712222cb467c85b3095e27f466c8a0685cb393450c8a2713f61ce45184259943e289450d871313f107464e9800713cd03f633386711f66074412c84d5045219cc17280fd02ea347c33a927884b319bc0e882290ce63ecc33886670876464407ec2c9069a111c82580fd04b20dfa21dc4d5005608a433386510876274c7a289d120d6241c59687710b1a275221dc4d503a200ac33386510876135c2cf850b0a6e287a2cfc5371435142e015866f000e142c26084c52362279a285c6930a1514de04f89628a171864726859521321dc226bc72103a208a469b91e08877135401586670ca210ec5088a0d141227dc3498409141510ee32886670cde00ac26a85950ea224344878d4318be027c7fd8a1f143610ec50c44d583a208a44f084d5140e1944333866f00562aa452444d58056289433786511d3e293c50b855508ab333c37e443b9dde27e21f5c90712222cb467c85b70b3d0dae3cd871d13161e243c686c506ba1bda0e8c1d1068b186442741d1976e143438e8bb703a21c6426984d100de0dac427873d0e860d143c4878b204e44f4249836321950dae3629197109e1c7461541d1976e0b9438e82290ce646c438d8e2704de01bc1df8ebf0e7a0744362864107d63a9a0e8c1d10f1610ec88a43458e3a0dac39f878a85cb186428483c500723ebc285422984c619c4162862d12ca3fba0dcca47149e28e45118031140903561c48229070500ae3398fb30a6e006c01581b91b0e25c426786ff015603542e884fb0e2e1cec14c41b98056006c29b86730e3e180406a8749059e43b47e5806f209a1432015c01b0ce200ac70084d709aa01bc0ad9186805719bc00f86670056291c5278a4b22e205fe6968a388057199c7d98537003600ac328801f0cde098c39588f716aa1d4c188875111ea2cb43d382c1005e04146bf83470705049e4118a3081ab133c19b897d0b4d00ae00f8a37005629145268a2d0dfe0f143898a02805f007c518801b0a6e19cc7d9866f0a92208c26783370dfe02ac87185d115d613ea00dc01b005e133c3398537066e02f639381b91c4e01ba017c66f0a6e02f40178a4b13e228b44ee8f53142500be00f866f0a6e00bc8c886510cde14dc00d8601005e049c93d89e5139a1d4404f890d1a86304427384c101a9049e00f802f02e9035681b8ec480f727d450b89cb13c20ae404f86ea805f006c647850d0cde006c33985370c021c7c06a865100f605fc017904d0e3e05f47c2407b93d227545178b29141643d418b809f121a1bac41782b705723c8c87689bf0292296c03d84070a19035621e86c11016409205ec66f0ca202f44ef89d521c2274205ec01f0cde199c39487a7003614dc7d980bd13e628548c8825d0c0a1c9c52d8ba11cd612644698501024e0b1c7218fd6817b194433785371e9e29ca00dc01f0cde199c29b86731f66194400d80bd01aa27bc4ed88ef23d6284206ac0e70ca2035417289e113be27541a289cc85cb1cac47a8b2d11fa317c47b8b5514e6293c51789f3142a2da477386df04ba00047eb8313108d03564eb82bd08a902f6394801f0f4e3dbc05e82e50e52007c8c88a39149e34b406a91e285cb007c3bd89f513d6)) (q (ReplayFast.packedGroup 6 0x274c4858f511411206e38f881b193925863448b6908021b6c38f8a7f0502293a4aec01f0f0a293a42acf0714ee224a40dc50922560f14071813b0bad1ce62868c8e8dbb1eac42a40f58db61a6c2008a7f0d1203d436e8739110e285c4e58a07095e29bc7418a4f066a0f2c4338d508e731c7c3cd8e5281eb03d436ec6db0e3e1a2411c40f5859229fc36d871f0d123a0c1e5869b0802294c36b8bf3149e290c4af89b1140e221c4e591cb0d221a3c257803707f2219c4358d3b16aa22cc46e881b01ea2e8c512858712d63b8236dc69b08022db4470469b88022dda34cc2cf0dad10062008699162e291a34cc4010d32485438f8a7f04c6362434d87830eda221c36d921306e22cda36dc099166e0d1c6cb469b8e9a485438f8a7f0d121a6c167826318ce0bec0718e8312c223cc0b185d1179613fc03783e5048d1a6e2008699a42a1c7c164868916f208e493c44018d1a28a43b6868d162e290434c869b12ba3d0c36e88b1115e350c69d8b551b9e2a3439c8b85242a1a2432886db165e3a0c69283ab07960fcc200473994823e0462d804323991b763468b1714821b743c18f8116ad1b764ae8b6300721db47a1868d13860ae458b8a410d321a6c90a871f0d123a0c39c83cb0b0610045d28167006e0fe4433886f16aa1f146e78a8d03361b745c2c7510ac63aca5b1c76d0d1a2c5c52092150e3e29fc169896900762e9476a85491112386a4aec68d242a29fc5b1803b0e3e2d3c167895d17ee270a5b1ca7f242a1c7c167874b0d1a2c5c52085090f063e045ab88b1115e350c5aa917f212a31f25abc5911daa16dc36d8997121a31f24aec68d162e29044d0894f0d321a6c200803712ba21ac69d88dd16ae22cc2c88ba296af08fc32f8c4e92bb1a345d28401242a1a244ae4b1794fe3222568ca1f0d1a287253fca7f0c024852008c71d0f262dac0084a879ada01341028c9a94ff2d5c3448a8706b229fa06ac263178e03541ab8930950f180454348958a9e1d442c68b17122103d62c480f511292a1e90a8b8511c2007c54348e191c228ea543c619170a2e1c5b18bad1466286c568854f150e33da5d6c61b0d162874568868b1386172c5c3c9fd0d1627fa5c2d21516ef29245b6c68916d31c741ac879b0f152d8e51c8a470d1629025abca4911c2180451d4b4596d228e2597c6010ba52b96572842896330c445804abd8d5a1922444c2cb190605f41268889118512f655e84bd0a821514249800e957b037455e40d58676035414a4b138f563f4c7ae473b986a058c5b68d4e882b0f1430c850908321054245873a9603098c9094aeb8e4617f415a86c903a513be27783419ada0d0457544ef89de2c045b280ab068613fc2e88c4496032c4c5808b76962713bc27f8b01878e20c2575cd6d02c62bac6224afd877e1762575cd6d02c615ec5b284f70bb11a0e2c48cb2891b153c246404f80ba1a0c0274ad9943e41744ed46978ab61f3220ec69721590026004841c954b027c50449af8c1e2e8245ec6070f4a0b246008e60848700dc45e824285bf159466f40c98b12153c47b88ff16aa33e43aa81f7113213244d78aed1136148c60d82df01912a062ad8dcc94e714345594a6b8e662cbc8064a5d858e09bc86d498f858e05f401d913a8c5718ac29046d3803e361c35e80430da6262e0ba811e92fb1c9c59b49758f4a29721aac35506ae003a4b2c79d0d6a0d4c6e546a797b21a9c7f849518c0a104a477c72b16ae1bc2375c6a716451b162aa8641898a3822215c641023f047c3d08950823f10ac362860d023e23ba242c335115d047e4f986c50856183437589e5023e26244f4918309091b1636289f513c60b9c4f786eb13ca047c21589e90b2232a445888ad0f862cb478383cb190a3a0a4a8ceab08551b1600f89e713c60b9c4f786eb13ca27a44a886c513e52546375842b0f262c4a477c84f13e9234e01580bd03461752242d0990b222eec19a8c21094a224c24288128d8b162436248458f4a2c4a41fc7a11d551bae08f842b0e3e3dd44f789e90dd60b4c818896913ea278c2578ed504722eb445646eb9eea27bc215871f0c0227a4375811f136e00e439c89e3006e12bc42789f50d663b540c188b11d7e34ec1d583fa8e73180428483c5082a10641f1873a8dd710ac19bc2630e3e167c57e411f823e2d12173c3790855047e4f482e713ea0cdc08f856313e6153439c43378aca154439c89f285cf27a42a4801f13ce153c4f98793223a1d8a08fc83f13ca10ac17389f30f42047c128c5091d01047e41f82e713e61e844f4878513ce16342a48e6513da0cdc4db89371312278c257803704a23c0c1fc838d22aa314c32b891f19f2047a128c68d13ce163449b898910ca34ec59688dd0eee083c128884485cf0b9c41f89e521b210aa173c9e3107e27944f4854f13ce133c2a4842b0e3e37e44f680bd1c4e423c21f82e70dd5222605e908f087e25cc37543378eda1b644f4883f13ca10ac38f82d30c1e2d8c4b48a53007627cc126854f13ce2fe40be837504a60ab40548337118521fe09d8164907f136c4f4854b0e7249ea405c26f1bd51e560548dea8ceb166c5c2442b885627946c389e70cea152c4f4477b98262a944c14675859210ac4f289e9168a19d430c8d8713ce27ac36b89f51c9a22244c142439d76090a362c54b195222c44578d4316aa) (ReplayFast.packedGroup 6 0x44402e812700aa152438484cf042e281c3be8fdd08c2119c6a484d30a7e04d476d84971ac6022a09ac13508e614fa268c72b045f2c9c3744217949e28c42b185650abe293452489b112be12bc39588f711fa2d5462f886b189e134410b875303de15b46d641118ba63d7c34340558f4e29345248a31075620fc384812700ae0efc1e383c5140e12bc39588fd18be21ac26883f307961a2402a84e911c10156527872b11fa317c627823b11fe33e447b8b55099e15240178bed0c92015409e81fb045e017c80384b516b6161c41b81211b1e044241fca4f18062932419cd4322bd1f162e983ab22bd1df630184128e8b00ac5f645278f721f343f985270f611a6e2d984a70be7396429045858e121d5452744bf81e603dc06144418b0a27d2200c01906bd0d9e0548fa085d705540af805f096a0bd204dc61906ce0b3c7e584bf06ce29a4134861904c60b3c49e816305d6026c1f3436786ce29a41348199088239342ca8401142236c45074401880239342f987708d23287c2c68a2a8be7246c48c8d4316aa316c67b840395b228aa134c0fd04d20d9e021898a84d30d9c07ec619059e3f2c20180fd0baa174c0b183c3077209a486b869b00bd100e30c8263059e24f40b190ed05d60f9c3488403227e1b0474142eb8c320b3c7e583c30772435c175805e86cf0d9c38f82c916f2262a1b3c61901fa0d9a2e6cc3d10c241aa220ca23148e290461e891b1a86165476c43678baa11042e94029805600a41b344d587861062220c92307860ee41af43ff923e33e448d87c31a8631ec5b9902917d50bae5a18b0085cf42c4337905f0ba640541e183b900f203041af41999eea066430c804705ce1e841a542e7833218647ba804705ce17540a485d307720f0c1c089cb149e049c17589e112460ae452b811f00860d7a175c1991eea186417385d50702098c0ad82eb06cf361c45b8ada85d706647ba8381142e186417385d307720f0c2ea816300be056c5a18a4f024e0eac16e84e11a86243422042e783323dd402383811462194426a866f0056293c0938901121a24447268d4319f217ca0ccc9cb033227841678a0714620b9c35e860121da011c14f850c85cf28ec3908f751492172c51283031b0d0a7e1b3862c833306643688a17140e28c45378a4f001a221402285cd108a0baa0ccc1991eea011a0ccc1992172293a0ccc9cb057209d4503803714620a7c32882e710ca21bc02287c5033228ec5ba91c5241628920ccc71f0c021acc2ea816703310b9e5188a0713960ffc52484af13660b9c78143ff9396281c01b8744853f1d344e58a07006e0a7c58583ff0e8b1d144c983ab07ed0ffe5188a49095e2aa44d98f0300560b9e1ff8a3a853f1d3413a8a071462238c41982e714922aa4628802b0d120a7c5f642e793960ae413a86670efa264c0a48923077e0f1c57882e724160d7a3a2c3cb07ae22e451d46dd8e423322175ca17140e28c4524804714de293c09382eb0c020cd44578ca91c9a010c0159065165d0bae1758a168b9b28ec6c385cc85d70bac51d46db9ce21aca34dcb4324251a3e04c8b008b0b33944f0444196321d521bbc5851b0d0d7e324864d092a110207ac36106be003a023c4550f0a289402389e101ea24346a18a3120ba0dda22ac45500f603d44878c5f14862924527865309a2281a22ac04713c2290c1c08127149e29243298454808f1a3c03d8a4301ea243c62f8047140e29bc5248a4f0ca613462688a488d1f29240238a0701ea243c62f8a4300f60ddc527865309a3314451840478702186407a891119f2243450b80471b0e28c464481271c9a2942023c04701ea244467c890d1a8613445a88a4f0e1228c472685f3a2be0eac36e44d192ba1e14023861901ea24346a1915f07562cbc7af809b8d0e119c3484047854e13443c28a4301ea2434524895d0ca628c46a18047013634448af44d18c3632245248a2501ea244467c8a310e1231e41538a06882b3a9408f42d185a237fa07ac0f5142e290c5248a3106ee293c3298381082a011c268871f013513465038a49139612bc01b807b1486293c3298c5111ba34ec1fc83cb07f60eac50b84d10c02026a268ca431492293c329809b17e6175c5978f5f1d4e056c5e580e30be5011e5218a49149e194c518861b008e026a20ac0f5142e0ddc1c08a07148629245278653146226c44af807b13c245845468dcf0ea215243848563099e012c42d84151396186c04d871f17e643f438d84d109fd1056257803718a248146e843819d1e0b4c01c841486ef20fc51d8a1700f629243c28a430b7e0e044e58a2506ee28c21c0c99b140e30cc7268d0886ef172c50385091639055e3d082cf06760e041c4811506ee04a207aca4301ea32240ab43ff87562cba0abca311492419c52740f589b6180430c8d8702ad01ee07a86db14fe1a2403d817d04de3bf42fc83e306a901ee4b080f50d120ffc03d8b69110d0ffe36d871f080229fc344865123963a0c1f3879b07fe1d1203dca7f08021a6c36d80f512c21a2403d8b69148501ee3a6868921b21b445b4812711e2285c4888d4119f20eac34780430d2201ec6fb84031d051a46164871f0d211b76164871f0b66127c348ce5115760f841aa80a9055d1a3e6a089b10d1e1a441f7868914ee39341ad8203084a1b7253bca25181e1e6c34c811f04a2))) (q (q (ReplayFast.packedGroup 6 0x43d422c8651036220e45ce825d15e2215c0fa83c7077e306c1af87ed1ed108a600f805716aa0c5c3aa8e490e9a165415e831716aa2c944a387550ab643d422c81b110722e7412e8af103ea1f443e688210732226c0f2813110ae0eac1e289fb0e6623f44358229153a00dc1c980c6845320e4767863104510e6628d9041025e43a21c9c39907ed0b462578dd08453031c17841e583ea441c7a4405781f21d341688393003e066402b81e5055211520f2c01f1b0e066430d82290882174a02bc393003e03e416881e50332186c3a681270a1200ec38f801f0332015c1548888872703e45aa83170e9a161418b843b072511061df84eb06cd10ee5aa82c90f36118c660879b0eaa36fc70d83dd9e2e39821c9c1b111322e745aa831704ba3dd4164879b08c628ac4a98a1f198227142a78a3505721d5c61484c916f614841e9914285a303e43bf8bb7033103e67ba8b55062e1d5487a84590ca20b4426d81b1173a09741c983dd144e251c5158381151a001c4fd861b0baa052414480f90062203a1eec393062e2d5459287550a9243d432882d1173a1db41c0831704ba0964267836109fe0efc1b3439385a20e4c18b876d05aa2d54592871f0eaa152416882750c020e0401d83dd143e222493c43dd85a20c5c5ce8b550eda43d432886010baa052439b82b721da0e043aa82d5164a1c7c2a48dbf05720f7470d888913850f7638f8601165e0efc74384eb02fa234c4de439396aa43d43288b9d062e18042ea8b2f02920efc39b82b90f2a26fa168cb9d16aa0c5c12e827505a20e4c7fb90f50ca22fb40a48ac705110e4e168876d14162d5418b90f50ca2361c5ce827505aa2cbc30085d502921cdc15b8cc10f4a470c82f91e110164792168cb55062e1d342ca875480172cec00541b185a226a47ba82d1135206c44c88b55134a0c5c4cc8b2521ea1d546df89950ca215244d084cf17b60d9a1b0c099051205245f642d1857a06c44c8885707560f1439988fd10d63db20f2cb5519c906c672e855f133105661c88f3081ff0e4c2908f07089211ec059c3b310ba0f7202bc549003e015c527843b016606643bf8f75008e00ac7c985d309e2129a059c0ff00ae007c526843b149e0b442a48a31005e13a40598f6f02be176c27b920713c2337c18b815913e902ce00f8a4f0e5e23dc5aa80b308821d54090c16119ad02ce5aa801f149e09ac3aa8311016503fe00f82d100ae293c5268a310e6623dc5aa802f087615243aa831101fe285c0f2826b016702cc68381b122120d8409041e5a38a098c16082970132079207fc01f00ae293c2a482d1149a13a439988f716aa1d54188843b1ede05648e2826301fd056621d801f00ae056401744e980ae007c5268a4f05a215243288ccc8877007c02b82dd0c0217fc0174057803e2a6402b8f89116e10ec16e8e010c0a466c8e242dd803e104c16e819881ff058c07f85da88772a6402b8f5e864f066438f862083cb293c526872f11ee2cec5aa909709cd05667b785731ebe19f41938ae3077e05640fd80df03c90b7630d841285a3007c16889e105ba0adc274802b087629340238ac312e2330437689ae89d3007c16889e105ba15245f6815f15323dbc52784a709a70af452644a7803e2fb40af81551546010c1d584411066243221dc01f05a2326216ec19913960aec52642d1856e007c16882dd02c206644e582bf14990b7616e829c85a3007c21d8a4d03322b4c16884f3130d10ee00f843b02c2120615f89ca88770adc62082dd809a2fb210bc4f709e21cea02bc0571532007c2b88a1707561524708896d0332272c4f08a4d05761eca0d5c8b708763ba42a240b3803e02cc527882314860b544af85130e8e2cec5aa87510eaa19640d5832083bb17fc20941ab803e3f4450b40b3803e293c0218a4d142e303447b808b003e293c4118a1716762d543aa894d003e285c5278a4310462d543a8865b12be144c3a386d1016504d606e8ab881672cec270889b08ae02ca090cd5503b903de305841281e7129c2c585b2817b0cec02ac263230900be5268a49005e015405e8b8f0ca22d1c3be8d2514761c245128a4f149a28c44af8e4d18661cac44f88b10ca6197406485c10b861a6a05ec055149e00bc524865f0cba19445268a311362257c50b8127171e2374486872b11ee23f459d8ac501e6180c3be8a3b144a0b742c28ffb09c203dc3e68a8f10b2107405e40f38ca21f1205fcea5088102f61f783ab216a0f9c1c9838d0bca28ea045cb550de101565268a31140e292439588fd10d612bc3d3802f149e472c02a83ab07f623fc67c88f716761944045874f195e16f42c38037017e272c2738a17077e0f1c72682eb17d9022e0178a4f149a1cac47b8b550ca216145f6808b024e1d52045ca4f005e472c5188a49149a281c39588f716aa16143d3805500ae23f443584af07560fec5ce8651077e0f1c0a4803713963e4c0af815513c2017c15e8af1096a111c4fa4055949e197c32e865100aa1524384812717b6133c2e980bd082501565188a4d140e1cac47f8cf911fa21ac5b388f716aa12bc52789b112be32bc2de81210eaa0c4407987cd10b2022c50b89b112be174c2ec814900aa272c01b8e3907f212040c2408b92be136c6e885d30bb200dc4e58055835623b2017ca4f149a300c02a8709042e281c3be85d3005e) (ReplayFast.packedGroup 6 0x104030803d01fa3acc0ec89a900a6261415d81fd135a08bc4d285ff15c635e42eb81d91352014c4c282bb16220eac328803f00c60104030803d01fa3acc0ec89a900a6261415d81fd135a08bc4d2808300fe2d9c0cd816701de26341e28f9513221cb447b81b113122d5466687530a920c442aa8995026a035c87781aa81df0214077422f81060214329822e83fb014c4c281d913520aec01f80630082018401e80fd1d66020c03f8085060623544d28603131a1cd447e8c5f16ce21ac0cd816707f23db41e583ab0bb2194437186890d1a07f42fe4303860623544d24303857609a20ecc99903b226b43cf89a501fa1e144ca830311c633e4144c5891cfd07664cc80fd03b20a24303860d06c22632144c99901fa076414489910bae0f144c6811d06c300fc031804100c200f475989a500f637e420487468513157c41e8aec83b31944254405383b226a402981d9135203f414483030d7a2692181c6d900f63bb2144c09903b226a438f807f010223743f380c3056e0a5459b8371198107660ec809904830afc58a807f01020afc06141d983b238344d641d9857e03f439888f716aa00fc031804100c200f4759829b062224246df86511af2269207ec727051226b40c4824103b203f44d489990e5623fc67c8aed0a9e157c4ca8303132103f604180850d321af44d28351116222cc69d8c5f0dd2194407e8b2f07563db21a8c9991362164493043279af20bb60a482a684d3020c04282a70e66052447e85d518be35f20fec72313610766134824105da07641a885d5064e07f47d985f706520672176c2ed134a09a44c282410106021438f85d51352194415d822f845e1cca0ecc1d906a30bb44d28269051226b41208083010a0d442ea86890ca200ac4ca86e511b62d546cf899886a309a412085d5005622ac32741d984820c9c0ec85f6864f09a41208de483b309041188269028207640e782f7064e1b0432189290bb603640678b90864f17d41938fb301a6033c1f2800e864f176c323839d08ba037c66e41d982823f240ec42ed9e1a09a60c4892304d22694154c667157909a64c28189124609a40a48289135a09040418085055226a438f8ebf165e39c409f86510bee409434486c30dee1b9446d8b5500ae1d4c4c4831106a109a60a485d1157a0aa44d4818905da007c544864d06ce133c13491e485db192432686c120290a2612090b10cde0d2c0a485d307561e844d48289130a0aa615d82a78e5a2bcc79b428986760dbc7d689950a920d0436f899084831804301898d0bfe090430082bf135109064d289a9010601fc042873111fa317c5b3886b1e6e0fec0a483ab1afa17620fac1d90862192a0f3cee5048107966e28a1e83bb02dc68e4199a1ae053e131905a826f00ac3be8b46808f06643bf81dd029e04dc19380470332292438f82d30c1e294c2848a0703ca2cbc2ea83bf033e3a1a0f2c65100562aa20eec14f026e0664169860f0a122ac20a7c19905520664169814f13c206e630d881e829f04dc02390b9149e28ec2848a07149228c425783d70332186c0dc85d3075613ac1f991b110ce02dc4fa4137833214344cd8a4f026e0a9c4f041378a1a1d342848a17024e1b447a886fd13ea22146a1804310a224345128e4d0a4616140628cb8816f08a405b87bc81df489c62440b7829e062411480ef016e008c0d8883916aa0c5c12e8a31164a43d43aa81f508b21ee43f98136829f2e74614822901de015c2694137987e02dc5aa90f503ea0c5c3aa84590362008c7fa40ef816e008c0658057036220e45ce8b55062e097409b8a450d9e43d43aa80ef057a37240fa8459029d04de09b8007031203bc5aa83170eaa001c0c490f508b202dc0fa8023036220e45ce825d057a37240a7c7b90f9a1fcc4008c3f029d04de5aa805721ea0c5c3aa80b70ca205241148e49145a07747fb8a130fde271c12b82c7036a3ddc01d40ef816e2d5487a81f5062e1d5422c80230362079434b40b7973a097418b80b681972e7418b825d019602de05b87368197032c41c8b55062e08a46df8a8d0eaa43d422c81b10ab6008c3e8882103ce146c401825d04ea226c4168f48819708a413a882d019610ec5aa83170eaa2a346df883901dd032e16a827516aa015c11490f50ca20c5c3aa85490196136c5ce825d1442477422883610a223dca065cb550362015c23189570452284c14588190fda1bc45268399062e1d5487a8839173a0974065828909be115444d813705d9118e1cc8b5504522a3418b8dbf0eaa20e421d8463142e1b3c077c0cb01de43a40f3812f1fe62072065c02316aa43d418b875508b22a346df81b110721ee43e887f31042032a231c43b00462d5418b8dbf036220e4378828b0fda2064065c0cb03cd11565aa86f1019510ee18b8b9d095504de1a481371e250e665aa831700ae08a43aa90f508b22a340d88b9d0a263ff42ad88a9142e24fc3e686cf095607965aa83170eaa156c87a8459036220e412e839903c9079e18b825d05da43a410d81e683cb079444d43f792ae299a1c9c4c91ca90a1630b8257058e06d2114c01f00ae2e745aa83170e9a097487a87550ca215242ca8e4904520e4c3298a1f057a2bc414281491af2286c72a809909823b7489a439396aa007c1148a191b9e015c18b87551c921d342ca8a1d057a250c5aa83170eaa)) (q (ReplayFast.packedGroup 6 0x1cfc6a18b55131a43144c8875520ba1014188868f130903f603f89a9026a066c030803f00c600f402080f9074e01fc4d48053130206ac4d8871d0f2626647e3898d12f203f20d5c19b00fe26a43cf89a500c200fc031803d008203e41d38053130200c4862898c833701fc4d487a101f2361c4ca89910f3e2694030803f00c600f402083a700a626044cc874916c2263207cc19b00a6260407c8985133207641a38d7a81f301fc4d480531302066c0d589ad0eda26641a881d9115e0d1c07c8dfd13110766040808501062ecc5dd41ab80fe26a40d580531302183c38f8a528357014c4c0807f059626a20cdc9b100fe26a402990311301065e195883a83270584620415186561c5c02885ef0ec904de069805e81fb0a244cc40ef816e05ca03fc99900fe23fc67c8e7f010716242c8874680ff01fc397406b858601aa03fc0ef134a020c4d680fd0f2e26c403f8e4081ef058405e4083810603da03fcc5f10d601fa041c26300a6260407789a51332058415b829521ae1ca40298981010602140cb84d1132a194c4a88dfb134103f607e833b01ed03f607789a5010602143b2865109a101fe03f8eec81df03bc07bc2bd130903be0298981056e03bc4d689990e5203f42a7899501ee207a07ec193133103be12b90e506761e8c5e1838906ae443203fc68900a6260403f80850d2626740be87270bfa2e841e5861107f22632035c61d103d014e07789a9057e03bc4d482a70292090404c8053058230d2029c0fd00c200fc031803d0082014c1d380ef13521cb447a8045010601fc47e8b67033601ac2f18dc5132a09044358a7b0d3a26844c2809f026e2642035c061007e018c01e804100a60e9c07789a901fa06ac03589ad0e5a23f456288b519fa020c03f8b67033605ac15386d9124e090428287a905461ffc466866102a209fc48441ab81fa018401f8063007a010402983a701de26a44d286931f363bb2035c0ef135217840358985067601fc07789a904c63cdc0a480810536026458d406b835623fc67c87a301fa06244cc8007131201ac4ca858d24c106ae0778f7881fb03bc4d482bf035626b407e89a5136219fc4c887471332152c07789a90102021439888ff19f216d42c38d02835703bc4d48c4901de26a415f81ab130a23f45b389b1010601fc0cd816703631c941318bee835723f45b389b101de26a4041807f057607740cd81670faa262207ec0ef135203f44d687471332065e2a78193995a2bb207ec9b101de26a4041808513321e5c07e898505761cb447e8c5f0dce1a2461340fd8f2e020c0428817067615243b28aed0ca2237a077c99901de26b407e81358f0a265207ec0fd131a018401f8063007a010402983a701de26b43cf85cb134903f607789ad01fa26c43c9801f0e8e26643cf89a50106020404281350d1201ec5318587032626442a589050ca232020c9c0ef135a03f44d881350f3e08cc03d413581de26b407e89b10e8e26643cf89a51dda238c67c81350e7a264209ac081010a152c2de40fd81de26b43cf81890eda0e0404d40ef80a63dd407789a5133203f44ca83811b0d03f60418081010a153c2c489050b72194445786190e860cd44c840ef9eea2694030803f00c600f40208053074e02044c689990e261d043a340cd813e2f8a049c61f0239014e07e89a5019a261407789a900a61c640498679135a07748cd8988812703f44d280ef1352024c19340fd81de26a40498083010a09a439982a70c0623f40a48c5f10d61ba42438f6c81df00fc031804100c200f407e8eb306f2269403d80831d561e6c3d089b1135a26643298da0819b098c029409380a60ae4131898480a7014c0a480fd010601fc0428093131a03bc4d4871f0c0204d44d2807b019a065c0b385fb07962f94776413581de26a40d88053029204d404981ab032506c615b897483271af4300871f0312020c03f819302ce1aca0d5c81519f20d4209ac79f135a1c7c041807f010202143b686b50f321d1c4cc8583056e153c0b381b10b7903be15f82ed00a5024e393809300a606ac07786030bf63884344813b0d6a26c40b386b71352052409a8597132a22dc38d4135810601fc3b8891b0fc62e4c0c98e93056e091c4c240ef8c061e7c0778e83133226b409a8990835705240d541b19986064a0d5c9a50c061c9c041807f0bf617d40b38689032e03364728eec8127014c0a4803f00c60104030803d01fa3acc0c48083010a0f8c04989a5019a06c44d48b8f11ba1cac37388fd0d1a2d9c4d88723035506c64c889a501060204042809b00f61db43a389990a9616242da88b11166350c62f8c7b0756212c1f340cd9a4a194404989a507c6014c0a4803f00c60104030803d01fa3acc0418085019a06ac3f188dd0dd106ae041807f1e6e065c15b816706aa0ab2066cd250ca226940418723136226642c88cd281271c9c1f0860300a6062406689a90f3e1af44cc89ad01de264409a85f71ce204ec2e88b3f0126059209ac55f09861a2435a8869136103be301825110361bb469240cd80a62ff41f08149010601fc077898502c6056c02f8b43026a1cc447e88f516ce2cb40c98167019904d615b8e3c819b0f8465a8bc50d1222944d880cd201a025c45b899481df014c0a4808300fe0aec60688fd11ea2d9c596819302ce32d45e286890fae26c2029c03f00c6) (ReplayFast.packedGroup 6 0x280c51b8a210d2616343b88ec1123a152462f90b321b9083620984010cfe1cac47a8b2d097a35b41068ee30ee60d1c1358dd4841b19fc85c82331cfa1004209832b090a1cac47a8b2d11fe33e425e85491ada078c18681cf0eb623f462f83f713f2286c25786930dce08ec106829f02be18921fbcd27096d0c364a98a01145628d43488a1f061a3b2c7c185a10d520fda25ec41306563eb2242c57111d2035c13584bc8827189c33f90b9080212142a8872b11ea23fc5968cf90826254c5008a2b146a1a444f78a1f169243ec2d08ecb0512078c6b684148827189c33f90b9080212142a88579096e10542a48d270826289a2a8c74d12ae28b45228a03146e28842c684af0d263b043b885510a9a247462f8c510b0707c42c14579943227e450d8a2113a6279c2578693181a0af43678cfd11fa23d459a859318be2cb41a4824103e21b9c41281e689d7279c15e8c28896f27ec4fe86931a2910062008485a17212da209c4eb21721214018829f08262882275c2332172393425bc413053d12163499076882f087c20544159cfa42e433f829f1f5a18941b8837b169a0f1c9118e6c880308cc85c8a4d1462281c51283e394761cac2dd88f4861b29145158a1f1a2a292214fc66f2162174c1e383bf169a1bcc1af8fad03f635b2072c5791ada15c481e80e5061907362bc8d6d0ae20734200427387c612dc20b42598e423312110ce7d0bc501ee110879b0f421e940238a23143e28641398a090b2a01ec14f8d6313a609641f78e4d18260ffc3b88381967622bc5ab429f844209cc3d2879b0136096203dc29f04421e84139859514461e6c02387a51c9a096404d86192102058418890d70cd237ec03d425984421e6c72687a104e616545048a190f4a287c51189f904b232a43008484853f047c11087a104e616545048a231ea2274a139c22114321e6c3d2838104e6180412c427384421e843d2879b070227e450c8a1f1446011c1398df9053e2872139c22114321e943cd838104b239344e98273082a08843cd80470f42288c02b8919084f109c3b84273844228643d2879b07021b7412c80470e421acc0e88e7109d609ca2fdc8eb01c517de4918b4a8bcb1ea427b42218e4238141108eab07ba3aac50d85e513f2088450c8a1d1eea178c50f906d144517961a2822184423dd450f42218db23aac50c82210c3209622f1c79f06b21612254ce7d0951178613289408b7b01e403a847282131e5c3b3876506b21e5c6688b650d0a04241c28725058e3f6a1a1c10d06860a5a128d24b04a116965a68fac8107169404145b98e4601e4365905483db318c2ea407383da0f1c03945b5833a192c2f8892a886b226444943a588422ebc2d040838cf21e8c1cd85ff169a020a162c3d7074906ee0df81bb086906a61d58702831b161c2a18e4c82af0e3c2248ae5031903563cf82c5017a1e840ab81a901a916ae09d82b08b17012c42d42b184da0ac22c2c72115e9134626884288b07089446786628adb27e42c489fa8acb0f144a286191f5e244c01c40638c3a15ec5b280628a0b038c27f44df80de13ea24ec07900ea38b2106c76b041a35b223dc0c70a45004e39380e30306004a225c3c70a09109e344823884031c841698bbf00764084702418180b206041008ae285870b0c40f43698b56461a0e9c36903a50ed684680e285c3417c2ec421d83060ac20c6c4490769000e00180fb8b7e1a4c24e87711236246465288c70bca11ec70b4003975231cc722821d04a20b84117887904d21a4c70b8fdf000624344878ca51726317c626872d0dc204cc0c6817080071d4c3a880fb03d2112c28b81d90006109a10ec5bf0d26159448e8e9b1dca086c26f821c8acb1a4c62f8ac50dc2084c626407180f601c2294c689242a08e639382388a4f01e416383551611022648980888a0b19ec2ed407180e228fa27bc65b0cb206d2274ca2d23e2162400f8a2089bf3cac46d44d38a521494820855103f913461178878897b133c25e44ab8f2e0d4c0a844a990c6186c00444a78af235b45a686850ec90fde12081b4807b00f41fb4487807a3dfa231c03d1661117601e852688ab00f45334243807a090a21dc03d1625107601e841c83ff00f40ff4435807a312a0c2c03d0309102e01e8812881300f47b04405807a24b2145c03d05150fe601e8a8487c300f46d643b7807a33aa1d3c03d17f5031e01e80c6873300f48944389807a3cea190c03d06410de601e8af886df00f44504361807a41221a8c03d15950c9e01e8c6a860700f47d442ed807a3d8a166c03d1e510ab601e8f3e854f00f42054289807a3a5213fc03d101d09a601e8a6484a300f43ec4241807a1eaa117c03d0f7d019e01e8066844b00f43e8404b807a012a0fec03d0f99076601e8a8e836b00f460d41ab807a39d20cdc03d0f95064e1eb87c0826b415c22f840081fb193c24989a281f3089442640cf898a152c64f408584c60eda041cdef0ed209546b64081915e16ca03fc2cd03260b3430b816104ae06d486b867b1782176a031cf7702be35b2030cacd13a9014e0eb81cf01b2033c21a805e808309ac6f5403f8c4228aa01ec07f135203e401e89951b0e014c4c08999010649844588d3b218a29ea01ec0fd135a018401f8063007a010407c83a700fe26a402989810102021428989990106153c2dc88b1115e))))) (q (q (q (ReplayFast.packedGroup 6 0xa421ddc0e307761372161cbc914490a2e7738241051501ce03d8a2100e60afc4de407389e601cc3a6859502c243c4188807b0f0e2882039c4f513f213cc03d8a191442098c2848a1f0e5623f462f82c30c0a01cc50d8d691439142603f84f289eb01ac279c07b14420af44e944f1843e0942272c7b50ff10ec61b1872504d62b7c08d83b085671c9c1f482b304de1c6a26fc587100e39321f4c603078a0fa4131826d1d7d0fa6393871b05671c6430189130e2a0f141f485d709be21fc15983550569137e1e280e302b6175a26ec0e309bd12f647f8cf91ab2102a25bc8f711322d542a78d9f0c5e0322258c6511f6624240558fb0892b1c8c65a414b8a1a052a1d7c8b1121a246c6b985b30ea21d541d784530641123e3928bd721490ec686a8760825f231c5ce8943141201ec510809f057a1c3438884c70f923724143831d092a287c24783b1025e102430b89bc891f2cec247412f8292250c1d583b10bb607f402586510cce1ec443c8a1d025e18e431e847f108512565ce8a09013e01ec51082bd0e220a1c0a487c9063a3724263870d16aa2cec4a1872b010e23f4247840903b207f456283ab09ba26f43d88751025a19442ed8605143610742f3448f9412027c36684e489130afc788448580ce20a223cca39144e3d3c6cf447582be3dda0a6c563029911065ec8413894a0fde2058774879b0d1c5e3435d90a23d6214cc58b0765010614c804109b60b245db850d0c1a1b5a14cc04109b60d7414c850c873f157c63f8ca885330b243cd86d716c2187c14c435d976e0102090cf0716e611d463b404180821c843108121046f05d411b42cb8b1a2cb43ba84a521f6102a020c04109b6157c00d82cb1b0e01ec366839f079a24641ae8b55113209ac3aa852306223f521e6c0410036048416584db1b0e1b3402387210ee23d141e684db1b0e24346a18ad90d2631521e6cff71a6e047a1cfc04705960d1c6bf834d06b90dae48f8cf919520ffc4e7435d89b60b2c6c386cd024201042af811f02ea186c84c42cb8c02136c165809b09b60b24390907085970b2c0be82ab0c1e1402090c0410abe048448d89191a862d543aa83111fce2c02090c04117be011a049cca91162350c7608c548083010404984db06ba026c0908a2a86bb0d14020412194ba048211bcd5f023d024e049804189b60d7403d8d87008208dc4ea435d86ba0e7c515435d8082275426d8721008714345cf40419eea0dac51584db008e01041ae807b0086047c39c8006873f01041b58a3080830e7c2aa84c509b60d7456384e312c6350c32886530c0224345978a290baa25648f29057223201040b2439f89b60b3c1cf8121824228c41a2836a8243289c26d8d8700f6155436c876d1dc60d7404d801b0ef619a409089d486bb27ec26d8d8706ba01ea1b5c4db0df10d760188a2685f70c6c14442eb81b20c220e4c4a504d106a623c82410f5d0126258804b1105004e175804900260bec51c40138c020b247ba81c905d628144e48a2f0c021c843a585310092293c28681a900260d7422086010e422cbc27f8fb301561b6a1aec6010e4213c42798b2f009a2c0436d41a9948e29046299155123606a45c442fb9eea142c52342eb80920bac17ac2c91eea29744b4809a85d70124527872105923dd45df8b45145e45c46c38a150ee20bac48d891f132e33e424742eb8a92165428485648093213c024860d0c3e188c169c79b05330f741ac879b0b090a4609d8186823b0d8c47540498522047402442918c2601265178a05004e2724523801f00f600d42e58a38806b1804427402984ce427200dc721005200d400d8e4d1b0e18040248061059e1d2c4c3809b0a1908de3008721059e41c2024c029003639346c38601059201240e4c17d0a020aaa024c01b008e00a47268043000e047a00dc035080200a400d82370e42161c00f879b1e3a009c4858e57023e0a4467b890d105e01241e6806080931e6c00f80350e420b3c5a78cc10c32072201ac029003600d43b686d31c9900d602387210b0e1e9456a8049053d00a63908029214200a42c382d31c9a25ac13182eb059e1c8401a874b05f623cc14c84f309ea3e942a1841322c50a661679213053201342e88fdc85d71c8482840358e421804828803485a700a400f8ab30d32142430081c980f6006c11b8401053e0fdc6528e070ad900a600d82370e42161c03080291c9a01ec3cd8f1d023e0c5c12e878d0f120d743448aa10d761b24200829f0ca616fc1fb88c50a2a1fea014c02905a61c8430d8bbf007612242678587100e0bd41df83c700be389c25a4029803e05d4905811e80371c842c3836b1c9a006c267802b0e8a07240d1905f0e36047c21b826305d605d200dc58706d639346c38043023e006c35e91648037161c1b58e4d0086361c014801b0c0217542e9905f23ca297404d40298b0e0dac72682630051104e03b824688032dec51543f78ca623244868e170a2e1d42050c0a107f10c3612084f6853f08ac5134291845626fa11bca29045716442c48047003e01ea0e4c72121d6010a024c78d0f121aec02441298cde083419d876b1ada04a40fd80bc8253083433f823306761dac2bd8d6d046e4394324864d15d21254094800f039208ac148837e846f08cc33f86490c9a08dc36a420da17219fc2008413065612141068a2d148a) (q (ReplayFast.packedGroup 6 0x1a7462682a312aa245c0c482ad04a204cc1e88873186104be4f38087144601ec51080c3025e04d45128e4d1a5a19fc50f412f9ada018c19e86851f8a05d2043c0c313a6021c09b40fd8baa1c1412b816481a3191c60c8704810f01ec5108087078223d45968a25143243ec16a807302aa48cc111840a8123129425e4087810e287c3ce8759153e024431383b0810f01ec51080c313a601cc39688f716aa0344504874d0b2a021c546812e81a3034407e8693144a05ce3928d8c81fb03440c4807b1442030c4e980730e5a23f45628c5f11ee2d5450c80fd04262a346e78172842712b416b4173928607f41f08213215e212207eca190dc23fe4328845113f1034603d8a210186274c039872d11fa317c47b88c716aa0b5450c8943137a03f40b5816d02e6287434581cd0ca6083c7ef8dcf044a03420b9c0fd02ce00540b9826b069a01cc50c807b144248cc8458a2481fb09ac03d8a2100e61cb447e8ac514322a2c50e801501fa05cc38d8725246628920b9c5dd0d121a4c512834d0e4a2ab413582b50b7a061a07ec01501c5030e07e8a2302e608a45128233018635ec1a38154846703f40b98229144a286403d8a21144601cc3968b9304ea250c2ca8e4d075d05ce03d8a2101fa288c13a8a1b1792289472682471a5a030c03f8a1e81fb08cc5128249143a05cc50f8a191c9a03f447a8b2d04ce286c393886d166d099e47a8b2d19b108ce19d8249143a08cc40b87970886043608690e484930b0c03d8a210c4e09d450c85910492288c0399233048e2b4403f80c2849328642c880fd11ea2cb40228c5317aa1dc450f8a1b0d1217fc04187270bea1b3453c41cd8ac619646664173867620ea09ac797163d03962bd80e4802b04d41ac801482ab01cc50c807b1642288209ac07b14422ea400a8347144a2eec50c40fd80f61cac510401581fa09b450d807b1442005409a89e702aa274c133815b039a288c0b980730962287c76685d4839b19bc0e64173943201ec5108a2300e612c439885d911fa0eac1e2886b152a27e20aac07b144208cc1248a23143e01cc0654135802a09b400c827111d60e5c1b686c702023ecc14c83c70bb20554148908a802b09b400c8a1900f62884512817313ce23ac0eb839706da1a2408080151f660a64574813500ba0a4c71989d302aa477c4de4173944a09b40b98a2303420bb40e6c1cd02b620c41e38e6c85db28940b98a2304da06840e6817509fa10520b9c07b144201cc0b9807300f628841368a1b1432250c5aa80b713a6056c39688f5165a43ec48b8241064e287c33385d9078e461a07ec0fd072e0db408d81458202005207ec0fd0d1209b450d812b13ce051450f82ed08ce08cc511446780f6288450c894300e61cc447b88fd16aa2b141938399916a1ea2176c49b15d216a20a2c6af0b4503f607e87250b4503f600c80fd028a434a136c22900f628845128903068e09b451180730e623dc447a426d92060d1c03d8a21144a09b439888f5165a011400c912d098225ac283877707961a24632426d856e0876393826d043908a617683990b2a08a44f3826b06c62a9c1f4c90301c50e6603d8a210452279c13583631dfa259450f856913a60e641768a2300e61cc447f8cf911ee2cec2c38a19195227e460983e9141108a603d8a2105da288c039873111ee08a42b489d285db01ec5108723073228644a1846706b21e5c247878b1a1e2d7408b811b0d12287450f8b8111f6240c4e989e70e6223dc47e8b9d18be0bb40be85f1137a3b7c75f82d90ca22d940738f2685db01ec5108a190f2e0d6424781171702274c39888fd18be046c47d89e704ba23dc2658b9d0f161a244a18dc1137a13ac76f8f270ca219543b2831105d9119e15b8467137a05f445f446780f60afc5104399873201cc6818a228733340c03d8a2102e6288c233817d0732279c50c8b550452274c1ac80c3248644145048a1d20ce287a233c39913ce01ec5108d030362288c4e9807301dd0e66391826b06c60ad41b1872307322cdc4e9439980f6288455686b5143e05f44de826b0e460d8c92182af056e1cd450e86891432250c6818a230ca60e62196c8f5165a23f4562846685270cb41e385d902b60a4c28244678d2619d41eb8b710bd6170c128435f8c3a11d214cc75d06bd04be039807b1442250c5048aa5181a327c47b84c7025e2cec5aa84e70de20a62218cebb0b7e1a9c2058954826f279c05b88f700f63034510405383aa073c029800f0862336c09b445b88ce116a1e0c0730781032e065817288e31394092442d815e0bda1e0c07b0e662882123c07b144201cc3988b930e9a250c50c8595075d030e16082631c7e0da403d8a2100e628644de824713f200dc061814916060b7c39888fd16ce38e41098943088a056c07183c119be15241e39074878308ec18881ef00ea0764238826885bf1cc447f8b99097e0b7a061c03700f62884039873111fe2e6447e886b11ee2d541608263052a30d418880990ea61d5406186510b62322c781424780f62884039873111ee2d541608263048e0a548c3831107822f4a123c07b144201cc39888f716aa0b04123814f0622435c3aa83c10a9213fc38a85ab01c5091e0ad82930582098c71f806f06d2058c5fe824706aa01d47f182aa848f0f7c21640758582098c1aa837f126201d412382ab0e4e) (ReplayFast.packedGroup 6 0x15c6c384cf1abe1d1401581a306cd015e00487850026007c023803507de357c08f81b9161a464c02b891883730024099c785007f006c0094009801200fc4e88d5f023e097450680350d9a395c60588931caa02dc50780130f4212a201fc7290456030c3cd8221002a00fc009854f003600d4394822b0186090c099899f0371090e4279141117908ae390822b15ae1db411b422b8eda357c08f801322ca00fc00a803502661c4c0dcc0351abe047c5ba826d13b504ce00a803f0a9e00d46af811f13ae28d404dc0b7012722bc63c403f802a024c01a8d5f13aa289c5948a2909920f5c3ed80351abe047c3908a2b007e1e7c4df8013016e090a049c009002a00d46af811f1416275451390b90992004c00d80b71126302a004c015006a357c08f8041098a004c3cf87a1001228ac4ea8a2707ae0c042548a288013010400980930f42136c01380090bc5024e00a854b0082004c3d084db098a00d439080470b1a381400480930082004c3cf84db002a13146af811f146a04cc4ed9203147900d601a809b13ee0104009850d1639026e1a280350c32011c6af811f0e420b2417a8f750502361c04d8013002a01045068a111306246440f80b713a100d601a8e9f13f500d674f82c90456357c08f8721006a1e1485c87a11d520a0400a80d50992273c12e81b913fa178c757804683731e846604035837200d4023829905470b24307858f02fa00ec5fc837505550a660dc8d5f023e001c19b89ce837306e47ba82d300263dd450081b9137227f449d8d5f023e011c34980071842273c48d8919123a329444c8c5f116a16bc109848305320ddc00a42998456357c08f84c90a9e11ea0dcc9fd00260b246af811f0e42188450080270372011c4e78693052702dc48c8c2084db02dc449426787ae132464840c7818e091a0ddc4c90ff623240dd4249803e0052123c4d30a9a14920ddc639037618da119c01f0992005209ec13d06c908a62c681c91a31042e236810a844b00b458641c996aa367a0b8c3cb111904ce2018a10825f3c3c3b840fd823e27c2061c047149901ee212841f07f101ce0ec888080cf1a5463a405182e204cc0028c30802b286403d8a210186274c0288a1b00ce288c039812f0e6223dc47e8b55016e317c4f38015143a03f4512872308720d4c3c88a1f0d12194c6288901056627e207ec067144601ec51080730e6223d4596876d0466286403d806714462884039873111ee2d5406189d3002a373c4a18a1d029a14ac0ec81970b2609a200ac0c313a6019c511807b144201cc0288a1b025e1cc447b80b713ce23d45968b551286189c0e88a250392089400a8753048e0dbc1d3401580ce08a42ca80150186274c511807b144201cc0288a1b025e1cc447b80b713ce07440e48a1f0d5a19b432886470bfe0acc60c80fc848f030c4e98067144601ec510807300a2286c097873111ee02dc4f381d1144a23d459682339c9a1292114c051143604bc06189d300ce288c03d8a2100e61cc447b80b713ce07440e48a1f0d5a2d543a887550ca20c44323864903ae014c17b422580a2286c09780c313a6019c511807b144201cc39888f7016e279c0e888ff19f22d5450c85630ea2114c72685b28393393403d806714462884039873111ea2cb451284a50186274c47b8b55151a28646e788ff19f2250c0e4884703b2158c2d941d186a6490a0e4c067144601ec51080730e6223d45968a19144a305c0e4419791ee23d45aa8b2d03361dc2033c067025f014450d82290b45019e0288a1b00f6288406189d319f6289403382bb025e26f20a8c17d1ac904be0288a1b1d4a01ec510815114f9019e03d8a2100a2286c39888f5165a33ec5128067025e287c6398a1d02a20cac1a6826b11f60c1c1cb8053032e31c4323419780f628840978a1f00a2286c0338cfb144a1cc447a8b2d18e619bc50e4151965a014450d80c3143207445dd817d157d04be097867f141104be03d8a2100a2286c39888f5165a1c9c67d8a2500ce10bc1e587710d1205a2043c38306fe1e8c07c406780a2286c2c38cfb1c9901460338087144604bc3d1819702a201420cbc34d00cd014602880871446019c0978225032e01ec5108a19144a28745ea891b1726311c1574051810e288c033812f044a289472680510d9a0cac12d883b1d5e2872112c7a306560d4c25589390f162b7c5f486ef1b5104be0438a2300ce177450c807b14421cac47a8b2d025e28745ea8a250f2e0d4c2558aef1e3904be0978a1e826f0cac3cb835309563c743c5897b15bd04be0438a2300ce0cac0978a250f2e2bda097c76d025d01460438a2300ce19fc50f812f06561e5c1a980510eca2a0c6b6412f944a01ec5108e4d1a59019e09780871446019c3cb8135026e28743378af7169a2b3c23482e0826f01ec51080c313a6279c12e85bf026d08363cb866f15ee2d3456783c305c104de3668ea280cf021c51180c313a6279c12e807b144228940ba806713f218741738a1d0d3a16fc3958ea3165623d459685031b25019e061807b1442279c0ba8189144a04bc0438a2314320fbc09b872b143a23f447a90ab18be2cb430b891721f6287c0338693095e20a472d412f93ce021c51185dd0186055409789f9041a04dc50e41558f2e129c09a413780f6288439588f5165a23f456288f7118e16fc51281750dd6))) (q (q (ReplayFast.packedGroup 6 0x2c8a0c3c555098a2d5444c90a68287174c2ec861d124503fe07f89db008e061c398814301fe3e3c4ed4187849203fc4ed922d13b2061c4ef89d5126601841bb418791fe33e447b8b3b01fe276c4ea82490cfe27442a5868318b903fe4ea893304920184264818711ee23d447f8b9301fe2d5444c804519f2277c01a8521167a35cc6cf8daf0eaa03cc1ca844d064210a44388326830f1cac02340ff91fe33e447b88991676011c124813502aa27542a489d11a0613142c384e1040632bc4e7813713b203fc2908523084a031401288fb04c2273209bc137041903fe124815513a2131402381350a9223dc59d84e111ea011444c87dd1caa275c67d8587195e03fa0a1c2b70f3a16f41ac872506f611cc08b82ab055e0e1c0a1825716ba061a1bdc72506b21e7435d878a86ef132447b84b70cb207221bac6e108a61b9a167c4c31d4509162c482ce830b08fc0c241e783ce0912125c5910495009e87380268007194c00142438f2e090a1b7c0591f4d0d9e289857e86cb144c2be43638a26136200ac54500290d4629f8014868b150400a40df81be005219bc4b500290cce2b78014860315cc00a42fd8aee005217dc53500290bd6297801481af035c00a40dd81ba0052176c53300290bae2b8801485cf10cc00a42e58aea005216ec43d00290b5e21f801485a710dc00a42b5916e0052116c4cf002905063928b7905ee0dec1a98d8d04d60ad41878141045a061c47d8d0f002d0b3e2a581208043008422e41ed803207b20e1c1c300ad0b2618c82fa858b0d6424742c38eb62a1a151c4c905890a86393859e853f185c1994299889e12ca147c2bf17c1028601080a0850302a42d6427380021152138cc0d0081008e011840884db1cac07e4025804a398a12cc60904e5085e276821684870cec6654237809a33420ebc6050a01014e0eb8052846b1ad424a40e584e20392119c2e501c508be1ce8b3e845726d40a242218a860052105c547002905fe523817f01a90026004892084030024274402f801200ba01ec0090079029600480a483d7002444e41e580120a820dcc00920e906c6004911a834700244b3415d801247720abc009216d052e0048e3080db002403641458012271a099c009145904be0048956823f0024287411b801228fa08cc0091489040600487a681ab002452540c98012280a04ac0090a2101de0048e0a80af0024509404780122772021c0090c4901060048a36806b277c2a789d4803f23dc06481c8803b002400f8015099213a45258e490a41005e1b1826b0e4a0ad400b8da503d62adc1168dd3027a05cc0c38aa70bb20e8404a401784d60d8c39282b5002e050411682fd1011005e392826b06c60abc15a801d0086082c343846b002e240c0be80570082175a00bc01f04d60d8c392801d061e046401a8101002e025438d40438086011c02bc72504d60d8c15782b50be20dec75b4047803a09ac1b187250086421c18782af056a007c08c8035030e01e402b40438e4a363400e826b06c60c3c39282af056a010c023811900af0dec77f404784d60d8c39282af120601042ea404386c609ac392801f00ee01e401a81870d9225cc556401d84d60d8c1878101158605cc00e4041851e17da00ec72504d60d8c15a801d008208d42de8aac803b1c941358363061e0ad400f813b006a046c00e85d480831c940c386b502d217fc55684970ec23e4201fc3a10bb100d61838145061d00ae13582ea804f1924029864680372e3475b4013845e235a008c3eb0013002402083370082004400a84cf0055004600884c90012010451380351eea28d4257801b09b6010c01389c1002600dc2a78c79116222bc69d889903923c0c7ce85210ca6055a015c721190e002200dc5870022006c14f802b007d004601a83ef002206242ee8047004e004c00487290036015c06182dd002a1e6c2648c0b112e06c41ac83dd158a059c12c907280af1c840048f750bba0b3c02b891b079a35fa02bc0351eea00440c485dd004e004c06a871300120f5c02b40d58bba3dd47718035003604ba023c0350bba3dd439080090d320574023801300360354771812e81ab00d41eb872100120574009801b0d3217740238011006e06247ba8d5f023e1c4c4a98361120e219425180d512361294120837706a2005418c8b2481ab00d41eb80090d32011c00881890bba3dd402bc7c306ee0792008c011046600d402b8f75138a011c01f8693025d015e00480410087186c100403f807e1e1472640118e4200241678011008e0f3402140278e42035400440119eea1c840048035003e00543cd80110026006c013854f16d6267c4e24027804e26fa008c0110011010e01a8f75008628ac0188d0d02660052021c59d0069010601a83ef0e42002402180410296004a021c00900ae00d439083ef0085015e004803507de1ca402b8a730185015e004872100ae004c06ac0d502b9015e3b6803507de08645088a0b127e00246af811f00ae00544b78895116222bc32f865d1a762d5456e81fd04c6308c42c91111375015e01a83ef04322844505893f0012357c08f8d8700ae246c48c891d1a762d5462f83270a1a2ce44dd80371f3a3e7c120405780121c8400d8c688013015c3cd8009006a0fbc6af811f054605d202bceab001100ae67d801280130024390802b0c42007c11b402b8012) (ReplayFast.packedGroup 6 0x43c24580c6821f0604382819f10fd024e08180230186194419080d502fa024c2ec810f027e05941038108821f19442ec817d0e46092438d815506c6013c0b28059040e0d9c3b5409382321c8c12481990c06173c08780a90e36024c0a5814706c616e4276904721821daa049c7230e36130406483ab049204cc07180570a96138459d8092821f092457e83bd0f2e1d8c3b2810f06cd06663cb82d882fb1c8c302823902fa296c2e986c9073a074c26b410380462f2406140c787fa2fd2011c07b0236008c02b80c70206011c0cc81ed02320804099865103c6130c0de83ab115a0f9c65480c883db01ec08d802300ae031c0818047033219442ff85d3075608040f1c4c318f606f44424199826619442a4855f01aa0cec3b541038046015c08d876d0ca2066407e81e30642046408180d483c7066407e8023023601ec36c8057026604bc10084c3042a06f444288ad03c631ec3e385b30ee212940d483f10c5232420f1c6510a92157c1d080d4837b2cb43ee86290ee1066600386510332031a0d2c72702fa230a0ccc60514ba05ec393817d204905ee30285d32372296a0b7c6050d7205ec12785f90e0a08bc2e940d981b2402c2ea85d901ba037c17d861d073a1f9400740d98e3617542ec83050c3a479410540c7823601ec0118057008216fc78f891b042d02761e183b921ae02141b440238266046c32880c701aa0c84011809d0012346c0648cbf0081027615985ff01ca027412b8d7114b502766bc80fd0eda02740ad8174813b17fc072839b01fa1db40ba806f0331008e06380d506421944011805185660e6c2ff80e5209635e42ff834d0e4e12740f6813d0616036406988a51c5a017c0b4848b0301008e06380d5064201ec099811b0ca2010400481a5045a0804011809d04ca07ea011cbd51232231c5aa891b194a196432d812f008e373c2658eaf09ee20144388c43004616fc62688bb02de0142011cbd5123e33e448d8ca5123216fc097802302d61f4c5cb81bd07b643e20d2c041026631841c9891881cb0efc2e940c7823601ec0998651018e0cac3b582eb01ca1634071919b1d7a0102063c651034a031c020876b0ec60cec19e8b4d078e174c2ec860502ca21fc00c813f225a1c546b540c7834a03f43b68651018e08b43b5833b169a05d41e381e309f1031e099858d02361a742df85dd034a03f403d812f0ca219fc3b58119161a0c4432b86551d5e031c48c41e388a202520d2c0fd02360f34020813305d616346b681e3068215243a6876d025e364c48f8cf902ea018c0648ec11d9616840d243cd82660bac2c6854901060acc08c8071176a03221d8c605152d09de13b84fe874f0acc0204365845a466a1aec2b51c010c3e17e83a685e7005c07e425b87860f9a10ac45308b2115c5ee8ed4834b012c4688664820709d4100813301864374639854906d60fbc1ff409d86660c0402f81631c52072c5ac8afd00dd021e2c683ae80f71c44387825b0236194404380d5064201ec160809d0a9208541b280570206092470080c30082069448c82178402364a10ac2c11c7e085c1b483b50736010419982f31a36030c15180c8813b0b0406a825b0ca2085404e81031c7e038c84d8368820709d406a8133025e015c1008103041a17fc0618335075e22bc52841038ca22d7c38a8810813b194412d8215058204bc700804100fe051401c81fb0fea02741b490d701ce0cbc0a784f701fa2d0c1308102813b015c0978201023e02740648615032712e426a409d8e221c3c61c819307ae05ac04e83b110a907ee16081fa842b0b04099854f0abe015c11681fb9c7e0da41e381e189f2346c04a407b810e0354190870f04b604cc08d804704ba03f400b834d018607ec03d854f0abe015c116827b088e005418783450736106c0db8587008200240f08d9280f707ec043804704ba03f400b80c301aa0c843888133023601ec10a8c1100ae08b413d82f7088e0d14188839b0b0e0024334427b845a3b6c27f84fb04ef0f1404a4215826604bc4428d43165a24340cd82010ee107ee043804704ba03f400b80c3069a035419087110266046c097854903f6015c006888511162cec6a18b2d16ce22bc4868d590eaa1bc40cd831104ee09ec27b877305ee0904460821f042a37840ca814483f71524023825d01fa096c099865100f60d3419983012096111c02f830703f6072c57e80de80f7030c12f825d01aa196c388812f0b1a0d7403d8521113222bc48c8d5908250ec61d685e486bb03543888a81063e241c0f588510c55040e1c587a8810f194404380fd04ba011c57d80c305820cec12d813317721dac038854906820d0c02b83691aee0b94442858d1bd1021e12d813306560d3447d876b0eca0c1c0628103118215243cb87a3018601c41e0835d05ca103c043435d86561d943cb80c30f461dac47d8103018a096c1a6830705820b1c023892306ba072c06f83b10e4e17642ea83b900850f06388858d17621dc21d8c2ed0e350d762a487111ada017c02b82e5182216341ae8884874f0b9402f43a18f4614ea178c7650ec60b945a64247856e326a063c899118e091c28f851b018d091e44c883905e218cc0e08246872b0d44912801486f73ba46a68d9906890c9e40485bd0689031e31f85210382133406343218236194c08c420d979203fa101c5bf0d3e)) (q (ReplayFast.packedGroup 6 0x3b9c31f81c104a10f4e4f789cd13da27ac4f285bf1a5a13143958ea30b3223f447a825f158a2cb454584f104210f462cb8949094a0d1c2058efd000d0f3615f822a851f11c414740f38da23952059c54b01e613842c48b3d18f2217c07080b2877b38bc42f80248763152c34184e2875341744f0416f8a96163426288f711ea23fc59d8899165a0de467c80e109c214842528f83071e1342060c2a902de0302181c549193d03862ae80e0837f0f6418187b1037e1a8443a8c30874b28a46c98a268747124415a414b85ca052a1d0c5930ee60b3c10f825d08150e7633786490c8e248c8f28e6c872b10043b8403393b200cc4ea439385ce11ba16cc5ff05b232ea01ec42500790dce1b989ea86eb4854599404986ea01221c5c4170ee502862cb80a086f7035c02f404980921b9a0cfca71033d0a8606b89248027004c3554289898a166414485570ce50a368cd8903056909ce35f864907521c8c1398f150c0a0a344918afd01520a821a0c66f21ce228c0718d6d0cde1dac188903d078e13fc04c822686471bfc4f540ad84be1ec200cc0190152092459e83cb015a060c5754305812a0a1a158c2d3002a07b60f680dd0d610a6606b829903710a7690a8ba920190a1e116828709f50a6600a8ee906890a461e58dc2850f08b41ca837b09f109ce1d486bf074509c6169801484cf1c5407181770561093e38c871502ee2fc2123c58d19f908be68583b1078e35b48c442278bb2052462c421b82663184061415183ae054210bc2dd06a10856135834d0e4e2a6a103d05f072a0a72102c2d30c9907ee2aa882a83e3009c53641ed81ae07a471580de83d30b5c32341e7839e446407a82fb044d078e16e80f483a7157438084e6837b410479e87b08377356c873864705ba0b5c16980f5001e412c015417d8d8205f20cfc19f0c8d06c6323866d033f0b4c02f41998ee2239c2d9418d81aa032408c8133040212bc2a78081839202020c0c4c50e56152c604417f8e562c9c628417d85ba191a0b6c5930ede1b9c0f88ee5090a079a0a5c2d306a104e619f84ba81cf035c00a406784ea0acc02680e7028e019c0ba873111fa23d447f8c5f158a2cb467c8001029605b40178b0d027245c4001840082db19440b691c51462272c5248a3b01da43741078cc70caa16fc45a82eb07b61624231416da42a1dcc586916f080216fc54586a7082d052e5218a29242a48ca09cca350ca628e2033c04d01ce0acc0a3873111fa317c5628139148628f45198a291386485445a80670b5e1b8409fc23d04e504e60a3873111ea2cb409c8a3b146a45bc77d4139828e04fc09c414784ea0aec115413f8d3a03b209cc73311fa2b1462f827502ea04e451889cb1492019c2d788b51d7609ca09cc8f5165a23dc46385bf1b2608447ef8637043611f42054111845204ca073c04d028a0acc02080230236032e08c868b018604cc10080fb17aa32dc48d816b02da018e65288b504e5013615983c509fa18740268063011202642288a550bae19445b28149014e0444065811b0082046402382010b7e1a2c09a80c3161a246c48c882f0f86231c31b841b1d4e0a1c1e587110a0d032e08884fd009a018c044845116ca029c1c580e7078a18742eb81490ca23d7c52a809905661d3409a80cb18b21cc447b88f5173a231c596828700021c3c12e825f0f62210419181e9027e290c076863882230acc02680630c3a0f1452a8111026a0af44eb89e113b6018469641118566013403180890c3a0f1452a8edb08a21944489811b0082046402381330b7e1a2c09a88fb018610ac5ea891b12322e4c46386370836051c00a40cb93ae27644f08e0313a901361598139009a022476d80cb122600bc30e83c508a22e240888461031a2c340bf891b12322e4c5aa87510e5604cc2a78014809b152409c80cb05660f14017814b009a0d7c395802f11ea2cb409fc4df161901362a4802f029604043288bcb009a081409f82470e61052e08d811901aa08046d8413f805e23dc47a8b55165a1d4429e41398c3a0f1452a40cb84920acc07f813902fa04fc26480ca827f0acc5198a350ca611e2065c17d02960acc07f81390492005c065813f14bd032e51e80cb13d905f60a582b301fe04e4124801705661324020811b0b7e04fc7dd81b082970acc07f82490992052c08d80410b7e005c2158ef90361052e15e80fe828f097413882bd025e046c01181190266080434584c9074a16fc0dd413f84ba03f44f78c0d0ca623dc6668b550a9e2d4a09cc24901aa290451c84c9057a297c12e810f802e27ca076c8e1149103ae07a8308818f47dc06440a1894a10ea049c2910bb101ee14882aa80e717142e380a08047008c0618073064203540aa811b0126010403981190caa195c2df80230186092403d813300ae152c2628041025e080478f8ce907a6227c3ee80ed1eb222141f784e3076603ac2c540738236024c02085bf0046030c124807b0db201cc0634103838205ac09c40ed8402099c06440738402008c06182490992008c061815501aa046c32c865b00f6024c124813301aa153c36c80410b7e04bc3ee87fd120e22b4429887d0eaa2dd400e852301da108c03985b2818f04cc02b854b098a01041008f1f19d20f4c4588c9118ee0f5c1ed82988127008c06187230ca2040c04985ff1af208d435a85d302d2) (ReplayFast.packedGroup 6 0xc3c7d68e010a72290c0768a3b198e0e3484181d30b5e009207ac0f70149033e27780a5806602948e28139014a00cc4f081470e6623dc59d8a31019e417450b40cf814a00cc8e2826b06fe248c0db89e1028e1ccc47b88c7113223ec062834d065628c40948a43019e28ec0768fdf0ca21dac2a4880c819f0fa48cd40a5806604c44f08a49146203d451d80a5142e1cac47b8b3b173a23f462f8ac5019e048c60f89f512be00fc15e809f19563f5c52180ed1de6297c0e981f3151606d40968ed6819f033c0ab40a5814a01340ab4131806628c44f08131140e01342e48a16809b08bc02641318066292451883e301eb08e452d8a5d0d121264503817f0ca205ea06cc34d11f609ac75280d706fe16045b290dd061e0b9417a82ed02be40d40e580d8819f19bc029830505e2033c18782fd0ebe413c129815323ca2b9c15a81ac819f19bc178830500a63eb45a6833d067e0dc4169819f1a8e42445748adf049e085a052c2eb045e3eb45a683c705a60822019c033145603d419d80bd0582056c0b180a5019e0ad418784ef1c023eb451a8b7b22ce3abc51e40cf806603d407b89c5057e439404c8a2b019e13bc50840f5806604c407a92790273048c0a540f5806603d409889db181a23d4596803f0a520e5207ac131006628ac4ed8c0d11ea2cb415e80f505d60d041438b7d04ee14a46c24131806628ac4ed8c0d11ea2cb447b8b3b057a163482e8b490ee2129450880f5147a14a435180b382ea102a019c033016603dc87280bd058202bc0ad816302620ad41878e01002a0d1424985bd06aa229a098c0330166439405788fb017a058c0ad8099058203dc13180cd026234540c087828263251c5148887141626fc4f484c5057e312464f8cfd11fa23d42a98c5f165a083c1448e9a819b0cec3378fad1a8e0d0c22f8366816702cc09883cd02ea1cc447a8b2d0272033409182ef23f1048e47d826b06fe035c06e8b6521ba0c3c17d82ed038e072c00780df07be3772066c139006604c41e6873111fe2e6400088f5165a23f44358c5f02ea02cc0a591f923c227344f489b713c61a3460b80cd095e048c0c286e6829723ec135837f01ae248c5b290dd0baa0bb48cd8042827304c40ba80b3027247e474289e8827300cc09883cd0e6223d4059832b04d60dfc0db81391a2a01a43c14139806604c41e6873111ea2cb447b88c702ea02cc514888706de0c0c63985170ca218ea098c0b300660624294813914ba06740b6813113a227644eb89cd0e5616fc69688fd11ea0b3c2c98ac5165a09848bd8ee704a104c60a5825d034a0af46068fd706ea23dc47a8313062a0d245ce8b2d195621ec60b82cd02620b3a0d2cc151419052e4f689e513d609b42df88fd11ea2b14596814b22f505b651489d51416289c59482bd238d04e609c80b30a520624019803b034a1cac12688fd11ea317c596823b04223bec0b684af174a08644e789e313fa09742df82ce827302cc2948189006604e452e819d07a60f6c2628d15145227545138b29057a297a0cec2c706560d3447d826b06fe23042938f3503b605dc6b241398a5200ec0d2872b1a2a23f447a8a2913aa282c5138ac5165a3a6c26285bf1f0645ec5c58416816700cc33780b300a600fc1e6817523c21cc44e689e9136e027c47b88fd11fe2cec5ce8c5f17323cbc09c83ef033a0dcc34981d3040a3eb42a484e71c120e44012420586222d341e18226833b19bc30183e721620eac0a48d8116fd04e64db89cd013e24dc313874d073a278c34480cd095e31440e981230b0500fe029866f058e0c1401f861d2162057c1878138807f19bc178803b033a3eb418782fd05ca413c0af91e5079200fc0d6c64721222ba424d8915041506765a6833d06fa0814169819d20be06b2059c66f006602cc1e681750e620c0c47a858d165a1dc425287751a5a1a2425e839d0a961282059c66f060a00cc39588f711ea23fc59d8b2d008a33e4264900d0d263b8c0598f0486df27543208a0a860b08e452e86c102f500ce277803284670acc04a4033846600cc1758341050e0c141e6836f242a408c13bc2eb045a0d1476d827686df0c141e6803306820bac1168233225a1cc41df88f509fe2cb476d83450b0e31cc8fc430580660c141a0c2eb04f623ea182c033046601341758304849b28a44fd9083144d00ce12683cd06821634119873111ea2cb45dd8c1700661294003840a849b0d042c682330a5232f20d2c2c70c0a09340d243418466221c4ea82bd14d508ce337822f09de04a44918233040a0bac2d242338cde08bc27781291246192434483cd048e0d02094c66f1cda2bf41e383c501522d340948d0104663eb21a0c4ef045e0f344ea800714d627a4344834081eb08bc27789db24f203d41a08689048d079e0f382dd06dd0c0e4ea8a0b13d2027c262830321b904e609c8fac845f19bc228822f02510dfe1a68e1c82971a4c1d0877080a70cac1a688fb04d60e5c6ea8e1d03aa014c0a5423b858e0cac1a688fb1182035c1bf8f3500be08ec1728c3b0dc1052e06e80d7056a003c538805f0c8e126c0a543dd857a2742150cacd1a5901a6262854b00d103d6175832b01ea23a415082b481eb0cac3b588e901ce0b74322826b01ea38721edd215141e28348ae89d10e5634b412e88f711fa23d42cc8ea3118e2b14596851d1516)))) (q (q (q (ReplayFast.packedGroup 6 0x74e05181750e62072c47a8045165a23f456281d303c6289c4fd81db217e03da0f1c731039623d459680f103c6325491941e38e6223d447e8ac503c6252c8b781971465078e596815f0862253c4ff83d70b220d820afcbd5138503c6333815f045a005407881e70602017a0e9c0a302ea1cc447a8b2d11fa2b141e286150f9e074c0edca27145210c44df41d3814605d439881cb0c2a024409d41cb91ea2cb493b844113d5071e1868d9e82f3072c09c416591fa23d45628b2d0861024647a8b2d0b1a153c048415f8b1a199c5a48771005b00b41a386890cda009c0b28e3304d60ca418440d1825a05fc6c981388147185c12b80a313c227549198689192a199c68d80d08147095c30b80a3024a04b40bf873111fa23d44358b2d1b261dc409c86890cce1f3c3828d1b0756127c09181c707e5034e29581b48147095c30b80ef03a60d340eb80d3078a244c27e87310bae057c26f8001014628c4521837702772d1c5fe8ac301ae111a069c1d7069a0b1c12b8617007602540d98179050a04ec09e80e303b60f1c1df904b053e034c18541db8c2e25fc56185d283af185c33387cf1ac203941e3829f01a6111a051c8f5165a09ac3ba84a5074a12f4051854904f60c9a0e9c2570c2e1ccc47b88fd11ea02dc5628b2d13d627a44fa90fb039627b433387cf1ac203941e38b4701c60a7c05382810d6203420e5c955082e31320c6c26f1df903de11680f6800f001c0c64035800e00d200ec0070039005e0038016838f001c17c402f800e00ba0dbc0071689049e0038126835b001c29841a5800e23c20cfc00703d5067600391f4830b001c4114181800e3e020bfc00722e105ee003906082db001c8db4011800e00420b1c0072455055e003927a82ab001c8c84153800e45120a5c00712b504e60038a408203001c08040d5800e035209bc00713bd04d60038a148263001c523412d800e28e2094c007145d04960038a4e8247001c5024117800e2722087c00713e504266c98cb712323e647954015845a013c08481e300290426078804f20962aaa051c58d014503de027844701e30ccc33582b081db161c10540d991ea2cb425e854904e2111a067c72d019b001c47a8b8b021d032e32e8559199902f660c8646814723fc67c88f5165a23dc5aa8d9f0a9e19440cc402b8056003a048c0911691028601b80a2811b2cb4050808c814b29744c740a391fe2e640ec81fd0fee1f8409280a2811b011459684c9129240347f58223002501a603480468107027c0f24065843e49ba024c0651dca0122006cd43001901f6125872a80db001c12e82f280d30ae40a24053863e3dec66f404f81ae375c0f6403f9e5e0eb414740338a961fc2003c033179a001a018ca29144e28c415189fa800f00cc33f80330f4619e416c8007026600cc01f8057008e1e8c33c8da901fa0974034811b008216fc046400780661e8c33c8da90062001c07f82fe800f00cc33f8031028e00cc03687a30cf236a401f84c9009e1c9c46a85ff0292033c0038c1f142e152c5a04007828e001c02689e4809f01b403487a30cf236a401f803100a604d46828b4d08d2013c1b18e1e80db01a43d186791b5200fc01889bf13aa2ca451482bb0992297c513808311aa32ec5058149075625dc41a888e80d31e8c0188af721922ad45a64053828e014c5218c1f142e28ec2628a5e80a7001c03e8d14806700cc09980530252030c034811b023201b42c68c731236350c872809909de01c626481331d1a015a036c03300d2046c0118053025202f40ad8031028a0ad470080cb008101a601980530252030c05e816302b6439404c82c104c60cec0998fad09de15241878057019a1314034870a80a7014c09a8109169a11a41ac803101e2240c02740538066030c029811b004601c409980310232455462980c912322264463815d11f609ac09180c506fe20340db854b1fbe0e9c02b4053806600c4029815d0066030c100866f026604bc195834d11f609ac6ea876b004e03142a48d6d0d120f0402b87c72019014e019803100a60572018c0310cf2185c81687a304ae045c5e78b4d0ec901362c8842f0e620f2c47a92210be900fe3d180ec806300cc01880a5018500c6019806d006603dc023803100e2046c011804d00ae16fc01f85970b7e1db408c8133043629d42a583fe807f00cc07b8047006201c4026805709861db410080d91a5e03f2018c0330cde00c4182804080631db40268033040204cc02b811901ee011c01f854b130600c41ff404d806608bc026811b019204b4019806d80820624163806d03ae0aaa096c0330232381c67f813282530cec08441178f4619e46f784651ecd04360b7872a81eb0af44ec40ed85e21a045cd830f17cd02362628e5e806700cc0468243102e0924076810d06cd03b6019808d05822bec1618816811b00cc04680ed01e31e5c1ac8725058a1e2c1fa834b026e010a076c0a50065023601981350a92055407f82490eda33ec36880a506de047c01c81470e6623dc47a88ff1676011467c83b10b0e1e04283860307960232067c7970661029668187250f2e0d643c5852d15c21e5c16383591a061c943c58f1718da399408b8237055e0e0c078864d08be2d32019c033149228c4052833b019e285c07a89cb0e5623dc47e8b3b18be2b1487280bd0132056c0b18181056a) (ReplayFast.packedGroup 6 0x224180833315860d7c02f40898b7e244c00782b704ae022c30b8f650112029c1e5840711f217b2053c3c51a36194456186372216029a060cbd5123e33e448c88c712361f0c2df87eb1d5e141c13080bb174e06fa03ec9d5026e01f41ee40bf857a003a05eca2713f628a4653856a811b23dc05b802d805a27a2045c177035d020e1248139025a13242df80cc802b153c505400f801e03fc9168249002e022c00a80d500da03f46498056802b003c1ac879d16ba003c12484c9245a005c07f8083025a0054087405182ae01444f2408b801e48b400b80ff0492023404580d5008201b408d802301fa13242df83170fba241c3ab854f0265022e00780ff011a48b4124808b025a04e426485bf019d023600783590e4a1ad42ff8235220a0acc11c816912e6060c0e2408b801e03fc041d22d002e092439888f7173a02dc43d89e913da01de2c48376809b23dc47a80b7008a0c8c4f4403d87860ee482584471706035c7f280de803f26ec50781650e5900568c08138801f0134007801f00ae131409980c30b1a0354023801500ee02fc08d8023010608a41ad825f0d461a9401e4077801e007c02b804d026600547528076810713142c680d50236008c11481fb0c6a0d6a03bc4c50186163406a854f008e177436c80fd03460c5c8638907033e0de43148076803f003c02680150266030c2c680d5003e05d405f811b004608a40e486a30d4a24641fb404d801e0354099804d00ae157c0238015010602fc0118d3f18f9020e02b80bd00463a9403bc04701060352026c00f002a007c0ba80bf01a203f2007c00f13aa04a4026808b141601dc00588f68117003c00a8a31009a022c05f8a29128e04a44ea85dd0db20acc4fd873111ee23d45aa8a810a56023427b907b0369022e09489d5003e282c039c55500a31314650404d801e04a44ea80150e6223dc05b80d313d1003e0078125009a163400a85ff0e6223d459680450ee21a246d18b3c809b003c00a8051024a17fc09a8727009901460078015003e05d405f80d1021d003e00a85dd0db20144007873111ee004c59d83a9142d003e00a808b018202fc028873111ee2d540078a17030a278452186d1193e1d543a8865904fa07dc039889a801f1cc4063873111ee2d542ff872704d60d34076875506220bdc18380dd0462229410a800f02d20f9406f40ed8abe405c49f819b2465034e1a6828c80a3022c00a873111ee2d5405f80c101a2367c32880508027153c47f8cf911ea2cb45c9858d0ee212946ac80010026065c1d740d1856608b40288ac306020a62060c015011602fc0ba8731238a0bfc49b89ed24ee065a05fc2a912463c32045c01501161cc447b8b550182061405f40c18e620304125889081831cc406080c784962742060c8f7016e00b205ec6ad0cce06ec0608f0c8117005400fc2b3131d005600a801f02ea031c02380c300ae04cc06a80410116046c0118aae811704cc06a855f01fa04bc068891b1232247c6a18b55011633e463e875506220c7405e40d181fa04cc02090fb01a6163420940c7803e005436c80c71476285c0928a3112be06144f089cb238a1cbc47788f711fa23fc6668cdf16762d9c5628cf903ee0c444a680bd1486073472a8ebb09ee076476b82a7104e3d52063c01f02ea005407680c713aa04a44f4873311fa23d45628b2d03b61b1406940c7802a007c0ba80ed0e6223f447a8ac5165a03440aa812d21f605e4063873081a3005400f817501a203b609a8a0b141a27944dd873311fa23d45628b2d0862283c47a8b2d0122034a00fc015003e030c02b813301aa011c07580ed0046002452c40ed808200ae3338257026603542af812f0c2e0804261802b1236247c3e38d430f8633e412f893501c20ef2015c2d50056066416588ac81d704cc06a855f008e3ce407e401f802a007c51d8a17024a28c44af818513c21fa439789f511ee23fc59d8b55011633e40d2875503ee0c444a680bd01e6290a05ec6d90c4e121c22984570b6613842c384c1098a02f2068c24b0e61007e00a801f05aa224439888f711fa23d459d8b55158a2cb45b980d1144e275409486f50de2159c0fc800b01a6329c514852b1caa0e2c0fe907d0159034e333802b869a00aa068c015003e224439888f5165a031c12580d0818f0d3447a8b2d0db2189c333816f005700ac0278689088e0db43b882d3056a03b2015c04f06da192432381b103d2075416e8329005502f6027820b05ba09ac075401f802a007c398802d017a27441258136817b1cc447a8045165a0974077812d02fe04d478387710bbe3e5a016c9e50496043a00fc9d5025203bc4f44015803e011c051817501fa010409980c301aa080400a811b004600245ea85bf0452246c0e980c6802b199c0168d1b123603243e18ca516ea328c00a8689060206c2016c6670ee200b43ba40a3808204cc061812f01aa028c16a820103ae046c011800917aa16fc48c8b550a5602f440c8108817b373c0a680d28147095c30b80410266035407e80b712322f54610811b0d12199c38284510179007e051873111ee23f45aa8ac501e228ec0928a3112be27844e591c51b9e03dc52185bf039a3aec00f81d3140e080c12084f7036a0c7448441d38c2a04ea07bc8f5008a199c68d8a0716ea03da078c73111ea2cb405181750396074c09480f101a1)) (q (ReplayFast.packedGroup 6 0x224c46d814910a2080400e84c916ea108420d87fb019217042df85c3078a06f43d6811b05c2175c20e86510c3a1b841098145047e07f200cc00b0266030c01e8057040200640248c20803303542af800f01860464023801907de0daa024c00b01aa157c0078119008e0e04609400d813e157c3aa8bab121a1c44006403d806a002c099800f01860464023812f01aa136c15980c9095e00f40a28201009230846dc891b1232247448f865d0cbe20bc69d87c316aa317c67c83cf1b9e1b9c65481fd0e9e2164056828303220b42024c00b026600f406a800f023200d415980c9018637e408d815d0d120d342fd919a807b002c09980350186011c01dc0d51d4a08e407e8689052500d60058133001e030c08c8047025e03540208693007605140ae82010e263084064891b1232247400c8ca516aa317c02b85af116a373c5468213078a06d40fe8c43015a395408d803d0a92153c13d822d006a383c1a2403d801603540cf8751062219440a18b828077002c061800f023201043498133008e035410087131842032448c80b701fa006402b8067122611443288fb304520ca406b830101ce0d1416e86451f7211ca00cc55f07fd002e007800b026204a409b803b181a23dc47e88f511fe2cec435804519f200f4124905d026a0acc09181ad012a00642c48c7901c620dc05c85491efa0fea01ec00f001604a409b8c0d11ea2cb401d8131005e305c0bf8bbb094a109c059400b807a03fc01d800b057a092439888f7016e0004030804913d2005c13580730d7e282c08e80e3154d012639888f716aa2a341248a8111fe33e405b88990a9e0122005c03d06b203fc01d800b031a051a005c03d01fe0924007803b0e620acc47b88ff00162cec5aa8899016e33e4028807c80c3003c47b8b55150223fc67c8a2b140210042468d9f1d9601dc24340519502153c2468d9f0cba014401fc877127d002e0058a10807b003c01d802f007a00fc4ea89db00c20f3404489cf012a3a443958caf068e092c2a48efd13a231bc0544089807609bc77e8347201d00fe15e803d801e00bc01d873111ee23f447a8b9316aa317c596803d126627544ed80611ae6129412589d10566273c041865f0ea607bc627403d801e1cc447f8b99000223dc05b88f5165a2e745aa8b3b007600bc0458089145627a44df826b0cea00f44fd808d06ca282c4bb86f1013e00fa046cb2d07a200ea01ec03b001e00bc39888f7016e022c0448039056601f401e40898076003c017873111ee02dc0458039000223d459688fd10d6317c5aa8091007a023404484a511b212bc587408d9402271420080370eea12947ce840a807b0acc301808d023e00f4174408b9d4a08e44f48689246502265468dcf0107305c1348c1d03b1014e39688f5165a260a01dc03b026e0af4007812d02621cac47a804511fa2b145b388f7167604a40a58089022e014c124905d026a020c2c48b3d15fe13240d0816307b20f140a181ab0bb219240a48689032a16bc09f408980761cac47a804511ee2cec09b812900a6092482e81350106162426481a108a2058a029c03b001e0136098812d005e05fc696404980a6367a01dc00f0076092407f872500920f340268947144e28ac4df872d0196077447b88fd13d22d54562826b15022a340ec81b500fa1c6c071812b083a0e6203eca0b0aaa0dba026c3cd0492003c2a7873111ee23fc5aa8899016e33e42468dcf1b3e1d540008311009a014e32e8051836a1fb440680e9160d0136124854f01122adc062880c809300ec07f82bd00761c9407f80490e5a23dc05b8d8d13d1012601d80ff04921cc447b8b55016e367c328817300a21144026403b801e00bc01d89d513ae0a844ed403b801e00bc04583cd02ea01f439888f711fa23d45aa8c5f16ce2b145968a8d1afe000401d8ee3144e26fc67e859b116a10142058053009100ee1e6800f0e6223d4596803b01460dcc8b780a681470f3405140499dca087c244804880fb0f340ba800f005e28ac93c8733012201f41258a1081170af40c4800f005e022c077873111ee23f447a8b5518be2b145968a8d1afe000405d8ee3144e33f4032859b07de102c10f80490bce1c3c02940bb801e1cc447a8b2d01de00ec051916f13d6029e919824b161a1a2401a8f0481471a4c919408b801e28ac60680ef012223d44f78b2d080235fc5868225094a1dc412584bd056a0364782854904f502264f781dd138901f6007873111ea2cb42008b0d19fa1a2401a404d809a1caa032c8f5165a35fc47e8ac50ee245bc2008b0f00ca0cb201dca6b01223b8a01ac34d04d62a4c0e780350ce20ccc1e382d308b611ba01ac37b088d00ae15f803a801f003c01580a5045600d401dc2b9008d00d6007802b014a0f32015c00f005603fc01a82b9045500d600782b70f3a0d64916801704ae19dc1c38153020e0a7a015c00f006a035402380c3008204cc15c81450146015c04f855f18ba3d4444280fd165a00ac5ea811a806b003c15b80bf126627844ea89d7159a0f3412b8617006a00ec4e781b307ae1cac0b388fd11ea2b1459680450bd212941db4035801e02fc4eb89e1079a185c4ea8acd026e24cc03e83c50f9e03d42088bd5123e33e4044800f0c2e275405d85b7006a04ea044c00f079a185c1e287cf01ea2f5448c88c71236329421580c10992) (ReplayFast.packedGroup 6 0x3439888f5165a23f462f88f716aa00bc08080070ca21d440ab81df02f6009c0c080251f65009e3468c730386314423b89470515001e00280390026004400687310032040401788f5165a23f462f88f716aa00940308369088a001c6668753202e055c0ef817b0d1a31cc74d8c5108ee251c1644007800a0404012836900ba018416082630e4e036c00391c3062230944988115166d006647b8b3b00b62c14034401581c6019a006c00b041a00543998013001900560028015002600e40088733004e333447b8b550ea60c442a48059000a00f423583bf0ba2006201ec22d037100560028013007200443998027199a23dc5aa87530622152400a803d00b3056c02a403d845a00f40dc4027800a1944013815b211a098c1e3919523ad009e0028249020200941b4833304660eea00ac005045a175407288f302b6098c03780268027006c005873311ee2d5402c8011014a00e403a8013199a1d4c6cf855b0aaa15644fb893f13ca26ec18c80a08027004403a85ff00b21b642ee86510ba60eac39980150dbe004a03ac059002200e402fc0050bfe2e541ae4059800a00441cd90d70bfe016403a805e80ef25f4002405b927e016a03ac0ab029d004e50b8013141500562aa801480cf3804002403980360044159807300ce194401c873111ee2d543a880010aaa016a039c0050022098c038c00505820e8c700405b942e016c4f2406d800a1c9c13182c1043a14da034cb93005e003c4f483891455019e00280110582180c04e83e680c30014393817d07a900365c9802f001a00041c4800f1455016e1c48a1080b330bc002403980220164002811f0e4e054401c825907a90166159801080a72dbc0024047808e0072025c2031d76071a008c01100372f24002401180360494008804b025a014c0984051848e04a2025c01b025a004436c804b026a0494094810d0d3a091a025c01b024a0044094858d008e132439a8c8d02c5004600d8011036e049439a88f5165a05fc3b84011803600ac002812d00fe004447a8045003a05fc0ce8c0b0245006e00d802f000a006c0288a3b00fe272c36c804b13e9014600d8a3b00a228c402387330b1213247f48a0680a3014400d802e80a3001400d807f13961b644fa8a3b0056012e0028a170582098c4af81270e66337c66688f711fa0c4418d83191676053c14a8d77013205242738c9f08ae056438681b5090e040c3d44043800a0b5c1034035800a23cc2ec81610085006e01a873111ea2e4c596801b201a3b8c000800e8037001439888f5165a23dc59d80350202006c160802506d2012c5de80511f6600841698647211a43445748e0f08d2458c1104051961a45bc200800303fe28a2025c4450e6223d45968d7f069223dc5aa84db045a0f1c19981b9000201243288fb30ea62c3418d83190802020c13f8750809300141e3822d066613fc27c8b47211a10341c9806e806b006c01a873111ee23d45c98b3b165a01144a4900d0ede0124002807f003a132402d915110ee003a024c0050e6223d4596900d12921dbc47b889904c60b0471f8ac306d211141e383b5008e06e42a48cdf05b61494000847f0591011e0028263058238fc5618d1a807b00141e383bf0b9e006201ac005058201fc015801d006a199c3fa803b00b20ce46a3814f05ae2d0a01dc00500420da201ac72d006a092c05e401d8c2a047c01c8193000a00e430a82c121ae0da48c380850772106405a801d0ba500d650583ed246500ae00282c104c608b471f8ac306d20f1c19981e0804f0cdc04b4025800a0b041318059067204148408c24804301747d982d31a8d007637d8074801f002c007401b83961cb200cc26300de475a007c54f010d00364fa809113d1002e13a8004800f28a43298a2a800b00340058047001e001400c800714ba01a2003c20102660354124854f0232032400384af0ca20c8475a86bf01fa009c00d4019801a00140058133008e030c01d8068800b002c099800f001a046402380d5008200d4124854f0402348400c8005167622bc7c3400580ae132409980d5000a02dc8638893115e091200cc00b006a010409980d50492153c00781191a420324100800d008e00ac0a2803d1f1a03f2006c0190492003c005804701aa04cc2a7801d0642367c4868d43001a36f402b400d801e002c06a801904920074190800d0566001a00ec019001a1afc124800b01aa04cc2a7800f0e46046400e8057004207442c38187112622bc65480c90c060a442fa40218016012400ec019001a092400580d50266153c007811905660324257801d03a209cc2c38651010100760058133001e046400682b30192006412480d50a9e011c04d80fc801b002c02080190492003c08c804701aa04cc2a7801d00ae014416a8d21000a2214428800d101a0c4488f40058402015c26280d50266153c097893500e2158400281c914c2224c457844902420e3c4d5825f0049001632e865f0096216c1d9800510be10d4010405180160074024c0eb00ad007600c824900160354099854f001e010402384c9003a0c8408d806d0b7e269a00ec00b001e046400c824901aa04cc2a78041003a348406483c506a600f4392818b031e038c1cb8329186e3ecc049403d9226062a00ec0190492002c06a81330a9e003c0208119008e04bc07e81a304ba02dc52b890d120e))) (q (q (ReplayFast.packedGroup 5 0xc3ce922d000e0d4c03b8141118200f401f8385192e095409e8043009e38ca001c01f01120044001804c802300ac001800700c2009c092834d00ca2b0c028868900fe05b2001c01f000e00e400180190022001c030848100f60a7200cc00706ca001c15b803d00c2017c1a68b8300f61c1c09e40118006001c16a802d0902004401580910e55000e0448031003200bc00c808500061ccc47a8b2d000e2c3490a8587201a08b401e806500ea015403c82f7006a023c19982e706a1000e0018a10805b00b430b808308962b0c027806880330064018c4db003f001c01e842d00e900660038061010a007c015873300022e4c02380870062006401b8733000223f456288f716aa2e4c00782df1476012c5214085800e018403dc007010a00f402a8059069a01ea01cc727007102263938007007301645bc401f800e0b5401c8a17003e2832043c9cb001e26fa009c03d002502161a781d500ed000e5068a170006283a002d08d0009020e5af800481030ed4002407f83e2001203ec1a70009002e00583ae80f30da400240778bc2001203ac14f000900a6014800480ab015400240738c5a0012037c7bb000901ae602800480d32d6400240678fea0012032c32f000901866b1800480bf1f7c002405b966e001202cc2c10009013e0558004808b098c00240438536001201fc265000900f61928004806b056c002402d82c2001200cc8f5165a23f4562800705aa281c4dc89fd086227fa009c04f05ed001e0028bc9000e004c00c8279004e120401a80110e5623dc47a802d16762d54596803f15ba2b247738082807719c40304039857e26ea01ac005000e0adc00c82631c7e0da41e380270902004401a872b007208b419981b8806b1cac00282b3000e004c00c848100220adc1318e3f06d2009c47a8039165a01247d98db6804301e436081f4803300148808005002604040178189000e0adc00e9081004a435c04a80350e561fd403281b7242a0064010403584ce0f1c0858034803b01ac00240138026001c0a8848100260544393800700760074008805f0992163403b834706ae2d24452891b02e205a201dc00504c6004c00382b71c7e0e6c1b44027857e045a009c005000e004c15f807f022d004e00380270026011c39588f5008a00ec5038a3b16ea28c201dc72b11ea011401c8a27217e27ea01ccb93001e0afc4974027800e004c24080050026001c15b802b0e5623d459680110fea005415f815f1381005600282b504c6199c01d8c87067202c414b80431685004e03f800480230afc4df40078036001c0088073024a00143938a910f6d003610e8014800f002c10680130072) (ReplayFast.packedGroup 4 0x15c2af8201033e002c1888d431fce01d2008c0030012003c099804101861a4c00e8049028a194433882011b42046c586823d01f632dc48d816b00c5003e00480030231002600d80030002001c00780570266157c00485ff0db2030c10084c3066a002c84c8893115e350c2528f071daa03842d381a8801f01b4004c01b000e000c00980c3001e008c0048110801f000c0208013002a000c061800f0006001c000813300ae155430a87cf0756004428c4015800e000c00b8013018600540118110802f000c0618009002b000c3338d1b0026030c020800f8006001c0008597099203240998c0b0f86003a009c003005600540618041002e004c08d8023000616fc01e80190265004e0098014802f000c00a80c30d120024333806503610056001802b0082005408d80c30012008c07e801702650056015805900ce005200cc003000e00fc02b855f18fa0a9448783471196301a00bc0030002001c2df80570abe31f4152890f120e232c596863921f6070417182ad1e5a269a008cd43001d001e06a8003803e001c030800306a601dc00880f9002e0d4c0a0803d007e0e5c29b801900fe31b43bc81131859006601f803d072e14dc7d985ef00dd0046003800306a601dc0a0803d007e48b43ce8011015e00a4021806b1ade04f42de878e8023)) (q (ReplayFast.packedGroup 3 0x2600280070012000c1904005800200e400d8004801700040228070800b002400180c30202004400480030002001c00780c90266009403c803b0a9e16340028057098a00cc1cf88b10622350c5608074800b000403c805d1f661c9c0058073078e0014040801306aa06e403e845f0b69004e000805d0041004600481010012000401280791f66096a005c1510003006c00780030002032406180410e2604ca000c00f000e000c000804101861a4c099800b0b1a153c11487710ca2194c32e891b12321f0c652889900a605142d784c915fe22d42f9400b801e0024001800700020404099804101861a4c01280790022) (ReplayFast.packedGroup 1 0x800306b2016a000c0030e460002001c0590012001c00780050006002c061800d0b9a015a006c00d0001001600280030235)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474121 : (runProg 6 (evenMask 217) (s2474121,get4 s2474121 0) p2474121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h32 h43 h44 h52 h58 h59 h61 h64 h91 h96 h112 h113 h114 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2474121 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u70 Z1095 70),Z4109,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1828,(R u114 Z2675 114)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3690,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1290,(R u7 Z1976 7),Z2794⟩,⟨⟨(R u70 Z667 70),Z3864,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1466,(R Z2169 u122 122),Z2906⟩,⟨⟨Z937,Z3981,Z937,Z937⟩,(R u96 Z1635 96),(R Z2378 u112 112),Z3247⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3524,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1129 7),Z4137,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1863,Z2691⟩,⟨⟨Z440,Z3739,Z440,Z440⟩,(R u91 Z1350 91),Z2014,Z2819⟩,⟨⟨Z739,Z3886,Z739,Z739⟩,(R Z1502 u32 32),(R Z2297 u61 61),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z980,Z4005,Z980,Z980⟩,(R u65 Z1675 65),Z2424,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3601,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1184 u32 32),Z4160,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R Z1900 u69 69),Z2729⟩,⟨⟨(R u12 Z544 12),Z3789,(R u12 Z544 12),(R u12 Z544 12)⟩,(R u96 (R u91 Z1402 91) 96),Z2064,Z2844⟩,⟨⟨(R u65 Z830 65),Z3918,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,(R Z2325 u125 125),Z3097⟩,⟨⟨Z1022,Z4042,Z1022,Z1022⟩,Z1730,(R u57 Z2502 57),Z3335⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3645,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1234 57),(R u70 Z1941 70),(R Z2776 u50 50)⟩,⟨⟨(R Z627 u69 69),Z3830,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1436,(R (R Z2138 u44 44) u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u114 Z886 114),Z3938,(R u114 Z886 114),(R u114 Z886 114)⟩,(R u91 Z1572 91),Z2342,Z3204⟩,⟨⟨(R Z1056 u69 69),Z4062,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1775,Z2610,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1102 70),Z4114,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1837,Z2679⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3710,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1294 u58 58),(R u71 Z1988 71),Z2806⟩,⟨⟨(R u70 Z674 70),Z3874,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1477 u125 125),Z2263,Z2910⟩,⟨⟨Z951,Z3987,Z951,Z951⟩,(R u96 Z1639 96),(R u43 Z2383 43),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3550,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u71 Z1144 71),(R Z4142 u112 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1875 u5 5),Z2701⟩,⟨⟨Z457,Z3754,Z457,Z457⟩,(R u91 Z1366 91),Z2022,Z2824⟩,⟨⟨(R (R Z787 u76 76) u112 112),Z3900,(R (R Z787 u76 76) u112 112),(R (R Z787 u76 76) u112 112)⟩,(R u96 Z1510 96),(R Z2302 u61 61),Z3052⟩,⟨⟨Z990,Z4009,Z990,Z990⟩,(R Z1687 u113 113),(R Z2432 u112 112),Z3317⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3609,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u96 Z1191 96),Z4164,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u6 Z1912 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3805,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,(R u96 (R u91 Z1408 91) 96),(R u57 (R u43 Z2076 43) 57),Z2849⟩,⟨⟨Z845,(R Z3924 u112 112),Z845,Z845⟩,Z1549,Z2329,(R Z3101 u122 122)⟩,⟨⟨Z1034,Z4046,Z1034,Z1034⟩,Z1741,(R Z2511 u50 50),Z3372⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3654,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1252 121),(R u70 Z1949 70),Z2781⟩,⟨⟨(R u6 Z635 6),Z3835,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1445,Z2144,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z899,Z3948,Z899,Z899⟩,(R u91 Z1578 91),Z2348,(R Z3208 u125 125)⟩,⟨⟨(R u6 Z1065 6),(R Z4082 u112 112),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1796 u107 107),(R (R Z2618 u52 52) u59 59),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1113 7),Z4119,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1847,Z2683⟩,⟨⟨(R u65 Z402 65),Z3716,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1309,(R u71 Z1997 71),Z2810⟩,⟨⟨Z682,Z3878,Z682,Z682⟩,Z1481,(R (R (R Z2274 u76 76) u107 107) u112 112),(R u57 Z2928 57)⟩,⟨⟨Z963,Z3993,Z963,Z963⟩,(R u1 Z1649 1),(R u43 Z2388 43),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3568,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1152 71),(R Z4146 u112 112),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1881,Z2707⟩,⟨⟨(R Z473 u76 76),Z3760,(R Z473 u76 76),(R Z473 u76 76)⟩,(R u91 (R Z1372 u75 75) 91),Z2033,Z2835⟩,⟨⟨(R u1 Z802 1),Z3906,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,Z2307,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z1001,Z4013,Z1001,Z1001⟩,Z1704,Z2450,Z3321⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3620,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u96 Z1198 96),(R u6 Z1920 6),Z2753⟩,⟨⟨Z610,Z3817,Z610,Z610⟩,Z1416,(R u121 Z2098 121),Z2855⟩,⟨⟨(R Z870 u50 50),Z3930,(R Z870 u50 50),(R Z870 u50 50)⟩,(R u96 Z1563 96),Z2333,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z1041,Z4052,Z1041,Z1041⟩,Z1749,(R u114 Z2586 114),Z3378⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3661,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1260 121),Z1958,(R u114 Z2785 114)⟩,⟨⟨(R u6 Z644 6),Z3841,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1453 u61 61),Z2154,Z2890⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3962,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u96 Z1617 96),Z2361,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z1073 6),Z4087,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1800,Z2627,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1122 7),(R Z4132 u112 112),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1851,(R u114 Z2687 114)⟩,⟨⟨Z421,Z3722,Z421,Z421⟩,(R Z1319 u122 122),(R u71 Z2003 71),Z2814⟩,⟨⟨(R u71 Z726 71),Z3882,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,Z2280,(R u121 Z2944 121)⟩,⟨⟨(R Z975 u52 52),(R Z3999 u112 112),(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1656 1),Z2396,Z3295⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3591,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1158,Z4156,Z1158,Z1158⟩,Z1889,(R Z2722 u61 61)⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3773,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,(R u12 Z1389 12),Z2049,Z2839⟩,⟨⟨Z814,Z3912,Z814,Z814⟩,(R u96 Z1519 96),Z2315,Z3086⟩,⟨⟨Z1009,Z4036,Z1009,Z1009⟩,(R u114 Z1722 114),(R Z2459 u64 64),Z3327⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3635,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1212,(R u6 Z1925 6),Z2761⟩,⟨⟨Z618,Z3826,Z618,Z618⟩,Z1430,(R Z2112 u107 107),Z2859⟩,⟨⟨(R u114 Z878 114),Z3934,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u96 (R u91 Z1567 91) 96),Z2337,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z1051 u69 69),Z4058,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u43 Z1760 43),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3385⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1272,(R u7 Z1968 7),(R u114 Z2790 114)⟩,⟨⟨(R u6 Z651 6),Z3860,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1459,(R Z2164 u122 122),Z2900⟩,⟨⟨(R u91 Z929 91),Z3972,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1625 96),Z2372,Z3242⟩,⟨⟨(R u70 Z1086 70),Z4104,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1824 u44 44) u52 52),(R Z2643 u113 113),Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u70 Z1097 70),Z4110,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1830,(R u114 Z2676 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3696,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1291 u58 58),(R u7 Z1977 7),(R u114 Z2796 114)⟩,⟨⟨(R u70 Z668 70),Z3866,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,(R u43 Z2181 43),Z2907⟩,⟨⟨(R u91 Z939 91),Z3982,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1636 96),(R Z2379 u112 112),Z3255⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3525,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1130 7),Z4138,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1866,Z2693⟩,⟨⟨(R Z446 u9 9),Z3742,(R Z446 u9 9),(R Z446 u9 9)⟩,(R u91 Z1353 91),Z2016,Z2820⟩,⟨⟨(R u12 Z752 12),Z3896,(R u12 Z752 12),(R u12 Z752 12)⟩,(R Z1505 u32 32),(R Z2299 u61 61),(R u121 Z3036 121)⟩,⟨⟨Z981,Z4006,Z981,Z981⟩,(R u65 Z1679 65),(R (R Z2429 u107 107) u112 112),(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3602,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1187 u32 32),Z4161,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R Z1901 u69 69),Z2730⟩,⟨⟨(R (R u12 Z553 12) u44 44),Z3791,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,(R u91 Z1403 91),(R u57 (R u43 Z2067 43) 57),Z2845⟩,⟨⟨(R u65 Z832 65),Z3921,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1526,(R Z2326 u125 125),Z3098⟩,⟨⟨(R Z1025 u5 5),Z4043,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u114 Z1731 114),(R u57 Z2503 57),Z3337⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3651,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1944 70),(R Z2778 u50 50)⟩,⟨⟨(R Z628 u69 69),Z3831,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1439,(R (R Z2140 u44 44) u58 58),(R Z2882 u52 52)⟩,⟨⟨(R u114 Z889 114),Z3941,(R u114 Z889 114),(R u114 Z889 114)⟩,(R u91 Z1573 91),Z2343,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z1057,Z4078,Z1057,Z1057⟩,Z1778,Z2613,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1103 70),(R Z4115 u112 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1839,Z2680⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3712,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1295 u58 58),(R u71 Z1991 71),Z2807⟩,⟨⟨(R u70 Z676 70),Z3875,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),(R (R Z2270 u107 107) u112 112),Z2911⟩,⟨⟨Z952,Z3988,Z952,Z952⟩,Z1640,Z2384,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3563,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z1146 71),(R Z4143 u112 112),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1877 u5 5),Z2703⟩,⟨⟨Z466,Z3756,Z466,Z466⟩,(R u91 (R Z1369 u75 75) 91),Z2023,Z2829⟩,⟨⟨Z792,Z3901,Z792,Z792⟩,(R u96 Z1511 96),Z2303,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z992,Z4010,Z992,Z992⟩,Z1693,(R (R Z2433 u107 107) u112 112),Z3318⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3610,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1193,Z4165,Z1193,Z1193⟩,(R u6 Z1914 6),(R Z2750 u125 125)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3806,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,(R u91 Z1410 91),(R u57 (R u43 Z2078 43) 57),Z2850⟩,⟨⟨Z847,Z3927,Z847,Z847⟩,(R (R (R Z1555 u15 15) u27 27) u32 32),Z2330,(R Z3102 u122 122)⟩,⟨⟨Z1035,Z4047,Z1035,Z1035⟩,Z1746,(R u114 Z2579 114),Z3373⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3656,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1950 70),Z2782⟩,⟨⟨(R u6 Z638 6),Z3837,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1450 u61 61),Z2145,Z2886⟩,⟨⟨Z902,Z3952,Z902,Z902⟩,(R u91 Z1579 91),Z2351,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z1067 6),Z4084,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1797 u107 107),(R (R Z2619 u52 52) u59 59),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1116 7),Z4120,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1848,(R u114 Z2684 114)⟩,⟨⟨(R u65 Z411 65),Z3718,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1312,(R u71 Z1999 71),Z2811⟩,⟨⟨(R u71 Z714 71),Z3879,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,Z2276,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z972,Z3994,Z972,Z972⟩,(R u1 Z1650 1),Z2390,Z3291⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3569,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1153 71),Z4153,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1883,Z2710⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3761,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,(R u91 (R Z1373 u75 75) 91),Z2034,Z2836⟩,⟨⟨(R u1 Z804 1),Z3907,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,Z2309,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z1002,Z4014,Z1002,Z1002⟩,(R Z1716 u50 50),(R (R Z2456 u44 44) u64 64),Z3322⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3629,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u96 Z1200 96),(R u6 Z1921 6),Z2755⟩,⟨⟨Z612,Z3823,Z612,Z612⟩,(R u96 Z1419 96),(R u121 Z2100 121),Z2856⟩,⟨⟨Z872,Z3931,Z872,Z872⟩,(R u96 Z1564 96),Z2334,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z1043,Z4054,Z1043,Z1043⟩,(R u43 Z1751 43),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3380⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3663,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1261 121),(R u7 Z1962 7),(R u114 Z2786 114)⟩,⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1454 u61 61),Z2156,Z2892⟩,⟨⟨(R (R Z922 u3 3) u27 27),(R Z3964 u112 112),(R (R Z922 u3 3) u27 27),(R (R Z922 u3 3) u27 27)⟩,(R u96 Z1620 96),Z2362,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z1074 6),Z4088,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1820 u44 44) u52 52),Z2629,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3519,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1124 7),Z4134,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1852,(R u114 Z2688 114)⟩,⟨⟨(R u12 Z433 12),Z3733,(R u12 Z433 12),(R u12 Z433 12)⟩,(R Z1320 u122 122),(R u71 Z2004 71),Z2815⟩,⟨⟨(R u71 Z727 71),Z3883,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,Z2283,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R Z976 u52 52),(R Z4000 u112 112),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1661,(R u43 Z2399 43),(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3593,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1163,Z4157,Z1163,Z1163⟩,Z1890,(R Z2724 u61 61)⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3784,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1390,(R Z2059 u112 112),Z2840⟩,⟨⟨(R u65 Z821 65),Z3915,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1520 96),Z2317,Z3088⟩,⟨⟨Z1013,Z4037,Z1013,Z1013⟩,Z1724,(R (R Z2460 u44 44) u64 64),Z3328⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3641,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1216,(R u70 Z1935 70),Z2762⟩,⟨⟨Z619,Z3827,Z619,Z619⟩,Z1431,Z2117,Z2862⟩,⟨⟨(R u114 Z880 114),Z3935,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u96 Z1569 96),Z2339,Z3198⟩,⟨⟨(R Z1053 u69 69),Z4059,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u43 Z1763 43),(R (R u114 Z2593 114) u122 122),Z3386⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3680,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1274,(R u7 Z1971 7),(R u114 Z2791 114)⟩,⟨⟨(R u6 Z653 6),Z3861,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1460,(R Z2166 u122 122),Z2901⟩,⟨⟨Z931,Z3974,Z931,Z931⟩,(R u96 Z1626 96),Z2374,Z3243⟩,⟨⟨(R u70 Z1089 70),(R Z4105 u112 112),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1825 u44 44) u52 52),(R Z2644 u113 113),Z3479⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3498,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u70 Z1099 70),Z4111,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1833,(R u114 Z2677 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3707,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1292 u58 58),(R u7 Z1978 7),(R u114 Z2797 114)⟩,⟨⟨(R u70 Z670 70),Z3868,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1471,(R u43 (R u11 Z2188 11) 43),Z2908⟩,⟨⟨(R u91 Z942 91),Z3983,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1637 96),(R Z2381 u112 112),Z3256⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3545,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u71 Z1139 71),Z4139,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1869,Z2698⟩,⟨⟨Z453,Z3746,Z453,Z453⟩,(R u91 Z1355 91),Z2017,Z2821⟩,⟨⟨(R (R Z763 u15 15) u32 32),Z3898,(R (R Z763 u15 15) u32 32),(R (R Z763 u15 15) u32 32)⟩,(R u96 Z1508 96),(R Z2300 u61 61),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z984,Z4007,Z984,Z984⟩,(R u65 Z1681 65),(R (R Z2430 u107 107) u112 112),(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3606,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1189 u32 32),Z4162,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1905,Z2736⟩,⟨⟨Z580,Z3801,Z580,Z580⟩,(R u91 Z1405 91),(R u57 Z2070 57),Z2846⟩,⟨⟨(R u65 Z835 65),Z3922,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1532,(R Z2327 u125 125),(R Z3099 u122 122)⟩,⟨⟨(R Z1027 u5 5),Z4044,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u114 Z1733 114),(R u57 Z2505 57),Z3339⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3652,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u121 Z1249 121),(R u70 Z1946 70),(R Z2779 u50 50)⟩,⟨⟨(R Z631 u69 69),Z3832,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1440,(R (R Z2141 u44 44) u58 58),(R Z2883 u64 64)⟩,⟨⟨Z892,Z3942,Z892,Z892⟩,Z1575,Z2345,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u6 Z1060 6),Z4079,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1784,(R (R Z2615 u52 52) u59 59),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z4117,Z1105,Z1105⟩,Z1842,Z2681⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3713,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1303,(R u71 Z1993 71),Z2808⟩,⟨⟨(R u70 Z677 70),Z3876,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1479 u125 125),(R (R (R Z2271 u76 76) u107 107) u112 112),(R u57 Z2926 57)⟩,⟨⟨Z956,Z3991,Z956,Z956⟩,(R u1 Z1644 1),Z2385,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3564,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z1148 71),(R Z4144 u112 112),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1879,Z2704⟩,⟨⟨(R Z468 u76 76),Z3758,(R Z468 u76 76),(R Z468 u76 76)⟩,(R u91 Z1370 91),Z2025,Z2833⟩,⟨⟨(R u1 Z795 1),Z3902,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,Z2304,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z998,Z4011,Z998,Z998⟩,Z1695,Z2437,Z3319⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3611,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u96 Z1194 96),Z4166,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1915 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z607,Z3810,Z607,Z607⟩,(R u96 Z1412 96),(R u57 Z2081 57),Z2853⟩,⟨⟨Z856,Z3928,Z856,Z856⟩,(R u96 (R u91 Z1561 91) 96),Z2331,Z3158⟩,⟨⟨Z1037,Z4049,Z1037,Z1037⟩,Z1747,(R u114 Z2580 114),Z3375⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3658,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1951 70),Z2783⟩,⟨⟨(R u6 Z641 6),Z3839,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1451 u61 61),Z2148,Z2887⟩,⟨⟨Z905,Z3956,Z905,Z905⟩,(R u96 Z1614 96),Z2354,Z3211⟩,⟨⟨(R u6 Z1069 6),Z4085,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1798 u107 107),(R Z2620 u59 59),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3514,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1118 7),Z4121,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1849,(R u114 Z2685 114)⟩,⟨⟨(R u65 Z412 65),Z3719,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1317 u122 122),(R u71 Z2000 71),Z2812⟩,⟨⟨(R u71 Z720 71),Z3880,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,Z2277,(R u121 Z2937 121)⟩,⟨⟨(R Z973 u52 52),Z3997,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1653 1),(R u43 Z2393 43),Z3292⟩⟩,⟨⟨⟨Z141,Z3570,Z141,Z141⟩,⟨(R u71 Z1155 71),Z4154,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1884,Z2712⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3762,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R u91 (R Z1374 u75 75) 91),Z2035,Z2837⟩,⟨⟨(R u1 Z808 1),Z3908,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1517,Z2311,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z1003,Z4032,Z1003,Z1003⟩,(R Z1718 u50 50),(R Z2457 u44 44),Z3323⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3632,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u96 Z1204 96),(R u6 Z1923 6),Z2756⟩,⟨⟨Z613,Z3824,Z613,Z613⟩,Z1428,(R u121 Z2107 121),Z2857⟩,⟨⟨(R u114 Z875 114),Z3932,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u96 (R u91 Z1565 91) 96),Z2335,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z1045,(R Z4055 u112 112),Z1045,Z1045⟩,Z1752,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3382⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3665,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1269,(R u7 Z1965 7),Z2787⟩,⟨⟨(R u6 Z648 6),Z3858,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1455,Z2158,Z2896⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3968,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u96 Z1622 96),Z2363,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z1076 6),Z4089,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1821 u44 44),(R Z2641 u113 113),Z3469⟩⟩⟩,⟨⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨(R u7 Z1126 7),Z4135,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1858,(R u114 Z2689 114)⟩,⟨⟨(R u12 Z434 12),Z3735,(R u12 Z434 12),(R u12 Z434 12)⟩,(R Z1321 u122 122),Z2005,Z2817⟩,⟨⟨(R u71 Z732 71),Z3884,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,Z2287,(R u121 Z3026 121)⟩,⟨⟨(R Z977 u52 52),Z4003,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1670 65),(R Z2406 u15 15),(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3595,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1170,Z4158,Z1170,Z1170⟩,Z1892,(R Z2725 u61 61)⟩,⟨⟨(R u12 (R u11 Z535 11) 12),Z3786,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,(R u12 Z1391 12),(R Z2061 u112 112),Z2841⟩,⟨⟨(R u65 Z824 65),Z3916,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1522 96),Z2320,Z3095⟩,⟨⟨Z1017,Z4039,Z1017,Z1017⟩,(R u114 Z1725 114),(R (R Z2461 u44 44) u64 64),Z3331⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3642,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1223 57),(R u70 Z1938 70),Z2767⟩,⟨⟨Z622,Z3828,Z622,Z622⟩,Z1433,Z2122,Z2863⟩,⟨⟨Z882,Z3936,Z882,Z882⟩,(R u96 Z1570 96),Z2340,Z3199⟩,⟨⟨(R Z1054 u69 69),Z4060,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1769 u3 3),Z2594,Z3388⟩⟩,⟨⟨⟨Z315,Z3684,Z315,Z315⟩,Z1275,(R u7 Z1973 7),(R u114 Z2792 114)⟩,⟨⟨(R u70 Z661 70),Z3862,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1462,(R Z2167 u122 122),Z2902⟩,⟨⟨(R u91 Z933 91),Z3976,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1628 96),(R Z2376 u112 112),Z3244⟩,⟨⟨(R u70 Z1091 70),Z4107,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1826,(R Z2646 u113 113),Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3500,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u70 Z1100 70),Z4112,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1834,Z2678⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3708,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1293 u58 58),Z1979,Z2803⟩,⟨⟨(R u70 Z673 70),Z3873,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1476 u125 125),(R (R (R u43 Z2191 43) u44 44) u59 59),Z2909⟩,⟨⟨Z947,Z3984,Z947,Z947⟩,(R u96 Z1638 96),Z2382,Z3257⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3546,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z1142 71),(R Z4141 u112 112),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1874 u5 5),Z2700⟩,⟨⟨Z454,Z3749,Z454,Z454⟩,(R u91 Z1359 91),Z2019,Z2823⟩,⟨⟨(R u96 Z768 96),Z3899,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1509 96),(R Z2301 u61 61),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z986,Z4008,Z986,Z986⟩,(R u65 Z1684 65),(R (R Z2431 u107 107) u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3608,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1190,Z4163,Z1190,Z1190⟩,(R u6 Z1909 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z590,Z3803,Z590,Z590⟩,(R u96 (R u91 Z1406 91) 96),(R u57 Z2072 57),Z2847⟩,⟨⟨(R Z840 u113 113),(R Z3923 u112 112),(R Z840 u113 113),(R Z840 u113 113)⟩,Z1534,(R Z2328 u125 125),(R Z3100 u122 122)⟩,⟨⟨Z1032,Z4045,Z1032,Z1032⟩,(R u114 Z1736 114),(R u57 Z2506 57),Z3341⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3653,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,(R u121 Z1251 121),(R u70 Z1947 70),(R u114 Z2780 114)⟩,⟨⟨Z633,Z3833,Z633,Z633⟩,Z1442,(R (R Z2143 u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z898,Z3946,Z898,Z898⟩,Z1576,Z2346,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u6 Z1063 6),Z4081,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1794 u107 107),(R (R Z2616 u52 52) u59 59),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3509,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,Z4118,Z1110,Z1110⟩,Z1846,Z2682⟩,⟨⟨(R u65 Z399 65),Z3715,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1306,(R u71 Z1994 71),Z2809⟩,⟨⟨(R u70 Z679 70),Z3877,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1480 u125 125),(R (R (R Z2272 u76 76) u107 107) u112 112),(R u57 Z2927 57)⟩,⟨⟨Z957,Z3992,Z957,Z957⟩,(R u1 Z1647 1),(R u43 Z2387 43),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3566,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1150 71),(R Z4145 u112 112),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,Z2706⟩,⟨⟨(R Z469 u76 76),Z3759,(R Z469 u76 76),(R Z469 u76 76)⟩,(R u91 (R Z1371 u75 75) 91),Z2028,Z2834⟩,⟨⟨(R u1 Z798 1),Z3905,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,Z2306,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z999,Z4012,Z999,Z999⟩,Z1698,Z2439,Z3320⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3613,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1196,Z4167,Z1196,Z1196⟩,(R u6 Z1918 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z609,Z3816,Z609,Z609⟩,(R u96 Z1414 96),(R u121 Z2096 121),Z2854⟩,⟨⟨(R Z868 u50 50),Z3929,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u96 Z1562 96),Z2332,Z3178⟩,⟨⟨Z1039,Z4051,Z1039,Z1039⟩,(R u43 Z1748 43),(R u114 Z2583 114),Z3376⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3660,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 (R u91 Z1258 91) 121),Z1952,(R u114 Z2784 114)⟩,⟨⟨(R u6 Z642 6),Z3840,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1452 u61 61),Z2150,Z2889⟩,⟨⟨Z911,Z3958,Z911,Z911⟩,(R u96 Z1615 96),Z2360,Z3231⟩,⟨⟨(R u6 Z1071 6),Z4086,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1799,Z2625,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3515,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1120 7),Z4122,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1850,(R u114 Z2686 114)⟩,⟨⟨(R Z417 u75 75),Z3721,(R Z417 u75 75),(R Z417 u75 75)⟩,(R Z1318 u122 122),(R u71 Z2002 71),Z2813⟩,⟨⟨(R u71 Z721 71),Z3881,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,Z2278,(R u121 Z2938 121)⟩,⟨⟨(R Z974 u52 52),Z3998,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1655 1),(R u43 Z2394 43),(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3589,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1156 71),Z4155,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1886,(R Z2721 u61 61)⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3763,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,Z1375,Z2043,Z2838⟩,⟨⟨(R u1 Z811 1),Z3911,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1518 96),Z2313,Z3083⟩,⟨⟨Z1004,Z4034,Z1004,Z1004⟩,Z1721,(R (R Z2458 u44 44) u64 64),Z3324⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3633,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u96 Z1207 96),(R u6 Z1924 6),Z2757⟩,⟨⟨Z616,Z3825,Z616,Z616⟩,Z1429,(R u121 Z2109 121),Z2858⟩,⟨⟨Z876,Z3933,Z876,Z876⟩,(R u96 (R u91 Z1566 91) 96),Z2336,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z1048,Z4057,Z1048,Z1048⟩,(R u43 Z1754 43),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3384⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3666,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1270,(R u7 Z1967 7),Z2788⟩,⟨⟨(R u6 Z650 6),Z3859,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,Z2161,Z2898⟩,⟨⟨(R u91 Z926 91),Z3970,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1623 96),Z2365,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z1077 6),Z4102,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1823 u44 44) u52 52),(R Z2642 u113 113),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3522,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u7 Z1127 7),Z4136,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1860,Z2690⟩,⟨⟨(R u12 Z437 12),Z3737,(R u12 Z437 12),(R u12 Z437 12)⟩,(R u91 Z1349 91),Z2011,Z2818⟩,⟨⟨(R Z735 u75 75),Z3885,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1500,Z2294,(R u121 Z3027 121)⟩,⟨⟨Z978,Z4004,Z978,Z978⟩,(R u65 Z1673 65),Z2422,Z3301⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3596,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1176,Z4159,Z1176,Z1176⟩,Z1895,(R Z2726 u61 61)⟩,⟨⟨(R u12 Z538 12),Z3787,(R u12 Z538 12),(R u12 Z538 12)⟩,(R u12 Z1395 12),(R Z2063 u112 112),Z2843⟩,⟨⟨(R u65 Z826 65),Z3917,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1523 96),(R Z2323 u125 125),Z3096⟩,⟨⟨Z1019,(R Z4040 u112 112),Z1019,Z1019⟩,(R u114 Z1727 114),(R u57 Z2499 57),Z3333⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3644,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1225 57),(R u70 Z1940 70),Z2768⟩,⟨⟨Z625,Z3829,Z625,Z625⟩,Z1434,Z2124,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u114 Z884 114),Z3937,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u91 Z1571 91),Z2341,Z3200⟩,⟨⟨(R Z1055 u69 69),Z4061,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1773,Z2606,Z3390⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3689,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1286,(R u7 Z1974 7),Z2793⟩,⟨⟨(R u70 Z664 70),Z3863,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1465,(R Z2168 u122 122),Z2903⟩,⟨⟨(R u91 Z935 91),Z3978,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1634 96),(R Z2377 u112 112),Z3245⟩,⟨⟨(R u70 Z1093 70),Z4108,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1827,(R u114 Z2674 114),Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474121 ok2474121)
