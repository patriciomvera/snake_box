import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 62129856946257) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 11274616849) (lf 93469629776035) (lf 93469629776035)) (lf 864795044787617948) (lf 14564384919)) (node (node (lf 647199) (lf 17249067199) (lf 647199) (lf 647199)) (node (lf 97318121824393) (lf 14631207002) (lf 97318121824393) (lf 97318121824393)) (lf 106115557171377) (lf 6510321741)) (node (node (lf 118209782145171) (lf 3309861) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040468655) (lf 139652607492186) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 15638241477)) (node (node (lf 10537361557) (lf 12214255621) (lf 10537361557) (lf 10537361557)) (lf 35737953558569) (lf 5436465223) (lf 9150666052579048063144))) (node (node (node (lf 172037) (lf 141303419117745) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 15033171985) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705583) (lf 8120967257)) (node (node (lf 401425) (lf 1157564758318907584) (lf 401425) (lf 401425)) (node (lf 1342097980676988962) (lf 15704965174) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 5033730115) (lf 17114603679)) (node (node (lf 3246879176145877778440) (lf 3309875) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 91880723694654925561987088) (lf 16108044400) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107132035271) (lf 128108608413863)) (node (node (lf 4228112407) (lf 15435874309) (lf 4228112407) (lf 4228112407)) (lf 106115288719513) (lf 53331750412361) (lf 7584194637))) (node (node (node (lf 1122313) (lf 1876149) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 100065759117336) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309487) (lf 123709622395033)) (node (node (lf 84672462880915) (lf 3178765) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703019) (lf 117660629778496) (lf 3288703019) (lf 3288703019)) (lf 55530505183301) (lf 53332488618016)) (node (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (lf 3959873587) (lf 113813212455107) (lf 66527500755017)) (node (node (lf 35736342732825) (lf 11274616839) (lf 35736342732825) (lf 35736342732825)) (lf 9150449853405299277976) (lf 132505178579145) (lf 1957999))) (node (node (node (lf 1286289) (lf 8255283261) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 105564391079976) (lf 26940786663461) (lf 26940786663461)) (lf 35738222010401) (lf 14832853147)) (node (node (lf 30238650343447) (lf 3326229) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906218149) (lf 136352864600136) (lf 15906218149) (lf 15906218149)) (lf 56630151028807) (lf 6778806307)) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307581975) (lf 6241755205) (lf 128108608659625)) (node (node (lf 123708011454617) (lf 15033171975) (lf 123708011454617) (lf 123708011454617)) (lf 1548349) (lf 6241804309) (lf 132507192058063)))) (node (node (node (node (lf 1204357) (lf 508966138500743216) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 12214255633) (lf 55528357404707) (lf 55528357404707)) (lf 35738356244535) (lf 1777753)) (node (node (lf 1433745) (lf 141304358969569) (lf 1433745) (lf 1433745)) (node (lf 97318121808009) (lf 1917108) (lf 97318121808009) (lf 97318121808009)) (lf 106115288670369) (lf 123709890977997)) (node (node (lf 7896026205551489900678) (lf 3309863) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226791) (lf 131956428636256) (lf 12819226791) (lf 12819226791)) (lf 44535120453701) (lf 1062977070777794724)) (node (node (lf 12684894365) (lf 12885426181) (lf 12684894365) (lf 12684894365)) (lf 66524279136297) (lf 7449731143) (lf 131407546245291))) (node (node (node (lf 1220741) (lf 9445818464107209818288) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 15435874321) (lf 1368103) (lf 1368103)) (lf 96111964126363120197550110) (lf 8120901657)) (node (node (lf 1450129) (lf 3195139) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 105565599039546) (lf 129204227498147) (lf 129204227498147)) (lf 5570650179) (lf 17114554575)) (node (node (lf 101715094462613) (lf 3178813) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751783085) (lf 139654083887216) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035269) (lf 1071984270166769830)) (node (node (lf 12819112095) (lf 16107044869) (lf 12819112095) (lf 12819112095)) (lf 136901614297241) (lf 62128917192781) (lf 13429734148748914294828))) (node (node (node (lf 79791760605864921497911300) (lf 17249018073) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 117657945423896) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 1117015867454570648)) (node (node (lf 1946361877) (lf 3293453) (lf 1946361877) (lf 1946361877)) (node (lf 7315267629) (lf 126456722931776) (lf 7315267629) (lf 7315267629)) (lf 112713432342723) (lf 17248821469)) (node (node (lf 10404224882845128286226) (lf 3178833) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3959840787) (lf 120410416439491) (lf 62129454227529)) (node (node (lf 87045020344130017658339344) (lf 12214255623) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064487963) (lf 8855446076609906966672) (lf 69826572574799))) (node (node (node (lf 1417349) (lf 8188166204) (lf 1417349) (lf 1417349)) (node (lf 31339370061861) (lf 123156577386536) (lf 31339370061861) (lf 31339370061861)) (lf 292768064666468384) (lf 6510321755)) (node (node (lf 47832446984211) (lf 3277079) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719403) (lf 125358687682646) (lf 3288719403) (lf 3288719403)) (lf 56630687948871) (lf 59930430972003)) (node (node (lf 2214830107) (lf 1089543) (lf 2214830107) (lf 2214830107)) (lf 279253966913847318) (lf 13758980293) (lf 136904835915977)) (node (node (lf 8265006124671624741008) (lf 15435874311) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 4094124077) (lf 50583441129540) (lf 140203773485287)))) (node (node (node (node (lf 1335431) (lf 141303419363537) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 12885426193) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211759) (lf 5973401625)) (node (node (lf 1695879) (lf 141304358772929) (lf 1695879) (lf 1695879)) (node (lf 128104984289417) (lf 102266795671606) (lf 128104984289417) (lf 128104984289417)) (lf 7121298999747529801888) (lf 15101288663)) (node (node (lf 13745439023113) (lf 3309867) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450033) (lf 15705342052) (lf 1450033) (lf 1450033)) (lf 3837319128084159971396) (lf 56631493189671)) (node (node (lf 14832607389) (lf 14362001413) (lf 14832607389) (lf 14832607389)) (lf 66524816023577) (lf 16040730831) (lf 130857723322538))) (node (node (node (lf 73735) (lf 1007699) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 16107044881) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 66526426767385)) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 123157785346106) (lf 129205167055019) (lf 129205167055019)) (lf 13624729795) (lf 1008926177661403294)) (node (node (lf 88520954912905) (lf 3350935) (lf 88520954912905) (lf 88520954912905)) (lf 132504104607919) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 1302683) (lf 17046683653) (lf 1302683) (lf 1302683)) (lf 101716973658265) (lf 101553901350691461298487312) (lf 130307900350669))) (node (node (node (lf 7379454313395251101828) (lf 1153058409375531192) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875298467) (lf 126454038577176) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588751483038) (lf 1794139)) (node (node (lf 99516339626131) (lf 3244303) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 139650862661696) (lf 11879686315) (lf 11879686315)) (lf 8412634141899923931268) (lf 15101206689)) (node (node (lf 120407194837147) (lf 3309933) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 981897982156300482) (lf 57731139051561)) (node (node (lf 106113677910173) (lf 12885426183) (lf 106113677910173) (lf 106113677910173)) (lf 4501284809600976371738) (lf 680003) (lf 13503521126143398363182))) (node (node (node (lf 1679533) (lf 7248511036) (lf 1679533) (lf 1679533)) (node (lf 3837174991453258285064) (lf 131952670539816) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691421873) (lf 6241869901)) (node (node (lf 87421443301523) (lf 3277083) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468971) (lf 136353804124246) (lf 7449468971) (lf 7449468971)) (lf 118210990497987) (lf 59930430971973)) (node (node (lf 2214830101) (lf 1089553) (lf 2214830101) (lf 2214830101)) (lf 105015642742935) (lf 14832771277) (lf 132506789388489)) (node (node (lf 6644080675) (lf 16107044871) (lf 6644080675) (lf 6644080675)) (lf 11658630518499585654812) (lf 50583441014804) (lf 140203773485231)))) (node (node (node (node (lf 1597603) (lf 141303419347153) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 14362001425) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956063) (lf 66526426882121)) (node (node (lf 927837191354318982) (lf 141303419248833) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118005452542083208) (lf 119858981978166) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933327044768) (lf 15101255887)) (node (node (lf 18143619751945) (lf 3309873) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737416605737) (lf 15705358438) (lf 35737416605737) (lf 35737416605737)) (lf 114912455614661) (lf 468430992672604198)) (node (node (lf 2214846487) (lf 15033171973) (lf 2214846487) (lf 2214846487)) (lf 101717107974313) (lf 1695943) (lf 1941613))) (node (node (node (lf 1122439) (lf 679987) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 17046683665) (lf 56628540203047) (lf 56628540203047)) (lf 106115691372703) (lf 136903762043081)) (node (node (lf 5570224147) (lf 3211529) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064430763) (lf 131953878499386) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530236715075) (lf 1843297)) (node (node (lf 7969822190145161576596) (lf 3342661) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 132504104607913) (lf 1663051) (lf 57731273498665)) (node (node (lf 1318945) (lf 1105937) (lf 1318945) (lf 1318945)) (lf 136901614182553) (lf 123709085573321) (lf 1080994218402152652))) (node (node (node (lf 237573) (lf 8523833435) (lf 237573) (lf 237573)) (node (lf 8486322021408760414342) (lf 139648178307096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356260913) (lf 549489738181591066)) (node (node (lf 810733705035423876) (lf 3178773) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11879686309) (lf 125357748158536) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 141302345441489)) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (lf 1499191) (lf 7315497035) (lf 66527500509225)) (node (node (lf 123708011454623) (lf 14362001415) (lf 123708011454623) (lf 123708011454623)) (lf 104466222637226) (lf 5839151123) (lf 140203907735787))) (node (node (node (lf 647185) (lf 69827176546366) (lf 647185) (lf 647185)) (node (lf 101716168335525) (lf 12483723322) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744825) (lf 6241869853)) (node (node (lf 118208171548823) (lf 3293473) (lf 118208171548823) (lf 118208171548823)) (node (lf 4058562945784431853606) (lf 126458467762266) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 127008023060679) (lf 486445941139456036)) (node (node (lf 6241361941) (lf 11274616837) (lf 6241361941) (lf 6241361941)) (lf 101167352037526) (lf 15906611405) (lf 136905372803241)) (node (node (lf 3615787041520735256611) (lf 17046683655) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103916399665325) (lf 48384350765078) (lf 9372026984762365821102))))) (node (node (node (node (node (lf 548883) (lf 508967238281003088) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 11275477032) (lf 1351717) (lf 1351717)) (lf 851282596235411612) (lf 119311441649815)) (node (node (lf 647215) (lf 17114718399) (lf 647215) (lf 647215)) (node (lf 128104984289447) (lf 15033860192) (lf 128104984289447) (lf 128104984289447)) (lf 106115557105825) (lf 6510321693)) (node (node (lf 118209782210711) (lf 3162407) (lf 118209782210711) (lf 118209782210711)) (node (lf 11745452199) (lf 125359358771296) (lf 11745452199) (lf 11745452199)) (lf 7896134315035445444742) (lf 128108474179749)) (node (node (lf 12684861595) (lf 12214902838) (lf 12684861595) (lf 12684861595)) (lf 35737953558553) (lf 7449747535) (lf 9150634525732254580904))) (node (node (node (lf 303109) (lf 9445818464107210014928) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 15033573472) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705567) (lf 6510288921)) (node (node (lf 663569) (lf 1157561459784024256) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 131953610063926) (lf 102816082665643) (lf 102816082665643)) (lf 5570601027) (lf 14698602703)) (node (node (lf 3246879176145877762056) (lf 3178809) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 91882494582086001678942224) (lf 16644915320) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 114912455614601) (lf 131407143297191)) (node (node (lf 279240771163602966) (lf 15436128358) (lf 279240771163602966) (lf 279240771163602966)) (lf 136902151184567) (lf 62128917192783) (lf 7584194605))) (node (node (node (lf 40134926082057) (lf 16644866228) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707747) (lf 102264782405656) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309471) (lf 136904298930329)) (node (node (lf 1220629) (lf 3195149) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 119859653066816) (lf 7315234859) (lf 7315234859)) (lf 6778593349) (lf 53332220182560)) (node (node (lf 50031738724379) (lf 3162443) (lf 50031738724379) (lf 50031738724379)) (lf 3691405347) (lf 129206509478091) (lf 66527500754985)) (node (node (lf 53328528777241) (lf 11275395112) (lf 53328528777241) (lf 53328528777241)) (lf 1531963) (lf 132506252353741) (lf 69826572574823))) (node (node (node (lf 1417361) (lf 8255152189) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 109962437656616) (lf 22542605918217) (lf 22542605918217)) (lf 35738221944865) (lf 14698504347)) (node (node (lf 47830836387863) (lf 3162391) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906349229) (lf 139651399532616) (lf 15906349229) (lf 15906349229)) (lf 56630687899719) (lf 6913024067)) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913945638) (lf 7315497029) (lf 136905372803303)) (node (node (lf 7084274890716363292816) (lf 15033491552) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738222026797) (lf 5570600981) (lf 132507192058031)))) (node (node (node (node (lf 1335429) (lf 132507192107241) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 12215001142) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244527) (lf 6510288983)) (node (node (lf 1695889) (lf 141304358969537) (lf 1695889) (lf 1695889)) (node (lf 128104984289445) (lf 16107602032) (lf 128104984289445) (lf 128104984289445)) (lf 141300197695665) (lf 123709890977949)) (node (node (lf 7896026205551422750854) (lf 3326247) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040452263) (lf 136354475212896) (lf 16040452263) (lf 16040452263)) (lf 48933166964805) (lf 1892455)) (node (node (lf 14832378013) (lf 12885991488) (lf 14832378013) (lf 14832378013)) (lf 66524279136281) (lf 14027448523) (lf 130307900137643))) (node (node (node (lf 1351813) (lf 9445818464106941382832) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 15436226662) (lf 30239321546787) (lf 30239321546787)) (lf 96114251527134608856825886) (lf 66526963769417)) (node (node (lf 1712273) (lf 3219847) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 109963645616186) (lf 129205167038635) (lf 129205167038635)) (lf 3615931174303144902723) (lf 17114554527)) (node (node (lf 119307280507029) (lf 3277117) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849709) (lf 139654620758136) (lf 132503030849709) (lf 132503030849709)) (lf 128107668906181) (lf 127558852591782)) (node (node (lf 1319071) (lf 16107217008) (lf 1319071) (lf 1319071)) (lf 106115288703145) (lf 62128917192777) (lf 132507057873125))) (node (node (node (lf 110512261243017) (lf 17249018041) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875314855) (lf 119856968712216) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833775) (lf 1117012018962432152)) (node (node (lf 10182728842672787832836) (lf 3326221) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094009381) (lf 15705047104) (lf 4094009381) (lf 4094009381)) (lf 125907571876035) (lf 17248821465)) (node (node (lf 10404368998033204142098) (lf 3211601) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11289668611578869858322) (lf 129206509461699) (lf 62129454227497)) (node (node (lf 87046200935750735069642768) (lf 12214919222) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4501284810151336230954) (lf 8855446076609906933904) (lf 69826572574767))) (node (node (node (lf 1679493) (lf 8188035132) (lf 1679493) (lf 1679493)) (node (lf 26940786647049) (lf 125355600674856) (lf 26940786647049) (lf 26940786647049)) (lf 292768064398032928) (lf 53332555817037)) (node (node (lf 47832447049751) (lf 3162395) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719399) (lf 126458199326806) (lf 3288719399) (lf 3288719399)) (lf 98530627489893313900199942) (lf 59930162520133)) (node (node (lf 1946378261) (lf 1106053) (lf 1946378261) (lf 1946378261)) (lf 279253416822489110) (lf 14832738507) (lf 136904835915945)) (node (node (lf 1335331) (lf 15436144742) (lf 1335331) (lf 1335331)) (lf 4094124061) (lf 50583441129492) (lf 131407411994831)))) (node (node (node (node (lf 1597575) (lf 141303419347177) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 12886089792) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211743) (lf 53332287348809)) (node (node (lf 1433759) (lf 141303956250849) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 105565330604086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545776) (lf 15101288655)) (node (node (lf 31337759301653) (lf 3178801) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737416622121) (lf 131956697071716) (lf 35737416622121) (lf 35737416622121)) (lf 3837319124235667931144) (lf 61029808136231)) (node (node (lf 8117414157133615939732) (lf 14362386518) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279021593) (lf 13893198023) (lf 1071986469458493610))) (node (node (node (lf 188423) (lf 1007667) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 16107315312) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405471) (lf 123709622509769)) (node (node (lf 3422724115) (lf 3326211) (lf 3422724115) (lf 3422724115)) (node (lf 129205167022243) (lf 125356808634426) (lf 129205167022243) (lf 129205167022243)) (lf 111063963566275) (lf 1144037465285836958)) (node (node (lf 119307817394325) (lf 3178821) (lf 119307817394325) (lf 119307817394325)) (lf 106114751766697) (lf 8560262138234951729288) (lf 62129454243941)) (node (node (lf 12819095703) (lf 17046741118) (lf 12819095703) (lf 12819095703)) (lf 136901614280857) (lf 101553901350691461164236816) (lf 130307900350637))) (node (node (node (lf 237585) (lf 1040507) (lf 237585) (lf 237585)) (node (lf 127005875364007) (lf 15704719384) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588483047582) (lf 51133398278171)) (node (node (lf 99516339658901) (lf 3260687) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234469) (lf 117661166649416) (lf 11611234469) (lf 11611234469)) (lf 1026930679425286276) (lf 17248821409)) (node (node (lf 102814874558611) (lf 3342701) (lf 102814874558611) (lf 102814874558611)) (lf 12685058213) (lf 1053955576194228418) (lf 66528037642313)) (node (node (lf 123705863954589) (lf 12886007872) (lf 123705863954589) (lf 123705863954589)) (lf 105016045559979) (lf 679955) (lf 13503584177088541343790))) (node (node (node (lf 918828892453732484) (lf 2089087) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174995301750325256) (lf 136350717116456) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691421857) (lf 761947)) (node (node (lf 100615582834835) (lf 3178785) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243495) (lf 139652339056726) (lf 4228243495) (lf 4228243495)) (lf 127007083520195) (lf 59930430971941)) (node (node (lf 4093911069) (lf 1187973) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 15906513101) (lf 132506789388457)) (node (node (lf 2886000675) (lf 16107233392) (lf 2886000675) (lf 2886000675)) (lf 106115557187765) (lf 1761367) (lf 140203773452495)))) (node (node (node (node (lf 873787397950718084) (lf 141303419347121) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 14362484822) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148527) (lf 48934106505241)) (node (node (lf 1187857) (lf 1157564758855909600) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123400) (lf 123157516910646) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602263833815416992) (lf 17114603735)) (node (node (lf 48930482233365) (lf 3162419) (lf 48930482233365) (lf 48930482233365)) (node (lf 62125695672361) (lf 131956831289446) (lf 62125695672361) (lf 62125695672361)) (lf 119310502125765) (lf 495453140528185382)) (node (node (lf 4228128799) (lf 15033475168) (lf 4228128799) (lf 4228128799)) (lf 101717107974297) (lf 16040714439) (lf 7584194661))) (node (node (node (lf 1237127) (lf 67076786634802) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 17046839422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117047) (lf 119311441666201)) (node (node (lf 10134659219) (lf 3227913) (lf 10134659219) (lf 10134659219)) (node (lf 1053944578930204834) (lf 136351925076026) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5167947843) (lf 53332555735073)) (node (node (lf 7969822186296669536392) (lf 3162439) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7084346957107568115856) (lf 50033081278531) (lf 66528037642343)) (node (node (lf 35736342749209) (lf 1187975) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405433594024) (lf 132505178595529) (lf 1080994218402152620))) (node (node (node (lf 368669) (lf 8523833403) (lf 368669) (lf 368669)) (node (lf 8486322024707362447494) (lf 12080971816) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356260897) (lf 4501419935184131276826)) (node (node (lf 1237015) (lf 3195157) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 126457259802696) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 9445746396616225063072)) (node (node (lf 120407194820755) (lf 3309935) (lf 120407194820755) (lf 120407194820755)) (lf 34638441930775) (lf 5436448837) (lf 132506789404901)) (node (node (lf 106113677893785) (lf 14362402902) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637210) (lf 6107586627) (lf 132507192090831))) (node (node (node (lf 253959) (lf 8523825214) (lf 253959) (lf 253959)) (node (lf 92919941079177) (lf 12886376512) (lf 92919941079177) (lf 92919941079177)) (lf 106115691323553) (lf 6510321741)) (node (node (lf 118209782161559) (lf 3178789) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702699) (lf 15705260122) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 468429893160960036)) (node (node (lf 6241624093) (lf 11275378728) (lf 6241624093) (lf 6241624093)) (lf 855785096552431766) (lf 8707854109071898132676) (lf 132506789159081)) (node (node (lf 11208532131) (lf 17046757502) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 396364601467912214) (lf 9372026984762097385646))))) (node (node (node (node (node (lf 548899) (lf 508967238281003056) (lf 548899) (lf 548899)) (node (lf 24741763391523) (lf 1474577) (lf 24741763391523) (lf 24741763391523)) (lf 864795044384964764) (lf 14430036119)) (node (node (lf 9961593105864873607174) (lf 140754603065534) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160359) (lf 15302295652) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728433) (lf 761933)) (node (node (lf 6715326495144419672198) (lf 3211559) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226795) (lf 126458870415456) (lf 12819226795) (lf 12819226795)) (lf 8486466157489704943750) (lf 130307497435301)) (node (node (lf 14832345243) (lf 12482723845) (lf 14832345243) (lf 14832345243)) (lf 66524816023607) (lf 5302214727) (lf 9150666052578913616040))) (node (node (node (lf 565253) (lf 9445818464107210014896) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 15301640209) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216672815) (lf 8120901705)) (node (node (lf 1187977) (lf 3162371) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 136351656640566) (lf 129204361732267) (lf 129204361732267)) (lf 6644342851) (lf 17114554583)) (node (node (lf 88520954929301) (lf 3211577) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494649641645491191824) (lf 17047568510) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128106595147913) (lf 130857454854342)) (node (node (lf 10805829787) (lf 1916933) (lf 10805829787) (lf 10805829787)) (lf 101717107875993) (lf 53331750395977) (lf 7315693645))) (node (node (node (lf 79790579942186610048679940) (lf 2039929) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 105563317338136) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866551) (lf 136903761928345)) (node (node (lf 1677893651) (lf 3244301) (lf 1677893651) (lf 1677893651)) (node (lf 3288703013) (lf 123158187999296) (lf 3288703013) (lf 3288703013)) (lf 6778626117) (lf 436899747296051232)) (node (node (lf 50031738740763) (lf 3195211) (lf 50031738740763) (lf 50031738740763)) (lf 3691405331) (lf 129206375243971) (lf 57731273269289)) (node (node (lf 53330676293661) (lf 1474567) (lf 53330676293661) (lf 53330676293661)) (lf 34638710399027) (lf 132506252353737) (lf 62129856897103))) (node (node (node (lf 1679505) (lf 7315628093) (lf 1679505) (lf 1679505)) (node (lf 26940786663433) (lf 117659019165736) (lf 26940786663433) (lf 26940786663433)) (lf 292768064666533936) (lf 120960977551514)) (node (node (lf 47832447000599) (lf 3211543) (lf 47832447000599) (lf 47832447000599)) (node (lf 8707709976289488486564) (lf 119861129461846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151012419) (lf 6913024035)) (node (node (lf 981886983952629915) (lf 57349) (lf 981886983952629915) (lf 981886983952629915)) (lf 279253966913945622) (lf 7315628109) (lf 132506789404873)) (node (node (lf 8264866511433774596240) (lf 15301640199) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738222026781) (lf 6241853509) (lf 140203907735759)))) (node (node (node (node (lf 1597573) (lf 141303419363561) (lf 1597573) (lf 1597573)) (node (lf 10773096719422698307588) (lf 12482723857) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 35738356244511) (lf 5973401673)) (node (node (lf 1302663) (lf 141304358904033) (lf 1302663) (lf 1302663)) (node (lf 128104447385737) (lf 16644472952) (lf 128104447385737) (lf 128104447385737)) (lf 141300197695649) (lf 121510666272924)) (node (node (lf 1253401) (lf 3162411) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 139653010145376) (lf 16040583343) (lf 16040583343)) (lf 44535120453641) (lf 61029942616135)) (node (node (lf 12684861589) (lf 13422362629) (lf 12684861589) (lf 12684861589)) (lf 35737953443865) (lf 14027448519) (lf 131407411765419))) (node (node (node (lf 1613957) (lf 9445818463007429755056) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 1916945) (lf 56627600613411) (lf 56627600613411)) (lf 96114251522628260181950494) (lf 53332287234073)) (node (node (lf 1204243) (lf 3227907) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 117660227125306) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 17114521807)) (node (node (lf 88520954929289) (lf 3277119) (lf 88520954929289) (lf 88520954929289)) (lf 106114751783081) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 10671579287) (lf 16643981317) (lf 10671579287) (lf 10671579287)) (lf 106115288703129) (lf 101553310987325458780586000) (lf 132507057873101))) (node (node (node (lf 6198790635083801870468) (lf 16712016057) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360931) (lf 123155503644696) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833759) (lf 9150593986187843141784)) (node (node (lf 86321931657363) (lf 3162383) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 131954281152576) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 15101272225)) (node (node (lf 10404369013426366930962) (lf 3342673) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12685090997) (lf 129207314800843) (lf 66527500738633)) (node (node (lf 87046201075363972919820304) (lf 12482723847) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4501284810151336230938) (lf 712787) (lf 69826438291535))) (node (node (node (lf 1417373) (lf 67077457805372) (lf 1417373) (lf 1417373)) (node (lf 2066251531580122365960) (lf 126455112319016) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292766964886405152) (lf 6510321755)) (node (node (lf 84022336846697872777953286) (lf 3195163) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228259887) (lf 15705227350) (lf 4228259887) (lf 4228259887)) (lf 98531217785703672605851654) (lf 59930162520101)) (node (node (lf 4093878299) (lf 139269) (lf 4093878299) (lf 4093878299)) (lf 105015777091751) (lf 15906480331) (lf 128108608430249)) (node (node (lf 2617548835) (lf 1916935) (lf 2617548835) (lf 2617548835)) (lf 4362575917) (lf 48384015106068) (lf 131407411994799)))) (node (node (node (node (lf 1335443) (lf 132507057856721) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 13422362641) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956087) (lf 66526963769431)) (node (node (lf 1695903) (lf 141303956250817) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 109963377180726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545760) (lf 17114603739)) (node (node (lf 18143619768329) (lf 3211569) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695688745) (lf 136354743648356) (lf 62125695688745) (lf 62125695688745)) (lf 3837319128084159971336) (lf 495453140528414790)) (node (node (lf 1302559) (lf 14630469637) (lf 1302559) (lf 1302559)) (lf 11511056563710617518104) (lf 1695947) (lf 129758144315562))) (node (node (node (lf 319495) (lf 811091) (lf 319495) (lf 319495)) (node (lf 56628003266595) (lf 16643981329) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117051) (lf 136904298930391)) (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 126456320278586) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 1144037465017401502)) (node (node (lf 6789122479188201341064) (lf 3195205) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030833321) (lf 8560262142083443769480) (lf 66527500755045)) (node (node (lf 1302679) (lf 139271) (lf 1302679) (lf 1302679)) (lf 106115288604825) (lf 114912858317001) (lf 132507057823949))) (node (node (node (lf 368657) (lf 1007707) (lf 368657) (lf 368657)) (node (lf 6715398561535624495238) (lf 131951596797976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371806279240076607646) (lf 549489738181656650)) (node (node (lf 702645114753925252) (lf 3293455) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12684992683) (lf 119860189937736) (lf 12684992683) (lf 12684992683)) (lf 1026932878448541828) (lf 141302345474257)) (node (node (lf 120407060603027) (lf 3162479) (lf 120407060603027) (lf 120407060603027)) (lf 12148056213) (lf 1053962173398221003) (lf 66528037642281)) (node (node (lf 106113677910169) (lf 13422362631) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 6107619411) (lf 13503584176538181550126))) (node (node (node (lf 253969) (lf 69827243663423) (lf 253969) (lf 253969)) (node (lf 3837174995301750308872) (lf 139649252048936) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744829) (lf 6241869853)) (node (node (lf 118207768879251) (lf 3211553) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468967) (lf 123159932829786) (lf 7449468967) (lf 7449468967)) (lf 118211393167559) (lf 59930162274341)) (node (node (lf 6241394717) (lf 10200743941) (lf 6241394717) (lf 6241394717)) (lf 104465954168998) (lf 14832738501) (lf 128108474212521)) (node (node (lf 3422871587) (lf 16643981319) (lf 3422871587) (lf 3422871587)) (lf 106115557187757) (lf 47834326425623) (lf 140203773452463)))) (node (node (node (node (lf 1089541) (lf 141303419314385) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 14630469649) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148511) (lf 66526426882073)) (node (node (lf 139273) (lf 1157564758855909568) (lf 139273) (lf 139273)) (node (lf 8560118009301034107016) (lf 125356540198966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1597507) (lf 15101255839)) (node (node (lf 3246879176145877778452) (lf 3227955) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 62126769446957) (lf 136354877866086) (lf 62126769446957) (lf 62126769446957)) (lf 128106595147973) (lf 131407277777095)) (node (node (lf 2080595991) (lf 15301640197) (lf 2080595991) (lf 2080595991)) (lf 136901614297269) (lf 1958095) (lf 62129722662989))) (node (node (node (lf 1368199) (lf 2040037) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117039) (lf 136903762043033)) (node (node (lf 10403094675) (lf 3293449) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064422562) (lf 139650460008506) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6778560579) (lf 53332488683600)) (node (node (lf 7969822190145161576584) (lf 3211591) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8855234388183685070992) (lf 1486230763086635074) (lf 62129454243913)) (node (node (lf 53328528793625) (lf 10200743943) (lf 53328528793625) (lf 53328528793625)) (lf 9150418326558640242840) (lf 132506252353743) (lf 1067481769849749676))) (node (node (node (lf 630829) (lf 8255135803) (lf 630829) (lf 630829)) (node (lf 8486322024707295297670) (lf 100066832859176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356162593) (lf 549489187821797402)) (node (node (lf 30238247673875) (lf 3227925) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906250925) (lf 15705112648) (lf 15906250925) (lf 15906250925)) (lf 56629748359235) (lf 6913040483)) (node (node (lf 120409073901723) (lf 3342703) (lf 120409073901723) (lf 120409073901723)) (lf 34638307680279) (lf 6241787981) (lf 136904835916005)) (node (node (lf 123705863938201) (lf 14630469639) (lf 123705863938201) (lf 123705863938201)) (lf 103366643761306) (lf 6107586579) (lf 132507192090799))) (node (node (node (lf 647175) (lf 8523726910) (lf 647175) (lf 647175)) (node (lf 128104447402149) (lf 13423247432) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744817) (lf 794717)) (node (node (lf 100615985488019) (lf 3195173) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702695) (lf 131956025983066) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 486445941139210276)) (node (node (lf 3394471143134332141588) (lf 1474565) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 104465886920854) (lf 1695823) (lf 136904835670185)) (node (node (lf 11476967587) (lf 10200743953) (lf 11476967587) (lf 11476967587)) (lf 106115557138605) (lf 48384350666774) (lf 9372022478413690945710))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 508967238012370992) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 1474705) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 118761685827734)) (node (node (lf 1302673) (lf 141304358969585) (lf 1302673) (lf 1302673)) (node (lf 128104447402121) (lf 15436513382) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728417) (lf 761885)) (node (node (lf 7895918115861830975622) (lf 3227943) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452267) (lf 15705309280) (lf 16040452267) (lf 16040452267)) (lf 1646665) (lf 15369543845)) (node (node (lf 10805813397) (lf 12483338298) (lf 10805813397) (lf 10805813397)) (lf 31339772715033) (lf 7449731147) (lf 131407546245323))) (node (node (node (lf 1122437) (lf 8892402629997261095088) (lf 1122437) (lf 1122437)) (node (lf 8412526040113757855876) (lf 15302008932) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216672799) (lf 5973286937)) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 139650191573046) (lf 102815948431523) (lf 102815948431523)) (lf 5033746499) (lf 14698602655)) (node (node (lf 84122774184073) (lf 3309881) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494649641645356941328) (lf 136355548954736) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 119311039013061) (lf 130857454854310)) (node (node (lf 10805829783) (lf 1917061) (lf 10805829783) (lf 10805829783)) (lf 136901614297257) (lf 62127843418185) (lf 7315693613))) (node (node (node (lf 79791760533807327459983364) (lf 17249018089) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 109961363914776) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866543) (lf 1117015867454570696)) (node (node (lf 1946329107) (lf 3260685) (lf 1946329107) (lf 1946329107)) (node (lf 4094042157) (lf 125357211287616) (lf 4094042157) (lf 4094042157)) (lf 97926681079912863791333380) (lf 15101305049)) (node (node (lf 50031738707987) (lf 3342667) (lf 50031738707987) (lf 50031738707987)) (lf 3959840803) (lf 129207314784459) (lf 66528037642341)) (node (node (lf 53330676293657) (lf 1474695) (lf 53330676293657) (lf 53330676293657)) (lf 34638710399003) (lf 8265082710607389065360) (lf 62129856897071))) (node (node (node (lf 1286277) (lf 8188166236) (lf 1286277) (lf 1286277)) (node (lf 57727649128487) (lf 119858042454056) (lf 57727649128487) (lf 57727649128487)) (lf 292768064666533920) (lf 1810525)) (node (node (lf 30238650327059) (lf 3227927) (lf 30238650327059) (lf 30238650327059)) (node (lf 1433647) (lf 123159664394326) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 1876069)) (node (node (lf 1286173) (lf 1105925) (lf 1286173) (lf 1286173)) (lf 252231819058266134) (lf 14027432139) (lf 132506789404841)) (node (node (lf 8265006124671624773776) (lf 15301927012) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4362575931) (lf 6241689621) (lf 140203907735727)))) (node (node (node (node (lf 1204359) (lf 132507192074417) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 12483436602) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 69823350956091) (lf 8120901719)) (node (node (lf 1433735) (lf 141304358904001) (lf 1433735) (lf 1433735)) (node (lf 128105521225897) (lf 17047126142) (lf 128105521225897) (lf 128105521225897)) (lf 141300197630113) (lf 123160135041180)) (node (node (lf 18143619768341) (lf 3260715) (lf 18143619768341) (lf 18143619768341)) (node (lf 8781505959783715651750) (lf 126459138850916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48933703852041) (lf 61029808365639)) (node (node (lf 14832345237) (lf 13422862408) (lf 14832345237) (lf 14832345237)) (lf 66524816023593) (lf 1712335) (lf 130857723322570))) (node (node (node (lf 1105927) (lf 1007715) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 1917073) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405495) (lf 66526963769369)) (node (node (lf 1543675923) (lf 3260675) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 119859250413626) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 17114521759)) (node (node (lf 119307817394327) (lf 3309887) (lf 119307817394327) (lf 119307817394327)) (lf 132503030849705) (lf 7969930299079227113608) (lf 130857387475110)) (node (node (lf 12819095707) (lf 16644087928) (lf 12819095707) (lf 12819095707)) (lf 136902151184565) (lf 101553901283135817486237712) (lf 132507057873069))) (node (node (node (lf 7379382255801213173892) (lf 141303956185273) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338427555) (lf 125354526933016) (lf 127005338427555) (lf 127005338427555)) (lf 7084410014100092207262) (lf 1117015867454455960)) (node (node (lf 99516071190675) (lf 3211535) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 136352327729216) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 17248821457)) (node (node (lf 102815008792731) (lf 3318163) (lf 102815008792731) (lf 102815008792731)) (lf 12416622757) (lf 129207314768067) (lf 66527500738601)) (node (node (lf 88521357631641) (lf 12483354682) (lf 88521357631641) (lf 88521357631641)) (lf 4501275802401721630746) (lf 745555) (lf 69826438291503))) (node (node (node (lf 1679517) (lf 67077457805372) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750325284) (lf 15704850472) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691421881) (lf 53332555816989)) (node (node (lf 84023517438318590189256710) (lf 3244315) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449485359) (lf 131955757547606) (lf 7449485359) (lf 7449485359)) (lf 113812943986883) (lf 55531981545509)) (node (node (lf 6241361947) (lf 1187845) (lf 6241361947) (lf 6241361947)) (lf 101717107859607) (lf 14027432133) (lf 136905372803301)) (node (node (lf 3422855203) (lf 1917063) (lf 3422855203) (lf 3422855203)) (lf 4362575901) (lf 50583038361620) (lf 140203773485263)))) (node (node (node (node (lf 1597587) (lf 132507057856689) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 13422960712) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956079) (lf 53332287348761)) (node (node (lf 1695919) (lf 141303956119745) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 117659958689846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595480224) (lf 15101288607)) (node (node (lf 48930482233367) (lf 3244337) (lf 48930482233367) (lf 48930482233367)) (node (lf 62126769446959) (lf 139653278580836) (lf 62126769446959) (lf 62126769446959)) (lf 3837319128084159954952) (lf 495453140528414758)) (node (node (lf 2214846491) (lf 14630821978) (lf 2214846491) (lf 2214846491)) (lf 106115288719541) (lf 16040714443) (lf 130857655943338))) (node (node (node (lf 581639) (lf 811059) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 16644186232) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372719) (lf 123709622509721)) (node (node (lf 3422740499) (lf 3178761) (lf 3422740499) (lf 3422740499)) (node (lf 1053937981860438178) (lf 15704997946) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4899512387) (lf 1144034166482518174)) (node (node (lf 7969714099905612644488) (lf 3227973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132504104607917) (lf 8560262142083443753096) (lf 57731273498697)) (node (node (lf 1564831) (lf 1187847) (lf 1564831) (lf 1564831)) (lf 136902151184537) (lf 132505178595533) (lf 132507057823917))) (node (node (node (lf 630801) (lf 1007675) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 136349643374616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1581121) (lf 549489738181656602)) (node (node (lf 810733704834072708) (lf 3326223) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15906218155) (lf 123158724870216) (lf 15906218155) (lf 15906218155)) (lf 1026932878649892996) (lf 123709890896033)) (node (node (lf 120409073885339) (lf 3211631) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 1679437) (lf 62129453998121)) (node (node (lf 123705863954585) (lf 13422878792) (lf 123705863954585) (lf 123705863954585)) (lf 105015911211163) (lf 5839151171) (lf 132507192090855))) (node (node (node (lf 385041) (lf 8523825262) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 12215287862) (lf 97318121824421) (lf 97318121824421)) (lf 106115691389105) (lf 6241869901)) (node (node (lf 100615985504407) (lf 3277089) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449600047) (lf 125358956118106) (lf 7449600047) (lf 7449600047)) (lf 127007486189767) (lf 486445941139456068)) (node (node (lf 4093878293) (lf 10201636888) (lf 4093878293) (lf 4093878293)) (lf 104465954168982) (lf 15906480325) (lf 136905372803273)) (node (node (lf 6644097059) (lf 16644104312) (lf 6644097059) (lf 6644097059)) (lf 106115557187741) (lf 48384350765126) (lf 8855513644349823500462)))) (node (node (node (node (lf 73733) (lf 141303419314353) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 14630920282) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705591) (lf 6510288969)) (node (node (lf 270353) (lf 1157564758855778496) (lf 270353) (lf 270353)) (node (lf 1400875) (lf 126456051843126) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 17114603727)) (node (node (lf 3246879172297385738248) (lf 3277107) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 62126769446953) (lf 139653412798566) (lf 62126769446953) (lf 62126769446953)) (lf 119311039013063) (lf 131407277777063)) (node (node (lf 4228112411) (lf 15301910628) (lf 4228112411) (lf 4228112411)) (lf 106115288719529) (lf 1712209) (lf 62129722662957))) (node (node (node (lf 1630343) (lf 2039989) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 12080840728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200686117023) (lf 136904298930377)) (node (node (lf 10403111059) (lf 3326217) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 109964048269376) (lf 1417261) (lf 1417261)) (lf 5167980613) (lf 53332488683552)) (node (node (lf 7969822190145161560200) (lf 3227975) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8855301943827497320592) (lf 1486237360290627659) (lf 62129454243881)) (node (node (lf 53330676293663) (lf 10201653272) (lf 53330676293663) (lf 53330676293663)) (lf 9150449853405433495704) (lf 123709085556937) (lf 1080994217999302828))) (node (node (node (lf 9887797121271134814212) (lf 8255283293) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 35738222010417) (lf 14832853195)) (node (node (lf 47830433718291) (lf 3277077) (lf 47830433718291) (lf 47830433718291)) (node (lf 12684992677) (lf 131954818023496) (lf 12684992677) (lf 12684992677)) (lf 47834058006599) (lf 6778806339)) (node (node (lf 120409073868947) (lf 3252619) (lf 120409073868947) (lf 120409073868947)) (lf 30239992635415) (lf 7315529805) (lf 128108608659657)) (node (node (lf 123708011454621) (lf 14630838362) (lf 123708011454621) (lf 123708011454621)) (lf 104466155389082) (lf 6241804357) (lf 140203907735783))) (node (node (node (lf 385055) (lf 17249067247) (lf 385055) (lf 385055)) (node (lf 101716705222823) (lf 14362771542) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744801) (lf 6510321693)) (node (node (lf 118208171532435) (lf 3227941) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819243183) (lf 136354072559706) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 15906709733)) (node (node (lf 10805813403) (lf 1474693) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 5436465227) (lf 9150666052579048063176)) (node (node (lf 11476983971) (lf 10201735192) (lf 11476983971) (lf 11476983971)) (lf 106115557138589) (lf 14564384967) (lf 1974385))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3132650c4d90a61327e2e685ea98df02a4052837f071631ba64ec2510e5d326e128872a9933173464bc67d0bd532561a08364992716ac4044c91815202941d3829c991f02a4052824b052532361cb849a9917130437b4c898bae2292643c349107532161198718990717442e98b58990326dc4b7809b018a03245ac48a992c622a263fc1c5119f233c0424c7d81ca17ea63dc0ab0152019403187df0f7a209a63cc2290e2d31de2fc8a1a98eb1db439248c19182017a639c6a5143531c621a849698df0a6c1258a0a98db10ec635c24b188d31a63b683931405319e3a68c5698cb101c1ec48a7896a14c2452c8a71149318e20383e1092d31865138c5f9082281a62ec4e30bed316e1658b5898b310ec24c4c5789861bda62ac0850fa223544a7895a928725844a14c53895e15a426a4c5190a621aa602c5c31809313e1cf8c4d84960a6a625c24f0e5531263f1824f0e4d311e1cf8374984314046104c458aea1352621c7e310553106031806501561ef44164c3f8086048a61ec7e50b7620aa61dc3b503c204f261cc4f70e4930de3b28726986b216443d4c338672124a618c991185f305c5ce4c2d90b2235a615c82d0602208a614c213184f090414c4c2589ea181a611c24306f130863f08724983b1f0443b4c1b84521cba60bc60f179930461288378981313643974be9883e21ea5f1c2ef08d525b65f4896d179a26424b6cbe312d92fa65ce802500421884307899913221a444ca85cf0ce617ba5e7c2290e4d2ee61148378976b1f0c43b492d810a10a4469895912592e3e271871480b3305c02c8c091769016602c8981171e262406d897d177e10ec5ec89b0971f2e3c4d6839113223024010801f1822048a02ccc0900b226c44c88bc90d362662136c3ab17a101664be805904d92ede1d58bb684db007c0108b8f135a0e2c6048bb91312048c0dc887b0046007c2038361083e26141f98497092a0c441d5826c97730e2c4c88021003e048c0e3899911ae1a6c4d840599322306c4c48c0900b226c4448896d9792266202cc97d003e00845c789ad07163024091898901c201644b68bb91332073444c88f31352229c466887712da25945f44bb990e6007c0108b8f135a0e2c60481230372008c35c889b10f621dc2038361083e1f044c283f3183e25e45dc8271183a2f3a60fc3ab0672124260ec023003e2ee413889a10eb213e44c64c1b971e302460d48d7882a21ea45ac085116a235a60dc01f004226b41c58123132230460e38c10983316ac3614c1798122f3260ac5d50cad304e2178494979300940108bc898232f8c4cc4c0f82be0f7a604cb8f18111ed63da8072981b1eac4134c0b8f9a21da604c6291359301e27c8606980b1ed44164c0388762efa600c6dd10752ffe3e18bfd8dba1c525fdc6dd0e312fe6217837697ef092c3934bf5888a0f6a5f9c4f90e492fc63e7887897df092c5d94bed84520df25f5c30901312fa63e487cb01092f9e3618be58b0621da5f1cb910d2226525f0c3e107b52f7e1a0836291d725844754bdd836e114a476c96311d92f6e3cd873317112f66203887a97af17dc5eac58910ed2f4e3e4887697a30ce424c4bcf8e621c944d0426d84da25e25e6c025004217342f64bcb87ce21aa5e4c67d0be12f1e1cf837a978b1f7c4424bc384960de25e0c43516a52efe1cb8376977b0e7c5ddc43b06f52ee63a18023003e09c25dbc33909350dce1cc8372976b20c401280210bd92ece1cc8378976326745d489a0975f0eac10f829497531b745d44bad8f3626725d5c8350bd92ea601280230df522c6458814a974f19b44354ba589c21c52486c8a7121a0a825d1c40706f9241e4af890697431f7c3964b9f8cd21af25cecb8f13592e6e27c872a9733008c00f8274972f234449fc95f127d2e562ea8b9389d217da5c8c0250042173c2f64b8f907e25f2487c025003e2e3a458c8f11162243c1504b8f8a26160428b4b8d8dc6175c41d4b8b89861bea5c4c6dd0df12e0e2cd8b82970f0acc3cb4b858fae1e5a5c1c30d01312d7e5af8b06970315b43324b7f84661c5a5bec0eb01d22d2a5bdc0c30bd52de60a783da96ef06dc1ed4b75897a1bda5b9c0e506c92dbe30685e896cb08cc1b14b638af21e3a5afcb5f05622d8c51189e316ca1aac354809896cf1f644424b5f93c6288c4298b0d16de2d7c3cb8b6710aa2bd42a6809916e3111c1ef4b6f90a62c345b3844907bd2d9e51189e313362d9c0c18b6302ba2da45af8b6496d31e443cb82e30ada01ca5b3ca2313c62d8c0ae83d916ce1e5c2a6809910a62da25b6c63b0c0d2dae184820096d3111c5864b67835e288c4f1830d01321fbc5b2c85316192d8e42a8af496c3080c1004b5f8fe21fbc04c48c380be072c461896311e9233e4678b5d80be22ae45588c2914b22940034b5b8a9e1e525acc00700be22944b088c096af1d1c37c4b55919a25844a44b5387e60f6a5a8c41f10f12d3e2618ad6969b15242594b4b846e08e45a4c007010a22a44b188ce968f233c0424b45895e1e3a5a1c0fb0c0d2d0627c8b3f84961caa59eca870e762a2a59dca9316730e3c52e4b37966e2b9c3158ad2966f185430c8ad6966b2a5430c8a96966729dc1c28a7a96632cc458a8b1d0e662c9a598cb31161e1cec5894b318e6a1d1c58d4b2d965a2cbe310860f15cd2cb6578860b1615) (q (ReplayFast.packedGroup 6 0x18646c04c578e6e315a5bec03316f92d2e01a8b4a9a731cf469c4d6d8dba35b2620c0a9188136ee42d8be887730ee46dd4d898e663622702c3a11ad503be01980ee864b0284192432381420c8a193c0a1064d072604f81c8839b027c0e641cb813e072a5a8c85b16a10c860508320841f008c107420d80460832076c03301d908f601a823c847700d411d423f806a08fa275c03709d513b601b84ec898f009426345ad814616b2023c01f008d011600f80448b63028c2d845af814616ba2d9c0a30b65012600f8048819700840654db785a636da6b2c0ab1ac933be31e8cee981b1d6c6064ca38ed6328a622c02d1889172e05585ca8a0b00fc2824503807e140a269c02d09a5014601c80508b8f02ac2e345c98156172206ac02901a9035e01480d6867b02a419e433b81520cea0f1c0a703c507a605381e8809b00e4026404f8072013a0f2c0a703c92e0e01f8b82820b00ec08241078076041a084c03b0211096e01e825a84ab00f412a410b8076042a06cc02901b10cfe054833e844f00ac11341e7814e079a12cc03d04b1097601e825c84af00f412b44d5805a1352268c02d09a1135e01684d6844b00ac11242238056088a110c02b0441069605381a49b7300a46dc4d558ad23552629c02d18a5380e30e8cb09c0320dc1a1820d0df137fe0c8868f1bfb01c42024dfb809604f26fcc54d0f2937de2da852e9beb16343924df38a021cba6f8c1db093537be2a687eb0f1d37b602585349bd7101c6f34de98f86379e42988789bcb012c09f4de38f1619926f0c15d07b5377e0bf84949bbb132c2594ddb83620f6a6ecc7ad0f5e01ca6ebc2ab07b1233646680849bab150c3c74d9189c636426e9c71306c5374617b82f506c5373e41c83669193017c4a788c89b9b17542fb4dcb906a1bda6e4c8250ae620aa6e3c79b100537164298868915322a400348ab8642017c4558914926f257c49b4dc385da0bac1b14dc187c20f626dfc839196124d64b189349b7b0d9c41c85fa9b771df432288509b7302f40c080d69b6f07f41124db5809604d26d9c583101136c60ff83d89b2f21546cb4daf8da612426d6c6390c0d36ae11b86e50e2d36a63be863910a1369e2d78b5596aa02126d2c2b307b1368e1f988429b4315cc2974d9d89b236720d2c1a502fe07926c8cd910e29367e25a8d9d8b3e14ba6cdc3e110d136663cd88049b2f19b44334d958a9612ca6c9c4d90965364641a85fa9b1f22642e2882a9a07340c43b4d8d81b60dea6c5c3df07b2060c5b447bb87e612423dbc7990f211ed63db87b48f731ee403887ba9277258449d4d898dba1f0c38b4d8784960dd26c2c74b1959360e2078a929b03138c2fe4d7f81ca17f26bec68310d635ee0b986be9af3109c43d4d7781ca186c2fd4d758cd2339a6b9c5810bed35c60db84509adf182c6534d6d8e6a1c626b5c4391ad303dc1bb4d67956e0f9c5654d658ae6171a62bc6dd18ad358e1a0840906c5142e2e7883a8a13142c28486bc9ac3130c56a4beb807a2faa6afc7e7088e22126aec32f0fce20aa6adc61f0b9e32aa6acc9f70131355e36e8b18919b25844664d55895e154a6a9c7df146535463b28d1092ab25844aa4d4f810a03b4469895911d13536222837c9a97214c43b4d49863e2022683c0ab014a13642718d06981b02ac05487d71819351e41e8a269a8b20bc4334d43997e28da6a0c0ab01521e6451787d7105134fe4ff80fb141534f626185109a77214c4334d398dba1e6c62b4d378f321f043c84d3599e63182699c3b1140d34c61da84909a5f02fc1ed4d2d880e11aa695c1c70d8934a642c887697ff1ccc5ff4cd78c26335a688c0ab01521e6468888269a4f224c6798a329a4b010c1384d238f821e3a669c407081e334a690c5d518b9347e31285e89a3b103c43c4d1b8ee220b268cc3610e35345e1b28b7d06c5234646880849a2b138c2fd4d1381b604d2688c7d7145d343e3b98a029a1b129c29e4d0b8f8220a2684c7e9145d31be1c98c6f1405341e2978a169a0b1e6c37b4d03906217e2680c857179533fe418886a99fb1114442486d90ae21b267dc79919ee20a267cc7650ee228ac36e8a2699ef1f645174cf58ff61e3a679c79b10cd33c61f38a0e99df029c05280fb075204f2676c40706c533ae2d5862b0d79329626c8ca499d3116c35f4ce78c5e32f2672c4b50a5d338e3b1882a99c31e6437b4b97972e021266fc0ab014a13e43b486390a6933763118cbc99b71b745bf4cd98c3e335e2d586bc99ab03ec1d0813c99a303ec09e46c980c225cc07d810101a91b1e363806500c21a3c348868c8d8f199c045808719a228ec35a86b70d8e19843648a1310a621ec4358407081e0f84669c3db141d334603280610d1e1a543464ccf89b217da666c5cd18b9332605380a506fe0e4465bc13d13fd1b263648a1b197e28dc65b8667199227fc30785cd0152029c6588a0b140e0e5c24c849b085e0f845078ccb90ae21aa664c60f014e029466446c980ca0184364868e999304dc0618c9e998f0f844354cc587e61152661c23319830c7c1394cbf907e281a65ec1c70d7d32de65b8a06997720fc51b4cb99082289a65bc0db143620fc51b8cb58c1e32ce2e685f8996303942fc4caf81b617e2656c31f100932ae26185e899531f044134ca78b9a17a2652c7c10e29328e05480a5074e) (ReplayFast.packedGroup 6 0x281c51f863d14fe182c35f4f15950619f4310886b10ce3b3c1f483eb1e2a21ea78bced509861e941038c830bd13c56310867d140a27144be842308422d1c5ae855f0d7926d67508716800f14f44a3805f136a001a05ac19d016a052a789c1a103360482788c6dd0e721bea787c011129d3c3600889b8817317f42fb80b901d93c2e3cd8b889e1302bc2ec85f89e0b2d747828b469e0f16843614f059d9e2f943408e790d853c0e010801f00b2047a780c0fb02753bfe2ec80b50bf13bf647588c09df716242fb4ef9898a233a77bca8b0f862a1a77ac4c309b21442063c621119a2d1c7598ee70bd617a426284bd1182031c4544ef38986144a778c76517e53bbe31088cd168e3acc25d8ee70bd512ee06480c5118212ec4544eed92362d1a775c4f90e5d3ba637086df11513b9e2e885d311513b964668b4711a222b44608eb309753b8e0ff82b48c7b0edc31e88511c0a03ec303837706f21a8c39084370022095a770c04704e13b7e2e68af29dbb2b442048aa69db703ec6034ed984a21a8c7634c078c76301a76bc2510a023b1a76ac4c30ea217a441a8b8a9da70bbc17a826e9da3129441d44bb8ba212ec2f44e7b86ca374473d80ee9d9f2f9435e4cef941627fc6778a1a9d9b130c37e4ecb8f862b22764c2a90f213b1e009800f00793b1674c86c09d87010c1394ec18b4a3afe02185169d7b16546aa4ebb8dc61b945a44eb989f21d9475bc7d70e493ad658287c316113ace33f867b16b9178e41a85e30df53ac61d18e929d5f1f0c5a84ead8ba2174c4524e9b8cf63a6a755c40f10f53aa651489e9119d3a9e3ac8ad89d4b071c0904ea38bb620ea750c231045a2d2274fc59f0d793a7646689328cd719ac74dc5a50d793a660dc84969d2f0c7c2324e9587423a4e07d8376847f09d413981ed047d3a4649d893291c3131c06588e112713a3e20f83649d1b1d743924e8b8b1a171a744c315100d3a1e2118421119d3a160a38b589d0723744624e818b56145273fc0a3013e1b0a50fca1f0026003c00889309cfb131c003893891db23b40a44169833202d40b481489cf7239c4684e79839239de45988f69ceb19ec739c4c50bd139c636e8af891db23b45a34e6f8b9e17e2736ca7b071e296a735ca5b071229da734c3c70cad399e42d8859155d399615287929cc72c2c3368afe9cc31ab435780129cbf163c2cc85349cbb10241f384649cb70acc6c54e598b52168c46745278a4e14ac4134e579cae29741c98a409caf0e2c1c48a3c9cab12bc3324e538362058a728c393008609d2727c66d1601393658b874f14e9392e183830b04013926127872e9c8f0acc6ec87909c8b37643c74e43812e16543cb89e3056939063b287249c7f215c55b4e3d8b3216542594e3b807e00ec3034109836a042271cc5990a0938de42a8afa9c5f2c1c3368afa9b07360c7174e35881e107c5494d8390f62fa46c14e3397d22a82718c1b102c138be55488d71521387e70f8b209c5b2c5c53a8b1f154e1b746424e2b81261ad2714c80d10261e3a713c8571c4b214c55e4e23836a041a709ce131c4618ac3188a4c9c472b5c3178a469c272c2c52b862d15c138267098e089c4306d4085474b8e961d5458a4051814a014270fc79b16213876581862f149d386e52580e51531384e7098ae70c3a293270cc10106ed385e42a8857155d385616887909c2718543178a489c2326ec30a89c69c1f24c433689ba9c1b215c4338e0b8f362a12704cb0b15e2185c52b4e07950629fc30a8a8c9b6f01bc0b049fb807e00f439749f78dba08cc4f9c83b0e3217d62fa836693df1e3c4f187be93d707fc1ba49db83fa276a4f3c54f0965278e3c782d70f2d277e0e3838d08d9276e169822093af0d04204838116c9274e1058b88939f183466649cb8e6a2ea200dc9ab0035271e4c989ce9387262c4e549bf9306271a4ddc99b138526e64d789be932f26cc4dd4973934e26e24b3c98f12cd258e4bf896292c325dc4b0495f9346257a4acc99f12b1253e4bd894e928b261c4a24931932e24c204cc973013124864b98920923f25c448f4039804e00e2017c969005d247600e891c92d700ac6db4051804e0142026c0270099013e013804e808f02740234045813a0112024c09d0091011e0188046808b00c402240498062012204cc96b0131004e00980988023004404c400f801e026200dc9f30035273e4ed801a9397274c00d49c79396006a4e1c9e3003526fe4fb801a937727ec00d49b993de006a4b3c9d70035258e4e3801a92c326fc00d495f93d6006a4acc9e70035253e4e1801a928b273c00d493193be006a490c9bb0035247e4dc801a811f023c00d408d811a006a01fc03f003500f601e801a807300e400d402f805e006a48ec96700350246048801a807700ec00d405f9262017a003c931000d242e498890a917f24c445f48e192622382042c94f010923e64a788f8917b253c45e48c792b2231a459c959116522be4ac88ae91a7257c46948ad92be22b247fc95f11fd239e4af88e691bb257c46e48bb92be22ea48dc963128923f64b188fc91b7258c46d48d592c22352481c9611205238e4b088e28697247c1a548d592360d2a469c91d0695232e490834a810b235404248c791a6021202fc8cb00bd2316462805e9167231c02f40079166001a457c8af000d22b645680069b03))) (q (q (ReplayFast.packedGroup 6 0x2c004905d137210fc4cd86af1c221aac0d8893116a6261c1a0885d108219f4817899ea0bf22cc49583f09d63215c758505d801a002c00486a10d5e06d40d5899b132641747fa8960a0bb00a401383b70269416e7fe800d0016002435586af20b54016006800b001221044b14ffda00a3ff2822c00d001600242e785cd2089416e49885d5132541661f983d8a0af0c0419e501b81b603ec80d505590b6108c43d50539b86201a828c60f193d413e235817308c941362ad855d194d412e824846702ea05c464f504982f605dc64f5047893e13b2822c9c70d4a24c2821c3171ba22012820c249207f0cb4187503d8fea026281dc247086e0dea81cc4251ba221e281bc2b10f21045e0dc80db0052009c3048117206b04dc4bb5033882a0d8a68ec85b1a3940c62988966a05f40a4433502d906a25c44b4801d0d0a1a1c2ef86f70df61e9c1038c82a0571bbc2f6502990761bac2f4502788762f1269bcd3712e54076013802b2039409627c89a2a0473bc44d150218d42026280fc1b90269407619c829ca03732d44c950198fce1f9404c50178e4e0bf419d50158dbe1b84452501380d2009c0158299053a0bf419f5011863e09ba807c7c31009402e805801aa01b19f44cd500b9fa6257a804c5cd200f18446584f4b805a009c03585331e9614da802c7f1134d400e72189a6a0031c9c39787690a053ffe3ec89a69ffb02643f789a69ff71c640718ea09ff31e6c00d4ff7898a12f45ac4ccb9996261a7fac60b0b9a32c27f9c029004e075407b81349fe306ac0f34fef8f4e0fb44384fed8f661ec40394feb84661b8c1b380e911593fa6037806d0f793f9e3bb85369fcb139c2748b489fc7101c1ed4fe1895a14127efc0e514b13f761ed82d507bd3f6e18f8755100d3f661f781c108d93e2e434886707de0fb42ae8f8a83c706ac0f14fd790ae2d7c5584fd59446004400789ba9fa7214c5da4fd190760d941b186e301ba03845a54fcf8c5e03142e98c969f9b06b40824fcb86ca0bcc1b34fc98bae136c2fd4fc78eea012c2994fc58022004c01d4fc383c204fa7e0c7d70e4d3efe318861b15e13ef6051809d0a2e28527ddc5c30db53ee62e786569f6f18c475f4fb5866e20a27d9c1e109293ec627685fa9f5f1d1c5354fad8f3620227a9c8c91ea53eae34386851d0d3ea633b86791d0d3e9e3078f509f4b03bc1b24f959f2a2d1a7d1c4b10b26140a7d0c8770f862c627cfc9490b593e7634e86991d8d3e6e06185ec9f33028c05088069f2f216c2108f4c9f2b3ba441d46c7814e02ac36386da9f27078431b8cd49f2315444f74f8f806e00cc2fd4f8d916e011a7c5c5ad1f13017c4a64f87897e19c42f44e078c3202e23abc8f7039918f631e8a831c0e1d5c44a8a7b1f0b19f46804f8394f63e062078f589eff1c5441a85f69e9b1f2c43c4eb19ef6383446086810f42219a706c68311430fac4354757951e3d64547885b10ee2a3c20f8a77080e296c5418e070c7a22845458f4d1c1a29fc7588a3f0c5a1d5a746c31b1011383630984210846271450287c9119a216c4be8f7b1ef91d5e42d8f7b0f862a1c3e487c10b561d5c50289c512fa010c75f851509b23a345428e0d09821a0c7434f7d9afa3a6c4604f7b87d23dde3d188689e9b216c53e887b10b6101c20f8a77074621dc503897f0f821f0c54387690e4e1c94128825309e613dc7a6803c9c0f2a3c31e889f1c0e226a7bac2ef05ea09ca7a4c7c11bcd381e7038f589e3f0fa44344e07951a216c50289c512fa2a0c703862b1ee9381e42d8a5b14fa3ddc43b841f14ee101c546885b140a27144be8a831c0e0dfc1c98a3f1e3e3dd2703c41f14ee108421184070ffe115c5468a05138a2a0c7be8a3f07423d243e688cd11a222dc48988e7008e381c1398271058a0c92703ca3f14ee08a4389837b01f6381c05c8a7e9e9328fc53e841f14ee1ffc50289c5150e3dec3b287c1140e25fc2be872704a23d227bec85b140a27144be862f1ee93dee210842318a93de64ae87d09eef216c60e8a5b151a1d0c543873110b628144e2897d15062fcc7038f759afa19f47904f73871a071c2354eef840e3bba7b8c6e5045a1c5a7b7c4af0ad213427b6c5cf0ca93dae45d88c49ed316a42b188029ecf173c2f44f6589b63d5a7b1c1c502f21afa7b0c0af01dd3d7e36e8b1e9ebb0bb41394f5b8b9a333a7acc85b10f53d5e2eb85f69eab0c6c3d188049cb3028c72c4f5392a21ea27a8c5cd0bed3d3e3b48bf29e9b3b1c07e83769e9716342e44f4984a638147634f478cde3d1a73bc6bf0d7a06640e485a91ced3d1e0a186569e8b14f432e4f438086144a7a0c1b10cc93cfe0e488c711ed3cf6361855d0d7d3c963ac80431e493cee129872e9e73196479bc5390f1d3cd612683749e6716242884f3184662f7a797c75f17e53cb637086df0aca2d62795c8b7008a1452794c0a3013e1b1231ec3c31c4e18f45474f2787d221a416183ca9d131f2c7444f2597ca162428a4f238f4e274a747c3411d1d3c8643d8421084621ac43386bd1d9e0fa42af88ce9e3f3a4c703463d8c7a2a042e78a830cfa3c7643d8e6910d53c6e2b385c69e2b0f9c0e384668c7b2a0c78a8a8d0c7a21ea78cca07001e004c00889628c7b103c53d841f14ee0e8c203867d10d60f8424a81b90c7a188c35f463d881e29ec20f8a770cfa) (ReplayFast.packedGroup 6 0x45c3048967077e266c67389770c76264c2e68c9f20520d140654ca188ee262c004800b001a0f841f683ef1306420c4dc81170c12419480189ab208a25c44b4801d1942219c41788311066214c63385eb0bd20d941b189b312e6259c25e84c5015e1f641df88c5133622b484682372046271a650c47713160024005800d07c20fb41f78983210626e408b860920ca41144b88969003a19f4342899b118a0efc4c78bab18ce20dc37086df06ca02bc45643bf92fe00a40158009001600341ab90031356260c84181170c1211dc01680270c6619042e2899312c20efc2e680e50ef632842fd5003930600340058009210626e408b9003133641844b386330c82264c4b090778b9a380a830c97f212a0024005800d0f36420c4dc84771316260c08b8609208a41944b88969003a4184633882f106e1b8436f886919e60d941f783ed0d0a02bc5ac50618f362eae2618bab18cd400e006800b0012420c4dc84771316260c08b8609208a41944bf897112d20074420899f0cfa1d1c3cd90611c223fbc417883110660fbc37c86f70bd60d941b184bd098a02bc8015045a08a11dc4c5845b022e182483b899b212f19f435f5077a0ee4112848c4e30b5d41164d39045135611dc4c58983082a26cc203897f0fb222144469095133611dc4c58983082a26cc82289ab0fb20034005800908122514203867d10d621c471088550f320f6c49886630f1d411623b898b130625fc20a89b31082267c806d091201a384208bc4771316260c82289b3082a045c419887aa12b21044cf50458012002c00690450cfa266c33986951261424e4b080e506d14116004800d0016260c08b8341128a20cc4bf9045133641844d58973111a357c3ec888508921a7c04c50459306045c1a18345107220cc4bf8477131625c44b4800d00160074004886b10ce0fbc1f6883f108226e44cf86210f4a23144568ff1897a17a2710c3e1001a002c004886b10e2384442a8799135625cc49887d90d561aa404c8b710562198c3c94117801a002c004897f107e26e4849899b0c4219f4420899f08ee262c4c18117082a26cc0338029004e3fc48228ce7205e25dc42a813712621a947104fff9ffe2212849c4771316260c08b84151366424483bc009001a002c4c18477131610244a284151366101c03383e120ed4246006800b00121a547298931211f19cc4354117a0ca045a810c69f204141964bf84771316260c1c29064823725c44b4801d0e321c5c2c48b4716ba131478886f7040e159477385e9023617ba841c83f12fd40d63399082822f25fc832898306ca036c23b898b00ce00a40138117133619f47f88ce72069423623b898b130625c400e80e501d2412c6b78c9f1d07131474180ca822f25fc420899f0012002c006898306ca036c1b18477131625c44b48029003a00ac08b846708d60f841f783ed04ce0d5c84689310d22264c07280e90c1e25dc1d8894f045609847fb8f2ca11b003400580090b9e19cc42a883b205e1b74312860f0c52268c4b389c7180e25da08bc0db0052009c006800b001206e408b813712c2039408789c721161a44498508b8b9e19cc2f550898e2617da843c2c508c91cb6124872ca10b0714233508390aa21aa840c2b107bd3dae7b58044a07b1fcc81e507f86061e4283ec907047941ee1588796a0f30c342294e5380ce003400580090d3e1a8434a8e53013224c442e8973128a2dc61588b70a0ef0f6c34a8e5284cf0c44114802700561cc4133829712f541d626f85f6a0e7130c4c74f2d92e225a400e8ca70dfa3cb437d500383da2d62708c79b10e111de0058009001a11dc23cc9af107e258a23bd0030786260c70889b308ae00a4006800b001200ac4bf83f306ae214c420837f07560eb44cf894f12c21d3c23b895f0dba08cc23c87170f4a1e9c3cc86dd10a60f0c4b88969001a002c00e80090f821f343e789730f221e3c14f82b120e621ac339868712622d742a68b47032a0262839c7a50f4e18a44b88969003a219483980c902e617ac2f8811d10721bd407081f91dce2d1a23cc74f10d2219c4e986850d0e41ca23bc98308ae38444d9900307860024005800d12fe00ac01483f306ae0dfc420899f0756253c1d6896120ea26ac3a7862908f211da83ac74f10a625c44b48cf30f3619f4342868710d241cc10582c71eaa3b4c4048e510f9216b46bc8b54a0e725c400e905e88f301a4006800b001211e44b3876520e60adc3f183030e4d41ce15887d704aa1c9a23cc00d001600244a7899f0986010c28984d9134e0ac43eb82550e5d11de70889b3001625fc015802920060fcc1ab83ab1082214c422806900d60f642038431086611e423b887904aa02643e087270e5e13dc2c9858d0f0a2e143de8828a0e33704434506f8cce21aa836c02d004e17143198536a0d7216443d8657080e41a60a083daa0cb20fc4d750638d0a219a7e1c029004e3f0a801ce111366261c42d8be9130538467089063086a10f421f80990016400a831c0090016003470888851122223c4cd801b20ca1aac354809920c625cc15883df20cf198c3cb5063930e19f442b800d0016002483150658012002c00689311c1e2154831c96320c32104679899ea0bb331c1ed446f8052009c239846f0269416e07585f89ffb0f643c883e10f3221c2708c9831ffa416c350897f001a)) (q (ReplayFast.packedGroup 6 0x2e2c37c89b312ce1e6c42f844513560dd43bd87651ffa095a7ffc00d0016002484189b9005600a44bf835707c240144cf897300ce01a420083c3022e42d44b390b710aa214c49889b3088a0dd480689ab0ef61d947ff82571c52198c5b850b7a00a267c39890af022e0d644b8800d00160074004886910d61e6c3d386ed0dea1a1c4d588c10ef623544a7902d0bd942d6802899f07c242bc1e1811706b225c4006800b003a00242618ca10dda42c4435867d0ce61a1c4cd89310f4e230446a85ed0b9a42ce34889c691ab178441d80b303de2352858c83110be17a2650cca118cd42be3d2868510e142b645b8044a157137428950a7a00a267c08b80090452091c6c489b3036a406c04c86ad1c45408608b8445110a0dd41859020a12719f46b7503d8832233a237c00b001200342378478a033002c81e90929fe7045c7f9843b06ee222c0348851025e221424c901920ad419633e8ca6a06315343ed878e9f87221c83243bf804e00ac14c8229200a267c08b800d0016002400d90131b120efa237d005133e0dfc0348067005200ac237899b1f8625fc1ab83e1080219f443588531c4226ca7e1c46f133622fc1bf800b0012003401580291a6f0d5c4b14d138876361a665c5cd107522fe45f83e1200a267c08b806900ce19f4201886b10e210bc429879b136626ac4478ffe917f0f841f9867d199511be422837f200a267c08b80690052009c006800b001200ac68989ab08de257c39a86dd117e270c35d8961072625ec4bf8339203a0d5c149877b07e608a4123898f056a1c5c69b8c66917f40144cf86dd0e6a26ac35c837f005200ac1c7839112fe25ec4bb835707c23f0c3bd898f18ce130c3d290310e2a144428985830b62011445f894ca063045c006800b0012136427189c701f618dc3034fc3a00a267c36e8117005a009c006800b001200ac14e829906220cbc114871909b23f0c1bb80fb01ee264c04c84e30b7a40c27e1c1170052009c2038371203e11a2237c37f022e009c015846f13160e3c4bd876704960a62237c37f022e3f0c21b843901321f84237897b0ece4072237c117086e10e404c837f005200ac1c9897f12ee42ac1ab837108dd3f0e08b837f001a002c00483771b0e253c1c9901b12ed344e802899f06fe00a401587ff1f86268c68990a6a157045c1bc872f01b613642808993215317342fd50a786fe045c03480270056262c1c7897b0496361c84f82929f8740144cf837f005200ac4bf835707c23f4c80689b29a2725fc1ab83e107e61e6c68989868d77045c0138f931f86190435d50a58a9a21a43cc90a38b3a1e3a7fec7f106063ff2850c19b10f5427e17f833ea13b0e8484dc0fb17f1409e4479026a133112c2268098a12b0c2412b50938616095a832c88b202541161d0900383c21242689c85710d1260e12b837c88ef223c23b49178cce34ea35dc98f0052009c4c9864b0c8e173427181e11a2617ea23bc43b11090efe21d89b284cf0bcc1758464822f25fc84a800d0016002480189ab208a260c832897f08ee262c013802b077e119423383110d76259c84e8993022e1dec48b829d04520ec4849411788ee262c8329045001a002c00481170c120efc23386bb12ce42744c9846504ce0b244b8801d2132427c4bb86411336426c462855f0aca1af284dc00d0016002484189b91306045c304906508ee262c82283bf08ce099c35d8967213642744c9894f2132427c2e6874f12d2007445d88dd008e032c2f686f5097a09c411588aca13f17344c1800d001600248418e031371427608b84771316003400580090c7618cc4b081c71335426e8228983001a002c004811720ca0d141b280dd01d225dc31d89c6a13300340058009022e1824832904508ee262c0e2904b133618cc4e35023868a174c41d4267801a002400586bb12ce419423b898b208a0efc2328311200626ac811822904ce245c4a78261211b1be4650c82f10d1245e013802b0ef60a5a35dd06508ee262c822800d0016002484189b9077e1194801874d0d76408c175908d1942130437e86f703da098436e823d0646241c48b508d801a002c004908313720efc35d902304521d348328477131641142328311200626ac013802b058a0c645c4897b13461d9c14b4ca1a0ca11dc4c59045001a002c004908313720efc23286bb20460bac3a68467200625c400e8ca102ea2d7448a832304c23b32811c98320ca41141b1883310d11aee006800b0012420c4dc874d08ee262c83290451306045c30483bf08ce11944b88969003a0b2481181750aca231446088ff0d760da41b18199106e0d141a188ad09721bec106826b0626145c289858111991aee4b890230aca0074832847713164114006800b0012420c4dc81170c120efc23282c908ce05d45ae894b122a1d3480182eb0646099426185170a261aec830c5810b61408e8328477131641141df846505921e94650c00d0016002484189b90e9a11dc4c59065208a260c08b8609077e119c4b88969003a130c2f885e902e220e42e985d10bc623141b181ed11590efe4c1800d0016002484189b9022e1824832904508ee262c4b88969003a0fbc1f68ca110ca1e9446083bf0e9a130c2f885e91072178c75681ed06c50efe4b8847713160024005800d07c20fbc00e83ed19421e9446288dd10c221944c190831372) (ReplayFast.packedGroup 6 0x5f44c3871f200a267c39c86d913161c2c015846f022e25c44b4802d004e00741ce839b1372258478882070b9e17b42f480c9018a15943348b5d1182266c452885112ce18cc13084d90a5e14cc2e2878084c340144cf86dd12e225a46b684ab0462098429d8b47081a1192428c043215505f64c3885d200a267c36e897f02fa0d1c285417d930e045c36c898b200a267c36e802b001a002c004839b02fa258238fc6d913160f9c42e886882fb2174802899f12e225a400e85cf098a12f441d8349115a231433a8143038203240be4067801200340058931022e019c2038445186a26ca300c3ef08f319e443540678012019c385847902c60024006800b1262215430083da8db300ac08b800d001600241cb89628c030f848474479822e002c049810313050efe081837c87730b9c12b406b81c6037c7f2402b8db2045c006800b00120efc01589b308760ddc1ba83b908f226e438f806b110a06d480c406b845240144cf802d004e0034005806b0012223c448860112be095c6b6809709b22142300cf4b022e094c30048518b9214c2300c0db001a002c00481b50c02214404c471f8db2045c01589b3087600340058009077e0ee423c837701b60dd4802871f111e1e0412981b501321ab4428c6a9132639bc498471f8db2045c01589b30876002c1df83b908f20dd438f89ab0eca214238fc11708760dd480287ff0f021c7c44244798016045c21d8375111611e43b4885184ae0c2c44244799116045c21d837700123fcc42886391c450ee608b86d9005626cc21d8377077e002423c89af0efa3f0c1dc8da91c4511e6006800900161b6408b802b136610ec6c3895f077e11e400d8375214e0dda23cc77b203900ae1df86d9001a002c004802b08f21dec3b6900a9a6f3f4c00d48bf8cfa219a015c00d00160024802899f117e006c3cd8853005200ac43483e11a6d22fe006800b0012214c1df88bf0eca258c36c811700520034005800900560d5c1f0886b10d219cc3cc8973126242946c48375086e10e404c4d89a05a095a45fc853077e1b64014800d00160024015897f06ae0f8443488bf12e61e644cd8899204111e6802899f022e009c006800b001200ac14c901d049608a400d8d8912bd0efe1df902513350efe006800b0012420c4dc86d9022e00a401383bf03c2406c09a43bfa00a267c4c7800d0016002484189b9077e404c4c985cd0db2045c0348029005611e44bf835707e60f844d38ca10f3231744d182530e3e0ad43c850258db200a4006800b001200ac45f8d36a027263c006800b0012420c4dc8117204a0ddc1ba8103200a267c2618029005625fc1ab83e1134e404c65080990f3240b6185907ea04b40144cf898f09861b6408b843708720264809c00d0016002435189311ffb173c33985e897731254248881f113511e608b800906ea0de421c8106877f00340058009077e11e24bdc8530d7719f467943bf931e1b64802899f022e009c006800b001200ac35d897b0532091c125901d0452257c00d8d891ada0efc4d984e306ee271c08186ad01311aee802899f131e1d3442286d912e225a4014800d00160074004802b177225fc1ab83f307c2261c45f8857215e21ac3438ca10986266c81687990f4e25cc2f688c11ffa257c36e8f110d7620ec10389610166010c85588a49ffb045c034800b0fae1c9c3c88253056938862cf8bff8622209a5dcc00d0016002400d9005133e00a40158bb88db340144cf8029001a002c004802b210626e4710801b0db2263c5dcc97f06ae0f843cd8ca08db3262c006800b0012420c4dc8ffd1c42404c4a7811717fe26cc81289930b9a1b6426c85fb1772036c4d1837709ee426236cc00d0016002400d802d004e01ac29885330b3e3f6c3e0858f2132172436c8884a04b00b4013806b204a14c429986330b1e1722812d005133e045c006800b0012136427a84f92132257c1ba82291ad92ffe4c5800d0016002484189b91ffa388400d9013129e40144cf90b309b241b45ff9025138d42ce01680270a62167c7ed87c10f861c944d1506d8b9a003400580091c42006c802899f022e13645ff85fb1346036c27b837720da42ca85ac59f0a61388671090b38016002400690b312c5426684c8116a16701a40338029005610041ab4e218052003400580090056388469b506d822e110c2208098977340144cf81170bf635b406d8bb8a04300b4013800d0b8a41b429888230b361f5c282500d8b7a208a710ce21136640844d34e21a00a267c806899b0cfa3882810c00d0012002c1f0902112ce3ff408b802d004e214c434879910d619f4339899b1262171483690a50a62264c26c85050b9a17ec3eb80db0f220f4c1bb50218ffe3ff4006800b0012420c4dc9005133e25c400e874d098642bc65087a7216221ac33e86730d0e266c498805f201a25344d98fff0a22136475b895f09c642ca7ffcbe50b613ff6006800b001240144cf811712e225a4034806700520074015873112fe0d5c1f0840112e642bc7ff8ffd10d221ac3cc879b0f4e19f433986871356266c49888c1214a40344d99021131e130c5c588350dc21b7c36e85ed114a268c06287d712ee1e441e982b106ee03dc04c50218ef61d948108c1d0f21408608b800b07a60ac412b8374a01b22348104ffd8e6240144cf8117001a002c004882f10a6)))) (q (q (ReplayFast.packedGroup 6 0x2eaa76cc5c511321b6a76bc02500461bf2763d023068622b260dc41f16a20d8c3e08c1a92c327fc0088013001e25822d4c5a90cf61af272dc1c50cfe1afa729caeb1e622ab2723c31d119d391624f8f56801300247ce4e3b80123f126ecc0091fd936a60048ed69b1700247634b6980123b624fdc0091c8d274e0048e5a811f002404749b380123912046c009011900ee004803a81230024048403d801200f24d5c0091c7500fe004803e934f00244fd47b580121ed24d1c0091b15267e0048dd880e70024039498f80122da24c5c76d0e55260e2b4855092ff060c0b049778f821cba4b8c2d305692146004885092d3061c24b48518f821f0c4fd895e8b6707cc11e446f801200f401f87310e6a257c3eb8728873b2e4c135c4e704cb14fc25541178dba00740068029022d05f62e287650a6100365c489d30019045e7508b4704de0b245ae402984623b4c38b402781c617e200ec20b001b081c5ac400b873e10bc6c34009822e00340058009003a25fc013839d073626e43148960804f25fc00e8609022e00a4013800d0016002441f89b90c52183c4bb8f01138d0266368852e80571fb481b401d801200340058117005600740be897680d3101c016c7e91109007600e802d134d0076034897f04ca0024005800d0056045c1cb898b07de21441ce89b9200a267c1cc894f0e9e25c44b4801d10ce20bc41886f90dee17ac10384c5097a03145ac402d801a0024005826b12ce01a44bf826507c200ac08b839713160f9c4a283ef10a20e744dc9005133e0e644a7874f005a268c4b8801d0cfa218c339868512622d744a5846f1a9226ac3eb87651c821c9c27b836d04a6378404c446fa00a267c4b8801d0b663e2c2c18d8484d701a44bf82650012002c006802b022e0e5c4c583ef10a20e744dc9005133e0e644a7874f12e225a400e8c6709862eac41786e10dbe3afc06288670aba2d62034c97f04ca0024005800d0056045c1cb898b07de2144802899f0732253c4b88969003a21944b98f1700d2259a132c00900160034428846f0056045c4bf839d137240144cf8399129e1d3c1cb898b12e200744b9826504d63f644ef89830f361e9437a806916ba263c4a5899b80863afc830851280d300b44d18117005625fc1cc8397200a267c03487990f3626ac3eb8765202e36a2135c00d00160024015811712fe0e5c4c58399129e25cc01689a306220c7c4d587d713061e641358da912cd260e434887110a619f44d98e53133509ae006800b001200ac08b897f072e262c1ce89b9200a267c1cc894f0e9e0c7c132826b0dea3afc2898581200a267c3d2885112e20074858886b0cfa1a1c7c485b084cb00b44d1800d00160024015811712fe11bc1ce89b9200a267c1cc894f0e9e25cc84687990f3626ac3eb89830622099437d90731b5300ac08b897f072e262c01689a30eca209c2cf85c5133636760e389938cfa1b12132c46f005a268c006800b001200ac08b897f073a26e41cc894f200a267c3a78973211a1e6c4d587d713060c443cc882f0dd621ac33e899b04ca09c402189670eca1714413426584520994397872709b21d94289898e930740144cf874f001a002c0048e5104de259c1148c3690a3003400580090056045c4bf839d137240144cf8399129e1d3c1cb898b04161e9c1f6908c8db320bc37c44bb8fae1e3a08dc1ad020d01ae3b38bf680cf1f045e7402d8056045c006800b001200b41cc8962805b019c4c9800d001600244a786d9131640144cf802d004e01ac4cd85cd023621444b08649038e1c7c4b385f71b3a1b0a08dc00d001600240158da9022d01ae006800b001201ac4989005133e019c4c985d5001a002c004894f0e721b644c586dd005611bc08b885112c2260c103897f073a26e45c98987023635b438b908b200a267c39c897112d200740628fe506260bdc139811908d5046e802899f040e082c4b88969003a08c41318b47119a046c06484bb0ce22d726d4c39d12c5260e802899f001a002c004894f1e2212f426287390dba21444b080671326175436c898b08de25c44b4801d1726261c6d48717135e260c7698c9f168e19d45ae4da980ce264c4c385d5001a002c004894f172625c44b4801d1d420314845498781c632ca4c1c271022232ca428c00d00160024015817d022d01ae006800b001200ac08b806b02fb0e6c4b1406b80ce264c2e69005133e1944006800b0012253c39c86d913161b74015846f022e25840be839d13722e4c42889830e2e36a407180df1df201ac103827104de04444c38687193d3be63e78695136536a60338cb3132526be18c820b04dd261e802899f12e225a400e8319062609ac77c8f2c930721440338993001a002c004894f046208b4659806b92e225a400e806a90a3019c4c985cd200a267c006800b0012253c39c86dd172625c44b4801d0bf635b407180df04623a845a384bd0956246c37b85590a7d046e802899f0b9a17b425e87390dba25c44b4801d023e048c07180df03823a84138827304160c4c08d471f8e72138c29dc4c31e85019e033853b0d22266a29dc00d001600244b186d9131600ac08b800d001600241ce839b13722584130c67d19cd05f60058009001a258a033c6d91316019c4c383e7001a002c004893100ce261c38f9005133e25fc3d3800d001600244a7893100ce) (q (ReplayFast.packedGroup 6 0x3c6265dc83f1e310536043808901163c640a68cba9eef1f2c2128de69aa30fb47bb4d35858e20220a6c635029a28ec365811098bf26dc04d841708322d1a0a6c14d010e02240458673216d053604480870116317c50f814d10a61a5451d41a390821e020a6cc5f0c6a17344ff86110be6026c4b78d351466224c44c888d146e284c51d81110c9617ac06280c90bd221ac4338d010ac60b3c4598b5d11e205340d190e11aa228aa870c9b70136302c5a38fc5882e351e3e78de68347038c85084190345317e42a8c5f1476223469a8a3298bf18d442a85cd13fe184462f8a27136e026c4b78fc48c6b0224043808b1436438451b8691143e19cc31a8d469a4f1e643c746358c6a222451d88531a4d43864ff8c5f21c2289a872c79b216543863148a1b136e026c044808712de022c870869b0d2228ec50f86730b9e3f162f585e910ee12f47e24c81906a1b7c3708c810bd9438e261874d18ce2eac43488670dfa1b7c370868505963202870ca1b0112021c045885521bf1a4450f4d3f8a9e34fa86ec79910d1436e42990b2a1b3215c1f38868a1af0fb423250d5882a2dca59fc761167d434e3aa8caca1a32fdc50150cf8d22044450d4d3f83d62482664c38519920e4469f50cd8e9a2e2a865c0e1037a0482864c1bd0d7d431e1648464850b0df41428376a18b057c1ee50c38986285a860c8dd019542fe5098d01141d42f60b88f899f1216ba85dc94b0b5d42e60448087011619f43398a23216f1a5450f50b38ce6219a857c15f0cc933ee05580a919f531c605480a718e118d631a86c6a1331a6c50d50838212030283acdb104a934ce84c88450be60d6483a8d3308ae0eec501837f022228ec363888d14660c7c72e8a0f069a420a84cca230c2a029c05285cd0cfa17ac0618caf026d420e36380a7014a021c03088810d2a0f6c0b180cf017e04da699c5f306b234cc83ac0a7014a021c68749b58c1e42a22ebc4d91d6d0446307811089b702a4052824b074a0a6a088cc5f02210dce05380a5073604f218ac3ad1e310be683a87c9106221da089c4250f960c5411782f88223136c3988cb50bae285c1b98a2b144e036c05380a50b9a130c83a85e90bda030c0bc8a07026e27fc08980e501c6044450585170aba214c4db809b12de21ec43b840705ee0df45df8b470452092c5098b5d135e280a1a5c8af0695136e2eb8a1706e628ac65a80db136a317c513874d01b626dc05380a5013625bc2e684c30bee17a42f684d909b6030c0bc8f09026e27fc07281111416145c2ae872b0452092c501801d04e140964208f18936b029c05289b49a1f04fc09e80bb021532de3cc88268baf0dcc51589b7015602944b785071a1e289c84187310eda1d945018a33196e17f42fc8d0309b220d42ec85d70f9214bc27684b5127a1bec10388a8996f0dcc5158d0f21061db450180a7014a036c812837f072632da812c0db14561d94519876d14061cc451380ab014e029481289ff026e42ac50580eb01d2426425a8f5b0a5d426606190990bd942ae05280a7027a0224043808b214f0e6c78c502581b628ac3b28a330eda280c3988a270a0e26dc05580a5013625bc03280e501c6037c50590a70a5e12d484c84d50bd217dc2f6849d02f2409441786f70df61e7400e5025945626dc04d896f10ee21ec3e087c90e5e08a481250a789b21c842fb883117b20df284cc9b7013625bc41888350bae21dc37d87cb0f92081c5a450839a1e02ac05280650a6a14dc7f9c4ad09a9343e1b98a2b015602943af8f5b0a6926d61bf813d18de27fa1b9c5f3136e02ac052809b12de3fcc30783731a1e285c2e68cb50bee136427384e91a0e14d425a87750ee217b45018a331e121f0c43b887d105e06844da4d0f936e02ac054809b12de138c62e85fd1efe20c441a85d90bae1f043e187cd10f61c645198a2f03421eac7508d0f104d3fce38580ab014a022c3988741214a285a1b9ca2706e617cc439808b010e1ad21b9c6c72106284c42988d71416211439a88531816420c439889d140e284c36e89b7013625bc43d8877080e106420b87c1118e28bc4749099142e138c30c8d810e32381c7f980db04520dcc50150998e1617cc05580a501164264852c5351fc214da84cc70b0be61b9c05580a50116019440990990a5e2d1426a50998a0a12c43c7508391323f4c51947bb8152029c3dd507f8f6213343c7859b096541ce217907303022d4a839c84100da10bc1cb835706ea0f641ed81ff02fe088c13b8490a0db0f9c5485037867220922fac8390be93b86419836701d203941b181a1105e1c5c2718dd11fca233410388b71dc140b64178c84a04b13b449e8941115222d410382ed04dd4086418901d8c4a32aa80dc379212a0dda80cc01701a9405e1598794a0270fe41fd8072a01722d44ae500590aa19b432c4b6b8f0e0b845b589a29e9b0bb47a64ffb90ce21ac3d083eb11813fce7bf85f70bfa1f3441a85d70bb23fea7f6c579032201ca7e2c8590caa3ee443d8587033e02c40b582f7118e23445a388f1115a3ba40a48da7868e20ea476c8590c4234a42f484c509863ee443d8ecf0d7a067c17b8da68cbb197432a819f02de23b27e1c7671f3b09243934c8b8f4a322a7abce9b0d7a1afc2d08173119d3d2e279872a9e5b1fd4780c43d11093be65058011001e004c4df4bab8c4a) (ReplayFast.packedGroup 6 0x3b3441a88370f3240a42f68a2f0cd2030c50f87910f1e0acc2a78921181204040604d0799be286c51b8c690112021c04586091dde285c86889ff01f6429c2038d06a14f130c85385ed21eb20c443d50a798d2029c0528089010e022c06190a70269434651b8cdf14363bbc0a6810d0c9d3bbe0a68a2318d2352c3e08c91136e026c4b784f917e63bc431d872f0eda28cc4ff822914061f243e58391063e3dcc4d7826f08323bba66fc14d146e31a46a587c10dce17cc0888cdf14661f243e590d121ea043432450f5942e0534511861518d2352c3e08c91013625bc2e68e5b0b5217dc26c87250e5e1db41148a03071e0c7c4d7827316ba22e402350d1946605345118a370c2a17cc1ac89b70136141c2d5864d0d8604340df88d111ce02e426c87250e5e092c3c24cdf946e04440a685f31a961f0422b8873144e1d943234c918e621d3c8684b418e621b9c03190f5168228dc66f8a2b0e72280c1d38c91197332e41124cdf968228dc6518cdf14061d4450b4b418e621d3c39a874d140628ac5a08a16a1eb1cc405480a5107e28dc3a78735140628ac1cc8c4ca1e7153c03050f18dba1c5a877c6690d7d43b63cd8a330ec63442875c60b1965437e0fd8222a19f1e7c4604deb8dba1ce45bf4ce587c20f9c6d28a0e997302a4052829d03f60a6a637c0a9014a018c41f884b053a0a6c0fd822498d3282c606c85311ad0186043806118120054159816098130224031892102be0ad2513c14d015602a444f882a8d9307b437c46c798d231ba321c17508cd11a600a8160862b010c660414d829a0224043808b0b9a173c86f8a1a829b289c6048a3b029a1b1c3218a370c6e286c42984691426190450b8bd70d920224043808b181a1a1c6728a33062a32e45058deb219e283c6a08f18a1cf21ec870c1a10bf1433e4b7809b136e3a1c43d4deb9ef6281c5078d41885e1eea65cc75310a62f5c4db809b12de35e47bb8b4716ba1e8c503886905963b3465c4ce588d2284c513814d0d8e190450b8c09147618dc50d88530152029c44c887b18ba101c51584971a82366a669c7c11bd53036513814d0d8e18dc50d8c0914761b2442989b7013625bc6068a3317a634ec435887710f617e416790490f9606844674c0d981228ec2348a131132214c05480a710d6318c43d46c7944e11a45098c091476053405380a50112021c04586c7112e28dc8678a1f0ce617ac0618315027d289e2348a13181228ec0a68089010e022c30486c7112e28dc08886251436433c50b8a1f0ce6173c51383158112021c0458314944f02ac05380a5027e04f4061860519ca17ba364cc091476214c34288670d0a11a4509814d0f42158c51988990d8e182431b8ca7143511a66048a3b10a6053436486090c6e190450d8a170b9a136c6dc846889b70fbc343886a88d305343648637143618242e68c09147632fc51b885317ae439c08686b9136e026c4b78469144e22cc5ae88cd11ee317c87081cb1bce28ac3e582ef146611ac1c783851406282c3b384da944f0fb442989b701362f5c43488cd0f4e1e8c20b8a27145e28cc6f38c0d0f9e28aa234ccd3029a1b243208a170c6e286c3048c09147632fc51b90e710a6043435c809b12de22dc47989491182072c1f69099071e0e145018045141643ac5158d8709b6101c3b38a33063a11a2875c8530e82138c43485150f463ffa84cc3ed10d20b242364cd3829a1b2431b8a1b0b9a190450b8609181228ec65f8a3721ce214c08686b9136e026c4b7837f17ae334c20a8de72096281c1d88a030eb236e484c8b47119a2d7418c8468a133026c4b783131da611ac23282cb118536e634284bf0bd1334e0a68089010e022c8538a0a8d93302451d8cbf146e115c429814d014e029403180610222286c36488d710f6282c07d839b026e10146dc8cd28d93044450d80a7014a04fc09e86c92131439e6048a3b217f106485cc85310f5426646b8a0a981342e46044fab870a0da2234c6b9013625bc47988c103960fb42344e47862e391a699cd090e5d349e3d1831d1009341e85383769813349c0a690990b9a3eac4448a371122284c85f84b521ce30246838a2a981334cc50585cd014e02942f580c3026e04fc68480db06de30242fd50e7829a426485f8641142e130c63050bf994e3eae6938889146e183c84c4d07814e02943078d07193e17ec06180db026d349e0a686c72132182432085cd142e42e45178d2718ba28aa693c089010e022c3f48695143e2154671c65510ce232e29c8d268c7f02ac05487df19c518d681784c6829b18d42e689ff0c2232c42fc8a0b01b6053451d8089010e022c34a90b9143e21547dc9035140e05041f08c0317ea42fa0a6c14d0d8e18d42e689ff0c2217cc4db80ab0152026c4b7885321ce28cc43d88770f820bdc414882b0f321cc431f864b0eca33e43bd87711456280c513883b17ae1be47918867004e32c42fc82071f56021406f88ca8c7f18d44ff86110c7e1dbc3bc8763142e289c501871f145543a63e08878a1cf214c31a814d0d8e17344ff86110be632fc3258bd7140e439c50980270a0e26dc04d887b10ee32c42fc85f7081e105c3e087c301be1364468808514561c9449f875f09da289c00286df119620ea873c9ff0c6a18442e68853029a02a4053887b1962101c5058397093142de0458089010e))) (q (q (ReplayFast.packedGroup 6 0x28dc31690ed075d18b605c8a3b111600b451743af897228dc05c8a3b111602a40538435141e215c50383af0b4b366c24d44b9829a288c1608a330b5618b425c8d9d142512e637388450a0e0b0425c878514661e6c0a68a230b5610ac05c8a3b18da282c401880905de0b04519879b029a288c2d5842b0c5a070c38580b91992169465183671066438a2d2c14d144618b428a85892196337a25cc2c114661e6c373806300ca1efc0a68a230b5610ac28380b91476022c40187c10e4a341c51742c1829a288c05c8a3b058228dc25c8a030ece344433e902121c512e621584b9017228ec1608a37111e284c1c8814d1446071c31681c3008626bc091814d144618b44db809b12de032433e90211e2e219a25cc0b914760b0451b87df08560534511862d038602ac054882b10521d9c3cc8a030726010c138820b18ce130c7608c80885702e451d874d0e9228dc51982c1910e18fa0e1c0b9147608a43638a1703861cc43a48d530e4d070e05c8a3b0ea2282c664814d14461b1c50b862d045202ac0548c6f0e5e1c9c26c8cef0ece1d8c5018a37045608bc02185150a2616842d284b9058204840e381c314261e644478828858326dc04d896f01c203745a441c3829a288c3168043017226dc04d896f038e06f40e18b47010a2d74454892f041603741a28e510df2047c1b282c7058220bc05883cf0855341e3c78cf18962140c352855099df1b1c50b814d144618b451985ab045231bc77a872e8d931b843644cdf936e026c6494ca3829a288c08a86c29927402c3ea4c6f8172342451d4751817228ec68486c7142e31bc51b8ca31406010c3a8814d144618b4114872f0e4e13643b18e81146531be0458089010e31bc5098229017228ec21d8375072e3c62637c6c7142e324c02180b9147631bc0a68a230c5a08a40e3812101b60df4203844519e2119a66dc43b188d324e0458089010e280c78c80b9147631bc0a68a2304520e641ba8407088a10ec5078f15142531be1bf83930722280c6898a128d8f08a46378a0b192628dc363814d144602e451d8c371466324c51b862f19be336c06d837d080e10ec50981c708d6281c18f8bb31405337e05c8d331475336e27c8a1b0b9a136427c85fb143533261c58d4298df08a46374c938172324c51d4c6f817228ec6378a3719271da4684872698df02e451d814d144618bc51787e90e5e136427c8d7f143530de3ef8c3681730224043808b01723c625a0c7cf1bce0bcc8784a2781b62f0a063c2cb119d02e60638a37029a288c429867d19e628cc05c8a13014e289c1f98b41141631a460f8a030e9e34ec3cc8a2f07b22d4c637878f0f821f5c66d8a2a98df05040a68a230112021c0458539200a43cc50f4c6990a62f625a0c3971a81289e0a68a230cfa031c51b8621141e05345118853136e026c4b78e0d1e41193610186f8818f053451180c7145643b408840c7818e02e45098089010e022c7e98a33112a19341d78f188c9b214c05480a70932101c43c40c78172284c05580a90f821f0c5198895105220ac3cc877718ae285a05cc6e7015602a46348d4b0f8202e40638ca314561f0c519877918de20aa088c67d1a75031e5018111143602e46a586e70156029403280c714561f0c519864d142e18e43bb8fe71fe614d2326c0b91a96031c51587c314661f0405580a918ae1e644148847104d031e6348359017204446778a1b1682352c06387c1029a288c7a78a170086130c75f85130b56136451983738ec61c92088c14d144604444ff81c718d202e4063814d212e288a088cc691a9602e406387c1029a288c0888a2b06e625ec51943738ec63d6c3924111817217cc6a580ab014a022c38587c31466273c50b86450eee3f9c7f08534818f0534511860b06b20534511862319dd02e60a68a23146e18840a68a23146e031c515887308ae352c3e087c31466289c3e787cd18d20d644db809b06e6286c0888c9319be1b0c05c810d0c9a141c2d78949119a106487a8026817305345118373143628dc0638a2b0e6a31a41ac8d4b0f9a1f3c3e18a3310e6115c3e08a271926337c36186bf013625bc05c841910f620c42fb8c5d0e26285c2d7877b1296280c6648eb2817326dc04d88d1116a239c4a690910171337e39a814d144626dc04d896f038a071c0df88d1119a239c46080b90e26138c50b877b140633261c789ae9927053451185cd1ce9317e2b2855f0d890dce0a68a23146e031c515837313fe071c6a587c314661f343e0845710e6026c4b78ce70d861574649879910a61a0c434887b18be0fb45ae4c93829a02ac0548c91913e20a21b9cc6901f642ac63480fb029a288c51b80c71456352c3e686dd013625bc31d8a17219a319c85382cd18be396c74d8b5c818f28dc6a58c69029a288c04480870116337c50d8d0719923024063841705de11ac0e389ff01f60dcc78c4c09829a188451140c7818e42e243ac2c70645031e66f8a1b146e341c664840f141e10646a58875029a288c63487c119221c2c4db809b12de396c60480c7142e130c74d8eef116a23344ae88c1059a0b1464987d09ddf168479940c7829a288c6348d4b0f8232444db809b12de13e45f98ef10e5e1db4519822914061f244d78207018d30266048a1709f22fcc778872f0eda28cc1149011140530260a68a230112021c04584c31716) (ReplayFast.packedGroup 6 0x32560d98b82991f012c14e4c7f80960a6a63dc30b029b01840a64c7780c21abc7308011001e3be401e803b06f927de39c89f698370d0460d4c7387064352638c8531e0931be73f8e7698c320dc763401d8046007262dc0371fc930e642b8f26981300d47504beb90b638ca2a0c54120fd1c7e308871e9477027c79f4a3793423aa2519c8571c1928be42b8f7a945721747a34a238c3e3a6a50dc59d1c85285e3ac8e5094271ce47914a0f8fc63f0a505c8591815281e3f4872e94070e7c81d49ff86063b8a4b8c1fd12e126de05f8fcc92df0184008800f0026257a490c79b21b11eee0308011001e004c4e146d998721b1a08dc0bf02351b1e030800f002600444d3442b80c22faa0a6c0111b1502e6310867d19fe17a2055c39708760dd2053c41f17bd02960df8c7e813721ac35f82cf21423d5a045c44506e9022607d839b06f1021e41a85ea80d3005c0b0406180c23182032c2cb058e09ba030c08b0112021c78c883f00c1018e0fe822280c30224043808b1e3201a40a680610ffe228c3cd806513fe02e451d83ad00c6283c42b8c7080c710d43dd406180d228dc05c8a3b1466223c5098061071e1b1c501406180ca27fc85b8069146602ac4068a2f10261e4471480a70112021c04586c71406018c42a88570856287c50787650a9e0acc51580611242033c06080f3141631cc8164063992e01a405c8a3b111e284c05287a70f4a28bc0558e2900ca27fc51b8c09014e1b64501880d10261e4437389b70136018c4b7886b1a020f841f78a0f11662d7415988df1172088c1ab839b14163c5c50b804719f21d948118a2b019608cc2f886f504e11b6603289ff029a288c4db809b0112021c4b7808b0186033c33e84db0bd6422c4608ead1a7e287a363c06513fe28dc85b8c09146602ac05387670ef60ec45158a170dba10ac64b886b07c22e2c26182030be211be0618356885728cc0528a17146e217c81040a98cfa21aa052ca3718120224043808b1e3202e451d8069111e284c51b80a721b2283c055880d102601944ff80a9014a02242158a0b08de0e145158b89192a080c50183b10526097451785d785661e42237ca3701561d9464b8a172042219a215c0b9147601944ff8445073631c41bb883101b603ec63b40ab815628dc604842a815702e451d80ab01521e6467b8826885702e451d8069111e284c03289ff01124364507846f141611142158a070736325c638837706ea21c441880db01f628bc6728a1b04ae175c2fd442b80ca27fc37380a9014a018c21583a519720a72237c14d144611bc316c67d10e111be05c8a3b00d2223c5098a37070a0d6405390d9141e02241f08a070856280c64a8a2b0fbe325c3938867045241d44198cec8857029c03289ff015202941d8829d18e2080c36c40a780d228dc03280b914761b9c0a68a23013625bc39887350e9a1d1c3a78a2b142e28cc5018d1118f63adc4478c3709f213cc5098245143611bc30a80ad0cfa21c47f78c9f1ade0fbc7414069946e01a43988747085501a651b806513fe02e451d80a9014e1b1c85b80690c5a0eb4507849b10ae366a034cc0914261b1c05c8a3b18b6280c1c7806513fe0224043808b18de0e6c5058c951456325c4338831106621545178a1f00d2323a64bc14d0cfa288a64ac14d144608cc6b688bf18e708cc8788589017228ec4db809b0112021c4b7808b10aa3b846398a1e98df1b1c86c8a0f017228ec62d8a03071e26dc04d8089010e25bc0458c71106220cc42a8a2f143e31bc5058069191e28ac11990f11ada16247708c72991f1fa439784d90d4a17dc50d40698452096c034836298df02e451d844506ea221401682290f8243c45154c5b8d8e01944ff83b118de0e1450590d918e2283c417864d18b5320612580fb06f131be36390d9141e31bc638c14d117e288a637c06513fe0ec40a68a230d8e02a405380a5105e20c441986f904060a4c1148c5b14160d9c06d813d026a18240618c9698b702940548293045202e451d8c8f088a28ac44287c121e131061218374935f005406b475188123252215c42b14651b1e05c8a3b0f3633ec519463f8cc60f6a316c3f318e112e6233846d05da0c8a1c6c7d9111e070e21a888480cb070c519806514561b7405c8a3b071a221c67d842b0e621ddc86186f6885702e451d86e7015602a441587d918810e360a68a230cfa070c51980b9147628dc1c68cfb111e339c50943af8192136c41885ea871b0534511862300ca28ac39a867d0dba026c4b78b890dee21c443384c5059620c442b85eb019222cc4958ce707e1070e0448087011632ec0e1814d144619f408680b914760224043808b0c9233cc42a86a5143d070e0a68a2300ca28ac399879b0dba315c50b867d0dee12f42628623096a3c2c4db80ab014a026c4b7852f09b233cc41885eb10e21c6406280c90d92316a032c14d144632fc51b81c3142e01943b68a030eca28cc3988623136e026c4b7867d0f360e3443384c5097a20bc41886f91f9e17ac064801c871b19f43cd83159b9617a2032ccbf0386285c05c8a3b021a1b9c68480648583006426a4065829a02ac05280650e4a2fcc279864909aa14da0e1c1c30dce02e451d806300ca141c21582c1146612e451b83af14260c54501876b0f7e28bc04580650fd21e3c6788724862b0e3418a43af8972)) (q (ReplayFast.packedGroup 6 0x1ce0308072931f01844c750f3859e417a876c0d9151a210458a50e38ba2174c5a550d580c20f641ed82ab02ae01ca868c7650fc2432e27b8728a18701840a6800f0026004401f8728a16f1b7439a86f699a30e946684d158c323452855c3a51d253c3603080131e19356603086a90d563562853cb29082a2b32848c6050211420e3a2883706cd41fe54d8233160905be1c2816ea0270184809505d85c60b841ab503b8b9a18542f586bf1e1205c408781c90196236c47a5011a1d6173430a867d1a96214c69d85e90bd61afc6be887b10d6158c08782f7059e31c27b1c6bd1ec63e22805c40902dd3c3e03080131e1d325603083790e5632543934ddb836e376a802c30b04a9400600b801509aa01c41124ff3906631827f3c61318b93f96429885516013f864298b289f9f2c545638af71aea293a7e6c7950f1e0c1c15a4fc380c20044007801312893dee20483851a2d3d3e18282b48e8b08cc3a287189e8f164c25885508a9700642a582b697371db45cd4f3f82020df2476cd290cd2173c3e188ec9a2306b46884f338f32436a719ce3318d22a3a793c75b0e4d34f6312874d1a793c8e0ab83dc9e3703644214c2581f6309263fc77b18fd3c5e1c58a769e2b226481b4e339c662a22785ccaf06f138ce719859511061e3c3548a810d3e3c165418ef58f32365a777c7c718b538ce44181b71c663c6453d8305088e29e45448ee38f223b1e3cc90d88a170d0442e850a9d030fb418e8464921b230446288cd11fe3804821416f90ae0f9c1a08d0121b228bc5ef83cd079615940b788c104ce07cc4864e778ef620b2719c43f087a3c626cec0ff0119350e0888a82922f245c5474d418cfa1e6469d4bf188422fc2689c341107534262c58f1a99cb107c53b4889883e0d041b5477981e202321d3c79b1a75036641f8a89107a2a1473b83a70b3a222406c8f1915061de4545879b1a762a3c3558d9c92d718f453c48898fda1fc43ee886d950e2a3c7e98a8a909b06d4424c1b706ed1de61d387c1107e2a243ec8e32874f20fc544883d150a33943cc879b0f1e1e444368a8b0b2a1de478c81b51112212453b8377109a0e8c1d38825112b0b4419d4849907e212454788951b7629e244ac83f151233943cc878f0b2a1de478c81b110da212454788531cee4172444c83f151233943cc878f0b2a1de478c81b5107a2a143cd8a8b10da21245478853109622541bb8a7b11ae29da3bcc83f107a2a2467287990f2225ac542879b1516212418182fb056229e4444863d0ef220944258294911320fc41e8a8519ca1e6c545879910da21245478a891126222267fc0610da2077c4cf882899cb20fc4248a8f10a639dc4334c47848e311a424ce77107e21244438885036e21b43cc8ce51e32357c6894cf190ae219a672c83f1cee1aa467f486d836e20fc544878f0f2216541828f18909320fc7408a831cee2a2c4248cd914f9212641f8e81150620f45428a8b0f3621240db886d0d523672436c83f107a3c64223843d10d9212641f883d1d0239dc4428847109233c46a18ce50d4a3422672c83d107e2a246728a8314fe3504305878f13de15cc2bb8ccf0a593b060df8e5899e320fc44288471d022a0c7a7872514fe13642e68cf09d53091414c40d9907e03647548a7f0d323c62759c2530e4d39de41f867d1ced3aa641f80d91d431a7453f4e81907e1a6c06c8a7e9cef2a0c33980d915021a4453f4e618b3210aa706c0610a9e151c0ab815f00e62dac047488980c220fc6768a791b763e0453b8a7b07460dd418182fd092612640c4898e81b320fc70680d9151e222434f86a10d2a221478c8a81088e10f444bc67314f2340453d40d9907e03645438fd31516225c3bb89cf14f9225e706883f01b22a1c7e98a8b112639dc7308e8110461e6444b8ea11e31225e34988969d4320fc3cc8697112d3a0641f8fd315160cc417f8a7b1d02208c3cc8e8319da436453c4e83907e2a22740c83f1fa62a2c17d88170f222a22730c5cd10561ddc7304e778b9a1714730ca7d0c1a317206cce0d107e173438580d911261d8c393872509b2166473086971e320bf441585c514fa18342fb4e61907e21cc2e685f3140a271454086b7032a19cc3ff8e4390a621ec43b865505ee161c62a40d9907e38342f9883d150a2a2c3cd8a8901b2225e86d8a8081b3214c41f86930d2e3c6441e8a8515161e6c43483e11c861e5c3c886630a8e153c1ee87bf14f201b417082dd21b229ec72889632002225c41f842b04a6125c0f080d92105394612782009c8720fc18182b1060a0bec3938a79108e213486c849314f538ce6a58a8e9c1b167441f8e0b151e1a8478c87f11511382e3e08d4a8e6f138c39b8bfc9b9729e41a08a769b3b365c5404d9b8c161af26c5c8571aa70d048174d43907e17342e78a7f0d4a2a026a0cc5319ee14b425885049a7f01b4347486d951629ec5418a8514f20f9c3cd867d10d934ce55c879b1565344e433885714f1344605f81609a1333fc7058a8a9a0f01840078e3a99ff219c42a8a8099f719f43398af499f30ab41ec4cf78b16159c2e44cf18c1617da677c24706e9079e0f381e9030e012c09d4ced80c20ac44d14ce58b32163c2ca852d13de15dc3c74cdf889633263f88884997f182c6664cbb8a0a32e629985350ade1352651c7990f1e387a64bc2ff0535) (ReplayFast.packedGroup 6 0xbfc414921b9c3e219a5b0c70116c2486c629879507ae19925b0c70116c136de007923496c3486c5b08db6a42f2cac90b8b1ca4732a741c58a4e9b6f314c0db92371436314c6db5237861a1e3a90dc701243548d643d8996a467003c2ca90aea46342bc4b9522f96321f0c590522d965a1a4c915c60f227d394e54b8e5314c93c0e7818974a453025c22751f5872e47d2913c013001e26aa912c0bf020d488e294856f0b8d487e007801aa4372d8490d91df036e1aa4911521ba436101c22391dca437486c90f8c53036e1aa46dbc6650026003c6db84d4a447004c910c00f12e54876592885b156d486e90d921ca3ff02f48ff521da43a487e20391d8a43b0c241868695096a1cc490e8d571c3e1bdc581867d1c7e219a90ed20f0e5d486e17f830d242620a4203888123b1486670f8868a42f3f4c59352158c4a2b72909c5290ade135a908c56f1051483e28e84ad09a5483610b82e48bff17fc28151f1863e2b1a8ecce2723dd2d868ec91f116c21c0c90681b70021483618491e5855a08025b0d1f123b2006425a8c5309a614740db9157002239240db8011055a10ac80b8b6123c947c638091f0a4170c341828790a3e3006426a8c5300de47c2904c8991051481e86c8ad0a3cb1cc48f251f1836e00548f852058c7a480e55e8ab524033f4c55c51ff830205828fecb3715c22bc43098b0aa3b31c048ec51fb827604f40c380d6a3f3173457751f7a31a2c1a83fd07f14d147d631e8ab6a3e7173455651d9a3b2025462980150032135403791f182c219928f7c87b164947b610191e59aae1bec58851d9a3b200648f291eb8eee1dbc26951e58e0247928f4d18d161947968ec8019096a1cc426a8c5309a601c42b787650ef6405c6ab8097080e19941eb86930d5216748f282010406479c8f1887aa3cf1bec58b51e584b610bc648c33b19213e868f18b211f422c928ecc0d923b1355e6ab8b10a3c3478457951e390a62c928ecc70123b147868498b0ca3bf101c8eed0b91649476635484b518a6405c35186930e6247628edc67d1605476670f8b2d23b22c1c33e85e9106a17346828ae8a3b32ca40888b089fa3219c33e8ac49d773f4441d84251d75475e5a58362a3ab1e948e9c2cf119d474603991cf8a8e26ca8e6c7910f5a267c8e5d0131e4547261848452a38f06b405f810aa38b01bc0388402a3871cd487851c18c42183c586869115e546fe20d841d168d46f610f91bb87560d5a8dcc69d0d32456600891589f7722647dd51b78ade15d436d51b58f361be28d9c43709313b8619c876705352e5e11990f10b1220cc770836706c6374427581a1172d46c63ed87dd1a0d46be414882305f60b443b9833aa35b329c2f485cf15c946ae26485312353159c25951a784263aa28d2c5d50c2a17da8d1c7250e5e1d8412a51a18fd22fca8cfc21b06ad3dae0e281c71ed54676497842ca33705c451d51998f36365a760cec108d5465e3b087269d0b050c7425195871e3a5a897c4f9225d464e1848254a323314c298518b8d5e462a8c7c0cf0181463633e85e8a3171ab40a65189911e22128c3c0f307814616129837d077e1814724518386e21cba8c0c8eb029145fe07d83a106f545f61238cdaa2f7112c2268012a2f30cb41495177889645d6123837ca2e71db439350cb8fe6432a5cdc24b173545c622680f706f545be2a7878e9e7f13fc01f43bf877e0df479f912d22ca00ea8b6c6290c4a291a1dfc44d077d45ae0e38b0ca2b7455c8ad516998f61caa8b3c7610e55454e2808439086e454a8b2c4ff0e5d458e1cf8bc2a2c310bc1ed515f84960e7c3b38c9518d5457617f8828a2b706dc2ce830d22b3003c0098996a2af16740db830d0021455621c842b072e10dc6838378a2a700448a05151818a00728a7c7ed0fd6341a8a6c7e10fc6341a8a5c82b10460b7419d514991fe23128a3c54f1f9945161cc8d86a2871fa44b9514189fe1404007803ea27f004c0078011138d44f63f28c7a87cb0f9472c513b87fe0792830c51320c2145a89cc3e106ad0cfe14d829905b20cfa89bc39919dd44d61c98043023d34961c98d24a2671c9c12986d8a2630b6419e512f8eda1ca2896c7f30fea341a71ec5e9096a38f2895c6690bd144a64208b16a24f0cbc413512585fa0cf2891c3a117f1448621f888499d31854429867d10d633a443d511f81123a4c702911d8d3210aa32dc6730cb5446e40f881305c944661ff83fd00e5445e114823301122a7288ac9e313fd444e8898a45070a2902889c39107162a4a888ca5307222b2a0f1c1e30db5366e3348d9a85730b5415c510f863e3dca7d4c85d1f2e443c5e98423145e21747d488cd1ff5443e42e887aa21b0134297416f881205ba885c2af0021442639787270ebe140a883c7f5110944161fb83f500e5440e3af86d8a20310bc1ba50ff94ca0e3c56050c7859e431a843c2cb210d43f61c08343045640ca87dc3d71e9d43e63ed87dd001d43de3c78795060e1f6c7874ba78ca2385c5d350f596d629ac3a18b0e96d71cd43a78a6c80c301845b54fed80c23fb2004c061001138ee0308e3a9bb301846ec4da980c236a25b4c06116d127ee03089fa93a701844e949b380c226ca008c0610021003e030800e8027018400947b580c21ed24d1c0611345267e030899e809b0184026404f80c2013a5c1c0611705))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc463090171aae4a0c8f184ba98c326e40478091011a4a1246ac70109aa155c0b084d313ae42bc25a87310d221a5c967877b0d2a23548f68c609c4749741be839b1c45318639884b502c2275c857870109aa155c3488697259e134c3bd869511aa1a548f186970d2242bc3988b11164a1a4c4b98011238a093457685cd1aae2c8c576860f0df64a845eb80230dee2a847c78a2d16321e9c6bc8b41119d23561e18651202e43dc4dc895f12b200bc48e891f132e271c36e88532476183c2e686fb0d0e17b410588c500be230441d894711aa0e7463052cf82c2275c34b8701215e1e0434a83b704261a4c8e282411ebd48163078aeaa3cb2cb483251c5a3ca0042715c7d923a133d63c792950ff5275e3808c528a57025c71543b7811e02440468f5e8753094c1ba41618e020edc0b084d30eee1df43b491c5240a47140b0870109a61da43bb84d500de314c62283b716c212d439883a90a56341467a8a788a570e8c96743a9a38a058438084d30ed21df43bb852b09aa01bc6299213188a0edc5b0884f13ae0ea4967c3771a2219928e2c83f02c133d65458a871d5e29da4ebcab7150e296c53d89d714ed213e94a90a319e90ea642783a903c51d763ae876909a50ede5b081610d2a12d438084d509a601bc03887770efa1a94967888b107e22148e286ab20ae124c24b83b703c94b3e34a92cf25a320fc9688ab11ade2ab2968c857258d4b3e34a883f0cfa2a0a966c67d161105863808160a597389c43552c99c4e4b1e43592c5a48629e2961c0f71a0d49ce42d8f811d9621da094c37502520df27dfd2731f7e187456952c182ea11b295fd1fd20c94af60a68d0706f54aee05f803a9dbb3b7455e52b98cfa2ac295bcab5081e2b2295ac41515514a469488876a35f46bc3c852b39eaa233a147cbb9051e125a958c2a5255f0ca4172526d86820e2493652ada21608025e3c03b007a2f1a851c54d21453b2e7658acca55709346c442c9900e0b244015245a48a2bc43088a569bbf215c92183cb081229ea0c1c1831bbd46368c68fd4a0cb2bb48328b0692d306344b452a980da055404782b4a54f39fc51052a58cfa2b9a951c493092e0ed40d25149a2920832950c5ed02f217a28f8d1f114d54a7e1a08aa4934f1b1c72489a6a53b03a462d507795e62a9c83b8a58817702ec01d529b97d62ada94cd22f10ed4a5e33e8b04a52b1e3c1838794a5270c0c3974deb95662d4454e41619bd60582948d28d0f864a3e5518dbb15714a3655a8dbb153d3d7e007928c9a0b2c5c7af8d04a51b25bc0088d3722b137ae62284d518a601bc0388deaa51709041005285801e25bc0088959003649f63cd90b6a4f721c443588571a6548963f882a50f21056e0ad808c9c7737bc01686ab10fe281c3c883030d8d355615289fe8977387c93d416189762d84622816124fa4a1434b86930d223554332926b244a38ea942d27d25094a268ba8b24a50b311425a84d509a6314c907884300de14ac3328d110c0e4a1293ece3f24f94896123837506fa0e94912451d8fea0924397416189761e1428e852b0f022d84398928302c14a1e7258e4882c312d426a8c53108601bc3328f411a22181c59292850d2605849379264a50b2c9470f8e3f156e49648f790d90cfa107c5628bbf15354a0e35291f79c3e12d434a8b2d24b2476c37b883523ed4a067e98aa2a4ff3f4c566527d9c3e12d439884d30eda355c34a927ba4361bdc8ed527995521054548527583b23b62936c41f16c9134688587908977311426884bb24a601bc03885691bd7199471880151f9912ee2688b6109761d946f58c531e8143e67a08547012643e40da8697018249b464850f982a2056c93680729bd749d43e087dd21f21f6c63d91b100223c3c4b7895906fa37ac77c518786fa0dd48c3803aa4ef08cc8e14f6fa43a199225dcf6f09761e0a93acc530f1d49b6764808ca4bb0ddc1ba803b049a341a90ec1b123fd134692e926d09a214a462286970d262c946aa84d50cca01bc90e816122ea2264198925f983a20a28bad25f23b9134692e926d188a2d84268806f22ea49aa939ca490c32291a938c7e3066248228bac6931aaa1a5c93887830cca34448ba8160a4e31994688816124df094c1be4e3b801e38ec0a6837ca4db49745b084d30a56147429487650ef649ac62284d518a6199403780711c6234440d880150c0e1ad404b859d04ae32448fa837aa4d7499459252699616188c52b5267955618ac5585265a3ba2a8420f8ab6a4c72acc2078ac6a4bf2adc2078acaa4bb134c294869524ba223c92f87e724c30cc4414525f8d521aac9104161801e058292ec4b524b72c8c6b3923781722c1a91ac30505fe0b925b0cb61246a482c5a281b7246d4966576923b164548d691a8b61036e477c92ac44724a9495e1558794a4ab1aa40094d05962e341459452538ee61dec2684b6196c249463808c44a49f06cc68352358e0248d2926c65f0f1e16743fd524b87122d92924c68b00e548fe04a923ea48f2ab40728a42a48b18a43078a48a46f16740095235a46a2d8432f9237036e311400c8a1b002537e61548df90021490e1f38a7aa4832acc6808ac6a2bb0c348ae523f812e1152910c0130022488291acb61188a484c2038e3f246a47ba91ecd6710d548ee2e6860f0bd148d671f8667036e220444186a90026) (q (ReplayFast.packedGroup 6 0x2b6a8fbd1f523da2cb425a9064a3eb47b40898667096a1a4492c51eda0ae0064089865f0aea2d6c85192951c62004c8f68d3f1f9947b615580730322376a82bd2510225222e445849720ae22128f5c7691f4143e635186a700253af62ce87f89c631a4c34b80129acf19f454d497f8cfa2c1a306c3d905f6124a25dd105097601ca113c331092d044e1138113095e058474143d58c1a1844523428f86720e7c2484227822612bc3988161051e1a9434a822707aa47da113c28f0d2a1aa49118113095e3d040098161044e12d496c925a851f044c2578665044e05847b78f4116c21c0475e828f1c3e258e71f8d6710d10a3e00b8e3102fe01b44bf8019051e088c5928a8925360e5c1ab428f92c6226c14749638d26004c19689629d7b2d840898227095e3d040b08665002e25fc718817f0e022ee49444cf987ce2b425dccebd177233e43bd90f899f32ee467c876721f32c948fa92649d7b226434984970662004a67cc7830672258e248839f24d5235618183070e5d211e06d8cb4844f044c25781610e62089c352869507aa47dc08984af0cca055c0b082270d4a1a547a086a9002612d44238765257d211e1ea84b50e62355c8f6820311aa132442348d580e60a8c19582e52026210a1eac4b509964afa113c113095e058433281571e822d848f1822707aa1c044b18cf909921e14421914511aa2c9267cc4b50e0248dc0098b6100e60a8c421901307b1258e3808da3096a055c380923700262d843ae807309921e14196896315120eac6d7849292c7226c95144bb85464aba1eac227022612bc0b08fa0844f044c25781611e8219945b08227101a207c25d8cf907aa3af41f989629d7b1d6c4214963913e1a4c4b1801299f312ec3b2875b101a12b400c8b6107b2135c0389293056d31865528415159d2cee56388d7153925ce3e889551ef912ee0ab84bb12e62c8c421901307e6132475e497389961334882897289772d8459d8b2307b212ec63084c90f0633e475ec89f0d221c0a67cc899183e06e467c4e238c4a2b5a67ccb07242a425a630c4b500e60a8c00986a30d2648b48324b3b8976210a4b9c89f0d22211e591870395ba2c645769215199912ee25a87030996133496b807300260a8c88d4227822612bc0b0866502ae3d042568b6109761d9c4b9822720260fe41f9856f108e1f8c41482fd0e5d275e59d838507122982423c013067614a2113c3d9108e0bec11348478032211c15b49738e02210a4b1c30f04a60eda423c0130a521fde16883d88977044c25786651e820584380815716c212ec3fb84c900e6404c1ec82a305a214a400947f7a3c62d843c187f700260cbc11383d920262c942b7925e8fef12d496b475d85460f62294c58f0b3a20a225dc113095e058454443b79c462c92113c2a3060e484403941619e82428c94a8012822705844b183b71d7a3d04294811316c248c425d86a9002225cc380875d108e1fdc16f84d30efa089a4b9c8871abd12ee29483b70eba12ec7d04963876e14a40b08b611d7a42bc7a089630d5225cc67c801092c73af47a091eb246236c41ec82ad002216642ce872f1f410ede1db816113ae4b7a25dd1eb0a510ede5b081611b4a12d41db86950d4a4b6c25d463f8e3220d47f343b7a5a62d840b08da50a5218fc857875d076d14a694192cf02c22d84380852912c612d496f856921f24b7496d8c6092c74b3c380852916c2058494190f9096a258c8578c6092c72d8431f81608a53058494192e30a52494c2b492de8a534b8c5b08161250643e438092cf02261e0c2948962a1f3405c3318e3a92c74b7c2b490f925b6258a87cd2df0cc60f7c15582b10f1a01cc1fb818d12c643e491952e3a5064b4e0b08b611b4a4a0c0b08b6125a61f6431f878ea5a74b4c2b490d4a5bb4b7c3318e3b07be0aac1588073031a0edc96e9232a5c318fc67a52d3a15e4b4c3c752df8cca0f543ca52dd836a030296dc6ab02be2dc491952378d4648da96cc7e7111e498296bc6a30d264afa918cebd24614b3e0b08b61250637bc01592cf0566004496ac15d07bd4b3e380816102264b3c4b152d39c16265a967cc53215d4ace8ac8ef9181a1eea942c5990b3a1cba941c113151148de34991e48fef22143548e4b0fed483e8538aa2a31b2b2420a8a9e9c770acc1ef4e23a3ba25ee55084151595235655088d71595044e928883f022512ee4dd9093138d044e380920f09a605845b089d7215e12d425d87650226388c4bd90171c76479435188d49c770254049815d0ff20f7c0ff872e92f7256400d89bb12f6265a711c70109a612ec3b2920f16c21cc43528e3b23ed044e38084bb02c22d844eb90af0d2e044c349897311ab004412782ad238a0d4c1ec411382c22d844eb86970d22134c3b6876509aa155c90790af096a1cc46f78e3b202e00ac89f89970f1e1e544dc803d129e00bc48e891f0036173430788530f820a7c71192a1137e2f5c0898d79256512ee38084d50aae05842698b6113ae42bc25a873111aa12ec3bd918d202e4a0c7a086a3246d4a0e25a90af09aa155c8c6901723c948de00882ad246e0f628f6c6fb23d948de1f09237164547b65968ae923b6329a8c6c9b9129e257c0478959005e247c048808d13761b74310867d231a1bec41885d10ba6007487bc5f102ee21aa25dc8d50e0205844eb90af096a) (ReplayFast.packedGroup 6 0x27a451485070ffe3aac564880b160a4a5c3108d7d022221dc43d8ecf0f4a4bc63d382f725e1202e429889926261e6440b880b10f6371467f8c62a62722642e288530d2e1a4c43b896f0f824982755c8531d562ad443d840721aa404c5435311801e3c3a97dc5810e291c3e2a385c10af503b65c792ed0f06141c3ff80ed133a28944f288530e1e2c0c8ed86211afa0444435887718161af416787cf0abe4bc2387c8530b8a4c2c97d8ac71132171498589e5144a267443b8c0b10f61f043e791750d16077c3488ed915d218242e684290e1e17da97dc8531d562acc43d840721aa404c54240ed971e1e0c28387ff0e6203b44bc89c11402214c97d8a690c4235f497b81111682302c3d392f0a5f7214c36e92fb140227044bc88770f9a1f3c43d86910852299297dca01138225e442988a190ee1f343e79309262103b60769307114140b65198e869143214c4504b97972e40b28e7c9490b5d228643b87c125da228403791ce91431cc40769313263221dc3e692ed10f6101c36e92f517524bdc50992eb15064bec5588e870d0e228298cc6dd17524bd45629315a5ee4baa989c0ed0e624c1c98950898c422882648cc9110520bec3c940ed8dba2e3c97687830b8a4c2c844837f071e0e241c986910d2e1a4c42980ed262a2842076c0ed262b22642e2887710f61f0420391750d16077c76c84990c820cc44b040ed93a22b043dd860f0b9a2f5c1738cb3107621ec0d088d1016e239c0765089a5da2e3c3c185c526161cc434886970d2642249898853262945d64cf9174a5f7446497d8b52a62f1f74198843119fe125a98ad3010dba4bd45d48877181621ec3e0840708522b0489f8899066233fc24b911914fd422604e80a1143209cc429860f0b9a422443b531390a6284c98952fb87b2055c97d5313a6021b7497a8ba918164c4643d930fa5ee40f2986c1c70c5e317c362855b216d0bb67698de705da0bcc1374c83840e1bd42f885e902ee320a985c7ad02264be25b0c4c50d0a2d82984c7a707da371294cc39709ea13c48aa9298a60f028c04f8993944218844c953058d064c0e1f7886aa60308c43e790f0a5ff404c86a52fd8aca1bda97dc2ab00e54be63d685470d1215ea321c3ef0c8621aa97bc7a5216e158469d52f5806e00d438c52f38c52048286bc31921ad4bb65c7873125d94bc602f8b5d129a2d1c2d790a10d85338639884b519c2044a976ca6f16322c446ab92eca5df0b4c03152eda3c621ec43b87cf181626944f68a2d14264b9c81e92eb160e28b44f689a5181621ec43b87cf14264b9c81e869115da10a665a860f199617340d080b70bee0d740428c5b125e0d1c21452eb8c42044433e8d7d1e4243cc435503d89b640f2974c687209221aa973c4c50f4a1bda972c42f07b14b8e5358b7f15394b8606d8bbea5bf036c09052dd89e200fa96dd15506ed4b5e3128aaa947b0e3c1c88a3c9b6f0dfc6db8e56a5a72ae45a88aa2971f2e3c91152d18d0e1a1446052999c324972949c0f300752e3e4208b8e9b6f034c1ab4d918dc61c525c7cb8f1b6e389c77b88769a3318642718d191b212e3e9118841171d339604689c3011e0e5c95e4b8f971e2a32622c8b5129a4a4a5c7cdb7188a1eac3b887730e62389c94c8a7919ca2a1c52d8b8f0f821e449678a7d1c6629fc271837d01b626d2967c1ff1b114afe30c8ccc971f379c2038423081e28144be8a7d14f629fc2718619171e302c6c8871b0dc6036c1148c0906f6037c1d08a3e99cb2a1c52d8e6b1b9633945b28a76a56723447f5c6e51fd54a6694c8a78a55f0e4c51f4f5d84623d7294cc6910c794a4e28985150ab616c2944ca5f07122a426dbc6ff1b6d4a0e332878b07b9483e43d8877241e1f0c8c6522fa45e21e2932c3f505ae0f6292fc89b093531866308b2aa4b719f458645538aa642ba929c67d15ad49363f38331061d49262218441002136de6db8c45249a428c924920b036e4562928d20b036e3c32926cc451b6e428c67a865f0a9e492490581b712de48cc0088d36a493428c67a854f0cbe151c96e92e0a46f13c42595231a3c64a626dbcdb7244721045474db7988a1dc43b991ed24460aac15982571b6e1a5c6ed83e123da40c4429886b10ee199c3e092df23a2151c1fb85c7192136de81891ed24460acc15580131a0e352c42987c11b6e1e3c8e884070cc60f6c1be83f72565488e70587909e1b003c78651f786fa26fa8fac689249147b690587dd19d9089e2188226813721ec43b82f7254e27b44d28add160e19f404d8110864b233448983249a7f01c469f4e238c42388a8f5c3db07ba0c1415b51759f6a01ca7d0c15f16a538d68288aec988b21045444bb98f4a34ea5b0d23b15d5222e71a8edc8edf2aec6808ace8ed33c3491d913e8e030b543ca41139772044c32f876f11161a9435187010ed233d47d04701822615d438084d6911731145b08bb90d2a1dbc08986610aea199c25a868f00da062c0c8870109ae1df444583db25a131163b78bb9022615d43808c450a56135c3b4924d1d053116380876f1772044c32f8575188a38c426b929523d51dbe5dc81130aea1dbc3bb84d6a0af2ac46808ac4977347b40898667096a47d45dc91e50d4a478c380921a9773044c2ba91f50d1e06440c591ed20ae19845b091f70d4a1a9c3808b2507b62ee48ba52118c4a))) (q (q (ReplayFast.packedGroup 6 0x40ec76583a796362c3c94b83a69d97479c3988fd310a627c46058ecaa0771ae40068b8f242e1dfc28387310d2246ec58d8b0f20762b228ddd1bb23cf3f4c58951bb8dba026c97a925110a63b2e5d486dd10ee21ec76587c30f9e28c47d0930ea077214c3cd89a114522bac2e6860f17ae37147c5880908b221ea641ca431a02291204dcfd315dd00365c7809b162e2c7c36e8b2b001a1dec5718c83161a40ec315867d09864334810886b0be2080c1f080c323762a3a81dc09b001a1dec5718b8f162e1cc458f86dd1906322c5688b2b161a18ac4d88a390cfa396c2618ce71fde23148f485f111ba39962e980ca9907026c006877b15c62cac58f8691257e2bca006c09b171e2cac3c18a751cca389c55e903b001a2c3455e8e270cfa320c965400d962e1cc434886930d2e17148ac934b15e62c7c4fc89b1147219448e08edf0dba20ec50992e7216e0d248f384bd10de0fac006503b8136399455e8e27171e1e0c2838b17163e2cac3ff873115a20f9c96588690f4e4d243488af3157a389c58f89f9136228e432891c11dbe479a732c09b14ea39949758b0d171e026c58b8b1f0dba2cac39891c10cfa338435f8b25151e0fcc6ed903b02ae057c4cf932f2666265a81dc3f31bb6115c8b083db154e101c2188389046645641b486a3033240ec57952eb9cca026c5c787830d261a5c44c85c522b20cc49758a8ea6970cc43cc8b250fba4822975c6930d2e45642188b17163e1b7439883f30c1a4bac1cb84d91c5939965c787830a0e026c53a8b17163e2cac3ff873115a2284c7329349961a1b744d88a3923824b9c33e8e5b0d7a2d744a585af0b064bea732c6930d2e4564592930b151e404c98582b107ba472c33181571cc9479e36e883b068e0d2497386871182250c88d839d1149320e5868731165628cc58b8b1f0dba4b9c4d88a3907d2230449d88670c4227e43c18a750a0e320c8f384bd190e08b41a38f7117f640bc2c485cd09d5321e7568c8711494c8e3d69322a23712f42ef883b06920d1c45242a7854e085c88d534585560f729a0c2fb10514cfe18283daa63f0cc43ee8cfea5d7125c36681e1009a3384297503d80263f52732c99f0fba39925bed1050862125a4dcc3ab04360a4a076c39f188238645e3409b93722c8c39880ed0ef626e45c7809b16222c648f18add18162bb430c84e31b02036c5d48a2317f621ec7b28b7d0452101c550837b07322a22816c1750971026e4dc80ed0ef6026a7d0c7a70df20b2c6e2409ba3c64854348809a9f073e0c53c4a238146027450c84e30a2926e65c780ed14462c7458a8a8d13721b7455d873110a6302c973933d10a628d44fa89ad10f63e04203902d159e4d0458549b98e621dec57088530dba302c2618b8b25ce1bdc166879910a628d44fa89ad10ee21ec3e087cf080e40f44dc8fa1159d288e5c78a2310853d5e64588351b71288e98f8e27171e03b43bd8a23267e28a44f489a115b62ad4312933d10ee21ec20382f7256e108c9a09297160a3d5c9654a238ef6267451289e515b22acc43d8f81080e498c9a08b0314464baa9a0d30b26854cfe98f8e2701da1dec39886dd2682302c99f8e2317522d0497a92a726894d1e99e902ca68b21ec97b86dd18ce1e9c98792eb268e2ac299fd341263e389c076877b0e624c2c99f807302ce302c43b887b0f9e101c9a186dd0c4a130c866802325ee319c7de92f50f4e3a1c9a2533f857e389c605887710f61f3c203933f268a3e044e88a1113124bdc9a3ce870d0e0fac9655345930a2734506930f15514cfe19a933ea6831b7498f8e2701da1dec3988aab26824c2c7c0887b157e101c9a1c3390756226488c8492a617170c9855341942a27544c6925315ae340497392eaa67f0eac1fe889909254c7e42980ed22de21dc43d87c1080e4c7c97f4bb98d022ee28b7c7af22dd4cf63d383e91b894cee3128abea673319c56e53379172252c0229060a66740c49998010a66b080c23751478032451a999c7dd09a14cc644c8bb6a65f153c2598ca51365084610882a905c94cb61da81e109354cae2a789e2a6532ad46808ac8a64f2aac6808abea64b25140468091007200f4680829307561eea991c547202d4c8633e89baa63f01bc8e851cba39601ca97cd1ed00214a0e2e192f8a2df0fe419a82ab1923086c17240ed81da2c8c07692831922205c4098799133e45bc55d90d9159e077c5468abb07fe323498ecdbb15494a0e0768b2301da32443d7899f0f5a1e648b7815723ea2a348099282a2df04445854c9181da324459149b993a645bc4dc4c9199222e3c421531ba02e3694989c5472209498620b903ca4a31f342748714992303b45c78b15163a29cc3c18731192249449308abb10a6302c9895319872e0dd2989ca130dba2c2c9738853146a27d44d6902d10f54bb61148374a4c30fcc93092ff16a60f642a392ed02ba0ac48188012a4c340c421884331e1949462e288990d2e1a4c78687dd24c132465678c911f022aea648c85324a231a497f80710a8e170460e889f19214bc622184411e1949462e2930b25fe1a4c92852eda02e057c4dc520d85524832755d10521a9202e04f80a108d503b69768b8f0f0603b458789a113d228a428387ff10a6202c2ab87ad0a8e1704089857b2616199c58286211afa044443b887b1d9e4bc2405c8531342) (ReplayFast.packedGroup 6 0x3cc60318eef001a10fc21e86a91e193c3e4cf90309ddf003434a80631d972c2c55d8f85159d253e333866480c7018c588800d0d2a00344a786a500c61cc46ab87ff163228b44d28aed160e25fc832870325ce17342f584c30ef62e4c5378a130d7e42f435e49f3871208cc1a089f2944728a45118a149bc7202c5084d178e320d7c41d4ce1956a2ab455591f318b92e5e2258884929f1a9459647699c7e25fc91e4521876a12621a9c44713a6023a146c00f0026270a130c06f00e238aa0f4ca8326524b1c4188fe682c3153c0b040639086003467085211026205c4cf87af0f5a1a9459681e90d560ffc031877b07562edc2498187087a0d5c10986a9001e004c1a9406384c21f64355828d21be088c03187970a9a0044387c43d24990a361ff86ab08ee22143548db7080e10f40078f0f1f8625bc7988ef884c310d497f41e9801a33843ec852110261a9459687ad0f5e267c3cc82610ef6191c387876913760f840f482130d522214355842b255907a64a786a51e4622147a786ab196a036c14681e920ce064a146c3b1051a04ea4a7c0d11ede153c4e34815a4a64c9a3b4c7af10261f6444286a90d56197c3cb910b1e9d0a3614683568e1f1dec0ab92ff23962dc415984490d4a1aa492a800f06a744fc4b78ccd12cd0986398800d19c21f6429088130d4a1eb43d7899f102a1e643c1850704c21da44a7801909aa26ec1f08353009a19245cb435381a60d4c38749bb90e221a442b92b88e1f0d5c1bf839b0e1e221495c840721b23bbc56443538406018c3cb83530d4a2cb43318193037226ec5d4c6bf20ad26ee95c91db21b22e24564494f8d4a253c0268649137613545cbc52f0d5214124a7c94f1377153c3cb8f4f11091da63ec876900c6197c3cb494f81a6271c0aa80c101b603d465a8f228ed31f64333818f03220d5c1bf870f0736337c44286a9190645ec226911a8e1f4ca492088670dba2ea485b885725ea283452f8a91097a2e5a130c7ad0f5e267c1fd815725fe472c5b882b304c211243ff86670d521a9492a922d0f76003c89f896f1faa1af44ac894f0ed2327c2ad85cd1bc51486670800d0fb226ec44786ab266614843bd833910521c3c037881d8d52171a387c38d1a2d14860068ce11376044c76587830e1e44642909139009a0e3403691470fb220743c8513980da0eb406981db227114864dd81131d961e0c387800d111e33843ec917500e6167c2dd85211d921a9459689e7111e4484442843d001e3f5499086bc9377338400687d9137645e403691470f2248943bd8e23257e47a64e380d12552271c06086a523d1489600687d90f2226ec8bc806d228e044c6709225257e01343c1806d103b3d3c40e5225a2f201b400687d90f2226ec8a38ce1244a4afe3559332a44b034c03682b52552023c35280c1165a47a606d8cb31e474a945608d011559207600688850d4a38e440e8f22a2f326ec670800d22f2345e71587d91d92086c19a90310f1e48942a78d1726424c928bcc00d0fb2044c76587830e1e01cc76489bb19c240c43c792250a9e271c68bc6ab001d270e4a28d011385271e4a289c3264234024ddcecb19c200343ec917900de059c03683fb02ae4bfc8e58b7117ea101c224878f056648cc2a6854f1376257c017891d123e270c4ac89bf264218843528385138e1da42e684c5097a3fbc5c988c51fe6345a8bcc00d0fb238ac15591cca273223c5db8357092a088c21f9332a2371eec6738fd4a18b03d401d4f238c9214ba777ca9315523cc45304ecb801a1f6432f878e9bc739fc4e58a1317263d8a670c69500190bae3e390f105d620125adc8010d7910a6155842916b6265a5c7c199039511be541862f147d10a615590c4874f0c0c0ff825c84c3055c6f18f22813319041d880d303ba3792006cb8f001a1e0439883a7013209845478b0d16522c5c58f86dd242e0eac33e862119e646d44188e27040617ac1f9846e84c30e9c5688a8f074e0264586800d242e10a41308a5888530e9c04c8b0d171e2c5c0068b29242e1e041d884288eff030c89c44298f362c7c5ed82030cfa1884708886707c220c41d7cb7b06ad02661d38a8f074e1a445798b8f162e2c7c0068b2917b61cc4682879b0dba27e44d88a39242e1dfc3c0809908ae45e452c83af1062389c34986971c0645645538431226d0ebe4338561085102661d3869115e62e3c58b8b1f001a2ca45ed86dd19c21ae43cd89f9136228e490b877f0a0e1e043988ad11dbe183c9738b93013229641d78cb30bee038c06f8ecb1a4e08247774ecb91822d74466894b0f8e16b440143af8d0e0eba04cc3b10c82012c65985f701b6136404c813c9b83101c6e0442990d2219c165868720be446c46043a7971e0e9c429800d16262ed458743a7971e003490b8ecb085247a47e983a6a3d33f845848457163627c44d48a312629479e7e98b08885300345c7842916263e867e98b0e96c318a4527442988522a1c5c7800d0f023b2c214877f242e2c6c3cd869115d6214c39888671b8a21dc43d817b0f961f248bc8a5115d626844f48a2916c232d40d080df146e2d1c7748fa0a2f30eac0f086410096211c09e4d358b5a34d2120c24122f110a6765800d242e214c22b8731168221ec60586911fa627c44d48a3110a61b74214809aa3771e8481dc6811a753b2e5c7800d242e)) (q (ReplayFast.packedGroup 6 0x4ede5918b0719d62b729dac4f30a594ece225926ea20f112c88353b18d521aac0094c978f362a72227c8b1089e10ac64b53ab8ec64eaa7cec7ed1f394ebe64a8d86a00f2ab48f98a91200e290a9d6c7ed0f2d4eae3ef90c2a7531fd404784f30e49450e8a186c6a74f13f43924dff84a61ca22a9cdfd1bfe154a607c303181d3f760498fdca74b312400853a38b324e862ce8724a73f38ec544539d8cc60f7a7eecfdd07bd4e6e18082fd0e4d4e6618183070e4d0f561ea8ca6a72f0aac3d78790a72b379c54753938e46209a6fec06f1bf9164e2cb859319394e469c4842b17061c9a3fcc30d0ff12d3627e8b4ca71f3d44576538d9d9a2b729c5cf5115d14e263958c7b0e494e1e2cb85930e49166e393859b0e552dbe2e68b6ea36346c44cf8792a70b2ca469c8b16a7072b04549900914894e0614f830ea6ff0cec16882db07b14df61708224a6f7077c0c95379855637643ca53778b9a2a5a04dc09b15d54dd65288fd314a949fe93f8ac8a5032a9c9408a9ea6e72ca43cd8b16a6e301bc03687bea6df26944f68a2d119d4db64ce89e5144a233a99fc32f1907091c14d4ba98cfa320c0e38ba8a1f34cfc1ee507b8a9e43e43ee907aa6d72b1446b8a9aa6d3040c683536792fe21aa9b2c32f05354d8e4a685ae8c47017c49c84c68c3f187c3118a46a6c30c0c18483d8a6bf14d4299856f0b914ad61b28e8f256933be2208ceea6bb0e0452d433f88820cfa202c2e30809308e07d8c22a6b715dc26b5359a44a352a9aac54d0cc94c8e1599355239a1f6c008815d07ba4c8c8095357819e03c406053558fba0ac48e64b818f7e487c5c050afa02601cc0ab91ea932f42bc4cb4d4d829a341c6a68ef89fbb3f7415b4d9189ce36429a9c41118b54d4618b880486a70d4c0af8b7086a71fc415883530a9e1e5a9a7cd3f243d4d3622387f119d94d2e43d8877080e1f044e953159aae20ea985c49b05fe125294ec0eb253944e619887dd262a126c88c930b1b9141964cf92089d9703647658b2b15762a344208b2d163a2c5457885cd10b6302c58589f5146a26b443d8e75268d3b2e76580d9151a2aec4208b1510ae4d2c44786a91ab244e4832534b96161aec5934fd1853a0a6417e825c9d9703647654c2b949e32c454e489390ae43647e8477791261ddc2e28c2aa69320ac6b2cd651049332621e8cc8a65f29646588aa6a64f337c55b4967801e004c0088966a64b1eac90545738ae617226f6c6410b8a37b27b1c0211ec53fee5178ffa9a331d0468c4285a26e0a1200fc09f003d38362258e0ca26b18c489a52618eb2349232dc5cf0cb541ce1fd9072a47b1fa4352802d0d5a1abc215872f0d8e0c143cb920b0ada3d1a8ebc36501d603a48eb490d9dae243208bc739022d3c8673f8f209ec739fc7b1518590a649827c5c0a31f153c963188f24a02333a48084ffb90ae3fea4f9c74313e50a161d88284a2eb38fc91e4e019dae38027eac39722e90bae39982ea9ed726147ea432581420c92306c4310c193d7e0098f5e803f007c7b54e0d8fea461267fc78b1c191b4e3698cfe98ef1ab463b50838466420a030c2b300c14c7e39a8b408b53182c2d442358dca08d2678c01319e14c56369931ea6031ce49804db79b6e39aa672c09119c9447e1cd911ea36b1d1c8da465b90aa196a5b4c25316d10d4e3f8835293730ccc4dc46138c263482612c63b184936a61298da891170f0c4454fbf908a3efa2ffc5990bfd46e634d91b88a97025c2a5515b90e6389a441c88322b5260e25789829fdb0b8c7f6530f96ba23045a382351149323e1da8c8ea5fb027c050846ca5f306fc35f42358f8e08d438b52eb8f8e099c38b52cf8f8a2d1a963cc01158d42d626c90b4829723ac0a552bf87c24b2a644c5d919114af61018356a55b4a544b88794a55310241a0838316e5497642b88bea3cf2c148f38b0c81ab4a5c99440bd817a060406a52559a022b42926c5790ae220b28fdcd07001e47ea916d1db248148a6184825ca44b2c4c3e18b16a43f15e43df4deb9bd62c5a900c011243d47a62618ae2a35f480455e5187907e2a3a8bdc1fb007945e62e68a64a2eb455492e5139887a10fc786511b95da2dcc529510d95960e1455048b1812a48a2174c46508ce0ba40cb88b0a17b158497e50678736041a7fcc64922193f56506905e9ef715344f7440186823dea142d2bd01ee0a1216ac98f05aa1002798c99d144a2c4c5598ac702de2a72777c1a9036604f2715d24110ce21ac699879b07ce2b326efce1f12fe219a6e5c1770bd533c600780111ff22562670c3ab04260d5a666c2cb20bd2d8e58d8b0f156a4a5c3cd8cf0966f47e46898aa2938f05dc82f481d8a8e2d8a40ac3330921098655c90d9159907a6333886680c7018c0f48b1d001a1dc4352869523fa2bc46668ae083d3018c3b8800d03d21aa435586a50d2a1c0c3b887ab1e624be4009913f1faa003c4b78cbf12cd07a6006869500c61dc435286ab0d5207a438187d90f56098440e879109a246bc7da92d9056907a600680630ee21a943b98813111e203444087030d2a1a9459b86ab0d521e443c784d1053e4b3c2a789c7001e0a9440a8f2319c238ac8f481e9230e372c6ef8d6680c73bbc031800d1ab22c8c798d1ed133e055c5b842a787f20a9a777c063001a3bbc7988d59001a223c832c7e71109) (ReplayFast.packedGroup 6 0x3f0c7c287bb1faa3c62031c96f0022003c01f891f123a00bc01c8ddf046a006c031860b0b9a273c2f48967096a3a7c29842358c16173439d8ceb0bd239149ec8c9f196a3d446588f090d7e03ac274817114762f3411a8e7c9bbf25bc3058011001e00fc48f891d005e173401c85eb212632d44e78f511e12396c35e92f9096a39149ec896709d2167c298873100c6006c5e68e7d098e08d474e4c0f9e322ecc9884bcd81d213a427380eb16961cec30585cd0dba39d488687c721e1100e087840291b7053428eca072441100e9d886ab0d521006007801122850d4e6798ac6849b00cc6a7410f81b2043a0cbc76b1f39043e20187f106a61a94126819708ee14741268403032e0d641a986a508023b2c22b8b2d05ce236c33e85cd16aa215c64f8f51196a3e3c98386bf156a3c242748199021e353a46dccb501b6300c541419788060d4c3528401049a10f459687f105ce2f345738aad254a2a5c42b819711b62bba0cbc34110ae27644c88d7d10ce28bc35e86bf0f3239643c8841d032e0a7c1e84bcd88060d4c35284011d9609345968bcd08ae0b9c33e8c0f10ae2d5633e85cd1afa327c7a88cb51f1e1af435f858116a9303e2e689cd156a2a4464f8f51196a32c435f84e901d6466a5e6c40306a61a942008ecb165a0b9c582899914423f5c54d8ab1068226ee2e6883b0dca3d4494e8cb491b7223c1988063104a20ac3cc859f181d1006201824d06a64eec2008b0b164e19f455d885710ce1c0e3cd90ec880309349dd84030d4a0d4c200851d955a2bbc952885719e61016574884114fd100620186a5165a1fc42008f5b1e7510062e68403049a4eec3528b2d0fe20d4c17386ab0d523d4465a8f8f09b2036c50393890a3a08a418187310f221e5c3cc854f0cc6269c200925d15362a0c658918f149910065e68ab115724ae4548928914be26ec35e80eb2092019472c424d8d4a2cb4201835305ce1014765824d15922aa442b8ac50cfa2744560939d1afa13a46ef8c9e849b1a9420183531e461a94173840306a62cb42028ecb0d521aac381840106b2035446d8cb501b6093422590d90f3245dc6c4837c9c532acc624c84114f1236e55892b919ce28344e6939d09d2327c65a92f91891100679182e70b9a10045628a1113a22aa45498ac9068219f442b8b8d273a40bc6be84e909c6236c2fc44018ffe0b9c71480d5273a00dc27484e7179a4c1c2004e29956227345068ab525724e7427484e321264be435e88b527b24d8a381cb2d05ce228c66f93c5273a00dc79193070b9a32d44e784e909ce1c0c5628aa915260d0433e8a3310ae40bc46d4703979a4c1c38184018802359c6804703979a2ac455c92b91cb6424c97c86bd27b2396438187a3137531267848d4e880b1a9459684050806312426c83530d4a4e72624c7f10d561aa43528eb71c8238a2202c4030d4a2cb41a988a3005a0c2450384d92739100e06c8b230d4a1014576418989261264882911905c606242014c0f90d21b0c1f08e98880b1a946078b2d080a0b9c6244ddf996a2d5435f4c4988ae27b45838b1912fe327c65a8f510d7e043c27481992335303e3528aed181e1a945968c49080a4eec35586a91ea213649c48e3f0ebe377a624c40527763122607c4050fea4eec3528b2d087a3d4426c8e491892402c9d48c0f0e51402e7a884d90ebe1ee40898a891c922d4c0af930e98932c844bf93b6880b03642024b558332043c51d47038cfa396c97c88cd07da2302202cb230d4a2bb480587ff0d4a2cb42e684050a0e0b9c7a88cb51f1e4c1c583867d21261af435f93d90b0216bc0cc8b548aa74f2c56d85098e9a2c3a202cb230d4a1c0c3528b2d20161aac35485090eb631249c484d9080a21049d485532739101628488410d521a94355900b0a121d6c9c487e727221364596840527391426352900b0a122cb43f39258a73b3d447915259a71e136472045098d4a2cb492c8ae916062b642e6867d0bd214247a852598d4a2b744bf84c324b14c3e047872f09660c0c9ce4553802e057c2a990f8a01703645918a891082402a46dccb101d603a45a388db126a032c2f693d9098d402e3528aed20162cc43528b2d260e355c54482e70d521c0c2e68bcd1ea232d47c784d901b62c845838acb16322c4472d8b931cea4434550844b06ee44dc1cd87810c9201349af510d89ce03ac074930f18b61e7c10486f8a0172c8c9f386a5260e26945908aed15962adc65a80db276644348058aa0a7cf1fd422388a311094e0618893808e5b1db439653cfa79e2b6c3a98b1aa7a7206c9e953e58eca018a126c44b049a0df29f1c3a500964cfa9f0c74f14e14f7e3cd8a7096672ccc5464f179e2e28fa6fdc3b51bf51d76223875ca7bb2c843a38b10a7b706f472c53d98ac2156c35e53d789e612ca9eaca8b0e8e2a129e9c2fb0f214f1658d8ab512de4f1466f8a9ea7a30e6c1bb53cf8e761d0456f53cd866a086c14e4ca98b3e32a29e5c7350e822b629e4c7a716214f1e19a829d05c2209a9e2c9a1145205bc56453c395ba1d345884e298fd238a42a78503140e10ac181802d10261e42714d3ad1c520c1401653c18ea62b629dfc749162909e6199849104f20b929deca6b07122a729ddc88f1e592d365a680129a6307546984405a7324e6c1ef83d902ae10146fe85c7104d4ee63a6874f14c5)))) (q (q (q (ReplayFast.packedGroup 6 0x229e25a8097114e0064264825d166f26e403948a7807633841f986ad1a0a3f9494845b9850a08d43ba84b50efa03c407c800d0ef604ac1da804b1bca030c069812f099202ec0f582130482341c35692171fca1a6444d91e7092a18841f985ed231e20d42e785d113ba28744ca8afd190e3ac2142c0f1046a1df4006877b076a2cdc07b88a70186034c0928d9f0b723d2c25a8285242e026c3078c3c8b7316e42df8d07086e04ba7a5c04b025608d459b8d9f0efa1dec07880db0a5e13649fd828588761a7c1424d9f914e030c07882350efa00346b448a781e208d43be800d0ef61dd409580db076a012c4538de498a721546794b3781e208d43be800d0ef61dd409580db076a012c0da8d0f114f06e40f08b2d0a0a314c4538b371b3e46645724d9f936a136467d90931b3e1b12006c063001935a65968cbb8d4a320e67d85ea98a72bfc7378af0987b17b4352c5cf0b9a2b92282cb091fae2c0c67d8cf2846b03c4095804b046a025407c88410a0a006465d450582560ed411a81d51bca03c407b804b06aa3f4211ac12b009608d42828e5f1a0d141609593fd01e20ed4025832d191e0a6c10982470c0a141211ac0f102560ed402580cf01a6049428d80bb046a14cc27784f11a0e042c1968c828a3700641098841184e00449fc84f5197108d605d84c9223201cc199940081e304ac1da804b0eda34bc0788d0709ee4ff429a80cf0b222fdc5f9810a81e31db41da804b234e04ac07881b303aa02346f284f301a614d4299856f025f446440a807282570ed402582350eda469c0958095187a314c88c412b80960ed411a876d1a5e1a94095812f0c7619043228d0709ee146c88c8d6918520d5a6b4d1190eda34bc68384f71082313c085801709aa126c29885bb1135146e11a876d0096146c4274d2f84920cb414d4c5381e2023427991aa987b04ac11a876d076a012c8d3812f06ae4ffc68380f10366023424884f3185309dc395484f89ee149e2da85308a3704ac11a88410d4a1db41da804b234e04bc32086450992146c2bb857500764fb407980bf0a4e0d5c9ff8d070b361c9413b87e124bd149e629876d07c20fcc427829b0492115424c889b229a149a427c3390cca30a2352c2350eda04ac32083b500c61a941ab8c8f07c20fcc19c884118511a9611a876d076a012c8d3884f065a09dc352484f8eda0a6c12481b5109d2cde57e8e6f15dd229e57b8e6f15d1213e89686d88d4b432c68380f11e96023211ac12f0c7604ac1da884f187a0d5c11a843507b6124469791c7035a09dc3524235909e0ed430486450c8204ac31d812f0096210461e91e506ae080c031845724f61244145832d1c2e33eca01918f114e3a746838d69235a2d8c59b8025144a2a745818ae9046a2c4aa01cb27163a2f6c58a48a780c6163c2cc88a723594fce33490b4a4f7210444091e519c2018c24d8495065a10d421f8d0714364fca8f2c88f176d30f64278063076a2104097864107c20fcc8f28c290672223c61e8c7f04da10fc21551e580c61dec614ccfb24f5213e06d86090c76479409783b500960ce43bd8c7f191e07eca009119042618ec30480db109e00ec26491e500961dec2e08c290a61213e31d86410c8a182406d83b5009603cc8f2877b0b8230a442751e59966026a427c213043e14c425a8c530aee213c19c882705360c2c12e484f8136485c8f2923b109e33eaa00d3ff053612441b8825ca7ff025c049832d053610ac24853fd876a012c6f285350a66076c2b7919fa232467c0394c29876a012c9fe80f509ea13c407c803b1852341a9fec3b500964ff414d8c8f03f6141470280f3048e341c27793f88a0b097404b80930a094ff626c80db107e0ce49fdd217136a026e04d8af2a7f300ec08593f78426090c14c53f5896a314c2bb8fcd23c91416282801702154fce71f93f199f6486a9f7c1b308a94fb607881d51b694fae6c3824b192942d63078d6f234a1af425a90b496b302cc0bb8b589a8b351437c53e98b9e2c029f3c0f51e7e1cba9f0c5d51c054f161148728a783188458353bf833606641b253b78c1e2b028f4d1e9162d0e0e1c18a56a7671ebc70a8824a7632104545520180264802607cd07029a303a9d4ca25273b21045024b39816a0f4234acd511671018e34a806296731cec8318b38a6c729841c98a44a4bb210454e4d739ae6200a831c7a120c52ce626d860f0b9a231492e8ff3106e139c59c530f9f163522968c1cb08d54a7621e8492a4bb17343078ccb0dc61b9474f452183aa14825cbc7e7172d49662588502a3371d6c39251978c52188452651918e6a48b28c7cab915664ae46794d69874235a28bbcb7f14bd3fee51792d11ff52cde42b86dd19e62cda8a1ca931a022a42886c1ff04a943b664781fb04b9419e1a08ab69d3f3a7c460500b90822a1a760d04f1d813ebe16982b69f1f13a47a84f5b8496465a791c0f727a13a7e45280e90bf13a7601b8033136a276274cc74b164e4f84589474b8e963ebc5394d599ab22c9c589874d15bd35666ac93bf15c139f657084c316292d3e5a78b029bbf18845584d598e8e4f0267bc73516212f3616586f8967317ec1af87188d570e1459c46a991fa0832352c37520ce0df2201ccf72321043e06585ea80c7036435586a9021e00449d8800f207a1a9489f8d5908064c840318ef91a9a) (ReplayFast.packedGroup 6 0x20fc8fd43b39bee26ac89f861112c20ecc78c49ab802618240078011135537de008800f002618244d5922b1e1936fe2e2852e9b3f3f544df48cb919619526b4ce9b10a635f47be8c711e4a23326b2c8530d72003c0088013123e247401793210c4221ec6bc842510a635f4088886b1d9e475228dc63b00960ec407c80f50a3600fa621d3491886452a6a7c0f901ea4e9401d4d058a0a4e6c3f18d64996f4e8c659d389036a181a652c0c90bd532663d58afa8e03401439544af980e3bc407c914c83233fb40c88575095e1c04039499782c2265a647c06315322b0c57e8afb0fb211da50eca1d00c628e231ac8550b9e40d443385e9059e05dc2b188b300be237c49c8953191e032c00180b30c69323e2e785e90ac6130c3d44c7f90aa02c47dc4c5390aa2a9c0318a989887171c038833a987b2c940318afa98773adc3eb8f470f1d2cfe8688d0692bf165411a48a79b7e31ca445c5cd15cd204676f80630d491e763cc8dc48efb41b454946458ce62aba30fc3dd07b206bc83c45b99dba222c93c452b97be491c1b445219c362b9228fca99082a2b0a282d39b1885073e07b81cf01a604d2277c23309c21f1438d447390a634ec435855902da43ca201c0e50c2e39ba16fc9e7194a4caa142c79d219d09e630f8ad70c4e2932120c37906ee1a7488e4235836a04aa112c8b51282173465985f71a9e000c276421d97ee2cfc21c8b82826713cc2658530825f012c1da8d2f01e20ce47708c8f029a0754097806d05c20b4c16f821d04f2126c77781b3026a035c80081330e46147c9e341338a622044720412f809603c419c83b51dc2323c122812f03aa313c6978073044a04cc8bd84f3099614c411a8521093606cc0c68134846b20448d14133876a03349f6412f80de01c42e08225099e1ed49c9853081e30ed402580f1114e04cc3b68d2f234e08d4039812f06723b846478285029a075409a80cf048213cc8bd42858b82213c3f08577104d04be02581330eda0ed4697812f019e4fb49d1800e825f229c11a807302660ed4025876d234e34bc097864108e62104427828509e6100a239c76d099e13240488402850b229c11a807302660ed4025876d234e34bc09786411082213c1428403811a149c86180630f82352c8ac4285825e012c099876d0c82210420193d6846b04cc3b68234826704bc322863b114e190430480f1076a04cc0618841233e36d40dc81d509de14ac14282030a0a0ce463f822908e603043be816517f24d842dc477d8b82057c7658c3b12be1cd43be4c3b8efa1ac44afcb0323b61afa3bed2970d7e2c12358d0f117121f0465b4505876a04cc061812f0c8203c46da81b90c121414031909723cd14161da813301862104097864101e218246da81b90a0913be07883b50266030c6da81b9108204bc32286410c1213bc295c77b001a14162828cfb0d7d149e4ac801b1262383c62944ef81e20ed409980c31b6a0754453919f009621040978645050a080c109852705360ce41968b3109de257c4ac809119e22e22277c4c909de004a293c0f1076a04cc0618db503aa229c8cf804b007a1324295842b09df13bc293452b825e190407883b50266030c6da81d5050a09dc358863b177e14ac2dc46b599f6219a358c12f0c7619040788c030d6111ce09980c3050a09dc07883b51b6a0754097863b0c8211cc5df86b18b72025c095428581e20ed46da83570906323a099c12f0c7619043228609076a04cc26c88410d620ce463f8229050a2bc45758d6d15d10a161428c9916150a162e682850bd64e2c2aac735252d0a162f5938b17f64a5a099c12f187604cc06788a70efa0a1404b863b0c82191430480f1076a012c2aa86b5053616e464781fb18060d44120889b191930ee453877d050a025c097863b0c82191430480f1076a012c420919f0aaa1ad403885b5053616e46478531224607ec9fa48a781e20ed406981db1b691df6078804b076a075409a8093025e18ec32086450c12155435a8c8f0b720d4421c8d308d6b0ce4358ccbb00c6026c64c91e68b730ed402590ed053515560068cba84830ed402593cd048201ca142c12f0c8218ec0954241876a012c19c85c118fe14c4264803c846b086c1998c8e825f03c402583b50276030c61d812f1cbe16642c7877b0eda1df4006852f096a08d43568d68846b485c8f386210bda173c5808af91fa62bf2097c0f11bf6075402583b50276033c61d812b046a4b7402580f11bf6075461d812e846b084c1208010825f181c095c6b100c61ad2078c12f0aaa0a1407c80f501e208d43be800d025616e40b180fb076a012c4538c3d065a0c2414989b9042601cc01d84c90a8a48da61ecd0708aa13d41f983dd05560acc039803b099237da453c43d0d5a341a2aac12f046a1df407882850eea03e407a800d0ef60ed402587b90aaa00ec10982411a0e1ab47f2869927e1155609585b9050a03ec07882350efa00343ba804b003213c42aa852f09924464039821b137248d412e45b9876a034c0ed8de48aab484c25985670b161552097c28501f203d409583b5009616e445384f10a5e46a409583b5025e37940ed919e825f0ed40698125025d229e01d82130482341c27a858f0a5d16e614280f901f603d407882350efa00343bd87750e620ed402585b9024a076c4538d07233e132401d82130481)) (q (ReplayFast.packedGroup 6 0x352248ec06315c923be04b928527461d9c12a48db9a962caa457c8911e590b46168833c90a32c6c551927714e11eee5568341152d1c1e1cd8e928d9b1f7c77840c78c82012c063451b89e2146a363c8a91dce127c2f641e7809603ec66881ab03cd197643b82f710f514c61da8bd08837185435f4325889a003a10fcc2b15d10816458859d110905362618a46807f21f443d88590f862bf200dce5f26bd003e00d91590022004c007803f040a236c4b7401b8022004c0078d07029a006c10f841a8073418c5ae401b9e32210419287c100724c44102896f029a0044009800f007e14c442992210e561cc43eb801b1eaa0f0c48f891d12b233c46798dc5100605ec2ae905e8a63004c008800f128a106c203841f0e0d106e009800f0022214c102896f007e21e43e089a6864b0814363896e840b004c008800f1a0e053410289bf1746106c8ac885306490ece9ec85e8864b106c43d9158840b03647868039262200bc3dd838f0836456411990331066235a017c41b22b200e498880d91e1a004c008800f005e251478c926d1b3d00be20d915910a621ec0088013001e341c0a685310836456442980d91e1a0ecc43b87cf0022004c007891f123a00bc65a835d137500be06c8f0d0836456442983b300724c443a18c0b10ee1f3c0098011001e247c0178427168e08cc1c48bb507861b3449f88e708ae247489f88af0e32408c32e88391dce17441b384eb01de010c9308273040a0c9232ec3b301b23c3401c93110e86106c8ac88530022004c007902304661c6443b87cf1816247c48e802f10763fcc24f84a70bd2197442848af923a00bc41a88370dca1b8c1b388ad015e422c2f5885192621a449904707937e339478c46cd8d9a3c62298c531137d1b3620d915910a6115c43d841b22b2004c008800f123e00bc2038ce51df210942138c0b11a114c6217837c883b2efc31e441b80c6287c2e7841a833b00e498880d91e1a341c0098011029a003c1c7819d0f75106e0098011001e0364786841b12b21b740318a1f10aa20ec01c931114261d0c1d9891f123a00bc339908b25ce17a425e841d040e1bd45ac886e883b018c50f88550766004c008800f0836256406c8f0d0ce633cc900803926221d0c36e92e72116284c48f891d005e1be491087990fb21e3c3c885390aa2196c038816b056a23147f98d4c88370364786803926220044009800f00c6287c2e78d07029a21543399035083a25144e1841b033a3be41198e6917bd10760088013001e018c50f83b301b23c3401c93110e8640d4845817710aa19cc43382cf123a247c2e785e90ac623244a888c11286231449b86e71a9a195425084c70f5213bc29e441b8026003c0088d071386300c78c428d871208cc5ef841b083a0d045ca92b313e506ee11983890e861c5c41b836706c60684371871b1ee2346407280e918b622947c68f5c833b0dfc1c48bbb137d00e6298915900c6287c339825f0026004400786cd0022067401c828c833b00e43dd80d91e1a0e14298915900c6287c2e7825f0766004c008800f123a00bc1e1870710660d141a185eb0bd2409432b865512b205ac25084c31fe622bc45288ef11be22dc0a480cb009206ec0ce81208e0f004c298915900c6287c1d98011001e40944ac87058b9e215481746cd981e26fa298c0390f76004c008800f1a0e053410f90b88a4f175432e8d0d0bed087e203841523ed00e60098011001e3c644208959007240f406c8f0d043e45642938d651df1149e10f9159002600440078bc7085e101c7ac89448a3b3b3c51d86be843f087c0318a1f00720044009800f1e32210481a852707c2479210fc0390372018c50f903d076643ba01cc039227e46e4439821f2402226412f851d0d9a3c646079331198a09b228ec0391c1e44fa10fc039227e004c008800f043e2144348887710b2287a200c6731a3d087e10f8ecb12dd087e01c913f237221cc38587ff1ebd031e2e2877b0a6900e606391590a623c64008800f0026006c0318a1f0baa05341d980390756087c14c840112de14743ba8c5d12cd1476008800f0026006c42a90e512b1087e0088013001e00fc0a68203043e25645ed851c8a63031c8ac8063143e1754683814d177a3be444880130022003c01c83390a621dec3b3896712de138c78c83ab05261c146bb89608e0b0eac0f0932d06a204d2298c339018e45640318a1f0baa341c0a68bbd1df2224406c8f0d0022004c007803f00720a6c14b83ab076a2584072853112ce34545d0896e8a631714298882d0e0a4df2063c0130022003c01c814d018e34dc19c8edd0e0e259c06c80c712de0ecc0068d21143d031e383896707660044009800f007e341c0a6872b22c61d9c3b08ef900360be44298d79018d1c1e0088013001e00fc01c814d0e0e262c69b4707867222642e2877b052e14c441687071dbd34de4b780130022003c69b4f4b86721dec6c74edf8aee1352063cd070026004400780c7137e2fbc78c40c790a633c443480130022003c4ac83b3003633cc0bd85cd1b72036478680130022003c4ac874d10a6247c48e802f003633c47bb8869018e3b3276ec29b07563c62765c40122b1147628e896e9c370d9c1b4834506864d4a200c0130801383e00892269357173c308c67319550ece6fb86090022004c0078039135644fc30889610766) (ReplayFast.packedGroup 6 0xacc1ee49e3953636ec558498b8dc63a8a017c43f087a00ba4a7c24f1c961c9a477c4ff0c371a6465945039f7e2bc452b861b15c104163148a54817f1ee492285030c12181c0da86910d321a6c05f800f020a3cec3e087ed164618a452c8d2914951ee68cb92688b371e6c86d40bf88021ee43b692450c12140c3038101036a1e242cd80bf002a23bc4a788d521f249ac8a78790929f003c12a928491df181c0da876b07c206d47f288ef202648648a7878f0056150c00748ef836a48648a78a1b0f221cbc6aa800e8f7318242818cb724891e263b286268ed71d7c313459ba48a18242818607036a10042cd804d0c4e1d7c3b585771b411dae00b81b509aa14bc3dc858f229e3e4238ec2e10445189e9d193888b3700542cd85ff90821ee22cdd2450c12140c30381b5229e1c94397876d049200247094503a48a13e4200d16d14ae189c5704283a5a62ca20e9c1d315ed03d601e83f307c21e6414180f485233b5c4ce42838f32018c713886881eb0fcc1f08e1710d100f607883ab01ea033c01e8283011a091410982010f121c9c2008501221617fc07c81d5027a06dc148894e88031664281428381ea0d541414287836a343a141c03d09fa12c427f898b1bb203c41d582830f821fa43f6871d0e46003c14a8333107e487c7a08fe50d4a21dc2004283875600f427e808f096213fc00c80f50186262c6ec80f1050e1c9c4f7879713c615e45d1894f065a0a4400782b503aa3d041ed86a505050a1e01e84fd0492003c0ea808f096213fc00c80f50186262c6ec80f1075627bc3cb89e30af22e8c4ff8f4109220f6c35282810507471c09e86090bda422c5c1403d81ea033c078898b1bb24d6c14187eb0e5e09146ca803c850703d406780c301e2262c6ec935b07561e642cd87250e5e1dac124824505060a1c01e88ef001e3bbc4f381d5087e182424d889b0c6e1a942f68ba10ce62e0e6b08af68b3703d4078898b1bb24d6c3c38789019e0d54259808d048a0802145c28b1851065e21983d881eb0eac1ab80f503aa065c61582898fd61fb4007419781ea07540f083ab1316467c2b6905d0b3233841d5800f178e1fb41968249032e4eb415884931136018c0b2812b1e7e4f9c06040f58756262c8cf856d06ae376482e921f01e24d6c3cc80f5065a0a2c13b82890b3604d44a8c1b5001d03d61d5835719c212445c1883f177a2f1c04b87eb0f2e3d3c87d8435246603047f280db01ea30ac26c8c0f12a130ae392827d0e5d25465938b1512a233ca607c9b517422f463398ae4978f2e8c9d6800e977b06bc9ab4b8387561244670808d096613f45d18797036e2e0a5d1cf4f060a270e219800e88032cac5808ae323d210024c5c06f00da0ffc06991bd0f7d253e2488131052523be12482831a62003a2c6ca5907162a9a2c5caa307162952197ce6710ed074e3a38afc81231d9c19c8294811f45548a2408d811a0244047800e825f276450c899115e62ab45778fa915c903fe07f8b0d03a61e640978e27117d04be0e9812f01fe2cac2c587670fae0ce4415859f133e1e645868d971602055c1978d971602253c6cb8b0123821af22c5c1d30f5a1e6407f8b0d12ce1f5c6cb8b010b161e5c1588a8f17ba4bfa2c5c799161a1f5c6cb8b01065f1e2c8e68a8e83a704bc4b38aa70ece1f5c5959037104620945688311070a162c0e9832e8b172b445538e5d15790cbe3eb8767025e209419a807312ce2a9c595903715a20e141978311104603fc586878f0b163424007814f0b1a0f6c1fd8a8e8b1b101c0d981a908d6071c5478a590762034c6da412f81fe227c2c687ab0f321d9c4b38a0f1f82091409788ef161a365c580800f0d4e25868f491e0825f1d9c3eb872509b23f0411480ff12ce2a9c5958931025d16363b38339104203fc4b38aa70fae2cac413896104521c9426c858d0b8e04be0978ef114b23824579838b01ca36f2410c7d70f5a209c0e9c5670f1d03fe3b387d71656074c07f88210f5a170c41348219656074c07f876713861e643d78ba30ece03fc50789c30f32267c3eb87251316003c34988209317262c41081510cc9270e3eb86cf8d9e209a410cb011fca42ca07fc8991042206c07f49bf86863fda07fc32f066a1f5c4df807301fe375400740ff8fae1d9c3938095066a1f5c4df91d1160201cc197831112ce2a9c56883850ece09141408e5d0f1e2af42b48545007a056439280ff0c1214dc004850281ff00f404a89c301fe03045ddc0c32115270e26c8af30a06175429b86411fbe17ea4dfc7670fae01bc4e189bf0f1d270e197800f1bde01bc3b38c3a83a71d9c0e9832f13864e8c0074ba38cce47d45d0cfe510cd27ce3d685c31045270e4b381d306721d9c5958311154e2b441c28e5d157a270c4cf8a8f07f6376a4e1c7d70f1e208c2b389be83a71d9c3eb8b2b1b9220ac2de8a0f001e074c3eb8797137f262c75b41d38ece1f5c41585bd104a1e644cf85c50f562c5c507800f15c61ebc6e48967154e1c9c0e98229048a27fc4df814f15a20e14633882f106e21a41b183e11fc526fe04982b5134f4414219849693171a5c7a3496f83c219046fd4967849625863b38fc092b319cc58049518ce62bfa4a2c7e30fc2003a49bc7e1071a16549429115170924c627b8e408fa3214c3a78b47116a2d744ae87a525ee1f44433891f8aba))) (q (q (ReplayFast.packedGroup 6 0x465e8a2824b0ece3252467d2f7263e233a8bdc0d922622aa455d8ab9157a261450689cd1c4e354483184db1fc6452c467914d883221ea8a5c7cb227f105c43c513195224c9c69b811ca24704745cb8a90a22b389c6998866823b047487dc0d915752ea68cc8ab890c3428435f411d95622a4433e8621224643ec8988ab514f2210455987350dba4b9c8a5879b0f4e04741c8911510c235f47b5411d95622a4489190fb226229e44208ab30cfa2ad4310914b0f361cd436e92e7130a283408e85eb01922ea422b90f3222944c653c824b0c4219f44208399228a2acc64a87310ece1db46998aab09860c5210ec761043a31aa87dca7910822acc52186210cfa261450689cd22961e6c3d287a70c6a2abc0318abd1c4e3b3c87d913d155143ee53c88411566188433e845701e243ec5558abd25961d342618f5702220b3c7b581770be1448e5588a9114be448c1c9838f148644c4554512394be2ac433e8a9114f2448c5219131227e452e69d8e1900c62af289fc84115662ac4310867d130a28343cd8635155e018c713913e8c6b18d4845513f90822acc3d28ab10cfa2aa47f78621130a28344e68063157a3b3c89ed18510f544c653c88411566188433e8985141a115c87d8abd1c4e4b2c08887a51afa43ca891cab10cfa188453c884115661d3c5488985141a273408e85eb1cea17a406280c9097a00746a2879b0f4e2ea422b905f222b2e9c64792ca975304345d48ab0823b0434558867d0c4229e44208ab3156e26145068831106a173c2ef918f10d64b9c55787990f4e40c408e8ba997522aa208ec45722aa2efc82f80db0192047287dc3a100c610ec5578e9306ee36845564cdb88ee381489e8cda83cf0e9431d81e6823b05cc08e50f1953a1d1c55150ef9122102a30dc6330c353c864298f209377183c4dd4d218c323482876c85326cd433e439920e9fd720dc7f547338dba1cca7c7c87324612d660108b58932f018c4cb442980c610a267ac06319e93e1e3128f868ffb0d043fe4bf190b62fc260cc62b1831182e3058f8ea1971fa436c50c386024f4a7eec1591fb9425e3eb89b282bf018c8e041538fd21e3a046c153011905660ac808c8203040404640cd819a0232067c0cf0119035e0af808c815b02b40464017802e035a0b1c01702c5005600a8162820f0054083410b802a042a841c67314cd420610a8293052a1dd402750798cd24be27c3c5cf1f0d3c361d58f0c8ce3173c338855b0bd141b604b8093025540f64488cde851b21741464cdf99be34da80fc0eb19693b7e76f8a76a017173c5614e199c2e219a5aac49b16aa1252449c8932571004642080109a873e747ef401180c600443cc8d43151d20f606c8a8c849f3864620808c80231eac00893b082ab05540464011849e0044805424f80c6488c03189171c4e2ed2008c83d203e15343c386970022093c37f8726a03f20f43d989170d22407c81e879713fe1a4c00c9108a07b20f43f586970021407e15793aca0034004008483d907a0234718854f275a1bfc9cc483d80c620f43d991f5122e37640aa86930cca1a4434b8787001e1bfc9c48eb309b2407c7d3902596564c7455d501f95e62a5c6dd8aaca003442c9d649179082018c54789171bb2055c3d991f52002199248bc8411bb21e6480f815707c21e645f081b7122e4d5487c800e922f018c48b501f90d221c433e8b5ea01f3b6c71150059c76455c5c350018f1631a41ef4fe38b9a183c5eb4fe189964ed27efc00f0fd61b627eac8391fa318842f54fbf86ea0bf469b45df906a20c443385df0ded062e2bc84950926062c16e80729adf18547a88d6f08361af472281c90b0223cc49d84ec9f23030c80f4b5585fe44c25a6c6150cba2d523a2c3890376420c3a280eb106a20dc7f58efb1ba22342079c0f701e62d327c6c17302f6106a7bec66d0baa18546be886b20b619ac20d83e91cf1090607d82409ebf21547f0806315f93d7621a84949e7f2bf4584866d146226a431a8cba996713fc6594f2da2a610e43134f0d87fe124277ec1b727213b7e53d8415151d2d365a6808c9dbb13fc392425b8612096a76bd37514b13b2e3d1900e8fdf1fbc3f8800e9d4716543c74a1b860a3cec92c93ac840b00b43f481b70256081450d8599193935ae6b5800e9cd3173c5334e13952e175454c4b739aae384c41d47fd883e2dca07ec09501261ff2060c0c1011900ee07e803a9c272adc42e8afa9c1f0c2c17e88249c13078444c849a9be702247028b68972f2e5c69b4dbd866210f424c4da181b639ba242c827090a208a5d0c5791fda2e823fbc4910fee367e89283749b2b0f8481a440d866246ca205c1e10c821b6a1f2c6e5107607d438c43e3881610341f183e48e031c043924d778d7e4f6c35e4d6582860f326b0c063151d0346068808c9a6f1a7c69b4d558b3a04aa6a6c49509360bfc19e4d378d42003a68fc59912a1244e1258767275d12e64668913097134663ed87dd001d1cce39987c525f6200a01cce8109b600e2686c1b7001d165e3c885970f29341e3f58df299e31e443cb856d0aa133961cf8bf899a311048404cc582e628ea65bc095012e114261dcadf1fa62b6a615c4071b0d06be1ee83d9035e114a614cefd02d12d2e5a590f0981f1124223800e978f1abc0074bbd94fa273c53f4ba187b649940c280729707) (ReplayFast.packedGroup 6 0x297c3af8ab30e62141c4c28a792442463c699906319e61ae447586730d0e2af45578fe3261e2aa48138a910e0a0e5c521839311391c165548a790db2047455a8765157248848318705075a227653c92210db2047455a875f0eca34cc4348ab90eda297c3988985141a2aa482f80651eaa08a43e0872f06ea13dc8aa470594f2488436c811d156a1d7c3b280d91576463c3b68a5f06fe4a241c78aa90d2645548f2411d81b21b64385800d155e48843988abb130a28344e68a7910822acc36e8673206a4b9c43382cf0f3634cc08e8705152226fc55e889d15523dac0bb905121162ab4314911f14852276505913c8e0b036436c870b001a2abc9108a7910822acc33988671a661dec52f8ab70f321cc436e85cf16fe1f043c785390ca9047633980d9157626145068ab1023a377c38286348db31b6455a80d91576261450689cd2442312455e8a7910822acc60591a314f2036455d889d155a1b6455a88411566312455e92f7114246bc2e28aa917e63f0c44c879922623d244114c499c522274450922111d526fe446912291d7018c5578aad01b22aec4c28a0d0ce6183c6798ab90c6a223408691cd22452286910889d155a036455d8ab10c2a228455e806311d62aba450cab1023a235c4df489d8db22ad4283889d157a22846248ab301b22aec558811d130a28344e692211fa64bdc98f8d7918162d1c45a894d0b5e3f7c5ae868310d605cc6ef86c49fbf1e9c08848a1913a2af491088a106b2360c6248fde8a63078444c85309fbf22744508fc38db22ad406c8abb15661cd436e8457157a46bc44c85c525ee2fcc3cc8823105a1f0419c917697e7036455d8735171234ec6e282cb0d0e3daa450c6d9156a036455d8a9118922acc450889d157a4bdc06c8abb11a6290c22b8985141a18a43488aaf0b9e436c81a91bd21e5234e1d0824091431b6455a889d157a2aa491086990d3a302c43d88770cba3f0c203841918922acc91080d91576261450689cd108644dc52f84db26121f4244ec69b00c62abc06c8abb1bbe1e7e4758ab08e0b19a42e78985141a27342f580c914f221042f48ab3244239d425e88670e0a3fcc3d388c48db31b643cf8abd23422ada3cfc79f0db2186c5f984f90e560c2c44e8e3f1cce1a9c7ef489d94f221048c7479f8db22fcc3e08eb90d9a38fc43b8abc8c3713e430d46d998922ab406c8abb0c1e1e7c91086b911a622744508457155a141c36c902781b22aec5598ab90e8e2af46bc8985141a27346998f77222a37140bd90631fc622d482f894d1a6940462d688088db31e7c44e88a1155a1b642e288990ffe03644c28a0d23aa043420586970cce18d4557479f91a61e7c44e49bf81b22aec9108b4c8f3f2af45568ab101b22aec30a90110f3d234e44e88a1155a22bc55888d3156d22be4578d36914338a48f988a091a7036455d80630fd22abc39284d9234922865548359244222840318d831579228606c8abb24422ab430784db130a28344e68aaf0ce6422c679902f235a3fbc31a80c5137d2276556811d2442409c450889d157a018c4468aaf157219cc6798e28913b22845548a9101b22aec9108873113a46cc7128fe3244e379c46987c100d6297a913c985141a27348c293091c51234e548811d2442036455d84db1c4a173435c870b130a28344e68de721ae1f0453c88c10e4e1c94420825109e62acc056901511a5409e548811d155a48849138abd204e2264898887aa4c3068443d5027952204749138abd14f249844208e05204d489e44892268db3171444c8505128a1b62930c87301b22aec548923d14be29e44208ab30e9e0e5c22b9221130a283455c8d33222a418c43490db0d0e417c5578f5524c21f041d486d8a04f2ab454880d91576290c22b9221130a2834559884324d2414467980c91572409c55e8d3b10d63894879526995222ab406c8abb0ce62abc9309265908e2efa930ca91023a1a4c8aa523d849631ac1cf8c94840b48f4016843b0409041e0d98106a4bf03142f652478e7e2d9441b8b7ea4672aac3098aac8e2320dc3888366a46307841d08498a4571dec6ae5227a20e34da910ce2700c6385a90fc831105e484e85e8e72a41f183c5565011a0b620c46bc4d739df635ca3cfcabd130a28344e690108e931d243cf820b1d9948060448247001123ae4c285cf0cd217ac42a886b02ee17a44338563141a0b3c460894311d6195425091fb8b9e215432b865518fe0524040853ca2770ce4447843b180647dc13681a7227547de21d839f092547967498377108e2ab28e0cb5d118a47045a351d5957617cc8e6d247196947067f98fcaa37b1a1c65251b981860302898c8731c4e036455d8fe32372228422b8a0d139a44c449651b981b22aec8bdc1a1196944c64398e270cb93896342923b0ac634ea450cc491c4a228455a8a9101b22aec5549131157a45ec8d985f3023a1ae44c28a0d139a2acc8f9860f1fc64c2455b896714be234c41b902f0d0a44f2469c74f229a136c9848fe30c1e332c97388c116ba23148c2893b119a23d443c82ef05ea3b4c2358273040e072c02188d3022a000c7d84e25a2623892450c0d915762aa489888a114f144fe3e7913e91432af44c28a0d139a210471388a1156546ce55e8985141a27341bf838f14f2297c4208e271566465c4508ab4a3474c2426d914d119d)) (q (ReplayFast.packedGroup 6 0x3f8c1d1c4db02250dbe3ef9122837b05c457687df06da387c3cc80631c6e2bec0de8407087611342258445001e15f44438b23074616641b743a3959618642ea8a6f01e621242fc91750332219423341bd9c3e1e64443806315f605c457687df06da387c591861908ee2f14565888d160e19b46738a5315120e6c6d0837682e32da40b88b2506b2383463b4171837a2da40b8810306fa092c537872106ee024c28084d90fbe0db42838e1f0746040c1be822906ee0dfc70f879916461d8c529870715111d8e3ac8631008609cc710851482e342e44298b69037a140426c836d1c3e36a4007837d06ea0b9c06d8e2901f60dfc39887630ece294c5918a6f0c62010c89a851502423c4c2af8be502e2044a1d1c3a30d3a212c6214849959645d432188650aca21225b4c1bd0a022da4686489f81b2227a5b4c4070896477223ac00f20c21ab423a41bd8fbe06f40db84070e5e3cec5b4918b08e906f63ef81bd160e3a6e79d8dad8d321a7400743738d32003a0dece1f0fbe06f41b98b22837b1f7c1ac81bd164a3cec63b436f8ece092c39441bd86da18ac42981bd15961f7c79d90611afa197474d887b15f610643368ecf022506f63ef8c9d06da387c6d680db020603ec0808a531dba01ac3978f3b0e621d8c53780f304520dbc1b8800f1646010c2be863104e6047c0908311037205c424c84911132223c1f08b07164a478c43581bd0aca37fe32e81129b5b44f42038f6b08761a8c23ac47516491f7e31c8e1e86db387c56e836d0eef1f84498436d95ba0db470f84f30eca1c9431cc7df164a478c60e436d9c3e2b743b2863906da25146ff800e86db2a2470f876519361ddc1cb836d1fba387c6d68b250fbe39026d6cacb1f022ada424c4650626044a1b6c407088611341b68e3f164a43a439447778eee212231cc4d915ba18e45768e831f4e2c8a3c4c697001d1dde31c8aed1c3e1d943cc878909b213dc2798dad14a6409c59182350eee347a813c0db0c3a42a26d6c0f7274a4a4a3c4c1b50f12387a31cce1f0eca13e464d86390206409a31cc7991c3e36b427c8edb14a6181c3198639160e2c8c33e8ce7159644f65df8a889b5b1d9427c8c9b036e2514394825306e210ac6d68009174a16ec356889f226311f4413512380d6387a88ac7a513da28b44d29347156d441e57d86730b9e17a42618b108a134f2c28450f79c3e0ce43cc882724121dec5838add0cda18ac6be865d0d7e428408950618d4e1a8c00748878ec6221c88387df178a208c226858f2755403644c8945201a3afa813c9451dba040275fc945001e0cc44124e2989fe140408193a50201353e109809099030e9464049738c0e03e431347e589fe14046a744718672209a0cec619160e214c9538d7d1d3611c4767819c88e32194876419d90a6186443b865d10f6387c3ff81130342360458887a7134a25ca089cb110f4e4dba079ce1f0f320dfc7148ebf14de2a2406c8b2307122a840ce8e05128a11c43838bbf07520dd457680db001e094494984fd0e4a24c456e86191cde2bec08980f288eb30d457d44719d7e29bc06c8b2307122a8421d91de833b2a2453780d916460e245508ebf1c520dfc70f8799033a1c1c0448f45080e10ec84a91e3164a07ec0ff847108ea11f41ab82e501a6309403987830b6e43a4413447181121c1c84a81fb1e8a14a419b847106ae034c61280730f0616dc2ce8822833b38a453780d916460e245508ebf06fe381470f9027111e10ec830840d033a1f948c45061887607846aa9188a04f2bb481380d91646478c5928c171d3a17347f190e720c241247ff50619d3a2bb460b886b0d0e3ffa813c0d90c1e2c8a7ffcfc316213f7e3208ed89f871e9c51688cf16313dae21b8439001d3d168aa87069d7f29bc565838f18b138a65298a6f0726316606c8b229893226488c84950926077c5f9c33700e52f5644787df0b1e208a5d2c76516ff16ec41141c3911e1f7c0e149bfa0e60e5c2178bf916a606b64df81ad002926fe95d81ad02c523ae4488c5891434b6469b40a58d7a1afc2af80a4800717542938eff00063d1244ecc9506e9134e3b6800c823b047453c41cda142073208ec0d915760474555862510822acc26188a1257219cc55784d30bda1a448f944d3914219cc5578063157a19f495c866701b22aec08e8aab0c4a2104559874d1eae130c910889d130a28344e685e111d632843cc879b1a661e9c55b8161118a230402f84d311ba23fc4a692831ffe418469e8041137e2aa488c8b7f018a3afc80a86fb107607bc1064b7f9132030c52180cb075a07840568495026a06cc99949bf90f62f548c248eb818619cc5578063157a047455588411566130c06c8abb0e9a22744c28a0d139a0f844328ecd0dee080c16581f1106e1b7c1ab88c51ed60dfc4568457015e031495a8a4307362a42450c0d915760474555862510822acc3a68f570986488444e8985141a27342f483150be221ac41c85cf0ba2174c3d380c30bc60f847b58aaf118a080c00e8063115a0d5c52f8abd03da0dfc1cc90331521227606c8abb023a2aac3128a7910822acc91084c30d0e43da382c7cd17491b663eb8fc1276627fa322c767067240dc41388991a11047636c811d156a1d9455c875f15661c14910918f19e61a44322470581b22aec55686d9023a2ad43b28ab90eda) (ReplayFast.packedGroup 6 0x21942f443a3833e0d3c5658e83164601f48f18b25227e141c00385091aae1c1439083a280fb141c741807d1645122e38c82f50e290d3e0b88c5880fb018c03e41718952067c28b93cb15ba001c6ab8b250e0a067c28b93cb02e22c1c56e862b23c635f45928b11000e355c97a89a51f860d3c529819f0a2e2b7443d8d79080e06845508d8107423a4c576434f800e355c0cf8517279605c45838add0c564bd442289a51c3e1e6458885a109522c948f188771afa21ec3e08fc3069e101c88a90a121922a843618e2f0b3e00342428823104e0f6419b8331091627ac15b45a1960e067c0038d570e0a168459280631c5e1af228bc19f19ee145a2bfc63b00964f8c66a81d51cbe003a28bc19f000e355c97a8b1102e22c1c2548b25033e478c6058507134a1c8470f87ff0f4e28b428b84bb2142233c341817310d5145e0b893c08977302c6be8f890d8511d63368474895305c4583806315f619b471b8e1f111e067c254859f0b1e00bc25d8aed08fa0cc443583e11d8912ee30a86bc895305c4583806315f619b471b8e1f000e355c4d287210f324b6423e8aed08eb21ac167847488fb1ab45e344758c2a17542fc8f8d08363ca441d8657033202dc46083c923010dbe44c833906dd11c60038d57033e4bd44d28ffe86df171473b419f800e2c620b8ce1f0f3205c471b8afb00fa17144508b250b9e19cc390887710f619747dc8655033e161c1b7811282e3387c44c8845000e1e64031800d0d2e1a4c59291e3001e0cc460e882480fb2b743129106800f3164003807d02e22c9470f8b0700c62bec22d867322e9116e4468d5f1a6d0676191846a82e3214c0038acb02e2235c55040e78e9a145a03ec007159605c4550819d01ce0f0c0038acb0c421c840318e3715f619b44358f29059e0fbc03e8aed0baa39bc35f865712da30a203ec0e700c638dc0038acb0c422bec336886b07de0f8403e86bd0d7e06fc22d84750e420b9c87c8113028215fc32c40e7800e45d4073866d187901f60b88aa1000e01f45768acb0d5e067659291e311ad01f65658c0d164a018c71b8afb0cda17548ba886b0cae11241f09068800f387c31c807d000e05c45508e1f0f3206745838899104620942e1833700e61a8459291e310f6101c20f8ab7220a2de20cec0071c3e1e64254819d164a018c4478afb0976208a0cec67d033a2bec429807d10d6039c1f0844d886637820cec4a902e22a8433688531afa3b3c1a7407d800e05c43908e1f0f322514806807d1c6e2bec2388b25089a2adc3b1800f0afa1f7c576819d15122b741f985bb174a434441390f708fa41d23efc763001e387c0038c208ec7387c4a28799000e403458384a900fa2bec19888270977167c5cf44a99c3e18543158aed1de22b72238c88f17aa3afa226c17117d501f603e806301ce2c921b6c9450e4a14040deca0f001d039e0b8929a80fb018c3cc8e1f000e40344a2807d0862003c6108aed01ce2b742dd9131174901f654480630f32387c003900d128a05c41f98b5300fa2bb4095809701ce2b7486885bb08e241d2073c19d164901f64a28edd01ae30849d2400782e22a840de8063164a478c3988e1f0ece29bc079876500fa21ec213887701ce1c2c3ff89ed145a001c007857d18a9001e0de8063164a05c45508dbb156e001c0ae8b53151106f670f876515ba01f422b884502e22a8471b8afb037a003c2268b25038634dc3578ab7160e2bb48fe8e7f06d9113603e81bd001e065457d8e371c3e1d9456e87210cba21dc1b7811317ca162469e8b1086df014c33c886b02da196432b84a90b0e14f44f68eec81cf40e421283411bce039c55b41bd837a2c1c70f876515ba18ac57d866d1e5215f471b845702e22a846be834f164a070c3568ab715da0db69f089a51ef90d3e3908d791bfd06f62be8afb1c6e01f40b88aa10e4234dc592865d10f6109c089867910d605b432b85d50d322bb2003ce1f000e070c8ef40e796222b7481c822f05da0bbc41c827304061bd4544804307e6294c1d68357242a3e6a003c4071c3e1d9c53780f300fa05c45508e3f156e0d040038bdf045e47bc58887a7080e1c84031843f15f6003c2be936f07d63592003cb110f4e269455b8e3f080e2a84390819508aa018c57d814501020d041e683d117be0d9443283eb03e6039c32c86570952001a03ec07d080e10c421e91d880fb387c3b38731037a2c948f182e70eca2b745378457108a05c455087210f3221ec6dd8427023a0d3c583862b1afa01f4089434f8662226493885c316fa44140f081df0c1a0ef41a784ba837b387c198876515ba1e64031888f25b22bec2cf81bd0da2170c24b9119151106f6583862b173d01f6315885300f201f44878877279235a20b8c36d0fbe05c457681bd164a478c7418b230c3206741b7819510f6439c0d085d50bfa2bec26c86931e76003a1b7ca8906da05c40de8b2515da1d8c8f187211fc6044c1b7844d14a50dbe1b783971c3e0db40b881bd164a2bb40ce88990c32478c70281e1081a003c349887b15f6101c9708e6e8ec706f459291e30cb9113630c85cd23790dbe0b88aed037a2c948f1836d0e422b2c1b78a6f01e63a0c5918759033a1ae48a6844d00ee0c4c20b846b0c86379c86b82f504e6269402188c2889b3f8c8a68721089a4c0c08947218f4a2c42226d14d0aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3026fcc547220a01cc614844d1bf210a25d1d25b230e2c3441891e31c4e3f9403783f702ae2e0c0368457105e215c4e38ccd151e472c97f9031174533368c38b2b0c4226c451c87990022267c58b816710ba1be42f4862d098a33327b9c15707ee2122783cf070cf219dc4644f0790d6219c1f787a51191265e80b89969dfb33cc5944eef826a04e432080509ddb00ec0074ee5912238ba75fc8910fd23afa768cdbd1a6d3b1636e8ae89d7f221421e8d369d2322347174e8399f621aa73bd015107538fe9d18efc9c5f332469b4e29944a087451445138eb2144a251c4a31da13886198889903c2382424c8fed22b9386e3398a391362271c3ff86349bff01c4036868c9bef131c74884ec9bc33f943338cc727d2199c6f08af31ad2199c0c780cf00e615d42b58df7246e2b8a6fbd187165618945bd4de1a30e2cac82880c31ad136a604490951d25367e68c8b249ad30d5c6b2c8410445357e8c38b2b14ea0dfc1c7849b15a135763148a589a2700ac0074d0d80c6488a66acaa7071229d263bc767001931ce2d186bc98ab08ac1b34c27840628e44fc80c306ae0eac1d68a7522a229624e3c84b08ae2cac5948b0d147226c461387470f36496c43386210c5a177c6a28857243e0b2c4e385ea81bf0b2c8a4801d01be17e2625d0c5018130a621892950a8e3aaa425cc27165230a46258ad116562c343a38c5524b633cc6a288711fde20bc4188203151e0f841f792e7097a212c2f54c5596561d1c37b882f24b633ca625cb2b187b18845864c2996521e6c613d223162d161627585850ca92ffe3708da697f3231445684a10ca92f561d492c306ed2f1e0b9817702452e967b59044973f1f743c882a523a1133e2df84cf0a6d1ca6394879096f3250c29e865a96ef0bf42484b6983b2269a30fc3d90c3e06bc184872696930f642218441001d2c8e04b80930d6d038e07180df169124d649a84c693d733cc57449a597f2046c8b0497b8cda2b0a487c0fb1d26406c159924922ae16543cb48c39ed60ea400748a18fae1e42443c0d10181217637388451c9a1cd407f8b1e9097030c1ab837f0c4228e44d888c511ba2a3c4fc8ce70d7a1afc52c80cb0b4606fc1cd80af23822a9a424c84921f219942ca800e909305745bb47df8eda313216dc43b07420784918849505b6367a3b1c85917a51ca69cc8895104d1c8627c875f0e02312c23e93a30ed63bf434e81b10c7a4e7c53c46598cb2301a350cc0709f21966797875f01f216748b44319910a111c23e428594b603641428a8714ee28fc53d935d06322a040318c0d151d0c6653d8a8d046628144be831914fe187407285d50bf6261c70d431990aa29ec54683190d410a1653b8a7b050a215432c86a191ae2a3a32cca7b147e0364546828514ee4f8453f83198d3635d4541428581b229dc53d935d14b62a0418c8a77147e0394546861d00c62a3c32c87c114f63b7c502897d138a31cc87e8369106620dc41c834504520bd45eb8d790bf62d1c46684d911521ca424f8fc90e6229f49f2875f15162a1418f86f7209e0a1218cc0d9151a296c53b8a7b26ba2a040318a8f0cb21f0476f8a3f140a25f44e28a7f21fa1a44541846f221e3dcc54583191de229f402181c71ee6048409184671e0e0c4c06e80e102ee3b9232cc8730c733b7c6f345a19846480228dc921162d14263e392ce897319cc54c444f861a493a0cfc885088e34da0cec1d9001d044e3398d0080fb2b5454a885d1a25016e62c8029833e001c6ab89a50e42387c3ff805b164a018c71b8afb033a01f453780f321ea4bd4089844f0ce6173c31490350bd217ac41d82cf1182255432a84a116b207bc7b880290b0e1f4a227c19d0226016c592806315f6269470f87ff089e11c6339863482271c8403a807700f2044a227c05b164a18843078b070d362bb203ec51b069e016c592806315f611c4583866d00fa11148ba407d869e016c592806315f611c45838e371512142452983b1097201f456e804b1dde387c3bd80071aae2694390844f088e11d40078aed0b7613d429a451b869e016c592806315f611c4583866d1c6e21ac8ba83e107b605047dc44b988e22c1c28484b914a5142602d8b2500c62bec336834f19ce2b2a25cc05b164a018c57d8471160e19b470f807d15ba1dec025863b216a2bb2238ce1f00fa2b743bd805b164a171444681c19aba34da0cec05b164a018c57d8e37069e1804565405b869e2b2c422819f000e214c02d8731001a302c57d914d0c0211c202dc07d15ba387c0ce8b070b8a214c1a78acb033e001c3cc805b01e643d40e08c0b08e210648508de708d61f045ff41c190a60d3c26d8aca80b70674583834f1596016c1c8850914a506760cf834f1596214c89f872118164534982811280b7067c67b825f033e0d3c5658853227e001c6ab87211c3e1ffc97a8c0b033a106428d811314a6016c02983ef038212e20cec19f069e2b2c429913f134a1c8470f87ff1016190c8638b5d02262454850819c8a37146c544834f1596214c0cf8c0b227e01f456e87211c3e25ec20c83a302264c14583451b87622a2228bc4f109ea012c304851b027604f406781d70426309c6fb450980fa2b741a78acb1c3e0dfc1c28aa115120e8e02593f70b8a19046f68537095a033c949813a80fb01f48f18b25069e2b2c8a683a28953) (q (ReplayFast.packedGroup 6 0x15c029805505ca4dba180d2fd14210b9650282e5107e28d498383010c1e189450c861b14290c0602a805700ea01dc03c8053140a21049b682e506020f5c12f883f146a4c1c050809d01460a9451887d71f823adc44c89f3045213649d9911900e609cc28a90df03be0dfc6db8a1512623dac24a43d787ae0f4e1e98a3487af28143a7830686032814180830790822892180c3d3146a0284051874f0602028450883d3146a0e3c04e874f05ca0c1a1e9c83f14090c863d588a0860f09cc1148fc085cb015402b807500ee01e4029939d26da1cc405080a305ca1d94180cfad14610b9602a805700ea01dc03c8053273a4db406c8a350e62285431282d789863ef2152c0a101463eb2150c72f229e0de2108cf4d064105567cc8805058a417a056c8691712177c1f583e917fe4522008c011151d01a642e874716510046056801100d205841e9918716560844150821b255a151c88c807301a205540c9815f0372077c586925b0d7d0a8603480110422428c05683ab02c2461c15089c70d2e456494a854722320d5c95880d100e50a8603480110422428c05683ab02c2461c63b833901fe0a5415083fd25620b941eb825c85430044056821107560f4c7e6854722320a841ab4211815a0eac008918704260a9463b8339052a07fc3ca85472232338410882a0854b084c8c389c70d2e1a4c2688e4b22b102b6008806902c2461c00689c7151e02b43c787910a8e15342149119054902b616b800d002201a48c389c7151e1a4c3fd8301060e058467a8547223212341728e4b01591236547912904060b5c006918716562ca458f86dd23690b5e0089187001a271c6f782d70fda1e22152c69722b20a9405644298d2e442a16bd18716560f4c55e800d16522a3c008878f0a8e44643c88def138e01a40b082d7136227e451c8841162e4bbc3488af31022183c6798bff0d0e1a1451783d7154e0d0441d86df1d3d0f5e1cb9155177e0d5c1ba81ff017502b603980d102aa4dea006ca8f001a00443eb878f0a8e1e446f7806902c2461c5959119015a0cdc76482a5001e056c0db81b5035641840608491019e0e5c83b40ad801a00443eb879100d20f4c4ff82a10fae47443c78547223205841eb933302aa35a406083ad072e4244397400d815a00440348161230e0f4c547800d054210a42a3854d00e644641eb91592666346419881551ad22094246819288533d049998fcc87af01cc88c815103a2064a150c01100d20f4c06181611ede151c2a6807301a24ccc04983d6815b461c1e98a8f001a0044034807100da0cdc88c920d015a0a840618f6f0a9a0f5c3ee8825104e22642cf8b0d24b61af21ebd1871656003c830869715e6496c82842a1802201a40b09031173e003c0ad80c10d2e1a9c11a40699a1a2c5c8c38b2b05ae01a442e866700220f4c55e89b113f228e4056886710d62a3c3d287a707c20fac46082a11a7e0f5c37584bd0852321a234cf71045a2fec2c484ea885307ac32f8fcc87af17a42f885d1184e178a150cd0d162e199c4d889f923ea226419b82a12662323424b8a751abe2a9c203834117be40a41158eac8543076436b8d19241107a61d68e08815b461c0af8b2a80d3343458b86671df9004616b879903d22a3c034899f00222c5c8c38b2b10ba1e641e98abd0ca20b5c056854d0542456434b925b10cd0a8619882e707fe059c16b89b11472177c433886917fe1a1492d83e9119222cc44c81df266224444788c8d092e357c1508aa7080e0d0459c8364815b01a44cf83ff230e2cac3cc82d70cca3d040bf886724b622643498691001e0cc489c8c8d075a41da034c01107a62af416b9187138e2a3c1eb8aa7068201a434986651702153c3c586970d22003c1738af305c22a9c8c38b2b136228e483b89bb075a2c7c82e8e51019d01a61e98abd07ae2a9c1a08a8f230e2cac00889c705ae26c451c869300d21efc34b806f23fe003c688869105ce2bcc83b89bb075a078458f80f51ddd01a61e98abd07ae2a9c1a091871656004458b8b290e8e1e6416b89b113f228e403681b108d201a405685df1cee3fea1ebca8f230e271c1e983970d260f5c21483fd05ba41745d280bc88533dac00887bf00de34445df43d7872e0044349866517023dac2a383fd05ba36bc0c443d388521e6416b83d3056210c483843d38852461c32683d317423aac2a387ad0cca271c71880d687a710a43cc82d7086645642a688830f2e0f4c1eb81e9109119362149187056619345c3899722b2346434989c6932f10cc96a464d8f0e15344e189d2885310a498d9017185210cc2a69158885310a492d918705ae271c43583e1089a34643c7854d23da003a214c429199a47d406b89972626212216bce2723c63f945d18f7305ae37e480b8997085247d216bce2723c62e8c7b98fe50d2e20bc16b91871656004458b899f16521d1c3268da508621a4c8ac464d85661e644c7869318f619348e242d7a30e3f948f180111c4e368c7f291e30022389c5d18f73133e0b5c71882b108620f6216bc0d707ba0b5c5c04f739fca1a2c7b9442987ea10a2666c54f02c2495c8fa4ba390ae3f948f18e27106220bc22b918716562c344e3925b0c4233345d185e9096a17ac0619187138e2cac7f28d0d162e21744178df9202e425c4cb8b1f0d1e20743e08d190e2a05740da84d913ce) (ReplayFast.packedGroup 6 0x15431280e7144a1d848b384d90a2a1d4c18342d78b7a003a13ec171142a189403a807700aa01e40298057146e09f436b8a2105ae28e4326869b14310b5e1eb8a310dae28840558a0100f201dc03a805700a6015430d8a1111321b042038a2d10a621e43e090370f560b5c9b6479d90f621f44198dd28d8305c436b8a21015628042988339009e0a6c1d58a0484fb01d403b805500f2014c02b8a3707ae28c40b88a15015628043b9827c87af05c450a864d14321b5c51083d70d3628e2326c171142a18642f980ab1402027403c807700ea015c02980a300aa19349b6874d1446145426c872b0ece28c44bb86c08c9b05c450a86190be6027403c807700ea015c02980a300aa19343ce85150e821d4c5148307860e28c23cec0ab14021364271916714511b5e0b88a150c5639fa16bc17105ad10a630a8e7e82e310a451881710f824ea4360c7471f3105c60558a0102e245cc514442980aa01e402b807700a601d40558a0102e228a43b683079f824dba0e0c77b0b8a07020b8c17114220c1c510861b0852287230dc12314121054246430794220c1c050c12314120b94050809f08d6397420a8a0d08b628e2183c0a101460c1c51841718142027c0518171141a186c518873b100e1f043e18a39143a10d444288910d63288433686c08c3728140558a0106721dec03c807700ea015c029805510820eac9b682950e6a080c5c4879906de4c1a0b8c0ab1402027c051861b14621dec0b88899132505c60558a010672048c504807900ee01d402b805300aa28141d58baf052a4db4101873517121e640b890370f821f645a88a388c37028405183078e762814404879b060d1236172880a87af0284051874107ad02360468072860319cc65342a5876a3eca091c123140909f6073936c824702ac5008399091a048c30d92a684ef0e6412591450eda3252091c1231442123473f4123891a01e403b807500ae014c02a827710824db40738a150246040c34c86d681cf027405184c301cd09de183885d13fa1234172809d013e4b7c091c9fd091a02ac500839905ca027403c807700ea015c04f805300aa2fbc51b87350dba048c06182a506ae080c5d991b5045209dc13e8a310b8a1ac2152c2e5091a1cd40558a0107320f841528a310f3a0c0242ec9fd091a0b940558a01013a027c42e92df17dd217650a848d00f201dc03a805700a6015451b874114451b5e17280ab1402003c89b84071ed6378a246c48d0c5227f2246c48d015628041cc85a121110b961728a210c4219f41728f2914410b961bf80ab14020b94504838b070a28144fe8a1103c21b5c29884070f1242e451c483f8af2342c6f3478991323b4236bc0ab140203c450a8a310ea601e403b807500ae014c02a88410cbf0a949b642e585ca0dfc3c489fd0722281450886d70f3a28c432f8f9914611e7636b80ab140222645cb8a3904da1e721a7c7e1011d09b64298899067221e4203826d1892124c0ec83e11a3237141a787fb8ee630123cec899015628045cb8a3910a60ce436b8879080e312424985c307c21e7441446d7815628043e086d714620ce47a58a15009e1fec3988741189e28a23fdc0ab14021b5c51887c11e96285403c807700ea015c02980551f7a2104261936c8daf02ac50087fb1472197c36b47fba2fa34da3c4c2e506fe186c50246d78f8202ac500809d01461f0c514824b0e5e2fdc26c876d0a2a285232fc0ab14021d1c39d8e288c37186c16b83068c9b02ac50087310ec2288a30dc0ab140201e403b807500ae014c02a861b10824db432f877b0c99197e02a805700ea01dc03c805301562804420936d074619361528a308c3702ac5008731074628c43a3830685af28543a682d685cb0dfc0558a0105ca28441c8838513fa282450285a1091b183c50c42e585ca189450a42e5815628041728a090716281407889fc85cb183c50c80ab140218a44fe804b1f2502ae06c8a350c9a2864307809f014602ac3618a208157036451a861b071e28441c989fd03c20e245048a0506fe1234518889901560fcc60940ab81b228d430d839313fa01d403b805500f2014c02b82e5146e1d0c326838f1422288c32081e1091a28c476c866711320dfc0558873141a216c32f8407257e1252246c0ab00ea01dc02a807900a6015c1728a3701b228d43a1848c8cbf21ec055464d81b228d430d839313fa0e3c5088389141228141bf80ab0e0e426c2038f591419186e03a807700aa01e4029805705ca28dc06c8a350e86028404e809f04e608a41198a090c3627f432f8a1108d6101c326837c8cbf01d403b805500f2014c02b82e5146e028404e80d9146a1d0c13982331412197c1cb8a048cbf186c4fe807500ee015403c805300ae0b9451b80a1013a036451a874304e608cc5048229013e0de4326c0db25e5186e03a807700aa01e4029805705ca28dc050809d01b228d43a182730c9a1c4c1198a090452186c7d38a188c9b352c055461b81122812246c7c31f3102ae51c80d9146a28140558389071e0e4c5048a1113fa300c07d80db196a2862055ca05147201d403b805500f2014c02b82e5146e036451a87430142027404f8273045208cc50480ab14224bf423583e107ce101c506837506fa2fd41cd80db023627f434d81210c5e2882214c66d0c423ca21ebc7c3100d0b9603c807700ea))) (q (q (ReplayFast.packedGroup 6 0x9f624d82dd1a99055632081e111323b647108495006e34dc91f81b70d6d047e6ff8d4c806b03c401a860f0c422994534869101e2299c6ca80f1006a188453481e10c1e299434d8a7514ce1a7434c800f02aa0eb424882fb02aa29741ec8dbb14bd01ee0f083ad0d3a102c34c85bf001e446498540378b8a38846d64035806e210401a80f114d62974086807b00c629d4429811f19e6219c53880291d724c8c8bc8d5314bd047e0188053021a29ac03d806314ea214c52e89790a0e211433386870d0a19f453481e10c821a4476c8a6522f229c49ef874b1b8a3f8c8738f77116a2d1c4a68d3516b900d60788a6b021a29b403d806314ea214c7e98c0b14e200d4018805314d6018c53a8fd314e2214c4bc886b10ce0b3c3cc802926664c8c0ca8a5f07d6233a03dc05312f2047a01bc05301e22104535803714ba25e41d6807b06ae080c977871d04fa018c53a8853051629b45b586dd0df2408c37d8029097a302c3c887c11af22d2a145c0f114ba00dc42083ad00f60d5c13e806314ea1c749778a6f0f2237bc3e087ed16a2003c0cb928884fb014c0788a6b12f2043408fca6721062154679847080f7210407880370186034c067807b2116299a03dc0f114d621140318a7500f6047c53893df0e963f4c53684f30bbe17b425a89e714dd047e0f483311c6101ee0318a7510a629ac534867d19e629c469d80290f323c3c5cf8161001e34fc6ed9146806f210407883f314be215c1f08a6b10d221ac9ef80358cce19f4534803383c23f7a018c0d913ea0c1c4f4827d00f627041eb89bd006227441c883a713c20b5c4e280331392092c420839917de45144f28103006e275427c912f05421a644a287f8806703644fa827d13f200c44e88035006610a2018c2e501b227d41eb89bd0c5201ec4e0827d13f20c1c4f48035006200cc74e803713aa13e45cd89c9071622241b4811f024227344e28407018606e41f983ab06ae0a2c2484429882a3eaa1ebc30713d201ec4e082d70c9a2754172803781b227d43128031006e0f5a03dc0d913ea01ec3a782e485af036474e89f4858b3814138c945226501ee06c89f51d3a09f44fc80d913ea0c1c4f4807b07120e4c1c789c9137a27144e88df30e0e27740aac407186901ee4e2805302aa2724018803504e2080c13982c504fa27e406c830713d201ec01989650852273442d82d713a20e5c22e89dd1be602fc4de811f02420324061835707c2446443585570cfa22cc3ab445d84fa27e442d85cf0ce63c7216bc27d13f210a44e6885b006200d418389e901b227d401b8cc1081e27c443c87c11de20b5c4ea442982aa2724018803504e2080c139827d13f2036418389e90066144c38380bf137a0484429842913a2117443d442987e610a2289c4070882110c00786a310f621644ee4429872e426c8809073085e0d5c1bb8251203204020aac031006a09c4139831104be09f44fc80d913ea0c1c4f4803306b222241b38369139a27144198839080e10544e883f3085227540aa8621017e27841d6900282ab0c1c4f489cd13a213e442089e507e625941ec88d500ae41d4397872b0f821d944f88cf30f361a1c0aa8868885303644fa8031006e0b5e31282d70a2509f613e89d9060e27a421489d50d36278424689e500c6277430b8765233227c230bc3070c2e27a2246c4f91e5e1d7c3f986af271110a64e2842900c627742e780d9091a27d2326c76d0c3713e431d89728c2f46844f6448d8c4a0b5c2f4442980c619cc4ee42d789860b5a16dc89105b50f5e3a68ef285b72e5c16d43d3910a482c23e43a7806200cc3178ea486bb0e94611430781b227d401a80371ada0b964e282d79082279216ac98f05660b5213ec0d913ea00cc01b89b484bb0f1c43d41af8eca14120c0c60f152d05c60298cb501d23f8c43d865d06ba3e520a7ccb708a20c3450d4123a06a2aba073c60f0c4a2b4a055c82f10aa1c5457c40a395d2293c63e8a9c814320bc38b409f85660aac0ac814f0a8a01ca04ec093012a2d240d7407999e62a7203bc83110aa3f5c5728a4b0c2e17da03ac79b1605015e3428e7280ab19a46ad405387a64c1c02a805700ea01dc03c8053273a4db404e874714621cd4514874d142a02ac500809f14220ce444c81c11e960dbc51c87c1128a1e640ec80e6813f015402b807500ee01e4029939d26da02743a380a11461027602a805700ea01dc03c805326de05c451882e500aa015c03a807700f2014c9ce936d013a08a40918a09013e28dc8e187c1014628440c08a0d014e2f7c51c8407231106060518a1100aa015c03a807700f2014c9ce936d013a08a404f8a3723861f0409183a702e228c40558a0104ba48a44fd83f7140a0f740c08ce084bb015402b807500ee01e4029939d26da0274114809f146e470c3e0812313a633b412e40a385ca0274114809f02460e9c5048d6325fa12346e08a0c813f05c451882e5013a08a40918a09013e028c13e8a111ac6186c5068a39143a116c358427d813a08a40918a0905ca09f450680a717be28e4203888f178909f60558a010ece0ce44108eb70fae02741228249272e4414039827d144210a450c8ddb228109f644c81df1056269c16b417180aa015c03a807700f2014c9ce865e81cf37146318de6813b09f40b88a150156280404e807900ee01d402b80530146) (ReplayFast.packedGroup 6 0x17ac06182dd10d6219c831822485bb48841f9843506ae0f6442092ee851b014c1e182d7068233ec4228b2d0d4a386470b8a2f07d61e8416e899105190b7660b80530f420a3602f893905190b5e67d828b9c2e21aa12ec0f1075a0784448828b025e097491082d684bb35345aa827d092a48d469b412f87e63d72006c60f15dd000e001812f00f200d407883ad021a003412e83e107e6456c43582b99b764ae212ec8530a0e2114596825d254a3f8c6bc8c170b9a210415c85ed0ac20b7432e805300620d141a188d1168e3fcc36384bd27150b7602980311fc635e460b85cd2072332c25188cd116a2d1c4998941098e3ba436e80e91f610ae60298031254a21145968fe31af205e415c9039119a236478480ca857300c40298179068a032c46c865d11990976420885304ba20e41a085eb023a030c1ab92ef17b20f6212ec03100a635e481c825d15ce26647f18e2510d6219c97491d284bb014c01890391af23b3c46688d1168e24cc473825d13222994088828d0ba63b9c0778c54851b17a481784a30ac6131a12ec053006240e46bc8ecf119a24cc66586bd0b9a305c65384a5209a05c4263400d81e221144e3800d1649000e0978079021a21140018b2d04ba386c580425d8ffe043422b8845165a3f9467d887b084e014c0da8af5133211c20dac0310cba35f428e41558f3e2aba001c12f00f2000c1fe83ad108a1a94596815505b20d5c0618c82800704bc03c80f1021a115c283800302aa0fcc19e843105f60f620aac3ad02a9000e0298031108a2cb43528003136229d45868b011c9e2bcc55e8a2b20b60a346b740038062014c4228b2d1cce36ec43d88770cba278c55c8aaf155a109c3e488b50b52251c0014155908a3f9444d89c71b7621ec203849307c20fcc091412f80f200d4078850703c2190416e83d100e2155c0aa889916460cf47f283ad08ae04bc1e183f3092206d4203887b12b10896029860f182e11720dacfe5036a219c029886b044a264457290f302da3ee2112c60f044906d602989b115e6219c435860f08b905561e8807105ba19040f08079006a03c41d6850702aa35341f9812e82ab0eb416e83d10b7e0e9c0aa825d081615ac2bc864103c246dc03881b5090a14b42ce8d1f0d6e04e415c87d71c7200647e642b986a20ae407e84f30e46080406741b5874e0eb416e83d10b7e102c0f086410ad615e4333807100f200d4078859b1c6a030c09c80db036a042c6f08e8f0239166e3c78d19101e06dc24c43a7875a09741e885bf03c21904205856b0af2199c07883f3092a10cc007859d10461dc41d380c30f1e38d21e8c64122320b740f086b900f203c41d6850707a2171476c81550d1a210406983a687a30eb442084bb07a22b9457785138b362ba225dcfe516022ca48728b1687a300c40298fe51af2183c60b8fe307a2299c57e8af703a638949748f770f3623344a488c10b5a3a321e8c60f1cde036c5dd8138825f04bc25d83d101b604e4061860f1b76422c55744bb80a63f944d88b0116522af4339903520c648ec5178cf306820fac251862287a33a3c557860f1cdd0e9e1ab813925de471c1ee436187960f440b680b485bb0eb43498697001e097432081e11a1e010403c803501e20b744298dbb10f60d841f9811c86c3101c1838491155a297c55c8311196a1d541b08272860f10c41ec82fb09210b760088b2484bb19040f085c51c423b62112c053182e389422e407980a600c401a80f1075a115c52e8307074e01e4112825d00c62a9c348887710f6197454b937703020b7477d90e71259117682490f285bb014c01883a710d60fac43382cf07c2260454b9377030241447f18e2521ce030c7438b5d06ae21e45a382031da5097654c805300f20e9c112886b0b9e260422b82dd0caa195c553825d08e5089625c80790cce018c55386910c82078476c8aa3074e04342838224874f214c629430781e229743a7925c80f32a6c0788a5d08ae359c1838aa3074e01e454c430780a62a6c3108981021a1ffc2388a9900c62a9c088885310d63b3c4208a9d0f4a12ec5a68a9685cb173c3348fd0806b115c01a838905ca2a6c183863b152e117454c8063154e10a64298b4c860f00d41c482e501e20eb4183842908ba2a6403c83891536018c5538d670a26044225dc05300620b3c42987ff1302141c54e8aa11d722a7c98084bb21423312289c7990c422104550851306aa4bbc09c879101b6346487580f9152d144e81883571b6e030c5cf85eb1df21a9c9bb407980c62a9c5518d6700f1117601a838905ca2a6c22e83a7154511763ff8053006a0e241728a9b0c4226040868470885306e401a838905ca2a6c3108d670d7d0e9e8cc925c80f3214c03c4307806a0e2407883f32512215c17283e11ace21aa172c03507120c1c44c8aa305ca2a9c429810d0a0e08943488a990b364972112c05300622a5c9bb8181176a3f8c32e90e704490c1e01a83890c820b945538853075a07841838aa31db20e9c1ebcbd909290e9e3338853198d0c1e0188053006a1ffc1c482e5154e0eb432081e1130203c4183911907e616fc94486db0d123ea454c430784fa2d546a68495246a06dc77c858f0d2637fc36d4079908201e2172c03507120b760318a9910aa22441d681e11a6e10f424a82d787c244642df906f21dd0a2e44881e11da1)) (q (ReplayFast.packedGroup 6 0xde40838374824f014c018861909c61d12091d29f1575047e9468b1e821f2aec7d38aac80f713e4031869b0d5a11f435787f50ed61b3446a8cfb00f64eb467887910a8a1e643df806d02c62f0470c407b9c6e4fc203cc76d1a85006e69d82830f3637aa001c00300361a6c01ac003003601ec34e83ad006e01e401a810f07c20fcc34884f90ed612ec60d8122821f000c00d807b0d223f9427c869d075a00dc34c876b001e12ec03d8003075a03c400d81e109f221dc3e0872f1c92464c5bb407b8006006c348801b00060eb401b810f07e601ec4488fe51082047c25d412590a22c4a08fc69d0d323e3c43d800f0562319201bc1e10c7600dc76c407b83c203c41d6811f00f5043e00d9221000601e4078869b021e21ac9488958821f4a4453a8b01157a2c7c9f489590cae0d041e3924a8037006c1f9810f07c20b5a00dc10f000618ec03c80f1075a059400d8357024a136427c84f109ea033c4208127026204b40c18ddb0d5e0ab20c1c00f0d66223c6de412da1ea01c44228d4d11361abc0964127a1ea1364093812d03aa03e409e412d80de005400790f91c9604745b18341035a2dcc88587970ada1342093c605027a0754359800f111e0cc494e4125875a006c1ab816500e2000c087863b01e22114092860701f2049c09683a7108232e40c1852f0aee15a40d18765045e101c12d915704021e3c1828e3708fa47ba0d1cd4d0f02226c43f8e4908f9060e2da85c1001e4a1c3c0412d899246a4297401b82ca01c40788d65040608640fe81fb06aa0594037810f000618ec03c803501e20eb40d1801503060f7423e843d0e1e04741a082170c0a006c896872e8037211431d90f50f0204b400d849100820c445b1827514e22f6c53542178e1e10f431d8139180e181c87a84d916c606b45b987f11992123c18741ad906a321473441a383aa03e409c4183802a0f7435985950b3a1e5c1e84165821e000c31d818302ca085c0d181d50d660a3472f41a3842e000c31d8607042e000c087818302ca18ec07883ad01f21acc72f858f024e14b41ab81a3075a0d5c087806d05b20b4c0d6849107ba48fa10bc003021e060c0b2863b108a13d41d686b30c0a07540db8139092a12440698bf31135059631d83ad0d5a11f4357843d0446076c03983290926223c2e4812d09e218143ae8165042e04c429b884109a9085e1ab8217018104b631d8607025a006a111c47d087a1ab431d80f1075a1254248888f0652172403980d302720d5c302852d0347210416082228307043c0018079006a060c0ed807304b2076c03980f1075a2114356847d065210f4249888f10fe17240d18329075a076c31d81250c0e0b4c170821701b604b40d6830f218a14bc5a98229168a419c1b3425983aa043c001863b075a21147f28259138e226c359887b09ea101c09282d90925068e27c81a284b307540878003075a0cdc12c86b30c7613d409282e10a51096619b87710eca000c0878fe503aa18ec03c80f1075a204c23f880d04b21acc2ca812505a61e4c6ab825d07b22ada12ec3411b764fa441d4125824a0d5a12cc80d0ee21d9426c84f5055a003c15382a304b20c3a0c1c0030c760eb4422818309e213d429283a7027a04fc07c80d3001e01cc19482170922126c91a843d1026226a0c1c10f000603c41d6810d108a060c23e843d092a1244117887f0652449439781a2830721147f28183045e101c43d8b01161a188470d422f892a207c2484183908a271c44d83d6821f21140c193e5021d060e1d6822f04ba4464001863b0d4e060c1d386a3001e0c1c078810f06621244203830d067a0ff603980d31ad10cf60318e27265647ba0c1c0030c76018c117825d2232060c3538079075a006442084d50a5a0cf41e883fd0b7616447bd43fd8b92003c99983311032126a1e8cab71b762c920c1c063000601e407884d909f22104156844d03050976117825d021d0e9e06790c50271097600183ad04ba0fcc19ec30720c1097600184af0b8221149f28063000618ec03c80f1075a097409c83a70a5a136419e43a780de34442b485750cc909762e0884527ca018c31d8841055a136429a81270c0d08be4228003021e097400184f909b221149f2822f00f203c4031833d90820ab608e90f51b7638b212ed3e5045e18ec12e85c10a6a0a36096860684bb076c31d83ad22321a3c039825d06ae085c303812d1a22431472a853284bb18ec092c1250c0d08be0ea818320c20fcc07883ad086243e41ec82a305620ab48578d6901ae04c48d5418387e613c427a800f086243e41ec82ad01ad043e001906100c6211444d8079075a060c087884500c6271c71392910cb236ec8c74183908a226c4e38003075a13e408781559c4e4a42087c3f30c19000e01a80790006018c07883ad021a141c422825d165a33ec146812f05ae060c203843d087e003c0aa857d108a2cb4352834117be0d9411490d120fe394c82d80e9045e35ec0298031119a2364087422f845e08e4536418380a6043403182d707c2223c3ff8cfb108a2cb424a81b90d7e2bd44cc8634825f223c03183ad07e62f0421a812f0306124c0ea833702c600540678d68851b211459680631e7e0a3419e42d185f60b4219ec053108a2cb40318cfb0d4a115c19e899115ca2b9c2f5903510aa22fc0bb906321e50cf60318cfb08ae) (ReplayFast.packedGroup 6 0xc743e28809054e25242d68d39119d02ae38585090582200c2c080aa847f104c9df8466845b1e6c4668af6833f3f9471b888d0fb2067a0d4c5bd0b8622649a19119176e06a40ef842b166d066e31989e0833308cc7d54081871e19f467d8755063e2e6448f822d01021194740846b10ca218c12c8cad1a9223d44a585830b5a27b4850819912b219cc65a89f281030e3c18f822d0eaa247c5cc867d19f602047aa8fdb195a08bc12c885f10ca23d44a5846d0336072c43b89590ce618a411f85811ea227ca11fc2a705e627942d6422d87de4b02040c2f7080e1d541c7891f063e2e6433e842d010206840cd841308da12e4432886307da3524987822f04b6240c47f822d0086143428789dd0bfa19cc540870715c908b61c7831f0eaa330413a823f045a34e4107491f8f42247a216c2f7071e0c7c3aa867d0ce627d4042828d05460a9c49788f7129a183411787a307da35246e2846d0b5a1a3c21681cb046627924faccfb0f9216244ac8fa713e71a6c57249f184661f524f6c31f0eaa072c40082f513c92006400858310d227a615383ed045d279e3d1806510d127961c98ec28fef07841cd83f3085e125444c87f693c313e43b28c9b11de040430349dd8ce6292a4eccbe9155d27563f8847c93a7214c8a68fe313a3197415349cd876a37c24e4c3970b8616f47b58c48938b2c446ab8c669037124440d849493831cd48639087171126f68a68a0b054d26ee9c3925891570c7476540af815e0d9244ac791112a20a22f7c1d701ee04f200bc0172189131e01280210bdd0d4e45584c682d7383423e414986a62b32058c0b102d605224cbc6bf038e11c24c9c3e120d5263e167870c92ef0fac1e3497382b20f6a4a0cbe512812596151894c92830a9c8e74939886e460c7b587eb1d7924ce2d6805f129924b62cc8379036e10aa27bc0630fd21c9c39284f709e633c412bc303221907ee0fd8256923b262c2e4491b9a7a20046334911959a0e14551417f8ef6170429b4137826e05fc060490d84ba2462476cae915de026c8cc891c85b3239c156429b89ee16ec29a429985320b6414d48d58f86491a02ec05d1fca453458048d18736090202ec0d915fe3f9426d8b01132a21dc32e82a71502234402e86b1119d23467f28b01132a1dac467c84115ed23364208a8087471dec1d143c5958607841d68a6701b22bfc3a78b011fca0f1454c800315aa014426186251eae232431b813f018617c42f68687106a17442e9801d2199232606c8aff132a2b943528d7900610f1606c8aff158607841ac83c515aa014426186251f262b9435285ed018632bc77743c581b22bfc56181e1006e190476c8ae50d4a199c7f1860f21ce40bc43d865d10d60f1436342dd81b22bfc57a8cfb0c4233cc4188fe516f60b720cfc19f1fc9231e90485bd0b862da400748c58f920b02460c5bf045d22d66e185b4916738fc016423b855a241c11d48ad83ae1de409b47f5812e1fd488448ab80be24e2454c1b71cc12296080901a91274bbc3cb487f90fe14f2444c7eb0f2d220e3bc80c090ff246c160487da18e1c3243cc4d923350c96225832490bb0a9c7cf485198422514759800e908b3e0c547481f9606293c70e8cbc8b5306fc2d4480fa32a29aa406ca4f0c3a2ba2405d01321f11fe602d88668fe72cac58b91c3163d1f463a78a6e8f8f1f1c9a8479f81ae19923c9c12310751e067358a8c829707140df814b045d1dae98484db045d10fe41b8389037610fc6e882ac8bf7345c2fd42a9855201ca3aec2d705591d5e57c8c5d15a91d1653f85d515011cae7628aea88e7195c32a8dbb08e51c8e2618b8b0dee0b3432c4171854e08ba056c0e5070e0da2018c03102e1014e02980ac8e1f014c783470d80a63d4a06fc03100a6037a36dc0531cf11b5e018805317f111c6029847081c700c402980e2814b00c402980a48a1300c402985088d8f00c4029892c8d83014c01888ce8c6b014c31a43e380620f8a359c0311aed00e602980388d6300c402987d0837700c402981ba8d2b00c40298b588d1f014c0188c928a4f014c01885268cbf00c40298ff688e7014c239465980a64522311c03100a63a7a30bc0311d8118360298ffa8c0b014c01886948b93014c8eb424d80a609322dfc031191116d602988aa8b5300c40298e468b3700c4643459180a600c49a3457580a6417a2a2c03100a64612296c05300623112294c053006246fa292c03100a63a1228ec031202912ee01880531d7505be029816e894b014c0188fa88947014c879448f80a600c4486448580a6438a23fc03100a6390a22ec053006223b2226c0311fe5007601880530039045e0298031022d10fe0188fea887b014c75843d980a6316a1e8c0311d590f1e02980311d0d0d2e018805318e10cf60188a3a865300c472c430f80623c82183c03100a639ea170c03111510b5e01888ac85a700c445242c18062014c5a342ad8062014c46842a780a600c446642a38062014c45a428d8062014c46340858062014c042428380a622ca12ec0531191017e029805e84b7014c462425980a62d72117c0531181088e0298c08843329b47e98a70842f014c0188853181634a432e914d116a251c7a886dd0ce6214c38684e725ce06b629e86548347224c433418380620d2a0b2d3b91d4e29aa096c62515b1001e0038866820f)))) (q (q (q (ReplayFast.packedGroup 6 0x2bf43d287a715ea036457f862115f633ec540837f132a21ac1f080e109862b540788a4b07162a644b3913b15f22c0498f8c0b10c2250436081730d8903862f485f101864af42f140ab834a0a3a041c3391c11020606c8aff070a26543a3879b0102020c11b8343216e2e246d5820906c6104c28480ab045a3842055c3ef08b209642ad88088107036457f87470f3602045c4873305d61b741c2899509ca1a3c0418d4910120c7405590bd1c221164540820d03e20d9447d8a4b01c20a9a055c7470f362e2417583850956218c11f86a9015512ae70883ef0cb1020e27280d915fe1d1c3cd808117121ccc85b82eb070a26542ad80831c223fbc1f7865904b22d9418bc4130581020e06c8aff01021a3c1c28863045a2a02040c081105e0c5a040c7ff01b22bfc3a3879b132a05bc5578af9010612ac6e38cf30aba020218bc7ff01b22bfc3a3879b132a05bc5578af90106201425584e5062e371c6938587070a115c37c86f70ab6020471b8fe50fd21bb2255c0d915fe0e1422b86c906861794819840716022bec3f486d28107036457f8747070a1e6c25585831012020c2f2845913ea3842041c0d915fe1d1c3cd84ab0b06202418e899502de1f245808afb01061f042c38af9155e0e1422b87ff09ca1a3c41786f90ddb083447d8903047a0d8c20386d3934600b415886b19a6e228a347ccf30d0a02064ca80d915fe1d1c3cd886907da0e14679817b09ca410c12c890501022e242c3823d06c611642098805100220222c3c0d915fe1d1c3cd8d851a92160c25544e581b22bfc3a3879b106620dc67988690df205ec27244ab81b22bfc3a38995070a0d6422b879b09560fbc1f6858710a6452c28f85e50d1e20dc27286f88d1f214c1c283631af21ac483e82ac8bcb1b241a183628b0f1d1c1c2879b0b0e33cc41990430faa1a3c4ae93bf0826242c2358363063e14fa2c3c747070a12ac1f683ef0f36161c41b83430df242f4040c0810cb1161e3cd90430faa1a3c4ab895d082609644858363123e14fe364823c89cb036457f82cb0f361d1c4ca883703de0d1432f86f689571e6c4348dc51066410c11f868e83e317940f8449da23e000a241caf50906265445f8cfb0bbe131442b85eb091305dc2ba448381b2188457f405d932a0b3414188df04b2252c11789430dea1bcc85886e715f61bb457e8a81040619641e8825f0bd212a42f6883b0cce19f467d80c301660e744f682d315ca04344cd849d009a2b5431985c51d722be425584d909ca36fc26a806f00ba3b6493a81e31a321b4a0f1c48309120d5a02ecac303c6223402e44ab89562ff42c3853e873b036457f8afd033e21a416689950506237c12c894b045e250c3cc86b90b9a28544f886f30dda17b457d883b03de02cc32c82d313da0e7457c87d713362b543b285c51046223444c8b0113a62b0a50ac2cd0e19067e0cf8e1693e3265443482cd0dea1c32495ce37207a3f92372c6e505ad240657c88410e6a2bda468c0d915fe0dfc1c7838514ce168454c477f81b22bfc312862915aa000c52544a98dea12a2377c4bd0dde113441d41f1821a0b2c10180d915fe26543cd8747141a177c56a805711a22a64001877f15860fbc117825912aa22e402381f1010236146a48cc11a76160c7ba89f083e3015c165825d12020a0c46f86591c0200040f880cb1076218c2f548d181b22bfc3a3879b0bbe015c16583e1040626541cd8357018617b42f584bd0dde33ec3438863107608bc14181ef048224ac2cd895907e1179606c8aff0c42183c3148af515ca292c2f288d11531179606c8aff0c52292c3128ad505961d1c3cd899506b2000c56183ef142a418c67985e501021bdc3708658942b036457f860f15ca188457a869b1fc928465408ac30596036457f8747141a2b543cd85df06b226540018a4b0c5246f402b822f0aea215c1a0883b0dde497c28e4a0d8f36036457f87470bbe080c4ca86251b7232842618bab18ce0f8416585e92542030c37086df1502196400e83570102031456183ad14951dfe1ac80d915fe0dfc1c583851502292c561800315aa32843bf8baa94131a1c33e83590d4a036457f8ae50c1e1d1c02b879b132a3b348da908d15aa28241c583851502292c0018ac294131b8441b87470c1e35cc504901f058e20244028dd110b9282630786df0c45256606c8aff0f361d1c572860f14121a9402b8959010217ac6538d45097a3c2400e495981b22bfc3cd874715ca4364557860f14121a9402b899514ce2844117895907c22a041cc8a0d193e4cd46a24a0d9502036457f8cfb10c62814580914b229a3f8c153495994ce4364557862d10e2371457a8a0d12b1284686c8aaf26123fbc5808cfb141b28145404a098d0e41247084a05873233bc69b4a0180c621cc4908a81108227ca4fecee515f527e658f806315f127ce57b8063162d27b62f692a1019527864298bd71c4a05c24eec3b5019a04d2497c9451e4d232e9cc82b686e30dc464a4215842a1d84754485f8fae209a401c8611d9e1b1a0dac86103691f1e042919c8bfb19b4675423b8dba2fec245823a861f214c6be86bd10ce21ac187855f0945143e41a88cb1c31143651e93628973299c0318a7488db08e42088362885b19cc4ca868504b108b611680d915fe1cec3e386870d0a265433e8869106608fc05582591a4e) (ReplayFast.packedGroup 6 0x69457e819f08ae1ae44ca884115ee082456a828b15ca1a940138fe325d2389406f82ed13c221ec99e86c681bf26541ce82070952037c36f8b748413014c0708a4b14ce036457f8995098608247ab85ed2542266c06289491296147412c8c67059a1bea0e9c0d915fe0bac0d28afd01b22bfc19c81d3069e240217ec1a515fa067c60e82fc86e30ce41d5849284db0eac13642fd834a2bf444c819f01b22bfc22b899505fa0dc41d781e9149627641e183d70b3e171456a804f0352299c7db83c50f32231c3688226878b219c6e2856102f615d416583c487af0bf40d28afd033e0ebc0f489d90786292c44c8457105648243cc88671b8a0f5c64c8af687af05ec4ca83d705961a142ba43d782f6036457f899517121bf457c85610eca1d9c2ba8ad514ce0f161638a16875f0f8488c88690b861e649044371834a2bf40cf83711192233a1b8c1a515fa0cc46d6432f8f4a096218ec99f15f50bf60d28afd01b22bfc0e9833905d7299c3a788ce83a71cc40d28afd1132036457f882b1b92363c88c8ad503d21d6402781a914cd06964fe8b011fca074c5ec81a483a70bf454c89fd16023f945f441a588ae27f458082fd15323ddc7f281a50be62f4c6bc82a71252074c3cd88ce83a72a644338dc502f60fc41658a09119d06964fe8b0103a60bf43ff8ae505d62b5442081a485fb0bf44df8aae85fb27f45808fe505fa21ea18acd07193a00220e9c7ff01b22bfc42081d285fb26542118bd305b90bae57e82eb1fa62be2175c63305d6036457f800309f22d4c4db860685d7214c4ec8a98851721cc1458af9062a26fc17e8aaf05d62bf218ac6991ed50bf64e4839706ea2efc4df8c49020601c44ff8afb00de34643d691b12412150c17e800e85d70f0c3e1832e85170e5c319819b09f2181c6d68939075108b64ca8af519f60c3a104c0d915fe08b4104843b160108b63ac8831072e0dd45df822901b6349489a8203018617846638356841320c45ec40e181c220c435280fb0e0e300c203887b160103860708ad500a608242f484c3119d082610480e100a2036457f8053072e265467d892b03c20b6c3fb8f9316022abc5728fe321ce0b7457e889907ad082606c8aff0052014c0708ad51b72299c3ac8051132a0f841f9822d155e48841458af50d0e0b6c7c98b0115ca3f8c87382dd073a0bb41518877139e3de2070c2eb01c208241f083f305150bae352828f984a3d12104c0d915fe014c1cb8a6701c217ac0618357108238141018af725de1d3c6a28afb0f321e6c3c88d1915f9038606c8aff00a626543338cfb12560b6c3fb911f00662c045578ae515fa3f8c87382dc80a7036457f862104122bd2014c02915020dfc06c8aff01c22a641c2838b07122b0c5258a6700061dfc0f08ad5051e2bf4998884122322bdc2e187890e9a014c580428f81b22bfc0708a990716292c54083851586000c56a8753119a06961478af681c300a454081a50412038446742dd9f2e0a9c306420981b22bfc30786250c522b9456a849d149503860d280e124422abc0148a8101b22bfc104839314ce0b7457e8899067227245cb8b0100a61cc439a882b069e2be2029ca67067200a444c80e124422abc540837f132a09b47a5882b10522b543b387991eae014c57c426d8f8209b216eca6701b22bfc4ca87470f3633cc3428687145e014c2ef8af917fe451432c843915f63b3403c8ad4841306940709221155e00a454080d915fe2654525820914ce0b6c3a78b0105ba2bf43cd8f970c1a177c88f8ae51fc6439c15342dd88ae0f12104ca4b034a115c1ac80e124422abc0148a8106fe036457f825f0b4203c41ca8ae50d4a2b5449284c324764a8421687a71e3d06960709221155e00a4540837f01b22bfc4ca8ac3071e0e445338a4b11a22b94352860f10822bdc4ac8afd07462b54261874d24764a843428afb17fe259c738872281c32a044678a81005203841e1837f01b22bfc4ca81a514960e441c58ac315320fcc217800b12562be41048afd113230ca104c6dd0e6a4b9c3cd8cf317b621a434382cb0ae90696540802901c2036457f81a515320e141048ac315aa07841f9874d26622bf4147c79b141a3b320d2c10d150200a4070825f0d720dfc06c8aff132a168457286a50c1e0694561895915fa0e8c56a84c30e9a48ec9508685140a2c0498481f184b24cda0d2c0d915fe2a0401480e101e207841f9800b15aa4cc457c84c324fa2bf2070c0d915fe299c1c9838f0712292c56187f7153100a6540837f01b22bfc57a81a514ce0e4c1c7838914962b0c54c88cd15ee0b7457e8029025e426c580842915c900a64668af71502069406c8aff14ce0e4c1c7838915320dfc67d8af50c421d3c561822d01c2130c56a81f10dd612f43d280290f4e0b7457e8a4b132a2abc9108a33045e166c0f58bff0d4a3ae46d4422d87c20fcc106c67d0515069654088cf15020dfc06c8aff034a1cc43a6873515aa2be41048a99228a0dc45f7420981b22bfc1c2838b158603c452541a581b22bfc57a862119f62a041bf81a5070a0e446808a9914962abc104886b1fca11143838377108e2b92104c4610d7d07c6310862d1a8a177c1f08203075d069657a80d915fe188467d8ac3034a18b46a283150596120a0d2ca8106fe1e6c57e8339034a385c7f283f3086a223c24941a58f36)) (q (ReplayFast.packedGroup 6 0x2a044ca81ed08ce431c0df814b04b60f344738aaf01de0d9454c84450e0d07b608680d915fe00bc5618995080e1c1c54c823f0f4e096c47382d701de0d9c11b822b03da2be453390cd06990e7601784db158507ae01480d915fe014c57a802f15861884000810d15022c044ca8e75107607ac54c902306861e9c72d826784b6197c46e89ec83d7014c57a80d915fe188473a802f158626540b5839b15f207ac57280890e0e08a420383252386119c23290c70afa06fc0e282ef02e107ae0b58af900a62bd406c8aff0c4239d40178ac3132a2e4c0f58267080e211c1bb426788ca431c825822f054e099c17791c283d706fc8bd846680bb13d40074001821a036457f805315ea18840178ac3132a33ec1f683ef10ce1e9412d88dd000217a473285f080032a0408680d915fe33cc0298af5005e2b0c433805d14ce0ec41f6899507de1e9412d88dd045e2bf431084b5098612f456a86bf00961dec0dc839d03d600040658cbb0c760e9c2788532873b219c3d283d1205e1a542f5405d805e2b0c1f6899507de1e9412d88bb01b22bfc014805315ea18843a78361040e01721b0ced50d7e011c231827486a70ca436d86c2869f16cc1b0434d8c9a2b52191c24b1a0e3dac635402f805e2a02116c7170e361b8c27540e18f1e342441340df884a351a03dc2cf125235ec1f8402f805e2bf403d8af901c22a6422b884115ee014c57a879b17b62844316402f81be01ec57c802901c22a6457d8995071a1f6444782ed155e48844428ae50682101c0178b8d0afa172203dcafb00f62bf43eb80df2776223c49b9121143d037e070877f08ae014c1a7407b80a633ec03d8fe5045901ee0298cfb01b22bfc01480e115ea01ec191822901be33640018ad48647036457f807b15ca2bec50384d91f4d01ee0298cfb15ea01ec66c8ad481c30c8c0b58fe501c22bf40298cfb045b33cc46740e1864605ac5808afb08ae014c06c896701c21ee4116432381b22bfc22b805306462cbc1a6834f845a2c021a6c32315ca2be41ac845700a62bd46478c03137e036c5579221146628bc0298af501b22bfc4ca8cfb2126418c4da8d8119e6127c1a9432386b2036457f845700a62bd44ca83231602323c21d8707137e292c557862f146628bc23e82e719f61aca191caf900a62bd44298c0b01b22bfc4ca89bf155e28cc82a82eb119d00fe3e1803f1a0621dc20380db105e31e41bd42ed911e11f43f38f0085d74cf4360416b82d60bb4540416b95022b0c1758aaf088a036457f805302d62b9457a8cfb196a339c06d93d114950bae54082eb05db03640b58ae515fe10ec93242eb80a62b0c67d8d0085171be463390871265098e42e880884470a9c856852c833f18c461f405380a62b0c145839d05d60bb4580819f04462be41318af72612453432e80d915fe2b944ca86a50c1e136c4f0426381b22bfc57288791f4d088e11182eb033e014c56182ed16020e74591826305160d347c0914d18162abc32e8afb0646097c9bf834f15ee1dc43d5831c869f036457f82eb033e014c56182ed1602302c8a6865d054e265497b876a869b0d3c5614323810a2464540822305d6299c01480531586036457f82ed16021ffc4ca83990746292c4208af726120c8c7ec86c084472a041768b0100a62b0c175819f073a2b9456a88d7153221dc32e914d0ffe098c111870b228a299c1a68a4b07362f542be82fc869b036457f82ed1602014c56182eb033e1c2c43b865d229a1ffc79282fd85463de2111cad501b22bfc30c8f65132a2be43ab8d810e82138c60588350bb2036c38c822904460dec1cc8a6685db036402982eb033e2bfc56182ed15320e1469b826305160bf422d8aae85fb102417e42ed85d6223466f8afa85d70d345808d3715fa098c14582ed05d50d36429887300a62b0c57e8f8110f621dc5e98aaf15f6147c3e18af9051603640298ac315fa0e7435c8995069a1adc2ca928527461e3c12587310dfe1e6453387850a0e4c3a1a6cddb109a0d34540439d84c60a2c0298ac31b5a1a6c5808f8105d50d3e46b8a98863b1b3c41242fd86820f9c6b18e5d079608a49c042eb955e33b457d42638516101c0db82eb012e0c24182826305fa2c0435b803f15f62be48b28cf085fb098c57e82eb088e2abc176c05314022b0a040c0811501098e175840701b22bfc17688810896111c54c8aaf0682098c56a85c5245606bc533924b15f1098e06c8aff05160bac17688810d362b9417e8af7088e2abc2258a990682014c561838505fe0b9c20389950a0e1d3430c8d6325521d447b280eb01d2098c18e8a670ece2be43ab873709c6172411b85bf0b063caa18ec0531586036457f8385155e1d4407480eb2552358c35c899504560b4c479922107ce190c0e5846684c73d94412882b0f32167c2f282d305ae22dc15684df0bee145441a804504c61be217ed32515f50bb66348b0085d7101c69b8b011fca21ea145ce0b160234dc3f88afa84db0e845ea4209861a06dc2ce800e83a70ce43fd405380a62a0204fc5c50ee2208a046c78f05620aac04f800f0a86152c04641a58862270a06fcae51532036457f8a4b0a42373c701405395f6069457e889900a638bc5804053834a2bf40cf82fd15322724029833904da48241d7933103be0c72029c2fd1532014c0708a4b14ce036457f802903a6) (ReplayFast.packedGroup 6 0x1fc4c28ab31b2e35f45d387a5094501fe10f82ed0fb211dc1718063000221cc3ff82b3107217542ee85db1c2626445758ae90e6a365c5198ba70f4a0b3c117825911c6255416982371b562fec2c485290fa60dac5ef807f071603ba159c7d90022018c000866d0cae143c5d383c91075087e176888f00fa1f6449b912102550836171801100fa018c5628ac7155225ec8058bff0c4217a410685eb00ae40bc25e83e90d29066624587d280fb1f64446888508b601f474882b30fb222c40cc8ac9043e34da182c6df0dc2188a10fc07d0fb23a4415988b103322ad41f3801121ba482a0ccc063036e34dc2158305140e4eb42588cf080fb036434d82b305c6018c000869f181e00441f887ff0fb20b8c159888d1d22101c34f8c0f00fa17140cc87310e6a20ac5598a9d158e0c441c28e5c83331ffc3ec82e30566223474884070d3e303c03e85c500221a6c0318001043e26145568a9115522acc2ea83850dba190c41d8343068a0fec70c8fef0f321e94117882305a61dec2738a5f1a2e06621fdc0630ce6000210fce910d36018c1fd8bd1043d0fee17182b31d221a7c607806300021754339801122860d0468092c687af1dec0258641214901f634d807c843f00445e58ac080fb03640318001002221cc10f83f107ae4f2c1fd881100f90fee008870b106e1cac36e899d15b218645ca891c80fb004420483fb00fa2aaa204c0110f7620ea1fdc61909c617ea1ebc0d900222a745528e13166a0f5a10fc0d900c6000410f810d07f62a944c08b3508e10fee008806300020fec1c28aa9158e2b041c1c34107050fee06c8063000200441f8c12315e22c541c1c5d51801087e10f835f81b2444c5528383159d087e06c835f0a06004410f8a9d07af2a4436e83d686bf004441c85d5155a2b041f3886b0ca60f3210fc0d90a06087c36e80d910761e4c29587bb06820d7c68a8aaa87af20ec03e8c5d0f750b8e17183d7264a34da1ebc2e3111a2d9a1d7c5e9004a18d2171c7d90f561e3c29c801100c6000467d8f6c85bf0364031800115e217540088e630ca90b56008886a8567223466f42ab80221fe20e1c1c326fe209a104c0d9165906460318001002233ec7dc4011802238dc03191e28023004442a800082c336944b9408d811a1e420afc0cd018100b606c86b11109004e06c86b1005900460318e27002205740af80d70566004c3cb89a30bae33fc2a681a52492114a009c0d900c6389c008815d1a323d7c328815f01ae214c6868013138e05844178693001e392c10191b482c3214c017415f81b2018c429802f0ca2389c00883af002601a42a781570cc205844cf89c71c620ac49d68797163e1f043cc854f105e0b7c03987150aee364a009c85313e5004600980630022214c017854f0cca389c41883df07b60ac40c8815f20c212cc6678af28027018c0088853005e153c33286671c4e20c410481b70f2e0ac40af8e3d002500460318853002203640318e2705aa0f741558b83109247d45af866707b643e44188853005e34344e38ad1162e1ffc31085e9098613142f58fef018603040d9800f0afa3d8a16ac2e300c6389c42983f105aa0f5a1f8c06300210b5680983fb0a8e0b5440e879e85c7018c71382e30a8e1e341ee901307af03644298d0d10850b8e06c80631c4e0b8c3e088310b3a40143cf866723ea08241ef82b120c2236c597823516f603021e2c39114b10b8e15583dd05c61e5216fc82f0dee12d416f43af82ba055c2a7891726f24a540398541001d032631485e90bd6032432f439d80c600021b4c1c50b5107f60fe8fae869b113412d41e59582100c52241a795d2335c56c4159834e079203bcd97160d014e6ea8072805f461c5954029a03e0b02000c07715f2000470b8fe51c6e00a4418882f01b22bfc0298af5005e2b0c4ca834d02b21f043ec87ef15fa1cec4ea8ddb15ca2cbc1f088711a4e4bac0a54159869a01dc57c80011c2e2a047f28029106620c406c8aff00a62bd40178ac302b20654357844915ca2cbc4428ddb1146339c80987ff1496155c7f385f70d7a3c8c2748a990b5e11b44b2434d80a633ea0acc07715f200047f28e17005220cc06c8aff00a62bd40178ac3132a056457e88a3063222145728b2f080e111497c841b0d7a3a0454c81c508da0ca20b5c259217505663ff8a81000220c406c8aff00a62bd40178ac30c4217ac0ac800f0afa210457b90211fde39d47b141598002385c7f28e370562111c4d14081a182096a03bc0d915fe00047f2816b153200bc561805315ea18844188cfb0bd6030c71b87e91c2e2a044208af7269a40840408ad515fa1b3449887651c8230dc50f84f709b213cc122807702b2220a0a5c6bd0bee16040524001950200bc561805315ea000452581c701b22bfc1c8862f029626548a6834d082e2f9c84c82a706cb35f479e822e869b21ec0a5430798be40ea057c30711b202bc0658177210902be05980ae860f238c1538f6105ea0da213ac6210bd63f542e983068003014c4208af719f60004435414b9502052c467423f8e0e1ab4192422b8eaa09d20f6c9350581052e0298af5005e2b0c0a58a4b19f633720f5c8352055052e0a5800110d1052e3d280d915fe014c57a8621029620d441b8cfb2051052e580800100a62bd40178ac3005207ac352839d0ba217342e98839021a))) (q (q (ReplayFast.packedGroup 6 0x57400046a78d4e000234bc69700011a4e34980008d231a44000468b8d160002344c689000115362a680008d471a8c000454f8a9e00022a3c54700011a960088cf28d1f006427f87008cc31ffc16f452790b2149a32fc0210dad196633991fa8ae315c441f447590aa11d2329c01113d511a600284688a2f0ec428b464f906619522e4c81f07e10496092846081471724051464b8ce631fa324c0971a09191e104938e8b232ee42c84297852e43ea31fc3e912ed18d642c89bc858b1d941624631874235aa317c629237918b600888668c473cc41f845fb89a638b21c6c38d173906ae0d58208833f1d644f241978726067a071c7591f6d02760cb809c80b3016407145ef90b245321d1c39b074515fe3bd857e8bb7176c89d44ef8e7e13ba2f2c0250cbd008e0118658886f10dc623426d9ed609b214dc7650535178e3b6923c8383223c0e045e1872e4b6a0c5cfed03150d761ae92008bbb1d7c7f045db911e2e5a2ecc3ab233d04ce3af81328b9320341f845bf922211820c0c18108c501a6034802e8b6743c42314105820a118207fc07d01fd16be9ea883c8b534edc23b45a19bbe43ea237c46f1079161e94490fa8b074b5c87d4581a42a31622b3d26721f5150e8888c5889a73934017437b9c3a0fc219fc9cb17390a6659e883c8143132c7e3406b928a01aa031c04b0eda0a6201fce6d01b20dfc53d8391147e160c5978a7f0142159c2c08a7d0096018c5478587150e150c5458b3d1dee2ed4681803f10b6036c2698a79067e0dea2c3c76d17860a6499f8b3e80c7160c031874501b229fc0508b2f06fe3c2a2c0c58314fe02842c045839cda036453d8391147e38cc8554581950618ac06c837f0b022a1c2f98e6d01b20dfc2c18a270bf1160e73680d906fe20c43a28063151e30ac43d45818be6360406d837b1fce101c418874510f63582050ca831cda0364114824b150e028453e874109c618fa050ce6d01b2092c543822914f60e4451f854315162cf42c08a8f1dee02845da45818be6018c0008e6d14f60e4451f804b15062cbc1bf8e6f01b619a48288f910835159e06c8391147e03dc1bf917106f60364221884485b31d042718f7f1c0e1f343e782d88ab7110c1bb454394f62a2403e8a8f0a86190431d854b1505150e544807d151e29ec73680d90a862a0c0f3854b99d229fa2a1c0d91cda1dec9f1804b06fe17bc6f685991e310a6612587df0532427c6c342e99b5a091c07d83a506f107ce0f982e88a8343145b6415fa18a057a1bac375072e0e7c31e40d981b22cca299c0d90f0114b606c8e988a5703643f9452981b21e4a269c0d909a5148606c884a8a3f03644e3412381b2048a28ec0d92049043e06c810e8a2f036428b40ff81b203fa287c0d91ab102fe06c80be88030364200450381b21ee227bc0d91cf913ae06c874a89cb036497844df81b23fe2262c0d918c112ae06c921689530364922449f81b2191a1e0c0d90781122e06c8a7289070364585447781b22b3a232c0d90c910eee06c83ba877b03641de446381b22a92230c0d9164d116606c889a88a70364451444781b22b82216c0d915e1107606c864a88270364327440981b2295a1fdc0d916390fc606c8b14870703643c242e381b21e0a16fc0d916610a5e55a8d6d1565085e14b83b5009d06b6109928a82ff280c21b841c80ff036422b8b0b0cfa1dbc06c807f02fe01f43dc802f002206b406c8001185a21ec55284070e0e2a320d6c0d9151a4c8c83d80d7019e312a0bfc0d900fe2c2c008817e8323040c608417f81b219f403e802f08ae340487d88d710f62a942038ecf032205fc2ab80a907c22a3486a8707108200041408fce82ff036416f89ad045e0fb4435407f81b22c2c33e807d005e26b40088b2d15e20b7c68090fb00fe000405483ed02fe01bc2ab8547045e425c58e8c0b032345344e8417f81b22a345ec92fe80ff173433e807d005e1ffc8a6847f01b219f403e802f1a0243ec43d84071a521f049a585cd042e2c543d5886b011a2f8203ec2e300fa01fc0bf8191070621cc408806319f6004400087ff035a0e36012923b132106b606c8b2d071a2c0c5738b0510d648ec1f783ed097a13141178b93128606b20b5c16b1a550e36673847087070364596806319f600043ff8b0b01b226b44cb42df838a1afa140c7a51b2d09fe2ea8eff0cad066627381991b21064616f807d0d5a1abc0078b710282064212ac66d1505083611b8dab1ada16243e941c3960a19b499441ab81b21ee40f38e2282ff083416f802b08fa095406c820d05be00ac3ec85d702a601fc22b807d00c624c461b87651c82432c2798c0f13063d1c4b988211bfa159c0e18d1f03560a0413f817f0c92033c6da425580fa08343ec82df0bae023401581530022018c17687671f46281c12a8bf507c23a0a176c9bb0e490b7e03e807f00c633ec680811c856713d4192837c841b1e6403e806300221ad203fc01100fa018c03f820d0f3203647318866841b036403f8acf05da1f6403e8f3705bd01fe10682b305c62b1c03f8063002225ec4338063000200441e1897b13121e943d3862110d60dae2ba82d382ee422a159c38d00fd083603f807d071a2b1203fc2e3002201f43ec80630002083423b82ed043e01fc5828a9b15ce2c0c1c18ab080ff083403e82ed165e0b8c00880630002) (ReplayFast.packedGroup 6 0x2cbc679887b0d061a041ad8425084e0d4c2fc8869059620d45ab42178c9a012c10ac1e10c820a1c4b7421182ae2e0c0c980cd0a9e00020c6ca7d14ee25f4299822b151e005c5458a850f32097c06c84570022063467986870cad063653e8a8b0a6608ac54787cb002225f400b85af150a1e6412f80d908ae34ec434817b031a20243cc8a7704562a3c008801710d234ec06c8a850b5e08441658ecc842315740bd8a8f12fa115c6dd8574831b0b1c2da82111916130448a86e10d521bf200bc533107a08ac547801715121eac77b8a8b0022036478b8dd903b619c43cc837f031a38cc10a8a7d0b4a2a0c43483e10d96125210ac7610096190469782150ae6003c0998779042d0636299822b0022036478b81db151e0dfc0508bd9031902860258de51bf6085405d84f301410636299822b0022036478b81db15162a3c1bf8a7d0b4a2a0c43490db07c2124434b832d001d005e53b883d12fa14cc1158a8f1e2e19c43cc825f01b2115c1bf8a890f561ec46ec8a8b02ce076c008865714fa012c3ba801714fe183c0c6840706b6107c7378a79220a4ffc1b4c369001d06361159394802f18ec025867f0d1e04fc0078017031a4ffa347c0f90cff18ec6fd4671845619c22d2c5ab0ea61ae4008845910120c442d246718ce23504547467195062a3c3cc90db0d2519ae02587750c82397a32bc75310d2418c4028f77058e16d230bc63711dd184e33681b48b47267c5444017935e005a2cfc54d0f1d14be0ab80008a4b0ea49b483768a2b003c4a28f3a89c3369c2cd406d80e201b432844b189fe12ca246c75b10a111f6344868b00e5112e0ec894483a722640e9443f8b8a346a1efc77311320ce40ec8c05134d0f4e3809389020617820fec00f274a4e640fe43bf8d1e1a9c428421783b62772048c339042e02420fec0d707bd00560b18015019d027604981fd01390ee607d926f06510da60ae83da86531a9c351800e859b19fc65242c9a43a0002159c4e71ea10abe41d8fb9068e149214cc0c50bc9043e115810f040b210402d410f8f3208ac1ce807d0fd2054c3c8820504a6112c79d82b1055e4c641df84d90962043c00887f5053108163cc81530fd201f469b8205056633f2102c15300fa0814159c453180611f44af42998292423a139c79b158e203c1f8414987ce21940a440139f3a004a115c01f073a004454487e90455095641e839d05a62a2c12a85fd14f9095611686b905a62a2c1ce82550d4a2a14229801f0ebe22cc544401f803e2a14544807d15160e740a0c6730d49007e1698011003e2a0c41e822d14f62a2c543897d028229dc302869b14fd05061398a7900220e742e78673206a0f845fa81410cad09ce116839d248640d2118c011045719cc2e78ce282971e64020c0112165007e41e822d14f62a2c14c8a8712fa0e7435c804114fa184c53f801f0f822a24782848c803f16ac3158807003e13840a5401f8b560b247ed862b0a2a14447b4801f1831052e2d586c30cd60da2020c22d107a1ae401f8a7b15160a64543897d073a0f4c020843f14b60c7c1598a7f165e1754139822b234a39bc11887131fb632b4166814b0c2e19bc0d0832885670f4c14c883d045a29ec54583b9087e013452d80410d7200fc5438cc1045208cc53b80fb0566181a1dcc3d3077210fe0258a3f045a29ec41e8d7507390f4e1ce883d045a29ec1e983b90eea10fc31d8d75147d10fe41e93f314fd0ee641e822d14f6141c3738a87073a0ee453f91a509ce29fc2ea86b9107a1824232866905ca366c2f48e5b0ce204341f1cf0911c10ee61168a7b1516296c18f86b90c120e744be88730c7614bc1428a3f0782168c1ac910f13be41e420383e307c229e43e3808b1b620ee21e9c6b9087e0e745448f05045a114c4ea83d28a5f296c41e822d14f62a2c14c8d491fb61e643e08a89091b114c1e9443f873a20f421f86b914fe2cbc8d284d90a5e167c12a86bc887f20f425a85cf0c4244aa116c2d304590b9e5418621107908b621f8a83107a18841ce843f151609545418c731b2e1e84008886b059e1e64544822d08ae25f46be84a3045e123415382e708f912361ce8195028a1fbc79c422d845a29dc21f8a8308ae20f44be839d14fe2cbc2018e6f05a62a2c00882551b2e35f443582cf18dd08b621f822d09191aae78b85310a65123654582d380fa2a22116ca8305a608b4542919907390b4e41e8a8308ae25f41ce8a7f165e175400882550caa46946be8d9710d631cc2538559094614f44a1843c845b1ffc3558a7d091a0a645438a83073a004412a8d9710d62a243cc86cd05a62a0c1ce8255002221ac6cb82cf12fa08b407d8a3f08fa0b9c35946cd887611bc8bf847d048e4aaa116c97d15060e746cb87a10022095443582cf045e24ec2f986ab087631cc5ad8bed04591aae41e8a830bfa0e7221fcee5151103ae075843e87031aac231838109151b26215892e8d6f1d9444e46b584a22272358c8050abe201a184c08906121c1a357d2611b010c9e1588b48860b20d4182421184220c9a234c73908d11ab642a870e8d1b0e5c7df464f9072193a332c011231d02362eb808c839f0e6c0e746518ca21a3200ac6510029058e32881628aa319442a840018cca00020adc15b0001035e06b80008a93152400046638cc600020a8c1510001055e0ab800082bb)) (q (ReplayFast.packedGroup 6 0xe34238408d82ae267c046478d98161b020d7c1af1a6d1e263b38f9d1b591e1600890e713c11e0e4be84708963153c258474587ee1d123c0c7d70eca363c1cfc331031b1a4c0c6406b91320ce41cf875100d51dfe0d2800f0eeb076424a476f8a0600d4711474b8e962c5a304c6090a062d0c07d83a1125a3a523b5cdbb15391d8665f84828ebb1ff487d475780aa2b8a3a8c1d9087212623a5ca9d1b762aca3a2c1a5092d1cfe1cf8c81009e3132192c32515d11cf61d681db01a604fa313c76d09f21a9c313463b9ed6149216bc2d70b5f3dac5ea42d7a5de165c2d7871c80bb03ec31d82d71406017231dc63b168519a62e7866920d51cee58787c325c51b1e4c386c68e6f2a6c52693e115cd0d3e42d8eaf014e3a3c1a0841f069d1cb699c8b108e572acc6338aaa8e4736ec803471b8c4a2b7a372d2af14b51a7e3078a7e8ad3003408286250c9a2b7a050c3b501410bce179819e8aa310dc00741a195de34a461a8fa7196a0bdc2c481a105f90a861cf824b22c610dc68f82a08823173453f40e981d239ba1f1c5690aa10ece4c586e510750c963348c730bd2469466b8e45076637da0e2c69f1a6e0c9489b41a78cd2173c2f48ac705ca069c57485070806071472283b307c50a2e1c284111ba220dc14542cd859a0a6223fc6690b9e2164430847f076617a432a865d1416128443f40ef91d203ba389c713070a1c0238bc85916764dac2e7845d0cd2218423f466f90b22cec9b5845d0cdd1c561908a0f12e11c4e3108a9a8cf720e47f8844c876719ec1d940b18b9e02c22e8c309065111a62e985d1045e007449d83d1171611a2058c5eb01623ee2387d00f0a051b2e1bf86ca8e031884562468fa1c21f1c17b868e8337183c3128af303362b8a37fc60f0dfb2ba439a8aea8df7130c4cd46ed86fe0e947368bc301ee01aa370c7c1013e2b7236fc385154d1b6e826893285d30e941748e6c8daf1b5c3f68dac8daf13e474d446788d621d423346cb8eda4faa358c6b10d9515962b18565194d15ee2a3857a8da712f43ae4315888213943f5850106291b4636e873709c6246a367c9550fa900c62e680308d9b334400746cb9266201a361d22122991ace8a28bef0366053a355c837068642f439146758cea3292354d233156919be58f918d186907160e2866f08351a3e179852a8ce319c456246838a8e023400043a594f60e4451f4063874a018a33fc34905c119c6586840f1561195e0f780228c57119c43d916b14b1079654981e5158916be2c9888885271cd458b415382a61fa4176421384260a4a228c38f1f02297a17fcad1071e29d2083c243020d0a4e1218c4106f20a4c0d982ff08a10e061c089d708ed168e1288106862f104418b454189f218cc3f187650b8a3b743968e490a6a150402645338b2a2e1a00cc01913f62e1c037855088f7077c23d9064852b0a4c14a877b009d142640b8813092505161f98144884b19143c7436d8a9e1e3a1b4ceb710423a2c42f42d783aa1a3a0a3c3110a8e3f3400081b1200105160b0802b0fd606941b441438e7a05140a1814704b2096c2848dab05ae1b8c26e8714802f005c41e4353805636b2173c1e10d26069417383f510290b9e0f0847d042a151c882821100e5085694a818d8d2e003a0b0c02b0bae1e3c2a6854f0a8e0694007910512e503663e588c4802f06340868a7701b2115c1158a8f0022085453e8161150618ac00b8a7f0b462a2c6758c1910f61a0c212842705f20cf2054c9450e49005e2d78a7901b202a40d2821514fa0584541862b04562a3c00882e7002e063408684570c262a24188c7eb0b3d02a60b0853304560b9c05483e1031a03641bf8311092634c422c876706d90c4610a8a7d02c22a0c3158533045602a41f080d906fe0c4419c8a8b08b21d4c2d58495101206e443286c482c302a41f08533031a03641bf8083031a03640f0821514fa29dc2d78a790a6608ac547801105ce02a41f0801704be115c545835314fe18dc30a879b15122a1401586990ec2069400788ef02c1185686d869086a72a3c831862514f20f844be9049044a15d432b90db057e1f04544847d04220d4c3c742158a660b9c0c680d906fe012c3268615042a2a0a30ac18d0a660b9c3268a7f0c2a03641158a8f12fa115c2fcc67d061d02860f08641014116be53b822b1b762a3a2d1c2e701b2063429980a907c20ce400b87670b4606f47198d308b471f846fa882685cf08ac4368a870a6629dc1158a8f01520f841bf818d01b20ce47048a830ffe043422b85a305ce00446058d7901be16961518953054e19f408882cf00f61ea4519833d18bd168e2998a7704562a3c05483e106fe063406c83391c122a0c4be84570c42004497b867d02224c7c6058d790f4e0a9c11783eb00f515763c7939706a7151c039408d82ba346404640a994ee08ac5478353151625f4429855d0d0a1a1c0548a7f0b9a183c5eb88691eee35e43d181708153157433980a90d222a0a2b9cfe31af20b022aec22b18a22a3a1a9c353150602a61158a8f10a602a2260c87719521af21a9c0d91c661aaa00bc0d9031a005c1bf80110f3221a41f085a303b638cc40d42878dee1bf437082cb0045085e03e8c58831b3c5c41e4017907a043400b8a850f3229dc06c84570a660dfc545822b151e25f40c6801110da193453f82171506) (ReplayFast.packedGroup 6 0x2a3c2078a78887f0efc195cf1b0ee211245444321877e3c6c05a8897026718cc44c8ed903be36b43da8331087d02d641e8f1b016a0efc1908697096e1d6c4a281330d1611f43da86930656003a099c1330d2613320fec24926c904ce2e284fb009a04cc0fe44fb8d2606f225bc6970eb6251425b8693001e1334345847d0f6a0cae19588250daa209a266c9450eb6003c348852f0eb61ed49cd831c896f171432085dd03fb1ddc3ad86c903f90c8654780b5077e3c6c37387ff14f21a44190840f94f64b142078a7f12fa389440e83e58c8621f2190cf1b151222643ad86d9064102d641e8a8f016a0efc78d897d150e13ec53f84110c1e220443c83e514f63f144f083ed103a431c54486cd1dbd0f961f28a8887af17141eb43e58f561a4c0d284cd079f1a5c68c40b5951e02d441e42c391321dcc19c8751089102d61df84fb0a96039c35c87ff12fa2a1c53c8a7f082229f44408bf11c4a138c42188791a2a1d0414682c105461e141f288f1129a0fa405a85b1103a144416184b70cfe0f3a2a5c4fb077e152c962897d150e29ec53c8a7f0822103c3078643103a2fc486387848a973c6c29cc77115121a5c22444fb8d220efa260c7430e82298a224c7ab08910efe41e8a8309823c6c3ff84fb151e1c2c2a58539077d152e597851889f72a3c260854b01c23c6c31e84fa8c9310a456042fb8fae0bea31ec89f0eb6308431e87210c92310c31cc7c10c7118f6353848c8a972a3c26080e107c613ee2a58a7a87c7283c19440e1950613043858f1b0ffe038431e83bf8a322a3a070cf1b0982038438a83e30eb60efc592845709f50efe61083bf034a1a9c0fe44af8412388c257850287c71d6c3eb83210f5605843c789db270e1c245a283e28e2b03844b545198cda352c32e8861107e0bf2070c4c1100e3c6c31e83390eb61fec54483390eb61f5c3d5885f01c2058438a87090a3231d231ec2090a73388c350850281c31d6c3eb80e089833c6c260863d0fe600bc45f8c5921f61eac241867d0a7242e445a8d4a8a73173c6a587c10a711fce5478a830fe623165478a830c42115c33e8bc9061d1306260883c917f11dc03f8c58916b101c3e084cc89832a3c54184c10fe718843f9489d99a20ca23f9cf1b0dce1ffc33e81111792218416a883f059e2a1c53d84db1f8a0a9c38688d90ac6317c2f485f1038e399227dc42915d913062608a82899b023471d87910f1e15741b682b10a9a0fdc3f944c19e361dcc26040ab913a02ac07691050a9213ec26684b28983188419c81110cfa1e6426040ab885e427405548b388522ab223ac4751b2d200e3368c350cba200a070c7ab01c122c633382d480a74e5c02946cd8d2e023434986cc8a7f025c3ed88c68a2b1a5c28a431993aa0c621b1c7cb01b214fc21383628a731e3c29c8654914709243f68431056240fa44ecce5086e4da2008c011262902c600880b08ae700442b94031802200c2270c01109c118ae008862a8983004426042af80220aba309c0110c25226e0088c14829300440a4427f802209fa1b2c01106c921860088860836b00440da480180222002401c0111005225600889e68ddf0044377488580224262239c01108e514a60088528910700445ff45858022161232fc0110cbd068e00881a29103004497440078022001a43fc011207121ee008930e90f3004487346bb80221aea43bc011229521d60088fe28073004401c43e580220f9232ec0110cb921c600890628c0b0044302486f8022486a435c011245d166e008859a90d30044715486780222cea321c0110c85219600890ce90c7004490c44bb802212ea42dc0111995136e00884da90b300446a8485780222f5a42ac0111e99214e008902290a30044850484d80222f4a425c0111f152126008902e908f004479248438022302a41fc0111d9d20ee00889f6906f00446c14833802235e2418c011107520be0088be68cab004432a43cd80220f321e7c011079d0f2e00883ca8a570044437432f8f4e0cba11ccdd1047214aa340c0110f4a1a04433481f811a43e4194481d802221a23f1c0110e6a2d0497b86dd0d8e1f8c85084190c86243423347e380221cd46058b410f1a02141f78919205a21aa363c0110f4e2f344344479802218041f584788c03004499e8c0b25ee0f1c43d44499132346441188250b7a1f8a1ecc0110c6a180411742e18d8e30d2132c01110720d2487383d905460b046e6894704ca0b82009c76d00f2112400948179dd60e0a3eac7d5116a20123eac25d12b637442da8db30fa919de00887a10cee219a40ac3111a2514be176852e90271e6402d87d70f221e3c17d87651a124d0444a42fb8f224ecc41282fb067520362a78796900f03fc59243698f320da402d407780b601da3fdc0111b2e19b43cc84c08ff300442ea8d2917ae439c32e82fc8feb1d9c3cc805b0fae3c523f9c973001d1fc644c93171b591d160ef874482e705cc25147e78fae1ca62e287650e511f8e198800e8fbf17143b288228fb3004416080d917ca371a1d9c0110b9e0eca3c6c0110f19073600881cc8f8f00442e68fe30db63a243c247bb80223ddc6e2901f1fc61e1415382c712924042055c0ab22c11ee62418ff508591ea675c8c588aff140c2bf82088f3f22640f0840d1b591e567a58d1918b11abe00886ae84770f6411d47938ce6))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c1158a8f01c629f471980e9147e0f04976819e832f08ac033884482f300fc545822b151e019c53d88771e3625f485f884d058205d476f803882eb00fc0338a8b04562a3c4268a7b12fa007c7ad87c11bce05a4438854482df3b7c85c4121965226c4553816f157903a61dc84410651038e169801e81c3010c7ec86b0819b1ec42a38693042902861fa8dd680cf20f400f8067115e08b2033ca8f00ce005c070803f08ae25f45458a7f01421b9443880cd21b640d425282248143007c10e8f1a80cf2a3c07480a1003e3c6c070803f045a1ae44be8a8b14fe28fc52d861d0eaa010c53e875f11021f1c7aa80671129010e30e83bd0086038c5e382d502ea05e40cb40e3909a010c07182e904b203641608de710aa0bca074c0e9151e352c3e08231151103a611681e10142007c78d80e1007e25f45458a8f14fe296c3aa884d024229f430c80cd14ee3ddc41982a708222204306878514f20afc3d18f5508fa20743e08a8907c203a2066c22d019a007a0b0d05505b9048601f8a8b14b61d5453f897d003e08b435c85070822183c71288810f8e1e8c3dd80cd14ed03a60b082111bb10336349826c814303840508a8f007e2a2c53f8a3f109a18744be801f1e36097c11686b90e16115c10e8a771eee20cc0728085055a24240668a7d1f9211341b3823d03ee216a066c03f15163ddc4268833054e23cc45b80e50a0e012409088810399028600f8f1b01c200fc11680a1043a25f45458a8f14fe29dc53e861905f23ddc41982a3128e033433b84a5186a03a429340cd807e2a2c00f80e11e3608b4050821d14ee2a3c53e8a7f1eee186417c8833051a23c4156890704be0d3c53c80cd1511074e12c80d881c303841dd83b5151e28fc4be845703a50ef63d1831b103a0b2c50b40e38f42169c316856101c50eee070801f1e36115c1da86a112fa2a3c53e8677094a173c33990db206a18946e584a2876b1a4411643a18c4a2a520e9c4a50cee173c81a81d321b50c766e8905285d33c4c85c422d845a2312173c429152d0b4e1698f1a85b3213416091bb04b10b4e7058f2e83771d8c33b817081d708cc0dd88310f8a03ac1b340dd81ba12ea12acf6b1d29090e677818c82d31e8c40282c71039040e676818c803f00fc00f886c81c300fc54540cd876a078417387b31bb211f41fb82108157226c73781690835027e5598ba9156101ae4018ab0807f20f404f803f002e1bb4055403f807e02ac04f801700d6296c06692af1079033604f8017015600fc0668f1a807f027c070803f1079038641e8a8304aa0382055c2d3107a0efc04f801706fe02ac3728243074902ae54780ab14fe2a1c1df809f002e0d6408682d91cda3c6c1ef810314f90b6608680ab14fe25f43ff8f1b0c1e11c454383bf015614e45de41038c32040a161ce051a310a165978aad1556040e35782d8815720f4055809f002e0dfc081879f0dca090e78d82c315110626300813787d619e4965410385d2005a055c83d013e00fc78d82850dca1dcc19c80ab151e2a0c23787fa8157027c1bf80171e360a1437287730156013c99f83288157027c00b803f0dca02ac1bf8339048606240818101026e15242a84243848642020c4c189065102ae21780aa850b3c6c04f803f002e03ec84e8189151e2a0c4b586210ee60ce43fd832883db28cc82a878c831300fc00b817f14f1027e169809e826f13c46ee40b58d522ac204fc137013e1c2c05a87ff03da04340c4883c83db2a3c25487f914fd062634f8782819b01ac44c81e107421034066809504d903363ad8945001e1c9c8cd85bd04a213f441192930f6a03347774137877e027c09b869d1e361d6c6108945001e12349c493a51e5e283c9cd805107760a143ad8edd0c6e1f9409d80cd0f6a0c7209bc3bf013e3c6c34e88990eb630844a2800f091a4e249c893a51e5e3b7439385050662283c70785c300a21ed40c48969077a18dc3f28136813f027c41e40fd9a321e3a04fc0b501fa12dc07e809f016a3c6c3738507151e2a1c53d8a7f0ce6389461a923b1f4e105c20c81ec87bf19ac1eb40fd877e1a7407e43218206156a07eca8f013e02d407e897d150e29ec53e8fc5206a3e1c1f683d884431894238413387b2156432a40fd877e3c6c2668a88813f2a3c19080b5077e3c6c54380fd14fe348404f8a7c81fb0efc34e8f1b077e03f453e897d08ae0f0c0998a3f0b9e40d486d8f8703a718bc2514133913218dc0f083730662089c5be83e111623eea07ec69d0265027e0e983bf08663c6c1ef81d90ee2226481a90db07c21e6424b809f066e03f46d289730442132c38441d38ee21124283889921b61e643708d2882671dc444c813303a6133c026803709f64414240924c899f04cc31987710b8a226429a84cf09ea194400783310e8913ee44c81e1044e36b20e9c1331132074c19c8f4b0ca216743a24321907a2a3c19080b5077e25f45438a791d420cae3398e25186a210c31f92ca864320f419583210cce02d478d86e70ffe25f453c8a7d0c5a0b541f483eb1f0e1c320f6c84309ce07b2195c3bf0642199c19592c8899b1dc42e287ab1a32027c41386992186003a25bca8714fa348453f443f956a2ab46908aaa881f21f486c4321864202d478d86e70ffe25f45478a7914fa3e1c86d903507d20fac38643219e361b9c3ff8321087e) (q (ReplayFast.packedGroup 6 0x2b5a1a7c01705e6019c1ce80f110820cfe3398868847f08fc00b42f383320bca195cb9108e10bd6559850b15390bce03382e980fa0b4e02d82cd80820e72151cab3052f1b1c2ba426b8c522942033c0171082019a132cd730db508f600b81e1075a18dc09e420d802e0e5c037820c8473130456d875914d907ce4c084a5154500de00b87ff021a0eb401b8dbb152a260411041999082005a0b4c7c302d1019e0f9806704722c7c4d88af3157a2c5c56886dd0e6a340485e892121b21b1c40888830c1e1a1c5c9832f045e255c0cc859a847307cc11c82a3161d08e60f9823d03e6019c36e873517621b1c98f823920aa065c3c64239955a2aa48f984db217e183c4f042119062220c39a86dd24a20d2443c921317e21b4c13241f383e61d2c0f9806704222c7c5798abd154e1b741a0885a842307cc94681f300ce1b7439a8bb10d8e4c7c421821120aa065c3604211955a2a4406e91f3203e22044f041f99b762a5a0f9c01708ae019c1cb81f3161e2c5c5598ae9133a10a4195860f0b9a2c0c421819717e241543c282dd07d22c4c40e8b110f3207e4106cc4903ff1a4c7b541f98a8e0f3c3c741f380ce04740f989a1163e2bac712860f0b9a215c99e8197014d07ce08e80670dba1cd45d886c703e62bcc408888310624b9c0cb860f069208bc2f28b9304ce250c270822d04d507ce39a8bb1023a06e630081978d0e0fac16a40a7878e42e2033c197014e16e40338b0f162e2b1c559899d03fd019e0cb80a70b72019c58f8abd15a22a9c36e873507ce0d0481a864310a61b1c1e583cd03e62f7a033c197014e019c6dd8f811525019e2dc8ab515522a4403382330f3a0a5a053c1970e96029c0cb81b9163e2af455386dd068220c42e786908373065c08f80a725ee06e439a8bb103f106e636e87350d8e2ec40538457032e0374348819f86d640d206ec0170b0618a401a8a42814f005c22b81970ede067c5878b1716062acc4ce8a9d23b62fc44198fd310860d040538e8f05aa169424280dc833f065c0cf8b1f0a3e2c344d88abd154e1b7439a87ff14661a041a086c700be08bc11c883112ba08341e8419f832e06e455a8b05153e4cf433e8a3310661a0441f8341033d06e60cb86dd0e6a0cfc363821103da278a0cbc1b9032e2c3c58b82a3958e2acc4ce926303ff37a468086430d0a103a0cbc1b9032e07fc55e8ad11a0219cc34841ff837207fc11ecab51f022b220dcc19703722c3c58b8ab326b2005c5878bf1072e1e7c52786290c2a2c3c34890351416173c82a867307d60fa42f4856326d906e60cb81b9156a08f458f426d886e36b211ec9a1267a08f458d824f894a1a4211ec01713420e5c3cf8a510d2208b631485cf0ce6422c44180c5019106e600b8397032e1b7439a8bb10d8e07fc55e81b90f362ca4348879f0b9e19cc52c888310620d24064422b802e272444c83970ea208a20dcc6dd0e6a4b9c0dc42298f32016c68c882883ff1cd45d88197023a07e623c869083731cd436e86c7103a42dc1f584bd045e177c2704197837243d45d8819701aa48b410e801703461e9c98f8843014a07b423c8ac50ce217441f3862a814b068c55892b9155216840524197837243d45d88457032e2c5c58191db0c420c3a0cbc1b921ea2ec42f98197163e2c3455e8c3d14ea496c50986dd25ce28cc141846911be220c41885eb0bd20d2416680ca832f115c0dc90f51762084499e819716c62c143ff81110c4219f4519883f0d0211fc3cc805b078e3d240fc4197a67a4bdc36e819703da11e43e08b071d6a07e43cc899f216e177c0b384bd09c208ba0fcc017072e0db4452878f0f2215340ff8f6b06e906e612f81b901aa48b439a81a3245a1e6c06a8bb103f2087655e925b24a907e63d387e3155207b456241b9802e115c21b81b905be154c2bf80f103ee3c0c0fc8175065107e639a8ab5160a4cf4088867d1466415441f8bb904b208bc37886f30dd20b042c885e91bce20e41e882f105ea07e20dcc437176206e458f851f161a2af458b8c3d24b61ffc36e86c70652173c172847111060b342f441b99762115c10881b923ce2d8c0888a3320aa210c5f88fd3058208561978b128373005c22b821117620e643ff8215161e2c0c8ed8bf102221884519905510860b54155879908fe0b041f083e904b2158c18385f10372030c60f83571ed615349564215802e1ffc22b821117620e6499e8215160a0444310867d0d0228cc3cc805b08fe20fc1e38de70f820db4127859f1ed5085621b84790651084655a8ab125722acc2d0931f0222210c16a807b10c20a9a0fbc293163d073699e81ed14d249b454d419f90fe28da0cbd1c31bce08a4203837482f30a9c1b24175962e2c0c1bd80e38cda0c3a035cabd0ace01aa033d203156a261455e8ab30ffe1f8a01fcac913122b1c5548ad1158a007e99e81ec802f20f400f803f00ce2a2c07180171cda0e940318a7d0ea605d478d40e384562a3c01f8a8b00ce29ec4be80e314fe1044307885902df136c074c8770f09038e00f803f00ce08ac78d8a8b01c61d4c53e875514b62a3c5cd86391e5d038e0718a7f007e2a2c1158a8f00ce29ec43b897d0822136c30788590f09038e033822b151e05bc01f8a8b04562a3c0338a7b10ee25f426d80e30bde40d41f681ba81c700fc033817914b6065c00f8a7b1516) (ReplayFast.packedGroup 6 0xc699814905ae1e6c1399263162d0b5e0d7800316520a8e7c08acc84ef09dc00b4159835e000c348886901cb48b405dc1a300531e6c96640038332005c03381af005202ec001839d02b2039475f83b481cb0104072836a82b30e7427c8159076a0e743f48a0704fb010412b87b682b30e743b691a10769039603a879b149e2ba42018a9c81770e740878040805300a40a58029035e02ec2ff80168177005c420801700521e640d7845700ce02ec00180bf103a18b4781817b02b20b6435c83b307d20f245798b171652204452c8aa700d235cc34280e50682096480f8fcb0581056603381af0d22189c29682a28177005c0d7802926e2019c3cc83970bc618b4333881d07c208140ac85a30e3a0d5c80c82c9017615342f04159802e178c1cb86910a3e1164634827d02b22efa102c017072e0b5c2d783570a9a0b22014c0170052081400b80290676115c1d28841002e019c05f81af1e060f0416c86b907660f2459243c18d220f021d2c0171082005c03381af00520cec05f83a51e06141c15588630bc614b455b897f0d722c8459283e902f62bb43e38a6e88f3220c1a485e4874b1a440cc833592fe0aaa014c017067606bc22b80670e160cd401480bf1e0611a435c84790342210400b8067017e3c0c1d984a5074911e600b81af00ce13e442081f383e62c5c0a08b2883e7019c2378c1b03e511be69990da88d3147c0718ab1094a2c221d2caf314b24f84553431d92da1292014c0171082005c19d8067017e06bc781833508ae141c1d2852d05461ae434883b307922bcc58b8b2910222964553879b00ae28bc6b9862f0db60d0412c831d00510f260fc905507920fde42682dc879329543fe8aa28547005c03380bf035e3c0c28f8665054613e460d8d6715362a8c430883f05b90e960d7806706760cd422b8627074a0b621d9c1af0a0e2af455c8d3315222ab455991f31c4a22043a387ba874b019c34b807885b3005c03380bf0cca0f241d242a38a3e2cbc9478f0307ee18b440e817b05b22ac45218a91155a2acc5dc8e03106a0a8a16ccb2f1e060e941d98a2f1f2e41543fe82d915350fde699879b0ed50cd600b80670676115c05f8f03069e21040d780670e160ea436b83350343068459443a98a3e01040718074869f005c1cb83111ed617841d489508677005c0338035075a38142d7833b0332016c0208017006a019c1d685af00b618b4349897e8677025c033810d035e3b6c144910318620c440518335808234cc3cd84a5162d06be033833b0b8a0cd444681ae866b0d3c1fb83350f3220dc20744498b524364907433580ce0cec1a783350fce06642084335869e0cd43cc844912c5112e00b85c50c8221041d8804b279a14dc2bb87bc88930d3c1fb85b900ce42e407f4335802e0d3c42083350821106e00b85c50eca19041d8804b018e469c14d84f30836033c456433586761714033876510be0cd43eb879113fe3f0220dc945224e003a1fbc01710820d3c033833b07ee104602d8962881f481c55e43f7879e1f5c1fa86730c5a1e6439443f58eca1a5c13843cf802e092c1cc86b6869f005c420801700ce0cec1a78003079e016c155881d07c20f4c02683370ce61a5a19bc765128a40346c78fe906620cdc039800f0aee213a1efc20b0ae90f4e00b8f4b08964cc21e7c8990fae1e040a587de878f15046d6434f8676019c0cc801711320e5c1de876500b620741f0827108721dd219dc01706760e7403e8205840a010219dc017069e0cec42080670ed20f1c1e6c83701fd0f1e1e3889f00ce20dc568881321b10f1e41b8abc86770d3c44f806703461e643b487650fae259c75988251c2a0cea1a7c01700ce1d9422b823500061dbc1e3834f074a21041e442e785ce2a9a1e4c3b307922c3458b8aa70cfa20446c543c98ffa0b9e1738a9a878f005c03382351d7221041e0c2ab077f496c95c83b99b76359a11ac017058a0ee42328765247a013414d82350bc10ef600b8765072e1ad475b877704e213cc01d85e08773005c3b283970d6a13e45cd83b88777044452643b9802e30841e943b383f22bca1d2ca591b7629021a7cabd14862a445568d4b196235fc3e084d9278a17d2033c0171082019a179c71b06cd028e618800d08e1019e1798067073a0cfc05182f3069e019c1ce837b0d3619cc352865315b23484587437b96262b7c38d89aa86eb005c0f083ad08761a3447540a388ae0bcc16f834f00ce0e7443983a506ea0ecc1bd8bb1145e1a6c40880a3161e08b452840a38ce61a945278a9d05ea2ba405180e50e210ed633982aa87670bcc033839d16262c6c55c8aa30dba142a1bac375002d0e9600b800301e20b6a1bdc2f305be019c1ce867717622ad45598d330dba1a9440e867905450dd644883970876337c346849307c2218a1a7c01710820d3a1b5caef15464f8452a434f869e0bcc033839d013f027c16f8bb10a062d8c02080750cda28cc5d382cf0b9e422c2f4856304b6192c1d983470d2a0f24250865a869f005c420834e86cf26a4238434f869e04341798067073a43d41b58367047f005c1ce80031c0a08fc020879900b641b43f78ea30c610dae434809f0cda2c24562892116050d3e00b884105e60d3c9e7810d00ce0e741b3ce2300820d941b3807580ea2c221b3cbb100ce0e743368cd908e10d9656c8adf2332))) (q (q (ReplayFast.packedGroup 6 0x2932080c0170732092c5f78c8122ca013c109810082ff05fc19441918b9a1e120b7cb9108d1059e20390b915e62044997400785aa12242f84003802e2104003839d00060ed20a9c6930b5d052e287805b16222b747ab82d8800f000c003841080cf2afc3a68ac6800f000c03380070ce6000c5928ab700ce001c4bf8beb0293005c1cb81138d2e1a4c461410b8d2225fa074c3e1103902ee8ed874d24a500de34884ae800702ec01b833f006e01f405d800301ca03a40898ad081d302ec01b800301ca1ffc33992411a024cf44c48abf045a0882072c583155626ac55940378176019c001803701ca042c1c180e90296054a074c0e50006039c01b806701761c2c03580e908dd04865d6829082170394001803700ce02ec385825f01ce173c15080e91d7e0d943398041203a01d41928b1281d330c407381a1094a01aa072c003006e019c05d80e90706042c07287e904fa1c9a072c067006e000c0748383021602ec072846f1579042e00b83970d6a3cb45df852502021fac76e40e980ce000c01b80bb04be0c8c15080e50fd208c2072c0bb01ca0c740a08b1681cb4a3c5944037806e019c10f87ff0176000c38580e70b9e01ac3fc8ad30c222ba2035d1e906022bca01bc0bb029602ec22b87ff00ce087c001806b01ca173c33980e9006e2c5c80e8ae2806f005c33985cf006e36ec05f8a9519562a72074c0dd155632ac55940e58006388c33980410e961e943d385cf098e11c4116819e80d7005c033821f0fae1ffc22b80bb06b20e5c035889913923ed4938878f0f220ad40c8859309a101ae0018e23008201ac33992cb059e173c2638471021a08b40ba40bb80060e74085850f02ce21a405d879904c20a4440e817b01ca04840738149157a2aa45568ab323e64c24074412180ce000c085839d02ce21a405d80e50f32207412f81f90efa04846dd82a08177042c1ce800302ce21a405d80e501ce30c40a48abd15522ae45568ab323e64c240b7414982922b4428d8b288293000c2878c3101ce21a40a48261103a43645178f9702f62b1c56085df0f0905260a482a31626498c4078ac685471e6c15140e58d22039205dc10b073a000c0b3886900ce097c05d81f918620a8415c812182422b42150cd3305f907e6359801681770c440fc86230d2202ea0fcc017228a2fbc905936882cf0e7408580030a1e019c0b381f90f320a4440e862d07c205ec33382a10706039c17682a905720fa45948b1723d22bcc553887105ad0bb600b83970d6a1c741ab82c90f0e0bb2150c39d0216000c28781f90f3218b440e817b0522019c12f82a105fa0ae45948b1723d221c414342fd8c5a20740bd850f15722aac559887105b3130c14342a1802e451421c82a083f3059c1ce810b0006143c033834f01ce30c40fc82a905722ca458b91e915e62a9c51788710f36065c16bc3050ded0ae682a83f71b762a8a154c0031862039c55c8aab1a662a445568ab30e56297c43888810e920c120fcc25f073a042c22b816700ce0d3c001850f18621c2c08e81f916522c5c5718aa70d4a1e6c51781970d0a1aac3ea41f983f236ec82a8aa310ea0b72139c51f0cca06ce6dd82e682cf1a4400b810b0006019c1ce827326b612c408e81b30706147c0b3839718d20ddc35a810083670e7419181b284e7019c085811d069e0e740d9c69102cf147c1dc8dbb0c5a325c551415186221a4400b839d08b2172c2bd911902b227340ed80d3065a064c0a8800e82b3005c88c80730bb20ccc90680ce8217042c001815905521e6440e87ff00ce06cc35c827301ce30c44cf81670efa0e7408e8dbb19f1059e0b3811d002e0f840b283e707d22afc5638a6109863d5c5d58ecd00be030c101894d06ae266c1cd8a44855309cc033815900061f5c3c787911f460ae403387d704e6000c3c78fa30622042c0ac8515036509ce033810b02b21a440d9c39d113e204c0d141598216019c4b383cc8217005c1ce800300ce0564139805105ae1eb44cf87af2232061c08581b314b22bcc8048aa683671ffc154410b802e0eb40ed80d3026a206c6b481b30215061e00b87ad22321ebc4cf8051073a0e5c106849f12c21cf42d18d6918d2061c40d42d782b2000c03382730fae1e3c3c8834f1f460ae612b872e8553000c80380670e161c8c85c8d4b0cba2a5452e8a410846211c17e4273802e056400180670fae0eac4b38767067203fc4109119035e1e643d7862d04e6013c77089ff05da2e12139c0170672115c1ce81e905720b9a0d7c7d708490566001806702b206bc3cc862d073a1a441df41af802e019c1f181650fae0e743c7879106da151c97782570e5e136408e81f3017e06bc6dd8ae314ea47a47a18a5883e7005c88c83ad06ae033c06982a8835f2a5452e8a9d0a7629020acc017073a0e5c1a787990f5a267c3169119041a496c634850918421492001c0171082000c139839c800706bc001815903e6188c3cd82d683e707cc0018c3102b2068c40e84490d721df41d990d91b762b420f9c06702b206bc27c81f300ce13e40ac81af00061a4428f866510d2306c6b3415982b209ce0d78003067d05660d7800300ce056413b852d04e60a4416b840f00061124316881d02f6068c35c850705b243641f48a610f8e2b0216cc00315522ab48f9885901d10b5e0d782d7157109ce0d7806704ee) (ReplayFast.packedGroup 6 0x3560d18841232203520d1c017003e035410e81a3108248b20d1c1a318621b743d38b41108602940f68ae7111608420ffc01f000604dc0cc803f0722290c7c28a4c826f174400b411f9a32267c414401f802e1ffc001811f026e07fc00f823b1cad007e0018137003e07340ff811f0ffe066487a84a9176211c41c98a6d14d6062452f401f83fe047c086801f00671ffc114401f83fe047c00f85cf026e000c1bf81990066199c14a8b1f13622af45798b170dba183c15982990546155c29583e9055d0a8e00b81e10ca2034c6d08eee853300cc33387a70f4a0aba14ac0330332000c86d837f0f3203cc142856b1a46352a142c017223231243288f6b01a6165c977835683ff04dc00f889900060dfc0ff8e5719aa0784140c39f18d212620ffc01f03320e7c0ff422b94d60e4c52741ff9132000c1bf822b103a0f840ff8492847322640f0840d031904de00b811f003e000c4208239026e0a042c6828524720a54799836e852b1cd421f8bb103110a0600b81370472047c3ff823b821a00d4114c0e70f2504de00b823910820ce400f889900060dfc11d858d04520a042e2877b026d0a16528838b153d067600b911926864cc491f830d03390a0600b801f108208ec114800304720ce444c837f0aa6013c0d4881d07c24cc41b881d9247e1154215830d052a11ec1018d570df22c42114c017067222643cc836f009e06a434b82288477005c11c801f1132000c1bf85310106101c1ff91190b861a5c22a915d133e477211cc01710820ce400f889900060dfc115875104720a0458f8b1718ae08ec5714281802e210419c822b21b508e611c801e8477367c7a54239802e210419c822b113220741f081ff06e104de40e83e1026d047e00b801f1132000c1bf811f0472395c66a80350c6e0784028813d827a03e41b983310936126488c84070ae23eea11cc017023e007c44c800306fe272446981cd0d22066411b82e321b61e64079822b10460cc43ed82a8846f005c319869d2532234c0268dbf0d3236b47b58f351892132445241cd94ea0e4c52c41379056334c249411f802e007c3ff800306fe210408f81cd043e16342e78673046e45b407285e9004a11c41c58137153e180454e42379c163d2a10fc0170c6e07842988083036e115488c85c31c423eea0e6c691003d047e19c801f1132000c1bf80fd8ea210dc1b9405d9aae1cb200fc05d003e087c0cc80170006335472b80350472047c2c380fd17620e240e68a9c843f005c00f805d04be210410f80350aa603f45718bb1163e2af45868aa715e62c5c2718a3306821b7438c88310d8e322c11b88c081fb03f44f1421f80060a8c0dcca4307162a4207ec017023e210c59784570006043401a8553176203f45198bf120aa0a9c19e8923060e0e541a58341083e30e207ec003155a0a1455590b906b6360200fc05d08ae007c07e8199037107ee30980e3072625e20dccb2f21ea2ec40dc866d1b2e038c35e8b1f15e62c5c2af86dd08e906e65818ab1026e0ae207ec017003e017442080fd163e26c45868af3162e1b74140847481fb005c02e8359003e210419c825f165e115c07e8b0516062ac44cc8ae70dba1cd42ea88312172210c44183490846108411d40fd8ff6038c3988bb0803f01740dc801f03322c3455e8b1f14ea28cc58b86dd142620448f084791061007e00b88410372017422b800321ea2ec407e82d71166087c1c98a6d003e29aa07ec1b921ea01745978bb101fa222c5828b0315622b9c43c8197042503f60dc805d165e43d45d8800306fe0cd40fd85470f5a381407e41fb83f6153c2a680171ed618c42f08f35252507ee00b911908ae0bf41648c6906ae4c6483681fa8373005c4208299160a2c0c5868ab1133206e214cc01710820d6402e800305da2c7c58b8abd15e61b7439a8a330d8e0c0452c881124b64784441829920a10c0600b89b104be115c08680f1072a2b8c4928c8b04b10bb600b884100ba2cbc001837f03920cd4176854f0a9a005c21b81071dda1782176cc3108ae0bb417ec667061d0bb600b8c690002046c5df41c9802e097c1ac8b2f08ae000c08680f1072a154c4918925124e23e45d888b320aa28cc0e4882f060e0a9c12c8bf1267a2c3a0daca6907122a6a02ec01700ba04740018841036a0a8a175cbb108e10a8e2c682a305b32a6c1c58a4c854728cc82a821f07162a7c4c082131539087e82a8a3314a225d4527821390860baa0dac05d036a278c58641b5802e0474109805d021a210401a8553146606d4040cbb1163e2c5c92d8aa723d21b7436388530be24b9c04041b580ba084c086811d08ae06861dc81b480bb005c109811d08ae1ffc001805d0546210487a8bb1043e43d45d8817505ae0684071839314e90a8e00b805d00060dfc42080170d460a8a16bca6907262932151cf6b05524c641818f3506162294406833480bb005c109811d08ae1ffc001884100ba154c5d88261054605d409b82b901c61d5a15ccb050c022c32151cbb1043f0434238405d802e10dc154857d10820ce412f835908ae1dec02e82610ce6087c1518b03161a266415ad33d04590a8e1558ef505450aa600b93690bc10a8e2dd87db104d09f65288a5908ba293a130c4370651087e5288a59149e29341ca89230cfa218498f82a6842718243b78016834325d45288a59003e)) (q (ReplayFast.packedGroup 6 0x5c01d801f0a3e04ee6349144807f454c8c1403b803e000c01d803f02734a041c58ed6807f005c420801f0a3e115c8f3803f01a310a404d403f803e147c8f382df1762480c82a8437055215f45b18bf105824154519811105ba085201dc03b003e055428f403b802e210401d801f0a3e07248f3403b802e007c07884571c4605bc1304033802e1d9c04c841b133e112a00fc003007608ec00b803f0076000c00f8e57006a03440f0889919aa04341bf80330501034600f803b0006161c01f8457012306cc66a401f802e00fc01d801f00060dfc3b38339012222640688139009e06a4415882d128a06742bc81d9083a3eea09cc1990fea03a41e940d1802e226419c87670a62020c88c8dc9036e2512048c01f0332000c01d80d10122163416c867d055634ec098c799035d03561c58a94812300ec01f801f01a20ce4001837f093e04f459280910f8225146f3840701aa34c2048c091003e0664068800306fe00ec01f849f027a2c94098856d26b605f400b8091003e0664068800306fe00ec01f849f027a016c59281310af215b419c87671b9203040678139238e01040004139802e04e409d848706ae09ec393413181220ce400f8767104e15bc0a480d10c8a000c1bf80c1007600fc24f813d00e20aec09881d502b605f625984d90c8d056e00b80cf0ef204e2098c00f18d24102048c017003e066401d803f01a2000c1bf849f027a03043b3911902b63fa43de85d904364f3404881310492206c0db845482b7005c88c8339104e171c04b923f057a307c0ed8c9100e504f600b83390ece06bc4cf80d303b63c3409c8f9d27dd034600b801f033200fc01d800306fe00d4232813d0fae034209ec00300760b6433e82aa81a31d9c09e80d109e63ada068c01706721d9c4109119018239047e0852304f6209c1ab80d1133d04f600b83390ece208488c81991dc207f49e6829b13fe003c03981d1176e04f4279879109aa206429b413d8a6a206445040a9910e005a01fc0170076000c1bf803f1cae335401a8051015222640f08637027902a600b8003007600fc0da8e57021a33542c384570ede068201fc01f00060dfc3b3803f01520f1c02781fd1b5902a6001803f003e0dfc06087670152013c0fe84131842003c0ad8cb31b39056e20982790c0e0ca427f9141211606c48dc41498fc216dc41340a9800600ec01f801f0152163206ac3e121d902a66a587c11de100fe00f803b00060dfc10f88070ece00fc07c87e5015100fe001837f007e030600b82451a9d00fe00b8199067203c43b38369007e06f40608e0b1db9030600b80cf018201040ad403f8ece308201dc0171082005c001803b06fe007c01f891301aa143408682ff0292014401984110fae1a4c5ea814f03ae03dc0e783791dde267c128836d019d052600b837f0eca19043bb82710d6a2f540eb80f7080e04e406784f31e921c9206ac03f000600ec1bf801f122643fc17f81c3071e035201fc0170076007c001837f007e143404ace93061235c201fc017079e45145f78101196e113a01dc0171082007c001837f007e05fc8af803b039a0b1411c819b00d500ee00f800306fe00fc0bf915f030e168c026822b007630c40a48033056a039201dc017077a0cdc04a84390bc2312401d84c909e605f20c3c01f00060dfc01f817f021a0b14019823882ff1a6431d403f803e000c01f915f02fe0734162819912c105fe00b8841003e00fc8af8b2f08ae000c0bf82d7046a07ec19a8187069d05fe00f803f165e1ffc08682c5186211c485c801700060dfc2d7840726322efc128929309fa15f42a484b326b6135c1a78557156e18fc876403f803e1ffc001803f0e1e0a544d88abd14ea07341c980fb08e205fa14ac017003e00fc001845706fe09f405f82d703f631a4351852484fb31a4749403f8ece2e6c19c873e803f000c00f803f047716e485c80a6830306041c285a8843b11c434841ff86be275c0b8933b070a0e820b8c017018e1dec28b40a78dbe2b4201fc01f00060dfc01f80a70a1a0bfc12090ff0312005c420800303fe30bc0b841ff94da0e3c56441718006210c0b8838f217e3f1452f8a6b05824364440832e82e3210c5548ac7267a2fc482a92f7110205c20c4c60f21fd029e00f80030312029c05281a3002e210461884a9000607fc1c88aa9158e2b0499e9055043907fe61884a9148629245228a4f267a07fa10ec8810f19029e00b8189007e007c08683a30332154c05380e718622ad458f8b0f15b62bac56492b707ce347499e8f570b9a21d444086c3146e220c13382f106920f2a053c0e7014e2bcc571881118b9029e0738c31014e3e0408e41ff91021b0c3c640a7814e2afa0c4c0171082005c001801f007e0d7405281ff002e000c00f803f06ba068c05287ff0d2208745d8818908e1087600182110722290c1f38673259508463148a44814f2aa456386dd1eae4cf40cb8705014d07fe39a81ed949e0e44563418987222aa40c48ac683470f1456840a594a20e44564403f8006007c01f82ff014a068a0e1ca6119d229a20d1c00321fe114406ac4291589029600b80030a1a0c246b88706807f005c00f803f165e035201fc0170346007c4208003014a154c0f3803f072209f452640a58ce62ec40e18041043a48b482b87a714162d040f680a48347005c00f81ab03fe) (ReplayFast.packedGroup 6 0x21419a409f802e000c1f98e2301ce078444c823d044e03e41b94095802e000c041812f075a0fcc22b8035085e41cc16287f721ea02540508da5133e35a46c48128812b2ec400183c300b60aac6ab881d23b642f40bd82968107005c00183ad07e604340788083012a025e00b833907e62f0421a888f2545025612f80950176154c15581310c59025671187ff012a02161958084812b2c94876805b055604448ed86870d0a2d3c1434085802e000c046803b16a631a44b0403b802e0fcc40f4003802e2104001401b985e11c2001c00300360e7401d833e808b07fc0c0403b8006006c03e84108007005c420801700360114001803b1cae10ec1bf8085112240f434680f301d2124a042c003008a00ec115801b073a0b5c33680850d4a025a042c39d0cda025201dc0171082011400d839d0006027c16d8673010a00ec35293bc813f006c0868085047e027a042c01b008a000c03e80f3059a006a022c0171082000c04280452472006c1ce86730d4a162c04ac07d0555021600b8841002e03c4042810d00360254457809f80360e7433982f300821a9403a85fd15b1025600b80f1010a011400d839d012a19cc772886e812b006c1ce837b01ca388c33980410d4a1e843d18075161e2a744ce8ad905ea050c21e86e318e62de2042c017003601f442082d30035011600b8841002e011400d8c6d0bb610ec1ce809f112240f4346886307c247da022c0170036000c6018c6d06b2097c22b839d021a03c407d8395124a336c1ba8b2f186202d41b38673008228bc16a87a107d6096200fc095002d006e00b8003003601144eb850d06fe0254001801f0036011417f8063031243fc61785cd10ae21e416e811c80c72b341c78a70808b005c001801b008a0d7c00f8063228a2fbc65b844f01a2040404240d18006006c022835f003e1b2c031c1a324fe0e4476b40458006006c11d801b003e01146408063010b005c420801b03f21042022c0171082005c12f801f240601141ae809b0c1e03d2022c01f2406006c93985208037005c420801a807f29742b98a6480772a8c1c48a708037005c00d801f00060dfc01f8045039a395c115803b017e0214089409794aa0e4c5384085803e11bc86d933d17221e6c1168470808b005c01f86b9003e006c22b8003021a025c2c38cd5006a021402280e7071226045518a95152e0be40b04085802e007c00d8097006a0e0c028800306fe021401f81e10c6e185c11e813f074e03e40688017001e4e449cd894f06a21242068c3830a024e8204bc00306fe021401f801f0b5e025c58b8b290f3601043494097810a000c1bf85af0afa00fc469810d003e025c61880d108de058423840d1807e0214001837f02a5025e042800306fe16bc01f88d3003e003404b818d0c1e144a042c017007e1ae400d801f0006480c042809b11a6127466a928118760e240a840858a5a30bc2e6860f010a2c7c53a8b171652065c3688bdb14261e6c1348b9301231b6c4044085832e021201fc01f0036115c001851f007e395c16b8503007605bc19a808f9a820d3a01fc003007e115c00f866500362cbc048837f00d616bc0b783350a9a0d3c3f58ca3269e20741f0820480d7147c06891e6807f043400f86650a3e006c22b8003007e388c03581a1036901ae00f851f00060dfc13e403f802e0a3c01a403ba6ea0e4c10c401b88ae007c001825f00361ae401d803f0b1a05542c58199247201ac3cd86a50e8e141c40e86870d0a0fa41488f970b6a0964402880912961f242d6406b8b16143c91c879b0d4a20743438685050e130c06a814c807f005c00d86b904be115c08680f1033200fc073801f0006143c150804515e62c5c4088ae323d22ca4440879b1b72051a022c0e7186201145178871032e09744938dbb072901162878adf1626130c7ab933d032e07c201fc0171082005c078825f003e143c01f8abd162e47a4594879b103a1a941f58685050d00fe00b801f01e2143c00d825f054200fc090824e807f007c01f810d003626a410e403f802e00ec06e80f10c4a36ec54a403b802e00ec4208045017e178c125804f1372023c8a2800306fe00fc0838f4f02762c94035854d111104ee00b813b007500fe00b9145080e458c191803f1e922c92022c0170076023c2be9145080e092c42083590036097c22b8003021a03c446983951246249449388bd008a007c28780e718620a840ac8af3162e2b8c59488811eae28bc12c415981ce379c3e0872f09b205647cb9055054d05662878adf1de62c4a0aac1b9000500ee0cc80170076097c00f800324064a0409c80f1027a05460cb81491b764e120a4c2df16362c3c43884c30f36051e143881c827b30ec571403b802e210400d825f003e000c901803b1dae18a4136809b01eb173416f8881010a2c7c58b8b2917b61b7402b86c71106008a042c2df176221d482a82dd1636084c589403b802e0d6412f8457021a03c446983950136249c617803b00e32c7c58b8ae30da22ca201dc87520aa021416e8bf11635006e00b884108ae04f400d801f04e5006e09e801f0006006c16c92390cfa1a942c5401b802e007c0a4803b027a1dbc28f845702de0cd40a880f50a8e01c40a3878f0cce1f0400d4151802e446426b803d096205440ac818f030a33840af4149802e04f401d801f08ae1dbc0b78626827b)))) (q (q (q (ReplayFast.packedGroup 6 0x4d1207ac007016e03a4078c0030cce000407840f38fa22c42078c0071596303455040b78006037487a8bb10006199c0008b1100b6355c2ef90bd0df21bdc363868704b61bbc55040018002005a01ec0030a0e019401a8691009600443668b248023004416a82ab07c200f2008c35900061b3402d881d02f61a1458890f500b620746ab8bb100060f0c37c85df0dee1b1c00884bd0aea096c0f7893f030602dc5768875217e26d43c684ec81d318b4072c7990fce016a06ec2d505560f84063c08d00e343e40c64001811a0002025c04b002d01963ff810d00e201943398e23010102e66168a9a80cb00d4038816500ca001c08680b9162d01c601a8007021a01c458b84d3017329d456882ff161a1a044d8925b187a18b47f782d509b60cbc11788b906c21bd410383d10bd101c6003889f006a019403880b90eca01043cc82fb00b502e6003866e81430fbc3c64071802e1ffc001807100971d9402540718ce6043404080170736000c597890f2781012e13884431e4501160e18a64806f19245624035806a1ffc0868037009601144d8822115c501163ff810d008a154c2e78673075e039c3c4805b1a7501163ff810d065601c412f87ff000e039c022933b01421e242c040a1825a48445d887e280e3005c3ff810d06ba08a2025c037006a01c43bd85c50c82012c29b84b501423ff2038c0330ffe0434175877b009617143208537018e12b401981711c7100de01b80351c4619cc3ff810d010100de01a87ff021a00dc03889b1187a11c2038c7ff00e1017602e871680e3001c339825f021a02043808b2f0e2618844cc8b030c9a01c2040c5cf075d017638087130c4226640384037806a001c3ff810d0356079c3c94035806a020405c800301aa4f0c00180d500b6097c02e803705220aac06dcb110d0a20740bd82870bbe4e3426184bd0bce07ac1658a95069a20c201bc03701cd0176001805d01ab005c8b7808d08fa0006000818d0a8e202a05cc03500961dec01986410b8a031c29b84ad0d2238e2050c03302e21bfa040c017000600d41d186cd00ba005c1d8919680bb016c02e4035800e043401a80a11c4602ec8f48b1715a22c34571874d164a02e407f83ef010102ee19a809f8006023404f40a1802e00d403285d112c1005600a803c806b000c003810d006a02844d88b1724b62a9c5688c3d161a029c31684db1fde0b5415587a5065e096c1f0808d11ca19ec1ed86bf1092101c0df85cd0ba63e92043c0950555020e001808d0106021a050c335000602340038035013f0054043d0f917ba0f6a038c7e3160900d6003877b03ce06ac1e780710dfa00d414989f8806b227c01a8086812b15548ed4087960e33a456540358006023401a8083802e000c80985c10f5a382c4114071821a2ec40328af3162e496c408862d11021e9c4248c9f00ae096c05990c080cb005419a803d8006023401acc6907b5005600b800307c2404c16a90ed0f5a199c3414007802e21040018083007a001c00b83ad07e60e745e0843520b24bbc16883570922034c0ea8014800f005c041803d0006115c08680710fee00d400382f30ce6028431286a515b1001e00b803d000601c43fb80830a5a115c1e18095016a001c58b8b1310e2019416a862d05561e64251814502ee021c39d4065800e2c4400b84570006020c01e80710fee1a1c0038a9d006a2c5c5898f7710e229ac1c48ad90a5a02d41c183c3013e20742ba8f5502d201943e08bcf161d027e00b87990f46051458788d509de109c9b64007802e020c01e852d000601c43fb8035012a02d4003809e816b04844d440078a5a3d5c261845700060f0c0038687016a016c43180bb271902d67ab84c308ae000c1e180b50f36207476680bb87be0a1a05ac0171eae115c00183c314e22a8c00e8b1b028a1e6440e83df1d99007626182330dba3c446b6885309ba007204fc6b90a5a2b8c4c68a9515be1a943cd88710d0e177c3dd861515a5025600b8003007a1fdc01a809e80e3005c041803d0006115c086851f08b2025401a876f066a02d406880710175034600183c3133a2c0c8ed8b13022216ac16a887102e61b1205dc0170a3e14b422b800307863d5c05d81450f32207414881110c5a3b340bd8575041629a205dc52d23ce2ec433e8006816b2b7c56c92530d49025600b83ad07e610bc24982d125c900f600b800301e2020c1f98457021a00f41ce843500e2224415240718ce6000c1e18e2300820bcc35287a10f4626740cf403d802e020c0788457021a025401e82f3014218940388adc814319cc2e7800307861a942f48b17133a2b6425f819f0f46436a038c017000603c404180e70c4a04f44518dac807b005c04a808301e2097c050803d0556218c343814a807b005c07880830006025405086b90a1e097c086803d027a1a4404d85cd00e2215c44088790292138c6c080db19ca4a0406f8fd30445028600b80f1013f1a440734095802e020c078800308ae388c19a8095007a2e441d44095802e115c07880830a1e388c28f91e7176217e203dc67d107e000c1e18b1b00f6037c153403d802e0fcc01e8144800f0b5431682cf00060f0c3d284c3000d021600b85cf00060fcc83580fe8107005c0018083025e1ffc1d683f3021a0254028809f010a078444c81e9044e12542198373186211c41cf40858ffe) (ReplayFast.packedGroup 6 0x2b444fc84b90da204da049c08b0036001c00480310136183c40e90490b9a30bc5948acd16362c4c43a887907da1b02048c08b003601040cc8031000e00241ce80910126026c61780eb15a218144fc41258116006c0204091873a024c010825f0116006c01886b9000e002404d8c2f0c1e2074824812501d627cc56889f90da21ccc1f6845f0121049e43b89e8824b001c004808b073a00c404d88710036183c40e90490b9a000c1e18d7301d627cc56889f90d1e1b745ed89c10cae216a075c08b0036001c004860f103a41242e6817124fd024e045801b000e00245948acd13522c6c40e83ed07de066485f878d1625022e004819905bd011e43b8f771525006e0cc87990012000c70f80930036011c044808b088a04cc3f785d71b11011e00d887302be024c0188007001204344eb80b5024a1e6c3d191f1158e2ba454e8b0f14d617540938cc3046603ac023826f068622e447e820e824b02d45898acd14e22c6c5518aef024a1e9c3d286ad10761b74119895b0e32162427387d3089a0bbc17b904f04b5006e00d815f8062001c004839d01364dcc3078c2f0b9a49fc43a84db217e04b43d1887713c104b65898b1b0f4e1b02049c031000e024c096839d0ce60e34051879b158e2ba454e8605161d028e0188009021a028a096c0930012001c07cd28126e6303493f40cb91ee4b42049c0210102057c00dc0090062043404d93730c1e006c3cd8fa0810302040108243000500c60cc80310126008400480030f320d4c70f4093812600c602080308127008434d8092815f002433985cf021a0bcc3cd87a10f46267409680ab05a9024e00493730012024c00388648127008407c800280631a44010c199006201040048075001200c43398021165e032c003810d06ce1a940d38a9c804300c4020803101960084003800908a6000c3cc8e1f06321484049864d1a521f043c882571dd5024e01886730196001c004810d05e61a944334031833202bc3168009000e0e7429080cb23b6359c04992a5106630bc0184093801202bc003839d0a42000c065802102c237141f0897f0652024c15887ed19da187c8e4881682c302bc0018021066a056e194881d05621fb41f0815b101a035c1ee40af8012001c1ce8521000600843cc8e1f00ea05bc015819500520ca459780cb000e00dc674883f015e2a5a014c02923b5032e06581610b9e19cc00480070006114c0b4852113260b520b0c199000600840b6800702c2032c004845302d21484597852d016a05bc40e8d3b259a4a940bd8111158a222c0b8c87707da1e120b7c799102a387a0b6c4430265032e04480070012000c0658e9282c300840038009000604a4065c407088a42e429040ab821a17ac0bb825b11ba192c0654021833205843398021165e00241c68041015601d20b0c39d02c105a62228cfd026635520b0c009000e148401091e7013633a493f41378e6621ea055c00900060f0c33688ed1b2e226c05582d50baa05b447882cf0caa156414140218332001c0048453000604dc0108319076900863398009000e043429091e724fe188417290b91cb60d9c43080410042105c3d181ba826f00242f98007073a14848f3927f0cfa1884430883f015e04dc94040af821a0e1420a8de7015e09d200bc73d002d057e0e28016828b051400b415b835a005a0acc1e3002d05561b8801682a706a400b4151a632005a0a6c9c9002d052e3fb80168293416400b414787fa005a0a1c1e9002d04fe6b48016819f033c00b413d8e0e005a05fc0bf002d04ee0e7801682673c8c00b4131a79a005a04cc099002d04be88c80168253451400b4121a0ba005a08ed013002d041e839801682032edc00b40f5872e005a078c3ff002d034e069801681df2d4c00b40e986ae005a073c3f9002d037e1f9801681bb0eac00b40a18732005a044c39b002d02061d8801680cb0eb400b403d86aa005a004c01710820ba40044035a1b640d416785cf0ce6131c20b81332319007623e80008013066401a80070ffe04340018065007a0594004808113622c5c53a8ad115c62a9c59284db0c4a11c47ab8001003a1a2c58f899f0fae1572040c035007a059400480650ffe043400180890ce60b5431682ab0f320b3c050835301ce0202050c10d01ba2ec405040dd825a0202050c007021a020499d92110bde0282044c00301e20372004c03d00ca1ffc06f8009162e2b8c2e7867320390026086867301d2020400b80e701120c2400440e9802e0e6c12080f48013094400440df802e0e6c01a803d02ca0194025c0030d9a016c40e8b11002e0f849c6820306ae030c5d58adc8023004400186cd00b6271201ec065006a001c3ff810d0a0e00f402580df13622c5c56884710b9e19cc307862d09b603941978b1f0bf624f436e85851062129c32740df800e1ffc06f867301d1037e00b800713ae043487a867301ea18b42f98bb102022b1c5358b0f153a445c2f780df141610548198fab051a0d140774101800e0b5416781010bde0fbc3c6918d2171040654980fb8b9e11ca025c03d00ca1ffc0868003009603e407a8af31362183c23840f5800e0434339838d01ea11c207cc017073602247498321223903d633985a9240a0e3431682d507de0b3c2f78fc50f1a0f647128ae8807b005c0328035000600f407a8b25011a0004344847d2026)) (q (ReplayFast.packedGroup 6 0x1c1af862d17622074588807302f6177c02b86c7006b1be432b88308013001400180a119de0aac3398328800b001c01a84a9000a3b5c04d85cd009219cc0048cb12501018e93f8ad0809322042e68bb100060f0c31682d526e6159425182cf217e215c2a28191025a1f2c6f340098006028433e91e7031a32d422082471b19001600680350ffe012400384a91762000c1e180090b9e19cc845903508e2136c1f685e90c5a03142b1865f00be0a0c002894711e21962024c00d000e00d42548bb10ffe000c06a801510222c5c58f8a5915e62b4492d8b0d0c5e3fbc02b901d172605aa01ac00d000e012476b862900c601d433980210c5a4dcc01a90b880eb018c006804901f218b433e869123cd018e003804917623b5c314800301420c84677800f0afa018c33985cf004240d43168f670c5e0b3c9b985630bde08bc0968877054d018e0508cef065101262f9800d04be001c3ff804900c60d7c5d886730b9e40d431682cf00e611c4010908b1ece136c06285630e1a032412d901d10921bac25e81f5127e0d0c2c28719153d01ce00382110c52296452787e314a1018e02487ff000602841908cef001e15f40318bb10ce6010416a82cf0b9e00847b384db0ac6017c3868947109212f429e864e80c7000c0508cef0642001c1b9850280931ffc001800d04be001c04680d50a062ec444e835f013e2c5c58f8a5915a2496c5868aa71fde1b7497384db05aa071c12d825d07c219ec48c83db08da101c233400d88ae00fc001801b000e003425484570042011c0c6806a804319cc010862c808f000c00384a901be02348b0816701dd003622b800d007f355c02d8003078618b43438685176220742ba86c7162100e608083390efe077c4cf853e801b00340208031800600b6194801b88620ac40a4400d88ae001c3cc800d004218a400d8ed68043173c339800307860b542f482cf004a158c0cf401b8a060dbc200400d8006003422b825f000e0f0c01d93731dae4a0409c862917621a4403a80290036432442686a505aa1e847bb82ad01a2128c45d8049178d006e31480750052432403d82d4801b037406f8321085e041c076916119de058c1944009800e291456093e1000e000c1e18ad1148a2b1c5608ac914162d0430e82e0800f00340208199001a000c0048031003600843cd8039080a17543d187a10f32001c70f9373133a2b1c3f4802b005a02bc20386730c1e004c055880e8073066401c803f00421e6c6068a9c807f0664001801b02da00340048e1f051208c201cc0210f420034018800700060f0c3398ac1044a0b52010c0a3001b002401c800d033214b2006c03900420e7401886b9000e043404889d71862018c023862d103a05ec438800d15a212e45538af310220fb4869831f0c1e0a0c12c8efb11ee0c5c2358b8f196900360018021000e00e404889d7008e18b43338031103a0f840458063186221c40bd800d00e621dc1f68259007e434c18f87c901020362039c3c30aea0afc03980cd1595022e0ab80d303ba064a023c063001a00c401080070072024461889d700060e7400d86b9021a1e643d087a3008e2b4425c8b2509b60c7c0668815050604740ca815d11ee0f6c0e58d2c808f001c018809100c61e8c618808b0c1e220402381908117001c01880911582303454b4063801a1b9c0188009000e00e40488c3113ae0e745948acd1546429c57780631c4a0f92006c0310042001c01c809118620e7400d870b0d720034049808b0c5a207443889f315a212e45538af310221a1c1f68d851a92183c1178efb05161b3a049c0310012001c618839d26e61e6c3d18ac715d2136c43b860f032100360188009000e00e40488c3113ae0e740868b29159a29c455190a715de47e40068b1300c6389486384db21fa0c14429826681230664001801b02da022401c8021073a00c435c8007001205bc031808b13e62b4425c8af31362204418f860f101220746b9884b07c2141c5d58383164a030c35a8815024204fa045c0630072022c617860f0b9a207443a904910e221e4093808b0c1e001c2e6887910e22074824887500421ae400183c3158e29842ba874906363d5440487cb10b9022e018800715d22b044c890ff14ca1a9418f86850d0e4c248698d4910ee1f2440080818a8a21442354063807200841ce80310d72001c004810d16522b34538806313522bbc006862d1c4a207434383ed10ea06441418545217e0c4c0654039800e0664040803901261d1c43389f2807302040cc825f073a00c4003808b012600e44f98ad1014e2a9c57988110c5a183c342868710b235cc80f848e807300e4617860f0b9a207443a904910e221e409380390c1e1734003887910e22074824887500421ae400183c3158e2a4c2ba82871eee0b1c26182628073006c3858031000e2ba45608991152e0e1420a862d0c861a1401c881d2612379c482828704b602441b1409381020e74003800916522a8c85390b8812312f4226408b810206641ce8031000e00249b9808b0f361e8c4ce8ac715d22a743078385082a190c43b81908117000c004801b033205bc0ca839d26e6008404080310d72001c0868acd13522a8c85385bf15de47e42b48b130c861e9c19789e111ea072c5f18de68037066409280910116006c01880210d72001c004839d013630bc04980eb13e6) (ReplayFast.packedGroup 6 0x1bf47128ca711021bc438640478002015c39a805e8073010c014800121ea097c330855305be1cc404a889f0c5a1e6401c808300ba219a01cc0010e62000c050832119de34645bf800e805300042a990f505be000c01481c1012d00a600090f505be0ce400180df0aa61cc401480391132363c0aa87c1080e379c021c1f7000100e604380008053115c00090f505be001c00183c3000a025428180290dfa329c16a862d0ac60892014c0070006000487a82df000a140c04a84570076173c2638f6700821bc40ba40278002001c0f68735014900060cc80008043158c251401d8b9e18a433a400d803a039c06340059132006c06f80dd007100060038001017e0014006839c803301f422d8076802314cc00c400580220aac339800100220aac002886307c200841db8457000e000400280bf00220aac43183e10042042c0bd80b500060f0c34285751622011c59240218216000c003897f00e2046c0c6825308820df2008c007000202fc00680210002001400880270052012c40e862d07c2000c00380bf009900a60018001005220741f080430d260c9c0c640438006376c095804307064e8a021c003000e376c0958d55102a15342c7859913de15dc26f4029800600043cc816f0056057422183db07c200a416a40278022000401880258006037c00380f5134900460008003000a004440e83e106521fb40314021800e000405f800500d6218c155817b004200940248b1100b60d7c12f86850bbe010c52c8af316522a9c56880271ae60fb42474043800e0d7c0218aca80d7001c00080bf001a000c0008005000e02fc01280210092012c40e862d07c201366ed9383051201340c68063856243e43318796809b147c9528d67114e0eea025c003000200143cc816f005600a416a83e11bb500a60c680288093092c00180a10252110c6779285001d00860128005000e000405f80b500060f0c22b800b004200c402d8863055605ec33e86850aea0b2c58885df1d9a2bb45908aa10f762c92023c86305960aac342867d02f6016c05a85df1d9a2bb459087bb154100c60018007003605143cc862d0cfa063444592a51ace380c526402580620aac33980248063001c0028001017e0034000800302b6004600080030d4e05ba002c011055619cc008805b000e000405f881d055605ec14880050ffe00c402386b90d0a2b2c1f68259129601240258011000e000405f800500622b2c2868b2500b62074155868502f60a440008b110a0e20741f68259127a1c2c2ef800714a629bc576819110ea105c1898de708d63dd408a8119136a411c2f6404b8d22011a024cb11000e294c53786fb15b9011e00883348063004402d8007000202fc155829104be25fc01880db0142012a018c011000e0004155825f12fe001434883cf06be00c4592804380b62074155817b05221a141f6825b11fe2a8420a8b11000e380488d4035800e291454993e1158100c60028acb0023000400380bf001a004200ac3ef05a90046008800100061f5c9cb8005003a227c409862d002a496a008c007000202fc002800d000203fc4b3800301aa027a002c001000e115c05f8021000e0014008804d0002016c40e82ab02f60a4422b8003078600c434b86850aea0b1c1658337271a293c5358a1715b100c600283348023001c00080bf00b62074155817b0522000c06f845707861d9c06e80c100421a142ba82bf23d6057406b89450e4a232c39384fd08560522004c0f502fd00160038001017e000c006803b008d0006002800100120e72002c2e90003000c1e1800100b6355c0028b1110c618b40bd8bb10d8e42f412c8575164a21ac20c84170fb22c82002c00100b601040008b250062001401a8011016d00d6000833480630004012c6910669000600380011dae0094314800c804b001c0008ed7000a00c404d861d1762173444080490a1a018c01286b9006a29d458b8b1f26e62ca4509871f04ca352201ac0071dae18740028881176200d458d8a6d10b2010c3e340358c3a22047e2803526120642024c0010062115c0358003007f006c0c64035908629ac5899225063e22ac0704031800e000476b80050c522ec4018850d0d22009603180071dae479c29081c7217e221441781791f8a21dc58d4001800e0094254800d0006023401a8001009211f201ac035000a001c2868bb1004a12a400a8a75162e2c7c52c8b0d15a22bcc92d91e120a2136c36e860b25f24c3442d84bd0166045a01ac003011a001c012800508ae037c00d916101de063420390b905ce29d458f8a5915e608cc0564025806a00fc00680070ce60b5431682cf176208441f7805700be00946ae405f800e09aa02bc00716c100fe348803e8093039c9a2403f806a001c00a8a59161a2b4492d8ce6806b000c01d8035003636b201ac0070a060032012c5ef0f19008e0038736800b00141ce83b5000a0e7403e80098ce60024006c5cf0ce6000c1e1802105aa17a41f783ed004a422c316856300be0a0c4a388f10caa128432c4009800e041431486a5149d001612f800d000a016c6ab80090ffe2c4403188630c5a2d5c1f783ed0d0a008c0f785df106100260028d5700b6003412f80070092002440e82ab02f600fc34283ed006a150c02b4035902200d458b4057800a097c5d8803f16221f8c58c4049800a355c02d800d04be))) (q (q (ReplayFast.packedGroup 6 0x3e8c28a40158002001c1ce800508ee000c00a84c500161f5c00690fb002e0a7c7714017800211dc87d83e702460f2a00ac00100220054003800518b2000c044839d0fae259c006869300a22f540a780f703ae04ec7778379133e09441b680ce802b00040038005000600cc0728c59000211dc00690d921f500463488007800222fc002c001073a00bc0028007002210b400a8409002e013c00c848b001e000423183870eb9006644c80030ece0ce40a9882b0d2e251200bc001000e000c3c08c58802b00040038899073e050c078812f0b861a5c00c40118d22001e00084830cfa001c27b8011002a0f54216401580020e740028463005e316401d80139b7643ea008c0010906001c27b8011212610b2008c00100ca001c001801100a231643eb80130e5e459400a801b002e076c30181348037000c3eb899f13661e442a392ef03e5005600187d701a600f406789b30402151c0f9401380061f5c032800504ae1e5c3c88547133e1ebc09780d321be03a2008c3e30005001e000800508c6001c20487b900021ea40014007800225b40018765090619f41ce8457005e186c0034005800203d40028899041a05341cf875100310016000839d005e000c241808f18b1000e00082170332000401783fb07e21b74001847700260014245873914264b9c505896d0a8a30d2002c001005e004c69480010006001401780130ce600441e1847707f61f043e687cf002a12a485f828d11e202c200ac001000a10b41fd89cf088e000c23b800b00fe00441eb8099133e014a002c001000611dc1fd83f1005e004c002848b12da1b7439c867325ce4c0450980150c6a08ba002c0050022000c0008477005e006c050869d19de0dca009c0050026004200dcc0d08c5004e000800e80230004017800308ee3e0487d4005800222fc001c00107f6000c009801d000a008462c8001085a273c22388990046118c00890090811004600d85c501be2264032840b0efe01b42ce8595002226cc03781468047037c07a842f02964b948b08493092a4bbc05e815880430004009801d18b2037c3f840058002001462c401d8002004c00183fb07e21b7487d85cf003a122c010842d139e111c0058025004614a2012c001005e10b41fd83f10e72173c20484a9056600942fb84e9260239bc7b88058804b00041fd842d005e0fc415985cf0dba1f343e78831068e016473740238b8a226420582c301ea2264011899f03163fb40698f6b01d21654449402381ea0a142b5878e8043000400e80030b9e004c1fd83f10dba14a400083f10b9e19cc07a823711a6008a00ec0010006004c44c83fb01ba0ce400e842d139e008422387510f29007600e80208047000422384011955008600085cf07e21b74294401d8672037444c80fc8033047c62c40138002000c01784830026037c33440138002000c241866d005e115c1fd90fb0a3a36ec0098447003a043400c842d0412210c875827f20aa1974126401d800225b4241850301c5006661282548027000402a83f080070004001800f0002004c00183fb07e21b74348842d0b9a14a2009c001000631640a6820d11321a5c1cf811e801f003462c4003800200bc001800b011a31a4077400b80023162001c00107f600bc87d800308c60004241841f20aa210c6f387cf054e00041f88bb9000225b41f88197267a08ba001c96d0002120c22b802f0cfa000c003c209061d000e000800318b203d435182a91ed61f740a88f3506062034452400380020fec001844704c21d842164003800225b4241867d08ae00bc2bf830e800306640058001000614b4003839d08b601f4007866d0555001e0058001000e03ca007c00116061d3c53440078016000426984eb02ca14b401380071d7202fc007850d003a011401b874f23b61722007c00b0002001c01380bf0a5a059475c84d309d6009472b801d0046010a005c199001e0e7400580010a1e19cc15580270006004c03c80df1bb5003e0cc800b00024f7400580010a1e009c00382770b6602fc00780190042436c3398f670de2219a010c007004e09dc3138c0d270500660348b16801f001c01380bf00060f0c22b800f211619cc5c890350c5a3d9c0bb8020801f009c001802d0061002e0cc8003001600641ce400b801e0ed4007800b000e009c05f87ff000203fc4b3835f00523ae403380391aea19cc00e8b4f1ecd00a63ff80270e16001c05f87f906be00d45248d75003a00a2007c00f008e4f0c0004047801e002c01383cf076d003e0058027000603fc00689670175002e007800b0ce60aac3398085004d002e19c80010e620374003804f053a04c40138d2f0182000c06f800b23d60adc04e80d7029225149d393908017001c06e8003004e013c77080c10016037c01d808d035e03bc1ee899f26b61e2c08488a9096602a2007c003004e002c06f8007017e0f4c007867305561ffc01380ff1d72008e013870b0a32008a007c003004e1ddc50781a5001e05740774043804e000c01d8030807300040038a4f0e9a291a014c00703ca02e458640278332000416f82e9008e00a401380010cc20b7c0218039003a33dc0238029004e010c000803905be198458c801d800e3c0c0008003001a19cc2388f67206a436c00e85630de2263a01cc007008e00a40138f0300860004330809505560b543168039059e) (ReplayFast.packedGroup 4 0x14000800c8023000487d802f002236ec2314011801203d4089800500020fc43cd8012801f00441ce800f008100460cc8001002200bc00790da8023001400083f1005e004435d8483007e1a4c00b84c51bce000400283f10d76120c349801708c600fc00a8476802f002400084e5025100460008011005e43ec001800109ee143c000800507e2003c12f8871032e0a1c6e24011801200040178277002213146f38009000209dc017801108ee118c1f8801592da001426d930910e220cc0e9400d88ee00341f840118002003c008803f0027044424140118002002413b801308c5003e00280010e0500260cc8008801b248487d40098006001400084ab073a001e0a083f0800b000c00084608007066400082170002001c0018005005e131461a400788ae00044b6800318b201f40178463000a19cc07d40038006010400240038002001c23b80050ce6000c62c810f12ce01fc072844709ee003c0068008801f00143398003017e3d9a006c001011204f418a801e800f00040018c59077a13dc22380050ce6001c004cb6f0859001e000800318b20ef422383f1000a002402a8482800b0004008842d002a10240068463000a0d7c1ce802f000e1ff400790fa801b000462c8001000a11dc0038011000600341fa90fb1d8e000c3eb878f0622)) (q (ReplayFast.packedGroup 2 0x1e6c16680050002001c0008005001a003c2458009007e11dc00884070d2613941c0818d1d2e0f840014009800200141f886bb0905000e00487ed0012000c01582b121f220343cb80d70a8e01843df401180060004002800f09160c7c29683f102061f046cc400d800a000401783f10f36003486d8010801b) (ReplayFast.packedGroup 0 0x160664000800507e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h42 h53 h58 h59 h62 h64 h111 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3981,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1531 u126 126),(R u111 Z2203 111)⟩,⟨⟨(R u7 Z296 7),(R u111 Z3247 111),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z983,(R Z4054 u26 26),Z983,Z983⟩,Z1624,(R u62 Z2343 62)⟩,⟨⟨Z516,Z3495,Z516,Z516⟩,⟨(R u71 Z1146 71),Z4139,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,(R u122 Z2581 122)⟩,⟨⟨(R u70 Z664 70),Z3909,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1380,(R u7 Z1965 7),Z2695⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2905,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z3999,Z892,Z892⟩,Z1549,(R u42 Z2235 42)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3314 u126 126),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4072 u53 53),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1647 1),(R u111 Z2418 111)⟩,⟨⟨(R Z552 u140 140),Z3560,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1184,(R Z4158 u53 53),Z1184,Z1184⟩,Z1831,Z2630⟩,⟨⟨(R u7 Z703 7),Z3927,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1407,Z2016,(R u62 Z2767 62)⟩⟩,⟨⟨⟨Z141,(R u122 (R u121 Z2981 121) 122),Z141,Z141⟩,⟨Z925,Z4017,Z925,Z925⟩,Z1571,Z2267⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3372,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1060 6),Z4092,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1705,(R (R (R Z2459 u47 47) u64 64) u176 176)⟩,⟨⟨Z580,Z3651,Z580,Z580⟩,(R u57 Z1229 57),Z1879,Z2655⟩,⟨⟨Z751,Z3945,Z751,Z751⟩,Z1427,Z2049,Z2806⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u62 Z3167 62),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z4035,Z952,Z952⟩,Z1599,(R u111 Z2306 111)⟩,⟨⟨Z480,Z3420,Z480,Z480⟩,⟨(R u70 Z1102 70),Z4110,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1752,(R u57 Z2497 57)⟩,⟨⟨(R Z627 u69 69),Z3866,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1339,(R u6 Z1923 6),Z2677⟩,⟨⟨Z784,Z3963,Z784,Z784⟩,Z1481,(R u42 Z2124 42),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2885 u64 64) u184 184),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z852,Z3985,Z852,Z852⟩,Z1535,Z2223⟩,⟨⟨(R u71 Z302 71),Z3296,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z989,(R (R Z4058 u26 26) u53 53),Z989,Z989⟩,Z1630,Z2357⟩,⟨⟨Z525,Z3505,Z525,Z525⟩,⟨(R u71 Z1153 71),Z4143,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1800,(R Z2590 u113 113)⟩,⟨⟨(R u70 Z673 70),Z3913,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1384,(R u7 Z1977 7),Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2909,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z4003,Z898,Z898⟩,Z1555,(R u42 Z2239 42)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3319,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z4077,Z1037,Z1037⟩,(R u1 Z1658 1),(R u111 Z2422 111)⟩,⟨⟨Z556,Z3598,Z556,Z556⟩,⟨Z1191,Z4164,Z1191,Z1191⟩,Z1837,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3931,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1411,Z2025,(R Z2776 u53 53)⟩⟩,⟨⟨⟨Z164,(R u122 Z3090 122),Z164,Z164⟩,⟨Z931,Z4022,Z931,Z931⟩,Z1576,(R Z2272 u106 106)⟩,⟨⟨(R u42 Z434 42),Z3378,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u6 Z1073 6),Z4096,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1720,(R u111 Z2464 111)⟩,⟨⟨(R Z601 u5 5),Z3689,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1235 57),Z1889,Z2659⟩,⟨⟨Z760,Z3949,Z760,Z760⟩,Z1434,Z2061,Z2814⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z962,Z4040,Z962,Z962⟩,(R (R Z1611 u64 64) u160 160),(R u42 Z2330 42)⟩,⟨⟨Z490,Z3427,Z490,Z490⟩,⟨(R u7 Z1113 7),Z4125,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1763,Z2542⟩,⟨⟨(R u6 Z635 6),Z3897,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1938 70),Z2681⟩,⟨⟨Z790,Z3967,Z790,Z790⟩,(R u62 Z1490 62),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2893,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3989,Z872,Z872⟩,Z1539,(R u42 Z2227 42)⟩,⟨⟨(R u71 Z310 71),Z3300,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z996,Z4063,Z996,Z996⟩,Z1634,(R u111 Z2409 111)⟩,⟨⟨Z529,Z3524,Z529,Z529⟩,⟨Z1163,(R Z4148 u53 53),Z1163,Z1163⟩,(R Z1820 u164 164),Z2610⟩,⟨⟨(R u70 Z679 70),Z3919,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1394,(R u71 Z1994 71),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2924 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z4007,Z905,Z905⟩,Z1562,Z2243⟩,⟨⟨(R u1 Z373 1),Z3324,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z4082,Z1045,Z1045⟩,(R u65 Z1679 65),(R u111 Z2430 111)⟩,⟨⟨Z564,Z3613,Z564,Z564⟩,Z1198,Z1848,Z2647⟩,⟨⟨(R u111 (R u71 Z727 71) 111),Z3937,(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,Z1415,Z2035,Z2785⟩⟩,⟨⟨⟨Z190,(R Z3103 u123 123),Z190,Z190⟩,⟨Z939,Z4026,Z939,Z939⟩,Z1584,Z2276⟩,⟨⟨Z453,Z3385,Z453,Z453⟩,⟨(R u70 Z1086 70),Z4101,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1742,(R u111 Z2470 111)⟩,⟨⟨Z610,Z3816,Z610,Z610⟩,Z1312,(R Z1900 u69 69),Z2663⟩,⟨⟨Z768,Z3953,Z768,Z768⟩,(R Z1454 u157 157),(R u57 (R u42 Z2072 42) 57),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z975 u148 148),Z4044,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1615,(R u42 Z2334 42)⟩,⟨⟨Z501,Z3446,Z501,Z501⟩,⟨(R u7 Z1126 7),Z4129,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1774,Z2553⟩,⟨⟨(R u6 Z644 6),Z3901,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1365,(R u70 Z1946 70),Z2685⟩,⟨⟨(R u1 Z802 1),Z3971,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1502 u26 26),(R (R (R u42 Z2143 42) u58 58) u170 170),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2899,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z3995,Z880,Z880⟩,Z1544,Z2231⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3310,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1001,Z4068,Z1001,Z1001⟩,Z1638,(R u111 Z2413 111)⟩,⟨⟨Z538,Z3550,Z538,Z538⟩,⟨Z1174,(R Z4153 u53 53),Z1174,Z1174⟩,Z1826,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),Z3923,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1403,(R u111 (R u71 Z2002 71) 111),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z916,Z4013,Z916,Z916⟩,Z1566,Z2257⟩,⟨⟨(R u1 Z383 1),Z3352,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1054 u69 69),Z4086,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1696,Z2435⟩,⟨⟨Z576,Z3641,Z576,Z576⟩,Z1207,Z1852,Z2651⟩,⟨⟨Z739,Z3941,Z739,Z739⟩,Z1421,Z2042,(R Z2800 u126 126)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z3117 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z948,Z4031,Z948,Z948⟩,Z1589,(R (R Z2300 u47 47) u173 173)⟩,⟨⟨(R Z473 u106 106),Z3412,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u70 Z1095 70),Z4106,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2478⟩,⟨⟨Z618,Z3823,Z618,Z618⟩,Z1322,(R u6 Z1915 6),Z2667⟩,⟨⟨Z775,Z3959,Z775,Z775⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2080 57),Z2834⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z979,(R Z4049 u26 26),Z979,Z979⟩,Z1620,(R u62 Z2339 62)⟩,⟨⟨Z507,Z3473,Z507,Z507⟩,⟨(R Z1132 u151 151),Z4134,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1780,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),Z3905,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1951 70),Z2691⟩,⟨⟨(R Z814 u145 145),Z3977,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1512,(R (R (R Z2193 u47 47) u59 59) u171 171),Z2856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2880 u64 64) u184 184),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3982,Z845,Z845⟩,(R Z1532 u126 126),Z2205⟩,⟨⟨(R u7 Z297 7),(R u111 Z3257 111),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z984,(R Z4055 u26 26),Z984,Z984⟩,Z1627,(R u62 Z2345 62)⟩,⟨⟨Z519,Z3498,Z519,Z519⟩,⟨(R u71 Z1148 71),Z4140,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1794,Z2583⟩,⟨⟨(R u70 Z667 70),Z3910,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1381,(R u7 Z1968 7),Z2697⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2906,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z894,Z4000,Z894,Z894⟩,Z1550,(R u42 Z2236 42)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3316 u126 126),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z4073,Z1032,Z1032⟩,(R u1 Z1649 1),(R u111 Z2419 111)⟩,⟨⟨(R Z553 u140 140),Z3581,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1186,(R Z4159 u53 53),Z1186,Z1186⟩,Z1832,Z2639⟩,⟨⟨(R (R Z709 u47 47) u143 143),Z3928,(R (R Z709 u47 47) u143 143),(R (R Z709 u47 47) u143 143)⟩,Z1408,Z2019,(R u62 Z2768 62)⟩⟩,⟨⟨⟨Z161,(R (R u122 (R Z2998 u106 106) 122) u126 126),Z161,Z161⟩,⟨Z926,Z4018,Z926,Z926⟩,Z1572,Z2268⟩,⟨⟨Z421,Z3373,Z421,Z421⟩,⟨(R u6 Z1067 6),Z4093,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u42 Z1707 42),(R (R (R Z2460 u47 47) u64 64) u176 176)⟩,⟨⟨Z590,Z3661,Z590,Z590⟩,(R u57 Z1231 57),Z1881,Z2656⟩,⟨⟨Z752,Z3946,Z752,Z752⟩,Z1428,Z2051,Z2811⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u62 Z3168 62),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z4036,Z954,Z954⟩,Z1601,(R u111 Z2317 111)⟩,⟨⟨Z481,Z3422,Z481,Z481⟩,⟨(R u70 Z1103 70),Z4112,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1754,(R u57 Z2502 57)⟩,⟨⟨(R Z628 u69 69),Z3868,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1924 6),Z2678⟩,⟨⟨Z786,Z3964,Z786,Z786⟩,Z1483,(R u42 Z2126 42),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3986,Z858,Z858⟩,Z1536,(R u42 Z2224 42)⟩,⟨⟨(R u71 Z303 71),Z3297,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z990,(R Z4059 u26 26),Z990,Z990⟩,Z1631,Z2359⟩,⟨⟨Z526,Z3506,Z526,Z526⟩,⟨(R u71 Z1155 71),Z4144,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1801,Z2594⟩,⟨⟨(R u70 Z674 70),Z3914,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1385,(R u71 Z1988 71),Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2910,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,Z4004,Z900,Z900⟩,Z1558,Z2240⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3320,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z4078,Z1039,Z1039⟩,(R Z1661 u161 161),(R u111 Z2424 111)⟩,⟨⟨Z557,Z3602,Z557,Z557⟩,⟨Z1193,Z4166,Z1193,Z1193⟩,Z1839,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u111 (R u71 Z721 71) 111),Z3932,(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,Z1412,Z2028,Z2780⟩⟩,⟨⟨⟨Z187,(R u122 Z3091 122),Z187,Z187⟩,⟨Z933,Z4023,Z933,Z933⟩,Z1578,(R Z2273 u106 106)⟩,⟨⟨(R Z442 u26 26),Z3380,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u6 Z1074 6),(R Z4097 u53 53),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1722,(R u111 Z2467 111)⟩,⟨⟨(R Z602 u5 5),Z3690,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1237 u26 26),Z1890,Z2660⟩,⟨⟨Z761,Z3950,Z761,Z761⟩,(R Z1450 u157 157),Z2062,Z2815⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z963,Z4041,Z963,Z963⟩,(R (R Z1612 u64 64) u160 160),Z2331⟩,⟨⟨Z493,Z3441,Z493,Z493⟩,⟨(R u7 Z1116 7),Z4126,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1768,Z2547⟩,⟨⟨(R u6 Z638 6),Z3898,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1940 70),Z2682⟩,⟨⟨Z792,Z3968,Z792,Z792⟩,(R u62 Z1491 62),(R (R (R u42 Z2140 42) u58 58) u170 170),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2896,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3990,Z873,Z873⟩,Z1540,Z2228⟩,⟨⟨(R u71 Z311 71),Z3307,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z4064,Z998,Z998⟩,Z1635,(R u111 Z2410 111)⟩,⟨⟨Z530,Z3545,Z530,Z530⟩,⟨Z1168,Z4149,Z1168,Z1168⟩,(R Z1823 u164 164),Z2613⟩,⟨⟨Z682,Z3920,Z682,Z682⟩,Z1395,(R u71 Z1997 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2925 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z4008,Z907,Z907⟩,Z1563,Z2254⟩,⟨⟨(R u1 Z376 1),Z3327,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1048,Z4083,Z1048,Z1048⟩,(R (R Z1687 u105 105) u113 113),(R u111 Z2432 111)⟩,⟨⟨Z566,Z3632,Z566,Z566⟩,Z1200,Z1849,Z2648⟩,⟨⟨(R u71 Z729 71),Z3938,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1417,Z2037,Z2786⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u62 (R u57 Z3106 57) 62),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z942,(R Z4027 u53 53),Z942,Z942⟩,Z1585,Z2283⟩,⟨⟨Z459,Z3386,Z459,Z459⟩,⟨(R u70 Z1089 70),Z4103,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1743 u106 106),(R u111 Z2471 111)⟩,⟨⟨Z612,Z3817,Z612,Z612⟩,(R u122 Z1313 122),(R Z1901 u69 69),Z2664⟩,⟨⟨Z769,Z3954,Z769,Z769⟩,Z1456,(R u57 (R u42 Z2074 42) 57),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3211,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z976 u148 148),Z4045,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1616,(R u62 (R u42 Z2335 42) 62)⟩,⟨⟨Z503,Z3469,Z503,Z503⟩,⟨(R u7 Z1127 7),Z4131,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1775,Z2554⟩,⟨⟨(R u6 Z647 6),Z3902,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1369 u89 89),(R u70 Z1947 70),Z2686⟩,⟨⟨(R u1 Z804 1),Z3972,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1508,Z2170,Z2849⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z3996,Z882,Z882⟩,Z1545,Z2232⟩,⟨⟨Z315,(R Z3311 u126 126),Z315,Z315⟩,⟨Z1002,Z4069,Z1002,Z1002⟩,Z1639,(R u111 Z2414 111)⟩,⟨⟨Z540,Z3553,Z540,Z540⟩,⟨Z1176,Z4154,Z1176,Z1176⟩,Z1827,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z3924,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1404,(R u71 Z2003 71),(R u62 Z2764 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z919,Z4014,Z919,Z919⟩,Z1567,Z2258⟩,⟨⟨(R u65 Z396 65),Z3353,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1055 u69 69),Z4087,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u42 Z1698 42),Z2450⟩,⟨⟨Z577,Z3642,Z577,Z577⟩,Z1210,Z1863,Z2652⟩,⟨⟨Z745,Z3942,Z745,Z745⟩,Z1423,Z2043,(R Z2801 u126 126)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3118 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z949,(R Z4032 u26 26),Z949,Z949⟩,Z1590,(R Z2301 u173 173)⟩,⟨⟨Z474,Z3413,Z474,Z474⟩,⟨(R u70 Z1097 70),Z4107,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,Z2487⟩,⟨⟨Z619,Z3824,Z619,Z619⟩,Z1328,(R u6 Z1918 6),Z2674⟩,⟨⟨Z777,Z3960,Z777,Z777⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2081 57),Z2835⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z980,(R Z4050 u26 26),Z980,Z980⟩,Z1621,(R u42 Z2340 42)⟩,⟨⟨Z510,Z3488,Z510,Z510⟩,⟨(R u71 Z1139 71),(R Z4135 u53 53),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u6 Z653 6),Z3906,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1373 u123 123),Z1952,Z2692⟩,⟨⟨(R u65 Z821 65),Z3978,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,(R (R Z2194 u59 59) u171 171),Z2857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2881 u64 64) u184 184),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z846,(R Z3983 u26 26),Z846,Z846⟩,(R Z1533 u126 126),(R u111 Z2214 111)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z986,(R Z4056 u26 26),Z986,Z986⟩,Z1628,(R u62 (R u42 Z2346 42) 62)⟩,⟨⟨Z521,Z3500,Z521,Z521⟩,⟨(R u71 Z1150 71),Z4141,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1798,Z2586⟩,⟨⟨(R u70 Z668 70),Z3911,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1382,(R u7 Z1971 7),Z2699⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2907,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,Z4001,Z896,Z896⟩,Z1552,(R u42 Z2237 42)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3317,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z4074,Z1034,Z1034⟩,(R u1 Z1650 1),(R u111 Z2420 111)⟩,⟨⟨Z554,Z3582,Z554,Z554⟩,⟨Z1187,(R Z4161 u53 53),Z1187,Z1187⟩,Z1835,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),(R Z3929 u53 53),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1409,Z2022,(R u62 Z2770 62)⟩⟩,⟨⟨⟨Z162,Z3052,Z162,Z162⟩,⟨Z928,Z4019,Z928,Z928⟩,Z1573,Z2269⟩,⟨⟨(R u42 Z425 42),Z3375,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u6 Z1069 6),Z4094,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u42 Z1710 42),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z596,Z3663,Z596,Z596⟩,(R u57 Z1232 57),Z1884,Z2657⟩,⟨⟨Z755,(R Z3947 u26 26),Z755,Z755⟩,Z1429,Z2054,Z2812⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u62 Z3178 62),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z957,Z4038,Z957,Z957⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z484,Z3424,Z484,Z484⟩,⟨Z1105,Z4123,Z1105,Z1105⟩,Z1758,(R u57 Z2503 57)⟩,⟨⟨(R Z630 u69 69),Z3895,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1925 6),Z2679⟩,⟨⟨Z787,Z3965,Z787,Z787⟩,Z1484,(R u42 Z2128 42),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2890,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z866 u26 26),Z3987,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1537,(R u42 Z2225 42)⟩,⟨⟨(R u71 Z308 71),Z3298,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z993,(R Z4060 u26 26),Z993,Z993⟩,Z1632,(R (R Z2380 u106 106) u126 126)⟩,⟨⟨Z527,Z3517,Z527,Z527⟩,⟨(R u71 Z1156 71),Z4146,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1806,Z2600⟩,⟨⟨(R u70 Z676 70),Z3915,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1392,(R u71 Z1991 71),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2911,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,(R Z4005 u53 53),Z902,Z902⟩,Z1560,Z2241⟩,⟨⟨Z368,Z3321,Z368,Z368⟩,⟨Z1041,Z4080,Z1041,Z1041⟩,(R u65 Z1670 65),(R u111 Z2425 111)⟩,⟨⟨Z558,Z3610,Z558,Z558⟩,Z1194,Z1846,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z723 71),Z3933,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1413,Z2033,Z2782⟩⟩,⟨⟨⟨Z188,(R u122 Z3093 122),Z188,Z188⟩,⟨Z935,Z4024,Z935,Z935⟩,Z1579,Z2274⟩,⟨⟨Z448,Z3382,Z448,Z448⟩,⟨(R u6 Z1076 6),Z4098,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,(R u111 Z2468 111)⟩,⟨⟨(R Z605 u5 5),Z3696,(R Z605 u5 5),(R Z605 u5 5)⟩,(R u122 Z1308 122),Z1892,Z2661⟩,⟨⟨Z763,Z3951,Z763,Z763⟩,(R Z1451 u157 157),(R u57 (R u42 Z2067 42) 57),Z2823⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R u62 Z3182 62) u64 64) u190 190),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z972 u148 148),Z4042,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1613 u64 64) u160 160),(R u62 Z2332 62)⟩,⟨⟨Z495,Z3443,Z495,Z495⟩,⟨(R u7 Z1118 7),(R Z4127 u53 53),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1769,Z2548⟩,⟨⟨(R u6 Z641 6),Z3899,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1353,(R u70 Z1941 70),Z2683⟩,⟨⟨(R u1 Z795 1),(R Z3969 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u62 Z1496 62),(R (R (R u42 Z2141 42) u58 58) u170 170),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2897,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3991,Z875,Z875⟩,Z1541,Z2229⟩,⟨⟨(R u71 Z312 71),Z3308,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z4065,Z999,Z999⟩,Z1636,(R u111 Z2411 111)⟩,⟨⟨Z532,Z3546,Z532,Z532⟩,⟨Z1170,Z4150,Z1170,Z1170⟩,(R Z1824 u164 164),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z686,Z3921,Z686,Z686⟩,(R Z1396 u26 26),(R u111 (R u71 Z1999 71) 111),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z4009,Z911,Z911⟩,Z1564,Z2255⟩,⟨⟨(R u1 Z379 1),Z3328,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z4084,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,(R u111 Z2433 111)⟩,⟨⟨Z574,Z3633,Z574,Z574⟩,Z1202,Z1850,Z2649⟩,⟨⟨(R u111 (R u71 Z730 71) 111),Z3939,(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,Z1418,Z2038,Z2791⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u62 (R u57 Z3111 57) 62),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z945,Z4028,Z945,Z945⟩,Z1586,(R (R Z2297 u47 47) u173 173)⟩,⟨⟨(R Z469 u106 106),Z3388,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u70 Z1091 70),Z4104,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1744 u106 106),Z2475⟩,⟨⟨Z613,Z3818,Z613,Z613⟩,(R u122 Z1315 122),(R Z1902 u69 69),Z2665⟩,⟨⟨Z771,Z3955,Z771,Z771⟩,Z1462,(R u57 Z2076 57),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3226,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z977 u148 148),Z4047,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1617,(R u42 Z2336 42)⟩,⟨⟨Z504,Z3470,Z504,Z504⟩,⟨(R u7 Z1129 7),Z4132,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1777,Z2560⟩,⟨⟨(R u6 Z648 6),Z3903,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1949 70),Z2689⟩,⟨⟨(R u1 Z806 1),Z3973,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1509,Z2185,Z2850⟩⟩⟩,⟨⟨⟨⟨Z35,Z2902,Z35,Z35⟩,⟨Z884,Z3997,Z884,Z884⟩,Z1546,Z2233⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3312 u126 126),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1003,Z4070,Z1003,Z1003⟩,Z1640,(R u111 Z2415 111)⟩,⟨⟨(R Z550 u140 140),Z3557,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1178,Z4155,Z1178,Z1178⟩,Z1828,Z2626⟩,⟨⟨(R u7 Z697 7),Z3925,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1405,(R u111 (R u71 Z2004 71) 111),Z2765⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u122 (R u121 Z2974 121) 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z4015,Z921,Z921⟩,Z1569,Z2259⟩,⟨⟨(R u65 Z399 65),Z3357,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1056 u69 69),Z4089,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u42 Z1701 42),(R (R (R Z2456 u47 47) u64 64) u176 176)⟩,⟨⟨Z578,Z3644,Z578,Z578⟩,Z1212,(R (R Z1875 u5 5) u53 53),Z2653⟩,⟨⟨Z746,Z3943,Z746,Z746⟩,Z1425,Z2045,(R Z2804 u126 126)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3124 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z950,Z4033,Z950,Z950⟩,Z1595,(R (R Z2302 u47 47) u173 173)⟩,⟨⟨Z477,Z3415,Z477,Z477⟩,⟨(R u70 Z1099 70),(R Z4108 u53 53),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1749,(R u57 Z2490 57)⟩,⟨⟨Z622,Z3825,Z622,Z622⟩,Z1334,(R u6 Z1920 6),Z2675⟩,⟨⟨Z778,Z3961,Z778,Z778⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2083 57),Z2836⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z981,(R Z4051 u26 26),Z981,Z981⟩,Z1622,(R u62 (R u42 Z2341 42) 62)⟩,⟨⟨Z512,Z3489,Z512,Z512⟩,⟨(R u71 Z1142 71),Z4136,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z656 u142 142),(R Z3907 u26 26),(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R Z1374 u89 89) u123 123),Z1958,Z2693⟩,⟨⟨(R u65 Z824 65),Z3979,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1518,(R (R (R Z2195 u47 47) u59 59) u171 171),Z2858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2884 u64 64) u184 184),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,(R Z3984 u26 26),Z849,Z849⟩,Z1534,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 Z301 71),Z3295,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z987,(R Z4057 u26 26),Z987,Z987⟩,Z1629,(R u62 (R u42 Z2348 42) 62)⟩,⟨⟨Z522,Z3501,Z522,Z522⟩,⟨(R u71 Z1152 71),(R Z4142 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1799,(R u122 Z2587 122)⟩,⟨⟨(R u70 Z670 70),Z3912,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1383,(R u7 Z1974 7),Z2729⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2908,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z897,Z4002,Z897,Z897⟩,Z1553,(R u42 Z2238 42)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3318,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z4076,Z1035,Z1035⟩,(R u1 Z1653 1),(R u111 Z2421 111)⟩,⟨⟨Z555,Z3586,Z555,Z555⟩,⟨Z1189,Z4162,Z1189,Z1189⟩,Z1836,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z717 71),(R Z3930 u53 53),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1410,Z2023,(R u62 Z2771 62)⟩⟩,⟨⟨⟨Z163,(R u122 Z3089 122),Z163,Z163⟩,⟨Z929,Z4020,Z929,Z929⟩,Z1575,(R Z2270 u106 106)⟩,⟨⟨(R u42 Z428 42),Z3376,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u6 Z1071 6),Z4095,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1716,(R u111 Z2462 111)⟩,⟨⟨Z599,Z3670,Z599,Z599⟩,(R u57 Z1234 57),Z1886,Z2658⟩,⟨⟨Z758,(R Z3948 u26 26),Z758,Z758⟩,Z1431,Z2059,Z2813⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z958,Z4039,Z958,Z958⟩,(R (R Z1610 u64 64) u160 160),Z2329⟩,⟨⟨Z486,Z3425,Z486,Z486⟩,⟨Z1110,Z4124,Z1110,Z1110⟩,Z1760,Z2541⟩,⟨⟨Z633,Z3896,Z633,Z633⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1935 70),Z2680⟩,⟨⟨Z789,Z3966,Z789,Z789⟩,(R u62 Z1485 62),(R u42 Z2135 42),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2892,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z870 u26 26),Z3988,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1538,(R u42 Z2226 42)⟩,⟨⟨(R u71 Z309 71),Z3299,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z995,(R Z4062 u26 26),Z995,Z995⟩,Z1633,(R (R Z2381 u106 106) u126 126)⟩,⟨⟨Z528,Z3522,Z528,Z528⟩,⟨Z1158,Z4147,Z1158,Z1158⟩,Z1817,Z2606⟩,⟨⟨(R u70 Z677 70),Z3916,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1393,(R u111 (R u71 Z1993 71) 111),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z88,(R u57 Z2923 57),Z88,Z88⟩,⟨Z903,(R Z4006 u53 53),Z903,Z903⟩,Z1561,Z2242⟩,⟨⟨(R u1 Z370 1),Z3323,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z4081,Z1043,Z1043⟩,(R u65 Z1673 65),(R u111 Z2427 111)⟩,⟨⟨Z560,Z3611,Z560,Z560⟩,Z1196,Z1847,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z726 71),Z3934,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1414,Z2034,Z2783⟩⟩,⟨⟨⟨Z189,Z3096,Z189,Z189⟩,⟨Z937,Z4025,Z937,Z937⟩,Z1581,(R Z2275 u106 106)⟩,⟨⟨Z450,Z3384,Z450,Z450⟩,⟨(R u6 Z1077 6),Z4099,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,(R u111 Z2469 111)⟩,⟨⟨Z609,Z3756,Z609,Z609⟩,(R u122 Z1310 122),Z1895,Z2662⟩,⟨⟨Z766,Z3952,Z766,Z766⟩,(R Z1453 u157 157),(R u57 (R u42 Z2070 42) 57),Z2824⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R u62 (R Z3183 u58 58) 62) u190 190),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z973 u148 148),(R Z4043 u53 53),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1614,Z2333⟩,⟨⟨Z496,Z3445,Z496,Z496⟩,⟨(R u7 Z1120 7),Z4128,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1773,Z2551⟩,⟨⟨(R u6 Z642 6),Z3900,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1356,(R u70 Z1944 70),Z2684⟩,⟨⟨(R u1 Z800 1),(R Z3970 u53 53),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u62 Z1497 62),(R (R (R u42 Z2142 42) u58 58) u170 170),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2898,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3992,Z876,Z876⟩,Z1543,Z2230⟩,⟨⟨(R u71 Z313 71),Z3309,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z4067,Z1000,Z1000⟩,Z1637,(R u111 Z2412 111)⟩,⟨⟨Z534,Z3547,Z534,Z534⟩,⟨Z1172,Z4152,Z1172,Z1172⟩,(R Z1825 u164 164),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z688 7),Z3922,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1402,(R u71 Z2000 71),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z4010,Z913,Z913⟩,Z1565,Z2256⟩,⟨⟨(R u1 Z382 1),Z3351,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1053 u69 69),(R Z4085 u53 53),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u42 Z1695 42),(R u111 Z2434 111)⟩,⟨⟨Z575,Z3635,Z575,Z575⟩,Z1204,Z1851,Z2650⟩,⟨⟨(R u111 (R u71 Z732 71) 111),Z3940,(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,Z1420,Z2040,Z2792⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u62 (R u57 Z3112 57) 62),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,Z4029,Z947,Z947⟩,Z1587,(R (R Z2299 u47 47) u173 173)⟩,⟨⟨(R Z472 u106 106),Z3390,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u70 Z1093 70),Z4105,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1745 u106 106),Z2476⟩,⟨⟨Z616,Z3820,Z616,Z616⟩,(R Z1316 u89 89),Z1905,Z2666⟩,⟨⟨Z772,Z3956,Z772,Z772⟩,Z1468,(R u57 Z2078 57),Z2833⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z978,(R Z4048 u26 26),Z978,Z978⟩,Z1618,(R u62 Z2337 62)⟩,⟨⟨Z506,Z3472,Z506,Z506⟩,⟨(R u7 Z1130 7),Z4133,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1778,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),Z3904,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1950 70),Z2690⟩,⟨⟨(R u1 Z808 1),Z3974,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1510,(R (R (R Z2191 u47 47) u59 59) u171 171),Z2855⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2903,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,Z3998,Z886,Z886⟩,Z1547,(R u42 Z2234 42)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3313 u126 126),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1004,Z4071,Z1004,Z1004⟩,(R u1 Z1644 1),(R u111 Z2416 111)⟩,⟨⟨(R Z551 u140 140),Z3559,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1181,Z4157,Z1181,Z1181⟩,Z1830,Z2627⟩,⟨⟨(R u7 Z700 7),Z3926,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1406,Z2011,Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u122 (R u121 Z2976 121) 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,(R Z4016 u26 26),Z924,Z924⟩,Z1570,Z2266⟩,⟨⟨(R u65 Z405 65),Z3359,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4090,Z1057,Z1057⟩,(R u42 Z1704 42),(R (R (R Z2458 u47 47) u64 64) u176 176)⟩,⟨⟨Z579,Z3645,Z579,Z579⟩,Z1213,(R (R Z1876 u5 5) u53 53),Z2654⟩,⟨⟨Z749,Z3944,Z749,Z749⟩,Z1426,Z2048,(R Z2805 u126 126)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u62 Z3166 62),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z4034,Z951,Z951⟩,Z1598,(R u111 Z2304 111)⟩,⟨⟨Z478,Z3417,Z478,Z478⟩,⟨(R u70 Z1100 70),Z4109,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1751,(R u57 Z2496 57)⟩,⟨⟨Z625,Z3854,Z625,Z625⟩,Z1336,(R u6 Z1921 6),Z2676⟩,⟨⟨Z781,Z3962,Z781,Z781⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2122 42),Z2837⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u111 Z3245 111),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z982,(R Z4053 u26 26),Z982,Z982⟩,Z1623,(R u42 Z2342 42)⟩,⟨⟨Z513,Z3491,Z513,Z513⟩,⟨(R u71 Z1144 71),Z4137,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,(R u122 Z2578 122)⟩,⟨⟨(R u70 Z661 70),(R Z3908 u26 26),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,(R u7 Z1962 7),Z2694⟩,⟨⟨(R u65 Z830 65),Z3980,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1519,(R u111 Z2201 111),Z2859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
