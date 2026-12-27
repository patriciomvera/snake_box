import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3473717) (lf 548899) (lf 548899)) (lf 132504104607913) (lf 129207314800843) (lf 109411845445267746617638954)) (node (node (lf 981886983952629915) (lf 3473761) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584834534455804051498) (lf 696403) (lf 69826438324327)) (node (node (lf 125906229436579) (lf 102265856147496) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405487) (lf 16980386005) (lf 3080313)) (node (node (lf 837765199746654370) (lf 123158724870216) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747322053) (lf 130307766132933) (lf 3162371))) (node (node (node (lf 1679533) (lf 3440961) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 14027432133) (lf 62129722712141)) (node (node (lf 1548445) (lf 3539303) (lf 1548445) (lf 1548445)) (lf 855786745484361882) (lf 1531270608053633044) (lf 140203907735759)) (node (node (lf 96218610196643) (lf 109963242962996) (lf 96218610196643) (lf 96218610196643)) (lf 35738222010401) (lf 6510338127) (lf 25502392380)) (node (node (lf 11879686309) (lf 139652204838996) (lf 11879686309) (lf 11879686309)) (lf 6912860231) (lf 13208364209366475784230) (lf 3211529))) (node (node (node (lf 5704491029) (lf 3424585) (lf 5704491029) (lf 5704491029)) (lf 846777897163571364) (lf 7449862223) (lf 132507057873125)) (node (node (lf 1335331) (lf 3506545) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 136904298930389) (lf 62129856946257)) (node (node (lf 92919941079177) (lf 1835104) (lf 92919941079177) (lf 92919941079177)) (lf 4765294659) (lf 1843297) (lf 17114718431)) (node (node (lf 7449468967) (lf 126459138850916) (lf 7449468967) (lf 7449468967)) (lf 1477224663142137864) (lf 136904835916005) (lf 3424537))) (node (node (node (lf 1269787) (lf 3473749) (lf 1269787) (lf 1269787)) (lf 106115288703145) (lf 53331750395977) (lf 9298240007368016167116)) (node (node (lf 29139809902627) (lf 3375485) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472885) (lf 14698504347) (lf 16175145137)) (node (node (lf 1400875) (lf 131953878499386) (lf 1400875) (lf 1400875)) (lf 55530236715075) (lf 6778806339) (lf 16980582641)) (node (node (lf 62126769446959) (lf 138554572243056) (lf 62126769446959) (lf 62126769446959)) (lf 8560262142083443753096) (lf 136905372803241) (lf 3457321)))) (node (node (node (node (lf 1597603) (lf 3391803) (lf 1597603) (lf 1597603)) (lf 1080969475564880040) (lf 1053962173398221003) (lf 131407546245323)) (node (node (lf 1946378261) (lf 3342691) (lf 1946378261) (lf 1946378261)) (lf 105016045559987) (lf 680003) (lf 69826438324271)) (node (node (lf 125906229502117) (lf 119858042454056) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117023) (lf 16980287693) (lf 25233924152)) (node (node (lf 3288703019) (lf 131954818023496) (lf 3288703019) (lf 3288703019)) (lf 954875284611965122) (lf 129757943210180) (lf 3227907))) (node (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (lf 29140480991253) (lf 15906480325) (lf 59930565189677)) (node (node (lf 14966579355) (lf 3457387) (lf 14966579355) (lf 14966579355)) (lf 35738222026781) (lf 117112149942421) (lf 131407411994799)) (node (node (lf 95668787273890) (lf 125356405981236) (lf 95668787273890) (lf 95668787273890)) (lf 11806208975238511067168) (lf 8523604059) (lf 2072813)) (node (node (lf 15906218149) (lf 128657491050586) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 135805324288167) (lf 3244301))) (node (node (node (lf 99516339626131) (lf 3162443) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163456660) (lf 16040730831) (lf 139104127639781)) (node (node (lf 2886000675) (lf 3473779) (lf 2886000675) (lf 2886000675)) (lf 95509714816837451367415836) (lf 136354476007636) (lf 1657386792661942320)) (node (node (lf 101716168335497) (lf 1966192) (lf 101716168335497) (lf 101716168335497)) (lf 5033746499) (lf 1585320401457250336) (lf 140203773386943)) (node (node (lf 12819243183) (lf 138553766936676) (lf 12819243183) (lf 12819243183)) (lf 110514274869385) (lf 132506789404873) (lf 3195163))) (node (node (node (lf 87421711769747) (lf 3408215) (lf 87421711769747) (lf 87421711769747)) (lf 105565532881064) (lf 12396644407632502292552) (lf 9298226494919463764140)) (node (node (lf 29140078370853) (lf 3473789) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 120410684874907) (lf 811059)) (node (node (lf 58827831861283) (lf 109964048269376) (lf 58827831861283) (lf 58827831861283)) (lf 46734412161093) (lf 6913024035) (lf 16980517057)) (node (node (lf 62126769446953) (lf 139654889193596) (lf 62126769446953) (lf 62126769446953)) (lf 58829979639883) (lf 9150666052579048063144) (lf 3244331)))) (node (node (node (node (lf 145140367032329) (lf 3277117) (lf 145140367032329) (lf 145140367032329)) (lf 3959840803) (lf 7315497035) (lf 130857723322570)) (node (node (lf 4093878293) (lf 3457381) (lf 4093878293) (lf 4093878293)) (lf 105015911276715) (lf 14295916691) (lf 110621361578709332567638062)) (node (node (lf 1026919682631049378) (lf 128654135607336) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1144019871287689390) (lf 1135030266031145116) (lf 136905775456441)) (node (node (lf 7315267629) (lf 119860995244116) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 1062977070777794724) (lf 3350935))) (node (node (node (lf 10403094675) (lf 3227973) (lf 10403094675) (lf 10403094675)) (lf 11363446580124630417428) (lf 5436465223) (lf 62129722662989)) (node (node (lf 4362346525) (lf 3162479) (lf 4362346525) (lf 4362346525)) (lf 68723570860085) (lf 14295802005) (lf 140203773452463)) (node (node (lf 1384489) (lf 136351522422836) (lf 1384489) (lf 1384489)) (lf 12953575609) (lf 140202833862875) (lf 210015244632158)) (node (node (lf 3288719403) (lf 139652607492186) (lf 3288719403) (lf 3288719403)) (lf 126457663258823) (lf 131407143297191) (lf 3162383))) (node (node (node (lf 116558702747794) (lf 3293515) (lf 116558702747794) (lf 116558702747794)) (lf 66524816023605) (lf 14966972615) (lf 139104127639725)) (node (node (lf 11208532131) (lf 3408249) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 1558297154224275530) (lf 16175194345)) (node (node (lf 128105521160357) (lf 105565599039546) (lf 128105521160357) (lf 128105521160357)) (lf 13356277955) (lf 15101321433) (lf 17114833121)) (node (node (lf 16040452267) (lf 136354877866086) (lf 16040452267) (lf 16040452267)) (lf 119310502125705) (lf 128108608430249) (lf 3195173))) (node (node (node (lf 120407060603027) (lf 3359067) (lf 120407060603027) (lf 120407060603027)) (lf 136352328261800) (lf 132506252353743) (lf 69826572574827)) (node (node (lf 10773132750418941878306) (lf 3383707) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 9298023808193998979228) (lf 16980386011) (lf 2023603)) (node (node (lf 129204361732267) (lf 125357211287616) (lf 129204361732267) (lf 129204361732267)) (lf 11953868503918762827842) (lf 1876069) (lf 16711950529)) (node (lf 97318524526761) (lf 12175328519692063703115) (lf 9150666052578913616040) (lf 3244337)))) (node (node (node (node (lf 630829) (lf 3309887) (lf 630829) (lf 630829)) (lf 12148170899) (lf 14027432139) (lf 130857655943338)) (node (node (lf 1286299) (lf 3408231) (lf 1286299) (lf 1286299)) (lf 855787295844221098) (lf 1744981) (lf 132507192090799)) (node (node (lf 56628003282983) (lf 139649252048936) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 1826911) (lf 1121531562716496056)) (node (node (lf 11879686315) (lf 128657088397396) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 1612349146651181126) (lf 3514795))) (node (node (node (lf 14161240211) (lf 3227975) (lf 14161240211) (lf 14161240211)) (lf 103915996995733) (lf 6375989323) (lf 68726792429645)) (node (node (lf 106113677910173) (lf 3408241) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977629) (lf 680007) (lf 9372026984762365821102)) (node (node (lf 10920724715757726105608) (lf 1572928) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12953526449) (lf 1144037465621479630) (lf 1720444884026638398)) (node (node (lf 3154468903) (lf 131956428636256) (lf 3154468903) (lf 3154468903)) (lf 44535120437257) (lf 1071984270166769830) (lf 3293455))) (node (node (node (lf 270345) (lf 3342673) (lf 270345) (lf 270345)) (lf 4362543145) (lf 1712209) (lf 139104396091597)) (node (node (lf 12013854883) (lf 3506553) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 14967070923) (lf 16175177961)) (node (node (lf 8560081976655523119240) (lf 123157785346106) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14161600707) (lf 1843361) (lf 17114800321)) (node (node (lf 8781505959783715651750) (lf 136355146301546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7969930299079227113608) (lf 136904835899593) (lf 3227943))) (node (node (node (lf 120409073901723) (lf 3318163) (lf 120409073901723) (lf 120409073901723)) (lf 34638710399003) (lf 1008921229322191048) (lf 62129856897103)) (node (node (lf 99517145063587) (lf 3506559) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956079) (lf 14698586269) (lf 16712130791)) (node (node (lf 102816082649251) (lf 136352327729216) (lf 102816082649251) (lf 102816082649251)) (lf 125907571876035) (lf 1603340847750594596) (lf 1144052860462039232)) (node (lf 132503030849705) (lf 129206375243971) (lf 61030211084331) (lf 3277107))))) (node (node (node (node (node (lf 17314627618) (lf 3506485) (lf 17314627618) (lf 17314627618)) (lf 864788446912544936) (lf 129207314768067) (lf 13355938164705535279146)) (node (node (lf 981886983818403986) (lf 3490145) (lf 981886983818403986) (lf 981886983818403986)) (lf 11584834534455804051482) (lf 6107603027) (lf 61030076833871)) (node (node (lf 99517413531813) (lf 105564391079976) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 15101239453) (lf 25233924152)) (node (node (lf 1053937981860438178) (lf 125357748158536) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 130307766132901) (lf 3187075))) (node (node (node (lf 13691617436) (lf 3473729) (lf 13691617436) (lf 13691617436)) (lf 31339638579237) (lf 1712333) (lf 62129722712109)) (node (node (lf 10805829787) (lf 3359083) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 186922681532436) (lf 140203907735727)) (node (node (lf 127004935774371) (lf 116560312827956) (lf 127004935774371) (lf 127004935774371)) (lf 35738221944865) (lf 8523620447) (lf 208915598770236)) (node (node (lf 12685025453) (lf 123159932829786) (lf 12685025453) (lf 12685025453)) (lf 12027736546106405347394) (lf 135805726957799) (lf 3227913))) (node (node (node (lf 5704687637) (lf 3457353) (lf 5704687637) (lf 5704687637)) (lf 846777897163571348) (lf 14027448523) (lf 139104396091627)) (node (node (lf 2617548835) (lf 3359091) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 136903762026697) (lf 62129722499121)) (node (node (lf 128104447402149) (lf 1867876) (lf 128104447402149) (lf 128104447402149)) (lf 5033730115) (lf 53332689952801) (lf 17114718399)) (node (node (lf 7449600047) (lf 128658162139236) (lf 7449600047) (lf 7449600047)) (lf 114912455614661) (lf 128108608659657) (lf 3490073))) (node (node (node (lf 50031738724379) (lf 3490133) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 62127843418185) (lf 9298240007368016167084)) (node (node (lf 55528088969251) (lf 3391869) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472877) (lf 122610245066955) (lf 132506789224625)) (node (node (lf 32438613270563) (lf 136351925076026) (lf 32438613270563) (lf 32438613270563)) (lf 46734412128323) (lf 6778806307) (lf 16980582625)) (node (node (lf 35737416605737) (lf 139654083887216) (lf 35737416605737) (lf 35737416605737)) (lf 1663051) (lf 132506789159081) (lf 3522857)))) (node (node (node (node (lf 13020446866) (lf 3440955) (lf 13020446866) (lf 13020446866)) (lf 1466419) (lf 1679437) (lf 131407546245291)) (node (node (lf 4093878299) (lf 3375461) (lf 4093878299) (lf 4093878299)) (lf 105016045559979) (lf 6107586627) (lf 69826438291535)) (node (node (lf 810742502202319010) (lf 123156577386536) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200551866543) (lf 16980287645) (lf 25233924152)) (node (node (lf 3020251173) (lf 136352864600136) (lf 3020251173) (lf 3020251173)) (lf 1026932878649893058) (lf 129757943210148) (lf 3260675))) (node (node (node (lf 1695903) (lf 3391811) (lf 1695903) (lf 1695903)) (lf 33538661720085) (lf 1941709) (lf 68726792478797)) (node (node (lf 14966841503) (lf 3178861) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 14564368581) (lf 140203773485263)) (node (node (lf 126455112851618) (lf 126455917625396) (lf 126455112851618) (lf 126455112851618)) (lf 11806208974138999439392) (lf 69825364451407) (lf 2072765)) (node (node (lf 15906349229) (lf 131956025983066) (lf 15906349229) (lf 15906349229)) (lf 127007486173379) (lf 128108608413863) (lf 3260685))) (node (node (node (lf 117110136283283) (lf 3195211) (lf 117110136283283) (lf 117110136283283)) (lf 1515577) (lf 13893198023) (lf 130307900350669)) (node (node (lf 3422871587) (lf 3506547) (lf 3422871587) (lf 3422871587)) (lf 106115557187765) (lf 136354476007624) (lf 1657386792527724592)) (node (node (lf 128105521160359) (lf 2031736) (lf 128105521160359) (lf 128105521160359)) (lf 6644359235) (lf 1585320401457250336) (lf 1148553160883421374)) (node (node (lf 16040468655) (lf 139653278580836) (lf 16040468655) (lf 16040468655)) (lf 119311039013063) (lf 132506789404841) (lf 3244315))) (node (node (node (lf 102815008792731) (lf 3424599) (lf 102815008792731) (lf 102815008792731)) (lf 1116998273120764072) (lf 12396716465226540220488) (lf 9298240007367613317292)) (node (node (lf 55528357437477) (lf 3506557) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697964) (lf 999919527894007962) (lf 679987)) (node (node (lf 10994520702001000833058) (lf 116561118134336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505183301) (lf 7181459523) (lf 16980385985)) (node (lf 11215908654132681343016) (lf 58829979607107) (lf 8855486620552901755048) (lf 3309867)))) (node (node (node (node (lf 1376393) (lf 3162431) (lf 1376393) (lf 1376393)) (lf 1378133375302656034) (lf 5436448837) (lf 130857723322538)) (node (node (lf 10805813403) (lf 3506533) (lf 10805813403) (lf 10805813403)) (lf 105015911276699) (lf 14698569923) (lf 132507192090855)) (node (node (lf 1026919682631073957) (lf 131952670539816) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019871287689374) (lf 1135030266031079580) (lf 16712016089)) (node (node (lf 4094009381) (lf 123159530176596) (lf 4094009381) (lf 4094009381)) (lf 4899528771) (lf 1892455) (lf 3416479))) (node (node (node (lf 12013707411) (lf 3342661) (lf 12013707411) (lf 12013707411)) (lf 11363464596172608667668) (lf 6376005711) (lf 62129722662957)) (node (node (lf 6509830173) (lf 3285391) (lf 6509830173) (lf 6509830173)) (lf 68723570860077) (lf 972894631594852500) (lf 9372026984762366017742)) (node (node (lf 26940786663461) (lf 138550545711156) (lf 26940786663461) (lf 26940786663461)) (lf 12953575601) (lf 123710025195679) (lf 210015244632126)) (node (node (lf 3288719399) (lf 125359358771296) (lf 3288719399) (lf 3288719399)) (lf 126457663250626) (lf 135805189808295) (lf 3211535))) (node (node (node (lf 116560313417877) (lf 3342667) (lf 116560313417877) (lf 116560313417877)) (lf 3825639465) (lf 16040714439) (lf 139104396091621)) (node (node (lf 11476967587) (lf 3424633) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 1558297154224275482) (lf 132507192074417)) (node (node (lf 128105521225897) (lf 109963645616186) (lf 128105521225897) (lf 128105521225897)) (lf 13624713411) (lf 1843417) (lf 17114833089)) (node (node (lf 12819226791) (lf 138553901154406) (lf 12819226791) (lf 12819226791)) (lf 128107132035269) (lf 136905372803301) (lf 3227941))) (node (node (node (lf 120409073885339) (lf 3391835) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 123709085556937) (lf 62129856929871)) (node (node (lf 10773348923201055662114) (lf 3408255) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1564735) (lf 15101288605) (lf 1728691)) (node (node (lf 102815948431523) (lf 126456722931776) (lf 102815948431523) (lf 102815948431523)) (lf 11953940561512800755778) (lf 59930162520133) (lf 16175079617)) (node (lf 106114751783085) (lf 113813212455107) (lf 1925227) (lf 3309873)))) (node (node (node (node (lf 147339658756124) (lf 3350935) (lf 147339658756124) (lf 147339658756124)) (lf 12550824099) (lf 13758980293) (lf 1941613)) (node (node (lf 1319069) (lf 3424615) (lf 1319069) (lf 1319069)) (lf 855787295844221082) (lf 46734814781461) (lf 140203907735783)) (node (node (lf 56628003266595) (lf 1474612) (lf 56628003266595) (lf 56628003266595)) (lf 35738356260921) (lf 6510338139) (lf 2072701)) (node (node (lf 11611234469) (lf 131955623329876) (lf 11611234469) (lf 11611234469)) (lf 6912811079) (lf 1612349146651181094) (lf 3547567))) (node (node (node (lf 945853788618653843) (lf 3342663) (lf 945853788618653843) (lf 945853788618653843)) (lf 99517816152213) (lf 7449731147) (lf 68726792429613)) (node (node (lf 123708011454623) (lf 3441009) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 778311) (lf 9372026984762097385646)) (node (node (lf 10920724719606218145800) (lf 1638472) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12953526433) (lf 1008928926708908190) (lf 17114783983)) (node (node (lf 4228243499) (lf 136354475212896) (lf 4228243499) (lf 4228243499)) (lf 1477224663142154308) (lf 1108013067185733798) (lf 3326223))) (node (node (node (lf 2214764553) (lf 3375445) (lf 2214764553) (lf 2214764553)) (lf 66524816023593) (lf 53331750412365) (lf 139104396091565)) (node (node (lf 12013887651) (lf 3539321) (lf 12013887651) (lf 12013887651)) (lf 139100906021021) (lf 14967070875) (lf 16175177937)) (node (node (lf 8560118005452542083208) (lf 125356808634426) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 945866985711370435) (lf 15101206689) (lf 17114734817)) (node (node (lf 1450033) (lf 138554169589866) (lf 1450033) (lf 1450033)) (lf 8560226109437932765320) (lf 136904835899561) (lf 3309863))) (node (node (node (lf 120409073868947) (lf 3375457) (lf 120409073868947) (lf 120409073868947)) (lf 33539064487963) (lf 1080987069898670284) (lf 62129856897071)) (node (node (lf 125905424130211) (lf 3539327) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705583) (lf 16980336845) (lf 17114783975)) (node (node (lf 129204361715875) (lf 138551351017536) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 1603336999258325028) (lf 1144052859925168320)) (node (lf 106114751766697) (lf 129207314784459) (lf 59930565173323) (lf 3375413))))) (node (node (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (lf 1080961229026328744) (lf 981897982156300482) (lf 13355929156955920744490)) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 5704933443) (lf 61030076833839)) (node (node (lf 125905692598437) (lf 109962437656616) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117051) (lf 16980385997) (lf 25233924152)) (node (node (lf 1053944579064422562) (lf 126457259802696) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377215173) (lf 128108474179749) (lf 3195139))) (node (node (node (lf 647215) (lf 3506497) (lf 647215) (lf 647215)) (lf 33538661834789) (lf 15906513101) (lf 68726792478821)) (node (node (lf 14966595743) (lf 3391851) (lf 14966595743) (lf 14966595743)) (lf 35738222026805) (lf 14295916741) (lf 140203773485287)) (node (node (lf 127005338443943) (lf 119858847760436) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568176) (lf 69825498701903) (lf 208915598770236)) (node (node (lf 15906250925) (lf 125358956118106) (lf 15906250925) (lf 15906250925)) (lf 113812943986883) (lf 131407277777095) (lf 3178765))) (node (node (node (lf 46732801187861) (lf 3490121) (lf 46732801187861) (lf 46732801187861)) (lf 828761849185206420) (lf 14027448519) (lf 132507057873101)) (node (node (lf 2885984291) (lf 3391859) (lf 2885984291) (lf 2885984291)) (lf 95507501207548606221221916) (lf 136904298930377) (lf 1657386792662171728)) (node (node (lf 101716705222823) (lf 1884262) (lf 101716705222823) (lf 101716705222823)) (lf 5570601027) (lf 193520556818512) (lf 17114587327)) (node (node (lf 11879702699) (lf 131956697071716) (lf 11879702699) (lf 11879702699)) (lf 119310502125765) (lf 128108608659625) (lf 3522841))) (node (node (node (lf 155035032059931) (lf 3539285) (lf 155035032059931) (lf 155035032059931)) (lf 136901614280873) (lf 62128917192781) (lf 8855504637150434525356)) (node (node (lf 29140078338083) (lf 3416479) (lf 29140078338083) (lf 29140078338083)) (lf 139101174472861) (lf 122610245066907) (lf 8892402629997261095088)) (node (node (lf 58827831877675) (lf 138550948364346) (lf 58827831877675) (lf 58827831877675)) (lf 55530505150531) (lf 7181492323) (lf 16980582593)) (node (node (lf 62125695672361) (lf 138555109113976) (lf 62125695672361) (lf 62125695672361)) (lf 50032947060803) (lf 136904835670185) (lf 3162411)))) (node (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (lf 3959857203) (lf 5436448843) (lf 130307900137643)) (node (node (lf 2214830101) (lf 3391845) (lf 2214830101) (lf 2214830101)) (lf 105016045559963) (lf 14698586323) (lf 69826438291503)) (node (node (lf 1026915284316102818) (lf 125355600674856) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200551866527) (lf 1135030266031145164) (lf 16712130793)) (node (node (lf 3288703013) (lf 138551887888456) (lf 3288703013) (lf 3288703013)) (lf 1026937276964839618) (lf 127558718357668) (lf 3293443))) (node (node (node (lf 1695919) (lf 3178821) (lf 1695919) (lf 1695919)) (lf 11363464596172608782372) (lf 1695823) (lf 68726792478765)) (node (node (lf 999903581619609754) (lf 3195245) (lf 999903581619609754) (lf 999903581619609754)) (lf 33539064504365) (lf 14564368533) (lf 140203773485231)) (node (node (lf 126455515512999) (lf 128654940913716) (lf 126455515512999) (lf 126455515512999)) (lf 106115691421881) (lf 8523604047) (lf 2089087)) (node (node (lf 8707709976289488486564) (lf 136354072559706) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113263121064130) (lf 135805726941383) (lf 3293453))) (node (node (node (lf 117110136348821) (lf 3244363) (lf 117110136348821) (lf 117110136348821)) (lf 35737953542185) (lf 14966972619) (lf 130307900350637)) (node (node (lf 6644097059) (lf 3252619) (lf 6644097059) (lf 6644097059)) (lf 106115557187757) (lf 1794139) (lf 16175194349)) (node (node (lf 128104984289445) (lf 2064508) (lf 128104984289445) (lf 128104984289445)) (lf 6644392003) (lf 193520556703776) (lf 17114833145)) (node (node (lf 11745452199) (lf 128658296356966) (lf 11745452199) (lf 11745452199)) (lf 114912455614601) (lf 136904835915977) (lf 3277083))) (node (node (node (lf 120407194837147) (lf 3473751) (lf 120407194837147) (lf 120407194837147)) (lf 136352328261812) (lf 12396716473473078771788) (lf 1957999)) (node (node (lf 55528894308389) (lf 3539325) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 15101288661) (lf 203416228479026)) (node (node (lf 10994736874783114616866) (lf 119859653066816) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042054213) (lf 7181459491) (lf 16712081633)) (node (lf 11216124826914795126824) (lf 12175256455500821782594) (lf 9150634525732254580904) (lf 3178801)))) (node (node (node (node (lf 1638537) (lf 3211583) (lf 1638537) (lf 1638537)) (lf 12550840499) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 10537361557) (lf 3539301) (lf 10537361557) (lf 10537361557)) (lf 105015911211163) (lf 14698569875) (lf 140203907735787)) (node (node (lf 1368103) (lf 136350717116456) (lf 1368103) (lf 1368103)) (lf 1144019871287591070) (lf 1135026967093543068) (lf 16712016057)) (node (node (lf 7315234853) (lf 125358553464916) (lf 7315234853) (lf 7315234853)) (lf 56629748359235) (lf 61029808365639) (lf 3449251))) (node (node (node (lf 14161191059) (lf 3162439) (lf 14161191059) (lf 14161191059)) (lf 101716973740197) (lf 7449747535) (lf 68727060930637)) (node (node (lf 53330676293661) (lf 3309935) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860061) (lf 6376022087) (lf 9372026984762366017710)) (node (node (lf 31339370061863) (lf 139650057355316) (lf 31339370061863) (lf 31339370061863)) (lf 12953559225) (lf 140202699612367) (lf 210015244501054)) (node (node (lf 4228259887) (lf 126458870415456) (lf 4228259887) (lf 4228259887)) (lf 1646665) (lf 1108016365787996358) (lf 3244303))) (node (node (node (lf 270357) (lf 3178833) (lf 270357) (lf 270357)) (lf 66524279119913) (lf 16040845519) (lf 132507057823949)) (node (node (lf 12013838499) (lf 3449251) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 1558295504352788506) (lf 16175194321)) (node (node (lf 6789194545579406164104) (lf 116560715481146) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161584323) (lf 1843409) (lf 17114800369)) (node (node (lf 16040452263) (lf 139653412798566) (lf 16040452263) (lf 16040452263)) (lf 128106595131529) (lf 132506789388489) (lf 3162407))) (node (node (node (lf 102815008776339) (lf 3440987) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399027) (lf 132505178579145) (lf 62129856929839)) (node (node (lf 10773348927599370608674) (lf 3441023) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 35738356244527) (lf 14698586317) (lf 16510501042)) (node (node (lf 129204227498147) (lf 128655746220096) (lf 129204227498147) (lf 129204227498147)) (lf 11953940565911115702338) (lf 59930162274341) (lf 1144052860462170336)) (node (lf 132503030849709) (lf 120410416455883) (lf 61030211084387) (lf 3195187)))) (node (node (node (node (lf 1417373) (lf 3375425) (lf 1417373) (lf 1417373)) (lf 12550824083) (lf 1679563) (lf 62129722712165)) (node (node (lf 12684861589) (lf 3457383) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 186922681647172) (lf 132507192058063)) (node (node (lf 1324083581899038754) (lf 102266661453876) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 35738356260897) (lf 53332690034767) (lf 25502392428)) (node (node (lf 12684992683) (lf 136353669906516) (lf 12684992683) (lf 12684992683)) (lf 5302181955) (lf 1612345298024710182) (lf 3383707))) (node (node (node (lf 1220629) (lf 3375433) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 6375989319) (lf 110016382146554406048989228)) (node (node (lf 123156108132508) (lf 3457393) (lf 123156108132508) (lf 123156108132508)) (lf 68723839311917) (lf 188022797254726) (lf 9372022478413690945710)) (node (node (lf 10920724719606218129416) (lf 1736788) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 7121298999747529801888) (lf 1144037465621479582) (lf 17114783967)) (node (node (lf 7449468971) (lf 138553498501216) (lf 7449468971) (lf 7449468971)) (lf 1477220814650114056) (lf 1108016365720617126) (lf 3227925))) (node (node (node (lf 3825475605) (lf 3391829) (lf 3825475605) (lf 3825475605)) (lf 8120705081) (lf 53331750412361) (lf 139104127590605)) (node (node (lf 801734203301724323) (lf 3187075) (lf 801734203301724323) (lf 801734203301724323)) (lf 106115557138605) (lf 14698569931) (lf 16175177905)) (node (node (lf 8560118009301034123400) (lf 126456320278586) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 6913040483) (lf 17114734785)) (node (node (lf 35737416622121) (lf 139653681234026) (lf 35737416622121) (lf 35737416622121)) (lf 8560262138234951729288) (lf 128108474212521) (lf 3408169))) (node (node (node (lf 837756402579759250) (lf 3408225) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576115755) (lf 1080987069898653896) (lf 69826572574799)) (node (node (lf 99517413499043) (lf 98967321215016) (lf 99517413499043) (lf 99517413499043)) (lf 1432179870104240174) (lf 16980336797) (lf 139654621749478)) (node (node (lf 129205167055019) (lf 139650862661696) (lf 129205167055019) (lf 129205167055019)) (lf 125907840311491) (lf 13134568224772871192612) (lf 1144050660901912768)) (node (lf 132503030833321) (lf 120410416439491) (lf 13355938164705535475786) (lf 3391797))))) (node (node (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (lf 1080969475564880044) (lf 1053955576194228418) (lf 13355938164155175485482)) (node (node (lf 2214830107) (lf 3539297) (lf 2214830107) (lf 2214830107)) (lf 11584834533905444192282) (lf 745555) (lf 69826438324303)) (node (node (lf 125906229469349) (lf 116559507521576) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117039) (lf 16980385949) (lf 25233924152)) (node (node (lf 1417261) (lf 128656283091016) (lf 1417261) (lf 1417261)) (lf 125908377247941) (lf 130307497435301) (lf 3219847))) (node (node (node (lf 18120032302) (lf 3522881) (lf 18120032302) (lf 18120032302)) (lf 33538661834773) (lf 1679557) (lf 59930565189709)) (node (node (lf 12819095707) (lf 3441003) (lf 12819095707) (lf 12819095707)) (lf 35738222026797) (lf 14295916693) (lf 131407411994831)) (node (node (lf 127005338427555) (lf 123157382692916) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238779568160) (lf 6376087631) (lf 208915598770236)) (node (node (lf 12684992677) (lf 126458467762266) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 131407277777063) (lf 3195149))) (node (node (node (lf 1243039680132513813) (lf 3539273) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 846776247694688404) (lf 14966989007) (lf 132507057873069)) (node (node (lf 6644080675) (lf 3424627) (lf 6644080675) (lf 6644080675)) (lf 95509714830349899919622172) (lf 123159866671304) (lf 1657386792662171696)) (node (node (lf 97318121824393) (lf 1917034) (lf 97318121824393) (lf 97318121824393)) (lf 6644342851) (lf 193520556818464) (lf 140204310388927)) (node (node (lf 11879702695) (lf 136354743648356) (lf 11879702695) (lf 11879702695)) (lf 128106595147973) (lf 136905372803303) (lf 3162395))) (node (node (node (lf 155037179543579) (lf 3359063) (lf 155037179543579) (lf 155037179543579)) (lf 136902151184553) (lf 62128917192777) (lf 9298240007368015970476)) (node (node (lf 55528894275619) (lf 3441021) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 122610245001371) (lf 811091)) (node (node (lf 58827831894059) (lf 139650460008506) (lf 58827831894059) (lf 58827831894059)) (lf 55531042021443) (lf 6913024067) (lf 16980517089)) (node (node (lf 62126769446957) (lf 139654620758136) (lf 62126769446957) (lf 62126769446957)) (lf 58829979623499) (lf 9150666052579048063176) (lf 3195179)))) (node (node (node (node (lf 4899282953) (lf 3522875) (lf 4899282953) (lf 4899282953)) (lf 3557187619) (lf 5167996997) (lf 131407411765419)) (node (node (lf 4093911069) (lf 3424613) (lf 4093911069) (lf 4093911069)) (lf 103916399648923) (lf 14295916739) (lf 110620845065368920025317422)) (node (node (lf 1026919682362613922) (lf 126455112319016) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 864796144299262110) (lf 1008926177527169180) (lf 16712130745)) (node (node (lf 4094042157) (lf 139651399532616) (lf 4094042157) (lf 4094042157)) (lf 1026937276964864197) (lf 129757741613220) (lf 3326211))) (node (node (node (lf 13825851550) (lf 3195205) (lf 13825851550) (lf 13825851550)) (lf 11363464596172608782356) (lf 5436465227) (lf 68727060930661)) (node (node (lf 1318945) (lf 3342701) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 119311307415701) (lf 140203773452495)) (node (node (lf 126455515504802) (lf 131953475846196) (lf 126455515504802) (lf 126455515504802)) (lf 12953575613) (lf 123710025195727) (lf 69826438225983)) (node (node (lf 1433647) (lf 138553095848026) (lf 1433647) (lf 1433647)) (lf 126457260597442) (lf 135805726941351) (lf 3326221))) (node (node (node (lf 98966516703378) (lf 3260747) (lf 98966516703378) (lf 98966516703378)) (lf 4362543157) (lf 16040714443) (lf 139104127639757)) (node (node (lf 3422904355) (lf 3375481) (lf 3422904355) (lf 3422904355)) (lf 106115557187741) (lf 52232909905947) (lf 132507192107217)) (node (node (lf 101716168319113) (lf 2080894) (lf 101716168319113) (lf 101716168319113)) (lf 97322144410151951708749891) (lf 1843423) (lf 17114833137)) (node (node (lf 12819226795) (lf 131956831289446) (lf 12819226795) (lf 12819226795)) (lf 128107668906183) (lf 136904835915945) (lf 3178789))) (node (node (node (lf 102814874558611) (lf 3490135) (lf 102814874558611) (lf 102814874558611)) (lf 136351858458792) (lf 132505178595529) (lf 62129856929895)) (node (node (lf 55528894341157) (lf 3359103) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401632412) (lf 15101288653) (lf 2023635)) (node (node (lf 102816082665643) (lf 123158187999296) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 106993846205060452603936802) (lf 16712081601)) (node (lf 11216124835161333678124) (lf 12175328513094859710530) (lf 9150666052579047833768) (lf 3211569)))) (node (node (node (node (lf 368669) (lf 3277119) (lf 368669) (lf 368669)) (lf 12148170915) (lf 7315497029) (lf 129758144315562)) (node (node (lf 12684861595) (lf 3359079) (lf 12684861595) (lf 12684861595)) (lf 102816351084699) (lf 981901281160872082) (lf 132507192090831)) (node (node (lf 56627600613411) (lf 138549740404776) (lf 56627600613411) (lf 56627600613411)) (lf 1144019321196232862) (lf 1135030265628426396) (lf 16711884985)) (node (node (lf 7315365933) (lf 126458065109076) (lf 7315365933) (lf 7315365933)) (lf 5302198343) (lf 61029808136231) (lf 3482023))) (node (node (node (lf 12013756563) (lf 3211591) (lf 12013756563) (lf 12013756563)) (lf 101716973740181) (lf 5302214727) (lf 68727060930605)) (node (node (lf 6510092321) (lf 3375473) (lf 6510092321) (lf 6510092321)) (lf 35738221977645) (lf 778323) (lf 8855513644349823500462)) (node (node (lf 10920724719606218145828) (lf 1523770) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12953559217) (lf 140202699612319) (lf 1720444884026638398)) (node (node (lf 7449485359) (lf 128657893703776) (lf 7449485359) (lf 7449485359)) (lf 44535120453701) (lf 1108016365787996326) (lf 3260687))) (node (node (node (lf 172041) (lf 3211601) (lf 172041) (lf 172041)) (lf 8120639541) (lf 8781650092566125297862) (lf 132507057823917)) (node (node (lf 11476983971) (lf 3473785) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 14967070931) (lf 16175194289)) (node (node (lf 8560118009301034123428) (lf 119859250413626) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624729795) (lf 15101206689) (lf 17114800353)) (node (node (lf 16040583343) (lf 131957099724906) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443769540) (lf 132506789388457) (lf 3211559))) (node (node (node (lf 120407194820755) (lf 3490139) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399019) (lf 132506252353737) (lf 69826572574823)) (node (node (lf 95119098552483) (lf 3473791) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 16980336853) (lf 17114800375)) (node (node (lf 129205167038635) (lf 131954281152576) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853827) (lf 1603340847750594628) (lf 1144052860462170304)) (node (lf 106114751783081) (lf 129206509478091) (lf 61030211084363) (lf 3227955)))) (node (node (node (node (lf 1679517) (lf 3408193) (lf 1679517) (lf 1679517)) (lf 837768498751226002) (lf 15906480331) (lf 68727060930667)) (node (node (lf 1286293) (lf 3506535) (lf 1286293) (lf 1286293)) (lf 846779546229620890) (lf 186922681647124) (lf 132507192058031)) (node (node (lf 1324114368627269666) (lf 105565196386356) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 35738356228129) (lf 69825498701915) (lf 208915598770236)) (node (node (lf 15906218155) (lf 138552693194836) (lf 15906218155) (lf 15906218155)) (lf 6912794691) (lf 1612349146650951718) (lf 3178761))) (node (node (node (lf 3557007381) (lf 3408201) (lf 3557007381) (lf 3557007381)) (lf 103915996881045) (lf 7449731143) (lf 110016824881924623630434348)) (node (node (lf 123158188531868) (lf 3482023) (lf 123158188531868) (lf 123158188531868)) (lf 68723839311901) (lf 123709622493385) (lf 1974385)) (node (node (lf 97318121824421) (lf 1785946) (lf 97318121824421) (lf 97318121824421)) (lf 1597507) (lf 1144037465621381278) (lf 17114783935)) (node (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (lf 1477224663142154248) (lf 132506789404901) (lf 3277077))) (node (node (node (lf 1261038684136964104) (lf 3424597) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 8120639529) (lf 62128917192783) (lf 139104127590573)) (node (node (lf 1351717) (lf 3219847) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 14698569883) (lf 16175145169)) (node (node (lf 8560118009301034107016) (lf 128655343566906) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734143692867) (lf 7181475939) (lf 17114603713)) (node (node (lf 62125695688745) (lf 136355548954736) (lf 62125695688745) (lf 62125695688745)) (lf 8560262142083443769480) (lf 136905372803273) (lf 3424553))) (node (node (node (lf 981871590655615122) (lf 3440993) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576115739) (lf 1728595) (lf 69826572574767)) (node (node (lf 125905692565667) (lf 1376296) (lf 125905692565667) (lf 125905692565667)) (lf 1432213954964701230) (lf 15101239501) (lf 2039929)) (node (node (lf 129205167022243) (lf 116561655005256) (lf 129205167022243) (lf 129205167022243)) (lf 125908377182403) (lf 1603340847750348836) (lf 1135043461647171776)) (node (lf 132504104607917) (lf 129206509461699) (lf 13355938164705535475754) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d6e05b8b5a911b1c144688793111a15e25fac55f0af12fce20384ea904f120424f479b8f36209a5f8c6810b311e563ca888f0af12fbe3388bc2940b28144474bed88ce1b125f5c4670d952fa6340859a97cf097c3854be586d615da5f1c48914652f86312871e97bf12145154bdd8abe189c1b7857697b7157c5ecc61d0aed1e1e05b832a8f0b1e1c1b3878497af02d451eca3d004d2f560c9818d06552f4e5ab83ba94370e6c23386c5116e23c450d4bd18c0e17fc20883ec943b28743834bcf807e08ba582c04316092f361cd859c979712b41234bc9823a1f5c5e3c7870f092f16128820d054a08b25e1c5230e612f062e885b48f4b1e9400d4a07940e234a5dfc79510be2ef62408bbb8086127a5dcc36d0aed2ede12b870494631e0c0738a30976b2b9c2bb4bb3873612f25d8c6250e392ebe46c8799093d2eb615d8720943b28744674bab8c3e2ea638e8ba791c61e4c5d2c8d10e012e8e013868f0f7221e445a4ba182ca05a426984d100c60fac1f38a2a8e6f0bdc39b484991ba2122176c35308360e32175c2ed003a0baa32cc50b0cb10b962ae855f13a21a4c4ec42e385ca0b8a5cfc425084216225cec69f024e16da5cdc42707112e66213838c972f197c528c4fd14a12e56170824297270ea42da4b918b9216da5c7c2510e0d2e3653e8700971707ec0af4b8991ea2e1e5908700908722fc4214b858c3616225c1c51b0a8d2e0656e88d0957b2af42cc4b7f8f3a219c25e4b7d8e3a2dee56888e096f3239c38e4b778f3a23bc59b4b758a462cdc5b9cab9097921ae46a886a96e3299c25e4b6f91e2219a5b6c1e902792dae556888a96d3009c17e8b678f6e22cc40b4b65820e175c2c54b638aca2d861cd859896bf041c2eb86410b152ca62198b2896bb12c412347bb842a0b2c1204791804e1e443dd4b5b88ce152a5accb470e612d5e44b88f110792d56243851b09a52d4e03d84ea96a32174472887c969f2cbc4204b4d8d161cc25a5c07b05412d2632a80228fc71e6c3f147df91aa1f7a5a3cad111152d165738aaa8cb70e142c446598cb2196a5a1ca050ffd2af655e889e9683281442f4b3f8cee2cf62ae8598967715742ce4b398aba19dc2cd4b378a461cd259ac73116672b4443d4b3183a600ba597c79510fd296e52d88ee965b1ff440f4b2b8a4a152c594c4350e611ff647287fc964f20fc592c8e51119196e32d80228f8722143e145a18d021682591c70316431e5446947c791ba1f1a58fc8d311aa208258ec5e515b52c6e055831496331cd42208732962f085414d4b15804e019c3d987c991be1f22589c62f15512c463828b0f95a61cd2586c4bd087e1cc2585c67d0e612c263ce88ef0e691f8616b829a8f2f1f84192879710452c1e1c38022960b12042504b0385561c82580c7970fc12bfe32f802295fb1c8457dc8d115f323944714af7860a285a57ac51f0e692bce33685b695e32acc1164aef8f262bb6468870495d7100c27548058f362012171c2e300452ba638388d111ca1ff411847998f32218a573c4a11123224445f886095cb08c4571c86315c322144014adf907e2b76472885c95b7099438c4ad98cee2b5e3858ad58e662b4e4678ad191e223ba567c599159b2ab44674acb94fa1c1a564c8d311aa22ea563c3990b312b162ae857a95872b0c47747d9919a1f62403c79d100d2b0e3ce8ac1919e1c1a55fc8d9157b0ef4422c79910892aee1d084bd0882166255cc86b11aa23d255bc7b51073233441c4ab5890e149c1d084bc95671c1c53dca7b0ff92ac61d085650d061662557c20d056208b2556c8f1112d2aae1b6857a955315742bc4aa7848e0b7616f82dd00452a960d8816a95470d0c20783ed06e62a8642488dd10592a7e2c6858b0852195c0114a9d8b1a162c21483889517114c5454a9b8d62114c0174a9982fe186254bc55f0c3a17fa54ac1230b9e16ea549c6930c312a4637c86f4951f157c31285fc951b2384451c8f111452a2e0eb802e9513157c3034a8794aa05e41504a858cde26d2541c079005d2a060b7829c94ff0c34185802e94fb223453dc8e511a129e6021892694ef22fc44e4a0b9416000a53ac03d093d29ce06f858e94e302fc0564a6f81420a6a536c3670aed29ae3cb889094d30db424e4a6794b6219a514c0e714512996215861094c71cec37a4a618a6e297e29a802e94bb1bec37a47858f0a000a52dc79d10b529662c785890bb6042a52bc043045d28a600180ef1451295624a8a538926002a528c4fb0045293e16d8a18949b0b6c16c802294970a7c524c21b148f08740054a458c2618640d58a43883e008a520c6ad147f1aac0174a3d8f6628ee00d8a398f0e1e9a51bc1d5005d28d6337859a94671e0c518c781000528be2018616945b0114515c0031453006c3c088dd0f49289e001885511ba1e02512c02708d2288651087b09447219c3ce88cf0e01288646e8854943f0e4425e4a1d8f3a0e6c50dc8970b312866328864f0045285e10a82cb053528563178a1385761c7a508c36d1301283e1d28a0d87fa0d6a505c0270f0a237c3d94a098f66009a503c71d140b1e544734a03918623c44674a0186a618424ffc1230b7527f649c89fb84ba1c124fcc1070b1927d64fa89ec93ef094449c49f593de041c4f9c93913e3096c47f49ef849609044f6c93904a2246a4f5c0950045) (q (ReplayFast.packedGroup 6 0x1e3643c878c90a321e442847ab91661eaa3c7c8b30f1d1e2e459878a909f22cc42747af919a1eba3c4c8cd0f111f4e46687d28f7b23343de47a3919a1e8a3dbc8df0f6d21ce46f88ac9097237c42547e791be1f9a3e8c8df0fa1204e46e88128fcb23743f247d591ba1f523fbc8d50fed21c647288c4869f23941a7486f91ca21ca404c8e510111fd647887f4905323c4438480f9052203a3e2c8290f8920ae44288768ff3221443746ed91961bb23fbc8c70dd91fd646186ec8f732324376456f911215ba1a7c82b069d084e3fc82128f6f1fd410947af8fee084a013c7b9004d1eae3db802680371ebc00d47a98f52006a3c7c7ab0035000e3c780028f1b1e34001478b8f16000a3c4c78900052dae2ae8b6a99e700dc6794c1184ae30425f9c49517e5335e2ae8cd69ab319bc5b145a18aca16823f0c2150fc134560cd8d149a07098c3dd4aa584c2340a0c4c1891549331e20d8cc69aaf176c38c4d5581f2040c0c147818aba159c2b4800301e61e0446e87ce9aa702dc12783269aa3028428b8d4f80420bc26a6c4010c2d352e61887329a9310043084d4788021a9c30848bf8802115a454c8bf1151238e47187049a8b05041ed4d43822a0e442dd4d4190920fb269fc22d0fff23543ff48a5890e2dca3d9c8e5114904fe09f85b68f4f34ac34380270f66237c3d3871d0c5a18ac00d4d3d82de076269dc64b0c22106c2c448e391c6234269cc0a9053534de3228647004534d60bb82989a670fdc3084d31833e060a697c4270b1d34b61df83c106820dd2695c2c30e4134a601f82c3045d349e06982988f5b006c43c87ac9a4b14a4691c4870979348637385769a3f186c2c74d1d8c3e1c7a619c46718662f0a45ec8bd117e220268dcaf910d133e667c86c49a332dec6264b6796ce009a51cc1eb003628e43f74831919a20c2417c8df105d345e30e89989a2b034c0884d1381b2035c14c4d118cda0e442da4d0f98621b1a471c8e511c61c7a686c19b0531342e352874a9a1319b43a54d078d021cc2510c46b1442009a682c17f0531340e08387ba9a03076c67fc11502a9024e0518093017930be5668700912f30bc44b4cfd890e264267dc6c719f31c7c67bcaf9117133d61c1858896930a8414c80971489198e32b8b488cc31984010866299e700e437a47b183d6009c3d887ec906b237441a4cf18af215fc2b0837099df1ccc676c2f7127133ae00f801d0cc933a620e80228627146c4924311862600a41884ce791ce21fc3908ce5811e151a671c3ad088a114c37245078a16142401145058a0a141c0114ce18a3e303a66fc151029e0f8266ec5210a96336e21884bc99b3119c337861f0d89335e3818acd0b3933561228241013a0142669c95f055625d2462c8c50dd9334607d858a94d3120c5344ccf841a24da666c007199700246454cc98aba157c4e647b191ba1ec2663c353080d2dae2cc8b6b0aed33163a583050efd22c646e88b0998708341164891893a22442bd4cc186da0eec56f849c997f18cc2bc48ef977e23d242fc8f511de2354478885f10f632f62a38cbb80aa209a65cc8e70e4932de47188e510fa301a65ac1150b3932ce0f486ca9963003c1df4caf960632b602188eb0f32209a655c4dd0de932a6317836d194f1c745a0849c994b235442f4ca3852e1bd2650c4bb077d223e46a888e993f1cc41c88b728f8323543e0489d913a23da64ec2690e31326e3178b3f186e1c72420c8d51081326601b807c992f19bc2cc4c958aba18bc5dc4c938cda184a63dc8e518f5324605b854c991f29dc4364c8d95a61cc2645c21f0de9208e63b8822991302dc1934c87816e0ca2642cc130e61320e3178ba89903048c2db4c7f85462bf263ec5c10b6d1e4e3c98b0291a7235446989fa98f7238c38e4c79890e2eca63bc8bf117931d61cd8c7388ce0eea638c35d18df1c045c0849c98db086437a4c6b8baa196a634c51f18cf2e243984c6591de23c443d8c0695c3041c2e2858c90c7218c570822e98c70bdc3994c6187362cf262fc61d17e93176472816110120a0262dc677073631665b98730892f0014004849698af17142c447b58f6a009a567c39b159e1c0262ac5bf0b11314e1cd8c51897a21b444ec8bf113a1662627cb330a8d2cbe597870a910722144414c4d8c3e1c725f9c00700f62fca546ca8d0bfd312e3798403145e0a5c2754c498b1216941ad4c478c5e15da622c0df0af130f661e854698870a8c3904c4185621c823c9c8e30f2623444fd4c3f8c362ea261ecb6f10f530ee33b873098731c0c3178a06986f2ab44704c3591da20141164c338d8a30c64778c2f91e222da616cb7b0e4130ae5bd873098532c8c4734c278a8e1c84612caf910f9308e33785650b3130860258246863b0c742a34c1f81da2aa260ec61b0aed306e556885a956f2adc0134c19982a2cbc3804c17808608c260ac4670a89304e47a889b91aa226a608c043175f2ebc383486787361e7623384bd10ce1e7443d854490bb21743c9887d0a8d299e240839b06da12f4533849c981f0974606c0b718171c142a38b2f965e234a5b8cb71104d30260f4813a980f02dc2a34c05904e2bbe577885c980707a43634c018cda1b925ffc48109392ff6233851b0a892fee338873096b319c45ac85788f071e0c3d8802697f3157c5fbcb8d0af1280e3768a030e0d) (ReplayFast.packedGroup 6 0x2822764cab3045d3b1e757873496ef2ddc6204ec59a562d0c6944ec384aa3afa760c8eb1106151a02bc057077d3afe75487049d7b1a044e84ebb91ce310208fcc4111ce1ffc475888311c22b4440387df023d3ae61c28590823f083469482b119860384106822f1c4a133417b82fb041a0ac473f802714121f6c3f98e670a46151c3988bfb00b61a040f7811f02753ade6618e2501c228aa75ace250f1e3ace3e680669d632acc7264eaf9d4e23ca5bbcb7711c13ab653b87b8961b14b45864b738a5a2dcc5a64eab995a3102754c8d11d4f2be46204e7f8a4a39fa752cda30a893a8e3d2836714653a8637c85bc9d3f157c4964e9d925e19dc4954e9b925a19c449747859412200c3c2849c86c71e0c504836310062eba1b1c0410f4a0d8c5e34e999096282274bc43f09793a562b18561178d3a4e34089b69d2326e433889b69d172eec401c485178d20064018799100229ac7454e8f81ae0602596c2a516593a3643188269d170db424e86e715553a260db81c1026d3a1e38288d115ba3a0a742c705119e2b4439a85250e6623443fe8e6f10122b74070820d1d0a121424e834710e13a163c587890f9a1ed403381bd050d3a0e3c187b50f4a1e241b1c48506c61272740c35d0b1d39fe5948544962b0a0c58a82809cfb0db42bf4e7b8cee25ca722c9711c8a174c33b89769cf3271433889c29cef25d43388976965b010c6a98b2d045d39d60ba86129bb7376c4814e73808a209a738c4810fed39be10682af1cdb01141174e6b801e04ea734c5ff0822181a716c58d0b1203447164e678f921f9c0b68e6580ce0a12731c7e7141139863208e5a9cbf19342c74e5d801e0f0272dc5bf0b15396631884650d8938fe076855d183e1a3471f4de78abe1a246f34e5781da2acc6614e5581da15fa729c4f713412c560de8b149bb70bdc1528ddb0e69394634487329c9f1a4c2da4e4d84aa38961068e24893708c4373849b0af52f7e07080e917bd392e241820d04a6010c5dd885b10ca20a440284d304f208ba572c25300862b945dd4e498b821632723c485146539164b885c112e5390e60a89049c830bdc12d8b109c7f15ec5048417147538f631f801b115d38ee23386710d890ede1db85449c7315ac71bc48b10e138d63c1882c9c671a04646cc8d0e0538c623085449c5f16342c48e2d8352042a715cb9f08f138a648a8e0913bd389e0f483249c4b0ab4074822c9c4704f409d80c3023d38860f488ac9c3f122c5054e1d83d21b2270dc9d708ce261a41ac48111ea23e4652886b106a1fda70cc8f516422f9a5bfcb7f119d385e44185449c2b19dc59a8c149c270d7406f858c9c2304a400480d11539383e3cd88fa9c1b117451e4e0b96de21ec60a4c538aca314a704c1e9049a0c92703c5c10bb22612702c5650d0221c447987309c07114c1d64e018b821be42da4dff8ba6162a6fec98f03d22faa6fdc003107630541d14df98aca27542df85c313c630544c74df791ea2c845db4df5891e0dfc1ad4df38c4628ea6ebc2550e6a0bec39886e70e0e233c5b784bd069610fc6eb4df1890e37be4388ba49bdb121c49f4deb85ee37a61528d529baf1ed46eb80e10f11379e2bc8a090c4e28ea6f2c2fb1479378e12a870294f7232453d8b8e9bc31e243f4816c9bbf0bdc6eec2a5166e376e47d879b1aa5376639a894e9baf134c13c82531985375608c81171415374e2ae855f12ba1a944af4dd19366146c4d24dcf8a3624fa41ac883097a20d42a24dcd86e6372e0018832906b0d2c218849d076e104c41a4dc9841a21c26ddcdbb00c9021e04380649b8f15742b18dc0906b0dcc4168835146615a41d14dc590e223ca6e1c6ed0f322ef26e0c4370746000c41d4dbf86de12726dec9930a3626426ddc7c9141136e6504884b07dd36de6db825b04a223f26dbc90304aa247a6dac8f5164236ce3818db191fe095448d48c9854a23226d6cdad1b5f148c29489a29b5b26fc28d89b09b5705c430a4da9888e11441ef4da782fe2d226d2c9bb13be151c2a280b31b47119422f8a3c85bf013416f82429b43097c47f4d9f928e18944a14d9d84be003c09e4d9b814a02f26ccc66300460e1c2c74d9783a2075406e4d95824e16f26c9c17f1a6e184a6c8cd370c21363e016844d1b1b186445981809b1717242da4d89816e15226c3c45107652fa62b28be89b0b24dc6c1cced0e6935ee6bd8d8193ba18944e54d7f92922fec4a34d7d8cde17f26bdc9dd1aea272a6bcccc91aef18942bb4d758abe15da6b4cd6913ae18944e24cb188ce32c229ec4550d7600a429f45398a7a00ac29c4d738da21b643084d71891e1bd26b7c37707b12a1654289b69adb085c37a4d6b84b223fa6b4c61f0c5e270a6b3c94311be246a6b2c5131ac7027c2594d618432124437a48dd89ea23726afc35306f623c246ac005043223526aecc410e3a18bc4944d5b8b6e16f41e785f0952b0ac431788df16861c7a478c611116619aa472c6130b1e2226069888891bf03b455748dd89b213e4459802291ab012c466c2450486069c08648cb8986173438c48c9841a0934076822c918f12341bf88c588060d6a461c4c3117b176438c48b38c22067c30c48ad816e096419548898336042a442ca01070e1014308487981d62aa243bc8bd0d95206e37c8a948037206c00d40039036000a013c879004d))) (q (q (ReplayFast.packedGroup 6 0xd8e07489190916094c48c836313963b5446f43639daa0d8a43bc0b712f90d8e48c82b1041a3adc77d89191d86279c55780df041a21dc4c789bf16ee25f428d85211a5202dc1b18461188230942a643639de23ad450482f506c52dde76189e7155e037c43b898f137e1dbc4f18467001e3104473884116ee392277dc9191df625f44df80b71d82310277dcec313ce1dbc4f18ec313ce2abc06f8877131e26fc696c4671da121de2ec83850b19122e07489e91a5a26fc48c876512fa1d844f181e9054a21dc48c876512fa0a9410689bf09163c0c75bcbdf134126c61cd83ba891724643b2897d0ec2278c0f482a510ee122c4d089190eca25f4152820d17bd122e48c876512fa1d844f181e9054a122c43bc7fd103e22b2245c9190eca25f43b089e303d2093415284f71362122c05a8df906561e6c443448b849a38940f482a5091621dc43d881d0a8a0c9422f846505ea28f243bc20d105213443fa834d1d6e119420888770a89122e12682a503d2122c75b84650a8a221c3cd88ac9d033bec1dd4d2d81d2246410689e704aa34b44d08de311a21ff474089cb01da305a697cd2f1e0d3a0607489e91a5a24644f38de311a21ff456e89a1041a1ca448c825500863a02784c465082e1b12740c2310946037c7404f078b1e162c36885d514020e226fdc483093934b607489e91e0603a44df89e713d234b43b48c0f12f90e4e1c9880c9bf302d42a34d2d81d227a478180e91232279c12a89e30e0623443fe88d91106233c4f489bf041a34b44e580ed046213dc4d88b6f041a121c25e87f50ac2158c2ae8dfa9a5b03a44df891913c6279c12a8703002623443fe8e4d1e0e126446b884311b2220c46887fd179e15c4696898f16ee08342a2845f08ca006c42988d91106151422c88cf16de23444378487097a1fd4268839106960f6c6fc83ee9a5b119c718800f0f5220c46964f0793d213dc4d84b7786ba0e145bb898e9e0b15744ea4f0389ee36b2780ce950af13bfe158820d1daa2f7a074c0e912813bf6410881f103a1ffc4048ad11c4a330c1408b190e6603840de8ae5941219c457240e981d223fa762c46712093aee2c5858f0bb20e225efc25314ad2d0e5a1822e81d32f7c07485231d7522762468dac87331a2c1cc889d16993aee6768ec69d5f0e14259480d891212f2074c52301d110360f286370d8d03a65ef80e9101a1dbc2068eaf0e6a0bec10682531d8a3aec3ff8e251b463b466208c250a89103610682531d8a26ac7688c4105f6239c47088eb0ffe20a45688883155e3894070840c9df72dbc41e4ddb8df22512406cbdf1d5e1334074876f17be1cc439a894917f619f476a8253155e038471282b1041a0bec7628edf1b46399c70b880c965b093c5964bdf8a462f7c07489170eca376a775c48710e12f7e0748eeb17be253277cc48109792f7e3b2876117bd3bd63388e6714113bce1a583a297bf08341298ef31dea23d447c88fb0ffe220c3cd8bcf1bd625ac291804304a61ffc652823117be2eea77bc7290c213bd66768b369de7266c4bb82f716593bae08f8eeb1299232e37c88ca9de3094c5e78e25147538261528e089ddf0bdc39a4eeb81d21d9477588fb0f3637ac49c4eed888a11ea775c2530ec21d9467687350e662c6428f896d135637ac1b1867f10421eac3ff87cd179e019a774c98d16ef119c72e411f89ee2532074c0e916ee2454129811e9dcf19042c44ed3833a184a08fc9bb122a083408f89ad1da2310417d88e711c223ac3ff882915a2220c7698aae96ef095c75f80e8823f047c5bb4ee59112162a5efcbdf08ca1512758c5bf0ca6162a752c9d90abe271a6fdc05519ba37ea6fbcde313c903a60748df7129503a607489409d0b118c31086c49c97018c26940e981d2252a6ebc00f077903a64a680e911fd2c565e3848910e20d2c25e40e98a4603a427b8b149b4b0f8c3084b158e6a0bdc58a8da512da1da44d54da5976e234443787fd041a121c6eb8870962b09545db88d10ffa2f3c46c88831d621cd417d8ea492130254018804e86c708341528d530506202440f40e981d2242c4dd8993055b010c6f188d115ba209a0b1c20d162903a6156836301d2242448a890709063042074c73505ee0bec12981630e6a392c07443638a3e24244c8836313592b963f3816c86c714941b182fb1d090ab6266820d0a461cd417d82f715ca245c48a89071206095c5db80430ed2234446c89130ffa220c737822f0a8a0ab46d14ae58e6a0bdc17d825301d2058e4cf899d12d62edc758876911a223644cd87fd11062f3c75240e984a61cd417b82fb0e62083477289e512f21da44ef867d1dbe1f246d282ad01d2389457287fb1006201c0b18285002e019a6d2c2530086369443f8ca50ffe3a2c07082309dcb2edc1b188d9110639fa771c6490b1d2f3e10682af179d2cb61068b2c9d0b010c129820d176e23443fe8e8504610d8e0218253041a2edc75888d115ba1ff411880e106c53b860b086129d6309547584edf85f6282276ec63b10f1322617b8c889db71cd417d87210e3a151473f82b3082a28f276cc41908f132261558c8887cb0f942684ed7980e25f276ac80511da3102769ce2501c23b14206c51f1cfe15145048a3b178e103424584d09da3147c7634e49877e0e6c72489d49d9f06d409d4ecd88ba0e5c1df4ecb8a42) (ReplayFast.packedGroup 6 0x22427d4c5b70b7a3e9e2e683ac9f4b02dc7d1c2bb0a9a30943934fa19e1e30527cfcdd50b393e762f287189f3703bc0738f99808a3a8e1b78ea29f2f1fd44704f9585ee2cb27c9c0af0a8d3e46053830e9f1f148c6c24f8d8c763e2e15e872697eb03bc5fa4f898c9a192c0114f87803e00743344f858546091a647cc8f0b393e0e1ac844507653e061cf83a114150ba617382e900453dfe240804310c612827bec47707bd3dee1a883b29ef3026414f4f77853606741504f758d8a2b2438141b9837203240b54f73962e0a7c0e78d309ee3041c2c54f6f857609340768f629edb157c33885771ed7300c7b4cb2511713d9e15f80b106553d96317871c9ec7223c3ff8f618af23d7e374822c8e6f1cdc6188c029ebb103c1b847b98f7215da7adc1071eb319343258241048a02740114f578ac6083c3fb4f51858218ec38f4f4b8ac6083c4384c9b993618bc7a58c7b11713d2e33b8f4f0e6210f41cd87331e96157431786c50f0621547a88f558aee3d4e53588e90e393d4621e84130a4611a27a7c62f16f93d3651d8f469e9719dc31781bf036a2ce47a4c8970d8d3d1e21e8a089e8b0aec12787ff111e08cc116803f0dd2083c2bc857b0c7218ec1b08a2a946b159451a41bd837a252a761c52b169906f676181bc9caf095472b4f438d2616da77fc8e1188106f676383630eda06f277ec38718a93bd62958730855b14b45a641bd9d8e0d8c0de82ad0ece279258ac48309a506f617b8ec7037a27943b48978837b0bdc1b181bd162a267c3b5896a962b14042768529135d06f67638363037a2c543b3899e962b0d8c2808255041a1c0c46888cf0ffa2dbc568822d0e62038427689af090e12f458a843f1dbd06f60de887504f23bd424384d29deb0bdc77a899f0ed225aa77ac50109da26ba763c0cd11fd062e0c582809ccf2c645044c5980863b220c5c0c5031605b21f2c67d072e3162066c0cd06c63bfc1f2893d09da3906294893e896f12dc3fa4e1f901623d472043e59d8e252412982fb0562083462088e711c21ffc403882915a22abc1178e250e622fec070867d14121f9c0b68285011228ec7338bc71c3e0f92720c2810bf21cca5bfc7c700cd295e470882909a1269e2408b7e901f203c47640cd819a23fa376c7990dd926961278a56903b120448340cd819a08341b18e410ee220744f0897b05ee0a941268efc903b2694278820d0a5a14a44b682f7054a09344d38821103e20743ff880915a2330c1178e25050637dc39980e101123bd27a0c3c706a20e2a79dc4f1127d390679d8e409e7f0d5c22583ac9c83252449c824d1c813cf644d886b1e553cee0668f398ee20d8a62fc0ed18bd2b8e57184a09e6f24ec5b189449e6b1cc45fd86771399033606688fe9e672f6c780cb4717f53bf677e89a69de309dc39947b994d61ee2714cc770d8937de17d8aff8cfe1cca32ec65d15fd378e1b68bda99430da41dd4ae58ce21cca4d4c56510e1269629484f113551dde234856f8036216225cc36f0c623952001c0030add06f65908de2819b0d8c3bb84b9019a06f44d4820d134a25e44c582f7054a07a40078e291042207c40e87df0ffe2024568813d027638941408b190e6603840e08ae4934b1c0c46888d7119e236c3fe8c7710862b443cd8e25179e26944d38ca112d1269617b8969001e3bc44d241bd935208344ef897705ee0a9438188d1119e1ff44048ad11c4a2f14117828305022c6439980e1011206f401387ab14122f1c3f587cd02da38e403340cd935237dc72080cd12f1390617b89a71c1e1cd2066c7031c82234446b88cf12d22c044218b6f15a203326fbc9df1c8225da25cc76b13ca27846fb898d11a2235c46787fd18ee210c56884b904aa3282778cb29087a0efa650cbcf001e389429689a50e6619fc5048ef108c632824d2c72f1bca118c36284171cb912e66fb88cf15a22dbc46b8843160223444c689e113ca033639a873105f619f450487fd04aa08340078ef108c60efc58a84b901c221c406681388eef0d8c7808f33134a1dda4d4c255049a25e24d2cf35041a094c79b89a50e0625e471482a51df9269646888cf0ffa2b44399866d0ce219dc29489a4934f0a9471349a584a608344d389a509ee26a45ef8043054a08c40768970935325ac4648994934b25b446489a4934f13c44d48e49134d3cde12982f712f21c0c4688add05ee14a44b68bbd09ee25aa79ac9df04aa25dc152820d0e0623443fe8bdf0a02266a799c76b1bee234456e8529135e2ef4276899e9e033c0439a88f511f62c843cd8df70ed6378c714c979054a38a2780c2f71e0223d45908df70ed625e4798cdb70e053c0617b87310cda3cc44bd89791b6e25dc5fd86770cfa1c0c4ba89731dbe23447248b250ffa25c47268e57055e3c046f24f318ed62532780c0ed0c623c02797c8fb1e5b1e6c7924f2b87363ca62cc86e709793c9e37c85c70e313c9612c8c889e473c64790cf1d0f4a3c7e31a871c9e3b0ad43904f1b90fe339c71887a49e330acc78bc6370e3d3c562a38cbb994a32ea789cca51e23220c65e4f0f984a1c72786c1b7038204ea785c1950e3d3c1e159871e9e0718b438f4efb80b204ea772c259190d3ade31986c69d6b15a408b859a9c9319242e18ee50c2534a617b8b3696ef0d4c20d838a86c70d8c48d48df8a463902245c5c30cb5)) (q (ReplayFast.packedGroup 6 0x157c30e8bf697231bec34d8b909c7f1a2c71f512990320bf2893c68d0e6606fc88c512586ba15da63fcc7f0e01448e01986f4996b226c65a5121800e013a88fc5231e2944760078259016e07a4233854b10fe22043ef884118ee04f472e857517d544362918481221a12f20c8c191032e0caa88dc4150a9944662ae859aa03f093c80f51178c4a157c5f085790546037c120511584b61c0a889c6330f49352e3388d4b180544460e08a08a21f121c2948bb29abf0dfc6af510d98f621a2885c48118dd442615f8720a20f0da424e506983c241a2882c63703ce1b1a881c5890b1e05442f7510187c6186c30850ff8736424441e50fd862a035c15050fb857a18dc4714e9788823a5a586cb6f15a22c3287cc101048d2db6007825916d943de032834309a943d647a88f3194a2be424e90f38e3a2e161ae8b84a1e30aac38f50ef80a2091a876c43308821b12875c49500a143a60f4832a86ab0d5437a50e786da438a872c1910649438e3808a7d0af530be6178d58a1c301ec14f50df8c4a15e286ecaf91a5517de26885f70e61436e15d822e8adf15bc235485790ae11aa7aac62f1ea9329e30f8ca6a1a7434c36250d991ce226c2cc50d794ee23dc5e150d5825e0562869c8bb11363562868ccd9219f22e4866caf91899432e233836d0d8a3da42bb50c998261cca863c39b16d543164418c14a187121c6e2901ca183344c094478b95a22c2a109c78b042542fe1ae8588a17b148c60c50bb8af61ba411850b987be3dec1f050b7804e42d63ed811ca167192c1be861108a60d6a858c215127242be1558936a0ef171483b50ad85ae085414c50ab8c3a17f2854c8fb0f360c92853c09f173642960038050a14705fc30b509b848a090404e909aa1430854120909f85a60b54011509d842e0914120858b0b1a0274214909b8356008a84cc5230e6212f421f83a2a12f05f43568612a12b05f414c81d70c252bfe0da8afe95b7173c56d50938de20a6c15080a1033a008a848caad16de3ca425e868b0dce12247cf4f29955a2dbc794508f84ca004a846c01307b5422e5de891aa11320ac47c508783d21c2456486c6a10b10ac0508022a10721bc2688b150e6a10ec04481c30f561ed450487cd0f123a54032821110e139fe28f8701119e23646348c6f15a2220c1b7836d0e6a39fc2a281c3144142062e5907f824a16da5f2c63917c941f605c802290270ac416082fd10261e9222ece310a8a151c22e808f14792c7e58f8704a0f71ccc58c81b7141141e610c86f1042e002c10a8d8d083e0d4c1ab85b50b7a04a457090778b9619aa83acaf9175941ce20b863d803622bc31e50718e0629f45ed506f808a37e45a88826909f0fbc42787cca0db11948234f8387c23e0c1ee506b8cde24b201ac245006a3352834c1e7147920361a0880c9d17010c05b903b00be3a2c3d08010a0cf028404c829ca0cb3e6c4134e2988520e2a64bce2911ad2f4e2b2839b17a6325a831c5290e61418620d8404a0bf025c03e505d97121cd282dc185035941660cd8180a0af066c1235055813602f2829c09900fd414604f8050a09f10cc504504d83d23b92825c6fb0b794126121824704ca0432823c5230a8928a61b783671451411634985b8a0871574820903f1d12410a81fcaa910f240fa821cdd5141204dc0c88a3a9d130464744859aa08303ac81fc0e3145540f624084a101da40ec1b3823104661ba47e385790f12065c3d4503b81ce083c1184b819702128281cc48115c7010c571503798521c7276aced5155d40d63548fc0a00b215c0078e5d200a0ef2573c52917f52b8e1b68ae715c540ce15b80ef046540c61cd8b67890e146c25e42ff96ce0bfa817c1e301d604da816c39b06da375a815cf81097940a6161803f0465409e19e86e10ee92b8e0768ae30dd22aaa812c6810e65408e1b085610af540860f08da2995b32b45d6501f9fd61bac5dd501d8a521cd280dc6970c2140662b48788a02f115430850158d5614d43a550138da21d2a808c1e9057633ea807caf9103d40362448a0aa0170e7c6ea5007837e401a804c0cb018608b2803c1b306494016218846ca0071534219846a8d871b0c195500185ae091a7ffc1e908ce1b227fec2b7045a3fee0c683249ff31f4c0794ff7887a16627fac1d706293fce0be830b054139b615c8e6c9fe31c1c58f83269fdf173c38c4fed86ce1e227f5c2bb1fd3010c11787ff1fcf239c5d64fe583a20a827f1c0431d193f8631787269003010c4004ae381da2b8a7efcb430e3d3f763388a969fb704a42db4fd9825216f27ebc6870f053f5631c871c9e2f0b0478b4fd38a3e1cd426982f300c20a6a163c2c710231e3c408432d848a0cb41234fd186860fb2162c78f10220b127e7c2cb0531316612b8c589f9b120c24f4fcb8652023c1924fc988262ffa046cfc7064e02344134fc78122209a1f2c52d07c93f1615888e29f8703bc15b822c9f8305f4309457395f21c7456e88710ae612727dfc46b016615327decce714793eee12a80ed0abe22327dcc0ed11193ede05580a90539211672387cf01e1209642288249f6b16ec34f8128900303b440082309f67056c0af81c7040d2b8e1b68aab04621b9c571486390c6128a7d8c0ed03d23d8c41083249eff093c1528f7e90cf12044334faf966630527d6c0b710ba2ef27d5c36d01da) (ReplayFast.packedGroup 6 0xfec6c85293842a184c3228d37237f427c8df529183a60c52947c61d0abe1ee2566d119159a1c0a946c10704c20922945c7b311314a2608c92878d0a166a942c2010b960572941c36d164a2b745ee84859556128c242849ca003085480052819fae091a8d1c0f9234549fe1288c29142949f625f926c9a133424362527b9fae1bd293cc5b50b7a1714094527781f62a725c2cc7710861b145c283baa4eb040c12452738b8a16da938c063145549be12d8e26a4db170c8ed526b98be18747b54cb193c232c44de5269856245344078282a4cf1e94932c7c700c9498e1588d1c809f12cc6b1804ea4c3100c308525f94660d7c023525d8fa61ea292dc40323c54966155861f24af07a467d52558552368a58fcb1f2099081e0ae815b0342081a929c6ab0e9549464c1898d17c2261a927c1092136163a59acb350a91493606c80d502b13f5e10c8ca1842e002a629c6891fad0c867e48ca0863b1a04629431b8a464934390831b0e0e233c46c8ad111060c7459b431b8a460c6c1908c4f166d493629188e711c223ac5908ad111061c1c59b831f0a8d1b8637086d90359492e12e8ff1816e3fc2924c61911663a3a923c4950015491616c8d34a487097449c524184ba25d291fc50905d148f607d858ca4771a046428be8a47303e41204e038b6e380c2dd52378202163a91ac8d1119e2be45688df71e4219f477a4f219e321e0c790523380260f62918c17b005d48be37980fd05ce091a501c565140548b62de85b70b860eb2915c29f014e01fa914c2cf059a008a913c5c317251296252858ea44b0b6c32e4a4f9532184c52781ab083e19aa911c271048148862af8be10c4a2a32872c19721c93fee0c98ffaa43f01fc01180a705b205cc14c521d88aa00ba90dc29523bd486612582451b61485e34b8699005d485634b802ea427065c1625053853e0a640539052a4231204501520f935e40744f44d8391c22b4418c8d83129d483627c84f50045482e10682511405437e2af90dea413069c08852078a0e199a902c1071ee21634214909aa4071bbc8ed5201958640728ffc0a105dd47f60d581a9049115be2a28df90add47ee2e6908ca3f3286430951f785b229428faccf70d8947ce380894a9a7302ac69c51f18de247be2dd85b523db07540944837a1c61c04373855d1d2a1584467883715a22dbc84c44ff89fe47ae2818022a3d31ce46099118a3cf146c60751e58e0e252a8f1c6170c2207440c04eb783ce3ada8f0c7470c21477e0e78180a3bb027c12151db870a16242c68d63085647660d480229fdf1be47f751d794ee23dc33b8bc2a3ab148c62d51d388960d5c20251d180120ffc0c151cf87f647362798022a3971be42e785b6a393086c0054e7f8d621d2a634cc69090619dc73f51c78b7e16da8e2c2f32039470e1b683baa383170c2db51bf80e60a7a8dec68112592cce5998b368fab03c408e87d50f9d46ee26483d6a373019426a4f8f86123e3a8dbc09f007546d62918a67090223d447988f9194a21ac57c888317fe209c25e871d0e42411c1b78091074218ec2b74ed988863b628d9c60f09d546c62408ca8a35f0eb42da51ad993624ba8d5c199040546a66318b7b21e1469e47391a5994a2ffa8d1c12302b5468603b803aa33f30ac5d841b1976223a44548a9718ee239c44786250abe3d542bc86c50d8e0d9c062845f0362282a8cec1a70531466e1cd8b6b8d022daa8ccd0f1232f2dec777519595a2464e41487350e6213440e1843b174535de2af8d76a3231074203518f8902248a8c6c97312ee25c44b5855d0c5e462e2408f979f2e1c728c4c95b01da24026b3cd6711fd461e12688fea30b13ac04c807ca307007428b518192c218bc4ad4c7386da31ca8bfc55d0aed41ae497906b1255121624280e7145945f6221841908f545ee17684eb0132109c28b485d816e21745dd50b3813a0bc2740c48107360db42338e8117653e3e183802e9edb07240ae48138576204a0dec2210379033609880cc9003094c4004ec78c3a3db26bcc3191f1d30363968ec697eb096c60646b58be635e2359c62917e91446359802d0d691436286801f0a21204e1618812837b04c40de4fb1849a3ec2066c72d019942ae3178cfa9d8f08847634d2f8c8234ba1f9c3f321653ee612a8fb89fd7157c8554efd849e3faa6e3c6551df937061a48dc0869b0d346e34d8f88aa363a5f8c56517e1420634f9080a0971a948254f5d86863d72747c1cd1d1d41660699058a2f32cb44da4b93972600ba8bbcafd0e1545d62b3839f0b3145ce002810119a945c624090f4a2df0e6c6eb516d90e628228b5c21b0de945a602c854aa2cf23448b2cadd17fd458e53b8b60a2c315a4519515f8c5628f2869c4670cde434a8aec8bb1965456e2cf85671ba945662408c10a2af001402751558a4a2c2a789c8e71e2623aa8a9c03d104d45461588fdea29f14945a649ff875a27fa8a6c2b10e3d452e083914984c209028a3c0d9025145162e086f90e312046069810c8593204416451439b461b2a8a0c0df094644fe01e8248a27b05fc3094cb985763dbc65c4d2195ba2c946904327864e0cac0da81eca27719e489cc7b10d9544de1ac83b2a26b001489a4dcb9b960dc289ac0d119a93486690849c8103020401d513390de1342898c36d1ea944be2b180c30af144b630e86c6a257)))) (q (q (q (ReplayFast.packedGroup 6 0x4d9429785df0b9a4b2499a93d09d8f243c76389c0a7ab00b4055854f0a7d4f4e1768b99000e4f3424984eaa7a3332438e88e711c2223c5688d7b0aee4bac39953cf800e4f34249874509d52f665928af90e3a2f629e6c099014e01f29e5c37900154f2684f8246a78f0ddc00553c591362d829e1c5df0b9a1aea9e0c401005d4efe3c186350f49363e0558d8f005d4d664e389e713ca4d644e852e9911e4ba29ded0e312854eee0eb8610a76314649d88b0910b64ee65ff893ca76f304c812526392c627644f289df24c624c29dac9dd131e278c61789d4a74319c49d04fc592ce27a448c8935272a09547e253b385ba308610c8c20957b27644c589d1122a1594340839b001e2af255fc9e7131e246449a89d507362edc0078abea2df261c488916f1399387e812895d041a0ac470f914ca75f4ebc4a753b193ba27a44c789e313aa43444df53af92364eb66068936a75736cc9d153a9a75227a218ec48106394ea64ee89e71756278a74dce9b12694e9e20d8353071149a64b189d913be24c4106861f24d14e964ae867712c14e8e4b189e7181a24c29d0c8d1119e2be4568873312ce27744f1926312694e7e4b289e9181a24ca9cec9dd131e278c4ea839b090215943378c50a737012401d539993ce27644c589d1204a0e6c6098bf0a72f257c30f8960a72b277430f89e2a5474a8c4a6539392d225cc6ac8976a72308341528282a71f0d8c4b3538d92ea40944b9538b805a0c3a9c4c51906ba4d8a9c3c35300154e169ad8316a707462448e4e3b9306270c4d98e3b13892c9e5938e5c9e67257c4ad895912c2148c79951bda37a24aa8cdc9c713b227944c589d10c4a466a9c0c62511c54dfe025800aa6fb0f1c9bd4f2f92b625c44e5890d13663cbc777537b86a20eb29bcc8d711d21c048788978a6ef276c9bac68113a54dce15d8fb0a6e3257c4ad896320e225829b7c52f005d4db608781aca6d701ec00553698b9e1be47ec49f793ee252a9b3c70d0de94b264e489db0abe4b22898c9cb134227744c789e913c6157c89853658a324d8e971873511ea23cc5908af90e02271c4ec8bb113c94d864e589dd17b6278a98fc031263d4afe4ce89e509024afa5ecc9c913b62f644f0535f9ad21c7a9aec02926b700b429f53599936277a9abcb89265d4d5635a89429af735ec4f448c992ca24cc4bd88c9122d4d4e1e98421071d4d4606f90e2a69f007c01082eea69b161499e534b92e20aec49453498e1a35b25a3cb4721bd4d1e4a8901112014c4649c8937128e23fc1559310a68b26344ed89d3185e27829a1c1e912e14d061d68d94a66b35a499a89c8a67f1c7c4ad82b112514cf610d81d3267705e406e5339861a00ba99bc5191992253c4a1873511ea223c2bb8d69266b276c30e89e0a66727f44a54ec7939e27347638972a6630d8c6d98962a65f1cd439992d30cee4b52996c96318b22552995c1d7039e184a994c94f0e6a23d45908db3122a258c0668930a64f0d8c49b4ebd99924bb48718ebca5db4bb44f35325a1e225f275ecebd13954c8e3cd904ca6434c6c1b1896712b6257464d8960a63f025403e52cf8ba6176c1b1895312ce25744af8959259e258298ec92b124e24d449791d7262d4c6e1b18964979b27545e6898ea63327244f08bdb13b52f4e2338bd2912f225c66c5317925624b46ac8920a62b1bec2de931381b21bd2988c1e90cde187c67d4b8197021c02987c5650b354c364da895d12e637a44954b2d92c225dc4978b2d13714c2e240893ca61312044cd5307933215944cb530593362c14497530389022552980c70113b14bfe447889b25f64be297ec02d00560c5297dccc925e94be64e189c113064bde1cd8bf0a5eb15ec35a92f3925a03b44884b1196224bc64ec89c713ca26ec86f8b47166d2c466d08b10a5df18947dc52ed93b2271c4e889e5204a2d1c35a52e393ce27a43808a7d1af53af666492e325d6438c75e89d8a5d7270c34089c0a5d315ec4a152e793ce31bc4d052e58e02274296fd2df12694b8e39988f5111e2c842bd8701138d4b8687189c8a5bf279c48c89cb01da438a8acc9d1132e45644954f699ed24b4296ec26524714b464c692d113c13da66648d6916d63da479a88f5111e226c2bb89c3138235644c152db84ca09027b4c9bf131e27744ea8d7b1ed233625b5cd6913c6273c4eb89c525962daa96bd2d325ae4b664f4852313794b5e4a792d519364ac296ac52313694b4e4f185231371383e707904ca5a327a44ed89bd13a64b3e8eb8d58a477278c4e7923b13ad4b3695088f6a597273c1cd8988a59327844f489db139226f430e8577258f2d1c5f74cc99992270c2b289c0a58b15dc4a152c3825a037295fd2bf13bd4af695e89e113d227944ed89bd0e022b4c5f752bda57a4afc38088d1119e2b7456892c10e662cdc54252c197fe268295fc9d9194e267295ec99b18de277a95bc9e31372148c95b52bb8a4626ea95cc9d7122627144ef8fbb125d4aae07e92aaa56f278c4eb89c50abe1cd45a38576a56b19c461952b393b644ac4e452b18a4626ca957c6fd0de94ab62af90e2a55703742d486f4a55327844f489db1e662722953c9b3136e41c44dd52a5925624c4497892d185e2482951c8d7254331dc94fc93b1292251c4a28cd912814a7646891f2a53710841c452998c361c7294bc023252b) (ReplayFast.packedGroup 6 0x278a18bd419106e4ca41bf8a3f0b0a109c1ae85bf0b8a0c5c7e284f128090c5e055831127ba0c5c16e853f039e07240d691cca8372bbc49e5329a8324ca42769385147d50663a28a3ea82f1c0446888d715f229dca099397a7424e5c38e54159ac23282994ca3f106e16142138b9b1d76170c2ee85d50e8a1464179932909ae503e7eb92aea80f12044cf53e597fe267a51fca3f000e124c9f24e1fa73e4864a038bff10b632945688aad11ce4c5c9d08e1f12bd501e4ee89e327cf12046534d679332359c4d053a198824cc64978c4d12593f169d18fc527a63034885892290c7258c49882b110c54b3e4ce896313b22744498848117fe159410686ec90c726744b189151262010c129820d10c54a8e885899e9acf40944cb4ad7813e02841234a3f906e16146b384ed070a12c49518ad7266217041888a3f259d4cc627b84ed09620e1421382f3266217bc1889411274250529eec02b27b94e869ab93b4a66313dc27684b10b0a109c17985c506224f9c1b1933112be25944b093a112cd4f9e9d98ca106592b5e9518d67096220dc276848d0b0a109c17985d70b7e174c56b831127660cb49e6821725912b5e1b1895f12ba258c4808967123a1a0412a8ad6a547359c27c848d27c2501c95186f70dea32642758cc7005a4fb2951d40f241a13dc2588837070a13b42468585084e17bc9f39411282a4a8c380541593b227944dd898b13a2277c9318cf719b14c5e98b892ea827276c4c689d31ab22782a08c2dd25194f9e9f082f3061e073c0e481ad05464f9c4a5540f891a483427b84ed106e161437d85c10dea1dfc1838333065e06b406d8184a80f20dc6b38585241a13dc27c875d091a4f84187802d039e072466381ad09d61cfc1758d6100f94eee64c84ea9acf20dc2c28b9b0bba17546b393baa80b4e8c9fcc36327a725549818c6ea78725e47048930a777109c18893bb06624ebc16e8241006632829ddc311275e28fe1968a3f194148664aa89a1181a248a6b3c4271d76359c528875306ba48644a5932d88fe31bc49e5219a7c20bcc187802d039e072466381ad09d60a8c17480611236333c996828310124a72577caef17fd43ae637899b1326241c4b58b1f84ba2c7a6b3c4271d764eec2798d6721d64f8498f84eb198e00b49fc4d67884e4eec279802306ba25349e986f31296486438193c311a20a8c56e82471acd4f4e9f0894d27a64fe63af830ea7a74f8401681cf03920c1c66381ad09d60a8c175807d006e4f0c1258244a7871c848f288e6a777109c1ae8517257e027c04c80a1129a1c044688add15f21c846b382470de6085c10c92c9a70e13aa6b3cbff1623246c1588954947f08641964837962220dc26c93bb01560c5c0558a5e906f2c441ae92c927a6123427684b109ee48341bb8a3f27f220dc2f285cd1ace00ac01480a7278639d4005803b04324c8241bc4ed09ee483424683b505e6359c0158029014e5014005803b0432501c2e893a306c6256c4ac9383106e259aa03d4070e0250364e389d10aba4d6aa03c94d119e2b444688af90e3a4cbc8c08d5d13c5501673a86bb0ba2168c6b693269a9b05d46a6802ea7f313b424685df0b92178c37e9403264d359e9958316947f2c4496493d306ee12c41e984271e82359ca028309060e28fc9fc5405a80a17943a19406a81735840055407a41a13dc24682f31cea1c54a0380a7001600ec46a820b0c2605844a6891b126e0ac4a04cc41101e0a02a03d32b061d501627b84ed0efd500e6b094019ada002a925d40112ca26f44bd89e512660a949255401a80225644a88963123a0aec9255401a7fe1c8457c929ca7ff0ac4155891ea7fb13849fdc03b00154fe645f802ea7ef15747aa4d6796224b24213835d0d2a28041c684ed09ee483473a875d0eaa17242f182f304e2002c46a93df1ace25329efcdb71ad625e26b3d1e51042239c986935127be157438190e311a24e0c3fe8d66a7bf258c5818978a6a3256c5818970a3cb2c848f252c9884e4d441c74b11a59213b49ef8b11270b02ac9c253f585ba090a9f9d33525521c7447388e1111e2b4439a8d7aa7e303f400553ef91ea226c97c4b11a5924f7c2468b1127c20c5a9a8c48d16ee4d441c54bf986c6257c4ad896512c64e0c3128bf896234b24246802d198e2c449a8c00727c53cce9e892d096234b24276802d198e109c27c93df241a13dc1ae838b1622177c2f285cd062207240e7832f066206b499080fd11aa002a588c1cf0052123417992e306224d4466485c90ba24cd479984eb256e0d8c03e93b311aa037c1258b11254f148c953535185e64fac2e492ed12860cbc9a886e0a7bf1d149ef53e9971a35d29efd2c9091a4f7c00393e586a64f8a9efd2c9091a4f8427b842706ba0e2c1e393df27ca4fa49f6c759061d4fa6187875d27d6332435785d127d14fae9ad8ba517b34cd45ec53e98df64c547ec53e78e02234457c8721137a492c4bd53e5a7c200ba9f1d3cd09d54f8601580a7198e13aa9efd2c909f212340168029198e13ac03e873f19e54d6e4e389e51eaa277a964c2ed1732001c24993cd25924d6c27553dd805a0c5a9adc74501560c5c05584f126b54f6e2bd93d899170ba464553d9932a442c4e353d7912629ac3cc88d727ab1c049e7cbff13394b26213838f17320bb4179835d279e4f4c05593d5005e)) (q (ReplayFast.packedGroup 6 0xd4c249831705e64ba497893890dfa4d9627582930de94bc675e84f706ba0c5c3a4835306a213b4906837709264f8497482f30b961de418082cd03fe00bc34e92e327124d8c2758457052a11640d680df25e21c0446b88431cba4ab49584e5d922239744c352e98dbe353290ad2e125d2438c4738971175a24a275ec74906a60c5c75e8a51242a4af60bb8616a42b3af418b8a51084e0e3c2e493530e920d441a9849306ba4f843b482d91a9a0c540e781c9035a037c4a58cc927793af6213838f0b920c5c3a4835306a24d4c6a6849305e60d7490a917b09d613cc14a828d004628bc37080df1d794ade57789a0a54f115c0175215862e1d241a9835126a635341ae80ab254e4cac90a8a00a54f0bcc9b24d4d86160c3401785350d42115a3a4c74909da50b427b84271a9a3f143ba4c479396278c62389e89f8b175c2f1838a9a9b1d2427b84ed285a12c418b842705e6353495e830106064a9c2c283851b1e17bc95b93a91f8a27644c589df13762794a1dc6710c3e30ca7e2cdb31f8a233c9698ad10e6619c4a1bc523136d4a9ea168317257a1d2490682cd06060c046a684f7096213b4179835d0bd24a9c95bcd47005d4a9e99a93f325c64fac95b94371d4a36c49535437842a090c12592a6a57b3534a168749241a13b42468317084e4af42c283850bde50dc0bb90350c2608242d19439a3ca1bd2a1bd34d28670c549f0c0ab27c14d360168029269a14fc5f9800aa57b109c18b874909624834a1684ed09ee3534a19848d05e60d742f492bd02ee184c2d1943194921bd295ed2e3266a246c9f992b713ee4a9a6a6c74909ee50b4906818709620c5c21382f31a9a16142df8d8f286e0b340ff81ad02ee253c4a58db311a2233c57c8ad1129a1ccc58c871d0e4246f416189470c561a2451e4d4d8e9213dca16920d09620c5c21382f306ba0e2c2e4943706020c0c16681ff1a9a0854a184d4d929a4af40bb8d4d26d94af695e92eca86f50b43a484f709da1de2a1ac21b021d50ce10a909f2863363c0cd80fd284d50be4ec898b13a2277c4f28c4d186e3562a16c749091a0c5c5248862a857040c1388242a85300bc45fc5350d5622faa13d36b053d509666493eaa84705dc9e4c6950c254af638088d1164a4bec4a14d8f842a4f223a4c317084e0d745cc8b9b0b0a0f1c1e985c30bba17543a48d8f09e6008c95e9421a65605dc3098617283f100435d52bd89e20bcc95e894b129a36cc46888cf15ba2be45689331160a359a95ed0a1066209c26c7c35d1b1e11fc379849509be137426b92bd283b428c00552bd85e6144495e845714a20b6414f877d270b073c181802ea65b0a542754d8f8eea29443be833323ca4aba41bc9470c3e25223a4cb99173617542ee85c30b0a0c5c213830b060a082441b874909e6008c0bb91e50c26185c3a38caa8e930c2c18282090e924cb46c784dd21462952996ca5123ee05dc0d64d8f861a0c2c28b8073270920de18583050412109c1ae883709e613c401191e510c6363c4a6932d26ad50264ba93a3989a25da9abc9d9122a27444ef89791262187c3379010a3cb0a4414481ac9b1f09c4850483786160c1410482f306ba363c24a883714a20b640d690eb82e6002a6c7c30b060a0824179835d106e294416c81ad0522218e39f86f4906f253495f870121d62344984832d95f231344a34317884e20dc2c283172656218c6c791e50bb63aec24684ed09620c4419693269b1f00246c78a3ea3cb218c18b88372656479424684dd173618442e185d527ba1aea8f2d35709da47929abc863106e0d745cd85c30bba175437e927b2432442c9d1524b89b2184422a86baa3cb218c41b858505e6479425884f706220cb499385c50bae492c94e8af926ae23d4590870122ce27929abd357265e259a9abcc4112990cb693d86f10659492e49a9357126147961ae8b9b0b8617742ea940f2809218e18b8837265616142138749147e218c2e985db1d761bdc24684f909ee483437a820b1c3e479418493c2a3cb0bcc1758209035a058448d8937129a4ffca044e1f8dee49ea3a4c4d90e921842431c317106e109c1ae8a3f1c3e13cc27684f100462e6c2ee8863092a13748f0c61702ea002a431d24b23c20c24431894ca2cf258c620893090c74f7c8f288e710c636cc9e9916727832c0c4b551e1a6564f0c37a93c123c14ca6120824904320142925c73f24f5387e18b8a3f2656387c24684f909ee4ca4925830927861bd48f084011f1d506657e8700a78732649c2524b85e6492a994c317147e387c90684f7096220dc1c2848d084e4ca49e185ef28221dfa9e1c837062e161434a8613033a091c378927aa6531bec93d4a3f892628fa70fc317106e4cac5cd85dd0baa387c9e184dd0c221aac99493e3861200ba9e1d32b084e4ca418487530a2e02649c2d3c109d54ca6179835d27be4794410932912aa241c4cd896b1c12248a994d3df23ca208459691671b66258c9e189149c3f1cfc93d84dd0e86184251fc00708064f8a18bc8370b0a109c179835d147e02ac994837906fe506418b85d30b82176c9c2852f09e613c40178023039e07240d68e1f05ba0c4218bd419106e4ca41bc8a3f062e0bcca0e9399276a153c9ab541d81560c449ee87730a7d3ebe7e289e71316277c4dd8faf0e693f1638088cf15a21cd44c789bf1832) (ReplayFast.packedGroup 6 0x1bec68554819a8e14dc3a0904b0c26073401753aba7564e7c1b188d12302256c9c18b250afd4dc6a169370a67f4cd438088d1164a2be498c8577267d51ae35881250b794dc69fe835d28d64dc2a3fc103048151f64479444a8f72514a3cc94d28ef250ca3acc9b129151ce64d8976a8e3090c0a88246a8df266c64d8996a8a35144380546b884e0e2c2e89424a6e34ff41ae9371173212c4906934d28d60d8c9cf895b12be25842af8f54a8d717a4955935b001623541259446a557085c95580fd28d551b62278cc6a8d706741235371a7fa17c41e385e906ba1bec9ad86f528d61ac43578a61198e13ac01b800b042e4dc2a35c6fb26b61bd498a800b04324dc66d88db326e2517e4688af9274225329fed42d27f9503e2918940a7fb0d749fe8427269a0e2c7e285c9281e0d8c4b1895b12024e0c48e895d04aa517aa34c2b1050948c69188612a8cf05d430b545b80da01dca2d54659b6e3232a31c523191951864be8bc312dd517e3818a7d158951760b8802ea8b7516c011544996ee17b43498610a7fb51242138f4107160f4c45f8695173248349fe853709b236ac01753fda8920a2434a8b99241a39d425890130de24ff46b9545b9cea002aa2cd31f048d515e4e98bb3131951565198f1a999f333c48d5453936e50d459b5449a6f25122a23d4470e055146468944f964a5112a26cda10e0527de4fb891aa8930d74a244d7b939627744f48d7b289728145d85445a88a250aa24c94b0e02511e4688b2512862534a22c9471b3e35d2a21c95b05ee25c2a20c96505ee25eaa1cc68118c54bb64b1897905ee4bb2a1ac95f05ee25d2a16c48d173150a60768932a6f313dc5cc534d89da2e627d7c6250d6a397653588d726f21c044b14d4d884e0e2a66bc9c9131a274c4f2839b2486335a52fd3510e422ec466943179b66252a144c35d05e6109c18b82891a9a124c1a98351243a4f8472e858506f20dfc2e985c114be14447d7801d269a00bc18a8765059a145c29784eb08ae0a5422c81ad03b6253c9f98733182650a29f9d3f30cee19c44e654298e6623dc63b86c9139e26245b189d6a7e7273c34089d6a7634c5c61b9330a69b0bcc98282a3051a0b642758519129a1c8447091e595a237627d7c49305e62944011807309e64ec42754f33982a25a272ec3171a9a487424993e106a20d4c004828905e60d7472e84ed09ee0ddc8f2933514be4d340178f330df24da437a84551f5d4d3699a82f303ae074c7508f32a3cb0c5c1448d4d0926397490684b1243a4f8400485e10eaa4d3418a82cd23ca2c3c08793d184c6090a8f2ce5d241a0c5c1448d4d092648749f08755269a0c540ff91e526cd4d362f081c926ce4cde58791e49cbb0c5c6a6921d09264f841a98289084e0d741c785df0bca17342498a5f266e0bcc9a68e5ca6df14bc22b4e5da66a39729a6c76505b20c549828b0f26cd4cde1798a51004601cc99b84ea94bf124c52f86f726c935361448317084e1d246a6934d0b0a17042ed8ebb091a483475e9420a69b353421382890e920c5c7a0838d071648341e985cd269a50825a9cb5300154d36185830d2851353621382890e920c5c6a685850bb63aec24684b1241a4f8475e934d062a0b34524936f09c24f429b7c48d0b8229249068315059a13b42ec847d075e4dbc26d93d1853e05cc9fd536f8a224a9a9a6c3170512109c3a48d4d0b0a176c75d848d241a3af4276934c9f5f0a4c2754ebd86160c1437b82092871353621382890e920c5c1ae838d0716123427684f7241a17942e68d4d19924cd41798bd911e64cbc9e889e89cbb4f444a64d4d86160c1437b820928721bd4587c21528691d262e985df07150a2618b842705e61d24249835306a248749f08ebd0b0a0de41448a5109e20b64982802f161e11f46a6877d066606b414a84eb0a323eba6a6ca5f0e86115a587c749062e124c90e93e11d7a16141448a5105b24c143b4874f06290a263a48ebd06fe0de42c28317092648749f0835106a6109c1ae8d4d27e613cc0119441257e2c3c37e86f505260a24275930526dd2c3e00384f30046124c17985c5161e4c14017852f285a13ac22c829321de3972a16c52f09d6115c149942ca60b073c0e481ac961f0bcc146909f09d636c46d98519161e4ada72ecdb11b664adc46888d7119e2b744218ad10e6639743389304a88313cc2498007060a297c275828d0526297487792a5285e27f446888d716422be453b94131fce5022a1fc61f12ed4fce24982f30a2e01cc275851914be3eba6a6cebd0b0a0c5c3a48353084e353427980230a9e124c2758295051a1b826a6cebd0b7e109c18b874906a60d44249921d27c20dfc6a685d706f21614179851700e6027c2758d8f0a32253c39a88f5164236cc9cc4d4d89260c2c6a6802f088e11c49dec4eb0132145a75ec3170e92124c90e93e106a20d4c21382f306ba3af4a1f84ed09ee0ddc99a847d0bce4ef49f992e326b61c04468852315f21c744de521d86a6124c30b932b14020a5427580ab243950fe75e835d287b4f5ca1e899513362f6c4cc543da7ae4f6488589d917b6277aa16c5a30de94ef6185802f0a6a1abc22b535b938e27642af935aa5e315dc5358b2511d222e436389e11762275a974d33527ae15dc9ec4a5f8616297a75ec74906a60c5c75e920d257a1d2475e84f706a2))) (q (q (ReplayFast.packedGroup 6 0xbc9e193109e5b519c9884f0589b21d2ca3686ad0c1e08240d64ee9a6222512768cca11731342e24088909a1322e43634ca184d617645cd4b3392a625644ae8955297a2582135c26b06ba252c27b952484d7109c782858504d616fc2e185c5173612c42768d091a16258c5998ca106c52cce4c589df1376119c4f3896312f20bdc4dd8b33208d342e6848f0504d616fc2e18b9b09da12c42e284270b0a342ca9a8363271e254c4ac90bd12c1342e2df85c5273e13b42e288df0e02234457c8c4329b13426782826b0b7e170c5cd84ed0962109c2c282890df61dfc6858ee912c627944ef898b137632844ec926308ce24c430f88e91da231dc28c8d089dd30a241358f050b862e6c68585bf09da1dfc90684b10b8a109c2c28f2d0e02234446b8af910863ba49d094851756257a774c35d122e278477489bc9a171bec68591678d4a2372796c48d27664aac005426ba2ce109c7828585250217542eb8b9b096213b41358f2d12c554e65f489d89e5b26ec48a89e713ca0d8c650897916063cb44764ca1a76632845535197a32e2c0a135c4ed241a061c38088d1119e236457c8ad1110609aca9a8363271e254c4b2895912ba1c845e185232a6f1a3422e426b8e02234457c826b11bf25944f4891712f6237c4de5281a502252aa63cb0316f6318a940d167084e3c142c2835d298e2e6c2f784b109da4a02a62c67718c54a06380928111a2235ca0894c4a5031c0446888d715f2210c63a8c43250254caa63c4270b0a0d741c285dd298d4e7e6db870311a22be4a99939ea98f4a8ca6393d30f2654aca9a803d0e02234456e84a3127954d67eb8aa6aa57442c4b554c7a216486250ec981136a26dc48589270aca28728b3c94b1e0a54ac8b384b10b0a531c2eb875d129a1c044688af904d7310ca9982470492086413554c79e0a54ac8b383850962109c1ae85ef0efe504438088d111ae531657c884318ea521439094c50562531a63ac9d313c226f463a898caa671c84a98d3ff29662472a97d5292825459e213858506ba145ca9889e5133a2ffc65288e72a5e459aa98d3d30e024a8c4688add15f23104a5b952f9fae2b5aa95c35d2a561d7c276899d13ca258c4bc952da34e2c0aa95c4ed06ba5492591c8e71b6e2c8aa94c7210e3a334c30f952792c22c0c4bb5525a21624f2a83d50711cd548e0078e22a2c7235c340856522c5548638088cf15a2547e6778936a16b2d842cf80270ad242d2a8eceef1cf61cc2a8dcbf1073624eaa1cc9b512b250e44b74f2592be276c4db89751e4a2442a75d4eb13cd287612a8a1caa33254c17b8968a5cb545c972870113b2262c18e899caa2f23444678add15a21cc4a8a868117fe265aa8acbff1331544e8bb89daaa231cd4a1a868129d1543e30f86c6aa1b0b748a4550b807a091aa84c8f52a0f2c844fe550592a2540e509891caa031c04a7fcad31b0953f625d8c22a9f730cc4ac54f992c2303449754f792be303449654f5929e33b449b54eb92c653ac9cc54f393ce27744ea87010aca235c53b8bcca9e31cc4a77c94529db1a044a352e7a9c24b9aa75c2f712f153a64ae82f712e5539e4678ad129cb503c6bf54e3a576279a9dad3b513cd538624089a0a9bf528439854dda8c2318c5e18958a9b71aa401754d99fae488aa6bcc63126d53560f981aca02f100480b54d385ee534629189589cf739ec4bb54cf97862502a66d4cb2942253aa65c731129d532604b8c98936327344c38e1b1361531e4a9895918ea2572a62c921124e31d449554c391ae210ca558948a983241c710896aa97f264c582892682db0a1414181bb02d952f6233839b17fe2b7c1dd54bb8736167aa5cc70111ae210ca5554b797fe248aa5ad3c3004552ce15d8950a963252ca57c93b129225146178946a95724ec4a08467295509ae650826aa95b24ec5d98944a95724ec4d88944a953265c5d9897ea94f48c4a52949f00455296038800aa947010c5c054818d5a00ba782d3791e09497687185770c6649740785343a6862432a37c02f1b2a002aa16c8cf13f94ff613888cc9e0b50b4782537184c20912782d34d1e094b864ca946f133d415e30881d10c2d3c169fe835d20ae5204970851926e24d6438088d11e0a2c9462394a1928a19dc4a44f0591a2233c5928ad10e62311e4e58f05188d52460b894910015527e9e1802ea6e34ff49b890572902179c97083c707a622fc5cc8537241a527626c802f29371ab46d5549182420372a47c99f160a24ca970d3fd20ae520497093590bce45ec1c084b1241a52447eb948ea9234d64a4889e113a626f44f486770a46319aa4cc0f701b9525e4b28cef13d1525601486baa5c34ff49b890572902179c8bd838107aa0a241ae84f909624834a0692e10de2523ca49c94d281a524638088d115f2521aa47c103048e2a9c15189fd291b2344a45caf929131c844a65487a90a3574641895aa90b2584620892ea7871ab40b88612a5c31dfc0fd874b0d5a503437a927b290e4f0c0058037025e02b419d815501be1c044688b2515f2521497089c90aba274aa42d48512b635744e25485a1c615fc2ae9484a90f07ec06d80f701b206b419a8154a90b18bc4e754818ba2353282bd37127fa0a241ae85f10bd20f1c5cc84b1241a415c9d5d4812905415e2f493ab2556002c10c8d610b46184c0ce9056a907) (ReplayFast.packedGroup 6 0x27a44bd82511919569ea9988e711c22c8456887012b4b1cc44f355a3851209ac21384db2126135ca1855a1a41a291eacf8a471eed567e10d817305415656aca8932ab3b300c48b4ee99dd22522ac5d3352b162782acdc4550d7156662979558ab2f085437a5595931a267c48b880113914a7e45c929ea7274e4c4ba558b93b626344cf89c92b1626f2703c35100124da44a7956311ea23cc47c8af91106253470393350e39381e4a0835d06f226c44e78c151c0d564e99a88f511e6223c57c93751392564c4e25375a6ea35d44965593938624a4aa28970ab23187c4a3545982de17ac37c86f5051e2c3c0d681cb038e3a829bacd751caa244281cc987122224b481c899886fb16141be9363a45235040114f25a88e3c946c251999286253497f88f50e62251cabe9374a0bf157c4ed4d7785ba417c123806d00a1237e46f896313ca27644e392bb12f218948cc48df8e02237c46888cf164a2b44a29959126c635dc958505fa0be5162ac8d4431aee510272ec35d25c64e24a219441286a157c3128e5d0aed55ae1ae92e30a324e2457ed19b22c61c04ab58afcaad32b445b79511131e2754a708bb2a9ef31344a64faf9f5e334ca7b544792ce27a4ab482ab12f9409e813824b288e252aac7c1f7067a052c0ec5511aa221cc2ac6c61d2b17157c33890caab13248c07689069e0327644e389df0c3a3c02abcd579130d561e64686811289561637d946aaaff55fc370544f82de050c0ec82a3022a335eab0870111a2513c66b5583838e06b2ac0d09f053155fe58782989e0327644e389df1e0235d2aaac2cd1a815356885899a9a8305bca6a48a38012043c28c833f06ba13340118187035a05840b7802f085a14bc9c492e32aaa24c44f289d9138e262c48a89bb0c4a157c72a888b1126223c45188831e3618147188d40aaab1c0446888cf16422c9456887310386555495689db130e26dc34788b11e35555638088cf15a21cc44688af92aaa270aabed1bd0d02274c15d8972aaf7261c5119578a6eb544c9ba557993322734aa0c4811765050e0b7814303595156664851906ba14bc971919b27121de4380916311a2235c467956b164a29dc568945525f21cc42bd80e723795146a28954128522722a77d4ef191955dea32873113b2262c4e893c591ea15949e25575938a272c97c91d7136551f64e689dd130e26dc4eb93f323ae2d8291dd23b26f23cd4a3e8946a73f4fcc9cf8730aae71a1451e5571a9da1cc2ab7ca490535328e65186169a0b086c682553f843654fa8b6d16d0c7d55b609081d8a69b3cc44688b25199251949a691bd0af603b44878681122155ae664870111a2235c46788d9164a29dc568888325f21cc42bb86b5038618ec4c3845d136d5156ab4877322c61c0446888d7119e2c8457c8a7716de1c7c97c86250c76261c4db839328a955a64e589dd2a2627a2ab3cf3111a22c94664934d25ea5596a14857aaac74fcc398556193b22794a8989c6a5cb4b949735549843605ccaa78299022a0b344a589f70e06234446b8b2115f229dcaa493f3128a4c3c4a3554993aa24d44ee89e92a924c3aaafc02f2abb01e415054498b92172ca24555b843a1bd2aacc533005d555e38088d1164a250c956d2ad1aea1894a1455558d1224a43d389c89a1f2fec3388d0eaaa7114422a85bcaaa3086c99d8127005d16a62d4800b2a9f05cc06e554d98be23fa60dd4131836523a8eac98713ae47544db4adfa2de2b7ca8a4a8d8c3e2a3468e554b98ea2d5ca09414382860762a14d429122d3eee4e4891712663eec4ed5549aa92278caa2897caa9319c47f38976aa8f1ecc2ff554585763472aa1c681143b2f0c50e50e993ae25d48748910aa7f05fc1504d0d84d60a2410a953f084e12c4906909f1a1a363a87fc987139a244487f916eaa8351444e492ad13b554fe13582150512109c5cc909f0b0a2c5c1238ad700f601428b1c9e513d2274c4ed898d22c61c02a9eccc9266a54d42bb8a6b164a23a445c8727122e274c4f089db12f654ee3378c02aa6b332499a89c1138a24344b889c30cde07a45ec8d08aa271ad45028be0a9ef27644ba891104b6544a9a6c9c7121a25c4975934ca9b3449c51e54bd913628d2a3ec8f511e6226c57c941317d234744e75415986e34729bcc9e913aa278c48c897d13ba4e543379256a6ab19c44a4533ba67600ba9a6c25b19194aae10a82cb21dd4a5e34a92969da3184482b86ba84d732849bc8ca104d64aac768531186c653dca7c895b120224744a8867124d53b461358ed1084e1d22966cf2529ba514c6c2868125a93b466508d4d04d61794796934d19424c841358ed10962483498886f10e224b340d382429e4b253447a88fb111e1e6c9aa8f24a69b32849a65403a8fa239a9fbc1d9005d4eb64a488ff1c1224e29d0c93727e633bc9cfc8f5128a26c6420889b128226c45f892cb108252aa9ced39d1341328613585851e5a3284258939f0ba613b42ed891b275a4e3a9cfd2cd26231234a0152cd8de21c441225281a5a2253c9f992cd29b93cb613592811e5a1704955c5cd1a994a063a6826a9e5b09ac796875525014a865028576a50325341ae894512924fdc4a14f2d84d61d6479650bda54223a2796c26b1da21bdc24686f50bb6174c2c28289282a0bac9068f05129a25244a28f2d043e00dc27585370a6a)) (q (ReplayFast.packedGroup 6 0x5dc9724afd89ee3da4276835d21d60d4c1bb8d731af6458c8cd870111a2235c4678af914ee2b4438e92f90c4a26dc2918afd166d43ae9068427051209ac9148a4905360a6403d90eaa62348a40bb8d05021e4a827b4c4f7241a123421382890b0a0e142eb837f04d634347b492a125ca458ca1886f105320a8c39088e725e7226c5908f3113a2279c4c592f713b14b96906861725bf138452352a183fe48a40d64f6986fe4834246842702e650c49b590929c67148c7194f258b8217341c74bd38ba6177c1c74adf932630544bf453da4520a7226bc3390a7a1d3426b4abf97fe12043764891920e26644ca896b24d6248a26bc53d0a6e14d414483390eae2afc26d84d9084e0d7426b8517014222441c785e50b9a00bc3ac90572a6a332499a8577112629ac3cc88e915be54a49f24adfaa6a4cd4664857714d623a414d82152a7a253499882bb176225d2448c3390a7a1d5c26b85370a6a2afc26c835d0b82176c2ec802f20ae552c56f893d27ce252226bc53d0a6a4df414483390eae2afc28c835d1122135c2e685cf27564cd43ac89431e4a2f4ca224f25937a263448b89e1223a25ea5e9c89314d6220c474871d1e5d135e55f853d1122483425883390a6e14d414486f709b6136426b835d1e4a3cb4003800906ee00bc37a85eb2936087c132810317a60922792d2bd06ba00bc0b7829d17a70a8c99a8cc9129a250c950872691230ce437b84d70a9f1bd41bf8a4904d514f655f833909b6109c144835d0a7a294427884f717a64d74004854f071e17942e6924b112206143b282091a17381c17481ad01be33244a18d0b1279381e988938e9123332428c8f770fc2082c4a2894f128624f42408e0525e622422a7c53d09ee2afc19c85c10a321764278935d24964e741ae939e8a7b2afc19c8519084e153c792935d1ed20e341c785cd0a7a492c7034f699e4a4d74213854f1e822afc19c920d17a600247b492df2b364da296fcf25241a2f4c1bb83391ed2173c2a78abf0a320a245008a2f202e19b40bb819d033214fc0528faf1147228c4f189bf1396263c4be911d1231228ea6e88f311f22be444188a29e5f4b7c4de48a391463cbc96fc98d182a2782797cf2f0e3a4604317919712ed3ebe38a833c9ed33c949068bd306ee153c55f851906ba14f47d78f68a54755d44e04bd389b60a245e94faf89b2280430a817704d53c962a78abf0672136428c842706ba13b4acc838f20ae17346bd8cc92ac62f64479454f957e0ce426c8519084e17042ec854f0a7a4d743088f251c0e0e22792c4db05120dfc9068bd3948e09aa55fc3390eaa0ce42e984270bbe0e3c27684f7241a17842e384db0a320a241ae95a9157e1dbc7924abf8a323ddc10a8d7b0ede466255ed4dd11ea23e4435889b110624ec4518f2b0a8e02dc4b948a3937a25648cb896e8d6b2e24ab1433991462af49ea835d287a2af435a84f114a2228c9ea95a306a214641ae858506f20ce429a8537005e2afc37d86b10b7a1cac0e69582957f2afc4dd899d13a2277c433898a957f442c4cd899912fe264c5e9899686731ad42788abd0efa4f5455e86b509e24d74acd835d0512109cad1800906a2228c1bc8abf030a161452882e3035a07ec19c85ef280a09043789278957f294426d90931502566c93c94b095030b645404abd957e1ad452888a327aa568c26d842705122af255fc74f0d692af628c835d157a0e3c2e485e3157e252c38088cf0ed22b44a88910b13412afe66482d9162e4b7c3b4934d12952af628c835d06f2175c2df8769157a55a4467870129d52af616c8b17157e4f7c55e958721fd1ad645193d506ba1ad46cdd2bf2546535438088d115ba2be462695148d6b109c451854f0a2e028404f93d52b46136c28c828906ba1ad43ae8d9b071e17242f195ad27b24f5c7d78b1725f5366e1ae85850bae16fcad68d9b25ca4c061388248a5cb4b3c954cba72a65366ead68d8f12961c04a9588d115ba2be45d694b68d6b0d7497395ad1b360e3c9ec93d70b921ad4a8b93009b370d741bc85bf25c9228e9ea95a306a20d741bf837709ee228c2f385f10a32335cac28a6091474f5427b88a32b460dfc27684f90a32109c1448d9b0eba3c064a5870111a22be452f89bd181e25ea72ec93113ca258c15895609b370ddc1bf835d2ad639742e58bf905ba366c81348a389ee568c1bf837727aa0d4426d842705120d7484988a30bce17c428c8cd728d6298266bd33525c64aa45d48f0091470a2426d920d1eee085427b95a306fe0ddc9ea835d11462984351875d03ea05bc0ec829d022a0a8ca2a85cb19ad51564a39557126227944e38979122a18945f093899ede239a451d5a30512136c213909309da13dc1bb837f27aa0d44004851906ba4e24451802915fa172ca2a4afd95fa4b8aa2ac5ed02521b442de48a389da13dc213853f114648a43bc48a389ee1afc14484db241a3ddc10a84f92b460ddc1bf93d5084e0a740cc94550b26172c45153d5ab4613641ae8a01202e415c336802f2b564f52ad9c35d0efa0cf412595af2b634adc4f355af991a252a9eac5370a324b9c39888f5194a2c849ea55ada5462792ad5c4d920ae405c01785372b3213dc3ba95a989b235ca79ecf3d13ca32344f44f3d9e7a259c4be8d839b062c0a79ecd85191a23d44c58f3d13a1569ead389e51266) (ReplayFast.packedGroup 6 0x3f121bec54f0b0a0c5c26b842705120d741be85db0bb23aec9d3800709260d44275809900f2008c95e8b570aae13c44a2894f128226c429188f51afd155e04c85110046145c863922926c600bc22b84590aae3ebc4a481db183643ac36486cb27e64e52875c8bb1172210457c8c4d22dd431e28880090256431c22b802f02de07640ed894d276234f4473889b27260aec9bc894927e6564467d50c788b2252460d93b11a7a239c474889b18ee4e4c15d937927e65644362437d8a9e161418b84d7084e0a241be8a5109fa13c43be936321d60f1c1e98379233614448638f2d86f22fcc79650eba74e0e2423e92bd09260d4428884eb08ae2a0a1bec4d7084e0a241be802300e6028414d86f3043608749644b238806002a1bec54f09ae0a241be83c707a60de48cd85111646431e22b84dd1a1b13849724b238512153c1be8379233634342ee801d062e161426b842706ba2fccad68b2326c63cb601780792b3e002a591d357164634f21bec317084e007428b854f09ae0a241ae93a707124af400384930a224b94796807906fa3f1695f95ad254a54ac69e825118510df61a8801d06fa00bc2aa84569a7b1c8438e93310da60aeca1f454f862e135c21382890ba6175c2ea854f274e0e24809800906a2424c9ce812b013201e401780230d4607d469e454f8b0a0c5c26b84270baa4e9c1c4800709260d44275809900f2008c796854f05b21b7c3688f3d0dc13cb62c28b5780a2363a407c89914ee2be446b8f3112622eb44bc46d3925a2eb44ba454f862e17549d3842709ae0e2424984eb0132008c95e85d70b0a0d74ad6854f0da619b440789d115fb442c4cb480f901e226453b8add11ae3cc49e74a47a0ea2342407c6e316c6262c885897e8dc7276488589988da70c5c21384d7092613ac04c8517004601e41a882890da61b8c017816f03b206b408a82a30e42239c44d8b211e622744a9c89e68dc711c49b746d38dc607d4953454f884e1dcc28b431789ae0a241ae848d09f212c490684f709da0c5c36986f720261d2c38a87590cda153c5238f2d000e0d4c1bb84eb0dea17ac030807d041600ac01486b7145e00540b0819d0332066c1248155022a203c4c689d3139231845ab8c74901f2bf47e289cf12e624ac4ae82bb101e3f827e2d11911322dae57c953295fb24a44ad9351101f203ca344a47862e135c2a786d305121bdc3a5866d202613b427b920d091a2bf41bb8a4700f647249b34afd86ba2ddc2758ca3266a2bf44c689d3218e272257eccc917b24a7a2a7c6d3062e1bdc246854e8e93040c12246d389ae1d2427686d309ee13e4246835d15fa09ac003835306ee13ac03e802b1da233249688b6b1eaa4a8a57ec74909da1b4c27b828906ba2bf46648d7b17b223cc96b956295fb48348758177145d1d2618b84ed0da613dc90684f9091a135c21382890b0a176c2ec837f08fa09ac8cd851125ca01ec2708079075e4b443a4845700164d8c0b7821b26760a6408a82a3128a48ec39092d311ce52f44a347498a220ebc95346d3862e109c2e985df0bc213b427b920d09620a241ae86d30e921dbc96694468e931dbc55e8749129d2af66c78215033656023a4c943129a4bfc8cc88e70a462ec44db46d3862e174c2ef8b77091a135c2758061084e17843a484ed09ee48342588289140228bc82b92bd0cda1a5c3698161033a066c01780a31f5e2bf41238fc5137a27a42918abc9f8b082c57e90b11cb93da6a6e937d28c1397639088e115a2201ca6e828512cd2bf698d938f2a662deca6e431789ee109c144835d062e2bf42f3837704d64beca124afd95fa0c5c27b920d096213e424684d705120d7480986f11f8a001c004835306ee13ac2f68f6900fa00a49cf81851cba040c9b88247054655849d5c701242b234457c8a5f1299397666485ed03fa0d743ae82eb1cba06b406f9214a73f1a545004f698512135c57e8427062e3d047e28353273a48341bb85ed03fa404c24684eb0de213dc1ae92bd00f23da401786a3289d4e76350934d8dbe115a7e2cafd0512135c80986f1084e0c5c27b920d06ba09ac6868fc5212601ec27092bd001605cc14c82a328a2558218bc4ed09ee483424684d7084e0a241ae838506fe09ac18b92fb2a964b94a17807b0e02234457c800b043605cc6218298a5f713b427b920d02ee4af427092df8a7a1dfa18bc4f706fe34341c2828915fa09ac2c2920d09ae109c1ae90130bae1bc4849807b09c24af4005817301ba0a6408a82a3062e234446b8af9108629dc8b78721131a274c1cd85650b392bf627b828906ba2bf496f85e706ee09ac8759424a5bf2bf427b920d091a135c144858506fe09ac686919b2a924dac972519ba5be4af27b4d22905321b7c3688f3d82de4a9a57ec4f71ed213b490684b1084e0d7457e92fb06ee3cf46648d7b22c6466c38088d111ae233c57c8a7715a2297c38e92f90c4a438c4db897501be2f0c5d68d8f23793cf61a98a01145e4af4336819d03364d34124824b1e7a538c4fe88d1119e2be4568949729ba5184390937d8556259a9a6d5a729c61c0446888cf15f22b44a9994dd13d14bee57e84f71ed213b4906848d09ae109c144835d04d634347e290eb199235ec972807b0016086c0b9829905465584ab38f312562234459292fb2ac94b96275959f1eee08749c350eba41a))))) (q (q (q (ReplayFast.packedGroup 6 0xdf41748b98878f0a240a184d703e2520c37d874b28da1abc8098e7f06ba0f1c135837f1b350f1e2e1837d17360ba624682e886fb124c174c02f00f213aa0f8c14303e213dc2138557071e17442e484f106fa09ac27e849309ae0d4c275800700fa028c528828906ba50f4a028a01145e0ba433681990efa0cf412595b1078e56ba2abc1f109ee13c40a1837d04d60d4427e849309ae0d4c275800700fa028c014802b00122944213828906ba16142df85c5280a0ba43be8d770de249e433686b9145e0664ad983c7aa4a538a1bec1f109ee29440a1842706ba0df4176838f257a0f1a1bec1f114a213dc27884fd0286109c1ae85850b7e170c2e293a707121df495e800725561b8c60d894b1b6636c495b88d1119e2b745688bef297d07c60a184d705120aa41be826b0aae51240f884ed0ee9155e213849306a613ac04c800700fa028c1ae85a909da4b8c2ab85cb17f2237c16e90268b530d741c783c78b9250f21bec4d705120df4246920d1a1a0df415484ed241a0d741e392bd0aaf4fac37486e726b635ec66b92d325624a3c64189da878f0df424684d709d601e40a1842705523d04144920d09622af41ae94490b92172c6a68009021e0f1c9148d41005e1a749a643d5911e21fa1e3c94b0e0223445928af912864ab436989da86fb0aa42138c8a862f4cd45d442a989ae0a240f8848d241a0dfc1358d0d03e2050c1bf826b091a48342c284d709d601ec8e485a90de907c61ae8bd882870f1c0a1874d078e050c3b284d7062e109c1be838f071a124c2f28bd305da13ac27884fd14a20024003835d03e201f401580291da208240c28d0a83e30c5c213837d071a124c0a183c705da29441ae92bd19924d9c1058abf1279050e18b837d05da109c1c6849309ae0f1c275806114a2061c27884fd0012001c1c783d506ba050c0f8807d00521d3c2f4943d140228bc0b0819903361d4c531820b0cda04c460d8557044204bc0aa824b12964f6460d93d70cda4f4c4fe952b15fa23442ae917f159a20242bd86310186497415482848aaf4f642ab899d12f224c47bf89628aaf4f4ca95870111a2235c46d8add0ffa31dc53b879b297e396457e855d0b32446408a81550496442c49182a5181e2f3c8038f4c83e34af43a7943c82870c5c1be82ed084e0e3424984d7078e13ac27e800706ba050c03e802b03e23b44a1e41f1862e0df41768427071a124c26b83c709d6001c27e814300fa00a42788a511ae60e3c2f1838d00120d74664818527ae07c417486e101be4f6a0f8d3f9259d050e18b837d05da109c1c6849309ae0f1c2758a5126a63d0414482d9257a01e42ab85e90a22115c01781f10285155e18b837d05da109c1c6849309ae0f1c275807914a20b641c793531e820a242f1855697b324f4885894a8aaf1b4479e957e878f109c18b837d071a124c26b83c70aae1d5c8bd45578aae0c5c213837d078e2f4c1c68493000e0bb426b835d22f613ac279807d00563b443b8894d2806297a2abc317084e0df41c783c70bca2f4c1c6849326a60bb47a084d705120d748bd84eb09e601e401192bd0a22115c017816f0ee2144499a8cc91af62f649f98ec7113222e42cd811503b2076c97886c713890f1e18b837d084e0e3424984d706ba45ec2ab8ca10eb61d7cad683c72819155e213831706fa0e3424984d722f613cc17684eb000e0d74650807d0056155c6b98ed08aaf33249748d7b0ee6155c9764ca1884e0c5c1be8c8b85da0e3424984d722f613cc01192bd06ba56b49eb94448a9f25e415d893086fb153c645874d191613c418b837d19420de426b84930a9e13f41a984eb084e2f4c3b285db000e01f40148209001200ac528858506ba3b440c281ad05d24e849c74d2f8a46264a645c54f06fa32841a98493062e135c2138c8b0eae4ef2645c42709ae0c5c1be8ca109260d4c1bc854f17a6001c275809900fa145c0158ed10ee2253c4a6952927e6239c470889b15a2535c9c9454f86fa32841bc831706ba153c2788c8b0e9e306ca5c894a99170df465080070a9e13f41a9849309ae13ac03e8029005613c45288379001216142138f2d0efa0c5c2a7837d19421614004835314a2001c27e849309ae13ac03e80290dfa34bc2c28185084e322c3704f2d8ed20b8c2f78ed103f6416a782cced129d153e1be8ca106a6124c18b84d7084e13ac04c85170a9e1d7c1ae894b0aaf0f1cad6454f86fa32841a9849309ae13ac003809900fa00a4015842700460c5c1bc80090b0a0d742a785ef1da206149da942f2b5a4fcc9e994c72a5607ec63f81ac8a9f0df465083530926135c18b83790b0a34bc2758099084e145c1ae87732b5a53ac1e3d3d30f2654aa1bec585062e135c213837d078e176475d8757274e124c3a693bc878f0df42a785850512155c528875305b23f142ee83c7248a4af43788f04878f0a242ab8a5107a6135c97284e1078d0f4e37984df1eed0f1e1be8fc506f2155c26b84eb00f647241e983c714a20b6426b84270512298c14c845702de3cb27e2c55714a2153c18b93a7257a52c260dd4d513bd26c64c9846712fd155e1be854f062e135c213828906ba155c1bc8d9b1362145c03980a120ce424c14d874b0de646ca4d8c4f32336008a2abc37d0a9e161418b84d7084e0d749d38389000e124c27580990046145c95e8b570ebe) (q (ReplayFast.packedGroup 6 0x2eb449c45118baa084c0f8858f0a220424080886320370a8c80d502794aa1bd280dc94b291a1c027bfc39b1319218e10a8abf00f6137c27086f50e7e0a640c1802d1efe002a288c75d0eb6175c44485110216483410d8d51053e0a6426f88628a23175c444875b034e03fc40785111ed2123439f874506160c3400586f5005e3f9e14983fd09d5144644482e909b60a643789012842707c410985110b1e359c7e082a91f8b2944a10919a9f83175c3688f379112184a288c21303e2163c28886df820a2942288c21303e2163c36f85ef1f82163c6b388890a22042c0d38f6909e21df400588890216069c7b48493141e3cdc686c303060200ba36fc94f04261d9c2ea8d0d03e2084c2c786df1f8303fc5284b0995a22c2496a9025286d1b7e2eb821303e2163c6b387691b6e222408581a71ed21b7c28c94ee9ed308748704d678212294236fc1f10426163c3b387690baa175c27b86df0da2002c2498f31119e2b4446b8a770216069c6db888901be3da479b82f31ace3dfc270829f04163cc44678ad111a21ff46db8733182e46f27bfc3b106b53cde08581a111120ba403c8f369ed30ff422b839117b2273496a95868553124c7a042138552084c7b4901709b23b427b4c2a904263da42498495283a10042748a5502fe54fc309932b0d753da60f882130552163c7a08f7f283a3da41fd840102fe03fc30980230d764cac8334f7f843a01ec54684eb28420fec8db80229ed307c40058f4188060d6c30884531da10aa610982a927513cf64ee89e3219a2342531cb7d0e650aa615481f114c52c3e10a807b161d3cb6082920c85530aa42ee8213296135de4ed8c2313c12a3603d8f77053613ac9068e5d0142107428b42a984262a340f882a900f2163c44482e904360a82546d3f31aee252a154cdb503e2084c2f78f2d0216086c060888927e609cc14c82a31e7a274448a89df13ca276468e861f0aca239c4708cfb151a226c56881e503be05ac15495630fce3d1a79ec2a31cba4fcca0c89171266095496c8c8c9e5b22249f985110342069c07f8f2d12953cde09593f69e5b35dc14c86f3043a04ac0ec802f141f283c0054db583e2163a6bbc2f31b6a1cca109c213129d0ba644482e90215084e4a581f10426298e2c78101042a2954957421384263b1c6cd85d703e21c042c788890c26185c3368ad505e60fec444802f00f235dc5318f25a0ce145a781ca4905313b1e34c8fc09cbb13bc8e64e3ba33a042a6cdc401203535de03c82e9239d35061608f0298370b0439044d7a41a1c840c3845c8427253c26b82130baa175c0f88c1b0aae483260dcc1b1a1b27444c589d91376342e34093c51785306e8b1870111a2233c57c8ad11836273449592d519af1cc43d3c6890f4d306e38088cf16de2b4446b8a771836261c48889b70a460e6c1568bb307261b9c7cf4ca38d1a1e0a650c215091a001403d804b161e13d40848d8e97f33ddc9064a63853a069c90644d789da084a18ec7b50fb2388a109c5d50bae07c426b8213063a1bf44a7821517f212545314c8b8202295218ec31d1342279c49a94e118210c768ac831d0e02233c5b78c1b136e148cabc4c1b8e02233c568954297f3252c4a28701119e2b445fc82f3204a251a5fcc8d714ee285c03d807309c24aac080800b06b60e445eccbf1128d2e6e1fe802e901f00848c1421389ae17542eb8273101e08845cd89d5134227744f3891929e6263c4be92e70aca096c08b921106be084a5cdc4d70baa2e6c4e8831d933a262c4ec94e306392e6e2eb85d509ae1c044688af9101e08548b181f10e420a8c37e8b9b14c52f4e56b90ee97370854002807b0aae2afa407d163101e279c49a897d143b291c380480f901e456450e89d929c61a04abb4a1da2b23cc44678ad1143a1cbc340957a961f13ac20e909f157f2c5c14f81cf0305298e37a858f0926237e080800a901f4e645d38db71e62234446b88cf11b62c8456e8a7715a22dbc3cd880f1ace27544ee891929e6263c4f4893529c225f488485651576046450991070f0643943d248a3961a28f2407d38d0e6646f440790251fce274a407cfe713b51b860d382f08b5301ec50b44d78ee617548b181f10bae175427784f30046135c2abc1090b1d135e97988e70da61c844a7880f2afa3cda174c1a705390aa64e88bf113b10a2613188cc83e3109c0a181f10b82135c79284f70b9e171c37c828906ba0ba42ab94830e961d6433693350b52276c48b89e1139225ec0f482a88b53500ca944557828607c42e685cf084e3c9427c848d0b822ddc26b84eb05d20e2c003807d014600a401586f90dea082c03080091e8213b427b920d0b8e0a242ab8a01145e19b40b0819d03323ebc45192d325b239747b488f315f21c7431793508aaf171c1e3c6b926d10ba60a181f10df2109c792848d0b82173437a8b7709ae13ac1c5800909da13dc90684b11e82173c2e3828906ba328ca2c8abd161e0a3c14b933526d20df40d6866d0d5e076c6bd826b0e3a276c4e482a98abe4bc2135c8e711d2223c63b93751c7507c60a184d705120d740f894830df6404c13584f7055250f2135c2890286135c0f894830df61d2ca3686af202639fc21383c705d209ac0038009092600bc0c284eb00da008c2ab84ed06ee1bd43bf85f103f6087c08182dd0359155e1ae8d9a85d3) (ReplayFast.packedGroup 6 0x4b342789436a5e7439443c52cda5de23444678ad125994bbe5f38910a59b276c48892ef164a266496b88d714ee449c76e8af915ba4b34978cb1925cf28249728a3aa59b26645928edd15f22b7496692e59f8e1c8296bc36f0c7215da966c9990e5e16647a6836f0dc51ede3db8944a22f02d42a648ab88723f423dbc1bd0426332434088ab0f6e445c646919f122e1da412e8902a22f445c3b4890304ba48663408703159a234446b88cf14ee2b445f89025087a0be401387db023a12d40658870a22f4bb448b47b79992097c3db4a89964a2be488b47b78d0208843818acd191a234446b88cf14ee2b445f89025022e04643408f471512318c25a87b6951310f43d98119004e206417e84b510e209f46ea8349151122ae109890d04be1a04664870311ae29dc96641bd8426332435f92190e3606f44e189cd125a244427b8999002f03b412a870311a22c942bd83671f72105c46b8a7716023a2496b868b04aa1e0c455863f002e410a96bc0ed04aa1c0c4688b250af60d9c12a870311ae29dc2cc859b191a10f46ea41bd8426486466481bd121e24ac4e08fb90c5213dc4cb87691256243c12a89c101da25cc38188d10ffa2c9496b86871bce011415c8232a5af32343b392d4837b48643b481bca59b2fc494491299d6a3e02805cbf1087a2fa438188d1119e2c943fe8ad10d662f7481281bf1e9a009c7379128837b486410984f71e62235c53b8be9119e2b4481281bf0d0251945f888d10f661ff45928db71992133480581bd11fa247c4918f471d6a0bdc40187b78f6e21c20dec1bf087a1acc0de89070f06009c5ee87a50fb6011481d811c837b1acc0df843d037a3ee407692cca433084c90c831925ae274c4e489db122e4ddc49982550e06323456688d7119e046453b8ad125ce2fc296bd2190632084c66485ed076a4b5c24c92e5138624b44888fb904aa18ec31c870311a2233c5928af916de4bd49778d2b003620344198370a5df148c27689b6a5d31c0c46b8a77191a16647a38341105e0dc2972ccc925ca332497492eda49e2e92974c681121a24a412a8703191a235c4678a7715a22fc494492e7a04a10f40de8b68a5af332496b89c3125a24444cc82551f721c0c31d863911a22c9497a83672422083c86e8a2aa5cb243c49592ef1381402e48689950e02120446b88cf161a29dc5f4900b17e14b8e07690dea5af36cc468924f12854b367a3857b0c4e1f9c425834103720fb4544524f95f22ec290cc2131e6238ce4688b9795f2250c4a386df97622532206c021249d084e4a7840d239e38cc1098b970c92163c90c86df25994b3e4359540a59b258c964876b1ace0d8a90cd1cf081a2e5c324858f0dbe473c2068b970c92163c719821325921dac6b384f724320d8c48e930318214afe7c08598a547275c4db8e1b0d892e5e4a5840d239e4a8c95f8b97020e163a964c4f10ef94afe7198213081a4afc3b58da129ce1c0a95fd3f32a4149be4a488ff24de24e2951ce3304264a8c2ee94aea5474fcc6d98937119e2b449514213881a2e5c10952b7915223da719c40d239e194c7198d670b1d495e2919438a367226c5b0893a9c671034278865304261da42eb91cf23660d8c4b1895d12be25646db8e32a367194c7e0858e881b10344a7515b88063d047adc4eb01323e227acd4151ab130fe1559256881b10344a5480b820e3d6c2c7440da2b646cc40591cf187e177449b840d289939a62c18f58881b39a44a694a1119e2b4446b8a7718ee234457c87330e6223fc4a4894505f6103475a871d128a252430d86350b1e042408091e307f6008c04287a91e9a1e242b385989cd3253449b8e6928994abe876843d1176226c5f84e69a7e6234446b88cf15f21ecc63b8ad12ac645bc4a38949128a20dc2b28d1d21da39a261fd15b1016473c2f7894d020e30fc2c752ad906e253291dc09909d529ce3fe8af9229a2abc30d8a72a2b7456c38088d115f22534620891aa2b746cc49b4c2f92a625744b08c2f12bd2bc649b945f0e01202e8d991cf24761904405915b13d2259c2eb8641239e24d410682b10b1e279c48c893504aa037c578515b8b1e042408091e307f6100c011800b092a0864947480ba39e202c91d86410b1e04248d9810122b54aae9cd800aa54b125401d528f80e24e6a8add1e308061bf44724c6d892a31b2472ca5518da002a405d1b3247619042eb91cf11ca202c4f24c938f222164947480b9262258c10682b1122a06f440582530ffe29cc557480b901623d4140873302c2324a472d1b3247619042ea85d7239e4a9438088d115f223944e98c411255239638088d115f2239448b8c4111f9239638088e522b54a9e158820d0501456e46b88cf15aa29dc56881bd12420e6c5b082ad22b54a964a9895d1202247495288e58cda2392952c2550e06233c56882ad11ae29dc1cd915b16c13b3e08c8ecea5471ccc47f81bd12354a3e1de83bf082611b291dc94f0baa175c91d4e6985660ad413b8e691bc9497648892f712093e7e1af8f9ea477252ca2688d714ee2514a8d8946a39f16040a151cd91322d8a8d9d1b30425472614f91b79ed247228d9c94b233b186c8cc519b82fe002a8ccd0e10e01460e33b8944a2df4fcc3995159833e0a62875c42b0ccd3cf679e8702a1c3234457c90cd8e3a2532863d30b1765416e1ad800a90c7))) (q (q (ReplayFast.packedGroup 6 0x14649f391c902fe491c9fc851707f62d4a9fcc09f00e6002c9fbc21d0075472628c93e723924fdc28b51c980e602848e451bfa37e4fde1fd8616a7cf100c6cd8ec706f947768ee8022a7cb01cc27551bf842a46fc01153d3802e178c9d08e5d03fa4f4a9eac66d022a27dc56653d382ee28bc9ea93d2a7b7137495e53d3931a267c499836d27a631bc15186eb18b14f5663f93d3835a4f3e7b480f700154e8627793a1029a054c850539f85a607f49cf53a1a13e39749cfc177020606b29cccdf914554dbe6fc93578a8a28ec2188a08a66f27444ec93118d02467a930cda724c2002a6d3c21b1b4d4bce8518d0507f648a2546c21d15194ba617c92f49f7f1a2c1d08598802f005c4a54fbda1464daa75ac6391ea64b5a0decedd140a3e3200bd2ff002e13dc4a28017037a13b475a891712161c0446888d7119e2c84673935b14ee2b448938b4d147a061c9064eb5802e06f4276870111ae29dc9cd894d128223445928edd26b6233c5688b4d16423ef270ccf51147934be607895883bb085484f93b4837b005c27a84ed25aa06f400b81dd08d7191c90641dd802e13b40ee939e83ff234446b88cf15f24d6c53b8ad11f1a449c9ce41dd9c322f9c2ae82130bda06f400b84ed0d7e235c53b939b08d6077475a88d714ee4e6c46888d9110648340c392d916322be41da935b0e4207fc504878314762154047935683ff256415a8a3c83bb146491481dd0cda1ccc17993b5189629220eecd2f245248340ee931103fe4cda235c8d714ee4e6c4688b2511b2220c57c82130bda005c27683b50d7e3efc4bd896f1dba4d6c2928a090f0628ec42a846b0e42023c2a64fbf842617b40de801709da1afc9748fbf0e5e53727dfc25b25e612642f983b504b6235c53b939b11a24dbc4de92bf1f7d4dbe57c935b16064e744ac52fba13e085417993b4a5d3096c46b8a77273615744688b2515f2233c10985ed037a005c2768499076a4bec179872f0b3212d43fa820b276a427c96c8edd26b64ba49ce8ac501da249a97dc1bd002e1ccc3369295a41a38fe0bb86129a5f427c10a81dda41a05dc6978614802f25140ee8213037a17b471f8943076a1afc2788017120e1c0446888cf11b22c945688883121615743988b4d0d1a2fd200bc4f1002d399e20b8e3c802f005c49e4d2f89c20a7a00bc3b5002e1c044678ad10e621a3438088d111b22c944418d2e802f44544678ad1002d34be5a6855d0d7e399c5fac5450f062154235836f082a15da00bc7350aba1c6c2f986bf002e2fd46974e3f8426250c0ee8e3f122e241c2ae92951b424bea94ac25d0e063234468868b0d1a2be47c68efa9c7f4dbc0ee81bd2732267c4b5825f191a19b471f801f252938fe646868b0e06234457c935b164a3b744678ad10e6a4f144aa82f32742248c6958e3ea78b3c746f2539984be4dbc2ae81dd25f71c0c64688cf0d161a345688b6f25f54dbe9b79398a77b10c451053a98d1628f29ccc3190ef14dbe12f81bd042613bc0ee9399277a4dba9d0c2dd042a4ea450b53998d7e24f438183190aba234459288cf15a217cc39a93a11dba4e629dec70311ae29dc9cd855d119e2dbc5688b4d25f74bec39a53b585364ea614c807327194e8618c88d714ee4e6c2ae88d1119e2b442f98b4d0e6a3bec9ccd399002e24ca77dcaf926b64bd20eecefb03b94e7e291890aa57f236444188d1164a02dc88d854d082645fa7dfc8d714ee4e6c2ae8525141221cc41788d1164a236c3cd863f147645fc55480b506e20d042cc859d0e5e04cc1944d2f9a5e249a77dc4f1281d399e3b4896e9a5f0bcc17b8959042a491452841dda5fe34bc48789d317ce4b543b9897304b6234457c8f8d132e236c3cd88cf15a2235c5808add0a5a399c97381dd05f20ca439981c11df5399e4cb836f15f934be97f82130bda0ed435f8d2f122e399c48585250e02234446b88cf11b22be49ad8a7715a2220c38e91270c7628243c18a3b10aa3efa733c9070e02399c3b989029ccf233c56888d714ee449c468935b15f244247c68e669a5f1c0495f8d2f25fd4d5e235854c9a5f4b649ab8d2ea73b149497a4e6794764d4c73352bf97ce4bfc95f894ca73704643469118a7330bcca208215213e0a64682829b02ee04344f58246a5e7236c3cd88d1164a4bca95fd357257d4bc69a992f0a71b05dc011537982ee39d49b8ca2f00154afe468935b119e2b4446b8a77224e2c9476e92bf119e2b4458c8a0914764d8c9b7c77312d54d8e4688af922114afe2ae88d714ee3ad63978eb5257d4d6e57c8fd4a6af233c56888d1164a3b749a98b190aba4b5c46b8a77224e2be456e92e6a6a715744688b2525ae233c56888d714ee449c57c8add0e5e166421e92e6a5ff084c4a152ef89e24ac2966caf915ba265497393d90f6f105c38e41bd842606f43db89c312224b3497f92ef09ee233c56889db139a1cc43468b4d11a22c845928af91dba13b44db8ce7183b3f5451e414386ba30740a152ff922227344e18cc90e02233c56892ff0ed225d4777895f20ba085416b82f3215a1f849a6c07300f643bc98dc19b10214bfe38088cf15a226644ed88d1119e2dbc12f8b4d0e6a1cc43468af9164a3b7496b92f525f7484424084bd1033009c7c0881904220bf297bc71d19ce3b6c9098720a5eb442451e52cd8f6e273410989c31992) (ReplayFast.packedGroup 6 0x246c754cea9126d38665c48195108a1cc4336920d0c8e4a5257ec4ed032916a600b85e312750c6e91493b4832b17cc4228213002e178c266831b13a2271c4c589e5133a15741cc8195126210d4434899d2a82262a21ac36d0aba2c9457c8aab25ae3d4469580e70f4a1ea44248e4707e21e241ca834e832b27944ce85e31316065421a899d0aba258c2f1898b07322c9457c92d7239216a49e28734832b27942f1898b032a10d64349540832b178c4c5855d07320db45928af915564b5c2bb81950c3610d42d4d2cf11e910d639887350cda1a3417992f524c216a44bc431b8be6211410980170bc61afc18d8afd130a27044cb89d312561c0446888d7119e2c9456e8af910862b447a88d2b0e621cd40e18bf50f4a22c4347843f086a470a5facbe50dce441a57ec5e315fa2e364c189950e02233c5b7954095fb178ca06855d0bc61afc57e870111a2235c46788d916422c9457c935b14ee2b444419127169a2fd45c689931246339c70c4b8d95a22d349ad8af915ba2c942ae836d21ce2ee40ca8efb171a4bdc4934bf597ea25fa57ec5e30e02234446b88cf14ee2b448938b4d15fa24f4592935b15f22b742ae836d21ce2ee40ca8efb171a1dcc48f4b8d9a56039c3d28e470fea08a42504afd92422be49ad8f511a5628f218dc5f3108a084c00b85e30d7e0c6c57e89d3139226344cf8b8d12ca15741cc90e70e02065446788d915a2220c39a94411dbe1dcc43989bd1c6218fa57ec31b108a084c00b85e322922bf44c2895d0e02234446788d915f22b4444191c90e621cd40e194e90ee626d422e8720a29308842f1898312b61c0446888cf11b22c8457c8ad111061cd477794430ee626cc71892f695fb0c6c11088450aba2bf41cc91490e02234446b88cf11b22c8457c935b14ee2b4444191270e6a4bec4aa942fa3924f1297dc73526b62be4592855d177218ec77d92f722db4f144ac514995fa0c6c42284ef22da008c0428b890aba0e6439887350d1a1dcc8a489551dde25aa8a4c55d0e022344592935b177218ec6f29148a2db2e240c3855d07321cc439a868d0ee6452438088d115f24d6c9e2514992a21c0477d88d095fb157418d8221108a005c2f1895315fa2e24777877312d12bf64bf87011302234446788d91642465c75a8af915a2220c97b431b8426005c2f1831b131a267c38088d91106233c56889c9171a274c2ae90e7032a17cc42286bf07321cc497d868d137a38c48b6431b802e211410985e3063645244c2899706da2bf218dc2210e02234446788d916422be456888830e6a0bcc0ee840b09de26cc18d92f6a293211400b942f229224f297dc701119e2b4439a84ef25f545262ae8399042a0884873870101be234446b88cf11b22c845928af926b629dc56888831772449c39a863b05e63bec0ee92f709de25bc1659148a85f005c42285e30e0225fc2ae86bf11a2235c46788d9164a29dc5688883224e2d3439a82f303ba13bc5facbf5130150563598a051ea1473692791cc908b21144a5539f9ce2239a242c36d164a2b7424251418c8e4e7a651c5251e3a4f143d28ca30e652b3e0bb8f692829211610980170bc62114664914113824bac5678982a28321141098cc9002e178c09884cd2282274c4ed898d26ee1c04a01c8d111ae233c3d98a7715a22fa45f89025037e10f47a383950f6a212c3ec8bd1019204728a0c84522821c02978c2d3020608541205247925a0ac44af51c98c763c1a8a0c8d11d67493c4a34b8d971a491a422c213108a186c7598ba913913ace42286470c36005c2f1920d0e02234457c871d2805211642292f1042639749584b53a83a002a422d2f1002e178c9068b5328050a1e37588450186031488c872f0d1a0a1c14087ab01163aca5a9c70116a64bc446888d7119e2be453b8ad122823974390871d032e4722a0ecd9b2839450600b85e316a64bc472e822111a22be4390871d054650bc5818523228150de04f8ad702a2090a8a0cadd164a26d44c0899312de15741b6826122822aaa89fc0df227d496e004925aa85f18e44688add12a625544ac895d06da07fc251809124255076017869924614bc65a9821325e22724958870111a22be43b99350a5e34bc427692d916a64bc42768187002e507438088d111ae233c57c8a7715a24726390871d0c72509429291c918820ad4a6c892aa84b25646208926a39324748e4895ca83b040c38088d115f2310c610848d03fa07c42f1941d08060d6c6cd83b0a5e34bc4407541d9886505600580f781ee05d40d6540d931a267c499836d0e02234456e8b04a5e32e9c9785405880622ca978c0170bc62d4c0c392f1280726344cf93d586da442a978c77327a64bc438053d392ba2c0c4b952f1a5e24f069e08954a5e3235c53b88cf15a2449c4688add0e3a18e497853cf92a62c0c4b44b538426005c2f18b530c36191c906870111a22c9457c929925432724923c9d3131a267c1b6917e96a7084c5a980170a321c04923892925424ac29d0c3fb21454a864688af9139213bc72e93e702ee2eb439092a112e1491e9d092b096a714649f3801716a613b49068177273e491c4e9892b0e02234457c8021175a1c844b992a185464f3c9505247a41a4e7c0bb8021248e03dc10d8e7529324a849ea52478a3248340bb93e700163da41668778a39334aca6c4b53a7a6)) (q (ReplayFast.packedGroup 6 0x3f4457f884b1e8d20669f992f513360c6480546b5802e4b241098cc925fe07fc2f484f709f6294427886b527e604c490c8ec90e02234446b88cf14ee2b4459f8819167148669f98131149a4c4490c8319127a402c79acbb711ae233c53b8ad11e6a2cfa805c9d704ae2edc46b8c8d14ee402a90cd2190e02235c4678a7715a22cfc12b8f3512d64bbc4cc4f35982212d479a5311925e24b4380912b11a2037c3be87b303f64c42964d2ff03fe084c00b85e7076a17a409892c90f4324ac12b870311a2236456e87fd0f86095c27b8a5109e2265c0c389b50086304481d84a31006391c1b787a10f4a0044059805e903320646334ec9925e266c4b08bb704ae010c10688d1072a3b2456e82af1452128a964c55d25fe07fc10980170bd204c427b84fb14a21c0446888d7119e29dc56892c905c607ec99b867716722cfc40c8730959f05dc5178acea6b345f423d84490c21206621e84b510312b3e0fd8acea6a705dc7b45337925e266c12b8bb70086304446886eb15ba1ff41ca84a301be28a40d68bcf02ee2582994c1cd01ae04ba35ad2d50d694c460d68161152d4c3e3d98a96a4334fcc4e78977125e275c1289218a5ff07fc97c8213002e17a497dc26105c213dc52884fd02064ca297cc0170efa4bde27881fea5eb4fcc4e7897713ae097490cd21919194bbe90c8d06a5cf22cc90645a984ba25f20ffc94f002e084c9ac81ff0b5227144e086772562319a966d2cd0e0116a600b821326b21c04109801726b207fc2d492cd91a22be47b2894c8b5327844e789b925a6157438088d111ae233c5908af926b629dc5688ce70b523efca6c527f993626e20ffd2ff128a07fc4a648198e6621c40df80cb216d07fe27681ff002e084c9ac927f0e020c6446888d7119e29dc5688b6f224e1cd45a68c9b0aba4c2425e881910e149fe00b821326b21c0400b92bb04264d6446888d7119e2b7457c935b14ee2b44893927f119e2b444688af90aba1ccc2d49352a4ff157434585a925cd44160bf80dc83ff005c1099359220a07fc4e289c112e219dc958825d191907fe0ff89cf1906274a0ffc70124fe326c4bb89b90e0207fc607527f919e2b4496c94dea20b13b48824a47948e1c0a882c01704264d649669105139e27044e9892b24fe25ca882c01704264d6488292cd002e084c9ac92bb0aba1c0446b8a771f7e23444678ad109024bbc4f0897b126619dc59f8f4b0e661cc41cf8bc705f23d1a977c55d15f2326c9ad91270b524bd44bb52cd802e084c9ac92cd139e27044e98973259f097461c52cd802e084c9ac9105259a005c109935925761c0446888d7119e2b7457c8a7715a24b3c64d935b224e25844bb91c918c61a2c97352cf93c225eca628964a59b005c1099359259e44164e289c912e219dc4ca84810e02234446b88cf18ee2b4458691050e660be496652cf8426005c9ac85e90e02234456e92bb042a13bc72e8827213e040ca8552bb9336326c4cf52958c8a4e82930c10d01a646fa8e1ca3d016a28842a64017802e253a8b6c21b2a9d3b7e10d829e971b343414d41cf839e0a6a439c20d0fe921160d4909a893705bc14c448591a24c2c4384395964a1ff424d887085b309840818154802f005c4a54287a7de341a0cacb8918c5005e10980170bc6065416c8cc90262133427d8a5109e213dc0c3870111ae29dc1ca92f9119e2b4438d81310d7e13344a282871a0e1cd45a68987136e26644af88451dbd0a1e6f2916d11ae29dc468836d21ce31bc5c68809136e257c439852504420a1a1cac701119e2b4446b8a7711a21ecc6648273090a27049758983138626cc399930f0b32341c29281bf072a3d1c3f3884b17b306e45e8448591b2220c4678ad111a22b749308bd91a0e261c4db89991c620db487384850946037c8e1892ca4c32b745928985139a265c5ee836d21ce121425180df1256470e01e8d8e97b337945ec916d971a26625ecc8d115ba0db487384a301be00f48008873171b1a04a01487395ba0db4251804312590b664a58bd9032a005c10982d910e62e344ad876912e2458e5c48eee971b190c52884d9257921ce2f1864314a213dc26c8701119e23645688883257a1cd43b4887329d10b665ec8195002e178c10984f705b22e344e042d989ee178c16c51499b4e002a16cc9450e02236444188cf15a20b64439c4f114a2061c2f9871b0d7e1cc439a8b4d0d1a1da4a8c91491dde3b7c4b7896b108b21cc422514992b225447188df914792f660ca8bd909e24aea5ecc213032a005c5ec92ee9e570a94128832497b313dc5ec4e1992b208344934de58a462602642cc6112752f6627885e31276148c9ea8992908b157438088d711a22c9446c888310862b741b68bb9094618fc230911b00b60f0216cc64327ce294416c81fd159d06561098845032a2f644e3933713c92f660ca88450426005c2f1916317b24bac64292f897b32f6497689cc97b32bf41cd870111ae29dc5ec4afda622261a2d4c63b17ee064c38f44d7a41a061c26b88f511e623e4435889b15f2220c79595370e41135e2ae83990e6a135c43e8e310a8e02cc6f244d7964a2be45f2942e832b252c1098943171238642d48195108a2bf438088d111b2220c57c87310e6a070c26b87310e6a070c5a691491299135e4e984d713694526906818715f24d6c26b916c9df7) (ReplayFast.packedGroup 6 0xed426693eb0e02234446b87b318ee17f43628e59085e3d745508fd0a6f3055405183169ba74de43a540a389da253400b81550bd24c043bf93790146273c64189c081ef07ec19e40a3a7661cec9d986ad005e1c044688af92532234457c872105462c9490681fb091a07c407b80a30806183c00581ad1ac2037ca428b131aba256a051c8d115f21c8415188d714ee19b427580a300ee0cf40058261290a0d6c6ae839112b6374c2cc53b3a7ce483427a88b308062e9c94c8721054607ec01480f70c26002c82c93b327df52146ae8936a7cf2e9c90687210546527c0cf802f20aa563a9bccf8f0efd4dc657c87b30e3e334c2fe866f26df25848788976a60305549809361a66a4662980c01708021aac0aa9301085623c2980c401002e1aac30846d1933e14465de893282ab252c0aa80170da21d3c28885350a6e4d84980802ea6c3005c3a7936e8a23005c0aa86d126c24674288536f8db214429b0c6950c82425c9f386131b3605fc0179297861a404e0058a8d892a2a327e0c65724191ef60bb920c8da3005c3a780170da205542ea85190eba25349b0870111a2233c57c8b6f1822431c9e946d1802e1d3c00b9379202605542ea86d126e225347e0870111a22b743de803d104e24f27e0d36f12992046084920c8da305548e7801726f2404c36c858f0da21bc437786130c223f040cd80d30806128c94b47bd8f7a1e4c49b47bd84421c044688af90e421ef4151824b1021497e20e84ea8f7b251438088d115f21c74390819715ba251c3158565127a2bbc7e3882724221ea43d282c504221ef492f893aa79f4d8c51e5379a6f225329e2c25b178a393473780e11d0d4de69b8801702aa473c36c875d0da2175499b870111a22be4608870111ae29dc4688af915ba4f4c390871d032e334c3158b630d0a1a0c49e8fc714794dc69b0894ca6df005c3ae92a8a6c3005c0aa91cf0eba2e9c36c920d0aae54ca99bd32b2623184c82c858ea6031b6476352ff843a2fe291dc40124764be2973c40125cd4be669b8d9a9dc30aac57c880921e20a0430d8ee082ab05544a546df8dbe1c0297bd36f09791b8e4c3836d0dc54bd6977898297f3136c5fc50758e0241d446846df8dbe250a950c8cd048a03f49065283816e0c9a83accc925424a0c4ed892d20ea25d2950c9c912e241d4494528395f22c945d8899f131a4a8449986292505055600b874f02aa38ce71987008dbf234457c86dea5df2704aa08994a59325fc490848110e54a3e4ae895326062eca90dc99718c225fa806c7fd041a094415288712012403290cc7012293234489dcaf914bd402e54789469da707fca8241558db20552764c2a30e3e2532655c30b229123161b58a2a83ff4ffc38f41559d9207fc462815509ee27dc5b5ced30e052d4e5b588d083ff23140ff920c918b005c3ae900b118a178c0aa80170e9e1d6c38088d1119e2be45b78c1119562d4c28c953313a655044cf4b538d2a404c37786f10c22100c1fd84e10a2e027c04d803b015a2d4a655c0170eb6402c3a7873f0d2a203c65591df0c25402e00b874f002e402c34a861302fa298434a8da727ce404c00586ef1519402e186873f0e8a50749f3800b1e6b1254aad48c5802e1d744624ec98eba005a462c8c514a23b22655c6130c22036c6554ec982aa3b247988ed391a22be4a99894c9d9323145288155118a39746a880171d92007c94b4ec9802e3b2401180732b52404c769830d28393b4e00b901314fe100452a84ea9d931a543788d9b0c2229fc20e93b4918b005c3a780170eb6203a0ffd423002d05560ff846b03fe23140aa8e53803a48320aac5e3002e13d401181fd22821a540aa819d14893486025803a82ab040c73a81ad02e204bc6908155048e08645918d8c82ab012c00a800b02aa08dc6b84d218de21844123840326fd23160ff8017241a1d7400b81ff09ea1a544628e531da63482729c0170d2a39d47299015202614dca4e4e53802e1d1451f800b04e22352690c6f10c26066c91148c5a13e4d4c9bc48118de2090a0ffc6d903fd17b624988c489474a3c00541ff802e1d3c3ae81ff002e34844cf896b102217b438088d115f22c0c25189549a4307fc00b88110bda1c044688af90946442c608836d26a22722608d3cf1319128e10a84a3014250da408c1ff101e005c34a85e31822027c050861310224c02608c80f252e005a35ac96f16062562251c80f252d084e3a2921b09d507fe3ad8017802e1ad410989d503fe17a409892f90632128c72989e313ba19bc4e5861d13ce1c0446888d722562c9463b8a77159e4d843638a3506ce06340f580c314661fb2251d2f906321ad497b89bf0426272c4ea855d002e278c4f381ff0bd204c497f89350946186c50c808504ae2edc5fb88d701de31dc5678da322763dd2567ca7718ee19ec88c81b30d8d128e0ff84f70d6a4bfc97c80170426272c4f381ff0bd21c044688add0ffa24d412b89a1008640ec27d8a511822128c1718187159e391c1b78967179e1e925c3c17726a64dc2428cb87114d1ad610986b51285206642887f28f431bac73646b59296084c00b85e90bce0ed40ff92ff0d6a186c09884cd09ee2944278865119921e840988d2110323cd449e4d21a7e624bc493892d12461c0446888d7119e2c943d98d2118ee29dc5688bdd1fd61b1c59f956322aa)))) (q (q (q (ReplayFast.packedGroup 6 0xa1e05182870ba6250a143c93701461784143889f0bbe10d449d893d11fe33b42ae902d107e20f44238939164a2b74556879b1ad606f45f2808d239910d62ae80a30bbe13bc2f985e1099a12dc48089552606254c1cd8b730dda247421a945e8ddb098c16e8aaa896f157405185df09de2d1425b92c91dfe248225bc55d0bc20e6c25b836d09021fec47e820d0dda2c123fdc36d205a459441f44b78aba241c4919589041a0ac41298cc30ff612dc8484b4584c60b7449d930b0aba24f4555c36d168a082c3fa888b10b62aac89f84a0968b0db41218241007a037c5a250ff81a2002a651c9712562465a44fc0a30bbe43fc44f8ca2a18f0bdc5bac39b16e9328e4aa895328ca256244fc5df1276250444f8ca311ce21ac8634ca39282328c43490c6994717842ae8f1d23922c945f292ee913f15744a08899113e29dc5928af9110623dc5f28f1d2392328a863c523218d4bbe47f91cd8aba4e6c1cd93a90b31328e6518edaa1ff028c2e985df1306256c4d992b125de21a44358af910fe23d46738eda9dbb02dc02f4399a8a61a04a6e4287928a2534a288287129d0dae5b0924f11310a1e05185df0ba61784a289445050e332457e91cd12be26dc29183990a460e6c48890ff21220dac44588e11dba50bc78e8b370f4a23d444d939b0f05473605185df288a174ca288287239a2bf66f28afca39b028c2ef85d328a25114143868123990a1e4e589c325620a1aa35c62506da51a65d88a051ae951962918a66a8c32b7424e5445a8a2028c2e985df09da2514664894f29da24ec4a68b6111322c94a22893d06da250aa2fc83f2059516697589caa8ab266434089a0a8a31d54051544f84223e02a26ca5109ba1944a334f9b9f36127a051c0a3129542ae0f0867b2155512632f80ff0b1d155e52887290aad511e601891ea87f15944a2540d925a2f144ba540392d6305c48f53eb889e101a1fec0b7136d028e05183fd239e294432f8557002e028c1fe91cf2806294432f87531b6624dc2c780df27d5500e528865f239e04142c753f5999e21c21fec0a3002e1d4c0aa93f50bd2028c27b8a5128060b9c081924307f91216803900c87fb3324a1f84850e0101f6015800707fa01f4275512d925241ac896892e812f069c04b8022a7eb028c0aa93f50bd2005c3a98649239e163c06f8d671e6224dc9f5c93911a21ff49f553f581464fd48e788bf14a14fd605180170ea64fd28f0c4950926294426e865123c14fd605184f714a25034173810324864fd4a1fc20b0dd6091c49e803d175d50e649e94379776246aa11c9290aba24aaa0eca5109ba22caa06c0a309ee500e66789f727eb24f44a289430aba48429f5cbc5123529ce4bb82a5125d028e4a6870102aa028c539538b91a22be4a94505b88a6113c82d5103805600a435b4b538356091a05cc02b2715028e4a680170172028c88191cf16a54f9e07f8e5ca4b71d0c0564b539cba397c084875f16a636ca919c4f31f1146066e98e5ca2a72b748a94d498d563522881c0b90146473c45f8e5c817302e40aa894d20fb1c04539c8d110332be440c417b974e46020a6c4c9246502e64a6817b002e1cec53980a3029a17740bd80170d5a1aac8e7870111a22be401792990b1e4164517861707f641f424a84e9001603fc08080232a660c2405c80aca0fb1bd493d80d5101e042a7c7c80f1eb529ce4a680170146473c0bd814d0bba1cec7c7848d24f61c046d888d1126e29cc48d4f8f891a3d6c3268e5f033628ba0a6c0a302f625348e780170d561ab40aa85ef0e02234457c802f2532163c0839533002e0c248e781550bde22fc390871d0546186c881858f01f605348f1833d07f641f27adc4031eb6496a45fc1051cbd05ee4a68ba702aa206400b80a3117e177438088d127ce2be48e793eb1f1e1d2c37786f10e3a186c30886132622163c1fd840302e205ec0148889294e4aac01153eb82aa1dfa9f3c4010c22186c63d48bf82aa028c2f788bf0e02234457c91cf0e3a186c2c78107272d22fe051801702aa0ebc3bf8f8f014605549f3877f117e203c53280230136026405648bf82aa005c1d788bf0dde00bc2f781f7239e299428b809b01320284ac7833d09d61834881480b84c2202a45fcf8f0e950ebe01684011ba6186430881810c96002423e83af117d4f9e0518155239e1c044688af927b246026bec5651af946068c0920ca7b313e49068f891cbe066c30951818e3a186c2c78109272d374e20088b2903320dc38e45e7880223c2051c94d002e028c3af81550bce1c02177ca45033a0bba2f3c8d1068f250c57c8164862f4d440b2c71d0e42460431782ab12ed028e05181550bd204c4266877f06320d1c6649335062e27844e989c912ca276c4cf87010cde234446b8b250f6631dc567931917ba17f42ff86c50d8e10bc7e88165103207aa18bc155062e0d1e4a681550bce028c6e9870111ae29dc4688af90cda4f9c9ec8af9076a0d1c39053d9a3021c721a3c2b505661c749bc89c527b218d43d4883106e60d1c1a08598a6f318bc4a44dd39ba62532980c26127e9374e0aa80a3260217a46e986f10e02234457c9378a7cf273c7b289c0a767024416253798e420a8c5328517286e521a532c3fb14c9374e6e98016814713b40aa80a31992179c9bc89e113a6276c33789bd13b627244f093350932) (ReplayFast.packedGroup 6 0x24142f58910915b247447e892d24b2247a44fc94d0146050c02b8ccf0bb6246c49b82b1127a310447387ff17be23fa412c9e103d226f465888251159201e1b1891c8e93028c0a185db0e9117ae2b2836b9d5a2d820a1c94d12860a1c02b80a30bd617941b584ed2642130c246855d129218bc667893715fa246c0ff93ff11ce223c0a18c1f0966240c01e91871fbd17ae4a689431556028c1b5889f050e17ac02b8937199e18bc2ae84ed0eb207fc47388e911361fdc5678489190a239c4478b1311c2201c37b866d0cde1d2c38a82f316664a9c07380ef1bc12cce473888f1626037c4748c7711362104317855d124e24842338beb07360efc0ed859d001a33fa555c2871291227e1b58287113e27844e4898d13d20e6c59f91d709da26f244fc287108e250a1b5c057050e0dac4a689430146333c4a4893d0c5e15742f284810fea222c48d8c1f11fd0dae1b580a3050e227c4e4899f0eae1fea44fc94306d6028c02b8287192a227c555895512a60db43ab8b3295572aac49e489f913e266a64ac36b15fb1d640514aab8c5e15740ff88e711c2223c64a92c886d7028c3a485e506d51ee61b6898886d7015c143836b199e25244a1855d193618bc4d0898f29c20db43dc474980ae0a1c9d744d7a9f2278a251c9e10cee27a2206c9c50cee272a1ecc02b29290dee2ae894286d727844e4899f131a27a433b8aaa847310ac33540939fc6266a02bc0a30e2a015c9068093239e028c0848e5f0bb208e424686f71ada394c143836b0096002c03e858f0762186c6fa83e31292251c2b28d7d0cde46cc45342398146015c04984ed1ca61764143823906f6098c940437b8126473c02b837b0de21034906437b8146015c24680931ada0a1c8e78e530bb208e4276894905522534906810906d6012c005807d0b1e0ec430d8df507c60dec6be87b3253d0dee4ee8987186626da1b5c10923fa163a11cd1cf1f12128c6804093850e015c049836b01461794132837b04724cd41d78e530eae1bdc24687591ada002c03e83b106b60f8c1ec89e113b6504c9458d7c87b333249b8929e8473028c37b848d1ada09942f28e53075e08e4005436b8146024c2f28057050e0f642768cc92aea51f496884d727e60dac57e44d793c6263c154836a87b3028c13285e5050e0f641bdcd4d03e20dec33584b123f90f6605185e504ca12341438e5304720ebc005821701f24b7427a920d05ba426ca489467283e0bba1d7c21900961d2490642398bda01f41d8409380ae123405182870bd6130c04986f7047219840f88e5309da12cc00984f500960ebc9a4800a875f01f423d83d906ae1bd427593cd1932440c3a542398dee12346b6823903e20e041bb866b035606a4610800a84731bdc2468d6d098612cc025800b147e17b43a583910cda1d644a68943167a30dc0b2409381461c3402b80a3091a0a1c2f584c3047219840f884b3009613d400984ed1ca64cd4664877b05ba35b4005807d08f60f641c8835709d6024c9e68faf03b625241548f490b310aa69f9866f13b908e614385eb091a028c11c81f107020ddc33581ab0352308400582171ada1c4484d4239850e028c2f584c3091a13b4259801309ea483402582390de21c441d78241213606749ac82a90c2e0f6420083b2875f06a407e82a9001508e624684b3009648342768d6d001635c451f8403055208dc11c84eb034a024c19e877a80af253468c80a300ae0ebc3ab80a30bb61764143875909ad0ebe68c80a30eae34641438057075e1aac33680a3239e252437b85d91282330c49d43af81461c541d74cc3876217b42338b450c36330c2c743af81461bdc2ec91cf0e960ebc99b83b11cd217b43798e1e89af3bc4669866f0c3e135c4a98905187e25a226bc61f21a2135c4ac4cd392ea334c4db87211c3623ac44183fd0a993bc64eb899b2612244c4c492cb0aca54a44738ca510d6226c5ff8abb1f3d34664a68d190146015c2ec8287129e24ec49b93f3129220dc4a385651ab2226453b8af90f6623dc68e8ef10bfd40b6a3e86e723a934664a6828700ae346425191cf2466340277fc21722e5346602b8287129e3464251c0a3239e1bbc378871122b61034734858f0202478c1fd84a30045346605185d9129219dc8e78d010c3624eca7d861b0cee46a48e78d1922b635b44724d1988fe1bcc734826319da2dd44b74d018b1e0aa4661c10111c933061b6898e80af015c4a64aab89020db463094611131015e4a1805701461d5c5554b45a3ea1c72555c287108f51d44a747fb937a12044f0898d0736119c660405780ae2532376cacf0dd9135e485896f150a30fa02bc4d7050e028c3fd85e500ae25544a9895b06da2cca02bc94f108e260c4e2899513660e6c24084670eb24d444738ca51082015c24f484784ca1d64423889f127218bc87888e7111e325449d489f93120db48d38164908f264c4cd897f12d6119c317839b21e2239c474888f1082226c63b8b13077e2cec5f580df001a34023fdc93712860a1c26b80a30aba253c3ac893d129218bc49c82ab21e242ac47388eb111e220c376d2d70aba223c2bb836709021fdc10888ff128240fc5e38ecb1bf1135e1439476896f26544d992b110cd10d64e289c3136634645f74287928a028c3aa894f129a028c2e989430146177c49d8937050e13b44a0852309ad)) (q (ReplayFast.packedGroup 6 0x26e44b089cf13364c244bb92d3138a157405b8eef11ea23e4652886b0fee220c6df84bd0422152c66e839f178e215a74ecf95046a028c7ac8ced00663eac3b28ead205a3fa46698e7b1d3a19dc17b9178a05b25544ac930312a22474291885c9fd319242c4835d0eca334c67788f5194a3f8e582891a9f573e5411a80a30eca33b43a48ccf126e3c14669932f11ea23ec24087f70f3615749864ead9d5a25827cfc6491ace162a7cac235129d3e3e4dc8961261225dc86389889eb7124c54e4f59814633b411a87630eca253c49b93f31e9333bc47c88831282148c778c547016e24e2765c96f12ea387c4b44ead92ee12de17b84b69d1b35ac49c4801938a24bc4c488011225225e44b89ca9c3f18748654ced8ec2028a11ac74d0147028c3b88ced046a33fc49e4d798202427267fc945129219dca6788f511f2220c88f894099db028c3ac894e9963159c8b04c918b1a0de47eb4bdf884e1622539c835178522b6a508bc2908f26847558934846b1dbc051c94d126e24e401980a3046a211c3ab876d115a29cc4a789451ad60aac676894911fe19dc0f490a918c529ce1328d79240a13143788b1c915b253c9f98837235108d611a894c90cf0a941068043049e3a321ccc467192108d64a28cb1046a0e64456895512b2259c4a989610a46219a456c941046a33fa1ccc8ad046a32c4051803317be29cc4ac89670a460e6455c928e94e700cc051823514e624f25efc6410b12162c9d381090202478a539c9391606239c5ef8ca50c8242fc5ff48ad846a32c470f88ad14e5387e4ac89672a66148c473886b251d29ce5398992846b24dc49c8cb1127a211c01986f7098e028c38c952d06ba16340808235204d37864a48941128e434449d4847908e24f26efc101153935e608392051ee22a74379864d1eb534669d38d01a0ae416430b4cb1926e32c44a08cff92722c0c4708ad11af2253a5efc8e115a20e644a748ad999e2f7ca9988ad11ce1b9c652943697bf4ffc4b78bdf124d334e4c9896b1342377c4914cb18eaa1bdc0518033127a32c445e8cd31996423c4234cd3973e11ec2248cc299970f7c1f08f7b08a6330e05c874a9963028c37b8755127a1c5c4238cb10de6124c8b988e4996335b46588f8f11c932c66b680331962330c04b80991931330e275880f083a145c8ff8667013e090c10c93870b1132c6881874b014e4f84275880f083a199c2c44be1815a026c05f4b43a02a520257ec0d50b15211ea9988e7194a422a376c4eb083a101c1178cca814725344a1894501461bb43ab884695c70e4422c83d68ddb1db4051416584a62b8a051c0a30eb225344a2894317c22bf45a18265126e157449e893902ca252447388e911d618bc44788830dd92d0e4a1894517c224f40b288e7194a223c57e8b4304161bac24f803d048a037c589894896872f8449e8b4302c9328e652901e95fb250457e895d132e25cc657892a95fb2f846518afd0dd2508c77e918c95fb2f84651953311ce226c4358ca5111e2bf43758cb112c2256c48e8b130452127a658c6eb27fe0834108892f1252247c5ff90ab15760d9c5054ca392aa26544b5892313364ffc2ae8a15041a42ac47388eb111e1ffc3fb8883162612241278bcf016e03bc0738bc71b463b2c2a54be18eaa028a42fc95112e225d49ff8be08147028c42f8c95937a26cc4da927f137d217e4a2894d0146253c6449475081a4ac442f8bc299134aec4ca4c85960623b43cd8c8897bf093c7f44b339b9223ca04bcaab048609149a78096955700c404a805081471dbc0518aab128129d610586eb14ea090a555c6bf0ede2aac49b48ad915a27a44be8caf126922b6456820d15fa2cca456c933115a247a539ca7312a92d0e2ae939e96674b64596cfad12f52bf69cf95329557253c539894d194624e48da8d7894e7267c4d0896b115b148c8cb40a392ba274c4ea92d5232e25ca019c03309ee028a049c91312c224bc4bb8a73049a0834049489f9252187449644d7a88e23f225bcb2d133508be003849527d613aa051c03301461d3401984f10066028c11787650ba6176c2ec889f09ae12dc9c7867706c624044a9895912a20e6c291846703d23ca445b86c8913f17643b285d3239e1c3444f894f128a4fcc8168565236623d492b8d7e913f19246804897926a263c40089188e9325c44ad8929139626547ca89b2896f0d8c4ae4287926a263c48c94e11f5508be01980a3045e17941438944845f08bc4a242878e921d943b18287130612dc4e54287929e19dc44b8953050e256244bc67719de23d444d921b127621041b694aa8e931d844a447378a463a02143d1d718c108be05180330ec225243b284f1126e250449c88ff045e253c33b85230e6d08be4a186330c6215744a7893d0cee33b46318523090247a462888f9022e0e7c4419398806700cc4a2414381f2335202bce950aed00ce4a680570146050c8e7889f09da0a1c2ec87490bb600cc158894915fa251c117861f0cde4d1a158c92f124e248498b8897125900ce05181430e92015c8e7889f091a1bdc37a8713091a12cc90680331cbe03fc10f422f814622b41588aab045e24147ac8910845f0ac410680a3091a1c4c259803d2a66239c3ff889b045e09349c94aab85620834246891312ee093438984b3007a2d0ca9948ad925e41ac45645eb903a) (ReplayFast.packedGroup 6 0x1e7c5198569041e166c0618c16907f1d345d6894c8cf31d3433c48219042246a411c20f1b9920865df893c8fbb148c4a747998ba63b9a3c2c073054119e680f894c8c031d544974329a02a0ca22a1c6c710460caa25cccab1a924a2a194d289005d06c648d8943036224e20dcc0b30a8d06c64a289410f0a24f430081b10dfe15bc41f81b90a4619dc8378e81188e11041268bcc837309cc2668919049a2f34410887f117606e425c8521065219ec50485430c6218cc36091171475150e0f4824d0aba120460f8cb31116224c2a187f50f320cac2cbc227104d0ca60f4824d15461b2430d854306560ca415182f31a0a2e1c52844b9849a07a4076848120de1f7433d86790b2e12e48b08a3c8b2f222c44a8b6f0fc612f42cb81368fbb41bc12681e9179a22ec076855d09022a8c72c86c918a218cc22f839f14761e9465187dd11323a245044ca39e9628ca5e6c88f194a1ffc25c8ca2907f24f43c286011ed64a5c81e855d0902263c740928f0a4220fc41e8b2515ba2ab48bc8bcd2222318294bc84112764a3e1cd8c729ed724f43c286011ed6253c81ec5230cee40f20dcc2a90372148c81ed06f188d06e645d82a9114e277430e81b89ed70ed409884409947010c81e47858f0a2522551cf6b183d18063a681b0888332943e087ff088110360f086c683631e1437f856f081a24ac4918927125224cc4978c9b126a1bdc93f892f125a41ac0d8440d8f0a1bfc2b782730c0210343fdc9d328f227a2300c7850dfe15bc13984cd0dee2a8c4de89d3133e25ec4e489e10ff649fc4ed9335194619bc45388bb03731b1c36281e703c2117c337855d090228246d187e7109601148379173176a22ac42d8601155a06e451a528b805e35a6186928899471ffc3e08ca5111e0ed44e489e1137a276c62f844095471bdc3c286ff0ade133449e8ca312e226cc4e2848124fe35a44e18a13194e2a8c473527fa4fe40aa551c9c5138655144748c7711522a8a815ca7f25123fce0178cab9956087403d8ff2954721ac4e08cc915461fdc0128521041e40aa651c785127a1bfc2b78ca30c5e473284bc0290a6e4a0494b4ca38dee25dc15d8ca311ce2ec439389d70c3649fc53f9289212e00ba944c0290a6e01e4546953f00164a06201837c99571ab40be8cab0806186293fc535202a10043558a9914aa13ac4078239052a18527cdd53f00153d262ae85991d6f3adc1d08e349d6f15745b085991cb20e7c1b84c478aba120462883a110fe22ec47a906d11a61e0c75b87a4881b325462392e11e9227044b892b1081a30ac5d64f499e924b547d689729e93326c7a44c4793aa2684a70897d1396278c15d862f0e4e239c4478ca5188e3e6c5894aa3938a270c6b48cd9154635f292bc80f04711e163b08784a477087469c8f77216600ea7a4c4811e922dcc8da8b371786070c5b447859236253449e8755247612043c2897113664ac442e47858902495c4da8973175a239c4708f5715a22c3459b82f90f09495e92b8940a4b31cd439882f30cda369a92bc9391e93148c2408bad11ce2384475886b1eae2b4444188d30a8a3d242a3523b92fa32b44d0521b88024f9497c4785975a239c6528784a33700a403c84eb083a35444078517053e027c89f919b080e00240c1519b8806466a644cc891341028e49b87630eda028c28c921b2a3a23cc57c921f92722c0e581894ca437028c298894e917b131445e5207a8e625c274ccadd15f243cc5ff4d83820e35e466e4cff8c92359c7cf91cf0b1d33760af815b038e04ba1f6c61d0cde29ac4548acf1d320fb22b7c56f1295310e05b83e108b215322b7cc430eb21dbc49e8cff129d10c6218856e9887251449b8d831886252466e894e98871d340518519240d29d656e8af910e2310c53a5207929a47d64a091f1927232dc5814d8381461d543b08519129a360c49c43ed9fd62f741f651e9939619244ee49a5854a26928ebc013217129ce33b8a72a3ab19247ac91d1a0b2184a8e6cbbd16832d0438e51a7854a08344d24425884a11ea8c6cda30a9545e66df9161147645ce022849ea2c318cc0778aa8a107120c841515b8e5a4cba6a5c61d1a95447e002911ea10f096c84351518ca24af2745c48309a90aa635f82a88883093c74541638882058a6f3c6871bcd44fe03d93f68563164c158511fa43e020a3c5c52d0f152dce1d08b72957f085455f4a4f82fe293a7b9c2151ee5033611080cca1a314d491d4a0f94aa283a55ec0211579431e10d933aa157159494450a7801247c284ec20d22a132ae3568caa85b307ec16c42a98b260aa2845c21725b9421621592069cff1bec73f48ab881e22aa830c02d23a13f462078fd0a05b12c48534fe9851e53227d5c35320c13e560d590849d5b28ec3d28a091d5a28ca7c7cf0906e53d66324858a890b2e3c46d879b11ae29dc4688251054a265c4cc9307184628d41d084849e93150c8154ead8cf6046c2cd4e9d8cf6401c2cd4d198cf22822676c20f1f01234e17c868d0e711cde2918d06846b234c47a40a3814613c411a8e9d12b908d667680a31eb21d947ca82351a3200cc42b87371d3b33b405187651f2a08d47568d188e6f25544ac89530e6e256a68ccf8f139d215e32485891a32162a11ac03301463d6474e8f9f076a3e5411a876519da215c49b8ead928a337633b8f4890af))) (q (q (ReplayFast.packedGroup 6 0x32942ec8827008624823d7c0731f110fce52a83f28cf3192c9d0462789d601cc28b43ed819e0aa63b2894c819f033c49e423f951223ca067c2a90eaa033c33c82a90ec208fc4a2894d090225044a183ed0e3a239c470888f194a2b445ff8dbf104e0d9c3138919008240fa313c737128d0fb63128946819f19e41548761047e1d540678997132626544d094551332267c0d8c523233d033e4a281b105521d8411f82650cf21afc37f856f042a09cc2668cc907da033c4a6871d11ce223c6528827007a311412240cf87da033c4db86251379033e1f68481199208840678d810c4a18e431d852312ea29d48da886910fa234c97b40cf890225ec4f492d913b64ddc5b987311c0a18a431388f511e623e443587b3110612f46fc839f0f521e943d78849019e2f421f6c481199226cc4e589c928b221945e142a9927a252411f867905521d3499a84cd128a250c4a0894d0902251c3378c4d194e2d14474836708be0fb234cc97507fa43a2154c23f0cf206c434c9335192a218443b89d512fa272c4f189e913ba24641548a6b976233dc6014877a66a4fcc291873111e623dc57c8c770e3a25ecace89e08d331a6437f856f0362085416b800509fa294407e90ee8d3308fc33c8699266a32544a6871d11c22b4443b486198a23254664886110ef22b44a7486184ca12044798a7512991e7e4b58995133626844cc8d4b120d1a6637f856f03620b5c11f82150d32125403d8f690dea2afc0cd870f04811a6637f856f03620b5c11f8679042a1a6449e879f00e643bc06f931b215a0bcc00584e11282137c10a86f50e1e233401e87dd104e0a2c42d886107222b44535835b06ba21dc4ea8ac5139521de9f987388f3f085455f829f0042007498d8b568d331bfc2b782d7042a099496d82430206225211fc6ff0ade06c43cf86990eaa08fa34cc21502fe1a649498697005e01e414f9295213d08fe0d8879f0ec219e437f856f042a08fc43b8495188e1bd43878215191200f46518240851712045b8423f8dfe15bc0d8879f0d3208543b08265228221dc145823f19124b6c01e8ca3854624f44138ca511ce5222145c07b062a00bc14d8f951b3508fe10a8c89047e3da469c828a991301ec95248778dfe15bc0d8879f0d32002c98588768d331a640be929290ef100c0d8879f0dfe15bc10a8c8900560df428c8d39213e2994213866d0bda0e4425e886b10fe23d44a08547178621da644c02f062a4be400f81dc8f3f19e437f856f0f3e1bdc3a6927e988f4c6c08681a71ed11e7e33c86ff0ade06c410a879f000a05fc62380dd191204b40e981d51691322637f856f042a099466a4c519912265a623c6ff0ade06c433c879f188e03e407e823924c1311e0bf8005042a0b5c856908b053e01cc50c90ef284249823cfc6ff0ade06c410a879f18a2328c1238aab053e2c5c0bb817d062a311c015800b0d76012453280229947427c16983fb188e002c24a807b047213ac80b8ed098a31bfc2b7821518a2043498d81a9034e508414c4c518dfe15bc10a82650206311c0058239237e0a2c80b853f1da234e41fd909e851701ec24a8215151a13ac14583fb23b9311e11c849308063d0482b924b22f51e7e10a82d70f3e090438790268f3f08543cf810d03525084922479f8206294233cc79f0eaa19e2445c65519e919e637f856f03621e7c44586790dee085437a849514aa040460f85d9239e163c30d8bcd21de25046288c4713a52f3600f8bcc98a30a8c85e8726988f27844c690d313b5307e2c5858d08522d5c5e6c01d0ccd2efe869896891171bdc10a8cab0dea20140968a551047085408091048f3f1bfc2b781b110461e7c2e982151116040456b8a9e91172e1c4458aa2970f00740848a9e9547427c0118073157d296610a909f2142090c084889595562afa445c65517bd219653a88f2907f07a468748238dfe15bc0d8879f0ba61e64320858b0202042421381dd004648740058495009244fa3cfc1b10dfe15bc33c879e87e7192c1fd90571da2492c1f98fbd09d520162ed826524091e7e4a6893d128a25044a789490902148c62d94df1276176487a4679842a0b5c3a686790e5213ec27e8a511ace43bc850849500f63da438a87e102de50cc2c846798c92359c2cac58f03e2162a25cc4e1053906c60d88944842720d440688228363250437f856f036212e433c893d0f3e25ec48f85950dee1d5410989770cde25d22cac4810ae225f4291868d0d0239ec72289750f323a641ae886917fe12f442d85951f02083c3fa479f927a1e7c656891a8f3f1bfc2b781b10972253433cc66d0ec21d343cf89e327e6192433c479f8e9a1d8433685710cde19dc15491e90cf319e43088613274e05dc0bf8a5889731bfc2b7882111ce23d425c896f0f3e25ec5e1897d0dee084c4ba87552745084e1948a7f0d56374c2008a990c322954109432999560ca23cfc96f0e9a2f0c4be46798c921d342ec858906f23f1225cc4b9128118067bb818289731bfc2b7879f0e9a19e441088e71176201447e860112661afc60193310c3612e2402c79f1042239c41f479f923624f43ee8fac8cf3246c49e882111ea1e7c402874d0cf2216c5568b610dd23bf44a648059786253a3e2c4670f891e7e3cf893c8f8b41a4364479f8262010c12780b7177a216c4328aad0f8a20148ba805f0022) (ReplayFast.packedGroup 6 0x24f44a0893b128e250c2af90ca9d9731cc4c34ebb932a272c9588ef8989728646254c1f8b7628dc2da4a59875a206c00540cf819e1dea46fc5c111be307a3c2c3a706f217b20eec3ad03ba2a72067c0a30b821be40678453005a21dc2ac46e1889e112c2da455989f6293486044538b6e114c2dd44639d7648942c440cf8146033c2e086f914a2405c1e983792861033e06780a30b821be427d8a5107a61bd480b836b87124dec85341dda1fe16ea067c0a30b8221da051c0a30eae033a051c0cf0146033c3b880cf0eda033c231855903ba1b841b580cf09e21e145e68a59213e199c8098d3d833e3da252cc4ef019d1e162ec8d3c8dc3033c3b18ecb0f0a13bc84f866b003a4d4c52c41dd8dc215640ee8c1705ae3f120eec6e10ab2033c1b584c50bb213c40ee8d3d1e0611cc1c190c780260f82781c215213e45643334d3d8b161624080810907062a8a1f9c5650bfd07761f981dc8dc3156410a80cf100a1d8c7e245598dc2033c278855905e62534781894f22de23cc57c8d3ca0af46dc0e74f03819e1564765d2330f0b508472e45598ab21b8623180ce8ab3033c1b584c50bb23b2c0098559005a155485c45599d96033c278836b0bb21e140968559005e14bc54686e08f0b033c27887849d97033c1b585d91e06415c24a821d00f63b2a82bc029005a415c005812101f6431a82bc379202e397281fc8f315f224e481eca1312353c0e1b580cf09e217643c28559005e14bc5468f03207a03ec5e690390b1a344c1c1916d004540f66688f02a0732f341784f03a796283a2acc5330ab11e167818785005d3c0e2998f9a969708745a54785880213cc3f18e5c8dc31b843c28ebb06f20e0c2c3903900153aee2c68e2f11123aea3c2c5890b160de44448f028dc31e142c68589179a1b823c2c3790706292400587850b1640e68b686668f0b22243c286e09d9f40e44e14ebb84360a6261bc4ef213d305e10a8b17269a0a625abc73516f61c7a52cc1a916ad290e101819903460a62450c029005a074451b82a10532056403986e086d7033c3b6836a91330024717436b86d6033c051c77101450dae06784f11f8a033c2788e5d06d613cc26c8c370fc705dc7c486168d77378c49d436b819e0dac231c4f11f890dae35d80cf06d613c42778e5d0fc6118c13385db03f6041400a815e9027405c52185888fc7098c77f8a5888c725343f1894f27e6252449d883708c62d123f1c94d129e25144a4893b128e20dc48d88ff07363564129800f182e22644508af90fc61c7c76788128d77033c2788fc5019e0dac1f984f31cba3e240bb9421257a138429e436b819e13c47e280cf09e21aec1b586f11d7630da809c10916ad30de4a689451292251c61b8c4c9d77033c75d831524664caa75dc3f3019e2a349da81dd2026002ca9f80731f121b8475d5013880639747ca92bc86d7033c278836b1f8917ae903897286d71aec0678e5d06d60c542f58a5501fe4cf22f5c0cf20260dac72e84f10dea082c10a82930bd613ac2ed9027a74e405a1b5c0cf1cba404c27883d30dea082c10a85eb0bb6041480b858b06ba186c1b589a129c2407e4f189dd194e27a21b5d3f3128a25244a3856506d61c7461bc8e71136356449d436b933e2634240836a8bd7253c9f9894d276225144a48947186e17ac30f839b202225a261bc9451292251c61b8c4ca027033c27884f31cba3e249ed92bd284245ac2019012a02f16340d485888d77033c27886bb1f8b51ec4a74f9b9c7e01e45468f9a9c7f00a401592808d77033c278802b0d76253c9f9855905e624e439988f511e6226c57c941309de13cc72e8bad0e422fcc02893170546085408482468ab301e42ac80ac8d7700ac01486bb09e639747c48e3e9f7b00ac8cd4f6b93c618bc4e54f41925624d449991ad12513bf600f801d0cd53b2e01d809d039d30de61b8bf09d0300ac014807900160df40c1841d0a7939ee9e989d29c8b2ec44b841cf839e0a7a6e6c99f2b2a24cc4e48917131a1bac0b24441888223d26c1c71d175a1b4c31289289aab253467bcbad123510861ef83dd084211ea4d2c959132625bc4d289268f9f1f3c0794cf58bb609946c143fd87fa25d2651c9b3137226046f189b69913060c14e4c47a32213aa1fec9b707fa386c2a5447d88ae13ec23e48919122266a622c9b3138a270c4c1890d17f630c47ff4c17a76e2fc25b8c91b128e24e44a4926b11fd2afe4bb8ecb12e129d644f892e94e7250c4a3861d1291027604e805291a7112c2754895923624e48c38c16907f251c49c8949107e23fa43bc4fd14a21974432c1050b1521860d38112906b30b4a6f47fb83960572178c1ab05e11ebe0d58238897312e495e43ed9aaa4c6a067c0cf0ede0fb237fc8f50a233294a1c43ed819e1d641f680cf0eca14444a79477128914463fd83ed819e1dbc0678759019e0fb413186ff0ade085416582431a060424080889507e6027c01143ed819e1dbc0678759127a033c3b283ed1282144449a89e9272a4732288c57127e6148c39888f511e6329457c85110e424cc4413822710690fb6067875907d919e680a802e87db24f44a2894f07da25021f9c67907e50fb61f680cf0dfe15bc43082f310ca4bcc3d7953e90cb033c1f6886105e61bfc2b7857107e648a49da820b0a4629cc4a448618902456c5ba88f521ea)) (q (ReplayFast.packedGroup 6 0x2a2a37fc80f0a2e060c0508f688227044c06782f3014620fc7658de5222e3c9437f85c10b9a3f9a37fc0a31e4a11fc016802b0df2114c09180d11a06407c7f383a9172619b422491fb06ba1bfa80fc47f01461be47ad858d244e0d7433686ffa03e1bfc3994f2588023c9288bc83f20b7086c82aca9101453f9e99a91312b161c744708ad10e6646dc39a4fbd8e3a239c4708ca515a212741b688009e4b1a9c54c4ecb907e086c05186f90dea137c5f94de5819e4bf40894bf3843613ec5288a4d16af05cc14f483f819e044c05186f914aa3cd437a8fe700150c6e03d925f17e5044e0678d0d0636028c76585c10b9a173c067883f0436002400282f30df2044c62593352262562c1d684350f3e51bc750807901ae0a7c151872116ae239c9698de5111e32941b68de32a29044e0518ecb0b9a17042e7883f0436002400286f902fe445c03c829f149e169c06e81a702263e548df4ecb819e0c6c05186f915160c0c3bd4e2792fa389c48c4d7b8cda253c39988f31aab2be4689cd5512712dc6051826b233520fe0678d0d0636028c68985cd0b822dc489885cf107d2dc652a80a30b9a170418d80cf0df22dc403c807b052a445c92b8a2e96e30c6c5b84d138636033c05186f9151631148c38a5500f2028c1358fbd09d60d5c5244c4580f238fc005849516e12a2e60f8b31151616da5b8c4eb083a100c9fc85168637033c05186f91e6a0c6c004821b152251346258b710b9e17042e683ad28de3a84181807901ae0a7c16b8897129231144a74b71819e028c18d821b1522513462586f90b6e2cc403c8b709897075c35c4b718146033c18d821b01ae47dc14f4aeba6aa2dc218dc6f91e6a294c37c8f3506361bd414984eb09fa2bac0058357078e075c5ccc1d31d412bae625800a86371be400584930dea0a4c27e84eb18960d5c8c340cf819e1d8454680a30b8e1be418d802b005a1a742298b930b6a0eac005821b1b4e048c06b82a100e61dbc1c885c71486338c30d8663141a26844c789cb06da35ea506c94d127a44344a0431b8ede028c2e386f90636086c5ce802f00f20a6c0508a7086371d8454680a30b8e1be4506800b09260c6c1ab837d09d61a7c03985b70a2e071c21584230dc9283654691ad1a6e002c0398a5515d50c6e3b0880f0146171c37c85bb0b6a002c34f8a370926060c03c826b1aa20a72088c9b713ae3b2c4e140cf8146033c3b28a8d0df2203c088802b005a0c6c8e68a0d1732114c2e785cd040a3a0482a8fae973300245cc87651a26048c91484231d020ea48fd4e81a0b644c2506c0a314aa002c8bd881b8756283218dc02d101e1be42e08453063643ac2c5858901a2109c0c18f2486371a9c6d38e010756002a088c0a3019e1d944078a8d063643ac87481110012086c40d85cf0b9a44c41d6905b1d9e0a640e886b89037086c05186f921961ae40e882a109be2a42088c31b0146033c3b28a8d101e43ac874933500163a04249802f04d604442e785cd2262562c21a881b0e39044699a86f9230e0e441d3913108fa562c21a8bb111c20444568880084d70854548411191ce223c08891cf04d6437c1b69588a39f099c09281f702ad43a637c85c10b1616248c38351084e292400592291a4d0c6e05180cf0eca0c6c92b91ac86371d948d6864b1f120c6c03990670de61834275505bab1610d499a82a305961c8440dc8e104d62b44400836d1326266c5f78998900326044c48bef130d11f623e89988ab34d7c4a6447d936e44344ed40cf900200b401580cf01461be423e85cd07522e4c2248559151a416c004881b173247ea82dca5522f6283a2acc0a310021be4016802b08fa17345c986a708a60ed40678a510ab20f4c09886f5042a43a280fd01f134111f640080cf0146473423e93352262562c38e843511d223844548ad120b60eac5248a9108fe137c15081611afe4b4c6f28ca91fba266282dc0cf08fa028c8e691312b164cd438e88e918ee2a34016802b20b6124c5cd917b06b5416e37c8a4900161bd426f829b05420a8c0b080d71d4219b491092a288fb028c016802b0df213ec528838f07a61bd410d821d1492416c1d58b9b08f947366a384b924ad46de2918e909fcb39f44c3483fa66a2504291883e988b19c44488abf16e24ac4622480190022a3406780a30df2495c8db85cd235a461c1d38a4900161bd486584df1fca1ae28dbc0cf1002495c8db93352262562c38e843511c22b446bf92d31bca46c449e51b7814646b67cd9191a06a00ba8c3c5bb0b6a075435c5159a9b6369a88bc3ad2183536ca374801a182028c37c8a5107a61bd452488010b9a305e1d390a6900312e405186f914a20f4c37a820b09f6033c8608a4d182e29cc40051118ce22662748ce91137d0a1e4e5855f050d3c0e7818948a19716dc09380d72abd3b3e37c8ea128de035caae4801a196225c400899b0ce2268244bc9751ad63b3a400c8970ce22002865c8911e062002860d0c10146173c37c8a5107a61bd425c8a49074e432c2dd812506f912e627d8a4d14a213f450c8177097143a64a48939127a25044a1894f1236251c220c44117dd430605185cf019e1be427e8a5107a61bd410d821d0016312c86090cb94a20d5c27085b515021ae2860c0a30b9e1be41be81250b6e19b48604abf92e225d42af8abea1832524809ca731e07) (ReplayFast.packedGroup 6 0x14cc05186f91e6a002c01485190d72461c2db8391074e04a443b84fb149a3edc0b0884129c226fc4f1879d131d21066bf894311ea23cc420886b0f6622847ee891382222662450d3090979218602984f10a7d0a3e067805301461be414786f30926139443081d7005202ac150953f01ae1ae47d441d78df200bc0bc82a11516075c2e6934090c32954147c0a309ba028c13580cf00a60a3c2e088a110c21ebc01780791226002c20192570c2207c42d285ec9143028c14785c1019e014c43095590f5f40d4354817d0c32139c20187af20ad218602980a3051e17342e085cf04d6146448d894d11424d7c9a59335142625ac4be88611afd0a3e147877a922702ac91d460194920f4e30082a0851f028c13580cf00a61be42998c1f1516556446f84df07a62d2c00583510b12186c14748df8d5205f430c8b4b1645071e0e581c70b6d228647388e1111e2b446bf89a113c627743cfc9cb1bc6263a26fc1cd03a216da1e9c053266a028c135828f8a3225344a7903f1afd033e02980a30df200b4aa9845108aa16d42e780cf228e1bd2067c02d00561bcc52a84e521f9014e067876d019e0a3c3cf83d300a505960b2892e87a7086c2778e5d09be48a45ab40538f3e033c029802d00560f4a430d33511e6564c57c836d142625a21e9ce5d062a0f4a3cfd05b051d05964cd9309138a244c0b28988889344444cd428f8146014c52a80cf051e13c437c84490b8219840f8881b2861112606784f10146014c52a802d0df2114c37084eb09de397403d800b07560d6c2da844902521be41ae894d0f3e0e3c082858b0c361c74473883f994a4ee23cfc4c507be052438c43c7977a2682147c6a72301014e067876d00a5053e0bb86470c25014e067877100a5044e10d8009000a00a418186b91d9d014e147821b0012014c051814f0b9a0eb408983c72aa200a403c86b9053e035c75043c78436034406983c71d41044e14780090146053c2e683ad00a6033c27885c1266a173c10d800505462184aa880290d723b3c179879f129a1c7c473888f186e044c0a1883f19824dd2430c0cf034e39720a7c28f0436014c05186f9029e2184aa8802900f21ae414f80d70b6d218610d80d101a616dc1e3cc4b0531053e05186f9019e0a3c0048053230e0eb4262871909e20f1c61b93350546092c37c821b029e2184aa880290d72432c179894d02261c7c0a188ed0f3620fc71389e2907f2bac4a3414f8436048c8e586b90396365c625814f11410f1e0678009000a13c405188df20724f9c2c54297a1be3f92147ca55019e13c402980a31af6170433085cf04d6043c1478e5d2aaa0b340178079078d0a3e06784f10146014c6bd85cf0b8209ac0878661266a17341479055129a0f1c14b8e5d035a076c4a4871d11c22b444748c7711ce223c363814326ea20fc3cf836d149e263a1e3c31b0016173c2e0826b021e13c433084eb06ae39741e3816f260a0a72147c0cf09e2028c13580530b824cd42e685cf0546415414784eb07c6253439088e711d223844478c7711522b446f28b71028537964a486c720164d0a5b8d375107e2dc43cf4d7b80a6033c27880a30df229548c3831b00160d441ab83a71cba0df427580291516379480b8771019e13c4330933501461be42db81cb1cba05bc52a826b1af60a640d6820b01be043c00a815d049639e44a6934b0e3a239c44787ff28060aec4978923125a378c4904e79929a1c8447387ff045a246a6bdc0a30df200a46bd4de582de00a413586f9038e04947178661021e06b46bdcfe90de92dc61b6898f1312293e3388986907f252441f89a129c232a44c7483f8e5e35fa0a1ce791395014e05186f900a6001400481430b9a0eb486080a3019e014c0a185cd0b82173c278883f02fe086c004800500f20a7c1518a4f0cda169c6f280dd1f2a0b4c93044dd84362a420a1c0a3019e13c4029883f02fe086c37c8143151601e414f82a316e219b426e82f31af5044e08989351f6224a2089c9431f62278c4be811312313ec639988f312922be47f04d7b9af62532765d3791285379617980a314b237346bdc94f0e6623cc4a48af90e3e353e317894289bb48cc26e90a296e3137454c483f9f3645620a1d05b00a7295405181430b82033c27884ef1cba014c5b894db107d2dc69a9802f1f2a40d241fc00b080623c2029ce5d003a028c13580528287033c27880a30df229542778e5d04d600740a180539c7e002c029913e82872a2c54691ad00161934201802f0d5223c2089c62f1f61033e05181130b8e033c37c883f173a050c015876f0629050e05186f90226171c41f8b9d043600243b080cf05e62a2c181807916e235ec1d681431bca427c1698f9508ea080c6a785b10dc9353e15186f90b6e19b46a74de58436001414f80d317a5050e0028265028535ee10d85c70df216d42dd866d01ae0a7c1518d4f929e1ccc622d48b11e50e761ce8a3296e320fc06781130ec2086c05186f90b8e2a2c181807905e6354414f80d71af616da00fc01f1a9d20fe05181130b8e1be452a883f0d3a1b842da84eb07564daa41fc1130ec2033c05186f90b8e2a2c1818079107e0bcc5b893e109d6082c10e800b06ae16d4336893d188a253c399894311ea23cc24087f70ae6417a622c5c70d9a162241fc7610146171c41f8a55243520fe05186f9188a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246a50dc55d14352d767ca81a916b932a6463940a96a706a45a94c9da1e224da644c1ff2a05312e13292f096a325dc5a8897490bf239c48d8a1310bd2dc65b88949128e31163378944987f0aec1164b71929a24dc5b88949128e187c5a88565187e243a61bc103241930b649b894d0eb242f40ff4bbf9e5a0562158c2b112552dc649b894d1292251c30f8b51055635ac2a14b5192e62efc4b74543928e187c5a8890f136a25cc0f480b70a852d464a38941236622ec66c893a969f19840f84b2384322a42529c6a920fd28161d68c1e91bf124c20191848c03186c2c49334851f1aa430c428d814602741468537061a01e43ac94830eae1d34147821b0536354416a8a70851f01e4186802907a608546a8880f19110a3604e8755051a1d6404e428d813a028c37c828d0a6a18042e686ff051d21864bd8917131a44744de46ff801200bc1d686b11b290a3e04e828d014618042e685cf0b8214d428c828f005e32ac52a874d04d625246e68897052e264c4b5890712fe44744ca4297a66a1bfc9a5944b052d1bfe68e88e7111e250c14bcde3052e241407689208c030274146853501461be437f8601005e0c2c26f8b4a8dff086c0178a7f0d62432a300c28f013a0a3437f853501461be401786b114aa16dc13581250c011bfe04e828d0a6a028c37c802f0b4b1ac400583a70b690a36147809d01461be430386ff0b4a173c2e085cd10c2086c01786af1e4a1d343a5871526ce4cd4179847f051a059466a80d101a63a8414f83910546237c4128971136627144e1890d268634748078ee491bf028c792821b11be25ac4cd8999120e26c44cf8a89117232ca46fc0a31e4a0274357821b19aa037c06880d31d420a7c1c882a3104a0a5c502872682cb4cd40b2428d85e64cd41468aab048605966e681651286237c4b5890726e6248a430c0a30b820a3c37f80a3013a181c430802e949f157c70f4861813a028c52a800b10361d348bd46ff814602743038005092a01ec01784eb08020fd43a686fe8c0f0c2c73f45a58146169404e86f9005e1abc22986e10e962e4c06886071eb64d92303c28f0b4a00bc05186f9013a1abc2da8b9307221d2c179845301ae0344091874d1e4a086c3038a9108fe218414f82a3266a335412588250e4e239c4768ca50f36294c24e8a4f12e22714575d3430649294e4c994c11335293e46f87b8904b25ec48b88251319237e38e8ca911da26044b4932312092186039828d21dd181e2d2802f01461be404e86af08a6048c5c9828f0c03131c64e45a5813a028c37c84b980160e3c5458e7f005d0e3e35783ab0b690a3e3ab809c83af3e54372413fa56e181a089c6f922d6033e0148600813b02743b780ce813b014c0eb80790156044ca9f8a5500a6075c0558079022654fc05180cf0eca14cc37c809d0b82173437a821d0016100c14785a5101e08e4308409d80a6033c0eb80ab00f2044ca9f8a17014a14cc05186f9013a1bd410e800b0f0a0e3c1a8858d0b1238bc7c48f9504ce419c19e860b027d0e3e37c90a704ce131c6ab409d80a6075c06781130eca14cc0158519013a0e3c1c883ad06ae203c11c86110cda12e21c7c05303ae14cc04e80cf015601e4089953f01461d9428c86f90b6a19b449e828f0016087401d8d39007a0a8c430879d137e278c1c7898e90c327844c689bd071f209c5a88c14851f100c1c7835a813b014c0eb80cf015601e4089953f142e0a3c005821d0076027469c479d985a1cc225cc93d09721e744f089c9131a26f463987af969e30523cec73111ea23cc4358af911423d9475d44b9937e278c4f4898f139611f63178fa0871f109c1c7428f8226100c02981d70a66028c0678765101e08e4308866d0a320e9c1ad835d127a253c39891a511e9044e02981d70156033c051828f005200ac35c86f90012086c0898fa721950a3e05180cf00a6075c0558765014a14cc014828f0b9e17042e68e811f6e3ebc0cc8182851f014c0eb80a3005202ac03c83d3149208740678765005614cc28c86f9230e0e441d3893d101e43ac8749335129e562c23e8435233e3ef4338930883af033c0eb876500a6028c14784b90b821ebc3ce8f25005d1e760518053019e075c3b2828f097217043d7879d005d21062338b448f3b1d942e087af0b9e1be43ce44b98df20a1c29f428f81461d9437c852f051e17043d7802e851f14bc54591590a5e237caac41d7819e1d94067805301461be414785cf0b82173425c86f309261254272800b03ae554c29780d71d020a7a25cc0a309ba028c14785cf00a61be425c853f26ba1e7609495528973028c14785cf0b8209ac0878661019e014c297802f2aaa3972147c0a30df2014c14380cf0ee214fa067c0530a32028c37c80cf0b8e1d84143828f04362e7401780ab1a72432c151866d129e11566228730851f028c37c8053019e171c3b0851914aa09ac1478e4f072235544348451a61612f2147c0a3019e2954135876100a60a3c0148533101e35440c18fb6851f1be42e382870eda14fa143c45108aa16d2067c05301461be40678f35050e002410d8a9109ca075c01480ab2a7e1ae48658fa71d9d0a1e05186f91e6a294c051828f019e014c28c826b10c200a429980ab09721ae43ce93690b9e17042e6839109f629347db81611082268414389dc8f3b0a3c02980cf10c2) (q (ReplayFast.packedGroup 6 0x1c01783ad104b04942dc4727891a0ee43ac810f007e1c9c1328afc8e4f09ac13443b98e2e043a104c2151b1e0b4c0cd829e821f00fc087820909564512104c10f0eaa12ac37b87190e9a2d3a087c03f0772043c01f87550eae1d6437b848d0e4e218410485cf1fde20943a693351292286c336894d14be23a44758c7711062abc4b78bed12d12abe4a083991275286e3a580a7188e13ac158c3570b6908263aa8727021e1d6437b848d04121c6427b84b3266a252401e8939129a1d6452f88e918ee00fc37b875910c21d5c2468d6b12820ac448d88d5155e286c5a1c0290dee1d2c0538c4709d600241ab9368955f1bdc37f802f230a002c3588e7f06ae2e62104c10f007e1d54393882500521bdc3ac88610eae13dc25689390e2625344a4933514be25044748c7704124a848a385b7143719b43628c031d8908264748c7711ce223c330933504122abc50d80090cda46ba412c6f70eb200fc41288618d5e330a412c6f7005e39fc3898a8a8a874cd44a4882514be150c475896f218a25a22a1ca5f128223a44758c771106150c0f48beb12751c9e01f85350a6e2d0c28c810f0eae298427b81af0eb248340c3893912921c9c412c86113911c9e52f894111d6220c1fec5470a8a02d46d1410f807e043c1dcc5c1040f405c906410f8eaa081c616803f0a6a14dc5a1848d0eae09ac246803f09ba043c28c87590dee2984358874d0e2616d42db84df038e0e4408a8661266a48340d682a3104a1c9c47388e911d6223c3ef8c7711060ff41dc8977180e26e21dccc3f1aea0ee4799896e877335ac2a18cb303d2317c09d83b9124130fe4d98c15130530b6246874517f2087410a804e96871d0401784b9824a472a103c755002a2d0c103848d007e1d5c135848d007e13743ac920d0e9a198400e86f7021e3af4303874b0d5e29c40174207807e181c3ab87590dee173c3aa8207024630b427c84b8985b123410e807b177f12b401d44b989720c34538c07914e12d0e01f848d04d6123401f8afd809e087452e4aaf85d64834535c18526d9286e95186c50d8e135c9a18c5f1d8a242a2a1ce4312150ca67bd842085634274509895b2712240201fc74d007e25320e4c3511a9900fe24681c9007e130c2ec91da807f123437b803f22d61d341588cab0a850ac6158894483931d6449c81c9007e1d543a686f7091a0ca4655916b0a87150c463c7fb005d0ca6246955b09860ca4027835d1236250c4a382bb2a250ca699a8de5129225144a188ff128e19bc53541c9807e1d543a687570eb21bdc0e48b5106521d0c9738a7e8ff71aac97345438056425a0e4c03f0eaa1d5c0e483b11292250449d891b128602dc233862f1f450ec6625920c85631d543ab8de083931d543ab89490392250449d891b128623fc233862f1ede45720e4c03f0dee1234acb403f8e9a253401f80330eaa1d6437b848d0392130c38c824b0a860ac41d889711bca25cc4bb89510aba18bc48f81ff1b2e42721d8c1c90762150e01f803319f50ec63aa803f00661bdc0e484c30e32092c2468ecb0562379449b89451286157466c42b1898600fc01987550e9a1d5c3ac86f70026365466584f508f602e480a41c98eb224e43ab8941002a00fc01987550eb21bdc24687fb0762231c0e4874b0562440c37a854309d648343048864856300fc37b8759006600543fd88c703921d2c1d887550eae2d0c00a8033091a0ac415d824f143600b42279185241a00145d68105025e23b40ac879b03b61e1a50dc033146e1adc0e58bbe839312340e4920d020a286c326858a94374f8480b41c981720c3c59881c9177d231e1d8803f00661d6437b82690e32483425590168a8701b403b8f8915fa087a1d8c7570eaa00543ac86f7091a33d46b68543118e40541d88ca8918f35842468d6d01720ec4463800a8a8725244a28d6b128e159433789370556150a3fdc7570eaa252400a803f00661d6437b848d1d9630b470f874b0cda389c3fd8029187e3534557895d12a6286c4ad4aaf999e0aac0ff88e70ffe246c1278fdf155e00f406f84b30e2e081c9898cdc987f001c004821f1ae11fee24687590eaa00fc00a8e270dee1d2c01987fb049633cc37b874b0eb2322451b8015187e037c0ac81cb005d389e37b803304ca389c3fdc74b00661fec679c44f09d633cc8c247fb805e28dc3fd4e1f9d960bcc70f8c891cf323b43cd891b0576354a70fc033091a099470f8e278052081c6b6812e9c3f02e41878b311ed900fe3a088dd007d365e473803d111e44942594c2d9292250c317893721e22504474893b18ee119c5b8ccb311fd00fe29a87550e9a1d5c3ac803f16e2176c67d8c2d12992d464bb89750c3e2d4267dc48d19f3130c8ed4c2d8eae1d5437b87590e9a14d46cb8837185900fe37b87590eae1d343aa85351b2e333c29b848d266a36540988c2d0986179438c824b1c3e25cc4bb895112ea25bc4bd8971123e00bc9ff866f1fbe06bc67c8cfb282a00fc2328a389c3f4cd44a68cc9126e336687888e719b2223c01e84b306ba4b126cbcd9716e2379400a8cf496e3004c5b884c30bb242e427a847a9b2f4cd46ca8de5129a365c5a84de589862c726cbc937217a43c26cacee9129935ee9a894850c5e322261fcccf11ce1ffc61f891a9aab25346aa8951213a247a6aacc8919b3333c47387ff21b6) (ReplayFast.packedGroup 6 0x5ec0e4803f17ca0c2427584f9241a00dc64c901700560dfc9bd86ed228e16ea184c6e1198e16245e68812846f13b427b83090cda1a6c01f9335046d0c2627b920d03d605ec0e4848d06120ebe3ae832f06fb1bec3a5886115150cbe37d802b14350c2637d874b05e600fc246866117ca1dfc184832f06620ccc017837d075e1b848c243af800a2354535437d8dc2198424684eb230a018400283af030a06b406f837d187e2e9c9cb46ed93fe002a10fc9d9138e24544bc926b126107ae0bd81c90df600fc24681eb0b7e171437a858109f213dc27688d30d5e087a11bc2370e02210210fd20d091a1bd4625861b0b1e204407f86ed006e087a625c66d09da13dc420866d09da13dc62548d3807e2f9437d848d0e96325c8a3802f1932234c2de4c89aa5225322c0c58103e107ae0e4803f03d613dc6444c978df600ac0538c4709d600241ab8fd899131d745a7d3ab129507ae01f84f709da4cd40f5866d169e312e380823791a2235c57c8c770e3a27844de8bed131907ae01f817b09ee13b45f281c9266a48340c385f102621bec3a5877f06120cbc1988333063200bc2168c4b07c608dc380898b13b226ec4ef89e5169e19d438e878311d21fb463b81eb17d508de99a88d111ae08dc57c8c770e3a27844de898d13b6119c33a91389897123427b8661266a48348c28005075e06140d680df253a2be4931871d187f4acc4f04be59cfe2e66183877e846f234446b87b318ee4a8c2fe855f138a260c5f689b282f705ec5cc85bf046d2e660bd84f7007e14c429b85350a320724017920d030e06bc3ae84610e02262c4ec89bb138e27944bc855f14be239c475888f11062f942a38545016a3832230c8d111b22be44418c1114be26f44bd85470a8a02d42308e0c91931ff457c8a5f119227220bdc03f0a6214640bd823709ee2e6226ec6fb0d6241fa11bc6fb0a6a14dc37f84dd06fe08da0bdc03f0a3214c427b81c91732171437d85350a6e1bfc24686f502f6002c10c8c3f131626ec4ef89e512c634b44984c3f9b66234446c8af911064e5c797417b97320dfc0bd898b13b226ec4ef89e5182a187c787417b973205ec5414b99a66a2e644c589bb13be3e844f24b998e02234457c871d150727844de8c191319206e30e8c970e010df693489e4839307243528cab14c24b9c99c9482839307241be803f0e9e16fc5cb929c8a870c2c97f800a83930df437d803f091a0724303854322d6171437a821d241a13d427b84ed198a1abc005848d0dea08548b5803f06fe00bc18680790efe0ba429e819f0b1d150e1be854309da00fc0e486070df6123440d84f7198a1abc5418c4690370724303803f091a001c004881b005e0c3403c83d3042a2e62557d20d09ea13dc26d816f25bd0df637d848d155e2bf41be85350a6e2dde9bd8c1e95fb0dfca18437d8c0e35345bb838f06f92abe37d8aaf0c0e2bf434d874b061a00bc1c7802f091a48348b58c3e81b327644e389e5122a28142af8bb101b2239a61fc00b00f613ac221844b0b7204a40fe86e5035634f21c7c6fb071d2bf62768afc985b162480b908495fb13dc01f8aaf0c0e1bec66286af15fa0c146168a83142d30b62468aaf007e1bec66286af06362e66265804e969f4cd4420c98b1376277c42089e495fb00fc3bf4aaf8a6a14dc29881c90d3600bc393c7450e4d28164ec89c70c4a27923c3d42904611c9e90684f509b605bc0fa847903ae0a7226ec5370a6a1bec80b858d183e20440858a6115360bae092927283930724182920d09ea136c29e816f14c1072627b803f0a621dfa087c9c7130630644d940d9911e2c842bc8db301da24c201fc6f7021e130c01f85cd0e9a1d5c246926d0eaa1d640e482eb0d4a29742da85b7074e03640058d6111ba520c179894d077324e44a08e791af50bae0e4803f0eb21bdc26e886109ba043c01f848d098649b437b85cd0e9a1d5499a81c90eae232c3ac83b906ee311c17580370de90bae261848d0b9a232c936920d0cc2092c3938a9101b6035410b82eb035a076c49c8941129a4e5c476879b12360aec3c344dd821e00fc24684c324da1bdc2e6874d0eaa4cd40e4875711961d6429a85370e820ee41bb84dd00162a4406c85b689bb1734465802f0b6e358409282688773092c261848d096613d401e847b07c2423c6aa41c98dee043c261803f0b9a1d5c3aa848d09ba07241dc8607140a00ac3578b92940b123418d8727a78e13d4005847b074e0f5a1dcc48d007e137437b810f0b9a14d429b8745005e4bfc2d2410f807e1d64246810f03920ee435286f72906218451f83ad209616d498a81d326d10ee60879167007d072601f848d14ba1bdc8b58cab043a1fec0058a612501043e01f87590dee123408785c10dea0724103837f046e2184623937b140a00dc2dd802914b2451a11bc5350a6e28120e4c6f7091a00fc37a85c109ba0874005837f040d043e3aa83b9046e043c01f86f7091a150c0e48d4d000e002437a90a704ca087a1dcc755046e2ddc01f86f70a860ee43038d4d071e0df21dcc237007e1bdc29a853726f60ee22a1c1f109ee19821dcc4f70cc207c460f42378eaa12341dc84b30e4e043c01f87590dee150c4308237009e24240038c46846f123411b86f48a8712341dc84f70e4e13b4087803f0eb2146429a85370a86173c132804f0e82))) (q (q (ReplayFast.packedGroup 6 0x5ec0598385241a13dc0b78109233a163a0b7c4f715e248340bd80b3070a14dc29a848d005e0c2c0b78b4b009e1364906817b070a0c2c2a19017079e37d25d2c6fb0b860c22059c4610a6e14d4059802e82670d740998ba482f3427c0bc40b381661ac40d784f7266a19b424c870111a2235c57c8c7714ee326438e813319e627844de8eb71391150e26d920d2b3e150a1a2c9ed0e1102ce29b8535005e0d1426d848d01662abe10c8d2082674cd409940b389ee0d1499a920d02f602cc1ae83770962002c10b80fd048a092c38488d102672c9457c871d263102ce27b81af068a4cd4906818709b214640bd848d155e1c0446888d711b22c9457c8c7714ee220c38e8c9913b630fc4f089bd263219bc51a8547196a303c36380b3026628e2557c6fb105a50021a2c5370a6a00bc27b817b155e4cd41da8499068a336437d8c40868b4cd438088d115f21c744b28933041a0d12679c8d111ae2be453b871d1aed33666d8870711a22be438e8fba955f00fc1858aae9997037c5fb8942996b104c2a24c418ba241fa518c9db0abe27221a2ccc913b627844de8c4108ca0d12416c3a706b50d16380933f11a22be4438834506e220b49cb8c3f139228c449945e98bd24232620c9e113a62724337881a98033acc4a1455995f215625c2c5d102ad231e4a08edd127105ee01f817b1295204e655822f8ff613dc945417b89da05ea0f9ce75005a10046c6417b845e07cc34a817b007e0554409802b09f2483427a8d3708f230043094813845e07cc24690d103e608bc27c920d1a6e00bc9e1822e902319048e8858a8e47042472f41f3918e1c8c0f9817b0066047c541881306ba20442c64b6b80ee13aa541c9491906250a463c1f309ee05ec3918033118e19b4541870111a2235c57c8c4116d61c0446b884314ee234457c866d006612645c28cb4998731844d94b858e02234457c9425290a1c044688af91e3a235c53b884318ee119c362862f0c6a330c233839b1709330e494839b22ea330c1dd4cb58cda25644b0839b18c2119c1dd90f312b531d694c8588988329dc4de898d13c20e6c6308467170a2722463c1f309ee05ec11789450e02234457c894d118e2dae4908c4112a5231e38088d71086234457c8937188224bc493846707360eec1ae93d91ab90c164f68b6a83e707cc391822f09ee31d41828f9b118d07ce117817b0d5a13dc63a8307241a4f0c30d870111a2235c57c884314ee07cc38e898c83e713dc64c871d03e5326638e89d298eb00fc27b877e83e731d41cd835d241a4f640f98171139232640ec4a8382f62512391ca83007e1c8c65a875d13bd32d601f8723131614c44dd822f14c22a0c3a989e50a32483426c8cb51f41330e78c914d0f5218bc41883748e472a0c3ae85370a6a1c8c0174cb58c36526a391c5190a621c8c11784f7196a1ab438088d115f2483426c871d02e2186c30a4cb58e02236444188d7108626f44c689e10736119c8b483be8e4714c40bd85190e4532a637582829933045459d4a83845e14d42988a830d2a05ec01f815509f2483427a84d91a6e11e4625c615180306643724a83807e252c298851909ee300449d8a830e02234457c86b51832549a600c5370a6a3fcc1174813a9861c02117c4ed045d1a1615d88e2845f08bc230c03f129508be342881309ee08bc0bd8461006648343ae93451752186c99a8a6b8212162a409c68502f61184117803309ee204c08f8ba714d52f260fe810302bd29ae9068b8714bd210622c8c009027210440989fa8d0b13dc117817b17921d7495489d3131a276c4bd893312ca15945c7839b11a2235c53b8b630b3a1a145354bc989ee05eca0b822f807e05ec117875d296108be27a920d007e2f24258822f11a7085484f942b1b1d08be5e4803f09ee13d4906846102f61234469815516a23f041bf8727001601ec18d822f09d6110c372819903463da25e4c03f09ee13d4906817b11a60554625830b061a2f2464c8fc11022164264cc9fd030e234446b8af914ee253464b8947176225c43908bb10e3a0afc4c1802f0c562d8c2169572992f27345d889c0979305ec01f815517912d464f6870716a22342625c17b007e05545e48215213e0a640b7819b033205cc00a90d524452f264f6870711a2405c5a8c94d16a225d4927897096a327b438388d115f2360a393c0ff0b151c8e4c289b51832273a230c5310a6a13d423c920d11a613dc01f817b0a6e0554230802f131627644f289d10d461d740fa8727073615944bc86e512c60aac3a2861b033e1c8c0ec8cb511cd1186469875d11a605ec01f81550a6214d427a8479241a061c27c84f70a3229840d786a303ea1c9c372866308c21c02393c5310a6a1a8c3934a7d8e0229f48bf4a6b8d0640324ffc97913a2271c502839b13b215944f289310a9e284cab088e706c2223c44d8f6f21be16740618bc882f3086c017817914fe0a62469c03f02f652c2420cb5112f5204e46888d715f229dca974237939224cc7dc8916839301dc623417b89da05ec35281c90df6123411b9483147e0ebc86883ad209616d40e985cb0db2184c906817502510ebe3529483007e483427b8dd317ca4f8c3bf4237a2ce05ea0f5c6a51ae6100c1d6904b039a1b64309417b839212340bd81eb075e13b411b43af8d360eba11bc4f70df608dc24686f503d6) (ReplayFast.packedGroup 6 0x2c9466481af0126266c98489d7125e27144e78e731b7e2aec3598a3c81271c0446c8883119e235c63b8093125a249c835891f125624a48968e591e5237e41d0906881271c044678b6f11a22b7459280931332270c4e68e7309023be48b083a11b7e28f2049c70111ae29dc63b8093128644ac38088d1164a2f6c56e90648127264c4b58995132e0944838866f1e9101c64a583af0d621bec049803f0a6e14d428c836b0b8647040928c1f1e620e44038436b8e02233c1b5930913ae24bc4e28961073b157c439436b8a321c0446886b107fa0f541b5892d125212042af93f486d71c044678b6f11a21ff456e81af06d6270c4af940d090239cc77c80e701de36fc3d28a3b073a28221b5c701119e2dbc0d7836b11ae31dc46887fd1b6e13944ad8971121a41bc71293c51b4619cc70e44e591a22c94467855f2256317c8c4881d10e50ff638088d91106234459281af132626644b58923132a1acc1fe44db8ba220921eac8cf16de2344592810f06d712042e88125097a0e442dc41f3945244aa087c9b71366249c62f890a812700fc28c83af012615bc617870111ae233c53b8b6f27264c5cabc82a5041a31640f94093875e00fc28c810f0efe14d437d85370dfe295428c803f14a213ec32f86f504160dac2c085c50126163c4c589df137624c44b18979122a037c60a82a5049a34fc43f436b89ba0dac7174093807e1bec29a85370dfe295437a820b0cbe14642c085c50e02163c46888d901be1ff44418093112a2b7a087c3d50e0250f446888cf11b22c945b788830166151470d84510a86043c272855f09b5150e4c483b71141139630e810e89b71c044688b2509ca306426d892089cb26245dc89c489b71c044688add021e41945fb44519362266a1eac98b13b2277c4dd89c7133a30541ea8de2875f0c2c3bf837b94a2136c54043058de6139454341f3933625fc6ac899682f726d44c99541130102ce651899280e3233c5b78450807f01c43ae920d00e202cc34a84f91a6e39d4a0284f5091a00fc0bd800b28b62aba01fc0b3007e13dc4098305129505ee059803f02f601c409981f30d2a483427c8d37005e11bc2008c4a845f1bec5c941f380e202cc27a84f903e5081e014802d0df62a2ca4141f39a6e52d20b7c6dd038a184a059c0710eba05bc90684f502f602cc25881f3007e13dc1c28b4e83e700fc46940b3a41a13e40b7803f02f601c409981f30cc602ca0f9c03f09ee2d3c0bd816f09ea483401f8071026613dc10a909f0a8630fc01786a1042a427c61f802f08de07cc6c78b5303421b920f9c4ad07c2004c0fe86e50c364384999417188c213aa0b7c07102e21d740b74171807e01c40bd81331f82196a0b7c03f09ee2d444a541338b920552059c1090b2101c627680b302f612340998385070208bc0388219009613dc103816f02e2468401786ab03e648320b8c17b02660e141c0822f00e202cc27b837b02df17a43354071807e05ec099838500e205c4117838106ee02cc1d787fb0cda002c906821702ea03f406e92c3022a54340b747fb826608bc03883af016605ec1bb84f70ff605c40178d69001648340198217003a05d407e8a450482091c06e92c3095e052419443af816605ec1bb838109ee1fec1c280290d5a002c918821716ba19aa038c22f02f604cc1c080b3091a14d429b83af0432012c01786ad0076139c03880231b5617a60d581a918410ebe0bd813306ee08bc246800b0e7a35b2117c4f7007e04cc1ae817b070a08bc0b880b3040e524a1bdd3c32419081e6558206845f04cc1ae817b070a02cc29a8537005e32ac27b803f22ce524a0b8c3af016504ce059817b007e04cc90684f509ee0ebc0b8822f000e0864025837b0066405c5a988b30bd21aac0f945e988f60ecc2f448b38206406c610437b891a44fa117c17b02e202cc09983af09ee13d4906803f091a08bc01988dd202e11ec459866d06f60f5c2568b9886f70e441bd89df138e27944e8862f0aba436438e437b8e02234446b8af914ee0dea5ccd0170bda0f6c2f4800b0206085c0ba8245029203721bdc8df17320dec2cc4b999382273c3178c9891bf272459e89d29167483427c940500160ecc10b80fd02ea0f5c5228bca845f13dc0598cab116505c60598133075e48340b88033202e00fc27b817112961c044688af927de25320b8c0b3026605c411748dd805610048c248b38166081e3fd928a82e302cc1d784f709ea48340bd803f091a00b465586ad08f600cc9ec8171000e081c37888b3076613845df420797321d2a0b8c0b3005a00a4655803302e21ab40bd803f11be002c91883b3035206942f4956d02420c1c136815682df250c4a5894524862b32099c0b314c21ab446e411f8bba48f207fc257123502ce276803f129605ec059838509ee04ca059c11f01fe02cc27b816f02f612345d28033040d2e9637d8ba51ada20b4a054bbf977e0f5a620c10502ad2bc62e19016823f00fc08f894a88c3112c1ab8c46823f13dc57880ff8166047c2308ca11882085490682d30a8630fc07f802e88c3118427b8e32987f0c2c24d41738d5e00ba08fc03f1296047c41b8c3f02f60e1408f920d202e17745038db281ff00b40bd8385141e405c07f8173043617749614c4182f630b61c285c3185930fe0b784608a870c3403c8f7682df13dc9b040b388c2)) (q (ReplayFast.packedGroup 6 0x12143368c77035e52c421888ff09cf300c70e86231b451216185874b0de21cac242409386d60c2c6558319050a00fc0d7853503a242b40498cc90e02235c53b88d1164a2b7424088cf16de139c55d894909021c044688add164a28244a191791235139e4e689c117ba139a29ac70111a22b7446b8a77164a32ac1858319035e00ec01f874b0de2121452682d70816024c273894729fa2522273c9cd136a270449585210d6639cc51e44db8cde1c0446888d70f6629dc611917517a205a47c04485987e2942218c5dd10ed0a163a989390df61ac401d8e7f03a600a4303826d06d61d3c4a082851296148401686fb0d62074c916848105e61d4c0d78949126e250c504870111a2236c56e879b1b7e490c1bdc08d068b41a451d82a7064909b6003826d0b790a161b5803b090239fc0e986b10df616f41c884bd0ff223648f9426d89260d5c8c241f98b82307a01dca6104da146401d8cab03f21d648fa893684db0ebc0fcc36b0a3225040bd91f283b324e449b89fb11a22be458140e1981e2502038c6491b6a3d6201dc03b0eb2252c01d875d0076146403880e103f207644dc41f982f226dc0ecc70102f7234446c8add1e2105e638088d115f253da070c753007501c601f899913361d4c5d5899e807701c43aa803b007e03842b78519099a07640bc870111a223644418add15f232f435a89bc82f3264c4cc930712d6265c4aa899f13f60aac46888cf16422be44048b6f19ce43c4316862b0f4a05e443884bd0422075a0bcc7c70dd62f8c0b48e6481c305ec1da803b00e2055401f86bf035e14643a780e113b226ec4bc89d1133a27942b2848103f224c40bc89c71762239c4758ca510d6220c6df8ef90a8a0e8451041f993a22eb4473886b1ce233b477c40e1807e01c43a7817b0076055428c80e102f21c040fc8cc9035e234446788d9164a2be45b788831df2253464b83a104da26dc4ba89c31bf24b5c7c6935684db2be456e924f12e226cc8848bff0e4232d415e8a3c83f326644cf92ed132905e629b853511162e1c0bc8aa281c30d1401f851900e21afc01d874f01c205ec1da81af11a2233c46c8add16de220c77c894117fe151465a93bc81c3264c4cc930712d6265c491899f057609445c788e311a2233c46d8b210c5a18ac3fe8b6f0f36339c3d687a50fe603843fa84bd041e075e1cf8a3281c31bac5f1822d01c24a0a0bdc4cd007e146401d80710e9e05ec2b781d709021c0446888cf15f22dbc6088bb31cf5075e4c9899912d6265c4aa897f133e0aac1cd870111a2233c5908af910122dbc7948ce70e3e52a42fc862d0dd60a145bf8f1a82f701c43a7803b035e14641b5817b137625e44e8898b13ca5504434886b15f221fc39082bd08b905ee1b581d704e600fc038874f044200ec35f851913fa120446888cf11b22c8456e8af916de220cabc817b1df2515c5ff8ce70e421c742a28cb5076e18b4218921283b31d3c03841d7807601c428c803f127a1d3c0eb89d1131627942a795411a361c820ebc34500e2075c01f874f007624f40aa88d1119e2dbc28c84811d32515a0ebc0710e9e00ec0d781d713fe262a0ebc03f00e21d3c83a803b80e200ec2df86fb007e14d429b8c1f0722146449e89a7266500ee37d80710a3207643a7803b02662e742d281d71e0107c64d3870683af1a8c185807b16962c5c0e2909f08ea075a01dc0710e9e00fc1bd803b03e2271c90c89c883e307e49d581f083f326744cc896b12aa2654483899f04b60aac9c041f193162794502836d28d2276201dc943007e24f4371803f03b214d4038830b0df61d3c49e85370dfe1a8c0f88b770076262ca3589e483e300fc0ec853500e20c2c37d874f127a14dc37f86a30db207c401d898b140a0db49eb8d748077120410a8a550a321c0446888cf15f22dbc77c839103f201ec01d8b17007a0a8c5c0836d24a107e652a800b0b7a0d6c0e684e70541076637d8071007e12140998b9d0b4a155c0ec84db199e24dc4a181f912f225d46db855f242107e62a189d9125a29ec48841d983f204940ec826d170907663518d150e8a07622abc03f00f608743a78d51039d121601f807106f612122a1d3df0abe48444a544dd92c6257c4ad89532706157c87344db933a25ac4aa8995124629ec48344858e9e225c6e689430c4a336406c437b8b961372038c071090a00fc05186b10dee14d42e08e0106f616dc09281271c5e4dec1e2826922891216038803f051a146449c8941016e1d344a68ec114bd0ff6878894c875f1d344a6437b807e028c35886f70a6e14d42e0837b1c024dec2c490170e9a43aa182c5cf09b901c64a58947075e50fc1d7836b0a321c044678b6f1df201c40d7894507aa24dc185873d06090f56240870107aa2342182c215060a1bd21ead44f10e10ebe4a58947129224e4038836b0e02233c5b785190df63be41c885370a6a0ebc60f85810aae1dfa1d7c701119e2dbc77c839111b2220c35889411bf22d6c49d84db12861c044688b2522562f6c5ee8367208223fa1bdd1c10b86049c60f8a55074e49ea038c94b12920dec038803f075e1c04467891b07aa25d4433895e87ab12041ea856510e624da1eac97310ce25721d7c96b124612144aa437b9236251c49c870111a22be4185954506f625321b5c03f1279024e38088cf16de235c53b88d115ba) (ReplayFast.packedGroup 6 0x368a033c03f127a1bec049803b099a1d2c179830f00ce033c49c891b13da1c1c46887fd1286469c272895e819f1bec2e8832f19022952033c93d13da1c1c46d879b11a22c9405980cf1236019c0988e0909b9033e185897480cf27b438388d71086236c3cd88d115ba019c4af81111386261c2408f2b072e36fc0f0837a80cf27b438388d10ffa333c73688db0f363ff44048b2503d6121479582a5178a07841408da302d23a1c03386730f96206c7fc407b8e9e033c179807b02a2252c4a48939128207ce58f88fe82a3171443b407b819e0c3404981730e9e01ec4a441158c42188c164407b9296250c03d80cf061a04540a8894705ae085489580df244501ee01d80cf061a04540a8809312864ce44a389ed0e0223443d9861d20e20d740f9855f092a087403d872b09d60a7c1f181610c0907ce1d488d718ee1bec507821b0b7a035c98a821f08ae07cc49c421f89d20fd4526829e83e711645b841518df6024c2e88b92822b033c186809302e61d3c01f8115127a07cc0a84115822a00fc06782f30e9e24f455f81f31372277c4eb9309138a262449789ed0abe0db48738b8104563fc20f9c03f0e9e404c08ac74f007e07cc49e811502a3277c4eb9309138a26242af836d21ce2e0406f803d2001045601f874f127a09b401f803b0e9e07cc49e82d7042a054404980cf061a00bc179821f052a04544a14295800a125403d812909d611842dc41158e02234459280b311ae210c46d879b16022b741c7842d0df6114c2da8a5d022a43fc1c8847f13de31cc4898dbf12d2241433a808d205e28f210fc03f007624f41c786fb043e29540058b0f00f613ec104803d052907ce3a78949007e1d3c49e81f304db09b4a1e41f3807e033c49e870111b61e6c4688add13da00fc179874f287a07cc4a1421f8246114a0a8c03f0e9e024c2f8821f042a0b5c49e8151053e0fb4800803d052a277c98489c513120db45c04295852a1c044ec89c704da12042af861d17690a564688b25128e1aec4a14151842a01cc03d90ef02a20a4e5558242843f1d3c2f8803f019e1bec4a4821f0de6124c24a800b024616f41c88bf3052a037406f894b0e02235c42189132256250a10fc03f012600ec3a780cf05e60c3449e821f09d6294427d8b9b287a061c203826d085a27b438088d111b62b743cd81f3138625c44c1808d0cea0da451e41f386da261c4b48921011a07ca10fc29314b9033e06786f30df600ec3a5809302e601e414d82db14e1033e37d803b0e961abc18d80cf043e45ac2e195970862002c1bc8462843f033c37d803b0e961abc336874f007e024c0b9807909d61f84623846114a20cfc0c3853712920ed42e8943d1122087c24089ed0e022ebc46888d7164a31dc0878f09052e011400d87a5106628cc7a58372852f227c26b40cf8df600ec3a586af0cda1d3c049829722d600bc03c80cf09d629441a987290e56163c0cd829c852f00fca1e901313361ee44e2426d93160db44e34207932628444d94093807600a401f809301461ac414686f71cfe074c136802d060a0a5c1038fa720950c1601f80a30d621bdc014802d14aa16dc2e686fe852f00b401f809301461ac401d8e7f03a61bdc014828d04da311c14b85cd15150a5e014931f005a1ac473f81d30dee48b43a68755060e1bfc182837d00161c5401b88cd129224f46e68297112d14de176917d237512164f6870711a22c9440481eb06164e444908de312510c2e4b48de312e107ae4a98de312b5024e4a5803f0076024c0f5830b0066121449e894d09b73a6494e44858616024c242875d03b112160498a8312990c2e0f5803f012600b401d8cab06160dac26d86a302aa1d2c37784850a6e162466384270c4d14de331865500e6424a242ccab19921d7435f8481035e00fc38088d111ae233c46c8add15f229dc5b78883090a2aec29b89b72a2a276c4e1897506da0dbc7c691c28a6f1c044688af90eba14dc722897a8a6f120438088cf16de32ac66488d115f2121446b8a77157606bc4a691090e421c7415e915e8a6b1c044688add1f8e1e940cb819317ed136e04981eb19560dac29a84db1956251a26dc70111a22be426d8add090209cc0bc89e113521c84413871d1f8e089c31592128a6b024c18c877e89b7273c4e98c4d1399121664b89d2850b2a7c082802283d7024c014802d00761bec73f8be50c0e1ac418381d304da48b45a78e7f03a600b41038b9103d5024e3a780930ea624e2049c485050a024c4a442858c924f0c5284093807e0a141b580930ade06bc4a28937128e0f5638088d714ee15941ea8c22890b252401f828506d6024c01d80330ade12143568941128a1c0446b8843005a12ee4a1928f127600fc77b917d05da100c1d991ba86f70dec50444859292251c1b58481007e0a14049856f0e02235c53b8cc9119e2dbc26689451576234459281af0cde28d401387910fb6214c26d895b0c3a44bc843811c8127252c049830b007612140e890ad0cda0dac65582850e02234446b8add18ee29dc29a85370a9e275c2b284bb0b31153e65589470e02235c63b8a7722ea12044678b6f0ae206bc2b28b63157625042a1c79110663e3c8854537835e27344da89cf125614847398537130a10c4273890e8a6f3a143e245359956251c4a4870111b2220c1428cab11ae25046fc803b0126)))) (q (q (q (ReplayFast.packedGroup 6 0x1d540b987590056076437b803f014600ec3a582f303d611fc3798493092a29641d68ea10b6a43fc38a8cd502c907ae37b802b007e028c5a18a1a82e705cc033803f051a024c9f6417380ce1bdc01f80a3012600ec0b9874a83b31d34033418d80f2311a06dc6570dc903062df85b480f7251c4a18feb1291019e4a5803b00ce01ec06081eb03e61aac0498181202a0ccc19880db0066100401f81d91ba6186482c8e8f23be055c6bc8db10e0e1634468835d0319060620086ef1ba6186446e80050301036e01d806700f603040f581f308021aac01f86fb2906351c3ae8dd30c3210ac1988e8f23be179c2db9273000a036c6d088dd1cd21c1c23f822b91a22b74a1c41f38172405437790d10efd07ae01f806700f603040ec81eb129a00ec04981f30066136c49e41f3a7c6520a0f5c1d9018201ec0f9803f007600cc0f5893c83e7019c03d80c103b2024c352877f0b7e20420ecc0c100f607643ae8a83018225320a6c0d70251030603380c10d56100477b40c180ce00ec03d803f029a1a9401980c10ea6192467f858913da0d74a0d418d95ba4ee2060c75300ce00ec3a7814d0d4a024c03d836b0e02233c5b788d714ee00cc3368939128225144a48937005e250c0628c612232157449d85990722030417a8acf2486236c3cd86330902234456e8dbf0aba235c53b9175119e2dbc062808d1d59030601d8067090206344a0870111a22b744a18dbf1292236c3cd8a090f6a1e0c3ec85350182096c0f940c1807e047429b80c1001629545b541f383d2421c1958633016a28ea0c6cc710bd9053603d8067012600ec0c68a3f06d6053401983b323aa01ec01d803300ce1d4c0498f9104561d3c01f870111ae210c4a089451292250c94785371275053603d80670126053432491d50b024c420a6c0670df60dac240803b031a1d4c03d8a3f05e61d3c49c89411292250c38088d1119e236c56e8b6f0f3636fc0a685b70b6a0e4477c852103e627b44f8812311c907ce0469069190d05361b5806700761d3c03d818d05e61d4c51f89490e02234456e8941127212040f9803b00ce1d4c049807b1f2208ac01f82ed0e9e45f451f904b04da1d3c01f814d0be109b637d803f02462394a1c41f3875a17440f9422ba83a13aa0c6c06700761d3c03d803f0126520c019893d23aa1c0446b8843128a250425d894880f7019c01d818d00f61bbc3a3822b08024cb430c407b80f6019c01d822b0d5610046628a9914aa4342115c18d061a08aa0c6c067031a1bc413686ab1a923e5453293b484db01ec01d80671f3608ae049802e831b01ec01d80671f36024c33c407b80ce01ec3558093267200ec049802f1c7e01e4a9f800b14a21cac9a9407b807601ec0338093005e1004528872902ee1852033c94b00ce1d740c68948843f0cb446841698abe37ba0aac589202e43aa033c94b02d2019c0c6894902aa0dac71981eb929a3a6446889fc83cf251c976894282d3063401f806702d2252449e894d0e02234490a85bf1d3105a60338169128e1c044688af90df600ec34d874b061a024c36f85bf244e00bc1c78d130df600fcacb8c8b153906360338179128d05a63bf80678ea6019a0b3cfcb1b4505460cd818280cf252c03381118e9e2522033c067128d03161d080c480cf019c01f84cd022224f4240870111a2235c46787b314ee2dbc4a2866f0aca45d455d893710e208443c4884d17a2059c1ea411583ce188c36341118222019c0a8893905ae08544fa803f0e16234446b8a77119e2dbc49e848111b61e6c63b8add044209cc38d872d128a19bc2b28abb03d602340c68e9d022a05a20c6c70b11a22b7446d879b011a235c63b818c82a3044403389390d7e332416b821502a227bc5398cca82a31c0446888d714ee31dc59286bf199208844a2866f146a29cc4a1888d159e300c363912f03ce1f52088c93900ce27b401d870711ae29dc1b5827301261cb4088842d02a207ac38388d115ba236c3cd808d11ae31dc2168a77128a15948ba81690c42188c75641eb928a28d40df82fe831b28240b486211be505a636386c51f9241a20a8c0671889044635f86b7005e01ee03c830d0e9613ec84940678ea61d3c4a4894b00ce01ec0a889f280f724e403d870711b61e6c46b8c7700761bec03381111282251c0a888ff163e07a417982f504ea1d2c195866d016a139a088c07b06d600fc38388db0f36235c63b88d115ba233c3a78067022225044a3930b011a1fd40a888ff24de07a415381691ffe300c49d861b17fe170c85f41698cea17d48a141118e0e235c63b857100761bec179894105ea1d2c4a3866d242215ac0a888ff1ffe387422f854280f701ec49b40678e9e2524033894a818b148477c4067807e01ec3a7893d128e24e4921806704421334088866d12861c1c46b8c7711a21ecc30e912b20e2206c4a086c71806117c0c681e10f6a1e443e9885301e23f440628602822300ec37d874b12860bcc4a0870711b61e6c8958ffb11a22c945ee88cf16de235c63b8add0902023410f8a3b0cea3a5c5044067807e333c4f6893d00ce19b448d89470e0e233c0b4870711b61e6c46b8c7711a21ff45928e6d02223ff40f5416992e205a44a841eb919e07ac46b8c771286087e30e881b20421b1a0f5c959136605a6240839c822325044a189470c3a206c35986c7036a) (ReplayFast.packedGroup 6 0x14c686b8b608a4324e448d893d195e010c49b8fcd051a24fa273c4e70eaa253a273c05308c6148c4a184630e5a118437c876f127202dc2a3887d10f62be45688bb109bb1cd43988d85128e0bcc33682151b4e12ee6b8940a87430a8c3ce436b8eda1d541b587dd12810dae3b689410ede24e402987550ec20dac98584ba86d71db44a087550fba1d843aa894d129e1dbc1d08ef10df21dbc43e887b15f22b446c282150e420a8c6b8836a8743171c37c87550eda1dbc1d0894f128224fc6d684871272137443584bd07223194398866d0b69137643f8c068743171c3b087550eda014c3b7852109ba19b434984e7042a0e8226ec48d11aa14c426e800a8a63123437c80090b6a16dc1d58e530a620a042738215277514c601481288a43232c2e386f90a420ac615886e1235d14860298f270eaa1db43b7869d0d3e148418884e109b22f840174521842a12b495044e7891a2a42272c493092a002c0918e0289bb085c54844dba6fa25f226bc36d1275081e4c9820709391186230828d00a61d843b6876f07aa36b42318939097702dc2a3887b15a221f457c887f194a250c49e894f129a2c346df8f8d25d22cda230c76108c1121605b894f189e34a2230c76f08c2118e3b6894088c353d44a78b3711e62be490f8936886312044c943f58a523be21f8d4e100660f521f6c939215e25321dcc29f0532029c7fa43a1871e24e44a7894d235224da1c7cd9f12990df66c089e886f73904398417396fa1cc2029c0530202171c54f821715ad014e1c7837b06a22b8437c85c70b121b348e381290ec21d540b9876d0ede0ee4793824b26ba1434029837c86f7171c37c80c106f60e821dcc76d0df2171c1c783b902e6131a1eac48119f90ee61bc83a715c20e820b9c76d0eaa0e3c2e38b870ede371c1bf848f004616246b18e53129e1b3438b8dad1c023e541c881731b0a23d44358ded09790e867da80c0873b02dc4b5438f8eda1d8437c800b1ac2086437a84950a190df64a08939129e2534642893686f71b347b8436b84ca422c9bf824286a727a42518730869f4274a598fde867f3ddc859829a865f2934ab7432d9282246c49c8deb126d0c6e10d8b56861f51fc011430b8c62444a184cb6f20610c1e076862f1ec50c16370840685b71ce44a742c9874e0de41ed42978de60d6a14ac55d17ed0a0629d80330a7d005e019801683ef04940fb815c84db0b7493a802283f3170c2c441dd891e124400541d984c60b7a0c0c5d90986480a0b9c2150486428402691d882cb36145bd953282ab24dc8a6891a81f71d0492d40cf89ee14044ab851f12b1025e0b5860480cf5424a78403f8066253a01dc9a11982272a019c0330eae00ea019c94b00ce00cc01f803b0a621d7c016802b0d5606041879014807f1004355803b0a622a6452a8e5d09d650149b5403380761d6c0338097129200ec3af8751205614c4019803f099a17cc4a68939126e2514985870111a2235c4678af914ee2dbc8788f231e3e186c31788491286033c3748211157628cc1f8839f0b120d741a740cf996221c204bc03b0eb62524033803b0eb61d7c3a8902b0a62520c17986a5129a24e449b82ab012e234446d8af91dc21e6c8788ccf24de186c31780931285025e3af89fc812717147b8406780ce252a03dc105153d019e033894700761d6c5d5894880ef04042ca406d993a24e2033c03b0ea2253201dc03f00ce028c03686f70d4a01dc2e085b70eb20764049803b0252035c06886130b1a186c1ae807b12d625ec5a08bfe80f7019c03b86f7007e028c2e0806d0d4a0a342db8093007604a4068858d06ba035c309861b228e297423f81d9129a24f424e8ca511ce327201dc03f00ce028c03686a500ee0a3401d9483147e1bdc3ac85c10b6e0764091800b14aa2c8c4078e8f0c26186c49e8481129a50e465288e71da501de01f8067051a028c03686f70d4a07643aa80770b9a16dc40792571d1e184a03bc1d9007e019c37b803b014601b43528759051a520c51f82f30eaa024c03d83ad209616d42e7871526d2451c00280d119aa333c1dc959480db019c0ec8755255a019c3ac8939007e019c05181d900761d5403b85c1012e024c03d80cf00da1bcc52a80fb08fe1d64146893d129a1c74476879b126e0aac0aa89491ad61a641ae8ca681f7048c07d811f0b160374214819f0ccd033e2e086f717262a6c0fc40978076019c3aa807b007e019c05180770b821bdc049802f00da124c24a81dc80db00fc03380a30dee076403b85c1061200ec275880f21d601b45ef802280f71bdc01f828d01461d644304077807e019c14681d902e61d643aa893900ee1bcc23f80cf0e86028c0b285cd007624f403d894117c2025c38b908f129a54a447388eb194a220c24e835d188501ee01f8067051a07643aa875904d901de0338755007600fc0ec917b019e05940b9875900560a34051807b188e01dc0058a91042e09b699a894d1042217a0f5d30b287101ee3368755074e0d6c1f18c8911d222a403d40cf80ce00fc05181650b9a1d540b987590056076414686f700761d2c0f580cf05e611fc3798493092a16dc87f893d0b9a09b40098cd5129a1c5ca9488e7194a127424f835d007a0f84123934f08f509b6464881f126e4eb448d41f386ae0eb20b2c03f00ce1d540ec933502ca19b4781416580ce)) (q (ReplayFast.packedGroup 6 0x398c0b547958abe187460187951175143e2ea888a819715a443880cb0b390a9e17a82a724a901c677180710a1d25b61c180149187085c461453b8a763bba189c3130a4600cc49a490d872224324abc265020e024c0af81a5020e3eca48ac0091bbd244e84484d0921b19b47004905892e35b2472c8e50a3626aa472c03325a5080e10186e48b07160c56b48dd8432012412348d58092002a469c65f14d523261e1929a8f2f09640f482ab05ee1e5c5b648c3842a08649c391e2916719046ff48a598621cc2450c0091c0522667d5844f0c2508768b586f51c5e08741bf800a808f011c02f445388a616ec701937b1131227e819903b04660ae47514365978e0d9451d48958c8622544a64897842a0a7a44ac695129e19b430d82f314c507fe3998b7b03fd0b6e4708ad105b52136309844f0c2d107e3098619083e10123f4cdcf097906262ae836706de226c2418b390cee2cfc3fb8731019623cc43787b309a210dc3c487e9109a0fbc30e8d0f152e2e840c44891931226344c18c9b13090c5614f8299014e0c52427c67720c510be83788f511e623e4652886b10de220c5ff880d162a1344836854500ca10bc42748679f5a246a3a2c49715211ae627c80a286a70d4c4e9466590d632941ea8827295119860bf8ede85f71a3417d87328c13295c38e45678ace38da248c491091e002c08fc385023d0f5e1d3837707ad17b62c5858902122c1a2d5c5c5240900d637980348b4f107c8e98608861f1c744f442df8de2090206ec12301b90b661818298852f4e148ef42398b6e114c35c40bb817610ac09241a98ce2277a0adc5cb0402055a092c26105be0b7418740bb84c2085c10c80bb0016056c09281a906fe10a47c3826d0476219a0d4c42b024a02ec0ad8ae10cc23e1c3788219042e002c1308023179200541d386cd0b69049605d815b0de2086410b800b0de609843b4823915c210ac33281a90cca07ec0af8157002a04941d3882d0b6a1b8435c8033081108e6130837f085233ac33281a910cd02ee13085cb0ba2171405d8429052e08e4675902d04d908e63a28238852f17442e284290716172c33090771abe169c00a82d8817710ac2e285d10b96086410a821704c20b7405d866119d6199400581fb002a0b642d582970ea617b497d84088bdb00ac9ee833d0ed602f205dc2dd0b9e174410c821704c2186c11c804d1432008c00a81fb05b204942d5800b0bda0a5c1ff802f0a2602ec3af833d05e647cc439c8d1119e2be4568871d241d056e11c823b042e1bc4379804d1432012c130800b10ce056c01181fb02be00541d3882d0c1318242da486788520ddc01180151715056e3788a530de6008420f907906b620b42d8801502b508e611c88910de2294c433842b10e522461308f95048521ce13091fd28224c04335869320f1219e1308866847317142e5826123fa08e4433d1fd0a0d00ee01d92c090c31a4c32286e50832184234fc69f0d3a00ba42fc3a91b1520964d5892f1372278428d8821816e3b045d642058332081240ec04d004517de4678ad111a221bc2fb481b8f961172409c007009d20460688128901f25f4019896c8ff72f1c401834109411fe63738af910de1c742fdc5fb09a11f7601987dd0c2618448ef802123a51f76019864b0c9a474c8ef86188fab14a445247cb8e62070c39a47b98bba196a3d6c93b014624fc4a7867912891d1e831894e8e2b2c044218c091a860ef2388c94f12720fb4a7a90a92a3d13762948ae709b91c3e2ec8673070a423c2aa83e08e1b30344a7408181020ca624784910016141c253922e810302042c98507004211ec194947f00264d9c85c43298b26141c010847b211e42e438886f48103164c040850700960ca400580fd0e1e0902194c377074a141c194947f00260f743868d7086530ddc847871507b902060288243048e13dc259908f0a0e142c1bb80fd0e2a002c194802b01011c3e38786f48e8323d443594ac80a31d943a080510e8e24e2028c05105ae308408485068e8f0b5c10a87630e9a1dfc6d6894f0f5a090c5558b1705e61d1a3d6c7630e9a01443bf8dad129e001c387874705e649ec01c87e08e831d8c3a6877f0e821ee417987ad129d1ee60288005042a0b5c3f08031157a41223d6cdad0e8f250449f8c6520391d160268a1886ab278c4ee89d521a6263a028c74d042a0b5c394874720a60144283819b0482091c38784a70de901465e980d30336002c028809f0e8a090c38a870f06aa1622028c0510046090c82484270e2a16223bfc0330e8f13dc04e4745803a027c8244743842a0b5c91590ac8e831d9449c473d90de2b447e947398a3e3bba37fcd1713291b8e315871c858f08c41168091032e0b1a36fccb509391b760078c928b371ba410787891baa1ed4346859a8db312fc7be46bb8b8a16ea35bc4d508221c7235ac4870a52134425e834907dd1ac605883268d47172c8224679890e14a462d46738302230a313d10109a1185600e817723f11816132836a8a2b028428a4603a1061cc22fec36d08ce2c9c6f145f98df238048f685ba8beb041c2c390c68bd319dc633450f884e091c56b84b10a1d16961f486830bf915be1bf8f950b1d155e13092f08a9f10e41f745438a46146c4a7853f806624fa29dce1711f114de4a2894f0cee147c39845358cee14c429186e718b5) (ReplayFast.packedGroup 6 0xfa410a880505e21924320861b129e24fc2948949128a19dca6f88f311ee2be463b89390793300c38e8916874b08540bf81011a0a4cf418a404987d20854325909f0c920bc43268f890c82186c0ec82631a063bfc1218587007a01244f5877100160a7c14d860d0c160bcc14b83c90dde0d6c6d683a50cca239c47a871d06a50f26acb83590a72115c22c894f1b5a0f248ad89d3133e26f447a84a319762cd21f4c64905e23e24320861b07d2253c2818dad129a2df4a6f43e98c92190430d84410c922534178864107d217643d6894887d31dc41f4445193c227a44e989af0cf22632220d4f5129e2534a508a6287d3253c6d683d529be43d449e43c996fa456a178cf8905e21ae417883c92466193437c85c1241a31b41f48263228a35e40058785098d0fa601986490c8248cc3bd43c98c9a4834324803324660d3c30d8941129a0f2442389668793148c38e88eb1106239c78a893c871f294c127437d940e2eda1aacdf71e410d3e32682f1241a0a32178d23305e10c164a78b7d0e690bc6320864900661dd216dcba70e3d0a1e2408b0c849f00bc3538b928097027c28384f70096066c3a141ff8dd6127a0fdc54111c9076e24785090a0e1944a338175109a10120e4c9b51d2626fa03ec68100fa25120aad33519920d549f988910a6230cc4e7409d806e00cc7e2807d80fa00dc01985cf013a130c260801502aa1814132877b039230dc0af41c983f648320aac5cf00fa0274261801502aa099c3b780330392057c06f894f006600dc99a84c103b61304261824f03fe2522127c983130e2d1c40041ff8982251c33881ff186626ca0ffcf5321bd076e99a89db139228c44f092d916b1072603e809d0066055401b876f266a13040ed894f0392276c4f092d91a1d0726019894f006600dc99a84c103923a444dc89b71366493c68441c9806e4cd4261894712764ad44a441b18d3e16e20aac09d00fa130401b8145929a0e3c4a0891b1272043c05b8ec11425044e48d824f1271043e2a18940813b043c336807d0b9e1be47f782671362123401b8033028a25343bd869d0d3e044c04e85bb0362380a04ec033013a14640aa88e115a2532a0aac71d0e421b4c1be919f26950276091809d009f12340e484eb270e013a04ec0790139044e08785cf006e00cc7f78267028a1dec36a8113029216c41ef41138b9e01f408786f9006e00cc7f78267028a1dec36a83d70dae1a7c4d885bb0226123437a81c90016013c1e4924c8227173c03e810f006e00cc7f782670ef61b541eb869f129a19b44d8848d0a3202ac054811329ea0b6ca99414589da01f2087c07d1fde099c4d885cf0df2043c25c85b70b6a048c0a283a709da002c0198037129a1dec0ff83c30dca186c7c382f11a623da40aa88ed0f360fa20ffc00b091a448c259410f897201f42e786f91fde099c01b89b1006613b44a6877b049612342db85b502460514087802b075a06c69bd8812821f00cc246802f25220a1c1d5800b19c62a3430d8e29199e12cc01e834f12350276272802b03923334376407d80fa1dbc0878033013a00dc48d894d127a333c49c824f0086367c1a7407d821e00cc04e803700fa253c99a894d03fe333c0d88305008639dc127834e83ff25ac4d0895508920bdc0ff41b1923e3a6c49a91a9123901f63b8810f0066027401b894f00fa25340d8924683931254003802b03910c16a7a81ff126d086650982bb049e30d20d8cccf00fa4cd421a855f23162c42087c0a31362154c019894f0146181401b894d1292251c4a089430ce206c203ec94f281e35fc2ac88f2806f13dc5288037021e0b9c03e810304ca4b6c124821920a101f627b803709e21d84051807d0b9a0c1203ec03709ee1d8405186f914a2043c173849300660274278876500fa1bd2182c03313ea17f203ec0330416085c7eb91ef074e27c429d8450806f13ec27884fd14a21d8427b80a30df200cc04e85c10cbe1624393887714aa1bd42208a55006600dc1a8807d230d00de52a8305001600dc2754441a6ba566c7ed410f89ee00cc04e803f199e1e7c098876509e200cc3b084f7013a1d2425b89ab021e257c4aa8959123a19c45278440821f26ac3b284f100661d8427b809d096e53d4669848113de23cc47d87fd10e21e6c4d28de9021d26ae27b876509e200cc04e874912ea25ac48f855f0902370a25bc97713c612dc4b0479f8eca13c44d5453b806612044a3879f13fe2712249c6f3092612549f88bd288a325ac22889551326148c29d49f193ba278c3cfc9f10f3e24f24f8cb251172250c30e89f112fa26fc6fe89188f3f27c43cf49ffa9ea25242af8dc513dd27d64a389f1928624f44a489412b1a24ea4f7cae528a517f64d089dd0bfa278a4d8c6f915b517f64df898f139617f448c469992ea35ac34c49ab8ec213dc019809d1c0d0c1e0e9812c849b093450a82bb060e239a4d3c5db24ed17ae2f5897a854301ac150497f8a3e341a494c39b191e2eca492c4f701451af601580290d791e563448a0a87d30cb44a7410f9d3e24a2075c967041a24d204ac21505ae400414f8031012a1d0a071c61d180622ec5909115116e2b44447926b0ae224c448e80e3021e2492071cd4b05f2187460188b90f662a5c7f583e914121f9c3ca80eb01c605aa087c5f30e5a04c404e84ed17de043a21cc4391117))) (q (q (ReplayFast.packedGroup 6 0x14c3b78268814f029c0024a3f842a12ec0bf8a450cc1113e3098617089e10121dcc29907720c540e985b6946309946ab46738ce61dec13380130d7128464fa86070eae253a288c51111cd181e30389f5129e1d6449c4a058df228448e04607929228145188940850300b401482810c0d28c64a3810f196e3132502c94d0e9a281250dcef922ca21a2508c4c324da0e140ee80d10b19283e49c8b5b127528164a789f593ea2522360c523208e151c3608cbb16f127fe0f2863717d527d6338894693e31d344a749eb8e3a147c4d7d0c511d526ae71a8f5c8947128c4e949a78b8216224d2caa107dd2416349861291cb19c47f548dd85823c2c7af451d8f06314c77a433f92120cfa122c2450a3a0922407c51b0a46203a45bc84f18262ce235cc3850bb2130c1f083dd088a1ae2452c72d203a14a4a7a92591afd14ae33e852b191915be5248a5c8a3b15bc7eb42e78a0e0b9c28585070cba042428e82470fdb3f5c3f2c37f0b1d147628381090a161974258858e88b7147422d85448e8b04140ac45e1927223fc4a28947106e433ca9d459d833e0a72298cbbd1279115e33d8d1886d718bc8784327842e1d12129c763129908fe129891a836b3844229414588ae300a04bc76f128e367c0a2809704d21db44a084e7128a1d544a78c7b0b39025e0a2824b1272251c4a186bf1b3e04c4132891b08c60aec2af80b7282a284c47388e911da223c3ff8f6311521e6c2bb80e71aa60c9c19587ed0fde06d43f28a3309720d0c5e78096828b24e44a189470abe367c11f85e1028a25143b6894106d6130c298436b8e321d54378894f0e6e23cc57c8a892079051638d876d06d6051211fc93911fe32e411f836b123508fe4a3823f128e157c23185319276251449c8947016e1aac49f8531007d08fe49c85df0eaa130c465894f0e32251465c86f10eda1a0448d8941047e2f0a2cec8f30e6d14c63408530838316740e0859891231a3427248778a36234446c8af911061c840cb886f090e339443884d30f4a09ec93248478c5a341c7a68bf0904b01e450b48138e122b4c83148018d3e2cc42dc47c595722f0a0adc0f902b51ede6e892f48f5b15142a3841517ad1a2e5a6868b1fed1e7e2e280168f0b1c0457d8d2a8e93172c10086e50ee63b623a1c55d164a2be44388b130e83089438f4725904e3e6424e47159d3221f21ccc39904b22202376c5c109860e141ee83e107521ae236bc0d1021517f623390690f8a1b2c33f85fc84b309640078b010e2a384c5b646d38a5a2c2a23dc51f189e11ea35cc4250cb51ab67b28c2507311aae28d8c3d2061062628f8483109e23d4652818909391a7628d86659e263d922cacd010b29197e818895288f7147c23d439581ce0e547a545fd8f060c2a2d8c48300ca134a2d2c1050a09161e0208bae8b071c1c4688af90f6e2bba2acd1090dc61e949748c530e65154e9ad94d88a77148451e42b78c660adc0778f608a4319fc272c2f90e650e5637386eb072912e674a85790aee039c1b244b79f1217b2228c1dd0de9058e73781628883326c8da43538012269a117c00924ed076e2b285a483971a94117416f839605ba041d1e103b501be3528610801701bc005406980d2002a03ac075001500e601c800a806300c40054007800e020a03fc00700fd0016002807e80930bc432486410c3601242288353129a1dc448d89391426239c652852086a70d4c220899f132225ac4c9871d0a3632da220c44109261c744738ca507aa127c53c8bbb0625124e4d7851b137911061a984410e3a24cc59689bc8883239c65283d5093e3c4c53c43538eb236b41a9871d11c22b44220899b134230ec4cb43538da2296c1a944419b5a239c65d844088a33e2428180b90926012417886490c8211441d98941127e121c28d94ad10d621fc5fe893a88a3190432482f10172124c3ac84511b5a186c38e88e115a2253c32094de892b1d04a6f44938bb6123e2488cf888f71cc4a8e93a488af22dc5689062888323ac4418547128102e605c844105e21924223c7710a1902e61ac86411f12140c05c82f10c92186c22389e113d2274c4d784a3131a115c4de4447888e253a22bc51f114a2fb2223c949128224ec23391831689110632080b90c92012430d8949129a246c4a78945127219dc80888fe81731cb405c83f10c92012430d845728710ece412897686b31764261838500263e0c67c40b980921d6405c82690ce502e63ab86490c82186c4a6810f129224ec7d08940809301243ab8649017208540248759021e250449b91f1129902e602486f705e2192c32488050172427c3ab8359076604044118da7267a04b21d9c4bb0a190d6635686ab0c1600bc186829881733e242c180b906b220147c486490c82186c1318939129a0ecc06f8ad6876724dc155872511ce1f7c49d894916da23fa05cc0490eae0d6413188050026012437b86f505e23e2432586490c82186c22083b30172475c2618905127a111c2c3913707b5115e65283e991ce43321d9c6410c96012437b835904c61104402801307d21c5c6d483b2888f16341ae837917fe002c65288dd11ce3b221f4c8050026012437b925307671c5c85c4359900a004c02486f70dea192c320909b0e321d646bc85870eae12ec263844107b60d641d98d8707d1110623d844707d302e492940498092) (ReplayFast.packedGroup 6 0x134c04485290cf21c8438e8d0711bd27be1cd828a93230b2c16c483b9b3e40da1c7c4ed014508162e8838e817b007405e41c5838a08121d1c83b074525b600491e28513120c31786090e3a23845688bfb051123c634b8da691bf065c31e415f820e098410085d702be237c3dd801491bf09842eb81070402057c16e865512da1642469c2a30f751ede75c81050a0d135e38e872109a2134c0cb8411011618f2211c35d1dcd08ae186829902ee0a6c0358023117a34e4a418033143218443a687510ea61cec46985070846109c115899312d6479c4c8422b8dea1c044678b6f11a22b7423f849d093e00f4115900104861324138810719be135c3db422b84561c02189c313124d234e3a6894a917b05fc0bb807500d60fe401148a580520c5220ec41d0c21179e2da85e703e623c219bc6190b4e184a0aec33702ba057c091920891330dec146951e908f16341a88a9c907f1d344a68033127e1d5c3ac80331bda043c49c8941016e151c43e881995f221bc26883e30e3a186c03747f5892249b23ddc5dd020e3244120471185361b3600580228d97170c50286cd091519ae04c93fa8c17190448246019eb2359c46986490b12340452f8507274d17d64f4937711bd17867eb81248ac7400c2a3455b82ee0a7a28ac2610f750e9617883a50cb5088e111870689e316242c58387020a47aa274c99b0c5e2652271c2671aad11ce1bb8455a24212ca227cd7126fd111e155917680f7483427c807a886b097c48c43c98b96005a1dcc70115921b2a1d2c5c3002d0c9e2b182110fe909ae3c787a90f9a43dc3c4408f811e024402f423d8012113a093c62b108d00e605c80390b9a3f1201cc0b91f8a2524093826b1b5a08f405c894f129a0a3c01c82ed93ea10d48cf89468073253437c8dad129e565c19380390cda0f243984039918a16d42db83a7007204a40e7817d05aa2912147c31716f63612093c23d04d602e44a780a3051a1be42e688c512920c441d2866d13ea29642db8a9101ae049c9248613049e0fec27484e30cd602b400e80be84d7252413580b9002608f42e688c50df213144a783b90cda27d42db828f051a29641888a91024e492412782ed09d2138c1f0855b01590a3e4a783b913ea19b413580b9047a173437c894d07aa0a3c1e4c8f315f20f167b28942851f16dc49f8d4f0a5222946c2860902520f8c0be828e877302e411e894f129a0e941bd893911e623dc57c8c77128618bc1e443a5929e2534746828d126e53d4a8f88f311f62be43cd893906d60aac575439da7361a3417c90c8847b1dc43b2823c851318bc38e88e115a21cc43e5867d1412212c144840f06ce0fba144ce951ea908f611e85cd04d702e47e2423d81721d9411e86f91f8908f605c87651f8a02e43b288c5047a23d4435826b0cda043c47a886b04c60a2452c8a91226a11fc50f85ba8513253c4a48289007a4f44151845485130f544798af911ea329424f899f1eca2652135c8c504c616d42db8391226a29641ea8dad097908f64628263047a19b42da85b7072244d41448a59007a36b4145893c847b043ca6540b9929e13c403b80b9073a08f43b88dad129a09acab1423d80ee08f4131839d07aa17646bc80b9129e27d43b88dad193e17e21cec5d9047a01dc1318d7909e202e44a780a30ee245142fc8391078a1804506423d847a01da05cc077017208f611e828d1e7224da05cc5d904c635e41ce80b90b161624084838306f2230c16e8a5300450e762ec82631af223148a285f9074e0f1452b81f8847b01dc278844680ef01dc27885d9129e246c1348c0d126e0a3411e839d00921be445e877a873b162c44c8588847b13c403b82690026253c11e84c5228a0e9203bc4f1129e3a3403b89f5073a0a3449b94f519de23cc47d8af90f36252449c894d0556347419281e912210e964a685e112910e76278894d129e390403b894f1afe09ae40c88f2847b27d42ec894d07aa36b46bf88f511e6329457c839d129231344db40778bb213c438888c5047a1434178807714b108f62ec8711118a08f4080858b15ae3e2211ec5d909e209ac00984c508e61c4437c88bd118a29642fc83a723a614541d2823d11aa3e242c543a5918a091c68085550be909ae2ec8013098a11cc38886f9129e09ac84f83a50bf20e9c01c83b888e711cc1c183e08773231484f83b9039e0a6c09482f3238219b430581f906ba1ccc41f88f48e2302e42ec858b0b12042408089ef0706008c1bc92fd0e22427c0058b168e2313c438849ef81463eac7684711926e253c746894d12722524388890f0cee531a388c1e923061c42477d059005a3eaa44cc88907060de422744f1929e17644f784f1113227d43b1876511dd22667ac86491112162444c861693472ffc1ae854515c63be2109c8f9110623d44358ca517fe41b410948ef9b5a0f540098a5b1346264c49388ef20c5296e3988a5b073b1cc447a88f910d6220c2a38545097a11641c883db06ba12741ce44f193de13c4146932693df17644f78f9f006d27be3b287630bb2014452f894f29ea25244f7894111f2220c49c8dad180d297e7ac86491a0216247d5838306f200b482c844e94b3028c52a8a9093ff1bd41d38a48918b305c7eb48938c5e03b444988eb1182408c2bc8e5513fe34ac2b188c494af192c7c482dd14a723549e84a4fa28a)) (q (ReplayFast.packedGroup 6 0x36400b91470296099c3ba847308f21b94336894d031a239c4708b2115a21c1cad240d989561c5c1ad8775099620b41e783cb0d7a1b9200bc0a5067a092c0198029091a005c11c8775052e0ce41e484b301b200f438388d115f21ff40c689330f0e272214bc5bb06a2115211ccfaf0ede08e200bc02b091a00cc35e80170ede11cc0aac1551929005e019848d0eea005c372847308f109d6181807909ea48340bb853c831b367c38e40ab80f213dc906803314923ddc18180ab02ee229415184ed05e6253c4a6872111c22b44087873481571234524802b031a02ac5fc413f93ce2764752813f0e6106a60d489d8841301e413a82092b420a5c1a787bd145d0a5e1bf800904ea082403c802907a6085490690170f3e0a5a13ad20d0092123457e848d009245ac03c82751eee085480b85db052f0ba42c781ab0b3909d6019894f009213b424682f30606405c27b85c10bb2174c1ec93d922de253458488f511c2565c44d931d175a4e4a104d20d04120a5c80b8017091a48341048297096613b413a429780f24834246858127c20dfc1a78a490e4e4fea13ac4ab15e2132a104c079060602ac90682090962405c00b848d00f248342589017095a13e48ab9121009e50c42d193d8841313d41048109214209c4258879f0b19069e33d840c831318b431587a4830326eca71851b006626b2071d547117102866d8894a810305d4011407b8ce602e2035c80f12dd012637c8049129a2494024894d00d61d8c4a0406b809225343b086f7129e24fc29486f900d624dca6f88f310de23d44358ded1292376c2a090311c9624ec03d89430142246c040818912790206024894d0ec2376c378923f0986020203dc93f009225343b086f7129e14a437c94df11ea21ac6ed9031127632946f686f1030202e4402943880d701244a687611292376c37b894f0ec625043bf893f109e23d4435807b0dee253c6ed8049129a1d844a4806b0efe24fc42788f5194a014448d80850ec625046f680a1030250e2050c949128619dc42788f511ee223c44d8f5718ee45848ba8e59145501ee818893a80d701244a68051123609cc3b089491bb61bdc4a7877f127e37b40358529109e23d444d807b128e356470283eb1276083c5e387d70eca1d8c49c8941014215c40c08213127902864a38949109e23dc33b894314e622dc0718acf023901ee024894d00f61dfc6f686f7129e24fc2948ddb0ec225244278051123609cc2f9876322a225043b28023127210bc284893c80f701244a687611292376c37b894f0df20f8c492806b927e37b42948913109d01266ed86f7129e1bbc1b4838f1292177c4a0810f0092250c04b855d00f6069c49f8ded00d60f8c7d584d110ea21bc415886b0fee23cc4759031166e2f0c390893b04ea19b42618937029e358c674406b8bbe25040d3893f1bda01244a18369071e252404b86f7129e043c1968937054205dc0358d91004619b42058bc30f3a23cc57c886f0e3a134c31d808b24cd01ae03d8369071e25240248097065a24dc150817d005e05fc0bb86f100d6028439082a305360a5c49c82bb1236013482440a18bbe25040d3893f1bda1bdc4a786f111c22b4441480a11fa50a8637886170c3234dc44a82a1242d0cb62ef838f12921bdc4a7810f232e09fe3b78938834f01241b4838f1292025c37b894f0bbe250438d81a704fe19b45e188f315f210b430b920d0e4205dc196442d86d20e3c4a48049012e09fc307866d0bbe250437b894f178623cc57c871b0de2138439082a3053e0cb63b783ec84ff069c0248369071e252404b86f7129e177c08786f10c2618441fd840304fe008c73a819b033a05dc19682470ede0592196c937129e4dfc48d8ea70ede207c196427f89f20da20d3c04906d20e3c4a4846b012d01ee1b4838f1292012404b807b09f24be203dc369071e252402480970d2e10b46ed89430aba1bdc4a785df1282043c49f8ded00f6364430880850c361c747cb88e115a220a459b87cb09a609fc6dd407b8bbe250449f8ded06d20e3c4a48049012e1a5c21689430dee253c08786f107c60ffc1fb84d10c1221bc415863911e623ac59b872105e650bc1518937029e23c438840498bbe043c1c7894906d21bdc4a78ddb0df2060449d8715128e012403d8d9b0d2e24fc6f68611221e0f8c899886880f71be438a894700920e3c4a4879906d2060449d85df1282376c37b894f034e01ec27c8462834f24fc442910f0cda1f1203dc369071e252438a89470f320dfc37c80491166174c37b85df0de201ec906836311121c9c0d39427126d1c562ef894106d2060449d8ddb0dee342c4a745df871e1db44a444638ba6198c2f6438f86d21bdc4a78ddb0e361afca3c8181127614d44a086f908c60e3c49f446386d21bdc4a78ddb0e361afca3c81810cf224ea1b4c6f7129e1c6c6ed86f9014624f449f83691276118ca3c89490bb245c4427446386d224ec2ef86f7129e1be4051893f0a5224f43b7893908c6250c3b689410e2a301a231cddb0ede24e437b894f0df2028c49e893f07aa0a2c220846285172dcc29487351a0e1f2c3c8885311be0a2c77c8a1b10d2180e1b3860291bf1574294839f1d6a0fbc30484d10c7620ac47592e886d31bdc4a786f9014624fc294893d07aa376c1cd8a672a8227bc50d886910d60da457c886f11ea) (ReplayFast.packedGroup 6 0xa3c24e835d299a1e64a78428f9282084c145894f0a3e120c398866d1c020e44147861b134e0d7424e428fa21a253a044c08900c90a2e4a7851f0906216c652882911ce1c74390819709a6022c26884110e621f2c21d8a3c84ff305449d4265942230ac0c642138426250c029876f127646c44a4421380a625044a784990426099449f828d29ea2cda132c213129e147c4a1893b14d22b74652887d11ce1c7439081971035084e4798af904ca084c49f426589321c84051828d2a62118418b4213929e23cc57c818d0be61c8438e819711f2220c43784830a3e134426984110116084c4c18c150c79084e4a7851f11f2220c47a8ca514d2301c4b4415d8b2a1522029c0530932028c05cc71b0a1901d6431891a80a702e403a85cd00a6253c38d84990092043c0ae82ed007211e4146821307520e9c132873124b219b42db841f02fa04a2132c0b902ba0992109d1ef0b6a16ec10d80d70cda1a9c51b83a105b1057605c85cd00a625044a78499009211841b18937051a0f540ae8e4f0a2206320aec39107520e9c886861b1b3e40d47a186930252035c20f40b980ea014c24c876f017101d62e68053129e1264024807501721184087816509023a6414690f510d224fc3988d1107e901d62e6859300a60ed44a0894f0e361264087815d051e00e41468943076624fc1ea8f650c5e239c304891b00ea44320aec593129e1264024846112860594240828d127e174c1fa83911c9e367c0c686091236239c03acf571b81014e10985db051625044a7849904fe0a3449f851f0426088402985e50092099c3b782ed040a1c6418182650e62496433685b5074e0f44524807502ba0a6a145c0530e360a2c3b78fc48517176c109427f926e3aac109c0530932250410980a3021e09fc230891a84ff252433289428427014c4a0893f04261dbc4a4869d128509964798af9078a2522109c71b12361dec4a0894f127e014c24c846112722514241894308820a2a029c941129e1264109876f0bb609fc029893f0a3e246c05b826511a6309a029c0a300a6246a109c71b04261dea2efc91b0bb732b449c42138bca25044a7849904ce043c10980a307aa43d4a6f4213876a0e3c4a4821312350e3e3dd8ae107060b72109c57104263a641c78bc285e30bc410493a7134d176633c893e8ba721a44358add11ea2ffc301849e8b4701d414d459d86de2ffa2ccc7cb141116565948a2085d324fc83182e911f1160602484c31f39136643f887b10d62b44692890d20c501ee3b880490ede138c03d449b80661a942db85b507520e9c20f814d839a05321d5c00907561bec93c4217842e43e223cc9370e5a0d8a0fdc1fb13710da61c284c306d111ce30f8b7888d7260466189b4812b085427b850702ee491404a833100962e52231c1bf16d10c2618488ce88ab129c0b844378dd2083c6e5857a885f142428384f7149a447c18d423d8a12141c27b81750479095612a80ed15d110b62f1847507c1103e17b90c2881701f410243f3875211bc1ef43dd935635f21ecc2bd0322238a1e9c4571c39029e10a8d7109320a8c15e82bf0f5220c467880df048e01349bf8a3f014e34121e7d2c725c50f2e68291ef03ba27fa1e4c67d14110e3e43e86c086d3405c2c483e106d22e7c33343698b120f841ee864b1dd90d4e1a9801506d10a862ec84c305410dd64448e3a86d3041c2ed826512ae337219dc2151f9d0ce6405838702490cb6437886881b30d0c20789a501b10ba64418bfc85430e147c191da82cf43940b342978c3a25c213ac5dd0a1619743db4239805a1a84101420985e216520d9c941128624e44a488ff021e447449d41a98eca09a20d2d305093505c62598507289207720abc6ef02960772050c387014105560d287448297048c45040db803a036c0d08a9e827f041c4d8826515c212bc12241359a02163a099c5d51d71038e5978c1481b3103c1ba40af815e159433b92af0e6223d4479889b0f66166421b8d7c815f214405787b50fb219dc1f9871d11ce23a444d8b2118ee2fa438186c7019204d408e40af8aca19dc05788f715ca2bfc0dd80e32a1d02be33b8c7714ee1b1c0d98be8815719dc46b88cf18ee2b4457f86c6814b28440d440a18caa164204ec0f90a2901f624680790412028403e8215241a13dc16988970dea066c02482df0496253441d894a80fb13dc05080ab00120824014809d014a146403e8b9711e501f6019894f0092251ca788d7f0e6201f409485c715e5029603c80a1013a00cc4a78049002e13b4104848d02e213e44a68d9f031a238405f80ad05e6298c584866d0c0e171c2da409d813a02860558e3f080648340bb92bd03563eda04ec03309da082400b810f129a367c4a589f71586027449a868512f902764fb8731128e246c38388d115f21e9a027c6f1074e362a00bc0ab001208242768079005212340198303104a09d41e986f1002e4834275817109ee13d41f1853d02c2066468a80a5015e013c19d809d0eea132c06c81330142055c99485b50cda03fc0c0813e813b00cc3b784c30e2602748f7815481b303640c688e711d62c844418707137606042a340d993ca4b6460589bc814b0c0c03c80ad002f00cc055800904ea029428c830300f200a41e986f10416209410484ed0056123427b920d09f213d426c82cd0a7a067c0cc833d0496))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25043b28de51236086401b893f1bda130c3fa89430d7e043c2c98947142235fc47a88f310d63d5c3d98d251b823faa01bc049081600da10cc94f127224dca7a8ddc83ef00444a08017129a1d9449c810f03ee246c028874d090a24da0fbc93d002e25343b289390022043c7d68940827f00444a0803f002e25343b28939016e043c1da84670a9621fc652813f2616131c4d89438827f0044087894108ce00fc00b894d0eca24e405b854b027e1d344a784d9082104fe4a18011021e25042338017129a1d9449c80b70a9621ec568887f10d621f43a6894f0f1634a41c9893700a2246c27b893f1bda40747a582f91415005e35f8011128200fc2e780490e36005c4a1862f027e24ec1e88759129e27ac619893f0cda284453285e6827f00e449e871b00221604133805f87721dea00bc039127a00fc2e78017091e24ea00bc039127a00fc09f891b0d7e00444a0810f0b9e0ed4233801500be253c095826703ee305426c893f10fa21ec7538ad1126e2f0c00b8a11005e0d3c6a3412b923602c6410893880bf00444a0803f107e1d6441b8fa51271004601f8253007224f43b884c11362246c3ab894f12721db44a4812b128628544708ad10a421b4c5048253007e00e449e876d129213044d8891b0ee224e40958943142a23845688757129e1b4c129803f007224f43b88939098226c448d876d129204ac4a18a1511ce1ffc74a884b105e1d5c4a788e115a214847f7824b05760ed441488e9115221ac447862f02621ed43d1801100be0864814857d041e0d947ae84ed0032239435a893e80bf094c01f8039127a1dc449c84c11362246c3b689490256250c50a88e71d2a1f04447862f1fde092c07780e7178e12243fb822900be02c425c42bb84a625244a18a1511ce2384568888f0c5e1d5c4a7893b1e8a1484073878b14122f1c74a83610aed04ae01f85cf04a600e449e8771098226c448d8757129e24e4278861b14262384568876d09da13fc1bd864d142100fe02483f5007e2504129875709821db438d8fc509c628c4095891a807f0aec49c80b7007e109c4a6854107ea0124087854710fe21f44358af9295a379403a42bb807e15041fa82670ede16044a4810f1276382ca56403f8a820fd44a282bb04ce1dbc2c089491276043c6f68e15007d0aee2a0810f127202dc213894d07ea37b461383ed05760ec448d44278eca0fd42a0810f0ec2252449c80b70a8e21ec568874d0a6e104627b893e87eb24f40518039127e094c241894107ba24e41fa891b021e21721fac93d014624fc01c825307ba24e44a080b7129a1d84028874d08f6253a1eec93d00720aa21eac14d0c250f4649d86ad12710ee649c8757128202dc4a1875512923d944758883021e151a0edc1db07b9029e0198757128200e449e875512923d94476879b11d231dc473888f0c5e0ed449c80490e3609346018e211966246c3368a1107da119405343b790fe239c47a8ce70a8a1c743908edb082a484a1d9cb210e0e27f40928da087431b9c57c886f0c4e1c721bec71d0e4244240cb907286e721d447386b686a7097c735433f820e3dc4902858d08523f5ca08837920590c5e00c845b1cb218c423283b90a9a06dc05b87b0860f17541c284bf08ee13fc1f0810500250bc61be89d285832edc12b88d111c6518c57c90dd05821a2434386e314790bb62d28f58851f0f9c268428d867e12cc2138513013229ba145c7cb16d21cd2144c7cb16d104ae095893884272b440f9c9f520c504ae09584ed0eae253c3b682bb127e14a441a41d59d861e0a0e9d0230b3504ae01c893c80f714a42ae8aad105242449cd8fbf09a20e7c6dc40538dc207ca01cc0530ee200e4095807b128646c449d412b8256252203dc12b1292014c3ab803900f6084c2e0849902560d4c48a85f9108e037c4a781d3127e0a340ea893683a71204029875700f6084c2e0894f03a614a487a82151b09084e24c80a3127e00e409580530eae253c24185290929075649d88ff0f2e24e20e9c0530eae126403d8039122a04ac1a9894f0092120c87a88990cda284463e812903a607345a48165a9ea4072095c76d00a5044e2ae894480f7014c3b885de80731c6c02984c50eae044c03d876d093200e42ef411380a61db438d849900a61d5c262803912361c6c24c80530eae131401c812b02ca54c449b81d5041a010c65789710c5e044c7ef41d5995e25da0b2c77100a504b638689368257014c24c8273051a1db4095831900a61d5c49f894f1292250c294862f0e3a2384241808a8257014c3ab894f0e3612643b684c500720a3449f812b125e32b44bb412b928614a4144403980922c7401c40b9825604b418381d51b4d014e0298033093202e2045cad110521cd439887cb09a210ec5b440538932022c49f828d0146253c02984610ede043c0b24053821e12640298213011624fc14780a30b820a2c4a7428f81460a34178428ba2e235fa045c21309060a2c04585c121e9022e4a0894f051623cc57c871d0a3e120c43784d108221c840cb84d3011623e444188f51136084c2b8828f05da0d0c00d883306e630541db89cf17e2135a176c28b11ea32946fd428f851623d4479821312821afc4a78af90e3a147c241886f09a21044390819709a6022c2b887a509ae1f1c3fc87f704f60192145c941129e147c24182130516) (ReplayFast.packedGroup 6 0x163c1ae84af07760ef4a38805905461b0c38f403f8c363e24471804d1f0900de2ae8b3b038242da00bc011006e250c01f864118d6005a028c6fb238d00fe01b89430022252c01f861b0c92466201fc033127e00dc4a18949007e24ec008894b026201446d0870711ae2c04421805f128a17bc1cd858906ba375a02fc93b129204c401986fb0ebe1a9403789390c262db40a680df0b7a163c1c391d280a300cc49f80371286252401f801112962504098810f144600cc6f6893f16ce52b41c886fb0d4a0f542de403f8022252c0988385097e36844a0810f0e16234446b88cf11b22be45808b6f11062d9c0dc803f0916163c4a280df156a0e7c6ea81370272077c0f28059231900fe30d8649219900de008894b007e1d4c49c8037097e01264a0810f181d00de008894b006e04c401f875313e61c244678b6f0ae200cc49f893b0be201244a2850120622502024c0330df61a946ad814d066d00fe01b894900224b344a54037826200cc49f8011129637b401b83b5097e36844a0810f0e16233c5b787e90e9e00e6468886f15f225044a6871d09a218e41a68876806f004400bc75b0995004601b894f0eb200dc4a78033127e1d5c4a0803f129a00e400b8945002223fc4a18939014e02dc355893a807f27c401bc017128a004447f8039128600fc4a687611292094c4a0872d009224fc29b88f511364e6c47d879b11f2220c6d780370a0e061c02f893900ee38846c480511b460ae448d405f807e0aa2024c03f129a13dc01b403f802e251401c803f0e361db4a3c403f8072005c4a2871b28f2250c00888ff12821dbc49c81bd073a02dc087855d0a8e309c43f887d057e226c57c8fbf183900e601b8017128a004447f8039129e0d6449d839b007e250408785351292424441e8dd706ba1e646858946807f004400b803700720d6449d894f128a1db427685d9129100e601b80170022004c01c82a1127500e63ab8941006624fc2b880370932005c4a2801111fe003c6f6810f073640c4434886d10de210c2688ecd1bae0364007839b206221b44218ecd14ee159449481c1022e0fac5054037927a00e4129894d0ec2252400b80a3127e120c08783dd00be24e200bc0170eda1dc40954017806e1afc00b8049007e0eba02fc93f1282004447f885d180e246c43e888700a221bc3cd893709a6413413c8e2080931d6400bc0370d7e005c4a6807d00920aa402f407d821e1d9449e8941127201dc028886680ef24e44a7801100ee23fa024c017129a253c01b810f1282004447f804900a21d9449c8077a9ea383c6c24049929a00dc35f801100920aa40d940498352232a00bc94f006e1afc0878941002e00440248039007e24f403b89430c5e01f449d85cd1196098c19a833108f20f2c132407d807224f461989eb0cfa19fc49f89af0f0601f4791893680ef00e449e80370d7e00fc38d894f1282005c014801100921704339893b2876251c03b8263096e35e40ec85f9025208540298c7d041219b41744077802200dc4a0894f0d7e1c6c01c893d0ce624eca1d89470b8200fc00b802900920d8c22989371c5a04a418183872452341201bc10f002e004402489490ec2171c4a684e7007224f43aa8363126e01f449f8ded006e293c3658144806f25243b0894d09ce1d544a78039127a164c04b85f30ede46544708074802f005c49e8039055201da00bc077002e2524008801311fe012401b87710b9a232c4a08263066a0cc43b2875912361ae44a6894f025a250c1e583cf128d00de03b8319002e252400888ff127604fc48d823f055205244a1862f152a07dc4a08757129e13b449f8ded0a5200dc38e41f7802e01dc49d813f0552004447f891b129205244a185411126220c0878c148293005c4a4893b027e01dc3b8894108ce170400888ff001e012408784531c5a0d743d783c0828b114c2558e2c827f01dc1548017129201dc0248771021e25042338263002223fc007813f0b8235e48f783910f5e0efa09fc017129201dc3b8810f128211f44a14077802e01dc095c12b1276094c01c893d0eae253c49c8949002223fc09f85c1128618bc126891b09da004447f800f127207a47468593009224fc6f684dd028a0f9447a867f0fbe0c7209fc75704a600e449e84c1129e004447f893900921c64134813f127e137447988f715f209641e2413f84a600e4276893c8257094c01c893d09821d5c4a789490022012446582690e1e250c7a784dd016313b449f407780ee005c01f894d127200440d9801700921734058824f0d52137c8fc86190c26007452885a68163252400888ff128228445398c031182220c0878c0680ef005c01f894d128224e44a4801111fe01242e0805f073224ec3a6807680bf00444a480130dda170449c8941016e004447f80491276119c12c8881021e152a01fc941002224e44a4801311fe012438d8039127a00fc2e08369073224ea01fc71b00bd005e3b0894d0eda139c3b7810f002d00de04588e0802f1d8448d894d0eda02c44a04011807e00444a0810f002e25243b086050ede04ac4a6401780222504087803f0b9e012435f8017129a1d9409f893b03ee16046f284c30e9a246c4a78219006e24fc1338205005605241c883a71a4a2924435845111ea49620a4c421029216ea133c017129a04fc49d804903ee1d344a7803f0022)) (q (ReplayFast.packedGroup 6 0xb06a83871c852b00443a7894b00a600cc49f83370eba25c44bd82c1065a25cc2ae8df10e025064112833d05290cb63ad875d00d600cc49f848700661d744bd893f0e02206446842c1866e1d743ad805312e20b044bd827300d6506438088d1164231ec673832c867b18e443b43378eb62502160c2c1126d0cb631c9212858300cc49f84870eb6043c34a8033127e1c04468894d10de134c57c83a10e4209ec43842bb83821a42146c0112486252a095c0111295014e3ad875d0e9e014c34a86410c220f8c2b88033127e1cb42f986bf02560fc44fe88d115ba2be443784d1092636f4035837d093904ae00882c10de21bbc19b86950c820cb489e861102561d3c0198c6b09961cfc15d829b051a106c84f42c180221a54320832d227a053c19e8c6b03ba132c1609430867b1d3c019850c865b1a54320861100660cdc19685d50b7e014c49f8701119e2dbc49d894120622512196c6410b1623bc773405380221a54320861107c615c42f986bf0e9e279419e805310ea20ac6358ca511d626745ff875d06fa25e2029c01113160f8c019893f0302121c02989d117660cb419ec011006624fc243818109a1014e37d80c10b7e014a19bc64127910cd6664870911a21ecc2ff891113863ee4496431d8eba290c37243059492168a175c61302561842174c5251e4108ee11d844e81f703ec52041518a0612da069c0d302a105ce28f81728583184450083f91ac6008a15dcd6508561072154c7d520390a9e699802285433b0c2cc41db959e1ecc0ed4291a12a0c5213cc2511f8509a60fe81ac84cf19d4206426581da3ee412a822d01220c2a131c1e91d3a0cac05a8da307a5047605b8bd481930474064800117a109661c98bc70d66039c6fc8de684a7446c38e424f816e2c7c71082a70a990936394823f8c2605dc283421991a2233c57c8ad119ad071619e87690389082630882059db21b920fbc2cb042a091c12182610219077e315903683b318b415988e2837b142c21741b3a392154a0d4c1770a0905264678ad111ae29dc0a4417998de01142ba889e82e33fb425041498cee1b4c1cd90b4828b091c121810704e104e610790b6825b42ac2b2868b16d24092095c17d02ee22f401783f720c21b3208fc63914750366130838e81ab1574345855281a30944561409b919e2dbc46b8c771d2e43b466d8f7481331c1c4678b0d0b0628f203bca1d123501a62e1865b00d21904324807723b6130c93e87750b86196c034864100ee476c26183a501a2047c37d86a50b4e0bac04c94311b1901a61c285c315e2196c0349084813303442e183850b1a0e9c09681410b7101a6068838515c2170c03b91db0986163406f865b0c36194c3318f9500d21bc404d8099053625344a580ff0255026e2e1865b0ca601a437d866300ee49f430d82f309f236b4182894c80d3170c32d80d10cc601dc8ed84c3070a2b84329811f24fa2bc430d908101b203541d38069241a026c09c82f3028a1d744a5887301fe1c1a0a2c0170ef104e605680170a71036606885c3070a163432d80c10d761b3c6a240d58d3e489a068c5c300ee476c261927d070a163432d861b01b2194c3318641028a040406980d101aa2e4409c8f951ef104e61b18138828b170c32d80d91b8e194c03b91db0986186c1c28e2f118a252c1d983e881b3170c03b8013025a0e142c680d9118a040461684b7027f0134335412d80ee49f41c285c30cb60b244168443084903662e18013070a2bc42c6865b0dae38bc444800901aa42142e1807723b6130c93e83850cb60e9406c85b90752107a06cc6a70dea10942d683da80ef0e1457885c30b1a196c377849101b2123436b88892382129c09f807702e213fc842842b0a261a940964077897e170c1c2858d092203643778af10dae16ec1c8848d08fe250403b8b6f0fd104fe248838515e2170c2c680d90dae222432d8663172204b209cc96312ce24744b2895f05822562096c6f309fe3e5404c8363053e24da095d03712623b544b140d9870a0774080858c814f098419f40a38d261b9201fc2010d262184092804f0bc1005e00b803f097e025c03bc8cf00ed025e0878941128e025c03ec949128e00444a581790022252c3a9807c812f025c3a7894c812f2504008894b006624fc414810f1bda13441f380390e0100fe02f875b002e251c4a4803f002205e44a5403f8a02017a01cc8d110de2be438e85fb10ed005e008803f099600fc00b803911fd01f66078938807300cc6f68941127e01dc46c888300721d4c49c80b7170500e64a088cf16de2d9c4688af9021e0ed44a680390e3a250c30d87b880ef00448f9405f8022132a01fc0111296005c25f875f248623fc01f89450df61a9438588d10aa2520c02f85c50b6a055c0a580530dea1f74148861880bf1d444a68af90eb6252435289391286017c1b58613126e1bec3ad817f1292077450a95971235017e57c89430d4a1bec49c80330022252c30d805f0eb625243a88551129a3bf4a418a1511c60c3448d90b1147e001425d405f8c362be449b850107f900fe01f8501129900fe25f893b073600444a580170ebe24e40198ded127e27f446888d7119e236c57c884314ee2dbc3cd80cb156a00dc4a18cf70022252c49c9243097e24ec00b88ff020e2d7c4a4803f21623f5c38f837f1a3d00fe083803f1ee2) (ReplayFast.packedGroup 6 0x243a0acc3e90c3104be565857e82371bcc23c81dc8097012c280812b012e50b2025c04b082204ac146820506b5035e38588d1119e21bc5688487203a14a417984d300c22c5a035d511203a534c035404b825627f428088cf11b22b44441841100962504a7a851b203a3b5a025c501119e2b4420880d70cb212b419485090a0e00f40048215037a012c08d81a526fe0d842f181f3025e056400688d90f860ada0f9c3d708b611bc1f940d783e6253a004c38b0012141c328823d05ce140402f80ad01ad0c462838651047a4dfc056c50108220f9c283850b069a11ac05f82e708ce0c4400380ac88d7485c6c891f907fe5172004c009071704ac146874f0a021c2c46c8883082225244a0851b141d0dee186807e81fb091c07e837a840b0b9c2848507037a11aa004c50105ce1424283841102560a3410284b107160024235847a86f70dec123446b842a363c1bdc10306f50816146812b0a021044173846b0916017c00a83290966081423d446b8e0e235c4678a7716de11ac28d8487295911ae0e4846a86b71c1c4678ad106b5081610a820486b753d480e894e840b0ca437a86590a0e14040de811b00964dfc1b085cb02b216cc2d7820506b5122e23e894e890b12144ba8ae712ed1216294901d1dde50d4573896088fb1c2c109c213119d11ee4a7894129ea2b0c57a4479848e090c07c827088cf190c11e872b0a0e08548a0836100960dea232c977225625c2111c88f16421fdc111857888c3147c646445b86ee20b20aac04d01261714570838706fe008c9bf812302a90b96172861288a71bcc91c81dc889f0ebc30b4339820e1fb419c444d85d6285a222c2cb084240d4686802f00f22c5a221c0730876364c1f244418e92184221dc3b10c210f3e0bb92bd1a1a0f3c29e442fa06a44f430883b307620ebc686802f24520c121e4c67f079110863538420885b109c308442b8c22053c213c3af0045109639888410a89063e0c7871e845f08bc1d54421876618420edc70114fa23440ed88d6883f121c83187cb21323a5c55b43c384ea0f0a20ec5290bd1101630d903687870f0c2ee838513f10f0e0958239129a0cce41b90368473246c12b812a838f121c50141b1890621bc2028b15126e0666030829e82530ee41de8022818315ac060411b833207d418a40c18ada28b2054c35d18a900b637d853f0a1606f4284872b03ba15bc01687e506fe29fc1f98889053a312403f80a90e95014604986fb0b7e396c028869b0b12040409480c10472071c37283c31c55002e0348dc70b7e10649148e5b00160c0c180881103620ccc671400b8b7e10645248e5b1a4e106452483750536002c2f640c98aca2fa47df811b0191106e0b0833a837706ec445441986fe1622207c5c510c9102e1e8840a80672b445868032881b1f949bf43b78a3e0eda205c3cb0045090612082431556034e44b81cf01a5018e43788091c96018c6544409841a103a202c86f080a0fae1f584d0880b21bc4388b15042249c214bc977052e25d211cc6af018211143ae823888071bfc4cd4239812616fc5c382388803053409486130c320024327844d07d10c1e2b29007250d07462b28683158d06160e8818482670c1c27f865702650ff62c4858f0bba2222184c3090e1500e624388d1007218ac63d43fb8d8e105436443f992d612046f743f78dd646e20bdc52302f50bae89e82ea815f187c057402d8d5e00b200ec01d0fc5001e2668006800b1334002407f899a01fa1fac4cd092d0fce266840887d3133420243e7899a14e21f2d36b127d0f76a52893e87ab13d449f43d389f224fa1e8c4fd127d0f3e270893e80e701cc49f407980f224fa1e5c4fb127d0f06299893e877f14bc49f43bd89e624fa1dcc4ef127d0ece200893e8763100c49f43af87f624fa1d5ca55127d0aee246893e856f0a34463410d9fae043201fc5e3007d094612882b6846f08dc15d43a5a4de04aa142c5d705090a3e241828e805b00b41d543a18df6126a16cc2d911490e762e483f2859308544c8426d84c209b210dc5c30591014634d8050837b086c0de43998c9a29aa041c08303b90e3e00f894e86fb490419e435186a223220a2c4eb127d043601188d5154e4c040864011802205120c0c01103010dee00893fc86d70044752436980224ae21b2c01128790d86008922285cb00441724271802209c21acc01113750d3e0088978869b00443be433f8022132219ec01113b109be008826e865b00444ef431d80221de215dc01113c90ac6008898a852b00444ce41cd802224c20e5c0110df9051e00885ee80cb00444e840538022271a019c7cb0f05007e019893f0eb61d3c0298295003e051c35f812b0e5a01944de8493181d01962f991e713661574380848704ba506446888d7119e111c81b82bf057a21bc53b8b6f0c721e9455d87c7109222c403281cb07de13520e5c39f057645d206bc1dd26fe035a0a3c011136a479c4e840d79a9a12ca00fc32d0d2a035c89e903500de1bec00f82b11e7e172c094904a803f004419680d7206a1a5489e806f0df60a5418c874f0eb600cc42f8b910b92362c0e583a714fe3eac8e98a49060a218400f8419063a051c25d84c90859035e196806f0d2a184c37d8033067a3a3c0e680d70042474c72785cb02510cf6196806f17220cde79f904a865b04ac30d874f2331))) (q (q (ReplayFast.packedGroup 6 0x24ec29f851b01c62522016c05f000e14044f68003005a01ac041874f0a0e01f430a81470e76087203ec6490a7e141c2848177003a22fc426837f07d101ae2808007000627b402f802d136a26043a789b90e12235c53b8a8516c626da016c70911ae2c04394806b0ade00b41bf87e50d4a315c79b406b8df626043a789b903ba129403280df16da242a016c56f06fe315c01640658b8a052a02fc0650a02001c4be805f12de27b438388cf15a2104428f8d8480bf01942808003069a017c4b9865312de25f400389ed0e02233c568841108c225fc336823f12e901960018501000e031c0328275271e0d8c0678d2e80cb031c03e800304561afc03280070a0227b4208806b137e263c4b3938f01d6275415281310bae1c0446888d711b61ff42b38a770f362f1406f8f5913ba0c1c0e887b5004e1e243f980b701ca07b4195406b800e27b456080070a02000c0358ad116de1ce432f895c80d727b470c8959054a03a438485d711a2233c3fe8ad1045a01ac06f8f58818f000c115865318d610441158065000e27b400180c70ca6146c38388cf15a22dbc0b681f303b6194c0cc41f382da1c1c4678ad10a3606644ea416d8e0e233c5b78ad10a3605b40de897f03b740c44c741bd98f2261a0b6c70711b2220c4678ad10a3627544e6898520c61a1c71882590f9628f40c38506823b083c3c440c788220194003850113da26fc4da89810e12233c5b7910e80fb1404001822b000e194c493806513da104403e8c6b124101f6184892a80cb001c28089ed000608ac75880df00ca017c208807d15662f1203ec9ed12ce256428f81f280bf000c2df865308323ac46e38069000e29345248507037a103c0d0819b06ea0b6467192fd1001000e095807d000e017c48d853f0a0227b4001816d12e226cc4ad89c103b6007c4e2870911a2233c46d87fd16de1e6c5e28281023a2f1429f80c713662d9c3c08f8105ea3822140c4872415098e5e38a3304c61f3a001c0070a0227b403e805f123614fc2c981db0be605b44b889b312b60834383848711a2233c3fe887116de2f140638b670696000a0b6c05f0a7e121c0ed800700fa017c667850113da246c4a08939003e05b44a4420588960fa20b6c70711a221c42b08f4b0ffa09e446c888311ae31dc40485f30a7e1e343f58937054a395c0b6831724e1076e003805f00fa14fc6678943090e05a44a3407d80fa06f40ee409793da1c1c04b88ce830314fc28d828280fb01f4095411381ce438a03ec94300be01f400389ed0e0e234415882a9040a0ed40ed853f090e21bc0c0811310e1060629f820b0301076e02f853f0e9e12644a38a7303b6251203ec501000e27b438388cf16de017c29f8487040a12f41c882a912821d3c140807c8563044402f428185021bec29f82b10d4a412c5e0840085632974a4182b114910ade15c830a8563116c1ff8a7e855304ac10280070a0227b402f89410e9e2524141c0e31275096605a8b82840b140408741f3a9fe1c1a02fc05f129d0666398866d047d0606283872b09a605dc0cc405f82561044280805f128105960e1872f16de2b4443784871a4a2c343da8839017e42642c992eb02af3d2c7c040bf8692134202fc501000e27b438388cf15a2407483181c30e5e2dbc468886f00be0ed448d8943090e34947a58b0d004e22d405f85f3069a1afc7c0868e817f55c44a3848707d6107a032c0071235018e280894080bf001c280805f02ca253c44e82bb08fe02fc1a782b1039a014c49b835905ee0d8c152873905522dd447988f711f20e5c032806318ee220c0ab8e310b9617f419640bf817e0aea0b2c94f0256017c15d82730a02227423f800713da1c1c4678ad1161a40743e587ab102e0bf4280805f03ba227415d800713da1c1c4678ad124b2250423f89ed0e0e233c5868ad116de1f2c504906311b2220c4688b251236251c49d8259128502fea8089ed0a3e38644b789b312b2249c05f82a50e12234446788db10122b443cd82831e56133c83d8e951b91017e4a7841100be08ac003850103e6190c0b2834f039a014c49b8181041a0a9417b8eef218623cc62e82e482cb104402f800713da1c1c4678ad102c907ce208805f0a02001c0f989ed040a1c1c46888cf15a22dbc2949063203a514c3439519056e510a05fc0bf12dd0ade3e580fd890e0e4c07e405f80be253c0958411000e27b411ecac320c619b4126405f929e04ac2088501000e0adc4f68ac3203a418c39781c30e0e233c5b788d110de09cc02f84b3090e3a5c1ae84d314121f24044823c856f104400389ed1586407417985090a162424890832e849f110c03c9216847b27b438388d9119e2b4480e90630e5e070c44188d10ffa246c4a189391282251c81986870f5a4fa2115c5010699081648f891d0a52458a0f9c34f129e073449b836b081105260a480ac8377233c5688485129d03f67a58a0a81f706ec54b40bf937e0bdc4ac40ad93c60bdc4b0404b8e16233c5b7852b131e01261cb85271a45003680e89e28013012449c4007a47e012c17383290a0e002400380fd1fae0ddc05680170965001e0258729047a140428580bf0a12141c208800902560a3401e84ad26fe07cc3a79359040a001c38588d90f8603ec30883571ade003415b4205842a08ac520861483e70c4402541a592e6273c4da895d049e) (ReplayFast.packedGroup 6 0x234456e8fe281c702b43298c5506ba024c7468aee806704ac019894e811321bc24f8089162902fe2418c69232901561b390e280671c04019897112ea157c003896f000625ac07180ad0d7e234446788d915a2220c39a87310d0e2b443e58b6f15ba120477c88711b7e28245b4821102221fec2ca80550a9500ce4a180e3017e03c405686bf000627ec4a388d9110637e44688add119e2b44592855f0f964c2c6df8033177202dc0ae40e3800e043a06fc7a122e5033e32486130c2222249d38ee2818f3bcc53640bf800e2502056c007069900ce291862900661e92052ce9b06263232041cbef128d014e0bb8290808b0834152818b178900b651d90048033233c46d8ad10f36547c58c893904722e8c0db832512360a9449b40078ece0a34095894f1586001ca7a901d1e75001e4a78019000e3cec01680df12ed00b679d802d076a000c49e80451291001e0038649010600b42e181f91eb20e0c1bc8a4d05da29244448290808b120c38385290bd2234446781f110de2b44143852100a500664a7847d1e75001e4a7812b003254844a18939003208d400385f300063cec294901d1dde02b44aa867d0089026e1fd80c680330064095409788c61cca00cc01917121d1c79d408d8e1223443fe8b250f06099485b912f056e4022031c4b502ad00664a4802d076a19dc33e867f003203c424089ed1e761c1c29488d103e221bc029c791017e0e8a022c3c910961c0446888cf15ba21bc5b780e88033001c79d82150a0a491417980e2800f001c0168541000600644a78045069e0a54052836b039a24dc6318481166501160228971028606544ad4045876a01140298975052e27b4031405380a62664496895f286a1c044f682a520ba234446785290ffa2024568816318c5014e022861d013501164eb9309125e25842af820d1bdd00664a7812b000e0064022800308060a5c38088d1119e236c56e8ad1050e1e6c290878300a6270ca218ae480a71874185943506fa0232022c0190006100c14b8007015a275c4e2855f12c21204380905d1bde233c296821115a2318c02283648033001c01685410006014c110809b12ea26644e1895f286a1c0424088d111ae233c46d8add18ee2b4414383270f3637dc504837d0fa202341a2801906de3f2404b812e8137026ca218b8915c9026e33883b50abe018c12e80cf07f22544380827d261e2342031c6710e1232348388f7511a2233c219841308d21ecc568885511ca121442488aa80a7001c001897713ae266c4e2930912c202b42af870120ba37bc46888cf0a5a08445928ad10aee318c022c3670f29001e01685410006014c003804513ba278c30e89ca808b014c0018541005a001c0958a7513da100c14b83b500c6026c0958707119e2b4446b8c7711a21ff456e89c30286188c31082870a4228f450487831f8e39b402287d110aa08cc10784691c3a03ca04dc12b0e0e23443fe88cf090218cc318817915a20a1c29d406382561c1c4688add0902275c4e286291e961c92003c2730256253c072806312d625d44b8891f090205a4232855f041e03bc11188a7117623d4003406381ca0ed44a180fb00c6120438088d111ae2b7463b86c70d8a07847e489ed0135018e031899881f7112474d89ed0e02234459287fd04a22b74240867f0cfa0e541e487b502e2011425c40e592ee275c4cd89c506d224bc2af813113da1c1c90888d111b62b743fe879b160a010c1b3889f206604741128a290fe21ac206fc41d12e5026e04d8a2480a70b5c10a80031e7614140c380df067a253c1968295014a014c1b58ae70a5223cc43787b3051e2a5c0b081b081bf000c07289dd1342278c4e5912b0e02037c46891532001039600180e305e61f845558abc81c714a482e40cf9cee033a041c21505ae06a4148402d8256253c016808312d2039407194f5005a1c044678ad101f5038e32480030e02233c56880e30e6504465b7848107260c9c5e340e592e2000c9ea896a810700b404180e505f20bdc4a480030e02235c4678b0115a203ec42b89530f161ed43ec81110b2605240988146822325742e2890104b607a4a9140fb9e76418c33686150a0903c6001893c81d70f0401740e98b3a1ad2072c02d0006020c067864901c719b43098611274e3b8c0cd8504819f2b5438040c78eee1b22041c003010624f204bccb301e1020e4a193d5127501f650c842c80d705fc18240638dfe2654491855f13da1c2444688d111ae233c07780e70f6631dc568800680bf084c380402d8256253c38082131e75005e1af8a0a800f2fec572867121da03ea001c12b1272001c02f891b0e5a14044f68003002e00b41c280690e9e018c3248ee30f720ff406f86130e1219b446888d711b61ff463b8b010f362f144ae895912c224040f48c031c3a04dc22f811905fe059a031c003000e14044f6805f0a7e246c00b802d0e9e01ac03183c300d215c438388d111ae236446d87fd18ee29dc441879b126e08341528bc50d3238e40d2866f146a159408a900904c501ae03489d712c2273c10681c680c701a44f68e19136a071c4db402d80c6001c02f89ed0302044402f4017800e017c4f68003005a0e1403e806b070a3b8c06f891b0e12093439d88d10ffa1bd41058231007a005c757407d80be001c280809680d7005c22a402d80be00b43a7800713da)) (q (ReplayFast.packedGroup 6 0x2b7424091070736235c53b87fd15f21e1412b94a306be28cc50587a511ba070202ac70111a20e5402a86e70dd215ca02ac70111a22be47a88b250f0a4b5c3d28e471bde3a8c02a90e280bf000c4a640078a4a1a1c6464003800e1da40014007800e04aa025c4bf07c1001e00387530005001e4a78949015a02246d08707119e2b44a72800300be0b8405680891b421c1c4678ad1000e1924025840b021201c47eb843b0cda533a025c0070006017c32480891b421c1c4678ad10096147c57a87310bd23064179866d089a18044a285c31275017e0448da10e0e233c568805f0106012a02fc089015a0d8c00380030c92017c20583cb126e00761e783b30039017e003805f0112368438388cf15a2025428f87310cda033c7248536812b02b449380439326010c2418bae80bf001c17380891b421c1c569805f0112001c0568db3119e2b444a08b3705e61044324826f0006418c33686130c22222477187e5070e0b8c1f48507038a00ac05e4089800e000c04482e101c64a347eb82e7013e4292044c08904721c1c4678ad100bd02260568239000e012c38388d1119e21bc56880e50c92103c20586490a3e418c243807d8cda02fa02bc3311881012e0568940800f25244a180ad0096001c6d0870911a2233c46c8b2515a22dbc4418937128237dc8aa87830f6a282441c8057127a043c0f8930b037217a408890990616031a02bc0ad1282012c6d08709119e2b44003893722aa37dc504878311b2220c4688b25021e10445b781b9090e0c2c1938a0b101a015a003c94900fa001c0258da10006250c4a3870911a22e243d98ae50ce20bcc20d8a9680fb25240258db311a22c940038943128e553448d4007800e01f4044852901290226025807d0e02234456e8943127a246c47f804303fe095203ec0070a521042003c07d000e02540448948812b000c168821507a20f2c0118177248a225c1988292811302b403e804b0e02236444188d10ffa2c944a08da1128624f448d88ff008603b40dc8255207642ec3748cbf1d45001e056807d0e02233c56885f304e6496439a82f3000e000c10a8a17248a2aac0fb4007800e24f203ec4111292000c04a804b1b66233c56882731b420c64295828a8097012c056810e809702b4025807d127a1c0446888cf11b22b745688b6f11062504a6f833f0ba2268a003c2390e0e233c56888d11282147c00380890e621f241e4407d815a012c38088d1164a01f405988cf15a2148c6bf407d815a1c044678ad1014a03bca67866d00060984170872908760f447eb947f00f903c64ad89551772254a077c5f3015a012c38088d115ba236444180ef0a3e24f4074800681df264c241820681d309fc4a040e5a99e537c397915a814b012c38088d115ba07aa02fc0ad29c9012e208804b014a017c5c48003015a418c80e866d0e5e537c2e887290c22142c284917d04da178425683d6814b029402583b5015a08e466789490e0e233c5b78ad120c6407433b872f1282250c243841f0ac237ba052c003014a155c28340a58096039420880ad04721c1c4678ad111a20ed4831901d014a059474840e5882208e411e404b81ca08e438388cf16de2b444688949082208e4831901d0096070c3978943123603f449d40e5800602b417082610822141c38088cf11b22b444419063203a0bcc39780f71f262502071c00305c2452a06fc1bf06a5035e294899b102648040f881c3087e2e8a056c76b000501561148b80808b159c80c88708067085413882408007000c09540198df61a9403780930c26053482591c11e7d000e00487510005001e28f848311a2233c46c8add10de2b448ca88830dbe127426887cb1d860d0c6dc40038256253c49c80450066006405685f30d7e001c00182390e0e233c568893d0906250428f91950e72038a022c12b129e0064003800300aa01144b5896f12a2120c4fe82d7042a234439e88ce80ab00640038f0501ae4172022c0ad006601145af8e8d003217cc35f800700061c1c4678ad1127a120c4a0851f01c64652022c019015a00cc321800700060154022812b129e24f449c84831282250c634851f0e722514479869310de02fa06bc51f1281015602a812a817f36942684055929e08e42f986bf0a521c1c467893d128602fc4a04045825624dc4a7828d05ae035c00cc003015a00cc00c8055008a001c49b83630bae3d64082840a808b18042ea8d73075e4e9c3918044803300640954055879600cc0568643049e293433083ab00aa037c9958b1a81bf293414e817700890156321824f149a102c0a281770762292a022c3d1004500664a780330be6039400c805529ea24e44f68707119e2b4446888090ffa547c58c89450d1a282449b87e7008a246a02ac939006602b400c8003000e03944f68707119e2b4446887fd15ba250449e80e9128a0be448d914f0f6a28244a180df0aba0e544018e8710e203bc02a811c81d3190c399866d01d1006607289ed0e0e02b401985f30d7e164c07894f5003103c601980ad0c861a4c074c3d108550396056803301ca1c044678ad11b0a001ca0740e58c86093c16b889707a20f2c9c64033806604aa071c51f15ea0a843e4808910fa23442a3831f0e0d02262418add0111019e4b7873712e500ce4a780070066043c033403381e202b4019865318aa0d7407189ed0e0e) (ReplayFast.packedGroup 6 0x7408591bd28c5042e38388cf11ae29dc08592d504322732085cad1021604b44c3839b0a464242085c73712210076320810b07aa00740d8c3d3004506a601b83850baa3b9c02b836306321c1c4678ad111ae29dc0cc8944834b233c56894d112ba1cd43e58b4d16d1066e46b88cf14ee2b440964199928e04b447f410b8a3e190457a873124b20bcc336814f05d6042c3f28d9914920b3c14d405780ae04420a4c0e30292341c08f406780ce25d202bc0370bae080402b8935124e518c33691bd0c8231ac10440e583b2077c51d4057840200dc2eb8057019a038c0a4870711ae233c4218ad11a0e1cc408f866d0c823b9c3728c6b06ba116405281810775015e10080370bae06540e5870701ca0e1c1bf8a49034a253c02b819b033106962eb86410dea33440ee40e5806e175c0d24057949248a410085d719a203941f2829f039e0a6c99480570305069638388d115f231d401b419b8e0e01540e4881283330f4c33141959d521c1a0c8d02508c62fa20c5c14f054d061e80e82ad224e2da201bc0370255000e0018efc8303000c7bf4179800617aa0b8c003061d05be001940682db000c1f6416980063f120b3c0031799059600191fe82c3000c628415d800632520abc0030da1052e00182ee8293000c96c41438006523a09cc0032881047e00189da8223000c18e40fd800625ea076c0031265039e001899e81c7000c4e940d5800626f2066c00313d10296001898c812b000c28b4091800619a2041c00312c9018e31d811e806f00dc4a140558a3e038a01bc0030166015448d803713a630e44e7801f1b3e0bc201bc003129a00dc0318055010630e44dc40838a7e1c244688af90aba020c43b871c80c7015400f80fc80ab017c02a8063012a253a041c639206d018e01b893500aa1c2446888cf15a2235c53b8b2100be249c2ae8b2515f2018c1898ce701a9015602f80370166015424c892b13aa26d496a870711a2233c5908af915a2339c7ea8f510f96228c375870711a21ff45908ce715f23d447ea87a517c6039c11686e7119e2b443e588d911061174041403795da017c01b80910166246c4a2853f090e25243178742812302cc01b8945003e017c6cf891b0a7e2bb42ae8b2515f22aa43a08eea806f000c059803701223d0461c80a513c50256044870911a22be47a888cf15a2235c53b80d4812300dc02a87730122253c04a80b081931c244678ad111ae29dc468855d164a2be4031813d01a9025638488cf15a2235c53b855d0d16449c468935b164a2be40318143012a247a048c0b31289023606388ce80c718ec38f81930af1016e38188cf15a2235c53b88d100b60ad48bb405b95f2472406a4037800602cc4e9855d13d224cc02d81310e12235c4678a7715a2449c34580c900c625ec01b89e1167204e40464037800625ec2f9870911a21ff459289330d7e02442ae8709119e2b4446b8a770d16449c01b40918aba083c073903b04f208b4554857b0122399a01bc70911ae29dc01b40638006274c38488cf15a227a446b8a77224e23443b989e109462cfc0318c8c8193000c4e989e90e12233c56888d714ee23449bb89db0bea32347a3884b0d161ed43ec87b320c603247c0405b9236044402d80b300aa052438488d113aa24644678b6f11ae29dc58085f3093202c459280ed162615747448af91faa3d442438d2b10e21e9406688b1156a1a420a4c05b0292246a052c0a51872273a0a4c0b30e1223444678ad111ae29dc4a28af91ea2437406a40a58aba02920a1c703119e2b440ea87a5027b0afc8bb413787361b72088c05b016604446cf8cc90e123ee4468924f122104466cf80b3126a24ac49688fd237a1c0c5668c8d066a23444678119022e2c9457c87b315a221e438f8a8f0e6609dc21c40cd8aba2d848ba843680b7000c05989d30aba27a4a14891712660154384823711a2235c46788db164a1ff45808a7715a22dbc3cd8ac5224e1a2c088805b13c203342518b3d15b22ce41a0859b011a2da202dc0030be6274c48b9429158a105c2ae868b224e24cc35f813712f61e44457863f03c60644819805b027904de0018933122e274ca148ac5082e17cc35f813706320b1c00189d30aba1a2c48b8ac50286074c4c6414389320ed421b83411a4a02c209bc1371c9a38f2088c00313a627a48939377225217d2059c9430222017c059870911a22be44a4801f031904de1578e56825f4efc81b40b38166250a08ad3bf0e39044e1519176816702cc088cc3900bd03f641d805e81f718d481b40f388424642077c3d31a6d02ce00180b301de03cc18e40f78d26184c2e484770dca05bc8d540b381de246c02f89490e0e23447539037126e186c0598d9e81e702c402a40ef9286253c384805f11a2233c57c871d0c4a033a072c8cf15a2418c80e872f1282038e46c8883119e2b444688af90e3a186c21240cf8b26031e56884870a52464a05fc8cf090e14a42fb9194817b147462984e48097172423b804a80ab0154095409b8906011202ac055127900960128aff0135015648d82571286246c02a805e81671a4c21740ad97e22fa481281bf1f01029638088d714ee233c568868b11a22be47a887850aa500de7c08036812b2be47a88d2b0aa5020e244808281130b0c8bb408380361e944198a3306e2044a039c0731a6e093a038c70111a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1c206fc00b00b60344045815f003e14fc09984870e0e234446b88cf15ba2be453b8b6f126e251c2b289a904222aec49e88ff104e42ac02087831d06062478340d180b6007c4a0870700b614fc01c89468117016c00f883a80b7017c02d8447126d016e49c805f129e24dc02d808b01a21c2206dc02109fd022e49b805b011602c438488d1119e2be4066cad1127a0a1c1aa8948815f25244a280af128d02ce15188e28117022c02dc05b0ee60c643838b21015a250202dc7730016072c38188cf15a2016ca67866d128a1a0405989470c8210ec30886131fae0ebc37a83ab057648dc0ba80cc8167002c4a2805b126e175405986410b1631ac08083ab001619041cc8ee70a1e162c1bc88c3012a040446a83dd27f5034691a8948819b4e9c4b6838881671c0c4678ad105f6234457c89411e3a453c50480e5128d02b604783b68157002c1308107048a01347c48338814b19dc022405b80be250c4a7894500b624da015c02b131d021e4c98431010d0266047872127663f3204bd39d0a8d023e110800a80ef148403a400b8256002c49c807700bd022e38388cf12822b444564025859a34d2005c12b00161d7c012400b80be08e400540838e1223643e188d71602234457c8083001e022c0478720801b2b4400684870a522c34144408b919e2b4436980fb1476233c56888d716020f24504873315fe037a005c91b129e002c04b808b1291025e012870711a22b74058853081171c2407d88d1119e2be45688f171a561d1c51d83c8810f4b9404c40838c6e079438f81931b39010e2a785b0804b017c01280870a7e246c11c80b30ae2010c383809701062502021c239016614fc00580690e0e234446c8af910de3a9c44189490116010a041c70711a22be478b853f1a5623644418ea710de020a04bc00b11a22be469588d9110626e44c481fb18361c7471880390c79021e11c802512821c1c059809700d2021c46c8883021e09fa04bc10b129d02268aa811480eb14ac097402580be246c12b8024808b18dc0c786c6804b246c4a280870e06234446b8af914ee3c5c01280fb1a561ea403a8487008901d6043870311a22be469580fb1e2e28ec22b4045a2ea047402240258a7e253c0438703019a01d456c82730a820c6404488cf15a2234457c8f1711ae29dc63b8025147618d415680ab16d1009633b881505fa06fca5d802480eb017c4a08075123614fc07f80870e0e234446c8af910de3a9c441808b9a563c5c041c0830e3901d64a7894101fe021c03a8944810f002c4a440838c6a1e943e38b55010e2e0a03ac67728c5002e11c812b00161c1c4688af900ea017a038c8ff00570e6c015400b8eba002a01cc51b0071002e4a7812b00e209cc005805f00ee04ac24387070a52022c467407181a253d4005894f0a52479446787070255015620b82bd0c7900de4818be711ae233c53b8ad100e100be55a802b8dba003c08c8f0d0b3d005e92e812d0a5206f2005c12b006e005c2df800b00aa00bc1e080790056020c0a280b1204e04a2015c079078200ac01b877308ee01a438388d115ba2be41dc83bd0252055c390866305460c6c1d58145012e004c07b821b080d025e2df81fd020a028c6638590805f16fc34f83bd0252198c04b80a5005d020e2df86ef07560aec5ce822f010502960fa85550dc9025e2df847101b604a2041c6ef0369015648d819500bd005e0958055002e24d438388d115ba0f1a00bc91b010609cc02a80d1002e025c0718a4712e5025e04b80e7023e1c1c2b288d7119e484453b8ad10149025e09b8a4712ea12042c187070aca1a045b988d111ae233c9088af914ee2b441078d2b1a82025c3d281d70b41029610780ac80e325a44ba81d10321005e068801701c628744b94017801600dc06880550a821afc03880fd01ce05bc3838b7311a2235c4678add108629dc56888910f22216407680a50302032c190846d002e0eea076c0370c82175485f814280e304dc076870711a2235c4678a77143a01c44b440ed826e17540768706826f291c4b540ed91a22b742118b0480e312041cd8287019601c2068c77300150306483899903361c0a041c94f025601540058773018203b407e80e7010604e438382a501a223447778c630ffa20240b140c1aa620304491892b123e24748c782f70e0e4d8c47188cf11b62b443cd82fb21ca0262060cebf148e254202bc2ad026d0156058800b8256017c005891b143a24e200ec1890e39002e4a0805f006e007402a814900161c1c4688af900ae268449a89dd07e22ebc390871d0c56089c0cb80c110e1015e38380570e0e05c40bd899882e3150c10c400b80aa00dc00e870711a22be40b8871d0c36002a0b8c037003a01540a483630e0e4e3c403895f29a208620a4c60b1112398202ac0550292253a02ac201006e00746e38285129e1c1c01b85bf00aa0f4a066cefb0e0d0076095801d006e15c40d289d5134203344df89351d7e1c1450e896711a223644be8add15f2437444181710e42065c1518597035227741f889a883531afc2f9863d082a105c2a2849d0a3211fc24180d4834b250400e81498e0e042e0bd893c81ab01cc0a283b1076629245c6405782f6248a00ec12b0222253c38388cf15a20c6402b8363006e069408580d5003a0522085c05706c606a44a0803706321c1c0d288cf15a2) (ReplayFast.packedGroup 6 0x4aac005404f801601b410080ef0b9602ec01f8d9f00de0b7409285e10de20e9c02783770daa16ec1ed8185028209a440e824880df11d4372866d02e60f52036c00b0246056a02ec0ad1325014600c828d00a2017a02dc3bf01d501463b980191b42002c0af89370e02253c46888d7119e29dc568894115f23c744a28943229e06ca025c6eb042207fc6df849d00ba0d9c5138562805b002c13085aa802b002c04980bb0029006602f8c29005a0064036402d8016014402d8071005a012c30d809300dd014602d802d00e240dc005861b0eb60142038d037001600b402d861b012601c438388db0f36006405140718e0e234457c871d00b600b403880750032186c06e4075805a016c2df80e5003204a40884071803201c4042807503761c2200ac00b01262b840b3842906fe00540118fd702aa06ac0084075803201d4042805b005a02cc38488d115f24dbc03880d7246a4c92059c00b0b8a2b8408384b706fe013405940a3a9ea03b203ac00b010a00b402d861b012601c400c9177032e037c26d870911b61e6c4678ad1003248d44a889010a4207a47b38074810b016c0168dc70b7e0394011808500e21afc38388d1119e2b444a780a30e8e314c57c801c80e301c405f801901f902fe00c802d29ea253c05f83d31f1102ce7eb80b3048d02fe005805b005a0064025809307aa108405f870906fe233c7eb8ad10e660eb43368613029a16e42c28361033a0592038c05b019e00b200cc0190ebe01c2053c00b0b8a029a038c0710e12233c4a488d115f224dc4a78ad101a10066038805b005a03a481b861b106e006400540e980e2253c4a4893700961c1c46c8883119e2b444688af91bee03a4174894081af012c4b3896112a6020c480406f906e01bc3528613029a0cda05fc00b0e4606c2038c75d206e016c01680710e1216fc06b86bf0b26186c2c4835d090e31bc05f89a081e30bcc6ec40718e12035c02d802d00e2039e2df80e681df002c2df80a681af016c01684050016371c16e85bf01ca008c0268217001616fc20c8fd703ba03946e3813f0045033e6e385bf01ca06c2016c83b005a1c2446880cf068d00b6067801f005a259c223897c805b00b438488cf0d7e17cc05140cf81c61d7435f802d0be61c24467894f0147033c02d402d805a038a040caab04d900b6040804b01461c244688af901ee186c38f86bf164a2b7446b884301ae03bc2a08d37010a00b44a9895512b603c44808bf51cfa1584820402d85560acc4b4897112d6240c1b68bf5005903de005805b0102028c02586930c22184c21d8f3f26363f5c0a685bd15ae052c13882de81df14fc08840d7810214fc05881108147020402d853f0096044405183bd1a6d028e34985cb0c22184c79f86a31d1e07f42aa80a281031014005804b00b6020406b86930c22184c21d83af26363f5c16e8247007a301449e40d78016012c02d82610b96080443080cd0c8e005494291a31d1e2a4c1d8810c819b1a4c22040818d260244077800b07aa184c21d931b1fae2a9c026808126fd0246005869301761102025c05b0096035c066809101ee03f69c5870881ef002c37d853f0b861a941cc8d3b238216d474783a9074e0562076c16d0749036606389e281af002c066805b009602442e180d907420cca066c04b01c50246048804b0e0e233c4688af9126e03344a740d18da60d5204dc103021900d600583ab01f200d2048c05b009601a4071405981ae278a025c0590eb6026c025861b01a1012e02d80910096026c02c80f70e0e2344076913b01bb31541ae848701b903b604d805b0122016407b85c91076039e09480e5970e002a06ec70711a22b7457c849d27810246048861b013603460b688e28123002c04d805b012602448a487068123016423b805b0b921afc2c985f3071e028c0fe8707119e031c094404b8016026c02c847700b6172403484bf07ae3f5c06880dd01ca004c138804b0702211404840e58016016c02c809b01a203740348d9f08ee172425f83d71fae004c02586d901ca1b942d686f5095202cc08d40e5801611dc2e484bf07ae3f5c27f81a303420d8206ec5031a6e03da068c00b00b6016423b85c9097e0f5c7eb80b115861d1c33684ff020607f4372819f16a603749bf409b8ee60166005805b00b2007c81b861b00a2367a02cc11100b2022e3838071929e042c4a040598016016c034870711b2233c56889371106235c58088d115f20c6435f8593129e25044a1810f2392533c7ea8f1d0f9628f451d868716561f5c3f7894703de00fc02c8e2311fd016e02f807101a20394045805b0a7e1cb407383f10e0e234456e8af910de03b45d7849d0e423c7ca9493d30e3a01041ae861b032e1e3c3d481350f9a026c1f18e8b04f60fda076c08b01a21c1c4688af92781039e4b0879312ed0346068875f00b5022e04580e501a201c407389490e12002c10f80ab028e0542073c0d101ca039c038833281cf002c1c2872309fd039603880e3929230e44a140d181a2017a06fc961088e25da068c9410e0e234402d853f00e22be4437871d0e42065c38388cf16de24dc4a48635090e146c5b38b5510ee13444a283490ad249c2038c07100bd00be1cd802e80e301c4045c937088e24e2038c9450016022c0af805b003e1afc068854101be251c38388d71602210c53b893b03a2)) (q (ReplayFast.packedGroup 6 0x234457c8319127a012c0c6804f80324a640a5403b83ce00ec2f980130002164c38088d1119e2be41e280d8807f368481b403b800200645d480fd0c36052c1ea83d30216014c01140138076004c028403b807617cc009803f0087006c49e403f814e0e3a01dc013007600042f986bf0b260e3c04689fc80770064027804280271c044688af9031a000401f8701119e1afc2c980190be61a4c0a780130252006c06389a08027016c00985f3000200fc38088d115ba0c6400c805d067e01cc01d8101073a343202dc5f3007e1c044678ad1127a006c078403f83ce00640008693007e3684202814f029244f46868141009a062a01fc03f012100d600d84e8803f03f408740018002007c6d080e2803f00d400f805a80c700641398081134203044cb4035806a016e0008da1107500d601a81688083094c04b40358be6000401a805b090e0104380801b11a2233c4ca8997120e4d6c03d40418002268448c89cb13aa10d45778c050e1615741b783670082234446b88cf20822c945808a7716de15e47448ab500c6282202dc01900e6016c03a812880b7016c00089f30e12234459288cf16de235c53b8b0115f22b7401a806b134224644e589d5137e25f49609109018a4afc1b3904280b7006403883ab006a0004077809d01aa016c6d0808a80eb03e40bb812c80d70004055405d8e02006c590805d134100d601a806a805f2464017898e808703f41ea80730216010c096406b800227cc00c80fd206e45dc30d82a3212a0c54021d31b021d00d600080191b4203f40e58d71006a485c81b861b227a023c08281410662009201ac0ef026e0c0c0354001810a000401a804300a30a3441d4043800214fc2f980510037120c00c82730e02012ca0c8c6f11a20afc15e8af910de1c7420b801b0f1e214c3e691b90686010a028c085000200d400f896b13364b3c4ca4035803203f407780dd02622aac07f400183ce05a401a80850be6006435f8075000201c4051894e80031c0446888d714ee21bc57c8add119e0064139811b090e1c840929109057a127438e841704d618f400d878f0002032c2b988530f9a16c421e805080eb25ac4d089950192265a028c3ef07ed00d60f38019013a021449e80dd063203f438088cf15a2012c01a80f100ea016c09480511a1a0092025c70111a22be4025871c81e3006406e80ef006a01cc06a81010a3203c204ec30102fa04fa025c483003209cc380941918de23440cb8417009502165d48d4f1b3e021400f8948810b00641398085013a273c4e28f6b0e02233c00680c984ba032204ec0850272027412e811b8e02235c4678a7715a2046a09cc0851b3e17cc38488d7119e29dc568809d024a046c4a780c91285049606389d482370064139897d12e2061c4b9409d9b3e006408d809d027205040e58146810b367c00c804f139e27147b58125010a03244bb412581fa0f54092404f8032046c02741598df603f4352913d08a103ce30d80f314e500ce07e82bb0de9002e019800a82af114c00540d381a6002a0aad237001505465b2800a829711140054149889a002a0a3c23b0015050e5af800a807f00fc005414183ee002a008c0110015027604e800a827f0cec00541398a2a002a09bc2c9001504d651f800a82632bdc005412f896e002a047d37f0015011e0478046825b225c00540938126002a092c1250015047e411800a823b023c162411ba282002a08ccad7001504566c7800a821f0d84005410d811e484a085d09f00150426850800a820f3dcc0054105919a002a081caa500150136026800a8203285c00540f5811e03d207fc243001503f610a800a81f30b4c00540f785aa002a077c2cb001503b6084800a81d7040400540e9820e002a06fc0f900150376130800a81af072c05f40d18016085405c8823097502fe05f800a819b2b444cb89cd09022c342ac862d1f1502fe03883ab2b2d02ee00586411d8e0e6410140ab93e620ec053c01900e2028a052c17b12dd01c6005807300e1028e0058701119e2b4400c8073042a0eac63f8897039e2c5c1798b1b0e66051433683b10c1a01bc215407182fe198484f8645089d012e56e8af9013100ee0058019059601cc50b866100760bcc1d5905d0a32035200cc01900960a32036c40d0015012e036800b009614fc038805f127a120c05181070e0231bc468835d15f2347c38e40a39286012c02f8c831292026e00f81e680e3002c03880ab02be41f402f407180961d74038404b80960a3400c40858b5209740bc408184be241a03ac94f02ba05ec0b0404b809601b66d080188097012c03680a700e32a0c02f406d82620c64025805f129e251438088d111ae233c57c8c7715a2537c49b8f1d05f6252433b80a51e3e28ec51c904f0d91014600583b3077a0ee404081448097006414680191b421dcc02880ef0096017c5d3818d0e3a186c066404f87aa06c2025c05101de006412583b5129e017c4a0804f067e012c349806c809700644a0805f127a250c35f8d9f031a239c4758ca5110624dc4a3855f0096462a036c00b0402172c43082dd00e201b41d38e4f0b72050416f406d801608042e5886105ba01b407780751b163d0c1e681410dca092446a8d3680eb002c16e809b05bd01c600582010b962184077928517923a3c03883a70c260e3436d83e080e30f7c36d890480df) (ReplayFast.packedGroup 6 0x4c4030853f0e1223444378b551281001e02f800700020a3400c81031b41001e38488d115f2004c00d800f000e003401589dc801b00b400b4007801e003400d80130e12000400388cf15a2234457c8add0ae21afc00a813d003a268481b8dfb0c3602a200ec01d004e266200ac02f12d5003e006801b00261c24000800711ae2c042b88069006e0054012813d005a24644f1898f03d22db407d90fb001e04ec06187a90fa603d2016c13d0e12233c56888d115f200d400e89d6804b1c244688af92811007605e801c802f009438488d115f2313400b4025805e266a00bc70911a22be400c827313ae266407d8721002e1c72006c00d0632006c017893c801b001c000801b00261c244688af9001a2774012802b989a278a012c9dd007200aa006c001000e01a400c80fd005a0c6400d80130e12233c5688b2104e602b4015800d15ce0092015c5bf01ca13fc4a0401b929e00cc003800100261c244678ad100761c244678ad111a22be449c8947003624f48848287005500ee01b80b129c900de00c80fd0b7e012c6e380e504e2042c011804d01fd00ce4a780190632004c38488d718ee234457c8add04e600cc01b8949127a3c7c97289471a3a19c4022811c806f001c00080e7011600ce0038019000203f401680130e12234457c8069019e252462680259222020c4c3401780760432009c94f0002001c2f985930e12006400b8013004a00cc02c860b0b7e050c349814d1dce02ec1a885b880671c244688af915ba006413980fb006a00cc4b540358e12233c568813d006d00960008007002e00640128271004200d201bd0fb00ed00d627f8110802700640098035006e09c4010812911b2220c4678ad111a22be456e8949007e148487d8087008202d4044403f814a25aa01bc0fd01d2024c08c8f88806b006407e802504e2008401a80f7009a004201ac3d500450096059861b0125005e000800700321c244688af915ba09cc18c8017006a252407d8025006624f2012c007006a1c24467801906322c84056894115a2471407e802509fd00d600c84050295005e07e802d0c1616fc3208693029a3b9c0a586110b7234ec5008204800f001c00b80af002e001c79e4017929e001c38488cf15a2000400c80fd03961bd400b852929bd00ce390871d032e026200bc0fd0756047c0bf80b90242005c081810b0629009e390871d00aa37ea00bc64b089d001e00b8007004e253c38488d10932233c57c8939019a251c38488cf15a2006c4688af92212235c53b85650d1600aa013c007002e1c244688af915ba000400c80fd039602fc39080271f9900ae3c18189206d009e151803d0021001e49e80190002012c01980170d7e1c244678b6f15a200ac00380350a8204cc01b813d007e243c4e68985003601240078026807f233c56888d714ee224492e803f009d00d6033906319c20722015c0190002012c01980170d7e1c2446b8a7710862c044ea891913ba25f45588035137e04cc01540358e12235c53b8ab12156236c3cd80b703be0f649e74007803200040258033002e1afc38488cf15a2001c2a08133006e014448789cd130a006c00780270d0e00d2013c70911b21f0c46b8b01004e1eac3c187db0f7e388c9b1804703120c8c471405180321c244678ad111ae29dc46887b304e6224492e804f1a0e15945f48bf10d021a2c08b8f4718f61f9c425862d073e05ac5e8404f919e2b4446b884300ae261a003c70911b61e6c4678ad11642019c02789cd136a4b54003801b03be02dc67383d91479013e38488cf15a2236400c88db0f36220c46b8a7711a21ecc57c82731122013c4db81c9055a15945f4917518f6009c3c8862d0fd6214c5ec4021804203b4084404f912202dc1ec8040806f0064139803712e5012e07485d702a202843318043809a045201fc8cf15a2235c53b8891024e281a019c0170e12234443780010032050c01f864100322684019801380260442019c813090e14a403e4017929e1c2418c80010032040c00b8945119e2b4446b8a77003209cc0cc4017802e006418c80d7005f1c244688af915ba006413984830e4240dc6fd8587082e043200bc0010032040c18c86bf0e12233c5b788d714ee210c580804300c600cc02589410266005c01789d4802f233c5b78ad111ae29dc00c8273002e2512025cb21015a253a019c1cb0065010e38480431342012c3b9899280970c645908019015a035a021c0010032040c01fc1cb01a100ee2418586806b14b4646401b85f23942009c12901f203f4039855b0251000602f81e70002004c001c53f0be6010a000c0130032000400d80031b3e0b0400c80130002006c0018d9f007e03bc07e80dd02ae2972001c6fb0a7e03f40ac86a508a2000c6d38135061a001200dc09b00271c044688c01006a004c01d85f30096006c04089951872266a025c70111a22be438e80350096004c13889f30002006407e861b01e640d403c917705460c5469c866102ee0eac07f8145013e109a025c0010e02234457c804e806b1c044688af9031a012c009803b0e020a344678ad10be6014401a89491272006c16d813d057a01dc4d040518e02234457c871d0032000402883ab0096004c01d828d01fa186c079903500f245dc15183151a7205dc0a28129075e0ec4037809480a303f406f81232209012e000803b0e02))) (q (q (ReplayFast.packedGroup 3 0x2400680150032001c00089fd002e003c00983c30a7e0a3446b8a77272604f407480fd002201344678b6f18ee2c8414c829b2652018424394ad12920dcc29390fb147628240d7801b22da008c1c381550c36069c13389cc803734c40364017800e0024006801513fa2c8429f89391292038428d8473136d005600c80010096004c146811280270064000800704e2008429f80fd0022043c02680eb0026034c1bd8030802714fc07e82990536060c018802900fd00260068001003203f4004800f0022013406d812f1f12008c0768177004206b40a9801e801f036c085400980120036003875f0002006408180071b42) (ReplayFast.packedGroup 2 0x1452e86fb00d2077403280091b4200340898012801303f452e81dd01d6056432580431f11001602f8005001a0064003853f000203f44fe88d115ba31fc008803d1f9a24f2002c0170032001c004800d0a7e000407e800f0022004c02680e9002a0c3400d8005063613fa00dc04d00da023c03f8106802b)) (q (ReplayFast.packedGroup 1 0x17c0038001003203f40028a5d0a7e0024001800d051a1c1c4688af907ea1c84151801100162aac08380928007002400180068013001c000801901fa) (ReplayFast.packedGroup 0 0x256)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h11 h12 h43 h44 h52 h58 h59 h61 h64 h91 h110 h113 h122 h125 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1207,Z1892,Z2723⟩,⟨⟨(R Z630 u69 69),Z3761,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1450 u61 61),(R u57 (R u43 Z2067 43) 57),Z2817⟩,⟨⟨Z880,Z4034,Z880,Z880⟩,Z1562,(R u110 Z2367 110),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z1051 u69 69),Z4105,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1730,Z2579,Z3317⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3616,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,(R u70 Z1944 70),Z2756⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3792,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R Z1480 u125 125),(R (R Z2141 u44 44) u58 58),Z2840⟩,⟨⟨Z925,Z4051,Z925,Z925⟩,Z1599,(R u43 Z2387 43),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z1095 70),Z4122,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u43 Z1763 43),(R Z2620 u59 59),Z3352⟩⟩,⟨⟨⟨(R u12 Z434 12),Z3654,(R u12 Z434 12),(R u12 Z434 12)⟩,(R Z1317 u122 122),(R u7 Z1978 7),Z2780⟩,⟨⟨Z792,Z3831,Z792,Z792⟩,Z1499,Z2261,Z2862⟩,⟨⟨Z980,(R (R Z4069 u27 27) u91 91),Z980,Z980⟩,(R u1 Z1644 1),Z2435,(R u128 Z3245 128)⟩,⟨⟨(R u7 Z1129 7),Z4147,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1825 u44 44) u52 52),Z2675,Z3434⟩⟩,⟨⟨⟨Z580,Z3712,Z580,Z580⟩,Z1412,Z2022,Z2800⟩,⟨⟨Z847,Z3873,Z847,Z847⟩,Z1520,(R u110 Z2311 110),(R u128 Z2903 128)⟩,⟨⟨Z1004,Z4086,Z1004,Z1004⟩,Z1696,(R u57 Z2496 57),(R u128 Z3301 128)⟩,⟨⟨Z1172,Z4163,Z1172,Z1172⟩,Z1851,Z2691,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3591,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1214 u72 72),(R Z1902 u69 69),Z2729⟩,⟨⟨(R u6 Z638 6),Z3774,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1455,(R u57 (R u43 Z2078 43) 57),Z2821⟩,⟨⟨Z889,Z4039,Z889,Z889⟩,Z1570,(R u110 Z2372 110),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u6 Z1060 6),Z4109,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1741 u66 66),(R (R Z2588 u113 113) u122 122),Z3321⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3620,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1277,(R u70 Z1950 70),Z2760⟩,⟨⟨(R u71 Z727 71),Z3806,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1484,Z2152,Z2845⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4056,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1612 u64 64),(R u43 Z2394 43),(R u128 (R u110 Z3198 110) 128)⟩,⟨⟨(R u70 Z1102 70),Z4135,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,Z2629,Z3375⟩⟩,⟨⟨⟨Z453,Z3661,Z453,Z453⟩,(R Z1321 u122 122),(R u71 Z1994 71),Z2784⟩,⟨⟨(R u1 Z804 1),Z3839,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1506,(R (R Z2272 u76 76) u107 107),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z985,(R (R Z4073 u27 27) u91 91),Z985,Z985⟩,(R u1 Z1653 1),(R (R Z2459 u46 46) u64 64),Z3257⟩,⟨⟨(R u71 Z1144 71),Z4151,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1829,Z2679,Z3443⟩⟩,⟨⟨⟨Z607,Z3718,Z607,Z607⟩,(R (R Z1422 u76 76) u91 91),(R Z2033 u8 8),Z2804⟩,⟨⟨Z856,Z3877,Z856,Z856⟩,Z1526,Z2320,(R u57 Z2927 57)⟩,⟨⟨Z1022,Z4090,Z1022,Z1022⟩,Z1704,(R u57 Z2503 57),(R u128 Z3305 128)⟩,⟨⟨Z1181,Z4167,Z1181,Z1181⟩,Z1866,Z2695,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3602,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u57 Z1234 57),(R u6 Z1915 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3780,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1465,(R u121 Z2100 121),Z2830⟩,⟨⟨(R Z896 u66 66),Z4043,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1582 u91 91),(R u110 Z2378 110),Z3087⟩,⟨⟨(R u6 Z1073 6),Z4114,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,(R Z2593 u122 122),Z3328⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3635,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1293 u58 58),(R u7 Z1965 7),Z2765⟩,⟨⟨(R u12 Z751 12),Z3818,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1488,(R u110 Z2161 110),Z2850⟩,⟨⟨Z951,Z4060,Z951,Z951⟩,(R u128 Z1620 128),Z2411,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z1113 7),Z4139,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1797 u67 67) u107 107),Z2639,Z3382⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3668,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1388,(R u71 Z2002 71),Z2788⟩,⟨⟨(R u65 Z821 65),Z3859,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,(R (R Z2297 u46 46) u61 61),(R u128 Z2890 128)⟩,⟨⟨Z992,Z4077,Z992,Z992⟩,(R u65 Z1670 65),(R u128 Z2467 128),(R u128 Z3293 128)⟩,⟨⟨(R u71 Z1152 71),Z4155,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1834,Z2683,Z3489⟩⟩,⟨⟨⟨Z613,Z3733,Z613,Z613⟩,(R (R Z1426 u76 76) u91 91),Z2045,Z2808⟩,⟨⟨(R Z866 u2 2),Z3881,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1533,(R u110 Z2358 110),(R u121 Z2938 121)⟩,⟨⟨Z1034,Z4095,Z1034,Z1034⟩,(R Z1715 u2 2),Z2541,(R u128 Z3309 128)⟩,⟨Z1190,(R Z1876 u5 5),Z2699,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3611,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u121 Z1252 121),(R u70 Z1935 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3786,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R Z1476 u125 125),Z2117,Z2836⟩,⟨⟨Z905,Z4047,Z905,Z905⟩,Z1587,Z2382,(R Z3102 u122 122)⟩,⟨⟨(R u70 Z1086 70),Z4118,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,(R (R Z2615 u52 52) u59 59),Z3337⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3645,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1301,(R u7 Z1973 7),Z2770⟩,⟨⟨Z768,Z3827,Z768,Z768⟩,Z1493,(R u43 (R u11 Z2185 11) 43),Z2856⟩,⟨⟨(R Z975 u52 52),(R (R Z4064 u27 27) u91 91),(R Z975 u52 52),(R Z975 u52 52)⟩,(R u128 Z1631 128),(R Z2429 u107 107),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z1122 7),Z4143,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1812,(R Z2643 u113 113),Z3388⟩⟩,⟨⟨⟨(R u12 (R u11 Z532 11) 12),Z3696,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,(R u12 Z1392 12),Z2011,Z2793⟩,⟨⟨(R u65 Z832 65),Z3863,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,(R u110 Z2304 110),(R u128 Z2896 128)⟩,⟨⟨Z1000,Z4082,Z1000,Z1000⟩,(R u65 Z1681 65),(R u128 (R u110 Z2477 110) 128),(R u128 Z3297 128)⟩,⟨⟨Z1158,Z4159,Z1158,Z1158⟩,Z1847,Z2687,Z3501⟩⟩,⟨⟨⟨Z622,Z3756,Z622,Z622⟩,Z1431,(R Z2059 u72 72),Z2812⟩,⟨⟨Z873,Z3885,Z873,Z873⟩,Z1543,(R u110 Z2362 110),(R u121 Z3027 121)⟩,⟨⟨Z1041,Z4099,Z1041,Z1041⟩,Z1722,(R (R Z2563 u52 52) u58 58),(R u128 Z3313 128)⟩,⟨Z1196,Z1884,Z2704,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3569,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,(R Z1210 u72 72),Z1895,(R Z2724 u61 61)⟩,⟨⟨(R Z631 u69 69),Z3762,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1451 u61 61),(R u57 Z2070 57),Z2818⟩,⟨⟨Z882,Z4035,Z882,Z882⟩,Z1563,(R u110 Z2368 110),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z1053 u69 69),Z4106,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,Z2580,Z3318⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3617,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1271,(R u110 (R u70 Z1946 70) 110),Z2757⟩,⟨⟨(R u71 Z714 71),Z3801,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2841⟩,⟨⟨Z928,Z4052,Z928,Z928⟩,Z1601,(R u43 Z2388 43),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u70 Z1097 70),Z4132,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1769 u3 3),Z2625,Z3353⟩⟩,⟨⟨⟨(R u12 Z437 12),Z3656,(R u12 Z437 12),(R u12 Z437 12)⟩,(R Z1318 u122 122),(R u71 Z1988 71),Z2781⟩,⟨⟨(R u1 Z795 1),Z3833,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,Z2263,Z2875⟩,⟨⟨Z981,(R (R Z4070 u27 27) u91 91),Z981,Z981⟩,(R u1 Z1647 1),Z2444,(R u128 Z3246 128)⟩,⟨⟨(R u7 Z1130 7),Z4148,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1826,Z2676,Z3437⟩⟩,⟨⟨⟨Z590,Z3713,Z590,Z590⟩,Z1414,Z2023,Z2801⟩,⟨⟨Z849,Z3874,Z849,Z849⟩,Z1522,Z2313,Z2904⟩,⟨⟨Z1009,Z4087,Z1009,Z1009⟩,Z1698,(R u57 Z2497 57),(R u128 Z3302 128)⟩,⟨⟨Z1174,Z4164,Z1174,Z1174⟩,Z1852,Z2692,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3593,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1216,Z1905,Z2730⟩,⟨⟨(R u6 Z641 6),Z3775,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1456,(R u57 Z2081 57),Z2823⟩,⟨⟨(R Z892 u66 66),Z4040,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1575,(R u110 Z2374 110),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u6 Z1063 6),Z4110,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1742 u66 66),(R (R Z2589 u113 113) u122 122),Z3323⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3623,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1286,(R u110 (R u70 Z1951 70) 110),Z2761⟩,⟨⟨(R u71 Z732 71),Z3810,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,(R u110 Z2154 110),Z2846⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4057,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1613 u64 64),Z2396,(R u128 (R u110 Z3200 110) 128)⟩,⟨⟨(R u70 Z1103 70),Z4136,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1784,Z2630,Z3376⟩⟩,⟨⟨⟨Z457,Z3663,Z457,Z457⟩,Z1375,(R u71 Z1997 71),Z2785⟩,⟨⟨(R u1 Z806 1),Z3840,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1508,(R (R Z2274 u76 76) u107 107),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z986,(R (R Z4074 u27 27) u91 91),Z986,Z986⟩,(R u1 Z1656 1),(R (R Z2460 u44 44) u64 64),(R Z3263 u125 125)⟩,⟨⟨(R u71 Z1146 71),Z4152,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1830,Z2680,Z3445⟩⟩,⟨⟨⟨Z609,Z3719,Z609,Z609⟩,(R Z1423 u91 91),(R Z2034 u8 8),Z2805⟩,⟨⟨Z858,Z3878,Z858,Z858⟩,Z1529,(R Z2328 u125 125),(R u57 Z2928 57)⟩,⟨⟨(R Z1025 u5 5),Z4091,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1705,(R u57 Z2505 57),(R u128 Z3306 128)⟩,⟨(R Z1184 u8 8),Z1869,Z2696,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3606,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R (R Z1237 u9 9) u27 27),(R u6 Z1918 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3782,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1466,(R u121 Z2107 121),Z2833⟩,⟨⟨(R Z897 u66 66),Z4044,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1583 u91 91),(R u110 Z2379 110),(R u128 Z3095 128)⟩,⟨⟨(R u6 Z1074 6),Z4115,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u43 Z1748 43),Z2594,Z3331⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3641,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1295 u58 58),(R u7 Z1967 7),Z2766⟩,⟨⟨(R u12 Z752 12),Z3823,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1490,(R Z2167 u122 122),Z2853⟩,⟨⟨Z952,Z4061,Z952,Z952⟩,(R u128 Z1622 128),Z2412,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z1116 7),Z4140,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1798 u67 67) u107 107),Z2640,Z3384⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3670,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,(R u12 Z1389 12),(R u71 Z2003 71),Z2790⟩,⟨⟨(R u65 Z824 65),Z3860,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,(R (R Z2299 u46 46) u61 61),Z2892⟩,⟨⟨Z995,Z4078,Z995,Z995⟩,(R u65 Z1673 65),(R u128 (R u110 Z2473 110) 128),(R u128 Z3294 128)⟩,⟨⟨(R u71 Z1153 71),Z4156,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1837,Z2684,Z3491⟩⟩,⟨⟨⟨Z616,Z3735,Z616,Z616⟩,Z1428,Z2048,Z2809⟩,⟨⟨(R Z868 u2 2),Z3882,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1534,(R u110 Z2359 110),(R u121 Z2944 121)⟩,⟨⟨Z1035,Z4096,Z1035,Z1035⟩,(R Z1716 u2 2),Z2547,(R u128 Z3310 128)⟩,⟨Z1191,Z1879,Z2700,Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3613,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u121 Z1260 121),(R u70 Z1938 70),Z2753⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3787,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1477 u125 125),Z2126,Z2837⟩,⟨⟨Z911,(R (R Z4048 u27 27) u91 91),Z911,Z911⟩,Z1588,(R u43 Z2383 43),Z3158⟩,⟨⟨(R u70 Z1089 70),Z4119,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u43 Z1754 43),(R (R Z2616 u52 52) u59 59),Z3339⟩⟩,⟨⟨⟨(R Z417 u75 75),Z3651,(R Z417 u75 75),(R Z417 u75 75)⟩,Z1303,(R u7 Z1974 7),Z2771⟩,⟨⟨Z775,Z3828,Z775,Z775⟩,Z1494,(R u43 (R u11 Z2188 11) 43),Z2857⟩,⟨⟨(R Z976 u52 52),(R (R Z4065 u27 27) u91 91),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u128 Z1632 128),(R Z2430 u107 107),(R u128 Z3242 128)⟩,⟨⟨(R u7 Z1124 7),Z4144,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1820 u44 44) u52 52),(R Z2644 u113 113),Z3390⟩⟩,⟨⟨⟨(R u12 Z538 12),Z3707,(R u12 Z538 12),(R u12 Z538 12)⟩,Z1393,Z2013,Z2794⟩,⟨⟨(R u65 Z835 65),Z3864,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1517,(R u110 Z2306 110),(R u128 Z2899 128)⟩,⟨⟨Z1001,Z4083,Z1001,Z1001⟩,(R Z1687 u113 113),(R u128 Z2481 128),(R u128 Z3298 128)⟩,⟨⟨Z1163,Z4160,Z1163,Z1163⟩,Z1848,Z2688,Z3505⟩⟩,⟨⟨⟨Z625,Z3758,Z625,Z625⟩,Z1434,(R Z2061 u72 72),Z2813⟩,⟨⟨Z875,Z3886,Z875,Z875⟩,Z1549,(R u110 Z2363 110),(R u121 Z3036 121)⟩,⟨⟨Z1043,Z4100,Z1043,Z1043⟩,Z1724,(R (R Z2565 u52 52) u58 58),(R u128 Z3314 128)⟩,⟨Z1200,Z1886,Z2706,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1212 u72 72),(R Z1900 u69 69),(R Z2725 u61 61)⟩,⟨⟨Z633,Z3763,Z633,Z633⟩,(R Z1453 u61 61),(R u57 Z2072 57),Z2819⟩,⟨⟨Z884,Z4036,Z884,Z884⟩,Z1564,(R u110 Z2369 110),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z1056 u69 69),Z4107,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1733,Z2583,Z3319⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3618,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1274,(R u70 Z1947 70),Z2758⟩,⟨⟨(R u71 Z721 71),Z3803,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1482,(R u110 Z2148 110),Z2843⟩,⟨⟨Z931,Z4054,Z931,Z931⟩,(R Z1609 u64 64),Z2390,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u70 Z1099 70),Z4133,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1773,Z2626,Z3372⟩⟩,⟨⟨⟨Z440,Z3658,Z440,Z440⟩,(R Z1319 u122 122),(R u71 Z1991 71),Z2782⟩,⟨⟨(R u1 Z798 1),Z3835,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1502,Z2266,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z982,(R (R Z4071 u27 27) u91 91),Z982,Z982⟩,(R u1 Z1649 1),(R (R (R Z2456 u44 44) u46 46) u64 64),(R u128 Z3247 128)⟩,⟨⟨(R u71 Z1139 71),Z4149,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1827,Z2677,Z3439⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3715,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1416,Z2025,Z2802⟩,⟨⟨Z850,Z3875,Z850,Z850⟩,Z1523,Z2315,Z2908⟩,⟨⟨Z1013,Z4088,Z1013,Z1013⟩,Z1699,(R u57 Z2499 57),(R u128 Z3303 128)⟩,⟨⟨Z1176,Z4165,Z1176,Z1176⟩,Z1857,Z2693,Z3517⟩⟩⟩,⟨⟨⟨⟨Z141,Z3595,Z141,Z141⟩,(R u57 Z1223 57),(R u6 Z1909 6),Z2736⟩,⟨⟨(R u6 Z644 6),Z3776,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1457,(R u121 Z2096 121),Z2824⟩,⟨⟨(R Z894 u66 66),Z4041,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1576,(R u110 Z2376 110),(R u128 Z3083 128)⟩,⟨⟨(R u6 Z1069 6),Z4111,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1744 u66 66),(R (R Z2591 u113 113) u122 122),Z3325⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3632,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1291 u58 58),Z1958,Z2762⟩,⟨⟨(R Z735 u75 75),Z3811,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1486,(R u110 Z2156 110),Z2847⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4058,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1614,(R u43 Z2399 43),Z3211⟩,⟨⟨Z1105,Z4137,Z1105,Z1105⟩,(R (R Z1794 u67 67) u107 107),Z2637,Z3378⟩⟩,⟨⟨⟨Z466,Z3665,Z466,Z466⟩,Z1386,(R u71 Z1999 71),Z2786⟩,⟨⟨(R u1 Z808 1),Z3854,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1509,Z2276,(R u128 Z2887 128)⟩,⟨⟨Z990,(R (R Z4075 u27 27) u91 91),Z990,Z990⟩,(R u1 Z1659 1),(R (R (R Z2461 u44 44) u46 46) u64 64),(R u128 Z3291 128)⟩,⟨⟨(R u71 Z1148 71),Z4153,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1832,Z2681,Z3446⟩⟩,⟨⟨⟨Z610,Z3721,Z610,Z610⟩,(R (R Z1424 u76 76) u91 91),(R Z2035 u8 8),Z2806⟩,⟨⟨Z860,Z3879,Z860,Z860⟩,Z1530,(R u110 Z2356 110),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z1027 u5 5),Z4093,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1707,(R u57 Z2506 57),(R u128 Z3307 128)⟩,⟨(R Z1186 u8 8),(R Z1874 u5 5),Z2697,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3608,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R u121 Z1249 121),(R u6 Z1921 6),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3783,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1468,(R u121 Z2109 121),Z2834⟩,⟨⟨Z898,Z4045,Z898,Z898⟩,(R Z1585 u91 91),(R u110 Z2380 110),(R u128 Z3096 128)⟩,⟨⟨(R u6 Z1076 6),Z4116,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1749,Z2606,Z3333⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3642,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1297,(R u7 Z1968 7),Z2767⟩,⟨⟨Z755,Z3824,Z755,Z755⟩,Z1491,(R u43 Z2181 43),Z2854⟩,⟨⟨Z956,Z4062,Z956,Z956⟩,(R u128 Z1626 128),Z2422,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z1118 7),Z4141,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1799,(R Z2641 u113 113),Z3385⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),Z3689,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,Z1390,(R u71 Z2004 71),Z2791⟩,⟨⟨(R u65 Z826 65),Z3861,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,(R (R Z2301 u46 46) u61 61),(R u128 Z2893 128)⟩,⟨⟨Z998,Z4079,Z998,Z998⟩,(R u65 Z1675 65),(R u128 (R u110 Z2475 110) 128),(R u128 Z3295 128)⟩,⟨⟨(R u71 Z1155 71),Z4157,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1841,Z2685,Z3498⟩⟩,⟨⟨⟨Z618,Z3737,Z618,Z618⟩,Z1429,Z2049,Z2810⟩,⟨⟨(R Z870 u2 2),Z3883,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1536,(R u110 Z2360 110),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩,⟨⟨Z1037,Z4097,Z1037,Z1037⟩,(R Z1718 u2 2),Z2560,(R u128 Z3311 128)⟩,⟨Z1193,Z1880,Z2701,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3614,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1261 121),(R u110 (R u70 Z1940 70) 110),Z2754⟩,⟨⟨(R u70 Z676 70),Z3789,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2838⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4049,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1590,Z2384,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z1091 70),Z4120,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u43 Z1757 43),(R (R Z2618 u52 52) u59 59),Z3341⟩⟩,⟨⟨⟨Z421,Z3652,Z421,Z421⟩,Z1309,(R u7 Z1976 7),Z2776⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z3829,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1496,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2858⟩,⟨⟨(R Z977 u52 52),(R (R Z4066 u27 27) u91 91),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1634,(R Z2431 u107 107),(R u128 Z3243 128)⟩,⟨⟨(R u7 Z1126 7),Z4145,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1823 u44 44) u52 52),(R Z2646 u113 113),Z3415⟩⟩,⟨⟨⟨(R u12 Z539 12),Z3708,(R u12 Z539 12),(R u12 Z539 12)⟩,(R u12 Z1394 12),Z2016,Z2796⟩,⟨⟨(R Z840 u113 113),Z3866,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1518,(R u110 Z2307 110),(R u128 Z2900 128)⟩,⟨⟨Z1002,Z4084,Z1002,Z1002⟩,Z1693,(R u57 Z2490 57),(R u128 Z3299 128)⟩,⟨⟨Z1168,Z4161,Z1168,Z1168⟩,Z1849,Z2689,Z3509⟩⟩,⟨⟨⟨(R Z627 u69 69),Z3759,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1439,(R Z2063 u72 72),Z2814⟩,⟨⟨Z876,Z4032,Z876,Z876⟩,(R (R Z1555 u15 15) u27 27),(R u110 Z2365 110),(R (R Z3050 u91 91) u107 107)⟩,⟨⟨Z1045,Z4101,Z1045,Z1045⟩,Z1725,(R Z2566 u58 58),(R u128 Z3315 128)⟩,⟨Z1202,Z1889,(R Z2721 u61 61),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1213 u72 72),(R Z1901 u69 69),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z635 6),Z3764,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1454 u61 61),(R u57 (R u43 Z2076 43) 57),Z2820⟩,⟨⟨Z886,Z4037,Z886,Z886⟩,Z1569,(R u110 Z2371 110),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z1057,Z4108,Z1057,Z1057⟩,Z1736,Z2586,Z3320⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z3619,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,Z1275,(R u110 (R u70 Z1949 70) 110),Z2759⟩,⟨⟨(R u71 Z726 71),Z3805,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1483,(R u110 Z2150 110),Z2844⟩,⟨⟨Z937,Z4055,Z937,Z937⟩,(R Z1610 u64 64),(R u43 Z2393 43),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u70 Z1100 70),Z4134,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,Z2627,Z3373⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u9 9),Z3660,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,(R Z1320 u122 122),(R u71 Z1993 71),Z2783⟩,⟨⟨(R u1 Z802 1),Z3837,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1505,(R (R Z2271 u76 76) u107 107),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z983,(R (R Z4072 u27 27) u91 91),Z983,Z983⟩,(R u1 Z1650 1),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3255⟩,⟨⟨(R u71 Z1142 71),Z4150,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1828,Z2678,Z3441⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3716,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1419,Z2028,Z2803⟩,⟨⟨Z854,Z3876,Z854,Z854⟩,Z1525,Z2317,(R u57 Z2926 57)⟩,⟨⟨Z1019,Z4089,Z1019,Z1019⟩,Z1701,(R u57 Z2502 57),(R u128 Z3304 128)⟩,⟨⟨Z1178,Z4166,Z1178,Z1178⟩,Z1860,Z2694,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z3596,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u57 Z1225 57),(R u6 Z1912 6),Z2742⟩,⟨⟨(R u6 Z647 6),Z3778,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1460,(R u121 Z2098 121),Z2829⟩,⟨⟨(R Z895 u66 66),Z4042,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1581 u91 91),(R u110 Z2377 110),(R u128 Z3085 128)⟩,⟨⟨(R u6 Z1071 6),Z4112,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1745 u66 66),(R (R Z2592 u113 113) u122 122),Z3327⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3633,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1292 u58 58),(R u7 Z1962 7),Z2764⟩,⟨⟨Z739,Z3817,Z739,Z739⟩,Z1487,Z2158,Z2849⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4059,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u128 Z1617 128),Z2410,Z3231⟩,⟨⟨Z1110,Z4138,Z1110,Z1110⟩,(R (R Z1796 u67 67) u107 107),Z2638,Z3380⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3666,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,(R u12 Z1387 12),(R u71 Z2000 71),Z2787⟩,⟨⟨(R u1 Z809 1),Z3858,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1510,Z2289,Z2888⟩,⟨⟨Z991,(R (R Z4076 u27 27) u91 91),Z991,Z991⟩,Z1661,(R u128 (R u110 Z2464 110) 128),(R u128 Z3292 128)⟩,⟨⟨(R u71 Z1150 71),Z4154,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1833,Z2682,Z3488⟩⟩,⟨⟨⟨Z612,Z3722,Z612,Z612⟩,(R (R Z1425 u76 76) u91 91),Z2043,Z2807⟩,⟨⟨Z863,Z3880,Z863,Z863⟩,Z1531,(R u110 Z2357 110),(R u121 Z2937 121)⟩,⟨⟨Z1032,Z4094,Z1032,Z1032⟩,Z1710,Z2511,(R u128 Z3308 128)⟩,⟨(R Z1187 u8 8),(R Z1875 u5 5),Z2698,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3610,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u121 Z1251 121),(R u6 Z1924 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3784,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1471,(R Z2112 u107 107),Z2835⟩,⟨⟨Z902,Z4046,Z902,Z902⟩,(R Z1586 u91 91),(R u110 Z2381 110),(R u128 Z3097 128)⟩,⟨⟨(R u6 Z1077 6),Z4117,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u43 Z1751 43),Z2613,Z3335⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3644,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1298,(R u7 Z1971 7),Z2768⟩,⟨⟨(R u12 Z758 12),Z3826,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1492,(R u43 (R u11 Z2183 11) 43),Z2855⟩,⟨⟨(R Z973 u52 52),(R (R Z4063 u27 27) u91 91),(R Z973 u52 52),(R Z973 u52 52)⟩,(R u128 Z1628 128),Z2424,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z1120 7),Z4142,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1800,(R Z2642 u113 113),Z3386⟩⟩,⟨⟨⟨(R u12 (R u11 Z529 11) 12),Z3690,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R u12 Z1391 12),Z2005,Z2792⟩,⟨⟨(R u65 Z830 65),Z3862,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,(R u110 Z2303 110),(R u128 Z2894 128)⟩,⟨⟨Z999,Z4081,Z999,Z999⟩,(R u65 Z1679 65),(R u110 Z2476 110),(R u128 Z3296 128)⟩,⟨⟨(R u71 Z1156 71),Z4158,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1846,Z2686,Z3500⟩⟩,⟨⟨⟨Z619,Z3739,Z619,Z619⟩,Z1430,Z2054,Z2811⟩,⟨⟨Z872,Z3884,Z872,Z872⟩,Z1538,(R u110 Z2361 110),(R u121 Z3026 121)⟩,⟨⟨Z1039,Z4098,Z1039,Z1039⟩,Z1721,(R (R Z2562 u52 52) u58 58),(R u128 Z3312 128)⟩,⟨Z1194,Z1881,Z2703,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3615,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1263 u91 91),(R u70 Z1941 70),Z2755⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3791,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R Z1479 u125 125),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2839⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4050,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1593,Z2385,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z1093 70),Z4121,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u43 Z1760 43),(R (R Z2619 u52 52) u59 59),Z3351⟩⟩,⟨⟨⟨(R u12 Z433 12),Z3653,(R u12 Z433 12),(R u12 Z433 12)⟩,Z1312,(R u7 Z1977 7),Z2777⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z3830,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1497,Z2260,Z2859⟩,⟨⟨Z978,(R (R Z4068 u27 27) u91 91),Z978,Z978⟩,Z1640,(R Z2433 u107 107),(R u128 Z3244 128)⟩,⟨⟨(R u7 Z1127 7),Z4146,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1824 u44 44) u52 52),Z2674,Z3417⟩⟩,⟨⟨⟨(R (R u12 Z553 12) u44 44),Z3710,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,(R u12 Z1395 12),Z2019,Z2797⟩,⟨⟨Z845,Z3868,Z845,Z845⟩,Z1519,(R u110 Z2309 110),(R u128 Z2902 128)⟩,⟨⟨Z1003,Z4085,Z1003,Z1003⟩,Z1695,(R u57 Z2493 57),(R u128 Z3300 128)⟩,⟨⟨Z1170,Z4162,Z1170,Z1170⟩,Z1850,Z2690,Z3510⟩⟩,⟨⟨⟨(R Z628 u69 69),Z3760,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1440,Z2064,Z2815⟩,⟨⟨Z878,(R (R Z4033 u27 27) u91 91),Z878,Z878⟩,(R (R Z1560 u15 15) u27 27),(R u110 Z2366 110),Z3052⟩,⟨⟨Z1048,Z4102,Z1048,Z1048⟩,Z1727,(R (R Z2567 u52 52) u58 58),(R u128 Z3316 128)⟩,⟨Z1204,Z1890,(R Z2722 u61 61),Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
