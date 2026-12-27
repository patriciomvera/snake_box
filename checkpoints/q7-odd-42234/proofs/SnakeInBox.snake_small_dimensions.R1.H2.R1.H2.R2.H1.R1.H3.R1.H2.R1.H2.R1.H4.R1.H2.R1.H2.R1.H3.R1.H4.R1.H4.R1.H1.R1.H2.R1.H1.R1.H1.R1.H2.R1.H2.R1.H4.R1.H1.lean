import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2444370 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16712016057) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 119858042454056) (lf 6644129827) (lf 6644129827)) (lf 16980091053) (lf 423388948615217178)) (node (node (lf 647175) (lf 3277079) (lf 647175) (lf 647175)) (node (lf 6789194545579406164104) (lf 139652607492186) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 112713432342723) (lf 123710025162911)) (node (node (lf 47830836371475) (lf 3309933) (lf 47830836371475) (lf 47830836371475)) (lf 12819226791) (lf 12175256455500821782594) (lf 130857454854342)) (node (node (lf 2214830107) (lf 14630838362) (lf 2214830107) (lf 2214830107)) (lf 66524279136297) (lf 123709085573321) (lf 139104127639725))) (node (node (node (lf 873787397950718084) (lf 70927023726655) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 128654940913716) (lf 99517413499043) (lf 99517413499043)) (lf 17114325179) (lf 53332555816989)) (node (node (lf 139273) (lf 3195179) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 136355146301546) (lf 102815948431523) (lf 102815948431523)) (lf 56630687948871) (lf 1843297)) (node (node (lf 6715326495144419672198) (lf 10200743941) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959857203) (lf 1679437) (lf 15638257865)) (node (node (lf 14832378013) (lf 10201735192) (lf 14832378013) (lf 14832378013)) (lf 136901614297241) (lf 6107586579) (lf 13503584176538181550126))) (node (node (node (lf 1237127) (lf 70927023808609) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 117660227125306) (lf 56628540153895) (lf 56628540153895)) (lf 12819308721) (lf 123709890977949)) (node (node (lf 3422773267) (lf 3244351) (lf 3422773267) (lf 3422773267)) (lf 4094042157) (lf 1646665) (lf 8302034753247350751392)) (node (node (lf 101715631349911) (lf 15033171973) (lf 101715631349911) (lf 101715631349911)) (lf 270246767524986900) (lf 14832738501) (lf 61030211084363)) (node (node (lf 10805829783) (lf 15033573472) (lf 10805829783) (lf 10805829783)) (lf 270248416591036442) (lf 51682885550102) (lf 140203773452463))) (node (node (node (lf 9887797121271134814212) (lf 3244301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6715398561535624495238) (lf 138551887888456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5570601027) (lf 69825498701855)) (node (node (lf 83417800140907063963435012) (lf 3342667) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719403) (lf 128106595147913) (lf 15906676901)) (node (node (lf 10404224882845128286226) (lf 1105937) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 279253966913945622) (lf 14966989007) (lf 130857723322538)) (node (node (lf 123705863954589) (lf 102264782405656) (lf 123705863954589) (lf 123705863954589)) (lf 68723570810925) (lf 119311441666201) (lf 130857454665904)))) (node (node (node (node (lf 548883) (lf 70926889492573) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 128654135607336) (lf 11476983971) (lf 11476983971)) (lf 34638576148527) (lf 122610379350171)) (node (node (lf 9961593105864873607174) (lf 3277083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 136354475212896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 918844288368394372) (lf 140202699612375)) (node (node (lf 84023517438318590189256710) (lf 3309935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1450033) (lf 129206509478091) (lf 1071984270166769830)) (node (node (lf 2214830101) (lf 1867911) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 14027432137) (lf 16980484301))) (node (node (node (lf 303109) (lf 70377267904574) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 102266795671606) (lf 125906229469349) (lf 125906229469349)) (lf 17114325167) (lf 68725718605901)) (node (node (lf 1187977) (lf 3178801) (lf 1187977) (lf 1187977)) (node (lf 129204361715875) (lf 139654620758136) (lf 129204361715875) (lf 129204361715875)) (lf 118210990497987) (lf 576514084792041504)) (node (node (lf 1253401) (lf 12080021509) (lf 1253401) (lf 1253401)) (lf 3691405347) (lf 6241787981) (lf 128108608430249)) (node (node (lf 1302559) (lf 12080783412) (lf 1302559) (lf 1302559)) (lf 12416524441) (lf 6174687300) (lf 16040943791))) (node (node (node (lf 40134926082057) (lf 3195139) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 126456320278586) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12685090977) (lf 139103322218653)) (node (node (lf 10403094675) (lf 3178821) (lf 10403094675) (lf 10403094675)) (lf 11879686315) (lf 44535120453641) (lf 1013430876934635680)) (node (node (lf 119307280490633) (lf 15435874309) (lf 119307280490633) (lf 119307280490633)) (lf 12416622757) (lf 1695823) (lf 59930564976683)) (node (node (lf 12819095707) (lf 15436226662) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 119311441649815) (lf 16040960177))) (node (node (node (lf 1286277) (lf 3162383) (lf 1286277) (lf 1286277)) (node (lf 8486322024707295297670) (lf 15302574166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6644359235) (lf 69825364451407)) (node (node (lf 99516339658901) (lf 3342673) (lf 99516339658901) (lf 99516339658901)) (lf 4228243499) (lf 128107668906181) (lf 1892455)) (node (node (lf 102815008792731) (lf 11275395112) (lf 102815008792731) (lf 102815008792731)) (lf 101717107859607) (lf 16040714443) (lf 1941613)) (node (node (lf 10805813401) (lf 123155503644696) (lf 10805813401) (lf 10805813401)) (lf 11658900734476825231388) (lf 136904298930329) (lf 679987)))) (node (node (node (node (lf 1335429) (lf 70377133670460) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 100067638165556) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 999920078253801626)) (node (node (lf 1302663) (lf 3277089) (lf 1302663) (lf 1302663)) (node (lf 58827026554915) (lf 15705342058) (lf 58827026554915) (lf 58827026554915)) (lf 1026932878649892996) (lf 140202699579599)) (node (node (lf 118207768879251) (lf 57349) (lf 118207768879251) (lf 118207768879251)) (lf 11879702697) (lf 120410416439491) (lf 66527500754985)) (node (node (lf 6241361941) (lf 15704580202) (lf 6241361941) (lf 6241361941)) (lf 12416639157) (lf 712787) (lf 69826438324327))) (node (node (node (lf 1351813) (lf 17114710238) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 123157516910646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866551) (lf 6510321693)) (node (node (lf 1204243) (lf 3178809) (lf 1204243) (lf 1204243)) (lf 1053937981860438178) (lf 127008023060679) (lf 123710025179345)) (node (node (lf 252215324504653832) (lf 12482723845) (lf 252215324504653832) (lf 252215324504653832)) (lf 92484965266054652776169490) (lf 7315628109) (lf 128108474212521)) (node (node (lf 6375612447) (lf 12483436602) (lf 6375612447) (lf 6375612447)) (lf 9150418326558640242840) (lf 6174572564) (lf 17114718415))) (node (node (node (lf 6198790635083801870468) (lf 3293443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 139650460008506) (lf 127004935774371) (lf 127004935774371)) (lf 104466222612656) (lf 53332690034775)) (node (node (lf 29138736029715) (lf 3162439) (lf 29138736029715) (lf 29138736029715)) (lf 11879686309) (lf 468418346611146760) (lf 7181459523)) (node (node (lf 7969822186296669536392) (lf 16643981317) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163456660) (lf 6375989323) (lf 495455339820105802)) (node (node (lf 14966841503) (lf 16644186232) (lf 14966841503) (lf 14966841503)) (lf 103366643761306) (lf 122060287959190) (lf 15906709713))) (node (node (node (lf 1679517) (lf 3293455) (lf 1679517) (lf 1679517)) (node (lf 2066251531580122365960) (lf 138552827412566) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 13624713411) (lf 105784551419033653416149022)) (node (node (lf 1237015) (lf 3293535) (lf 1237015) (lf 1237015)) (lf 7449600047) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 120409073885339) (lf 12214919222) (lf 120409073885339) (lf 120409073885339)) (lf 101167352037526) (lf 8781650092566125297862) (lf 1639378441399271468)) (node (node (lf 8264866511433774596240) (lf 136349643374616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 16980091067) (lf 1117015867454570648) (lf 2039989)))) (node (node (node (node (lf 1597575) (lf 16980484285) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 119858847760436) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 11732696719070832476190) (lf 1810525)) (node (node (lf 1695903) (lf 3309861) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 128658296356966) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47834058006599) (lf 9371954918371161194654)) (node (node (lf 100615985488019) (lf 139269) (lf 100615985488019) (lf 100615985488019)) (lf 11879686313) (lf 981897982156300482) (lf 15638257893)) (node (node (lf 12684861595) (lf 16912539772) (lf 12684861595) (lf 12684861595)) (lf 12416639129) (lf 6107619411) (lf 69826438324271))) (node (node (node (lf 188423) (lf 140203706269886) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 136351656640566) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833759) (lf 8389369885)) (node (node (lf 5570207763) (lf 3178813) (lf 5570207763) (lf 5570207763)) (lf 3020251173) (lf 127008023109831) (lf 123709890961569)) (node (node (lf 84122774184073) (lf 14362001413) (lf 84122774184073) (lf 84122774184073)) (lf 33538661834773) (lf 15906480331) (lf 136904835670185)) (node (node (lf 4228112407) (lf 14362484822) (lf 4228112407) (lf 4228112407)) (lf 34638710399003) (lf 52232641372183) (lf 131407411994799))) (node (node (node (lf 368657) (lf 3211529) (lf 368657) (lf 368657)) (node (lf 100617059360931) (lf 15302459464) (lf 100617059360931) (lf 100617059360931)) (lf 103366442483872) (lf 53332690001999)) (node (node (lf 29139004497941) (lf 3162443) (lf 29139004497941) (lf 29139004497941)) (lf 15906218149) (lf 119311039013063) (lf 15638241477)) (node (node (lf 32437539397651) (lf 17046683653) (lf 32437539397651) (lf 32437539397651)) (lf 34638307680279) (lf 7449862223) (lf 495454789460115498)) (node (node (lf 53328528777241) (lf 17046839422) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 123709622509769) (lf 130857723298000))) (node (node (node (lf 385041) (lf 3277077) (lf 385041) (lf 385041)) (node (lf 3837174995301750308872) (lf 126458467762266) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 4899512387) (lf 140202833862875)) (node (node (lf 30238650343447) (lf 3309923) (lf 30238650343447) (lf 30238650343447)) (lf 16040468655) (lf 1663051) (lf 495453140528185382)) (node (node (lf 120409073868947) (lf 13422878792) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813353) (lf 12396576851988690042896) (lf 15906726061)) (node (node (lf 6644080675) (lf 100066832859176) (lf 6644080675) (lf 6644080675)) (lf 139100906021021) (lf 52233044189211) (lf 138555109966004))))) (node (node (node (node (node (lf 286727) (lf 16711884985) (lf 286727) (lf 286727)) (node (lf 3615787041520735256611) (lf 123156577386536) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 16980091037) (lf 414381199000682522)) (node (node (lf 385055) (lf 3162395) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 15302656096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907571876035) (lf 140202833862863)) (node (node (lf 47832446984211) (lf 3342701) (lf 47832446984211) (lf 47832446984211)) (lf 16040452263) (lf 12175328513094859710530) (lf 130857454854310)) (node (node (lf 1946378261) (lf 15033171975) (lf 1946378261) (lf 1946378261)) (lf 66524279136281) (lf 14027448521) (lf 16980484325))) (node (node (node (lf 1089541) (lf 70927023595583) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 136351522422836) (lf 125906229436579) (lf 125906229436579)) (lf 12819292335) (lf 6241869901)) (node (node (lf 270353) (lf 3244331) (lf 270353) (lf 270353)) (node (lf 129204227498147) (lf 138554169589866) (lf 129204227498147) (lf 129204227498147)) (lf 98530627489893313900199942) (lf 576514084926357584)) (node (node (lf 7895918115861830975622) (lf 10201636888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557187619) (lf 5167996997) (lf 15638257833)) (node (node (lf 12684861589) (lf 11274616849) (lf 12684861589) (lf 12684861589)) (lf 12416622761) (lf 6241804357) (lf 16040943847))) (node (node (node (lf 1368199) (lf 70926889590881) (lf 1368199) (lf 1368199)) (node (lf 30239724199971) (lf 119859250413626) (lf 30239724199971) (lf 30239724199971)) (lf 12819308705) (lf 139103053766861)) (node (node (lf 5570256915) (lf 3277119) (lf 5570256915) (lf 5570256915)) (lf 4094009381) (lf 44535120453701) (lf 1013431976714764448)) (node (node (lf 119307817394327) (lf 15033475168) (lf 119307817394327) (lf 119307817394327)) (lf 252230719546621972) (lf 15906480325) (lf 61030211084331)) (node (node (lf 12819112095) (lf 1867793) (lf 12819112095) (lf 12819112095)) (lf 279255615845777434) (lf 423386199232135190) (lf 9372022478413690945710))) (node (node (node (lf 1286289) (lf 3260685) (lf 1286289) (lf 1286289)) (node (lf 8486285992611741450374) (lf 139651399532616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6644342851) (lf 52232909938767)) (node (node (lf 86321931657363) (lf 3178833) (lf 86321931657363) (lf 86321931657363)) (lf 4228259887) (lf 119311039013061) (lf 130307497435301)) (node (node (lf 10404368998033204142098) (lf 10200743943) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 252231819058266134) (lf 16040730831) (lf 1071986469458493610)) (node (node (lf 10805829785) (lf 109961363914776) (lf 10805829785) (lf 10805829785)) (lf 68723570810909) (lf 136903762043033) (lf 129757943038128)))) (node (node (node (node (lf 548899) (lf 70926889492541) (lf 548899) (lf 548899)) (node (lf 93469629776035) (lf 136350717116456) (lf 93469629776035) (lf 93469629776035)) (lf 34638576148511) (lf 121510733373595)) (node (node (lf 1302673) (lf 3178785) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 138553498501216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412634141899923931268) (lf 122610245099679)) (node (node (lf 84023517546408279781031942) (lf 3252619) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1369121227842879504) (lf 120410282221763) (lf 130857387475110)) (node (node (lf 4093911069) (lf 15435874311) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 15101206733) (lf 16980484269))) (node (node (node (lf 565253) (lf 70377267773502) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 109963377180726) (lf 125906229502117) (lf 125906229502117)) (lf 17114325151) (lf 68725718605853)) (node (node (lf 1319057) (lf 3211569) (lf 1319057) (lf 1319057)) (node (lf 129205167055019) (lf 139654889193596) (lf 129205167055019) (lf 129205167055019)) (lf 127007083520195) (lf 123710025212121)) (node (node (lf 18143619768341) (lf 12080685108) (lf 18143619768341) (lf 18143619768341)) (lf 3691405331) (lf 7315529805) (lf 16712016101)) (node (node (lf 2214846491) (lf 12214255633) (lf 2214846491) (lf 2214846491)) (lf 16711622825) (lf 6174687252) (lf 17114718439))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 128655343566906) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12685025441) (lf 1135028616763637916)) (node (node (lf 10403111059) (lf 3195205) (lf 10403111059) (lf 10403111059)) (lf 11611234469) (lf 468418346611163204) (lf 7181492323)) (node (node (lf 6789122479188201341064) (lf 15436128358) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 5436465223) (lf 61030076801099)) (node (node (lf 14966579355) (lf 15704342545) (lf 14966579355) (lf 14966579355)) (lf 104466222637226) (lf 122609976533143) (lf 16040927441))) (node (node (node (lf 1417349) (lf 3211535) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 126458199326806) (lf 1384489) (lf 1384489)) (lf 5570650179) (lf 69825364451359)) (node (node (lf 702645114753925252) (lf 3342685) (lf 702645114753925252) (lf 702645114753925252)) (lf 7449468971) (lf 128107668971721) (lf 57731273482279)) (node (node (lf 120407194837147) (lf 12080021511) (lf 120407194837147) (lf 120407194837147)) (lf 105015642742935) (lf 14966972615) (lf 68726792478797)) (node (node (lf 123705863938201) (lf 15302066200) (lf 123705863938201) (lf 123705863938201)) (lf 12685107381) (lf 136903761928345) (lf 6577340466)))) (node (node (node (node (lf 1597573) (lf 70377133539388) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 102266661453876) (lf 29140078338083) (lf 29140078338083)) (lf 69823216672815) (lf 122060556427418)) (node (node (lf 1433735) (lf 3293473) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 16644866168) (lf 58827831894059) (lf 58827831894059)) (lf 1630279) (lf 140202699579551)) (node (node (lf 100615985504407) (lf 1105925) (lf 100615985504407) (lf 100615985504407)) (lf 11879702697) (lf 129206509461699) (lf 57731273269289)) (node (node (lf 6241624093) (lf 16643981319) (lf 6241624093) (lf 6241624093)) (lf 101717107974313) (lf 745555) (lf 61030076833871))) (node (node (node (lf 1613957) (lf 17114710206) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 15302311990) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866543) (lf 68725987057741)) (node (node (lf 1543675923) (lf 3227961) (lf 1543675923) (lf 1543675923)) (lf 1053944579064430763) (lf 118211393151171) (lf 123710025179297)) (node (node (lf 252219172996694024) (lf 12483338298) (lf 252219172996694024) (lf 252219172996694024)) (lf 1482805) (lf 14027432139) (lf 16712016073)) (node (node (lf 2080595991) (lf 13422362641) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 1761367) (lf 17114718383))) (node (node (node (lf 7379382255801213173892) (lf 3326211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 117661166649416) (lf 100617059377319) (lf 100617059377319)) (lf 104466222612640) (lf 53332690034767)) (node (node (lf 1677893651) (lf 3211591) (lf 1677893651) (lf 1677893651)) (lf 12685025453) (lf 114912455614661) (lf 7181459491)) (node (node (lf 7969822190145161576584) (lf 16644087928) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1499191) (lf 7449731147) (lf 495455339820105770)) (node (node (lf 8191210140627843104918) (lf 16912449553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466155389082) (lf 118761685827734) (lf 15906709681))) (node (node (node (lf 1679533) (lf 3326223) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750325284) (lf 139652339056726) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 13624729795) (lf 105785658228184424664121374)) (node (node (lf 17044108140563) (lf 3318163) (lf 17044108140563) (lf 17044108140563)) (lf 11879702699) (lf 8560262138234951729288) (lf 495453140528414790)) (node (node (lf 102815008776339) (lf 12482723847) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552431766) (lf 1712209) (lf 15906726117)) (node (node (lf 1335331) (lf 138548666662936) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 1117012018962432152) (lf 2072805)))) (node (node (node (node (lf 1335443) (lf 139104060407996) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 123157382692916) (lf 95119098552483) (lf 95119098552483)) (lf 12819325111) (lf 6510321755)) (node (node (lf 1695919) (lf 3227943) (lf 1695919) (lf 1695919)) (node (lf 10994736881380318609451) (lf 136354877866086) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 56630151028807) (lf 9371954918371161129118)) (node (node (lf 118208171532435) (lf 1187845) (lf 118208171532435) (lf 118208171532435)) (lf 1450157) (lf 1053955576194228418) (lf 128108608659657)) (node (node (lf 14832345243) (lf 17046683655) (lf 14832345243) (lf 14832345243)) (lf 16711622839) (lf 5839151171) (lf 69826438291535))) (node (node (node (lf 319495) (lf 140203706269886) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 138550679928886) (lf 56627600613411) (lf 56627600613411)) (lf 9371806279240076607646) (lf 105181121531399715726917660)) (node (node (lf 1812127763) (lf 3277117) (lf 1812127763) (lf 1812127763)) (lf 4094009387) (lf 7896134315035445444742) (lf 123709890896033)) (node (node (lf 101715094462613) (lf 14362386518) (lf 101715094462613) (lf 101715094462613)) (lf 33538930286613) (lf 14027432133) (lf 9150634525732254580904)) (node (node (lf 6375596055) (lf 14630469649) (lf 6375596055) (lf 6375596055)) (lf 33539064487963) (lf 51682885648454) (lf 140203773485263))) (node (node (node (lf 630801) (lf 3227913) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 126457259802696) (lf 127005338427555) (lf 127005338427555)) (lf 1597507) (lf 69825498701911)) (node (node (lf 1946361877) (lf 3195211) (lf 1946361877) (lf 1946361877)) (lf 15906349229) (lf 128107132035271) (lf 15638241445)) (node (node (lf 50031738724379) (lf 17046741118) (lf 50031738724379) (lf 50031738724379)) (lf 30239992635415) (lf 4058707078566841499718) (lf 130307900137643)) (node (node (lf 10625473221738958618640) (lf 92369177608216) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860085) (lf 136904298930391) (lf 130857723297968))) (node (node (node (lf 647185) (lf 3162391) (lf 647185) (lf 647185)) (node (lf 97318121824421) (lf 128657491050586) (lf 97318121824421) (lf 97318121824421)) (lf 5167947843) (lf 123710025195679)) (node (node (lf 47830836387863) (lf 3260777) (lf 47830836387863) (lf 47830836387863)) (lf 11745452199) (lf 58829979623499) (lf 495452590436827174)) (node (node (lf 837756402579759250) (lf 14362001415) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813337) (lf 12396644407632502292496) (lf 130307900350669)) (node (node (lf 2886000675) (lf 102265856147496) (lf 2886000675) (lf 2886000675)) (lf 12685058221) (lf 51133398278171) (lf 2039929))))) (node (node (node (node (node (lf 548871) (lf 136904768684216) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 15302197288) (lf 11208532131) (lf 11208532131)) (lf 9298010295745849426076) (lf 423388398255423514)) (node (node (lf 647199) (lf 3195163) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 126458870415456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 140202833862815)) (node (node (lf 47832447049751) (lf 3162479) (lf 47832447049751) (lf 47832447049751)) (lf 16040583343) (lf 113813212455107) (lf 1071984270166769830)) (node (node (lf 4093878299) (lf 15033491552) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 15101206735) (lf 15906676941))) (node (node (node (lf 73733) (lf 69826438225983) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 138550545711156) (lf 99517413531813) (lf 99517413531813)) (lf 12819292319) (lf 8389369947)) (node (node (lf 401425) (lf 3260715) (lf 401425) (lf 401425)) (node (lf 129205167038635) (lf 139653681234026) (lf 129205167038635) (lf 129205167038635)) (lf 98531217785703672605851654) (lf 576514084926357536)) (node (node (lf 7896026205551489900678) (lf 11274616837) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3557187603) (lf 7315497035) (lf 136904835915977)) (node (node (lf 14832345237) (lf 11275477032) (lf 14832345237) (lf 14832345237)) (lf 12416622745) (lf 6241804309) (lf 17114718443))) (node (node (node (lf 1630343) (lf 3162371) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 123157785346106) (lf 56628540137507) (lf 56628540137507)) (lf 12819243169) (lf 139103053766813)) (node (node (lf 3025491222364862709779) (lf 3309887) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7315234853) (lf 40136939708425) (lf 1013431976714698912)) (node (node (lf 119309428007063) (lf 1867781) (lf 119309428007063) (lf 119309428007063)) (lf 270245118056103956) (lf 15906611405) (lf 59930565173323)) (node (node (lf 14966595743) (lf 1867921) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 122610110881991) (lf 16040960233))) (node (node (node (lf 1417361) (lf 3293453) (lf 1417361) (lf 1417361)) (node (lf 8486322021408760414342) (lf 119861129461846) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5033746499) (lf 69825364451415)) (node (node (lf 99516071190675) (lf 3211601) (lf 99516071190675) (lf 99516071190675)) (lf 7449485359) (lf 128107132035269) (lf 15369543845)) (node (node (lf 10404369013426501156891) (lf 10201653272) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 279253966913847318) (lf 13893198023) (lf 129758144315562)) (node (node (lf 123705863954585) (lf 117657945423896) (lf 123705863954585) (lf 123705863954585)) (lf 11658617006051033448476) (lf 136904298930377) (lf 811091)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792364093) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 138549740404776) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 122610245001371)) (node (node (lf 1433745) (lf 3211553) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 139653010145376) (lf 1400875) (lf 1400875)) (lf 1026930679425286276) (lf 140202699612367)) (node (node (lf 87421443301523) (lf 3187075) (lf 87421443301523) (lf 87421443301523)) (lf 11879702701) (lf 129206375243971) (lf 1908841)) (node (node (lf 6241394717) (lf 15436144742) (lf 6241394717) (lf 6241394717)) (lf 11511025036863824265240) (lf 15101206729) (lf 9298226494919463764140))) (node (node (node (lf 1122437) (lf 69826371108926) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 117659958689846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911309487) (lf 6510321741)) (node (node (lf 1450129) (lf 3309873) (lf 1450129) (lf 1450129)) (lf 129205167022243) (lf 118211393167559) (lf 123710025212113)) (node (node (lf 18143619751945) (lf 12214255621) (lf 18143619751945) (lf 18143619751945)) (lf 3959840803) (lf 6241755205) (lf 15638241481)) (node (node (lf 2214846487) (lf 12215001142) (lf 2214846487) (lf 2214846487)) (lf 16711622809) (lf 5503483924) (lf 16040911055))) (node (node (node (lf 79791760605864921497911300) (lf 3227907) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 136351925076026) (lf 96218610196643) (lf 96218610196643)) (lf 12416589985) (lf 1135030266232406172)) (node (node (lf 84672462880915) (lf 3227973) (lf 84672462880915) (lf 84672462880915)) (lf 12684992683) (lf 468414498119122952) (lf 6913024067)) (node (node (lf 7969714099905612644488) (lf 15704342533) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685058197) (lf 6376005711) (lf 61030076801067)) (node (node (lf 12819095703) (lf 15704662122) (lf 12819095703) (lf 12819095703)) (lf 104466222637210) (lf 122060287959238) (lf 16040927409))) (node (node (node (lf 1679493) (lf 3244303) (lf 1679493) (lf 1679493)) (node (lf 22542605918217) (lf 128657222615126) (lf 22542605918217) (lf 22542605918217)) (lf 3615931174303144902723) (lf 69825364418639)) (node (node (lf 810733704834072708) (lf 3244383) (lf 810733704834072708) (lf 810733704834072708)) (lf 4228243495) (lf 8560262142083443769540) (lf 61029942616103)) (node (node (lf 102814874558611) (lf 12080701492) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168998) (lf 16040714439) (lf 68726792478765)) (node (node (lf 15100813469) (lf 126454038577176) (lf 15100813469) (lf 15100813469)) (lf 12685107373) (lf 1117015867454570696) (lf 2072825)))) (node (node (node (node (lf 1204359) (lf 68726725247036) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 109963242962996) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672799) (lf 120960977551514)) (node (node (lf 1695879) (lf 3178789) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 16913301628) (lf 58827831861283) (lf 58827831861283)) (lf 47833655337027) (lf 9371954918371161194702)) (node (node (lf 118208171548823) (lf 1089543) (lf 118208171548823) (lf 118208171548823)) (lf 1450159) (lf 129207314800843) (lf 66527500509225)) (node (node (lf 10805813403) (lf 16644104312) (lf 10805813403) (lf 10805813403)) (lf 101717107974297) (lf 680003) (lf 61030076833839))) (node (node (node (lf 1105927) (lf 17114579134) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 126456051843126) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866527) (lf 68725987057693)) (node (node (lf 1812111379) (lf 3277113) (lf 1812111379) (lf 1812111379)) (lf 1053944579064422562) (lf 127007486173379) (lf 123710025113761)) (node (node (lf 252219172996677640) (lf 13422362629) (lf 252219172996677640) (lf 252219172996677640)) (lf 31339638579221) (lf 13758980293) (lf 16712016041)) (node (node (lf 4228112411) (lf 13422960712) (lf 4228112411) (lf 4228112411)) (lf 34638710399027) (lf 52232641470535) (lf 140203773485287))) (node (node (node (lf 7379454313395251101828) (lf 3350935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338443943) (lf 119860189937736) (lf 127005338443943) (lf 127005338443943)) (lf 104466222547104) (lf 69825498701915)) (node (node (lf 1946329107) (lf 3227975) (lf 1946329107) (lf 1946329107)) (lf 15906250925) (lf 119310502125765) (lf 13060772241828601151522)) (node (node (lf 7969822190145161560200) (lf 16912449541) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638441930775) (lf 6375989319) (lf 495455339819909162)) (node (node (lf 1318945) (lf 16912621692) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 999917878962077846) (lf 15906513073))) (node (node (node (lf 918828892453732484) (lf 3178773) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174991453258285064) (lf 123159932829786) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 111063963566275) (lf 123710025195735)) (node (node (lf 30238247673875) (lf 3342687) (lf 30238247673875) (lf 30238247673875)) (lf 11879702695) (lf 8560262142083443769480) (lf 495453140528414758)) (node (node (lf 120407194820755) (lf 12483354682) (lf 120407194820755) (lf 120407194820755)) (lf 104465886920854) (lf 53331750412361) (lf 16980484331)) (node (node (lf 2617548835) (lf 139648178307096) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 1117015867454455960) (lf 2072757)))) (node (node (node (node (lf 1597587) (lf 2089087) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 15302295604) (lf 99517145063587) (lf 99517145063587)) (lf 12819325103) (lf 53332555817037)) (node (node (lf 927837191354318982) (lf 3309863) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 138553901154406) (lf 102816082665643) (lf 102816082665643)) (lf 56630687899719) (lf 9371954918370892693662)) (node (node (lf 118209782145171) (lf 1089553) (lf 118209782145171) (lf 118209782145171)) (lf 1450153) (lf 1053962173263995074) (lf 128108608659625)) (node (node (lf 10805813397) (lf 17046757502) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 5839151123) (lf 69826438291503))) (node (node (node (lf 581639) (lf 70927023841401) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 139650191573046) (lf 30239724216359) (lf 30239724216359)) (lf 12819341489) (lf 123709890977997)) (node (node (lf 3422740499) (lf 3162431) (lf 3422740499) (lf 3422740499)) (lf 7315234859) (lf 8486430125394151096454) (lf 123709622460577)) (node (node (lf 119307280507029) (lf 14630469637) (lf 119307280507029) (lf 119307280507029)) (lf 33538661720085) (lf 14832771277) (lf 1925227)) (node (node (lf 6375858207) (lf 14630920282) (lf 6375858207) (lf 6375858207)) (lf 279256166205636650) (lf 51682885648406) (lf 140203773485231))) (node (node (node (lf 630813) (lf 3178765) (lf 630813) (lf 630813)) (node (lf 127005875298467) (lf 128656283091016) (lf 127005875298467) (lf 127005875298467)) (lf 4765294659) (lf 53332690001951)) (node (node (lf 3556974613) (lf 3244363) (lf 3556974613) (lf 3556974613)) (lf 8707709976289488486564) (lf 114912455614601) (lf 128108474179749)) (node (node (lf 50031738740763) (lf 139271) (lf 50031738740763) (lf 50031738740763)) (lf 34638307581975) (lf 14027448523) (lf 131407411765419)) (node (node (lf 10625756950164884652048) (lf 98966247473176) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723570860077) (lf 123709622509721) (lf 1071986469257216176))) (node (node (node (lf 253959) (lf 3211543) (lf 253959) (lf 253959)) (node (lf 92919941079177) (lf 136354072559706) (lf 92919941079177) (lf 92919941079177)) (lf 5167980613) (lf 123710025162959)) (node (node (lf 47832447000599) (lf 3178861) (lf 47832447000599) (lf 47832447000599)) (lf 12819226795) (lf 58829979639883) (lf 128108608413863)) (node (node (lf 981871590655615122) (lf 14362402902) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136309) (lf 114912858317001) (lf 130307900350637)) (node (node (lf 3422871587) (lf 109962437656616) (lf 3422871587) (lf 3422871587)) (lf 12685058205) (lf 423388948615282762) (lf 70926621024313))))) (node (node (node (node (node (lf 286739) (lf 2072701) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 126455112319016) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 122610379350219)) (node (node (lf 647215) (lf 3244315) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 128657893703776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840344261) (lf 122610245099727)) (node (node (lf 84022336846697872777953286) (lf 3285391) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8781505959783715651750) (lf 120410416455883) (lf 127558852591782)) (node (node (lf 6241361947) (lf 1867783) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 123709085556937) (lf 15906676909))) (node (node (node (lf 172037) (lf 70377267904606) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 139650057355316) (lf 125905692598437) (lf 125905692598437)) (lf 17114325175) (lf 6241869853)) (node (node (lf 663569) (lf 3309867) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 138555109113976) (lf 102816082649251) (lf 102816082649251)) (lf 113812943986883) (lf 576514084926259232)) (node (node (lf 7896026205551422750854) (lf 11275378728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959873587) (lf 5436448837) (lf 136904835915945)) (node (node (lf 14832607389) (lf 12080021521) (lf 14832607389) (lf 14832607389)) (lf 16711622837) (lf 6241689621) (lf 16040943823))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 15302344762) (lf 56628540203047) (lf 56628540203047)) (lf 12685090993) (lf 139103322218701)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 57729796874311) (lf 1013431976446263456)) (node (node (lf 88520954912905) (lf 1867909) (lf 88520954912905) (lf 88520954912905)) (lf 270246767524872212) (lf 8707854109071898132676) (lf 59930565173291)) (node (node (lf 10671579287) (lf 15435874321) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 122610110881943) (lf 16040960209))) (node (node (node (lf 1679505) (lf 3326221) (lf 1679505) (lf 1679505)) (node (lf 8486322024707362447494) (lf 123159664394326) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5570617411) (lf 52232909938719)) (node (node (lf 99516339626131) (lf 3293521) (lf 99516339626131) (lf 99516339626131)) (lf 3154468903) (lf 114912455598217) (lf 1062977070777794724)) (node (node (lf 87421711769747) (lf 11274616839) (lf 87421711769747) (lf 87421711769747)) (lf 105015777091751) (lf 14966972619) (lf 130857655943338)) (node (node (lf 15100813471) (lf 119856968712216) (lf 15100813471) (lf 15100813471)) (lf 11658900734477227884572) (lf 123709622395033) (lf 811059)))) (node (node (node (node (lf 1204357) (lf 70377133670492) (lf 1204357) (lf 1204357)) (node (lf 24741763391523) (lf 139649252048936) (lf 24741763391523) (lf 24741763391523)) (lf 69823216705583) (lf 122060556427466)) (node (node (lf 1695889) (lf 3244321) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 15436906598) (lf 58827831877675) (lf 58827831877675)) (lf 1026932878448541828) (lf 140202699612319)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (lf 11879702701) (lf 129207314784459) (lf 66527500755017)) (node (node (lf 4093878293) (lf 15704342535) (lf 4093878293) (lf 4093878293)) (lf 11511308765289750265880) (lf 8265082710607389065360) (lf 1957999))) (node (node (node (lf 1220741) (lf 140203773386943) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 119858981978166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105015911309471) (lf 8389402717)) (node (node (lf 1712273) (lf 3195187) (lf 1712273) (lf 1712273)) (lf 837765199746654370) (lf 127007486189767) (lf 123710025212065)) (node (node (lf 252219172996694036) (lf 12214902838) (lf 252219172996694036) (lf 252219172996694036)) (lf 3959840787) (lf 7315497029) (lf 15638241449)) (node (node (lf 4228128799) (lf 12482723857) (lf 4228128799) (lf 4228128799)) (lf 136901614182553) (lf 50583038361620) (lf 16040911023))) (node (node (node (lf 110512261243017) (lf 3260675) (lf 110512261243017) (lf 110512261243017)) (node (lf 100616656707747) (lf 138550948364346) (lf 100616656707747) (lf 100616656707747)) (lf 855787295642878112) (lf 1826911)) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (lf 15906218155) (lf 468418346611163144) (lf 6913024035)) (node (node (lf 7969822190145161576596) (lf 15704563818) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148056213) (lf 7449747535) (lf 58830516477995)) (node (node (lf 14966579351) (lf 16643981329) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 999917878962077846) (lf 16040730801))) (node (node (node (lf 1417373) (lf 3260687) (lf 1417373) (lf 1417373)) (node (lf 31338833174537) (lf 136353804124246) (lf 31338833174537) (lf 31338833174537)) (lf 13356277955) (lf 69825364418591)) (node (node (lf 810733705035423876) (lf 3277151) (lf 810733705035423876) (lf 810733705035423876)) (lf 7449468967) (lf 7969930299079227113608) (lf 61029808365639)) (node (node (lf 120407060603027) (lf 12214255623) (lf 120407060603027) (lf 120407060603027)) (lf 104465954168982) (lf 16040845519) (lf 1639370194860736556)) (node (node (lf 15100813465) (lf 128653061865496) (lf 15100813465) (lf 15100813465)) (lf 12685107357) (lf 1008925627905540248) (lf 2040037)))) (node (node (node (node (lf 1335431) (lf 16980484317) (lf 1335431) (lf 1335431)) (node (lf 10773096719422698307588) (lf 117659824472116) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 11732412989545260630046) (lf 122060489179290)) (node (node (lf 1433759) (lf 3227941) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 17047519358) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56629748359235) (lf 8265145767599913156766)) (node (node (lf 118209782161559) (lf 1106053) (lf 118209782161559) (lf 118209782161559)) (lf 11879686313) (lf 129207314768067) (lf 1621361843598065704)) (node (node (lf 10537361557) (lf 16912449543) (lf 10537361557) (lf 10537361557)) (lf 12416639145) (lf 679955) (lf 69826438324303))) (node (node (node (lf 73735) (lf 140203706269886) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 128655075131446) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 8389369933)) (node (node (lf 3422724115) (lf 3309881) (lf 3422724115) (lf 3422724115)) (lf 1417261) (lf 127008023044291) (lf 123709890961617)) (node (node (lf 88520954929301) (lf 13422862408) (lf 88520954929301) (lf 88520954929301)) (lf 33538661834789) (lf 14832738507) (lf 15638012073)) (node (node (lf 6375596059) (lf 14362001425) (lf 6375596059) (lf 6375596059)) (lf 34638710399019) (lf 47834326425623) (lf 131407411994831))) (node (node (node (lf 237585) (lf 3178761) (lf 237585) (lf 237585)) (node (lf 127005875314855) (lf 123158724870216) (lf 127005875314855) (lf 127005875314855)) (lf 104465954111648) (lf 53332690034719)) (node (node (lf 3556941843) (lf 3342663) (lf 3556941843) (lf 3556941843)) (lf 12684992677) (lf 128106595147973) (lf 15906709733)) (node (node (lf 1269787) (lf 16912523388) (lf 1269787) (lf 1269787)) (lf 34638307680295) (lf 7449731143) (lf 486447590205374506)) (node (node (lf 53328528793625) (lf 17046683665) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504365) (lf 122060220711062) (lf 15638077617))) (node (node (node (lf 253969) (lf 3227925) (lf 253969) (lf 253969)) (node (lf 3837174995301750325256) (lf 15302606938) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1613893) (lf 123710025195727)) (node (node (lf 47830433718291) (lf 3228003) (lf 47830433718291) (lf 47830433718291)) (lf 12819243183) (lf 8560262142083443753096) (lf 468430992672604198)) (node (node (lf 120409073901723) (lf 13422362631) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 53331750395977) (lf 15906726093)) (node (node (lf 2885984291) (lf 98967321215016) (lf 2885984291) (lf 2885984291)) (lf 139100906021037) (lf 1794139) (lf 1876149)))) (node (node (node (node (lf 1597603) (lf 70927023726687) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 126455917625396) (lf 125905424130211) (lf 125905424130211)) (lf 12819325087) (lf 68725987057755)) (node (node (lf 1187857) (lf 3162411) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 139653412798566) (lf 129204361732267) (lf 129204361732267)) (lf 56630687883331) (lf 9371950412022486253726)) (node (node (lf 118209782210711) (lf 1187973) (lf 118209782210711) (lf 118209782210711)) (lf 3691421747) (lf 1053962173398212802) (lf 16712016103)) (node (node (lf 12684894365) (lf 10200743953) (lf 12684894365) (lf 12684894365)) (lf 136901614297257) (lf 6107586627) (lf 13503516619794991923246))) (node (node (node (lf 1122439) (lf 70927023841377) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 109963645616186) (lf 56628003282983) (lf 56628003282983)) (lf 12819341473) (lf 139103322218715)) (node (node (lf 5570224147) (lf 3211583) (lf 5570224147) (lf 5570224147)) (lf 3288703013) (lf 8486466157489704943750) (lf 1013431976714764496)) (node (node (lf 88520954929289) (lf 14630821978) (lf 88520954929289) (lf 88520954929289)) (lf 270246767524986916) (lf 15906513101) (lf 61030211084387)) (node (node (lf 10805829787) (lf 15033171985) (lf 10805829787) (lf 10805829787)) (lf 279256166205636634) (lf 47834259308566) (lf 140203773452495))) (node (node (node (lf 630829) (lf 3195149) (lf 630829) (lf 630829)) (node (lf 127005875364007) (lf 136352864600136) (lf 127005875364007) (lf 127005875364007)) (lf 5033730115) (lf 69825498701903)) (node (node (lf 3557007381) (lf 3260747) (lf 3557007381) (lf 3557007381)) (lf 1433647) (lf 128107668906183) (lf 15906676933)) (node (node (lf 50031738707987) (lf 1187847) (lf 50031738707987) (lf 50031738707987)) (lf 279253966913945638) (lf 14027448519) (lf 130857723322570)) (node (node (lf 10805829789) (lf 100065759117336) (lf 10805829789) (lf 10805829789)) (lf 68723570860061) (lf 136903762043081) (lf 130857723101360))) (node (node (node (lf 385031) (lf 3227927) (lf 385031) (lf 385031)) (node (lf 128105521160359) (lf 138553095848026) (lf 128105521160359) (lf 128105521160359)) (lf 11953832472922519257092) (lf 140202833862871)) (node (node (lf 30238650327059) (lf 3244397) (lf 30238650327059) (lf 30238650327059)) (lf 16040452267) (lf 58829979607107) (lf 131407143297191)) (node (node (lf 1286173) (lf 14630469639) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 14027448525) (lf 139104127639757)) (node (node (lf 6644097059) (lf 117659019165736) (lf 6644097059) (lf 6644097059)) (lf 16980091061) (lf 423388948615282714) (lf 16712016089))))))
set_option maxRecDepth 524288 in
private def p2444370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3745a64afd815e02b457e4c078e521c02423c84717d71fcc4e2485d90ba01825e8c64f0d89211e5e889c117d627344ea862f138a211c4da8c0713b21fbc4e888430fee26a405780ad011e02340338065101e204c3b483d507b626c439687dd0f1e2bc441384070c9e19541e589bd0562183c00f851a980f27545e889c10c5e27143f789d110861fdc4d48c0b180e30361ea8812981710844d88c0987b6204a603c0ad01561152423c9c10fde274442187f71352246c05680ab013e13042fa880f10261da43b5876d07aa0f8c1ed8061136221744238869180e27642108454980f02bc0568c070f1e1e443ee87191391301e421895f015a02ac04f8af1104e101c0de865f089e02241cc8413135930162c88bf697eb18bc421880e97a302b45fa8bd113a1300e3c78826908b211c4224bfb880e0f5422a4bf597d602bc05586c50c9e2754056806700ca2fd431289bd0cf2276441e88270f1e1f7c3f086d70f192fd63278bf5137219d42ee89bd1342164c5fd4bfd8fee26a25fac0af015a16445fe89a10bce26d44e28bf50ed21f8c38c8c0193922ffe24e85ba97d7275403380630c3219343558beb17de27425fec59117f72fdc4d48bf98fee27125f9cbf313592fde06e85aa97e31da43f14bef815e02b45f7870d138a1f8c3fb876917e12fbe5f789c517eb1fbc3fb89d117e32fc44d44bf3884e115a5f8c0ad0156203c40a883d07aa0f6c4ec8455084226c25f7c0af015a1da43f189cd015e02b4047808d138a1c6436b872f13921f7c4d286cb0f1e1f0c41a86f50482109c4d64bed81ba0d025f5c0ad0fda2f463ff87ef17a10a56044879f10e223cc484428f851e0a542ff85fd02b6057c27f84fb158d236648688d897d311c429a848e96ff162c5bf4be7872e2f9612b8288964b100c5924be38f5e096c3814be1872e0db25cec4b917392f7e2a280750c921e325eec54109112f6e25b8bd90e02175c3d787ad023e02725ecc01f096e1c0438387af04c12f5e2a0848e97ab1ebc3f04bd3815602bc4dc89c10bb61b1a5e8c06500ce02bc3c687e2979f0e145e6c04902692f2e2e884d90bad2f260e081cd08a92b563228ad4978f15a42ae87e0978b10a43d9883897871ec42c187e09783109c41a4bbf875207bc0a94bbd8bce1b1a5ddc4af0e012ee62c686c8976f1eac3ec4bb58cfa1afa5d9c4b10ba52ec618e845096232c444984baf84aa0a2417c8702975b163427a4b3b86fa2cea5d5c58d0d7d2ea63f182f90fb12e9e10e8ba5849a0a1a5d1c4ad0ba52e861278370973f19f425685d4973b1eb43804b9b8e461c0a5ccc2370e152e5e12e8370972b19443524b93881a2dda5c8cb5512712e163d2883096df00a40138346965f022420b886f120e230a58fc49d0de52bee57d8951163e0e24014802706861fa4597454f8a9a153a58fcb1f12512d1e1d18b3e965b0e8c5964b458056009c5a24b4187462d02439c8f510ab022442a887296730f6c1df4afb96aa24e40788b39168e0ddc5b78afb12592ce649c8b39168f176c5a38940967324e40788029004e1fc45c28929167224b25c7c46f09792e363cd8826971705e41e94b898f0a01d25c3c64f10552e161cd8b6e95f70dec57d4b83846e0dd25c0c7890fc52dfe3c287e2958b1e245624b7d884e2cca5bdc41b06dd2de612b870296ef196c4154b758f7e20c25b9c4b10e012dc63ce882896df246c48985d10ba60dc41b781d10ad62db6180809c96d719a43cb882c96d3210432f86a70a9f153c4134b678bb217425b2c6750ba11bee3c886fa910724344414b638bb617425b0c82b0ab220a25afc67f10692d76044816310d62216487888496b720f44154b598b76155c4134b578cca20aa5aac02b004e2d325a9c7b116a316143ef4b4f8d062bb25a6c5910b592d2e34385150c2d2d261f883cc968f00ac01387ed12aa2d1631785b096871eac4194b41863a113a59fc31d08ad2cf612b8370967700a40138b39863e0d0a59bc421157d2cd6420865510552cce1c8836e96631a2c2eb4b2f8056009c2d64b2d863a1162595c5170c2d2ca61d58b16964f1eac4184b25880201d2591cb0f12512c861d1822905052c7e3fb8944963b0c741414b1b8d12175a58cc61f10252c5e18e8288962b126c3794b13880e0dd244dc90b11352c461908b0f8052009c1a14b0d8fd216b2585c4a10b7615643794b09892616ea583c9510fde2512582c4b10e0d235648588d496071b2c3f54b018b32198c25085ba95ff00ac01385930b592bf63d587e095f71fc449448a5920e229257cc32107b60cfa57bc5930fd52bd622f85230a0211fc46c890d11912bbe2b68aee95e71e8c3b34af1907a20a2577c30501392bb63d8883095d704140818ae695d327a406e8a1a95cf09141238ab5956a0032572c16907992b8e21a869310752b860bc861295bf03f41b04add84820d7a56dc7750ebd2b6641783cc95af1e944194ad58c8601d2569c43307a52b463b0876705b614e403a4acf90d6212e030884b10bd2b3642380d7108b21140064acb8a2e1d92564c0df158f00340308845121a2172562c78b00e91e0637b8a848eff1e043bf807495871454560c68d0c1d2afe1f583cc957b10344144abb8962173255cc51108e92ade1e48612956b0224424890f10d52ace4358088956311c43af4aaf822e174a556c2570e0d) (q (ReplayFast.packedGroup 6 0x85a085c0390215041e01c8106849300ec124424b8076092a251c03d0945129601e84a488ff00ac23f4af580562bd2025c025009515ee053857a8af3029c2bc404d804a0132070c02701c133de1658cf6997302bc65c4b8f808a2e3a5eec03317b92f5e0198bd6897f011425f44bb808a12ea25ec04509791236019848c80ab00fc02a458f815e163a075c02f01d503b601780ec80a300fc0284053807e014a0f8c0ab03e12bbe0228aee8243010409041238082048a092c0410249099e021826684c3010c13041278082049a244c033091103be01780ee846b00c411a426580860992134c04304d1098e0218262891f00cc247448b8066122a248c033092108ce0188232845f00c41174231806208c2116c031045933760558cdc99f300bc67c4ca98a6a32a25f4c03317d1354e2ed85cc9aa3013c0a94d4f8a2a183a6a6c6c50d7e07bc2f94d4b893a34226a4c5150ebd351e0f484589a8b15bc2b087e09a871f6c2b187e29a8314543db875e9a7f011c1444d3d86f62b7a69dc413105134e602781549a6f15bc2b685d69a6b089c1454d3391b21402698c1770799345e1e7828d0ea521ae0ca845290bf346c3cb808910d6243c42f8d170eda1dac0304d2f890611d2696c1bf079934ae0e583cc9a53162c3624d278eee1de403a4d25854a0f2a434c8690111348e284875e9a430b3c1584d1f8cf220d2668c49d19a1314e24e8c529a3b0b1419f4d1b8c6a34661f188129a2f204440783e307c218cc0304d1585e20bbc1af4d13882a3446330882a9a1f03641f183409a1b06441a04d0b8fd20d8a432c06111e62192684c6651a0f16642dd46bd8d7a1f8a29fc7db0a7e1f82682c1c508ad340e0f68454909321240064d018df203c424988270c9e175a466c90b119933fe15583ca99db08346764cfd87aa0f2a67dc0cf0681232e48788ca99f303240cb80ec99ef081c1194cf5809e052a679c209079533c6249870099df091436786f499db1da43734ceb8f22209a674c6551915339e15683ca99cb12a42e94ce38c9e209a670c20d067d337e32785cc99bb06fc0ca81f099b7079c0bb81d299a333443794cd987aa204266bc4b30b9933563ba87f899a7187c4074cd18fca16fa667c58d0fc133362c184f095a30f4c1e5819915a12e263c38b8891a324344684ccb84ae0db2664c327081a0efa663c25d06e9331624e85c0998703f42e04c9d8c6a32744094cc1882a19bc4154cbf85fe0ac265ec6470c9201d265dc42502260dba65cc53f0b1d2db60218b6c996f1ecc2198832996b0c4c659c7b30fc132c621c8834995f0c8418f8a28995b265404e4cab839a175a434c90d10d132a6238851a920b24344824ca78112041c437890711013296190833e994710c41ba4c6d815e02a4249849d18d9018e5e986ab00c6019c30c87ed0c9a1fc44d480af01561b1c2f48c051341325e3d1870097df1ed44184bd397de27443f68bef13a21aac64b86a117a52fbe4dc8beb17de27644ea8619107a328605780ad0156203c409876907aa1f7c3c78af1080e115264fc0af015a1da462587e2993b062c3524c818d961e446204b998f1e2e62624c31f06fa0d8261ecc81189130be203882897df1aac5f78c2f187a2c9c41889c90f1e31743798493108e173264dc493193303c42eb4bef93aa1aac30c88310f4a2fba64bc06300ce193264ac0dd0b61324e00e84b70242175a648c78f0ec1323e1d4844e991b032c1e64c8b9082209a644c78f1051321e2cc8bfe990b1cac3f14c8380c6019c5f5864a99031e8c4234c7f8e5a1f8a63ec35d0df121b6436808898f712742df4c798f1e1eac62e89c90e1e2c7a63bcbeb13a931d6078814a98e71b4c3f54839884e20e2638c5990ca230c261ec0af015a30f257ec70d0e1e2bf44e44c6f803a05e46104c6d89de26d2635c0f10b8131a62cc8c3098cf03c42de4c65886220ca631c3db102931864e4824106c5317e10482b098bb1eac3d289c90d96273262dc72d138931663b4881498af101c4154c558ed2203a629c6cb0de5314618f833e9853124c6144c4f826203c42e94c4d98061f7a625c7191389312605780ad0fc1311e06e83429883090437a4c3b863e1faa355cbeb0d5530d608b839902a51aae355806700c6193433a864a8d57023c0458c350d3a1aac61d4c3580ce018c61a864d0cf2192a61acc35188230bc4234c458b222ffa61ac9b90c3202ac05486ab186a309c067814d134203743fa89a8987b1c343f18783138930ee4dc8c3b13a230d43278619187a26842c880ad015630c461389ad01ba26a41c88b7d08b227641ea83ff13aa310e41e8812988326e461a85910c9e1864047808b0d3a30f44d08c31184e26b406e8c3f96fa26a261ec0ab015205340678c26987726e40548c35015630f40a989a10c3230ea61ec9b90c3230ec1d689a098771fc460289a8987303c46194c378b22193c2de4c358c9e03c44dc8c338b2216f2618c0fd0b7930be05780ad0f4a1dd43ef4c2d8f1e1f72615c5910b5130a63c786f2984f16442d54c2584ba1c2a611c25d0e0d308628d8616983f1e443794c1d8cb6209a60dc49d0ded30663c886f4982f0e4422c4c158b362112609c5950b2e2b1a5f8c0af015a2fc2608c3270fd521264878848959f2b3c0444c0f8eb21d4c292850097e702b4055837d17e5302e06c8340969b) (ReplayFast.packedGroup 6 0x37d4459834301ae03747068e0f05d610442078dfb0cbe196c70088691566002c42b888b115221746d481db0d5215dc025830b04e209e411b8daf0e1a1fcc5348a8f160a29626fdcdfb03b635ea175c3210686037406b88b31bea2c3c414882b0cc2197c1758e0110d22acc42b888b115221744428da903b6058c35483c30aee07ec025830b04e10bae17282eb05de09c41e1827302c61c54443885b0095384e05080a504f1384617282ef04e5219e19085f70052084410a8e071bea38347078e031c0a2094208840f1af637ec0ed80dd1c02153c5c687970d4618b46e988650fd616b423188669c1f1fcc4c34e059056197c33088291bea084401483211c0a08541088029064218b46d48dd310ca2acc3f587990f3a0bac4338463077a0cf42d64e0d8fe6270a702cdff1c0a1654705c5a91c13118c3f54e05909e2134444886d02c63812703c7f31525381617583c29bfb206c30983d51bf9380e6fa88271052198432f840f1c0321a44368ab310ba36a423d884d1bff165c06b85aa88f7165423d85a89bfb055c1df4d8786c234546c381089bf7222c44688691b5237e62a786a29bef0a8c3b04df586420f646f9c0df068137c60e284549bdf006400a80429bdb012413b412d825a09da6f5c7530a4a1d626f4c04909a12d761758b5c9bcf159c6544005800a37965128de38fe62872002c0051bbb37745454de18f1e338a6efc6cd0d9e2ad26eec7f31505376e23b85ac800b00146eccaab0e971fcc54b4005800a19543a54dd78fe629da6d4c6310c5a212a6bfc38711670c846d44005800a1d2e53b80818fe629fa002c82b081e10446c888270642164c30d8dcf1afe1fac2fe85a90b561a9400280810e96148c06f88b29bab1fbc54a4dd3842208546094dd1822e0e641b74dcf8c3637362c98bf69b9716542cb88449b9318b46d64dc7941a37163f98a049b87045c0a74dc18b4221326dfc9c713162b3a6dec56b1aaa1a6a6ddc73314b136e638a8a589b6f045c2e84db58da236ce2cf87ea9b63076c3544daf847e08ec55a461d8c3a36b62bb86a29b57045c1b74da987ae085419f424b84f209dc0fa824a9b4f15cc3514da5851e0ef26d1c0dd1b43186c2d54d9f881a0d826cec7190e01366e2af858e9b3310442078ace9b2f04ac3524d9582be2b1a6c9c9090f3d364605380a30d4d363e5418a690ca229da4dec9bd0032005400b88f09b1311fc00688ce898711a42a585ab0b52035c26185271b11363619087ea9b1720ac54b4d7d9afa05820c0c1ad017606040b04d8988fe232446888450d9e12926c3c87f10d936160ed8d8390a62242459c1db0a0622cc44848dd909a23726c0ca190ca2285a6bfc5930c361a8c352854f10c622440ed81810bfd35f64428ab29af71a945b4862d159d35e66bc8381070e28426bcc9f706fa27e26bbc3b90bfd35d66ba8d7714ea19945334d778caa196c5324d75951a29cc3288a809ae70c9c1af4d718d221a4c00c4d6f8ac215ac27a4d6d855a2b42271c4e309d21f726b5cd6b13f20e2c4ef4d6b87060e044ed4d6988e218526b3c38b009209e26b2c1c503e1358e17f83030415358612d870a9abf349c3af4d5d8136159c3b38975055d356e39087009ab3011402085d2824b073c0924d578ad612fa60cc6cb183133de543861f14f52d260e5817a933b10344154699949228d4193840d07791a5634c80990d2926660548054932b279c07e8a2e932304741b7498d85921d824c4c8f10c3e25824c2c07102f5260602280430e1525f63f586f70b6f16dc1b14971840e25c24bcc51708e925d63af82cf0ecd25c6165822c92db20fc60e4021927600824b4c92f12d925964ab896892c3250c4b2493f92a62582489c95b1225243e4a7890e921b24dc486490b9256242a483c923120d23ee4a588fa91f3251c47c48f7924e23da479c93311e523c649f88f0923f106c5a4409d923e0272473c91d11cd00fe016803e806b245401a48c78046231a48bc03119ed0156016805480a300b40284053805a014a025c0a100950136050804c809700dc025404d806e013204ec9170139006600c809c802f005c04e4015802a0272010c97d004125b64b8802092d326640104965930a00824b0c9950041244e4ce8020921f2644010490d92f20082485c96d0041241e4b2802091f7263401048f99312008247bc969004123ce4ba802091e3260401048e792c20082049c093004102460488020808b011401040438086008201fc03f004100d601a8020918f244c0104095812a0082020c041004101864638060801b231c006408991e60222428c8f310a1237e47988e6912723cc44948db91e623c2431c90710c5214e4838852909f241c42748bd920e23ea459c90711bd1b5648586d4909b242c42648af921622ca44bc90b112d21fe485887e90ef242c43b485b9216216a198c90f0661228648788da913f243c450487b921a22f2438c90d113d21be486887a8dab23dc36a486791f21b52198c8af06610226438808890c721bc044406190ce0182430c86100c1214e4318060801b214c006485190a20032427c84f00192136426800c97b700645ed4bd980322f62575c03915d52b9e01d8ae69927006464946fb8d961bea6aac39919752fce1bb8bf2821300e4084430b814a0c2a0edc0a303b5077605181dc843300a410c42178052))) (q (q (ReplayFast.packedGroup 6 0x37ba765c0dd179d3ace0248eb29d9302ac0578bd30d893b1e0f7839908a53b160d681dc9d7f11f426546ab9d7e02ac05786ab0d913b0e0f785dd18693b062c9832101ae057c0624ebf815602bc3634857807a00e42df404b90ae012a75ec6750d853aee30285fd02be056c3118ac69d73218c55988ef0ce2164c4258eb788fa188c2d44e67914e02ec7334eb591220772759c54f0aaa133a55dc5d915753ac624e8eaf8de61f942dd4ead8c6a3aae1ef88129d5332746d6885c85cb0b9417782769d4f1e3c5784ea5858a2042751c3dd10213a8613b8275057e0c2a74fc76d10213a762f08db69d371b3c11d86f49d331fcc5554e978b2616a274ac6d110993a4e24a8e849d2321bc42284951c913a3e05981089d1b0b8c13b4e8b87b63a261908e869c7b080471e4e5190ca229c1ed83211ca12c262c88b089d0f0e145f64e818c5e398a728caf91ca23a02742c59b0b753a0e013802906893a061e08211053139fe2c885ba9cfb37d45ae4e31870a302c7184e779cee183a73dc8491b051886310815b0bfd39e602484cc9cef072c30a4e7583b6218c44845578e2a01242ab4e7384be1c2a738c0f1026139be12c836c9cdb09046b94e69864239a2735c71b16e52d761908341077e0ef406b81b716b939a61ec8d0c9ccf0a641e14e6584220d0a605c32107b2302a731c0a701461aa2730c3871be938861ee8811057a0ef26c1c411081e2aca3cfc6a50d46076c2958d82800b3884002879f144d155e2a78557099d397e0e2869c9b3f0c9c6cf4e5b9056103c2088813101e1a8c6fc83dd0a562b3a6bbc0f10ba11e7e3cf8a190b26286c32a862f105635dc409479f9c761e7c50d89f71af20e2c72d89dd143618bc4d3896b12522ddc414882b142e1e3c3278661022e17442eb85e11026203c1ee83df0ed236c450e879d0f32287c51084b90e321f643af8e5d8a66163a72dc40f082218bc4d3896b1252204c40783dd07be36c24d4c9a9002a006400b890a8f3f27dc3cf8e3b944624263f78a1c8f3f286c31789a712d624a4409880f1bf20f541ee83df0ed2396c5bb88291056285c3c786611cba2874096879d0f32287c51087190ebe1f645ce8b731c7504b63178ab310d202246d4884b11522424003800b0ed614ac297830b0f3e1aa42d887111b5e04b272ec62f101e37e440983d507ba0f7c72d882b0cc220a43c789a712d624a46d882df0f3a1e641778a1f144239746b98a109cbb1da41d98a1d0e321c0c12e87610fb60b241574db19bf221a471f888b0a5636c272dc7690c5e269c4b589290766101c208840f1566212c23d876b0a5614bc51086a30d5216a441281d50fca165c701845503e60c6c18a82af0ec21e8c50f87111b5e1bd2710ce21000a396c70e80048bf30efc2fc882a9cb729d43128c089cb3187c6044e57836602ec0b14e55809204ca729c1b9035e04ca728c1b51c65393e00b88f69c9b005c49f4e4b967624b26d6c6331b5939262e085bb017e041a723c0b30b3a16f271fc84b1c7e2aca722c31b0fc5390e3c88a9a9c8315d43534e3f8cbe37e42a786331b0a1a9a71ec74705310096013802515f604c271dc50f0b1d38e665288b31c6f08445634e358b3a02ec2de4e33864222cc1a08853016a22240b14e319166212a710c0051c4238745464e2f835e1a92710c0051c42387419083db10220ef441487690e860a343c78761150d1d363a682989c4300147108e1d1c5538b62f58725100938ae3f78a8296b319b45ac4e298aae16ea713c66d1719389639988049c43388470e8a029c4736ac4ff4e21881e10442fb8e1d130625044df8a891c3f0e1c19083db181220446bf8ca51bea0d04298821101ae169442e8861109a1fac44188710da2058c14c83c09c3b18bc6044df98cbe37e270bc8691c2e2aca002c0051bc9035606a88489c371c845b94e199c0616a26d4c869156636a470c8e030b55386606d80d31c2f217423d88489c0b22845594d7b89621c2a002c0051bb909e63c88a8684e31cb43ed4005800a09e45068aab04e235ec4f94e038b2a165c4244d7b8e9603741c2895513a6265c19085f7076637d4459834106862a541ea82111c0a380c2038411081e1e3c4128e011af62e343cb81d5153a2a8c22a831b062a1dcc38c87610e0637ee10482ae84e328341388387154e0de451d837713aa0bac5388b770b22196c2038c6706dd09c62fb8a0d04e21d2e6ea8aa685d70eb42f188051aaa045c2e885d306de0dc434386fd0846005c1314271825225544e989971c2e32944aa89d31166265c0948e1705d6103c2088df51bf6197c5598da910d2217442b8e01081a28ec1cc840706420f543a587eb08a207fc18482710b5211f40254e17916637d41088e051c06104420788251bf51d2e2c88a710fca22cc6fa812912aa274c4cb832105d6101c208840d081e0edc6fd8a3b0cbe0e6408b8e0106e608dc1014279800a09e43a54dc58b2229ca13cc2791b89219e08b8bb28aef196c619427984f20ddc3f68379070e0e144338a3913e215dc4154e159c1e09742eb86871bdd2ece2f08bb28aef27444a9864f0cb615dc5378423084a045c2eb8aef10520dc47078a9b04c61e4400b8209154214543b34e0f84ba12e46f7486793e228e4203857706de03c408b8c3314dd15de32d8dab14dd09e63f683210bee37144338e07161e) (ReplayFast.packedGroup 6 0x23c44c4893b0b32003c008801312ca24cc193864f123a24540118d5d129e3d8c4a987f112160f6c6d24f639286003c008801312ca24cc4958f61908638727afc79f10653d7622f85009eb70c5422a4f598f3e20c27a8c65d1c5d3d3e08285bc925724ac3fb89469e47214c45d83e48f3f004c008800f1e4610ac3cf80210d2620d27a3c1770c2e1d741e9479f925e3c8c7a380130022003c7a7893f085606a47a888350c9e1a14347879f1eaf25947aac7f3128d3d4e1ea881a8f3f003c009801112862474011884313123274409880f058e1e7a7a8c42b106a193c6184f4f8856004c008800f106a193c34981cf038a24ec7a78f1d120d3d3e017802d075a052a7a6c0dd1df13d1e7918f471e9710ac41a4f4780260044007868f0d263d1a7a4c3f107953d1e478859912753d161f583ca9e5303c408b8f289a2310446884f438b2616aa294c5270a5230aa7a0c193031e309a79fc5e10ba13cf61ed88109e77094c21183729e73104c68a88289e6f0aac3b04f358b72175c0104f338f46386a0ecc57903b21aa2798c42716853cbe3d687029e4b00b40188f249e5b07340a54f2b906620d43d987b10d0a0272794cc3312753c8e3d98f229e4f1c0438387af04c13c9618e828a9e471ec404e4f21884220d278fc2f1159d3c762c88c308efb1df43bd80749e37090436683630206213278cc07100de1e3278bc7130ded3c5639984f69e27127c2508ab49e2303742d64f0f88de12fa173c3cd059a0f4a14bc2e703f60a5a786c7e7067d3c2e21883ca9e13270400b801512c13c1e3098617034e14dc03a4f05807a212c7304efb8fd60d841af86cd01ea03e45734ef987b60d02741c1c7024139862aa81bd1565387e1b082ed06c5381e2cd84950b7d30e612b839f050d1b7e06883250681015661c80051c0e01541d98807081a101c36f8a391d1627c42f385dd03de0e644cc845705a610140d381a3029603c470f4e33802e00640204e1f94de164452f85bd0b7e193c249849d1a9a2a6c3eb87cf0e011b7e1ed840f08220c846048e830dbe398431285e71c6626cc4bb8e1e8dbf0f6c190838717d9015636f8005076630e44038e070d5610342038a331df201544f546df800a0ecc61c88071c0e1aac20684071df21b7c51c805513e11b7e77c8005076630e44038e07081a101c36f89991c6628ac77d89e29e0307bc0aa4efb873207bc22b815505a63ace0d184049cf7069c2024e518cd22e32703cc3907b60c840028e511d0e10342038e7b081e103420884071cc2179c7034e619812189419083db1d06258c4cf8e1e9ca330e42068407000a39447458ee89ca3103420380051df239ec61c840d080e001477d8e079c0e38ce1c383db081e104419087151afe398460488111d060d0431286370b4a169c3f58eb31c6639443a383c09df730e436fc0050d56163460486190d9207bc49180510dbd3be67458c389ddb12243734ee58f461c0a748c5990fd51b7e355858d0e5a13dc36f84870fc60c6c03a81ed1dae1b2273dca391d8e27c2703ca2b1d8e278a5dac585176930e64ab87ed1ba92c3e2238b7e92af1034190800512ae381c1ea8b0f132e274c4aa8a3b154e0e1c19f83410422033c5f680d713e6179c2ee81ef073226645308a71029616440788c330b7e19b424a8e7a961f0f54206840706422c3c4a989d114722c94323858b1d0e27c42f385dd073229bc6a6836f0c9e30e2587c3d5081a104419083871afe2c3c19f83410422398406e80d70fe6261c4a389c3138a27ac2008b250bce17740f78cbd0a42162c52c8a690d8a21743278e909d67029c05084d11365381e2068411080e0c843508e07132e274c4aa8aa71dda0e1c6bf8c0b01ba2fb41a183b7152a08341088ee51df63c0477c866d14e2176453087151d653c063b487731e022a8a781c30b0495381e703840d0822101c19086a1070e35fc5878e610fe6261c4e18ee901ba2fb41a183b704223b9430c8efb10361da43ba8a911e031e5c41385510ea93bfe3328a6892af00144ab8e07154d3bde74389f092af1034203832107660e1c4ab83d517da3bdc4ea8a3b13e601560f7839908ae0b4c20281a703461b240aa858d00a93bde190838707aa2fb420687f30d56251c4f584011dee07bc65e8efd8b161b2277bcb25005a00bc49789231deb07bc1cc815492af0e1c20684070642255c5f68eed0fe63ba65198ec713d5255e1c3840d0822101c19086a107b20f5c77a899713a6255c4aa89d5152a3bb406e8343041a084477286191dd23bec77b8ef9904e2e343c78ef915393bee6cc8d830a5a380c2d64ef98e321c043ec86e70b1a162c23784889dcb03746ff8c050b56380c7724ef78c9e1afc361858d03aa2f3c5304ee99dd22e2277ac40d080e1aac3f9894714663bd430c863f197a29dc18d859308a20e645fb89ea9deb1aac40d8ac51dd307b47744ef388aa1aec3f14ef186361152777c5930bfd3bb651d8ec713e53bae18d87de9dd311543ea86c89dcf0c2c1394ee590fa223408581dd025d3b8e0fb82b905313b8625285be9dbf07e410b4edd81ba04c276dc0d710993b661ed8c09102218dc31c88b310ca24043b783210e870ef43a188289b8707bc6e14ed78c3230226e1c3991b853b5626b846f091521ce43986709da711cc2b284ba9da31b4c4264ecf911a0772766c6810cfa)) (q (ReplayFast.packedGroup 6 0x16f45e8812e9f730e5c20d8cca9f6f003c0218041063e0c844b48ca311e53ed61cb83729f6717947124fb1823e0dba7d7c73510093cde3dc8f369f5b1ed44194de9809237a47c284cc9f5718bc3544fa9838e048a7d3c7c70d893e963918b789f4712747d0c5990ca216ea7cfc4bd0bad3e7607883749f2719e44184f918b1a13ba7b9c2fb07a53cae1ea8f7e9e5319ac4154f25823e0dd276cc0dd068d256e4ad8262987318bc6024b8382f6184a4adc3031ee524de2cc8936928f1e4441449438ae60c243ee493b8646211249bc6650b7924ce2c287d8924f03c409749238fd22fda48ec5990ca216f248ac59118f501b63178c2a80d714543d3875e80671c9c61c40318b221faa007c00f128d00be2c885be805b183c011c56f0ebd004e0d781b1105500462188834801f004c008800f00da24ec7c885910fe625943fb890b005e3c94011802d128618bc5fb892307320dbc1b68f2904c6193c32d8bc512b5008e0098011001e3c9447b8915124e1fcc4b287f7121600bc48e8023080e109c20d895b1db224ca016c013001e00447c888fb0fde24fc79288f70e2201b449d89150b221fdc485802f005a24dc24e85bf01e20dbc1ba8399046e098c17a89070dee2e0c3f38e86805b004c008800f00da3e4449387f312ca01ac019802d0062163439684f10dce12fc3b4877301363e4a493c0130022003c3f7893f0fe625940178843107a250c4ad84271e5501b648a80130022003c3f7893f0fe62594017806d108620f44a1895b084e2d7a48ac0130022003c3f7893f0fee242c1c38f25124d01b60098011001e1fcc4b287f7121600bc016891512863b0c036890711e23e6e06e8f7c922b004c008800f1e4a23dc3f989650fee242c01780330062387468d862f11e6203c6ff87690dce1cb449b891512463e661cc8f5f822e2dea48ac00f0022004c3f989650c5e1fdc48580dd17ee16c43f4859508fa24541a1406d802600440078f2511ee1fcc4b287f7121600bc019802d00da00c47618675120e03747cc86e71ebe1da43b98937101e2f3c30c81d50c1e1b142c2851a9f33004400780130fee242c016802f1d86241c06e8f2511ee3e4436b872d126e012409880f10bae12f42b6809b0b0a098c3ef837508820dc27cbc1170bba2d927cac43110753e46008800f00261fdc4858f910fe6259401880330e321b9c3b4802f1f2a106c79e89329f2b004400780131f221fcc4b2803100661c6437387730ed201ac7ca87af1f253e56007801100261fcc4b2803100661b9c3b4802f00d61c0c12f8f9385622044007801100261fcc4b287f712160f541ed83cb11e53e460098011001e1fbc49f87f312ca00bc41e8f3112b53e3e18082629f1b0e640f7844e97070f5401780130022003c7638455120e0754024813502660cf40788b8304e93e2e13183749e4b00bc1cb872f1e493e2621388329f0f0cac2cb87ea9f0b152c2bd4f838d5215342bc4ac788f22b1a7c0c62f10252f460ea8bd09eff18944094f7d8b2618942d5470984aa1c22062c0d701893dee3d5883a9ef30aac1e94f77912e085a7bac5550de53dce17d87609ee317742e84f5585561d9a569c2ab15a53cd63f98964922b247448a80231c6f085471b49538cda12642dd494f90562d84439494b81ba04d2497c2ff07a524ae06e812e805f251c01787ef12a51e7e1d685eb1c4900be017892a825b0ac404ec7af05f61c0a034c2610e0500be017879f12b601ac01980130022003c018812d11ee251c7aa8965107a24bc38687150e221b9c486894b0ed21dcc03487af0f5a0ac404e841f19fa2042034c03100661b9c3b9802f0f3e01a4009801100da003c38087031cd612bc13082f50a36025c20e82fb199e1a741e9864d0c1e05f2497c92f0f3e256c0098011001e04b447b89471eaa259441e837d063e247448a80231ece253c7b888fb04820d8c1af8c190826243c79a878f0f361d84559828d1ee61b3c366884901ae37fc1a186370c7208544254f73922a008c3f58e030422080a79ac0f10026004400788270df2193c2498f349ee300c4497879f12b6004c008800f128e00cc7aa8965129e1c643734f6f87aa3dae30c8812929f0c7c1be883d1ece247448a80130022008c0078769101e204430c86370c4a18e41f0885d11e21dcc4a78f6b1a2a3db63cb88689ed7247448a801300da20a441384130c9e21a430785490a353da62b2870a9ecf10541b081bb10553d5e05a8160825b24bc3cf895b025a3d5c0174f659c3e2aca7abc83d063a251c1be831f00d600b400880310e5e3d5c3b982850ed208dc408835f07aa101c1e582fb05613d8e20a80f906c13d7e019802d0b1a176427b4f57806600c439786e69e03195441585ff080e055c1e6402f805e04b60098011001e3d5a017c933025a24bc3cf892b12b6004c008800f005e3c0449f883d07b61034193891d122a3024578899d16c217e47acce6916b93c063f78946805f00bc016837706f60df449189531abb17a4780412d8f3e256c49980130022003c4a1812d1216250c4c4c83f1c3904b63cf895b107e24cc497840d064e247448a802f00260044011800f00621fc449f862f181a0d441bb83a3074a23dc483880f1d5a3884689882916c23454096479f925e004c008800f0f3e3d647aa89651ebe101c210842908560274348868d0d06) (ReplayFast.packedGroup 6 0x204c35282c700263f724e4c6550aeb187c351406798ee274403189c1138a257c05780ad0156027c48d903d10861da40338afd17e61f7c3f18c9f0f1e31743d2872f139227344d2876d0ed63a6c37990431a36125c24e824110ba21144dc89ad084e374422a90231341019e4e889d900ce40f43b48575138a02bc05686d90fb9019e03189c1108615d4260808d0116023c033878f12da209c6748bd30c9e26f43078c4f88e212222bac57517e327143f989d517e240f22bac9c50aea1cac4e84575938a1c642ba4c4b88620db22bac57513921304046808b011e2fe44d487fb1372271403189c10fe627542f6862f0b22301462589a08aeb2714395872f13a226942ba838717f915d64e2857517f926c608b839506e115d64e2872b13a21c644e4806313821cbc4d2870d12be027c48d8db1135a1fcc4ea88430c5e38746ff89b1083637444d08c4f01ba01245fb8493026a1f942ca86f7099e075c2ba8dae989f018c26089a10bea03740248c4e9b632714395871913921c3439789a504820c7c1b1835f0372101c03189c117d627543178db1208620ca6d8c063138227444ea8843207a101c1a9833312be02ac04f891b13b2104c68d881307aa0b1c2298db102520ec2820c9c50ed21e0c82050438f1e317437a5041a07a275281fc0af0152178427b503d938a018c4e087ef17ea274281dc83f101d40e606e837b068140de32f8b8ca06b0b0c1608272a0671c6438150318f6a2762817c207045d40b608b8b7ca0570ab43b05029849e0db2813c01b01d9409630683cca0470f5436f50218f4a1084419501f803e123a80ec31f06c5406e2138be0a0331c8c144501787e2206a80ac20d188d34f618f8d3ca02718bc40750118a6214ac3544e418cbe3902802c78f1c353b2611a820a994308141174c0188e612f2355c01b02f5018e5f589d500c630044ec8ec9194220f435585e913a13b2603180af01560234045808f0b22164c4dc8bd3137a177433a86c09943328430c8ec89e3f20ac0dc85bc9d932fac4ea80630d5617a42f389b5180227642ee89b9015e02b40558d4d0c9e20ac5ff84071392115464f8cd8994330044ec80630d5617a44e88beb19422752641c78f18f3101c5784c6d8c72204a62dc63708fa16a2625c0ab015231b461385bf019e03c40a64c3f8bfa203c61ec4f90ed21d7a600cc01187a312c4e44c3d980230f405680af0fbe1b5c4e24c3d80c61aac2f389b51d921274600870d0f1e31743794c019d92018c35585e913a2179c4da80af015a31e43f0406380c63c7c35585b30be6316c4d08c3f17d6275403189d1107a27643558f1f0b6617cc2608591015e02b40558ccf0fc61e3c3d28c5d0ed2273460086c50c32320c2fb8bc1135a30c42d487510aa22bd2600cbeb13aa30fc03189d1107a276405686ab1e3e16cc2f98ccf015e1f8c3b480ab200a20bc22a83d51029018e3558f1f0b2202bc05580630bca1b144da864f202630f46004c3f815e02ac61f864f20221b1261fd01513b23c7c2c889a1015e02ac61885bd135a03c480b86c50c3230fa80bd01513b2268478f8beb13aa401461fcc05187d40563558f1f0b6602bc05680ab20221b1432788270f1e1f848098c5b0be5404e39589c4a0231aac78f85b300c617cc5f589d50c3202bc056880f0ed2316c3f1500f84120f4a339c85511ea19ca806c0fb0cde16f2805c397199538a62ac8e28a0031e745784f1f93723c7c80089d09e3f26845e989b917d627544af80af0156027c046808b1236023c35586c51d921764327867513b226d44de883d0c4a164c2d580db0b523dfc4078eef0bfa209c415847d058e06d42a98f1ea013145c3074aad8e3a2ab2586c38917da0374586427f86ea09fc1b7500782f20f42802c08d0116023c3178625138219e44de500382f21852800c5db0d553b264dc867f1d913ffe3128bf69ffb33cc1304ffb819e16aa732c3231cc933c6413878f0b2233c42dd4ff982aa054c06381269e1f13d478784f6913b022444e82488ef71dec242875f0ada11d27fbc41b1fee065c55f4ff78fee01bc20d839106a20db41e583cd04120654117827b089d3fd618e87da8b6f1fa42db4ff3945229446408a4a9fe30dc47c7836e9fdf0ab43b24fed87e60fd403a4feb88663fa63de883a9b8315140d380748b3f167c6e04fe78f5a19f42b84fe5865a1faa6bec6050bfa06d40c38d7c9fc71c8c7f0c2550e053f7e1ed83e1082e21ec42e4fdd9b5a1a8c352857503162b3a7edc6931e953f663e08fd7885220ca7eac9ad002e005400c89689fa70c743f14fd19f0e0ca44264fcf80c2240c3b74b99881a2af45cc835e920f268400b8019002a241a783ca6b1cda2902742c45d1d09003e0078f069d9b003c7664e33801e38ca3bec00f0ef9383e0078e0e9bdf003c6f74e15801e38526b6c00f1ad9024e00780929abf003c6af4091801e0242020c00f0081025600780948087003c0214d59801e3562022c00f0089260600789809713003c5c44cbd801e32f2568c00f15a1349e0078d2697bf003c5ef4ac5801e2b12592c00f16492b560078ad480eb003c03a477f801e1dfa7e6c665104d3f2e0cc817a9f930b2c1574fc7833a11527e2c1a103e131461be8c509f87196c3514fc18b1a1c842784fbf8b7e15542de4fbd847e384437a4fbb81f616f40d8812e97a3)))) (q (q (ReplayFast.packedGroup 6 0x20ac50b866b213241d42ee89dd2136378c5128f7d1efe316c82280db058e2acc0309092a13740fc8218de4a1330fa45138407207e20ac3358b61175628544d3892912d60b7c5598de5208b164c3128f7d1efe316c40782c719ab063c4254baba08a335450b8d7b14360fa45138407207e42545c38baaa123424436b8703143d41ee83d8612a12b018c4848a2307d2289c203903f16ae28644d3892912d61864320863f0c7a30ac03a8a25056e2bc44078b611056204c297866f1e82217403088692127240c3cc876ea0f70fa45138407207e2e1a822ccd5142e41ec6bd8a1b07d2289c203903f16ae28644848a230f1e0c1457889a9208a28940e4863f0c2541ee1f48a27080e40fc66a8a1716ae28644849093144a1fe4415864f212a1da484886d7101e287c381861920f6023a84ac90907d2289c203903f212620ac32787f919aa285c6bd8a1b0bce42645108947143e1c6c84a509980c635ec50d83e9144e101c81f8b5714321d843af82fd0a2e143c4d481cd0392184c32080ef00ea0334151890aa127335450b8d7b14360fa45138407207e2d5c50c863f21264264510876105fa26a4822907aa133251c50f90978e4242562c687d8a127018c1f48a27080e40fc66a8a1716ae28646bd8a1b0c7e20ac32786130b1a2b140ca86c4a11f05c41e84d7b87d2289c203903f16ed335666a8d7b07d2289c203903f135207440e685d7179612c426a84df143e322481f83e9144e101c4a38a21211e42443738761083e211a847d03f07d2289c2038947144224243fc87750fb135ee66a89a903a2423a66ac3e9144e101c81f830506020bf46bd8a1f128e28843b08cd5212340fc1f48a27080e251c3b98a2099ab40fc1f48a27080e251c510890919a941d64d49075211f07342e8508d8e6e13d2845c7371add2e8e08b8ba2a10f1e445104c9f8e6e327a842c383142141ee0e48612a08b074482243e9a0f6411c3468a19210a28843488a170b321a0c50d864f080e24a44b585bd084e10845088a13210e040c19386210fd636d436987450e8e213c2fe83bd117618bc16383e8a11303842d55087a0f6411c3468a190d06286c81f8cd31bc9421683d90470ace20bc3af868d14321a0c50d8769207e334c3ba8a24a10707bc363507b90620c143d8842b13513d5e30185fd036e3d5a81fc909144641ec5138de3144a210c50d903f085610a45a789a8a1030c9c57b507f8e6e1f8a633cc6706e941f618787dea07f41ec5138835207e20ca823c42b208d41ee4848a23107a379283cc31b08b141de2c88c10a0eb19f434089a8a0e7018c40b8eeb197941c603187db0fb20c6c2c58cbd164a206a484c7f11211046e08d8090a0df0734066506d9b4e1f82835c41f088e2b925b8c40f16e139762ae8e5ca0d30e6c8325067907e209a832c1cf03a20dba831c39b06dd418603186b503da349c3ef505f84a62f82060c0c102c1417638f904ea0b71ecc7eb50598bbe246a82bc251050d415608d81750199414e317903aa0a3097c381504f83a21c0c380904d8ad6023a825c2d707954126337882b0372170a823c4291351411633b89a8a087189440750419056209c2fe82f10aa60a5281fc56f0d0a1ecc4d4503d8c4a30aa818c5152047145c25d4fe380c61ccc2c685e51c4a1afc1d683ab00a23c5427a846f17ad110e22186c69fbf284c1938a109fa314dc28d4fc98c2e183c0cd817a9f5301bc3264f3b819605ea719c063002a38ca789c62f0c4a29d277cc5410c993aee129836c95a3018c1558ad09d0710ac6f74e75886e38fa730c6911cb31eec4184e3f8f7a20ca71ec6911bf712b42e64def80c6005c00c801512c9374e25f8dbf89e613d429d848e9b6307345774daf8d2220d26b3c04f0515327e0278288990b0c0c0464c77823e1742046c0630119318603186931ae2005c00a8fd5008601041ba4c5d907e38fa5ccc3271731255e199895689871f942614055866601525f6c38917d9307e41f8e5897770ccc5dd4c018b263aea4abc81d12ad2ff63f38fd097f30f8c7ef405584d601525f9c03d1e252fc61908ef897d700a46e94bbb903a00125b6c03b1b5d1dee282877a93ab0c847a649d1814639d24e2c9491b7d270638a8d6693731b2c60f49b58f5e3f8a4d6c03d1cc126963da870a93430e5c79d495f857a38f2491c2fb1bf5246e2b28c00908f081c7e446e581963a0a057c063002e005400c88fa815b2eec04f40ab895e356a054c0cb1f51027e03180150032005c4c0408f80c62db2046c0171bdd022e555857714e1018e4e280630159019e3178bf680c7271403389b500c626943988bf080cb083423b86e680c7023c046808b17f226a41c389d117d6275403189c1207a1da4317826b011e02340458bf91352019c4da89c5015e02ac05480650dce11dc04f8c2b0b52033c06e89b90fd226842f084f5186a053425889ad01e23182032d03d0ed2018c4e0862f17f2019c4da89c5015e02a4032808f041a1b94116897109ee13c400f88470ec21e3c48d89a1207e26e425f896d2061246e047808d01162fe44d48923188d027e047808d01162fe44d480631382257c04f891b0b5a16c43f4862d0c62374c1a14bd38722109c1b64afd864e2c0a4ecc40d1ae527464e280670e5a26d2056c7ef13a1019e8208067138a02bc0568c8480cf27140338bfc939b) (q (ReplayFast.packedGroup 6 0x99a8c6c82b107a462e41f8a88a313262c5428a9b143e428c5355187955629c432d8a8aa30b45e45345183950a196c535518195221b2c547517f94e601b4546517d8c5e16a28bdca6f0cb62a228bcc65b150545de3178a82a2eb0c7c56e51738db2123a77dc53b0911377e77d87eb0826377a8b8cae706bd45be1638acea2db150423a516b80ea143c6af51698ec21ddc693908f9fda423a8b3c1cd038e0f4a8b2c1c70196049a8b1c07100e610128b0c40908162aca114c22907460d428afc1d70d4a45760dd8132a2b708fc3ca86f49dcf08ec773510f802e443a8acc53b0a821b228abc31122ab108c22b5019863a40628a9cad50802191431f891f083605dc2288455073207c28a8c7a70f5238ca8a7cc2b0b52164c532514d890213c48a5c53308e9415e10e9056977b16345de5149865e1faa8a3c7b5107545161289122a2871c04385871d04c145061128350a27f17342e884b9022a38ca89ec71d0e0536560ad8d94a2771a4c348808ca2730b1c7ee513783960f4c69582cd05611efe12f83750f7e172c6b05135964e1a4434987ab106610dc04f513386d61c2a898c88302c144be08b912d87320dca895c7b3106544a61888280a24f095c582511d82260dca5cdc7ab17353c9625b80448f7f3c941ba8fe70f7e44740204f2588723c92892cc850e0d448e38e8706a2431c2c3d687af002d447e08f842506e9441625c84250846441288ec4b70e15446e1cb8b3ca233106c1e6511784ae0e5c3919112a22b2c9440d51139b62402a888c2f70fbd443e00a8019122544362b781d1060a005a885c11d0bad4426212808f0722108c883ce3306e1441600b90faa2071eb43d78e32a203225c43050ff8a2e426a87ec393199543ee25b84b9002a011287cc019002a005c01050f784be383c2eb50f58f623212879c5050ae214ec23a4f8587fa07c2268c4cd1f0a1342878c38b21df012409850ed8716012413a50eb8e06097c05650e98abe12ea3dfc7bf0f8238ca873c99902a5439685287dca0eb19ec83a50e3875207bc0a74f6d8f323db275fc5291d7d43861cc8b7aa1bf1c8c7e950dd885620ca86dccb710661ec471950d98c4a180a86bc3fd07f601d26d0c5931b41435611b8241136228ca869c6130c1e05c42878074a1a325d449150cf87ee3492159c2cd056517e61ed83210bf23022866c05109dd0aa61548016a1971f0441950c987de0fb403a50c78e3602b2862c3f907ee01d2861c41b06d90a564148b61052943063d387a9002937065028711151d018e0318dc0801f018c0074ecd80c63b323bec0630ef90bae03182ea9c1f018c7074e1580c638526b6c0631ad9357e0318d5e802f018c00b401580c6005200cc06300312e260318b88997b018c65e4d2780c6349a5edc06317b52f7e0318bde958b018c5624b2580c62c9256ac06315a90146031805080a7018c0294aef80c62bba03ac06300e91dfe031877ea17f0b1c79150bda17a2a543f68a92a17b1fcc3f78aa6a177242485cca230fee2a4a85bc5950b2e2b9a85ac06307960f34152817100e942ce39087ad095e1c12858c063011a005400c8017008a1c12857c2d7046542b61ce8daa9c9b018c00c8e4c995b018c346868f195935c60318d710d261a4400a4d7180c61a4c34880171ae224fa855c833190a0dd2854cf170fce0d8a853ca3104822a127f6c0631fd9429616d82d906a1428e420865b0b2218bc4b68d1b0d4a2fdc6fc882b00260bc44e850a180c61dfc3b04e4f80c600647274db180c60dc43838db10e05427e0cd8d7aa13b031c0904d2b83a234aa84dc7650ebe0bfc157509980c6005c00a801911e5425617e82ae9e2f090478b4faf87563eba849c56508e61462848c6410c2541ee00f8513056141d6031850f00ea4156320816b0c252c163948b049fcf04741ba4f3b843e358a6bdc1c71e750fa66f183e8975712e42c28fe687d32eac1f48a27080e40fc512882b0c9e35ec3b4880f0c3241545108947143e41d425c8565142e183c5ab8a18a0eb242451183e9144e101c5128af120aa288481f8947143e35ec3c787010dae1fe282ad03f144a0fa45138d7b0ed2203c30c84071056193c5d590551a9e286282ad03f144a35ec822c769208535ee4848a2307d2289c203903f144a20ac3278af10f1e2eac4d389291af628843af85150aca28645ab8655142e286c2e685d90bba28544ee859320863dfc7be80db18b60b1c7e74d7b92121fe44848a2307d2289c2038a2515e240fc4a38a1f0f1e2eac38c87010abe1f625d5d0750ed2378c84983e9144e41144848a23080e40fc6f18a251056195450c864f15e21e3c3fc90750ed235ec50b86a1175607340e485d70c2e184c48d84730a6e193428d8bdd034a1d8482a890b055a081c50986e70e3a001283ad045207e404c6f2504587d2289c203903f1212288c8228a19212a378c51287f915e2203c3c7861920f60724047909120e942566f1876920eb242451183e9144e101c81f8a251056193c578878f0ff2411450c8a1b1756424c0e681c920ea184c2eb9095142d424e4848a2307d2289c2038a2515e21e3c3fc903f1352023c17e87611442251c8198a1ea0eb018c04b81c90c2e184c48d84730c822f7431e87190a3601d43738761054a211a822ca1b175628541f48a27080e40fc4d3892912d62d5c2c98b611052) (ReplayFast.packedGroup 6 0x38ca245d1c70462122c5eb848d09d213942478be900e218546bd815709ae1b2440d83d508920dbc54b8a47199228ca26bc48b17ae472424684e9091e2fa430a80710e42471c8c0873709ae08c47c58a9724661fd49268a2314de32bc018524d948e4926002924590822a0a919cd7b0ba53e2e5eb8be90c2a123c0388b490036072c6bd85d30d3a026c7c551ad839646a2626c7f50009122e8e39233248a122c2728a97189a48ec8d68aa6a47720f454a4c4d97ae19ec33b8a971952123c30a80710c9e48ac18a8c4c8917471c91992450cea2f5c32782310e1a122c038853b249249343919181152e48ec18e87df0f1e46b45308a9d163e29c2926c6770cf6193c39d8a97246e492c00b91cca4971ebc9175237a46e362a924c677195219ec924873b0c2a35ec4d0922aa49318546bd922b248f097c1ba5245a466471c118848d09d2135c3908737248a193c920524597ae123c5f4861500e22d246bd81cb0036174c34e809b04c60dcc921c391240149068d0923fa4762a5a91ec5ad0b2229a291dd237105548e6527840d147548de519840d148d48d627484e50d7d48ce5eb91c8a38f08c45eb883522562fa4347868d238d48c63d9922f862a1f7a916c68d0d1e4672915c01502f548a65eb86be878b1c84246423184621cac11883c50a82488e3998490a36319dc2b842318db208c2417ca3306fa2872118d22308e220bc1e291b115aa08c48e0c2a50ec908c68d8882f078a2b541fb854109221cdc8c7922308de11c400f9111083a3bac00c87f50ade08c430b83c9245546c61e2854109221c84417922308e211bc8c7922909d2186420384772382185c1e48acb0b9a46c4906d20d152548ae16e91fd0f9a15c400c51c1905e488c238846f231e48a40e88407238247f400c5229886610d400c868d0f6215c2888c1d1222148966bc91eb105220ac5b0880f1026421c1f19227128e48943308a84a44f2a645049175146d48964a3876b0f3227128daca3d144e0c7c8da5223878a48169028bd6a4430734719521f8762116290eca4d1812288a90dc38115b948665078a271d0e27d290bc00514a148565fb89f4a427190403a52118b2229c2906d20d2411483e50890871579483641e8c2b14e5482e41e8a5113ea289c8fbc0dd071247da904cc2b14e147ee04c91faa40f290407e89e08453435c114482f8db220ba902c72d17b9480e5278a3b153a39b45065201a34247fe0028a46a3f7026c21d519d8032005c8ce51cb8e164602888c099039232a430b482f878a2fa48c78bd7003a47ec417861703a22b548fe80190ade3baa417c3c50a8212445eb918f17d2101c417911103a247f48e58018a3fb0bdc18287dea2230f145eb8be9003a47ec30b482f803a47ec30b81d1105e1a348888018a3f7066c0e4817aa3e700548f951f99a9e00528fbc321068147d6519838313d50f1636c83c4a3e7244c32791cd1055475e57091d70c1d47c600a8567200547be010890d188a23ea8f6c94714920c841ed87431e7947ae5518a3b153a320450651e98bae17342f186e4a3cf20f48f2ca71153a478e6228a609fe729247f989faa39b468433b910f003200548e68dee989f14d462751e19af618428efceeb00e93c1e5168f0713fd47765268a2306420efa8edc025124147668d18a41186227828ebcca908e20252843d087143d47561be8340a3a728ec5128a711a7a27ca8e8ca3d06fa289a8e7ce33023a12cc02251bf8196048a8d6c83d15252616551879115391b76272853b0b1d0f164c28be9078a1b728cfcc4514dd0f161e2881a8dbb1b748df91cf233e2fa48d684070e661c7c24680190c1e1a1c33b864f152a2a5c8e1882aa39f467c5f491ad080e472432791c1221e00546f78e4d107a362a8e6c83d127d47265f4860ea33f2fa48d68ac10032467600a88f8930b2fa48d6918f237e467c8ce89850c1e15bc3ef843d1035467e5f491ad080e47248ce919f130a183c8e5c733238147265f48ac1238f18544c2c019002a261424751c5864200c28e1c83f14ae2a146228a66a383193c33b918ca35303248d451bf85ee0c148c787dea37b298c54f91ab988a29ca8cfc48d092200744c2518f89ca14ec248510d8a761f7a36ed18f003e46ac88686dd237a005c0bb81d10c2232a4287919ea37b0c048ddc2a7041544368c7801f091e2fa429d860f03a2005c17b910c878b0f1430a510da21a1f7a8d7c947152146ae8d7872d235546e65268bed13c146de18282fd0ec146d65078aa9144e0e1c5078a9f15ba28f28d5c01f091e2fa403891aaa367465c55451b1a32a2a5a8d7c01f091201c429a91aba35646b60e881c90c2146ae00d817b0c2946a60cb817aa343462c55491a11555306e5398a9f1836298a59cc3211671469e0a88153033a03b28d2c6cb0de9429e8538a02a3471644520518f8db2463a8d0c8431519467e3968488a31f463c04c801b003e123c038817b233b2fa430a519b952229a45478a59233312744dc4c578c9e315a8c5d19923162a9a8ccc83d10822a2a8cbcaa1128e2a6a8cad1931051390e7218aa0a3272a443c88a8ea31f007c8c791918e661cac246518f8db2463a8becaab22fa2a328c7c01f091e2fa424680730e421cdc8c75189a3122a728c7c09b080e185430783c90c9e19dc346918f041608d43fa918d952e463454a518f8836))) (q (q (ReplayFast.packedGroup 6 0x8c92f878f23ae479c00c81c50916426c16682c908a9122e347864f054a2b548d08827251d11c690283c5878a122c238860ea3cf1a1c3458018a3af19dc33d8018a38718bc518510d8c5e2a1a5f4c3cb05e611425a4d0c9221a01d2245c3c508e2122c5f487330e5600745a4518f800a293a5a4c49100e22d2430a448b97d21fb45f4872b078a11c473b91e7152e2fa439a872b078a1ccc920918f08e239dc01691d70e3e08c438691c30d0e006418a88010fbe32141b6848aa387193c8e18a94a4832fa438f872b078a11c40168e7723ce4b0a91bc64f257d479e3468cb70031475e1e284710cf619dc00c925f0cea2fa438f87330e56193c8eb87e914b229a45ff8a8ea3af46040188a6897d30f142388be90c1d3f2e18e8397089d2fa61e28471003a2fa48eb86151cee3f2c40d519fa3ce467a8ebd23717d20f14238801d0462185473b8b491f96475c0ca924f234148fe2c88a6ea32f29348cb929d141548de91b86790d1a1b741e284711cee48c400c523784620f145f484711cee185400e8fcb1692065436c92018c9e493c22992370e6e48041c89240a46f114c91f8723152e490c91b524f8cee115418a8018a47f1cec18e844f072e48fa5f4cbe907e2493a76dcedb0681467e8cf8a9aa49f206c5f451d78d1a19e48c8c0190dba48c28b9c2f505b9443614e9288a04b0bec3855003951e29646228a689d93297454c8c4514d92fa61e28471005a18540b88e770462400c1f583cb1d920bcc5f44ec9803e3b2415850038db21fe2764c01919520b241e54ca98ac215bc3ef4be9853a0bfc8868074805b39dc016925f0031122e54a883f150e429c60c8a84878b4644118848b078a32a476486d917d2379a764cce710363b24570893f12ca20f422689129d93339c81290031cee24fc4b280931086473433c896099533b24118848b078a32a46f385351bce18341e982a507de01d2764c3c5091608c46738ca9078a122c1188ec90f4a40943af4ec98c9e3b2429a90b49d93400c3af8c031225379e30a83c70ec932a636c83c50916434c152861302ee183c28a823107962b8416b88f91ada358c00b444d8f4a20ea1e2c48b202e122c8b98de70c2a05c473b924f078a32a48eb86d9089a08c438691a10cee19d400b82a7062a0f2c1f680750a761f7c3c78c851d921cdc54b8a93258320f454e8a7114c2314c551524fa49e193c1e28ca90db24b0296bca070f222822927c48b23ae08c496882a107da0f2a916c591160532a62458ca902ee475c118922d0d1a44ac00b522d8462493a8ebc3c50916475c3278de7200639dc04988fb121e48b44898791104e405c8e6522d89161b648eb8de72006024c91652d580da4a3a969c8250df14b4630786130a6a05c403a52cf8082010c1bb837d06e625a2966c17707a545ce307853522e50f1638c83c4a59715ac2b7870aa5930a8410552c79e3a25a2962c83d19c54ad615683d2889b481422684e90db21232939caab153a29c4551919914c1113636c848d0e661b6424687210db2122c3fa92b52006113447c8fef24e6468430792c38c9e4b0654b92bfa326209a95ec79112d94aee00b91bb1ac60bd43ef52738db208c424592b5200623e45609273002e0a9c7a252b99e3a27ca226c6d9091e01cc245848d04621cdc226822f040e3d12226c48b04624ad480186d9091e12348c792b9257601c45dc83eb03de48d41e580eb0cee0d4422687df05fe1f0a95dcfef11f146ee8dd8016a57319e435f52b78f4a45aa95ac6d917d14ace8c9925aa563097c1b651e1a3c21742245c48b25621ccc24652b18e56122a957d26914e149869308a9ca55b2a245548b7714dd4aae52b8a67150a314c54352a9822638ca953c6750c1d4a9607e8d9ea5472a9454f8a0f14c628f453986cb24e14a865258a09238e28da94fcaa114162a6c6408a3891df1f5c22b48c38f221b2c4dc8c19104e00f41768555037a218c47788c30ce2105c58f89fd00aa285209dc36d02760dd28cfd19f14bd01b6413929f0f222a74535806d15094a7e5518a6d00da2a1a94ec055144547be00b801523dd4a6e5288aa5153e3714513929986422c0a94bc08d1c660dca94aca4b18322922065c0cb00814a4e5528a9f0d96306a948ca4f0c5e2912947cdc522f945ee8bd8aa8a51b0f6c55e8a10805b1454016528b853e4a2618682dca38f0c9c1c091c6a50f0aa410552858082010c7da40238a2a008a941ca450cb62902940c2d3080949fe28a86770c1d122e36c848a9953184c30a868d195149f60da8162a4f72c7c52b527994d630c44f652778d9a38e293ac3c1077e0ba414c52738d1e08c441a486b833221aa938c49d1e2d49be5158bff146949b64218dee9f8f068c7e3526b9b2226fa934c62f14cd499e2288455075233728dcd1b91425358604f8d61130149960818bf2a4c729cc51e8f1d13e947668ec8a28818f031c02052618c5e2a1292fc75f05fe1d9292ec37d0712277a92dca4724b32af451952579492267451a525594e228945a689f2a4a71ef414f8760a4a305d4048524f9076183c2b48ca8a49b079c5dc5233a34200128e4c3db0781471e2068adc9fbf0aa43b0448b97ae122a7c5c01b2135122e2458f8b17d239da7c5cf8b0f5243043d3801711f13e2e5f4875e89cb29c454e8bff14c1135e6578fde84b30dbc1b6804104b2) (ReplayFast.packedGroup 6 0x5dc7a3909105ce45aa568c7a915a1236e00c8e331f3d0036396800d0c9e236c64991a10cea46f2649c8db0e5a298c3978aa51926003274fc41b2259324e54f864f23562a7c3868a0f0d96456c555899b12b2275c32783b30cea1a1c3458a8d221e32746d6862f1026203c35283d50eda07547ee81af03ae42fc4fa841d0666114c1cc91b491b71fdc46d4c8d883a3d6a46dc8db001a193c396919f191a209c4158ec9153a296c50f8a6b05e21e5c2c88c3318b606e46498639138a38be1f08e9e9927309c40980df07c22712646d1b3104d236e396800d0c9e19d48d087f711b527361f0881291b7209c415926b05e2421c46d87911316252454e8a8510be498471748db9056209c178926b131e25345518a5d150e18bc4e69012917f21a4454830a801b1cb4397870d11b600343fb9273117e2a7c9518a8d2526298c5398a271b8a18bc20d8237093a16fc5fb80f1225a27d245fd1a124e6462445f8a6d150e196c76448bf8f2226e460c92ab191a209c2aa92af136e24e44ff8a53142e19846ff849716d900363fb88db23421cb439783b30e1a00344eb895913362a7c5528a8d141e298c5558a270d9618bc6ff8d1b1026203c8ad83d5058e1dac425886110ba22fc649841b07960a34912884d1b9611e48be522584220c8c11d820299272aa45138a0f070e2a7c8da8a3d08320c7c12081b906c5003646d872d0e5e1c340068a9b14162a846408a3908362a8454d8c931832488e24982370b9a44bc2fa400d91b64684396872f00461c34006860f1236488c2e685d7022e17d2911c70d11b64684396872f23d6008c00686130c1e246c57085cd0bae17d40a186db028a488c22983d5102649843179240a44705dc20e83c904ce490a90fc511012946ee2888018801b18647d4800d243e204c1ea91baa43f25544e98a8b153a2a8c5068a61144a37e43c889b9183237fc41384970cc22db28ddc41b079a0f2c0bc860b243e33cc6e883750bea03c48dd85cca43f0ac417d809306ea44bc23a80f12377124c91189b9243d3ea60398fa8801b18648f5880f10260b1c912840707aa0f340cd864d00e61484203861910260f541e58971079a05dc3058179101e0b1c91381f319e646ec2a4800d143e28d454283e31a26104c4e2400d8c32203c40982c7248200344e5898f129a28dc5108d1308260f8c700400d880e186440983d507960a343c886cb137230644138759007a124c176866108ca0032920ca03150e32045185227901e204c16382b105be024c23a8493244e287c51a8a8507c6344c6fc89c4a44f203c40982c71372272c4c7894d14ba282451b8a8714423c5c6898df907c637fc3678e16a3671e447644c8d92da4aaa006c5d7168a32342fb83cd0796182c14684750eb2010428081f311c221540068f87135540961e683d105fa0ac246dc72d0e5e1c3481288db244e35342c5861302e246cc03a522791b64094396872f254e4a2448d85d701e21fdc81f92411552283c9138a62a4834804505929d14bd480641e8a0d14c248044f94f8d907a47aa46dd0250e5a1cbc46d8d4d0b16184c0b88f8d00e9236e812872d0e5e1c3494487f7254e246c27c86130b661a841d985f70bae03c437288db24822aa246dc8db1416297c511929d93e20e140248edc9187230c4a348db86a6488c46d921fa43e287a46dc8db128d488e52e8a092446288246dc79111861b2c413807713a6236c3a8528f863e311a944c5dd03de1b0a46dc6cb183226e43ac876d0aaa0a5c33888db114d493e3b68acea487082c7198511008149065078a63144e489e90089f4a44748044f7521f940e296c4f6920181ba43c2812c72d0e5e1c3431e864100ea409490091b38fee01b420d92a3233e207c9608a9b14be2a846298a6ea04b18f432080750e5e48047c6c7f700da101c20e841f083646cc8da8d7910521e3c8438eeb244e16144a380ae80db0c6c864902508aa3e340f382e7079646fc15082cb00da0dd2900c7f70c7a190403a872d0e5e48042e6891b1daa1b6c23852018c7a190403a831b2192480435c85dd0836487a49fc90b12d223ec49f88f722eb0e048ba520d86ea4816078802e99fb33f44094ed58c2e05e4150829d008a12cc27443cf85ae0f3a649ca9b13722a8236cd0d705b913a600c81770c2d0f162e685dd1925008e01183c50db2186423b8c2b14d1008e1e285410db2008c24884e91daa1732036c06d04c5480632086b91de201d28c8c9ff14d629b451691738482469283ec6bb08a9409618d90c908aa11440f783b09cbf469437c849d14b935962c291b08dbb1b2c37b448b808a01042ea44718636432416e430fa1920f3a011c023078a1504395922284630bfc812406d85f645ca011c231078a008c56a847100da479c187863f0c8a11bc2a086d9092213a4592845508a235940a085d280db01b41e280230c7e2b542a08231164a0c6c22a8ca91cbd01b61e280230c7e2b54238868d0d1e1b7400c87b320f9008e1e28541091619340d381a108e2182411880230d121a2c8d086d9079a4802011c3c50a82122c01184710c9e01b4346868f232101b623b91a1251e4814248872100d948168d084770e324b52245c6750cf20f142a0864100ea1ab423891d70c3211dc18787df0f1e1b6490686790c9e0b364138a96804711c400f83c50c0e08c423b8ab11596)) (q (ReplayFast.packedGroup 6 0x104c4abc86d05531b3c78d41af8bee16cc0d7899713a62a745278a0d14c228948c78957070e1a849018f9713e60124414882b16c21e74439801322b906be68081af143e29241ed832124663e5c5f689ec835f34042d985f7035e48cc35086751f2e47c4154878f0ebe145c48d910b0bae047c8f9cfdf008147c64fb89db23db0f6c8fb42a9905201541548a149daf0e1c1c589dc8553103c2088055134e25ac4ee80491dae209a0d7c353126226bc51f8a1323da1e3c3ce87610ebe145c48d82a90c9e19d44158a4525221a946d68813035e2fe2154d10b0bae23cc08f82a8a3db284c4fd8387147e26bc4b98353104e20a420391ed148a47c46e889e0a3e3197c0de838700923a3459751ed837a26bc4b985b30bee1a847cb89e100923a3476bc8730a9e126c2674e8d847e3a32680ced71a02292276bcd79246619d48cb878f0ebe246c2e685d70bba03c43728d9f0c263b5c508519790522af44fc8f8d80aa2842680c4d71af216cc4b989af13f628a41208add1ece0d8c20980f11a021e3c3cd875f10c6145c48d88810ba62cc42eb8fdf0cea23cc2fa80b102520422726c1b1026538e60248ab7899a133c293857a81731fdc05c43b787ba0f7c1db8deb1b31230e4fd8381145102e6386800d0e5e1cb405c91a111862adc5138aab14a20f6c190929b1f2e486255bcaab144e29441ed8aa90e1a02e48d08ab7254619d4944920a91873e347268aa71546289454e879114c226e4629849314e219d47cb85d701e2480205cc0b9153e2aa45288aab154a283c513832107b60e1c1a08b030b4a302205cc5f70172274c54e8aa3231e47ac3508353118502e68cb85f71c720d4c05c89a7142628848f88a1e817338e41a985f7017248cc60486a123e647b44d188c3141147b61ed8055070e251c578882b16c239a44e5898f16b902e649889af147e29244fd8a4b252a1e448f689b9104e314c2498555092e193c0de8a4116da0c942eb8b0301e2045c05c90f113c138e67f98e391442287c5088c8113ed38e671c91f3940e47cc54c4e39a5421e448f68abd00aa27e255bc619156e38e48d0921f155229445558a2725360f6c7cb920aa43f39344aa899713a62a745538a4f154628345308a2506421e4436587eb1bfe16542c889b922b63a6c4248a710936360c5598f97105a06ec9004e4d907a2a6c5508a0b144629341ed832116063a1c2c889f11f2e29ba71cc6191c9a38e454e8a4f154628345128957128d38e655b83530c3217dc40788131c72281c54c8a1f149247ce02a91ec9c7338e44d38a13144247c691986a1118538e61ed8931135e27ec525879111861b2c3b5915b128e209c3308bf8956f186426b8ab71f1a275c4ac899b153e2aa45288aab154a283c5138a3d23a21b2c1ed8b031f0e20546fa85950ed638e27c6cf8d253d2ade55b8e4d94a22aac560cc09144d2ade8f588131fe64a341ed90868daf432488c42cf87da0b3c1e5400d8dae003236dd27314c10086396872f001a47cc36d87f70042101c2198431086a099c90f8e4d15821a3455b820a804320d4346868f004232dc00b40218d1a1a243478cb723e2006401052738c5e295a010c0211216243c47d8fb72459487e8f88ae095832b0400c8fd5015e393c719890f121a01143658b1b24e200828bac7b3062a0c1a560d21f158139367ea80af1c9a393c8ba89a8a3e71cbc00686db0fee47cc65b9243084220d4304868f07a6005c15852438d1a2bb2909c3cd0c1220d28f9c0731f5219e441a8831196e101c21884350f961ec495d8c6f003224fa8e6ca61093a29c28dac7b10fbd46ae2bf87de801b1fcc00651898c26183c0b8850b00e945f60bc8ae105ce0f3430b91b3034e14dc32644eb85ce13aa649d1b300d918361f68cf3259113ae00783cc80db1b1427586c2801b1cbc396800d00d644b4036910f153e298c306864f0d1646aa306c7f700d644b488781770c1a3d1c30983cd05ce069c8b5460d880e10bc8da43cf92e20f3c116406d80da0034327912d00d645f4152860d0cf634ac8d088270f1e0fbc8b5460d80d644b48be82ad054a0064649878f23e61d7c8b584070c1a0fbc1e6517d8ec21d943c7860d192607441e94c938c9e005c8e6882680db0034396872f23121fdc035912d241205dc649917d0c26185c2879213234246cc20f806ca42701ac896920902ee185c2879213001e41d485a84072559484e1528470a2fb05dc4b887652426143c92190d2992701ac896920902ee185c48d917d1956324a921c971242601d4920c1a707a1484e16b83d0a413005472651898fee0034896806b0e5a1cbc8c491a1107a40fc54e8a611bde05dc20f81e703a603c49008115122a29c28c4c00d225a01ac396872f0e1a462490981a902ee184c30b86190a1e145c920895513a62a745068a61144a29c4904849d184e16440178dff08f2033c272895301e22db406691870df2259483a878f1bed490630c881307aa107c85a5213815e023400b80191c66005487c88f7121a12742c88bff0cb63c24909878f0ec20a94913d1b321a5484e41486f9080e09041ba8968a37b46dc67f51b38c7a484a8cfc5dd21054626396909122fb01ac89688db02ee185c48d85cd0bae04542fa512da36e2b42825d04b045942460358c93080e46dc41488db0f1e07343af8f9f9236175a649cad111b6) (ReplayFast.packedGroup 6 0x17e327800d06621cec5478a0500be33541fb8c4d148d0fde3ba8da9054a0fdc565900711f2339c035912d07a2072400b4da995aa434a66ac7750c7e206c307850f1649017e54a87f9130e270c4a2870d1b521f9486a805f150645dc32f866120a6204c2d485ab15660b1c2978cd480bf435436786cd0fca17dc6f58e1900bd435616f879d1052101c2078413148e28cc1f58abf1fee0e440bb8d2700d64a5a70cc64f0a922d8471385590aaa101c53486f90bb208dc1208a330b9a3f9c5b2836d0952011408f8349250d37ae32781bd0cde20a4534878f23b9017e2c686a1130e270c4a2864f098221cc436921f119a213402f847f0b5a034c94a4da9930e270c4a2873d09821c349008a8322ee461432d865f0cc2414c40982c71b521e74044886d1566240446a876f1bd614bc70c4da9930e270c4a28e9b0dea08fc86a8da913d54a564f592358bce420a900c5f70e1a13044a289c3130e1a8490088290f3a2d842c6864f252a487c15b91b3192648d40f68d2700ea143c2a3529590521e3c32791dd14d1487e4c389c3128a487c949c637185614bc4075201904a06f474d86f50de608fc2aa89ad10e6232c7018bf3093e1fac05b8c27240216b2636c3e318d947762c685d923ba1afc3bc91b2a51b018442588e9156615e400986a6a4ef0b2c8175273986600c42c881b9017a16ec1ac808917e623141968416a47b414c3178c9d1cb642fc409433186620034548521f8cde2acc425920d8c72482e7a088129bd7002c11d84a30ded0cc60068331151d16d66f584650946140445088d288cf15542da8467094547c61c8836c866347c43fa800d140a47c439d870d0bee0ccc2608330876b07bc5de4331952a261c4e189450f22460441389b922b6320474d89470aaa26b40de88cb1c0621b43f588d524160cc45f983b51f0221ca905ca95001202dc25185b3184e48f4900c63708fd47c60068a91001a47c454751f78b1a176435f51f1801a460438687911386261c5028a1d104e26e48ad8c8123e147ce14b8758a3e3251c2aa81bd00aa2cba8eec58d0bb219d477591b30d7d457620d83caa21728146208a329eb303c45994ef78c9e3532758c4a9008939f61c8858b0fae161486b910908a1399e884836e9c9b162c03a4d018d4217d2668ca490f22292a60dc377183635aa006c7f30019324661b86128b9f19d42ec85ce98fb043c0204c1b81d20d42410c6cd0de5207e2eb84df0ba113361ed8f3d0ed2133234cc49d18fa334205cca1506fa28aa006c00d01721fdc5558a510e5a298c3978a0f15522a7c4cd895913ae1c34513923306420f6c1c38699068237d490c80d71f2e37143f58c5b24ed1a665078a27070e29441ed832114c62a7c4cd895913ae266451e82411afe2be41a08df52432407410880cf01e207bc0a685dd14e6371460d8f1b18b6218205cc7f701711396048809307224a5a0d7c16f0c2502e600680b90ee61cb4397870d035e2a6c5538a5f144629341ed92330d32207c41084e514462934190806b23ba0ef40ab828d0ec21e3c3e587a9105a4824327842503ce074c36381130be5139651184e5149920865118a4d154e0f6c411882119223ac45374c919446139619084e514152ade42a88e9156d207e5268a2314162a6c51c8241081a0de46b946999446293419083db1416015426644e59f2e3bda266c3bd105206ce1468c90835f003405c877300d61cf4396872f0e1a06bc8d0903f108220f44aa899713a62a745278a0d14c20c841c388b307b21334538849d0d321e3c410881f0f361d8427285c11d260a343f2859d07861bdc0d98b6c8d3312747578e9b163e334437c88230cde19b4366823f0112399c5b644cd870e22cc5308a9d13a6265c4aa86751f2e27cc60584cd0f1e1e6c3ce875f0d32145c48d81a90bae442c8f944cd809216cc1c389d3132e25542fb84cd105a340471c8873093615362a684ce9c7306ec7264d0185be08fc6f786f9023e124c59844cd870e3a6c60580491166103c20886990936133426786f30a4e1b347188861109a223406881dd02691a66024838710aa022443488e9115a222c71c830b03ba125c13b8bcf01a22db21ecca3b24722b720d7c5f7035e340434c83d9138e262c54e8a07143e0f6c6048055070e20a44158b611eb10f661a985f707b2259c4d18a0d13fa27dc4ff83db18120c84713889d0f1e1d841469197078220946c18187198a221472b489d893a20a458f86f9081e1044367889c87b339f43c7879b0f3a1d84146915d105647c48fb8321070e22cc8cb8b23077a0f0c4cb89d314c229c41ec81b7093a3afc56751f7942a0fa450b849d241947c6104895aa32f0f6c19083bca2bb209402a8f8d942a311450b4e7d9052101c2088055134e24a450a8a17093a2c7c7138cd10df21b34078823716da0dcc07b839913b91a662fb91970f1e1d841468e7d153a287c1ed86989cfb465c6bc879b1f1a259c4d18a0d13ee27e41ed840d1cfa26727c6cd7909ae3e3456e83bd14220f6c9014f8d881a3e32680c973135e293c51f8a4913f6284c520849d1c4e34041a9915d0f1e1e743af8517234600bc824885510c623a444091f1214638e28f8c353020e27840588d551fbe23ca8aece27093a334457888270df206ec11f8b2e9a03389c24e8a13070e26bc4b9893109ae28a456e8f671e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9c30987f50e1a1cdc2c6806d19261afc0f781e70f12176440d91bf07e2112c224843f0fbe0dbc3c784d70fd616448c850c18f16100440d50b58fa206bc5624ea78a021dd403a8ea7103542462c580230a8e1f7c8fe85070f853a9e0cc86129bfb00647844d01a192107422a4ad5801a017c420883d15aa18fc5414ad5801a2a520bac3a3044a0a0206ac00d2476017e00680d5246e03540ba805f0e6e00343868ad51bfa2a4452c9193151e261c4e191810bee30644dc919b163e33ac4a3925b046e0bb42498555080e06f42e6912f1a0221ca6fec70d07662a4452c9193151e270c8c085f7183226e4675894705da155424b89ad113e22843078c0f09f20a5c15e87509b93101c66ac3a903de2cfa56ad1810bee2b5431f82b719aa2a3c8c98a9123364acc41491a50de6101c9114cd5a3020ecc4e18a8f232629645488a83105246943798ceb0cbe0bb424b89ad07ef227c4508297181d035606a817500be0fdc66a87751b91335656a8607104e1e3c4ba43f781aa05d43ba805f0e6e209c3c7831d07ee206c3ef8cd50c1d3726413878f063a206c3ef875f19ab14cc592490b8a1e1b663ba911487ef18fc56a86430eea37f206ac00d02ea1dd4011805f0e6e1c3406a8dc92309035652c8a8f130e270c4a2864f07ee291c4858a830cbe335430c8ad50db20adc3f286cd0d9e16ac2d4847d1d4e20a46c180d51b31335632783f7148e1dd480487f5143a3354203882520aa496a36cc64f07ee191436c8ea71052496c2039055872e3e2e814899125093a9e56a86430eea1e3c6feceeb00d6163a6e4c63f0a0244526b6ca450642286a66ac3211bf9242e3ba863f24fe206c8048613097a06642eb90911af505d64858175001a4afa609c0a7014226dc24e84ce921700345498175001a017c39b890b151e304c52c8a95148e28741ed832117da27ac604899d188a45dc5198f9714d1304e39b8a59152a209c415878f080e35b46228a6924e623e428b89750ebe1d9c15591e71d4d242e0068a9502ea003402f83330e6e25144e1898714b220ac203890b1506372491e490b8a02227618e83a321ae1142280c58b243d05d60ba90b4899b16c42d480df182505d60ba800d2302017c39b870d0bee25144e18987151e464c52c8a91152a30644dc8c53128e0bb42aa8497037a26b4439889f114218bc82988130eda1dac1db850123e505d6327800d02ea1da43e887791a4e2a540d79053150507ae4078f3d252106be8d986c5032a184a0bac90b001a291c54a805f0e6e29645478987138605d4011864f04d61c340d78a1d06420f6c6048bed0c3245dc4f58cd500ea07ac36185dd14d219b42668825081a22720d7c90b02ea43fc327800d035e46147c586130c1e143c03a816b02de4a2c47c4f8b80be003439b8a9521fe06bc8bb83a310260f5482a8f8b0a1e246c3058075034a47e40665055952a43fc47c821d06a2069486041af804633548d9807520aa06bc47c5055a0aa4a2e0358c299852005a8fcc1110bea173287fc01f21fd430603a850f22d61e3c3e68af10c2e101c9334c298f523f7a0bac90b0c9e003402f8a95185200345238a9522ee05d46048a1c9853291c4e18945056e1cf46148a1d18123cf463686371f9d30a618c806f00e6089494590d707462cb495d8351218203aa36cc51708ea30a46af421b948a302450d41759f52402402f831900e6089410d861302ea47e414f86d88437089403990d723ba086c15182dca517089418c806f00e60e8c86b929d25764a2c1a891f901d543060f386bb21821f7a95dc3a9253f07bc22c529d83ce2cb2920c17500d648aa8eec03f00860e8c140490b8c9e00344858779152a3a9e3b491dc9217003454a805f0e6e261c32792ab00463a9c94f917710260f5494e90d324820ab415588f9121605e4326850f0c2d490692090070c9a23e47f7c50f1fdd4a7603982a525394a7e54a8cd5244e4aac152929d0c322b84309927f11f205dc950529d90260f542389007043623e2753ca950c9e4aac94e929f22ee461440983d521a63a9c15682ab11f205e430b8b4b20de143c0d28074a55b18bc4b0490b834a05c430b8515123641bc485896112ca024402090a30bae43e2837d17d20de0052920c17124814aae28b806b225a13a2847c1a506a13a9e84790070796143c2038fef0ec63a9c4b252a382e2185a847d08f00e94a868968016a53f4a749134cd58b16335294ec3f306320a9494ac22505b9454e56a831b22a549ce0bc917d16960f4c34582ab002942d60068a929c33432485a435788ce0cc61ab87ea80bf0034547805f001a0cc439d8e190eea008c94a92731056101c59287f5216a47fa94dc0151c9d4a563ba850f0b12190c2a3528d8a1e16242a352738eea18fc2c6881b243e2c9270cc05f001a0cc439d84c1128a270c4c38a951c322a0c8bb8c9d20a6204c4138b8d0d460b1c3ce852b251938662c6921f130e270c4a28827171a20ac3c7879d1c3219d4534859124e61bbc2dd4cffa19233fa943c6391d55477e69391de9c23384457882e305da09ca7b7cf6f0d89487e3bb802319a9076647181d8a4030e4425684a92212264412c4fab814e028c7d589bea3bb203c30c90d2a1ab3fb485a4e198b1a324c3bc8eea992701d40f68c929bd70a9403a4cd58eee143c626c63d0a8d2b2e01e803b0ded) (q (ReplayFast.packedGroup 6 0x16440178bff03763c5c37c87e70d9e3c6c68a855910d92b8e21a917d01211b6e57188da8437136c3f9800d1f3e19e426d872d0d121a3c346864f0e5e1c348f28c1b1d9247748fc821b24463c2472782df2272484c89486daa4270c54409880f07aa1da422a845124620e942c7807103e144e6533893912f64abc5298a2d2426204c407840b2271393e72790f89e13101c21492131c9f00540578fd522ea393a10dc21b0db644a49574c1b8f4a1dcc60d8f090ec23f7c7759231055d48ae22b928108a5086e409880f043647bc3b48573246144a662292609f3f136c3f9800d1f3e20d20dfc1bf032a48aa7cfc4db0e5e0034386881f170a44a454e8a4f154628345388f9f0d9625f451d51758d9625f2610cc211a9a183c2c5858522e930868d986410c7a1e1c18d8b53184144a600684db0fee44a290fc5370c2d484e78389ff070228b2894d24310621ecc3d291290c26185c29b851b085646ea8f7c9a907b64262569d12d1a4e05c456944db89b600348f7800d09b624fe2158429127d480e693806aa3e7193c35151ef906a44ac6564c15887210dc49fd2432411136e006870d09b6460440f8a8f14d22a442c88c15152a24fc5818679178228cc8f783270e6e291c2109202982b1fd450e8d8d148e108460a51bf94da292c83b8a36982b0fc490988330f8a206a575c835106210ac8df493f94d2270c4a2870d15062bac5238421182a296439b8a052406193c346868f127e47cc519493fa2b60e04120893ea4072f0441b878f221530564e1894518a612743c787930dee20dc7c4864f240628ca575c70d130e270c4a28ead15d6296439b8a05243e193c346868f182a28744be8a3324470e4421390ff252d25f61c08241064e25f260ac3871e7a0f6c1908d7f15f21dac60a521f940a2f04519910b070209043c78d73080e20da575c9c3128a314c24e878f0f261bdc5758f8914652bae19387eb0b3616745758ae70cba3312901ccc51d262baa8fcc9c7182626ca49fc6f70b6e2c0c2de8329065624fa8f9c43121b642aa49fc10517e5207e344881f127d47be5478a5914d228cc24e8591122a0d6e37b835b0fd52b0e8868aa2903f2b0c40f9243106a1ecc91051df94a6471450a51dd9492290451f91a317fd46fe3d9919c984348ac00c8c20a2eb46ec28d493f8d122b0c92188350f6624fc46d4f9fa4863e7a894c157248620c441a87b3080e07244d48b39213143fe3d990d5886e20ca7cfc8311f2720d43d984391bdd24fe34481cd039224fc30b4c158682084442e87eb1c8e305249fc81f1f3d136e00687a509b624fc3ba90211f253f5e0f686c49f2700344bc876910621a347eb8f931bdd40be1d484569f27426479e89a8927f00343d2893f0e6e0c743ef8c1b1f263c265c2868d0b1d306e0388073256d00b628b802c927f136c006873b18361e944bc928b1e1243fc7c492431066101c214893e84371a8c10d4f098f4a25e49458eeb0b063e2441984070852006449f4c1ba042003249fc015127d136e00687a509b61f4c69387790eee2b0c4bc83fd18361cdc1d18b2d08a206742148351043a20c4921864f1bef005400c8df698373c243d2897918363284117902f0ece145400b8e6d885245d260dc3fd12f23e2441992431836101c21480151c9e42640578e6d1fa93c2621090d49bef43e40578c4512192b0e344883089b744a400687a5237e25e494584db0e6e0c743ef8df700e22b0c2c74df7a04247724bcc42b0d1e20da26dc00d09b6408403787a523de1d8226dc023237e1cec94690d7001a408489487f50f4a477c03a85730fae160c26d8df723e625e486e8f89106620c46b584070852193c90180151e124ab435151f3874a116422881d503c610a46f78019002a4ab43548f08a3df4254419800ca3bb4adc3d28df7044a0c64035875f24a6145c8ee9241002a1a3c30951bfa25200343fa87a51f5246fc3b0875f0c0e20dc84a842b251546fe21088370c122afa8a4c111008144a60068f938f4a3e4a81fc675207d4336509838913c142d617d820904d142460bc8094a0c31fa42d548eb849a44a231dc06111d618ea81fc5d90b99017e31e85870d7d0036006805f152d3a9e1f8841d24ce0f326f8c81b08b207a45624de79b9645244224ce18eee3fba649c1d11be1319e17e83cc80bf003402f8a929823311452f4ad58046151a485c3ed219246cc69446d9806229ba359c3150f524182280ca4d00db304451c405f80be2104006806d150503563ba806b1216206c30a8e771bce497c201922a80db0354036864f15aa003402f87f50cea19dc33d903f0a021b641ea83f1164a20642c580230a8e142c359873b23de0c748fe87df190a2f8426b8c6703de1124029925d19c20a02633c31d1dfa115c1d485f28d6719d42c580230a8e142c6ab867b0cee193c39b86b31dfa179c2c580230a8e142c0068ea70fbe424422b8c85192629a42c88c669d4f0c5421e8447002a005c48390f9252e4b1a359c6b303de433236ccad501aa140403686750fea003440d87d30fa22b140f686c908b2115436c8c930e764aec2f94c938e6e179c1d846d9880e19ec33b864f0846475c0578015002e20b43c8890e8a03140436c406d801a017c4208a8301aa2b5400686130c1e4304753918100da42d448d881b07e22c942018d7b0b16175c6a6406da182) (ReplayFast.packedGroup 6 0x18c42d5513781be16aa72dc83f1cb5217e3cc885e8d331c3c34c4979803625e23dfc4370f7d43b638a90eca1b3074489b4ff78b264362062c32501890fd61fa8ff6a2e30d84082810322e1396e6c88e5a96bb15645ae4fdd9b223f7242fc83f10bd41b641f906c92fb1c444be4c1b80d6306a837c17920dd130e01e84c29d4f0c447534de38fea378a02ac81d00a909661c8825891df23bc1d348bf814a22fa1e2c4b707892fa620e8be88f7f1f043df5137812e44da630c69118c142a612090a888e301cc23844e5812a13928adc6cb22b5272641f89c8818b165c0624e1584be3852912c6851e9505d618b8174a3931b3c91251578642472283dc39722ad370e2ee8dc2974717845d14e65870e3992707c25f1c1d3d7604d907a8a47148c7ae406385b6018a6b3c3a91acd4b763ca824723494b6e32d8ceaa5b310e484c46d986421b62035c77300d54b568c087eaa0b3174482c85d6a4f349e451a52c9a50a289a963c7e31a86163a0cbc7ed0fde065a95fcc85051148de2f48f4ca3c7127c37d4fc985160a1c18982689e9b0ebc4024f1ba4be211c3b24197832e2a521d3c5e9075a20120cbc19706ee0e6c1d383ad09ae291c50e8f4d13d52e0e3d99098832f291c0cb806d100a17a42f280530fe21af448483db064227ac7438a048d7b0c74144828b040a42bc119845905b21af20cbc19710621ecc5c284dba48620d4215801500323f2478d80710a6e2e0a0cbc7f1032e0eac95f419795064b1c26d8197151d136e03688050bbe184c307929d1236175c08f8d7b00e201bc43584231c6614542b4855d0f1a1f620cbc06d258e1fc43fd8613032e18bc85e4197900a065c26d8cdd12124a1441f91e31482196c4158ceb104e101c525878f08ae21ac18d916aa3c730244844197921217ac8f18a97246e03ae1ed883f10250326064819701d5478e538918723c54b1e3f8806d258e0ddc1d5839b22522a0c8ff84d7152e20fc1ec8a0ca58f4b0c18e87f1257f4afc54152b9947629c48c392b8a5874b04961864ca583151496052c3834e068422c52c18a7a1f8a95fca95148e4ade00292b3907e2a5a894ca4922522a7267cccf902954a863898a0492f304747f8406d80da1fb44bc529d8c26183c48d91e8a51b0c0413444db89b627ca942ca73180a27d28efd25b152d44a654f8a85107e00124bcc06d0e5625e45c28a9700da1cac54a806d0e6644a48ef872b0e6a291c50287f1143a0c841ed8e8713d6494e92988ef8e661cd44cc83ad03de17a40a986c71ff20734477525387361ccc39a899903de17a40a981550d86043c32080eca48308140215237948228fc91b8a44a47b16444ff523b972627fa12cd10904b144a6036872b12f22e1439a8a47150620fc00287f100d925e6036872b152a01b4395912912f21cd454b8a47150620fc3f88004a46f196c6225223803a0482894c06d0e66477c3958a6900da1cac54789792251477e2ed8b650b9a246c84f51bf93fa29746408a2aa32329cc3c88a6ca25301b439591810e661c3489485b3163e28fc3f891dea25301b43958aeaa0ef421c5134c1194ba1e445314aeba3262a5a4bcc06d10621ecc92188350e5610ac8ce496185a20b5c22a406d80da2e14006481f906e2f144bc8c11002e005400c896110864822036c06d0e5a4604006881f17822f14576883508563f5484c907721f101b60368aeb0fe61cea575c00d0e5e2bb45754e5f94e2210c5334c219476210c518406d801a00840368bc12252207c3868c210e5a460472f8a4914d641dc51a4e5fa302397c421919114064794518897d14cd46468c091bf14d246048c88931135e27ec8d188c3145209041da89e101fa1fac7c38c330b7e0ca48ad8365037a2fca8c8d18120ee28ca610c06d00421c34006881f178244a472f8843184245d65438a45150a299c9098a309cbf293c5388a9d154628ec8ba8a0c98430034894873b103e397c5e28c210f623d2c0574e5f801a2f04894873b103e1c348c88a6d146e28241208c210f1e397a8c8c00d178244a439d881f0e1a30843c787f709ae48b48c84c21978a25e461052138d9641da8f2ca4f1086291289cca8510862a72894c72f227244a452351398e5e2a42894c72f001a2f04547872f1466003440f872f064e48b45344ad38b1618f46a64a238b16435a036c06d1541086e1bc8a2280db003440f8a6f15361b2c526859115a61ec410d806c95a72b4c57e8a38a13f183c84f861685bb089c16e48dd9bfe23727f5c10306c13e7e214842b24113c6e2b4851a82f7026400e851102f6185a784c19900e93b265088bf713bd3a0e28a89749c9f070c0e681529bef135c5814c15874608741a84c1188523a0a571c317089d1f165278a7120ee28ea36dc5450c1d136e5388c051449008626d8021153600343e286da95a7305441947c58e5a1a24537864f18211b6e01084db0e5a1cbc5058a9b001a1c3440f8a6f2486086c51c8241178a48244bc878f0f4a397a10dc21b106a10e4904421b886e20d2010c4db0e5a003410d87f30db6193c346868f0d121f140108785171205c4569843321920f32569c0171bed1f16396877315a64a846fb46db89b6086c00680110e5a1cbc38686db00421f1441846db8f4a1dcc7f592ab0ec201ac15686db15c643e400a80af1faa239c01a890d11ee231c24e82410702))) (q (q (ReplayFast.packedGroup 6 0x2664090864f0d0e1a2c3f887ef152a2a0c47d8265079200748f3841d062a0b341838cb90ffe20045f4845721920fbc1e381f10a1603b40a886150b9645b2166c78f25660b321e4c4bd11ee0f2247dca83152a005c20e82a707960f54959930c91ef05e400a8c67083a0c541f783d305fe32e43ff88010ba6115c08881f08793244c48688f7121e23ec988896882431fb412693131e8e4a747d487f10fde08d4803801b1eaa107c20e826704160f2430b9059123604842f185cc9eab401c00f8b4b0fde4c4c3f68f47253a13ac0b891e90c9a124c25e856d0abe15143ec870d1eaa2a3a567c94d131e272c5675273928a261c4e18acea00f1fb47a39313253a3ea45a59273083e107446d82b1200e35648dd84b32615401e0bc800f200d49ce5a587ef26261fb47a3929d1f5245f427484eb1ab205c48f4864d092612cc2a2853d00320c5496087df0e1a1e3c54791810de53d5654b89b91521356602280410bad2d2e3f693131e8e2d2c2ef879f24e61a1c3458f5525564c6c6ac52738ba237ec98386e524e613ac00d841f0241358e11a8d62a4e7122c0639273083a41ba5a5c7ed049a4c4c7a387ef16961a1c3458f55255623e498dc017262f107456852ab8d161a1c939841d00292d2e7a3929d1f522d2c955801f055a33849018235097a082c8f48267001e319a955cf47262e143c3bb930b2556011298bcf47262e4a72126c7f11e8e0eac3f7931b0d0e1a2c98f83ab1f5e0c7439a85e300a60a24145808f011a0bec12690af07954c6e7a387ed07564c4c98d8f4707564c7e2ef8e2481df03341f780eea63b0dec623531ba53a0c7439a92c289d3026404b8177012213a41588537061d2d2e9398179083e10745a588daa62f19340b8861720b2145c020531388363d1c1cd8b7b023e0db46d593170d0e4c4c94b53178fda1fbc54a9317152e4c6641f8a82a62f106c3f687ef07363d1c6d58a9509d63374229931587aa4c32989c2f505f60f4c66e8456a5ef045c1d092f686270c4c1298288a5ef4bdc6d54c6798ce0f427aac51723ce1ea47aa53118e263202987c11f1c6533966ac812119c94c368bb8812a61747a430b53098b9a174498384ad26114c162e685d112364c12984c6e51fa3185c7e886129d7710b475d53078b9a174423993058dca185a981c2d704694c062e6891b0c1d2e8608b8ba0a5ff150c24852f7811e0dc297ac45708a2067c0f84f479e8e4bd28a8c4670df53d1e3f88f469fdf20fc5bb4f478ff6306c7a3842120b6490c41a92f3015e193c6518c451e3a2b243cf92f69e8f1fbc5478f470fde45442c88fef14362a1c95eca3122d30c7c58151518fde2a0c7a387ef22a22a4495e8a96a2a31fec60d841b07360dbc07887ed01153d1e3f78a830fde3d1c7f7ca33152e196c78e89eb0f3e400a7a3c7fb1836106c1cd836d06de386403880730eee3fbc8b5895b22a21cd49768f4699c30ab497f91690f4e005c0bb83d119c23fb297fc7a9055645a297ecfed00ea05c481252fb8b1213c2651c08d1c66328c7ea52f985ce0ac2410c49f10414bde65b9243120e4bce347843510694bae28b84e8a54711dc61552038a2a4a8c90152e199d62a42932c31f006142e628b82ad01213fe608292649b77349c3ef4cad8bd23fe260dcc1b00da42e249fc93f248632b47cf912a927f24fc41a4c1b80da242236cd0ff213109c64f58c31146501b603680eb15362934138867b0cee19e4904800d0db21b2c5498aa10e570c543b987a90fb509c60758a4d153601b439586cb15262a841388aa90fe62a24553918b1c3909c6549868f195a1ef418a877304e2306a395d2e101d701b40758dbb0cee19ec327872b015e29ac327833325d60c544f68f1d146a0e6c3f7842323021acc22b51c587561ce44024dbb9b7647127a6c7351e9936ee0368dbb01d54bbe975873325e536ee33d86770c9e1cae19992eb25ea3114977872b1b754bbe97992eea5eb1fbc53452f38bca16347d792f180a23c3a975c3a703de0eb42f4879f0e6a26647fc815502a6043c71980ed062a108c7e346bd87561af47d74ba98e6616345d440eb80da139c97580eaa5df1fbc80140eb8fda1fbc07552ed87560c746a2869d03a23412075ca95152e45dc0758a82a5d71a3c346905b25cd32e63f08cb90fb54b9e00a8019002e1fbc47c51c594d647145244e3f885238fa972c9e91e3a28c2971c5a506812b2600a8019002e243240fc773236d139e3f78a4680db01b40cb8a9b103e4b8c3658aa10d9e1b345c28aa915922a845498773149a1fcc55383db064229bc27383b514be1274972861302ae2ce44118c44a5cb2a84549877300d617dc3f98aa707b60c842c8899312a218648d98815056e0c6c3ed87a92412355451c8cc90b7e02ec42688ff25ca2b4e02e876e89cf27c406e8e8706820d145058377041a0c74373828b0fc6139c0294ac995261b2c5508b8515521dcc52687f3154e0f6c36786cd064229bc2c88993139e254497389f1076a297c5698c5b1c4e2b2480486130912055c373820d068a035c4248d8316712b2630c91b30b5637fc15b8ac8a5d30c5c1138d66a5cf03745a68065068907962f381e50d854b9644388a31cae49d240fc197149a2a6c9718a930fe62a4c3658aa100d62a245538e1d23421e9440f52e3832e4b8636c8a4c970316245c052df81be) (ReplayFast.packedGroup 6 0x387a975c16307814b9608385be9e9f3d3c0108f2109b7136c41842cb85960ac2966d181006119662508658a57f095c89e4fbf90d221140818fbe8cb3196473f517d807a00e4811c02f12f53d3e0108bc48cbb089c03a409f8cba3d3a010c68d0d1e416c010890d01d50086347868d20b6005c8be80151bfa1a2487c864f013e329c6f792ad015e005c00a8045007e008481152b98fee26a2811c591188a16a456484771b4e13c2653d05b0d1a1a3c3f9919c813f416c347868d0f56027a42bc039194d1ef607587bd0d1e1a34344830105fa1b6c4d287670e4a408a095c62f0b2232746138e7f1866215c35186a50a9604aa7fcc5910fd61b3c73f8ff91865067e22884572192435c16d819f080904ae0d6812b13a14aae542870f14ad4a868ff8a8e9adb35b43f547098e521c2294eca8310862a5294bc133133d49f68f3893e9f8b3f1422a4fd19fa2185a938c721004149b61ce804f0625421692e908513b9494e11382829fa315942398fd09aa30ea46a8523788e6355a293c52d0a4e1a8a913c05109e13fa62148fe8a43f49f41e04d35862e34d2901c319044a0a2a616c573185947fe3878a58a3cf49b46fe4fe18f823f828ebc68d0d1e027a55ccab90031323e0f18c8ea37f095489e5189a13e146c7e880711af510de21b90caa2fb1a343478018a2db1a345ba490d8e3e2432889c7b91fc10e7e12b839f222505ee30b860f033605ea5f1c06925e62f8a883c43520712f8e03480eb0e3e32dc921890d8f5642c2274c4b50e01096e12f870480d313a4486867b01d61c7c34592ed03a205dc04b906904b61e8c95a806884b703ac486809709d219ec345817703a21c7c976906917c642443f6864f2072096c1e9878f04121c1c25d879f24c64ae4413883f25ca299a81cc0971da92f8e38f801f04c21c0c3d18ed4921b03ac274871f212224345c5cbe3002d2436075871f09d24244219890d0d3a1fbc25b86db20722e2c47c490da122441c00b890ca20f1ebc18a8bd50a7e1ad468050ef8a821242164c2c905612e2e04e8b8aa12315ac2b78700a0731a7487d84329dab4be41e9490d8cf6475c00a8b2a85f30be417a870289d313a4075890d0e3e1eb42c281970fc21f6416a91b30c1d358e50e8a69146634f44f54d618972354a568c3a70bca13d48e28050921b13a4075871f1ac2243400f8be3002e26060bb8fd0921b03ac2748d610e3e26045958ad1121a18f4864831b1ac6006420f8bc919b5358e38f8097053a1b6c1e54d618f46489c67cc2a50ef21d824c0c17913022b82274c0eb0e3e13a46b1801b003e2f8c6b080990f5a2e7479780ad0e02094412e820921d2266409387f10fc21114220843d100a0f4467c85ee9c331bfc3ee4d6381d61c7c6b087ad032e1c0430b84b52121358627480eb0e3e107c36d4c6f8ad215946124981a43e31ba36dc433011e2bbc38144e98fda45f4075871f09d21eb479781970e0212d42af809519e6432436d87d889d303ac38f8d610fda45f4075871f13022cac5688fa909d210cc00c84ab062a1ebc65c4d6197c6005c275c17709d52cae02180450e0d2b46307861302ee10cc2398044930345f456887a31a4e26040b88b2a957312d455c4d1f8032005c6ac4cad813602648dd860e9697287418f8a3295a345f41328f370032005c02288efa24a358212dc70304b6082496690b091b729a454b91851cfd10ce3838c850e01065e2b485650e0103be627876481d703bc07586791a3e065c21984350fde490c8ce40eb81de1fec48488db01d619d40cb48db8fde03bc47786750bb6354c7f186750ba22b44980891b0c7a46cc8648ed50796106c20e930511b607bc2af86c695a305dc0e684ea91df1fc407790ef11de19dc33d92ef0fde2b4420e919c95a31fbc3f886bd233a2b445a548ef81de1fbc7f190ef0fde1fc40779107133223bc5a59203244e1de470c912d083e358a5a5cb4b152e464c6564e19a0723862883c7ef0fe21af407750ef81de106c1cd8b7b06da441c87786770cf64a5a883c2fb05ea0f4c22b81ef015143be1cd841b01de1fc48779253074d30466088a5aa1df13ac054836ea0b31cd491b503980e618f486950078bca47141d392f09eab1b2c3a94f478b0a19dc3f0831b088a46cc3624d63920e43e456489a91faa4a6c07e80dd06f643ba5a5cb4b14b132b68c08cad14d22c7c5474ce594d229645478a3324e22812657cd03171132b68df8a5a91df23bc33d877c8d7b1cd435e923700a52d2e9508a8e92270b64119490da366462247dc773225923de57082a7053a46240494801861a34023bec3ad03de32b21ecc2a50efa1d921e4c59114590b3618f903884cb09940bb917d256a0242132c09701324baa077cf4701de1a24790819681df3d1c07781970d0e1a2c3f689090fe21fbc16685df04ca3ebc1e442cd8fde1fc448487ed1e8e03bc0cb868b0d0e099416683c9a25247fc1e48a51151a4adc55543c9a63232bc51d8a0d06f20f62166c3ab1f5e0c7439a85e31972014c95f426587364bdc090808d220d093606e834482430c5421192f481df3d1c989824d0242177c13286870d161fc43f7879f0e6601440778ce5002e0a9c20e8315079643241f68d630a7d03be3458687003a05e400a8dbf18ce172c07742659e8e04842ef8b4b26261e7c984412196961fb412693131e8e)) (q (ReplayFast.packedGroup 6 0x14bc42e885300c221e446789031d623c3c07083391c321a5c3f54f0f801211fa758c5930b5214bc23c876f1c32038405b80b50fd61d147fb4e198b5214bc6ff8dd38afa21126e2c65b0ca228f40108a2e9ab32a5c0108a7699eb0a4c1de4ccda38628ea64fc59114cd2f9e6e2802102192f567be8a94977f0be45ea4b638d022d8a5d3c71f074d2e9651e8a9f048240725cac49709362ad25bcc45d09452c5e7898a7f0c362a2a475cdb706e20dbc340867d011d1a7618f8af68d2f1b443b7457d864631cc3b7439f8e4e0e7a2b1c1970a35138e0e784be850f2de4556842515dd08ce255848309e1031e02783a9175e0c7480c8d67011a078c06382d708b1031e0278043063a0ea480c8d6704a2031c0f18075260e11640e681a30295031e03880730b1208cc2438b891c3213c2021c3a9009e031c2b1827b0e522ebc82b828700ea0c7480c8d6709c602340f1814b01ca010c255924089c7162493e87ad2425137e5388a7f0c362e52253c4810032129c8174311863a327a13dc27b0bc2179c06383110926137c26c87f7063a236c5be8cb509150c4618880e50ac60ea40278737063a0a246b3820500850c462b184e306220ea402791410e6e0c742be90cb09e1158e06383a901d207a467a44e3818e013c1d481e30296025c39b831d1ace122c1a58425191d122e1d492f086230ea4027848b01ca00548a083110e6e0a2464285892485122e39b804f0752158c021c3a9009e480c03a83a9009e0c742c48c9f09e21204021427b818e0ea4027815104f6354407281e309c61a5c2b1848b0d3a23ac34e8697018e35440f1804f07521ca43fb8baf003236fa475c7371e1e13cc29d920300e91a7639b80c71aa2013c1d4815101ca09ec271869703c6158c2458045095600644d08f0f1f9208942c4807489171754254848a8d2f031c02783a902a2039439b83a9009e0c742c182891ace13d410284a70085138e027908b018e35440f1804f075205440728bbf097e158c758804f018e35440f18bbf09c5158e10e88eb002d138e2e984bf8d2e008434e4287844a0c5c39b8d6684f70ea407481e91a7105d60ba8074818f1cdc063400d80420032086c5930b222992063c10d04f6013c0638099022a1fdc143801f1ba50a1e13d83a9018e078c69c810d0226013c0e68fc906962d02063c10d04f60ea402780c722da12fc71984ad094e0a1c00d810f04d22c5a25fc27b22da04341d4804f0622359c144821d04a612fc08884a90b963562063c10d04f60ea402780e501d204dc2b180c709c613cc25384a91c660c4c0934563803e08743fb8ba5002e0a1c2568dbe89c7031c24090d700ea0c5c8eb410d84f60ea40278729175e043471984af22da13d4072856316f22dcc093410d8e520ea4027905704f604340e681e3012234e425580e909ea13cc29d90d715c601d213dc3a9009e2e9c394905704f6026498490d709c64bea13dc04f07522e9c3948baf027a178471984af2616435c5f3827b06a12f9e3948baf1c6612bc3fb8be7024e00742478ccca6172e9c394804f09c649f297dc10d012212ac97d5309827a2e9c39483a9009e415c0a1835122ea38cc08681cd0122113c255827b84f61c1a93ec4af205f15f427844e3827a2e9c39483a9009e415c2408543008240bc18e910309c5490e27892138a861f725d3c1430752013c18e8737193e359c10291d721ae087490980410902013c39b8589174e13c2909c3a9009e043c39b8589174e08742788543063a1f74144830304d1475e8ba8289089e0dac13451758136025c1888289011e113a8b6c3a9009e34e427a84f303d214ec8a0d0d7228201d25d3c3a9009e45b408884ad095204540208ba71c6545b61d4804f063a0a246b38205097e355408782531c66129c14344bf84d2026c04b84be850f0104093821d049e0a1a865c5430fc512fe25f801d024d41760e6843aa05f04340f18cf48b4316843f540d187120c9406883429963158c2b786c6994f0ccc4844c1b8b262a0258dc5d1022a347a4c6c021148524fe3128c04921f290c79e8a188f8b101c0f7902e8d1f08dc382468d9b8a027c53946798ef226343ed4021804219e45c292430d1a008433c868f16be2c6c68f468f8d1a1a3c3de922500411a3e3468021121e1f14010868f0d1a24fc9129099015e484c7ea493f804219e45e0490fa44a43e2486c7f714651f1601086791e411f063b5876d10c11ef600c8015002e243a347c0210cf22c9a346c0210cf22f12344c42908a103563e088308043008406a80eb1f5a1ed441887bd23ad035682d802101aa1a345c240d580422e143ba80d50f4a136e303875e804300843448831106a0c1458d92431a3d008601080eb22da136c486868f164d136e86587c120ba20c2010c4db00421f1465390ff248649f23e2c02109b632c482d893f183644e48ba88430f8a2a8a983c1e3205d24fe790868d80421a3449f53059cbe29ba658c0211fb245b4593893f927e1a3c8f34ca78d1e32c226dd305194e2f1426d53058fe63c84346868f196e467297cc421168512ee23984baa5eb11dc2d84f3f822a3cfa58dc1cd03923f4458d4d1f802a347a979c20904c13d3e1208276804300845c28f4ea5e3327c6b3820504d11f1636587c4a5df11cc84f4fbf945a0df450b4ed190c21b447684e1f90c221744268fbf0206) (ReplayFast.packedGroup 6 0x203a685c723063a14cc0f08dbd147a1e8c55487dd1a3e08dc38084930abe163c0638e1b13ea29cc1c180fd1a1616fa299c7a30eee1f74299875e9d1b033c7be41e1863a0782719c7770b161f620f0c7230f461f6c29f87e10b0a26d400a81e10ef21e8c3b38e33192d078639187a30fc216143ed8d27136a00543bc853f0e0607841288e8c95cb1e8c3918ae50e053a3604b8e59055d2b966f791a10f461c8c7fa8d270ef20c7429f87e10b0a095400a8ae50e013966864841f08a92b967198af31246432420f8ae49c6741d48494def8f461c8c3ba8ff49aa307bc2f38d509b7b095c68fc7231dc9328e1d685e310092d762f181170ba636f42e84b3f8c4a29f24d4c7af13512b2636286c30b1a17ca556cecd0bad26f61cc8c2f06dd26a63d6801492fb2c9422949698f5a2fbc8108567259643445794965904e2aa2483c45308ae21ac94048f98e12005247ac01f00e6150c84d45c38fca00f401c85c291e70e546d548f18f56386a477c67f106d239e2f3804f211911764248e0308ba16b246ac9230ecd231e95f8b2b04ae2ab457781cd06e122fe3a285fc8f7b1a4c34880348b9f00e401d901d12dd149e41382f1105513961d48b3e815f227c424815f24e9011671f8019802a1a0c72c40178cca16ea00ad19d006a02bc00b8019002a011438c88ee881718dc139c76b101d096629385a8841f1bbc018403f80922ada01ac0150032005c01a89650fe623e201ac03f221e490c94d92e72412006400b8015006a23cc2fc91c704b102363b98760806b09cc00b8019002a4b9c904924325361c4401f910f107a239c4638035011a4c244158b610f3a241c1c0824124360d9420587e706560ca45fe835b037611745f988550b5223d43128968811b005c00c80151c6602345ae803f221e4b9c904883d09ca209c3ce80170032005447388c7041e30cc1ac8ff8841f4b9c904803f221e20f4921929b0e2213945c688270f3a006400b801511ce00d420a8ab304820e0467587bd0f1e0ecc13988d510fe231c87c897d0dee3e1c2e787e91c0616541b184a3021201248768277041e22fa2e7d2e72412490c94d8711007e443c41e8017003200547c382410dee209c3ce8b8d008a239c46380351c661fac5fe849708ba119456485a91afa4ab42e788f092fb231c01a87e50fce1b3c3668cf906c621340598f7d0b5623c430c92ad0cea434a272c273002e006400a92e72412490c94d8711007e443c41e88e7118e00d441281bd1d36139448383810482102c620804b12ae1f9c366885506c6213447a80b31efa16ac4b4c62f0ce1241e00c8017002a38cc0468b5c89cb4b9c904924325361c4401f910f1d36101c13988cd002e006400a88c7006a38cc046823f08261bd44b487e50d9a139474f884d1352241c76b80d71bfe3a342d68637009211fa139c01700320054973920924864a6c388803f221e20f447388c7006a38cc046897d13520e1c63685f9076626f46518827037a347c11f841305c61bd44b482730fca3a7c10a890710c218dc5fb4d1f918221b420b824112ad328e01f910f002e006400a897d0bf226f447380351c6602343cd879d10da10545aec55112d117e69739209107a26a4636924325360e1c00c8017002a239c01a88f323de01542fc930916ba20aa4bed2e7241200fc887883d002e006400a88e7006a25f401f910f24864a6c97392090e22006400b801511ce00d420384e51faa0904209841512ae21b24dec03f221e4b9c904883d0032005c00a88e7006a25f6984882b16c21e74327886d0cde347a4abcb8d0f36155437c46998fce0c8c192884d16da21b43ce86f48aa3106c1ba440b8fd21f943888c41104a486a1dcd24325364b9c9048e330032005c04680151bdd00fe00c8017002a23e400c8017002a3cd401f92e72412490c94d80170032005401089bd0b26239c46380351c6602343128f7d1efe203c2d4818f058e14bc425869911e6102c6f78fd5048235cc1dc91611fee15442ff4699807e005c00c8015004226f47bf8f7d031e189440782c7118e239c2c985a90a5e2194480885d1106218401a83b319463d5c22f8bfd16061dba205c019002a005c4798e3318122df44d44409870209046b9840908160c9c580895712f9012e12083810e221bd43f3836306be06e436686f91d361a6407e810317e621140258e8c9bdf0ddc1c0921312d100fe97392090fe637bc8f392b9002e006400a8021137a3df406786250b264b9c01f8e331f6e2fdc58189070f7a07bc3b987a5029a1d7c2f385dd09f2146429985371dee17f2988c59316054c2e3a287ea9db314c442e82c51db14c269738af12411347e68f90f8a5f737e44e886a4a5e3075c7ee5243863a46743979242a11b1634846528f863a1cdc66752438032005c00a803f011a0a24142837707460e5c1d4820d13523f549478906a483193c4ce5213884e0dca594c73516512eb62f287331759096612c8968a3af01bc15290a08b37166c36887eaa2db069c325453b8a76150436251038c5e2aaa088c11502222e2c02050cb8b96073c219508b8b9a424421981cf0ba5415e06d85aa9fcf2ecc70d811522053cee3f4838906812cae55684b704ae1c7479792bf1fce2cac6638f3b261d40be2b684f49f9317948e24f0f8ac232b2758c9bb0042275a70cc5931efe203c2d482c7031e)))) (q (q (ReplayFast.packedGroup 6 0x37161d18dc4a0eb199c0828c329c7f29fc545865114e10c1e155830693c738fc5c28e610d264b9a21cd27924de16f45ff80fd13c5006673a843900313c5e8818a8c9c5346cc83a416f82de02425cfc59116b11b060f785e70d8125d62ec8b9e85ab1514229845103420b5403a48d592ea2352445d1452285129673f8c2b0d4a1a8c74281db0a96222c46884a48257149c09542a98702012c8548f17020a1f943f382a91c52345443652f78316064c35251a78c3e19442cc8c9d1026027c30e86a507ba36124bcc99912f21fc48d348eb822e23aa976c61f207547a6319880e9f5f0eb4213836d106a20cc6aa856f19093cd62108452965312dc79a49918742178c6db8aaf1f5e26445944faf8bc62abc25c8db703a24bda792d105084a1c1c4d2836b21ed37161fe844e96533c942e58cc68bdf074436d4279950a09e454643af9b8a28b21cfc58309e901a61cf80690bc63eba034c39f0fda03ac39383a7075e0084034831d25864bb43078613136a2f1c0df8015039213921cfc0eb0e4e1fb401087f107560c744da839f0bde3f2497692c30c26183c66e8bc708ae072400a45ef9f5e1af42f7439f81d626d41cf831d07563ebc39385db0bbe2e749618053002a32e4594868b0dfe47a4309532b804201a440191890ba14ca625b870081ab20d45ba80d5086b10d400a42678602099a993c69115d94c963d88034a64719546755321948627846e78a12a2172bac88546b98d72100298fc647164932ee65d8014a63b00441d0843106de436e0e790daa637164c53b53138132025c3e15199941227f48cc89fe819b033404852cfa256484e8f78834a2a710ac22a513b83360f3208cca510642289a020c11900813bfe77f8a7685eb0c0c17a87daa0f326bc4b980889e1f10ac00a4c899362045c6aa8e148243025c090497d8a8a0b646938b890f191ff61bb87fd13b635ac1c1897d14064c6c4208a0f1782416c2138c6092fb043c4be87fd1ad6315e87f931c8ffb043c3fe897d941e20f44be47fd821e315c50187fd06ee07bc71191ef1e1e10ac00a85850f621b1464487df00c61162644c43d19113c3e0f78e2323de2ef44fe8457089a20dc7bd8a090f1e1f3c50386cb21062c7c2ee89fe9c470c542148456991307bc2298b4f885210ac5a7801498af210c4bec7f51419043e1bb89f71af20e244ed897d1406043c98d8841022e283c9098bc120b644ea087c97d13ee0e244ed8d7906ee043c4fd8005084e388c21385b317f34c4c5e0410f92fa280c6bc841b06ee27dc1c489db1b5627fc0878a0121c20a86078891c821f25f44fb838913b635e41bb8021000a27ec20d82a1021e0dba150c97d140600845078d7913ee00144fd841b06ee0e244ed8dab13fe196c62b8c8922320f2c0b8817722a62fe4504931f256241e418d82a1002a26a49678ab900463c3c3ee531f8042283c6758a06a2a72e245025079a5620db412e82b0991325f45018021000a27ec1ea83f11f02283262bc97d13ee008400289fb1af2106c8a98a0d06ee0e244ed8dab13fe283c501896721450b3e2a28063059d2fe6673802d259d25f64fb838906fa35e41bb907913b607bc4be840122aa315c00a858517f2045c4ff931f00e601bc18d864b08b2115c0108063080e283c6448eeaa63f100450691b314024c7c7958452a63f101c2138b57141d10062008cbc97f3276c0f7897d0c3227dc5068bf908a6106c60489fa97f3276c0f7915518ae00542c2897d00c62fe42038427087a283c873cc890fbd2fe60d389db03de2fe422b4c5793b625f40f7842502264c842298457034e2fe616990e692fb07bc8aa89f712fa2fe400a84250226114c22b82d318ae179c4cc814b0346439e870840498af07bc5dc90e697f328340f789251346161436486c50bba193c33b868313fe48f45008a0f0c4a17fc2fe8813101e2d5c2938525036a2fe24bec1ef22aa4c8400a85850d921b142ee86830ace15bc91e8a0f18ae114c4be83f10f1227ec838875f064228245819322a0f327dc1c489db1af20ddc98f8a0f107a371a200c40120f14c8e503871914094c860f7842512fa191c2c590650d89455618a9154a63f07bc2138457062a4c768f78bc0a637280c4208a0f17824c6621393139f121ec4271836ea61307bc2f386c8a5eb1b3c3f581fd0ded4ae697a84f09b03285c6c0865b0042289a956c1d1097d4a6e3d88014a50307d410c40e781ce024277dc4d31df547be34191eea41315bc25f51ef8d0a00528f3c56b039e005287ec2570e460e4c6d890fca23b0e7488e519d8f4e1ea400a5075a0ea39da87cc625102943b63b085690ec914e63b087670a721462868c831106632dc865c1d100293de61cb8b7a885b10b47bc50b98d962a1a846ca6720df30c44f44ff78d260052167c3cd059e066c03a4ac7863e4c72069c5931efa16a462d80db01a62b1a6d4c2ad07a12b86035877311f633e43af8761002a45ac85c8ae11b5206948374db38d9a36ca01ac42b085200d27eac4b71f6f173433e8f358ba6432c2e649a5a12210ca46ac7b511aa269277bc80f15553b3654b8a830caa29da70dc41f0795347e20f80149a1727d41c18a3c9957175c2e884b10be92c760e88caa95cb094410e80938e462c72048c0910125025644581dc81270254049801483c32b940f08a8d1a161da43ba8aab2206) (q (ReplayFast.packedGroup 6 0x135c527929117ea33b46ff8c6d1026344c6fc83e1120e104c62e89d12021241e6c38af091e323c4827825f14921ef45288a470fe6293c2738a4d0bb21fdc509883d0b1a241c2e883b50d8e03c44f081d51255241e327867d0d0233ac84c872b149523c65148a470bb223ac4f087f70fe6284c52780dd1efa290c81f867516ca12b4254811f23121cac84c48eb873223aa3ded32720b600d43de883484bf097c64890ab02f629142588707046e2dcc3c784e7149a24c44d789731e663f9c4788b9d1352278452881a9070620a441384130c9e241c32a886d1956290c078918906c6116c5fe50ab948a139c526884111e22942648c4b124f1097e2738a4d1922294412f9069907a4cc2827c35309ce29341be83831186284c02189e084bf413c6488a5104be290452387f31f0a293c2c684e7126226bc4b9836702520ed4984867b0c323864521504f9922294452084e7149a2914420865b1cfe124c6018d5a9ed3196c2738a4d10821fcc0958a4e931b3f644c64c919fb21eac86e80ac886f166449889af12e6291c3fb87f31426293c31285ab01ba386212fc17b145210dc52787f304be35547c24437945205ec648880714823da421b8a510b1a3e1400781e71056193c363500b837220aa7c2c58d177e26a40564f6982f629042f391a314524cbc52784e7149a278412f87f71426037464885ab0c4a290c0108a510c32003c578882b0f1e193c82887030e02431c309825d09564942648c4e7149a20f421b8a5084bf2904514932f149e139c52689e1126226bc3fc833304be309c06d8f3114a220f44078813252642fa12fca29148218643128a4304be2ccc07880a91921097e0108a5114520e440bd84e7149a101c8848db106d62bc433b825e9ecb095c80583971b613d1e1cd88049e4b159c9564edb9686413c5934daf839a048a6b2c11d023e2e2a0d5c1ab149d26460f7839908ad26368f78b75244a426221bc43723de2dd496c8834920f197c329898d14a106ae49885930c3616ac409818f0b52203c29789af058e217444185ff016a05840d586a48eab0c742138b7d0db22d1c0e08f848db3109c1cb84508bf30c742c68737251e1f8c3ba87830f162b145ef8fd703da15bc6498455060a490a1b3c367148d110e31c905686cf29344f083830b66481c1a98931135e25cc3f987f7149e284c26b883d252646e461983e107c619bc336884b1ec9097e51483670b221e3c0bd8b3306de491c6638a130732278412f85f92132079c0e9925108e6110a2fcc5650887183c30c8bf686cf1e3c27385b302f628a4211842521321b642fc839906ce1c2c257855f0be6110a36cc36b1ed2427a2fcca290846109484c878f02f60dc42fc8d650dfa3d1a2fcd0990f1e159412fcd9d148d06fe06780cc801f2e7c0df8a4f135e25cc597800f148e1fdc6368a12837f06e43378c32801f101c2738a4d02f6149c17482f10c9e199452181bf06ee291c3fb90cd03de114c22b890705a6003a0dfc5270cca290c32782df148e28a43fb8a1309ce293c94985910b6605ec49889af12e607ac43080611206097c30c860f0c2613e436c8755149601ac2fc81bf1aaa2b2236cc80d0afa1dbc3ac87e70da23b6a12fd2930b22204c2d5880f1bfe0ce42be876f0b3621320f5ca13056e38bc525806b1c5217e20bdc1eb149a28a40bd825f1782109c41990692411097e2138daf04be0dbc40185d10d2642aa12fc11f0db105ee998880703d6293494887f1148a28a4528883f266a29044c8839b1e4a0dbc1b69321023e03ac12f825d2132047434391bb02f53c96203882b0c9e195452180eb1e4a44143ff85cc93230e844c885e3022e36ac07585d31b6e15ac0e8869aa66b294441f8b77080e4cd44f083a106de03c42bb5335980a242287ec01303b5352633080130d4907ae998880723ca291451481eb1a9243f46e98ced825218bc3fd880714261fe486680dd0b561fa499085b1101e311c006847719d943f63fd880721fa4b7c3fc4d499c2a1fec40383330ff2352496fc71d266535264f083330c5e4b7c5288d55101e1da44b990a3148242b408b8407084626f459a85f90f1e33446a48a42a6670a1c80541eb93f607ac1c38e1483d74cc451481eb1c29386670c8f7c9c2b284c6e9c7f7148d07ae522880723ca27ec31789af12e6374c3f48593234607ac68d8a430ed238544f080dd188e16c42978bea9c2b008452883991aaa045c4de83710f1e38547f88cd104121d826e9c62f1bfe019c2d585a913c24b7c52890530a5e374a96fc3990042109c5218dab06de0a845204dd38c5e16a496f8067126226bc4b98e1914860084528881320a60f8419c885d10ca1fac48084631ba54cc6527932f8fe6291a996d0ff1f120e5c2138bc10f620dbc0e79242a0373e246aa90f5203539d619280d70685006600c8e75242545860f386c499eb0c9c426884910da458467a52798bb23eda937c5dd1b6d10e62d984389fd71fec02a48d5863e3faa3dac7b511a940e63888c8099b705cc81c41798cf6336a0b6c7a31abd02460b6809082cf059c048417382e6024208ec11d0121038e071809081cb039404840ed82f20242058c0b10121007600e80ec82fb00740be401b803605f2091c01b0245049e00d8126a28b279c7bf89f2a28712b42f085d4a153087c14082830e62014a75bc5931d6d) (ReplayFast.packedGroup 6 0x281468e8769143a0de41c38a331526005c38f8d5513521f6482887010abe005200bcd1d140a28741c38a9306f228cc3cf8a5913320bac0758a77021a29a4547849d002e3ebc54b4b5d9b1e400a175cec305d63ebc5ae4e158846109400a4dd3a21223ca6d8c7b11065328665083509a3b27ac5028385071624245494d0da1ae114c22881ed19db0c6c03a4bfda3de20da5b2c7ab0fb2158459349bd8e42160c3ec498d8fee2a5a475c65513391ee61fa839108362dec55f86ef8dde071c00d46ef8196071c0be447383ce454a12fd08303d748c48f7417b971a1e6c7ba41019b620db2007d32f09ce2934527825f149e17e40078a3f126226bc4b98dd3142604046ff8813101e0f840bd8c5b0b5221844328479109a24042be417b949e374c50984e70ff204040bd8a29149a0df4407876903d6278440983e11bfe135c2fc89730b2616548d18a43004229447b38f390dde14ac2058a4b08e629143548df913a111ce33a85dd16ca173408a909f08e64a2c8a446ef804229444f085f9126226bc4b9886118ba213452281f30cea17745b285cd25de45220f5c5f909ce003c51f89af12e6037456385b11efa16ac106847708fa290c3738beb17f905ee08084e71ba61fe45098a4f0bf229340078a3f126226bc4b98dff101e1da40bd89e1219a03742d585b11efa1fa42ca847708fa290c623820d1c6e34320bdc35302f607ac52085a38bba23aa0f5cdd31426003c51f8a4f02020e646aa880f0ed2204c1f08dff06a605ec2fc8931135e25cc2c88c271856316c19c847910c22174018884d1106236436786d31492292c4c68a51173e140c7ab8a431a821bbc95890988203139c6e987f91426293c2fc800f147e24c44d789730c324a443128637148600845288101019e037406b85a513c2168c52087b906a607ac40883e1067221847b481ef073200c443f8999137a052c42680f103e61b4c6198c7d1496193c80441eb8f720d4c6e984e70ff218649488a4f0c4a290c509810101ba27842d18a410b4a035c0108a510c6e17e40078a3f126226bc4b981eb10c2219443f8901137a15f442649bd892a381c824810683d71da40108a5114260adc7178a4b03d649fc01687a91c52207c3b08fdf05f631f41ba47b99ba6139c3fc86192522293c3128a431426040406e89e10b4629040108a510c6e17e45268931135e25cc51484d706fa2e7c7b38f391566212c36ac3e11a3a20422d1c00f254e19d47cb85dd0c262d9498085cd038e0f142b290992312032c3b987b91fbd040652786251486008452886370c5e4a4430c84e71ba61fe450985f9149a24c44d789730b46040451484d719da0df41f0886110a6212c44b8891207e0d0c7b38f3915662e7c52092a70cea184c36a92890dc91b560078c4f09f208342738a3f16ca17744f08bcf13f6085c49d81f903ee1b9c3ab8773149504062d18a4f0c4a290c0108a510c6e18bc948861909ce374c3fc8a130bf229340078a3f126226bc4b9881107c2218442e88531106224481f8f6913f639945e78dcb13c216b47cb8e1508f22904374884d064a1fac36a904f01e204047b689bca09f30cc062866f02c93da60108a51001e28fc2738a4d072e24ec9998a490e1e3da41b6836f205208dc12980f11832292c48a877324fe00b4520811b213140fe00981dc9ed3008452884070dde251c93f8a4a9c2b29245278625148600845289291001e28fc4d789731f2e29048ee8b9f18f619bc07888690f3a26f22d1ca4f0c4a290c2738dd30ff2284c5268769101a168c2cb83250b5a0d141a08477041a0e1c686c6e717fb27ec49dc71d0019168e5278dd3101a33b43b4929109ce1fe450985f9001e28fc49889af12e6168c52587c112760d043f483230b5a11e4426493b9426139c5268387219a27ec397831d03de35546a1907b2131168e3b48a4f0c4a290c30c802d101a18dc9488dd3142617e40078a3f126226bc4b98bfd08f2168c676893b1a1a218442683230fd607e41a24d0d8ed20adc1628e29068e467494583770ec231f484a836e9277284c2fc84e7149a24c44d7897313c243348dc893b1db133b650984e719da29325fec4e7149a2c342d689e10fd2468c7cb834106fa28a22fccbfd1c29097e8f2883d04be139c2fc8a4c97fb037c19984e7149a291c3f98a4f07c631b48f28bfd19db28a426b91d497fb293c2738a4d107a315c5284b8386fa0c7c7b34b738f362c52495c31f06fa0f8c6868812920f1e9441988310ebe159c01a48f18f463b9433c89228f7b1c8c7fa46ef8846109484c45f9907a26345284437831e3df2007c00f0e5a291a12fca510bf22922007c4e7149a097c524800f086e294499791e50bf348942fc883310621a0c01a45f98f622e0a21bc00f09ce41a45264367903217e2007ce15266231b412f8a490f7a10dc52091a314a2201c1b3882b104e16ec00786ef24c90d9e12f8a490f7a2904478843714a2201c48391a309ce2934713858d126226bc4b9864f0cca19bc521907910d223141da89e106ce2fdc94984170c3221744a38af11fae0adc525878f22d5241e3ce88290826003a21bc7bd1482008421b8a4291e31ef45208a4511e229440108a430ca24cbc0d548f1948a3da452347bd84be29242d987bd14a223c40bd904f148e05ec1a984e7149a29144208931135e25cc3fb87f31426))) (q (q (ReplayFast.packedGroup 6 0x1c842588b1d13521c144de808e967b1da41cb825721661c846658b3d039a00544d482f706261c2426e87dc9c6b130441e8a691052209c203864f1dfe46143368f2d1c6a079c50284e5072e095c02990189e5b05dc17391b30c2538d6548876b0eda270c4a28987107a1fec5238d9907be01544098a1d0c320e4473381c70c2507f653b8ce9150617744f5862503f9328e345868700291cd63ed8d430f85178e2f1871f100e1cd400b89d50a9627aa2f1c8070e6a005c19986a11e5a178c6518a690ed2008453b8e3516ca3d443d590dc8e6b1cd44c48a968e6b1cd43b4802114ee187c18e8d4320b60054215859317ee4c1c4f54f2d93aa27aa71aca830c3e28742f58a590f3e30144f545eb9f462a3a2f1d2b7150506060c089eb075a178a0c0cdad0fe206048bb85ea83032a0c98d8021256606026d6c7691c6a1c7c6d689329d532d2c3f54e3581d629dc312931b0a96354e4bc89ea976f315c5194b5d8e1a3f4c6e041fd951e460498d8a7715221dac3b689c3128a261c5ae8a930e1e1fac0698f7d03fa0cb406d86f510a61d044448f5696bb4c6c4bcc7f10bd72fdc50e45e38a961c7c09485e30bd22a0c2f5883f152e21be3d58eda8bd745dc4e18945130e060470c8a768bc71c7c402454b8ff6152c4378a97074203ac53b8a8f0f3e29642f18d4b14d1178e2f181171e9a25e22f1c5e90bc617ac0758b5c90df03ac98d8a8f15221fc450e931d2532139a2a5ca9301d64c6c5478a910fe22d2c581418180421fc4034cbe300d20014273410795221db44e189450c3e24742cc86a5035a3aa42ff888310de38d40c091a7020d075e4e18a910ed625143b68807253a2a0c64e885d0ed2152c26381d7152e15cc5db45c98cb6363c0108a968a972a443b5876d1386251464e806110ba23a40eb85790a96153c7d08d5883af270c4c38a910d461a9c30f81d714ee008454b8f6d12d915f62e48769126636b4549858b1fea1f6c184831b00ea2a443b6876b138625140bf886512021f0444b8a690b1a2964403801710ba26642c581e70352261c2c88d5313d63cb450e857d159a291c97c841f21922a5c774883d12a60c7c79c83b8959b0f6c190859b159a0d02796c3a521ae03a479684529aa7281438a8807002e2a443b68fef0092270452382771aa64a02499c9a912663d427f7ca6925f22a5c7f78a1d07d620f4094859115221dac3b689c3128a261c221885d173e329c1dc8f6d1052101c20983cd146640260548b329fdf20f42c88a910ed61db44e18945130e037422185ab00c221744068625173e23845f68b0d194e0ee429187e71eda1d647d7c2e9105136b62e487690fe20e9c50e89eb1b5a29647e48fe31f6616346a987e309ce111c6954dad8fe2287453484c10d7a354c2738be3127e29da6a9ce8b1409172640387691e06354c25c84b71ea2079c75c8115039a17244f586c70d86162c6d68a930fe2201450e837726560374325916d17e244ec2734dad8ed2354c25c8f511e0612c452c8eb91aca04546d64eb9900e3dd454b84b114b212dc25c85b30d4217445b185dd152627ac75c910516661fe27bac42b1ef53ae6519838303522a443b689c3128a261c41e8d371302291c92d8327081a1d0c4ce85591a2a0f7c75c4d538ed23c0c6a98a930bae2aec2e68a590bba36b408f8c231ed326a4994811c9e0719f43408f509b5b27ac3b48dad1e06073c33e8f509e071da478187ad12653c0e51987691ea2070458e8f0317b20c745a38455143a2d2c1ea8bec9ea326a400a83150fb536b62e58dac9e0703c41c181cd1ef62a5c69b89811b3e291a6b2c4b7097235926d6c9eb14661b947e88d3795221db44e18945130e29dc98d862501a631ce1948c7297470e745d149a58ba6173408a89a49a3b14f42c74ca1936a0052088c4b7097204425d1c11716790a461488c0e95ab20f48bc8a831056149c6fc8dad1ea232741dc4505863a1f72263c83d22f22a0c9358c9d1b5a14146fc84c68a0b20f4406930c898f20f4293882b07723444009841503721a9c51985c1198a13242638a91128a2a3c523876d0f82212c7dc889b11563c0c50243b995220ede3b69272835f16148d886771dd6141c0d742eb989a3bac0d7c1af00e9005e54a8a0505d62a4c1c08a331a3a005c1dc88f314d20edc6aa8377256200544d48b3306da097463e84b50e0203c465083d521ae15fc2828ad51e622a5a56ac769107a204c49b861915aa29da1dcc3b71a3a28141758a93070228cc00b8d5513521da4203842722122a5c4de8999077232247618a77166a2a0a1dcc769002e0edc68e8a95140a0bac5498381146635544d49109174626f42138a97107a101c5348b57105629dc32783b903de46125d1d0d7087a46aa1dccc1707720c6c2c291b31a990ee65348fef15050ede00b8a0505d62a4c1c08a331a3a0ddc3b483b7136223cc7c782051ba6045c1dc831b087a0d440748ba300ea1cec2bf8d370fb10ee66a18ca922861cea1dbcd1d140a0bac549838114660ddc6aa83b7084e3da48aa8db107713da621381ef1e8320cc9048bc09943114c2288137063632821dbca9514d20bac5498dc12302005c1998d1d152e20f45aa917d173e3da44068f41185614bc54889c3151e2bac85f83b7128d3da641e8813261a18640f7919b1e3f179c5dc4ca78cde3c7a175cca7002f) (ReplayFast.packedGroup 6 0xb8c5418661031a0ee44958ead143a003c1f58abf079608c415384b701d90b8e04b809b2496162c17183c52312146c2e886b70c1d12661a481d7152e20f416f87230ff601fc33887690cd2195433583b9150618ac171881307be17e21a4c72303ae2a5c41e82df0ff601fc51986710ed220ac4ce8415001e0b8c5418c9d031a0ee2171c3152496162c68090c903de07b45f483b106922d220ebc3150f5e1c8452c88070e46005c03f8a330ed200847bd92f9246229dc327857303ae23bc35a858b14d211542cc83d521ae287426b87eb0b863c340fc8b230682270c74985bb0b7a2a4452380b30932041467a41d7900e2a0c94e8574838b263c14a418d907a197c41381898f2e2a42058c8070e46005c41e831505be1c8452c8a0500fe28cc3388769098e3304925858b01620ee4336883d062a267441385570f2e27ac52581ef1a0102c6263883d02fe24ac03a8a1d07f6343422a83a503aa27ac07e8e5480ff1da440381c503ae02c45348189152e3e9400b8181152620f4263807f035219bc4158ca7037216642e08a77092606bc739801480ff01fc0e281d701623e945028a6903122a5c1a98671107a0b8c50e818d0a9e1ac663683b88a9f1fec24c866d16c2392402a841710fe23020c6c715107a19c402480d9077212642a784ce81b30f8c06c8813031a2f3a171c0b103122a5c534883d00fe19c45cf83b90d620b8c4f546b187221da40e281d701623e944038189152e005c53484c7107a35540f7893322aa39f400a86b10c9e19dc4158a77080e3d6449b46b183de1b1430c920a80ff201c3b481c503ae02c47d28017140a29a40c48a9705be0604549883d00fe131c293864f0cca29dc17189eb1aaa005449981af0b0a159401182ea85c71644221407f810e01fc03c8a6906a619c441e8715098e149c327866514ee384401482c510ba2a447b68af1080e366417182ed148e09dc02489eb1dd207bc48546718ed62a4230ecbcd13d5096e5f18a768313075c7c440b183ae19c40588a9710760d4c3df8c608163096c33880b1023e0dd412b8a050dfa0dbc24981d7038a0e6c08f8375046e0dbc1bb8769152606246aa89ea83131c5402482771286133a058c0b10ce2096c25c8493038a383c00a837506da0b7c0788d65022e0ddc386871f0e4627ac5498a05009220f487884cf0266394c295854f031102c6338825b0972124c0e280b11c1e00541ba836d05be03c46b2811706ee1c3438f872313d62a4c5028049107a43c42678b61105604cc2958e39031306241dc40b1823e02c441f883d15062d8c54940b18ce2047c1b7839b04b612dc338811f06ea095c5028cc7016212e40e2882b0c9e1ac44c0817314ee033432a80cf0c3a2a0a358c80704b619c408f837504ae20ac327881d1666291c75c92328ce3441412d461d823e06a42d983530d4249bc5b189eb152643c4085887f1efa2d8441588ed0ce1177e3f884e70bc628722e4c67d06d31a0400a425b83ae30940e2880704b603c408b811d13d64ca47d2870b0e1a281400b823706d20dac024827702660c240ea84568743149c1dc425b83ae1da42eb85d304b62a0c1d084071c2a109c2b08687152e29dc59a8a930e3e1f621d0c76903ae175c2e9825b1506193c7398ca314ee172400a8693152e20fc0d481c5223635541b78a0513d60e6c5498827193a155c5488527074117263b481d70bae174c12d8a83100e39cc6518a770c3e193c0e285490d222a5c41f911b06de281400b839913d6012464e8a910a4e457c1d0c61d076d096e340867d0d62492c00a41d79352075c534811f07422a0c34085d70f562a5c12d8a931352075c534811f0f1e1bfc79643a18f562a5c12d8a93107a26a40eb8a69023e1e3c6748a7716621bfc589882884b726a40eb8a69023e1fc450e8b631506178c273842f20c5075e0c087ab152e16cc4d487ad0f1e071471a8a92838b29640e280ab8f5a02aa0e2ca590bbe29a459e8721038a12ac380878f0f562a5c0eb8ccb175a0e8402841d789561c8438087ab152e1e3c21985df14d22a4c0eb89eb05a6096c54142d3907a307212dc4ab0e42177c534858d0bce13b423b8c2b0c3249320ebc4ab0e421c043d58a971526177c534878f05a62cf4094805112da2bc454184071f8211dc5a68b331439071652c8721038a075c4d4825b0029075e59e886700a227ac2ef8a691c5a28747b48fa11526075c7e084771699075e2ef8807167a005c3908a8314d217240eb4fa1975a139c2f18a829ed31c84611842f19b53d3641e8fcc9c5b0e441698e66838b29640e2886787320b4c70a836e87430e8471641c5892629642ef8a69038a2a0c7d08a7700422a5c8bc8e7e838b2cf402887690b1a219c7a68a931752179400a8f15038a45642474f4d8b1a1c843b48f4c90cf163459e80510e421da44338a931e9b1f64169878f0f561bfc54b8f2d98f20dd2433c58d0bca219a169c5df14d20b4c249920490cf48a478a42d38bbe29a44038b3d0e421da46118867022607040e681cf0082014438087070f1e1eac1b48a9705a6332e541917920cd0b4e3908bad0b1a3f04240845315921f8c68682d3219239ea433c9a91ab5177e39084b11846177c08f8f688bbf1da46658b3d0e4212c4433805113d6175c2e9864f0bb2177c5418a93108618bc59986a3143a15cc06e92b89997)) (q (ReplayFast.packedGroup 6 0x4a7454b802114ee041c50e8af7063e2eda0c4c241176d041e403807f152620f454b929d0ed2041c502831d031210a42158b530029062618e8b47113a079c2c59231236a0052083c80700fe2a4c41e8a97253a2edc403807f1526008c1358dc1107a2a5c94e91810ed2041c1938a4708422d7c547835304d63394620858d0f1e48c45fe4107804646043f58021263501fe011854b00fe27aa06ad05b264e3f6c973407f804603ac53b8593101225e2011c07f1466008c549871f01aa1eac54b8107101620fc54187f1074e287416689ea820f041c03f8a3301aa1eac54b878f00462a4c55e8be309cd041e03f8a3301aa1eac54b89a903521e3c0118a930ce229dc3f88a1d104e20a433484130d61035606a802315261c7c3b487d90ae6041c2738189152e2a0c0118a931392096a0c4c0231526041c27387f117c6287453b818905d73e6c4f5418980462e9c549410780462a4c38f8107150606241d389ea8313008c54987f1143a01fc519817986f62752083c02302f22a4a06ac02315261c7c3b487d9020e2a0c06a85de82f3178c48440d581aa1584868410780462a4c38f87690fb60be4058d1ef1061008e0118a8303121eac54b878f020e01fc519883d035219c40bc8a77157a209c5788a470cbe101c20980b10772346c50e402383121eac54b8107004601fc51981e7107a1e3c0d486710ed22af44138af1148e193c20982310d8a1f8c30c831b102646cc53b8f7d0cd2063c1dc423183ce1f3c2c58e588313008c3b48189150615f43ec41d78d0a3dd20c4c10700461da44218189152e00847ba8a770fb2193c30f8da6831318bc0c48a7710861a8408382311026075c1ea82e3883e34c2118c1070132008c403807f14661da400b8383063a27ac3ee80c71cba163c29e8e76831301fc51981798caa187c4218c9d1bf20baa083c0230ed226a44998a83020e29dc30f8189152e08c400a82e314d22b540bc42e3846200540118b9c846326a43b4802312662a0c0c48a97020e29dc18a87dd0ae627220c4cb651ea1041e3b48023126601fc0108107148e06245348021152e08c44d48701097232820ebc80700fe28cc5238327081a4a740eb8a828463201c03f8a33148e0c9c206929d1506005c0ebcf3903ad07163ee81af8b0600520c4c807152e4a745418b931465041e0108769004624cc4d4807f1466041c20e80150a922e74534818902f326f452c410780421da40118933135201fc0bc8a1d035e29a408383cd21921f642c48e5d0a7a18520d7c80714660df454b929d150645e41698b3b1a26173c6c8885f152105e60108769004624cc4d4807f14660fac55f83cb02e2041c5348179013615240c48a592166160c2828ffc8313201c54b9179253a2a0c56a863505d505e600a84bf062a0a7447b87dd0a7a01d2083c9a9265203b45ce8b8a80472a440c4864f00fe28cc391810700422a5c1a4883d038a1fec3388023035206bc1dc865f0cda1e5c5418a6923be079c0bc890b0162114c08a83b0835f008454b883d125628740588a47081a0c9c1ef8742816305dc55f40238312193c03f8a330e4602c40838021152e0d2441e87690046071433889a9002a2ae42a48231035e0ee4541918512563ab425c8a1d148e0fac1e68ffd224203b20c4c07f14661c8c058810700422a5c1a4883d0ed2008c0e28671104e20ac4ce8415148e2a443b6879724e605fc4958a1d07d62afc1e5817724ee005455c80ed0c1a01d42bf8507189a32745414107838a201c3908a59016201fc5198a7705c600541d08189152e1eac7bd8bfd0d262a0c94e810683130e8405882e3002a06a453b8671107a149c41383c503120ee21e2c0570c56204c0c286010bfe11ac2a987410a06263c70243a181620b8c00a81a9100e29dc0e28723140a005c3908a5900fe28cc338864f1ef62a5c41e86550cd22a0c0f38349077224ac3158a1d10260f540c5818f08a60e9430e434988262bc43cc8a9085c729dc0e282e315060d2432786551ef62a5a1a4c2e31506201c94e872114b229dc2a481c500fe28cc64e82eb152e3dec348810794d231a408342eb8ce2344c1d042e38f5a152453b81c50e422964058807f146619c45fe8a97107a0b8c293882b082a0ee43158813030a18042ff84f90b322eac53442e38b0a026453b807f1466193c3328a69078a2eac28e85370d7e177469b89ea838b02c403f8769080e071497c841f152e26a400a883d1056193c1718ecd1dfe16141e28bab0fbe147422285370d890b8e3918807002e02c40e292f900fe28cc54b883d083e00542a48a911352101c41582310ce22bc43cc83b70c9e1da401181af1506461431a84b91026175c0c780f120c20d820d7c585035e1594175423180fe28cc3b48cc10cd6344c5348a77150612e40d741c58e4628144038017016201fc5488a33148e0c9c2038671038a2a5c010842b14ee00542a4823102ba0d841df83c3037620343a486008463270c4a289870eda0c9c6da8d73047a08e41db8d9507be0efa0e2c327080e207441e843b03521d0c5b08f3907be0eda058c8070e46005c03f8a330dd219c416f80b1080e10742148a97107a2d8452383271ece0ee402b83df0e8607120ebc83d16c220ac3388661031b0ee47568a4681630b7c39187fb00fe28cc338876903ae2a5c41e80b114d20d24327849914ee) (ReplayFast.packedGroup 6 0x28f41af8243052e09143d08c0e8e930f341e580ed05623ea465647418b521fac2978ed08e0b01ac47d8015083e1bf669582648d631c8c006469184720d8a338c5e109de13dc258800c8cd7226410b465784ae0a0a329c85310c22224426845f1ead187695892a906dd18065608a5088d71dac23542d785ae068c03a45f98b0e121c27b45e3983616a22efc1e71cb1170e39285e50b1a1e7c3f78ad100a23e1425584f717ae49322dac7ef152d123e2f284f709ea11bc3f7848e81f703ec07b8ab48b43232c23f457d8ad61c122bac0a92231159670a92b10029153e3d187608a97039c066451d8f521d8228dc3e11d4a3c32282c67d0029131e3288d971239126630f89cc886b2ecc2f084b11cd61c6c08a85cd0ade44921fbc62b10c10f163d991ee87730f541ed83cb09cd0ede182922086af2d3c967434983ce005217cc40715bd0bbe4ea89ec81a71894069427b81ba279a0f5c83f1a26217a0ecc4351069063681787c28313189470c41818d0231da083c6f705de1bca02fc05f03022a4a05bccb723de3c8203fc05f1526008c03f8a9701d629dc32a80b680ff017c549807f016f36b4541407f80be2a4c3278f210bbd017e0c6807f00be008405b405f80fe0f1408391ff00be2a0c52c8189152d06360119181078a041c8ff807f00be2a0c52c8acb128a2a443b68189152e008453b861f102607640c680850ca63f720ecca9100fe0f1408391ff00be2a0c52c8189152e008453b861f10260f548ad92dd140a28cc18e86d8831b2a4403f83c5020e47fc02f8a8314b2062454b802114ee187c409876d004646045658945031a4bc4352418d80fe017c541810714b20f148ff8189152e19c40108a770c9e195c790818c83132a443b689c3078a008c8c089450ce22dcc8c98c19137233ac4a38ce905da125c78289ad1d5a0fda083c05f150601fc1e28023230213040838a9703122a444c389c315d640dc67589470caa19840f589eb03b20bb417486fb0b6a1d620ecc671077221a431a81d883d7017c5418107152e0f140f58a9100fe33ac330903700463704386818914d219c413d81fd143a20bc5a58a331a363ce41db41fd8bc2013c9368c3503c636dc6b7801483d7041c54b84c100be2a0c03f83c5004646044a28671159640dc54889c30eda33ac60c8947137219841768f0510aa3ab446b8357165d062602f8107152e45e403f92e10789041e02f8a8300fe008c8c089450ce2008453b810714d202f6328861f0179041e0839327078a00d441a410780be2a0c0108a770c3e01fc083857323e5041e327805f1506008453b861f00fe008c8c089450ce21da491880d914d202f640982c7017903663488ff6817b16642de92f70d4a398c3f585ff035a02f442e83bb2261017e3b4805f01b216340f58769004603642c6807f00be193c3fd82f9152d036602f8a59020e036418e805f0c9e01fc52c8107152e20ac20388270f1e03643b487df0b161ad444e84550692115a083c64f078a008433f8a77190e29a202fc07f0ed207f40108bc514ee017c5a980151e5611ca02fc3c500be47fc403810713d629640fe8309063a281400b8049031209da02fc80703fa008453b810713d601fc1e280232302251433887690b1a2d7412d8a05002e1264184831b1efe18942c9805f17ee1fac62b8a3304820c9c13b80a1217d12665e28b53002a079c7b7847284b70c741d041fd8ff601fc1e2802323021da454b81fd140a3704565817b01b229642c6849906363bac3f1878f001a209c41486f5188229dc263823f04b6015c3158eab165d12660fe80d914b216340118dc100fe460454b83c502f6281408389eb0ff61da402f825b098e0be641382f90931131e3fd8769037a19ac414849994ee1e3c00687d888d71db467589471e0a26e212dc3c50ce20ee48ad8a9080bf05fc03a80db088616447be8a6914ee176402f40d98046370403f8807002e460454b83c502f62b2c502810713d61a843fd89450ce21da426080490e760364184831b062a270413b81f5048208fc12d87d90f1e209c4148b1f0de606f41dc8057172a21cc597832f0b41096e162858b0b0a01d400a817f035249ca06cc10713d601fc0119181152e0f140bd86710ed21f8c3ed87350b161e3c16f8305104e20a462081bd14660ee406c8a1d072234320fec25b03f90e862c6907e83fb0e840f681e7152e1a8403f83c5004646044a2867103fa162c2c6858500ea227452c8015056e287495082df159605ec5488ceb0f22251c4dc89c3163e06f478288730c5634621e2c023151d07f618e8a970ff601fc01186710ed21f7c3f1878f001a1cdc4138a7714b219a47a6866b105229a40fe86bf0c32204c1ea8451072e0e8c5198a1d08260f8c1dc43a1863a096c22a8457168e0d261cb8a1d1466041c4f583d5063e2fb212dc407152e01fc0119194820f041c094807f04b602da17cc5930c4a01fc33888271056149c77785fd036a154c1e283b884b7193c3fd807f00461da4010800d0cf619dc54b8015062a300c3ed410783de04a43fd807f00461da41da80b700422a5c006810700e60c6c39a87db1a021e3c1828a4713224962083c129016e008454b8023254246cc36185dd233502de0119181128a29dc7bf85931efa1fac0c780b70672038454889c310ee1f0203fc0232302201c03f8a93107a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x229457b4605852623fc501803315120e1c57c821111662a0c4a08983004223b447b88070c0e0f6c19087690ee62e2440a8cf702fe18a46da88611b2a23041df915716061fac20391390e9e3dec327860491ff00cc1498a89150625044c1802111da23dc403860707b60c84397831d11fe101c21584270852465c59c8c211bfa05740af837d0a92350c57c87690ee607dc40a8cf71b6a33d247fc807006623b41498a83151200841ed8321066623fc1a089050ed22c5c40a4905863a1cbc7fa8d430f6637f49838ae891ff0df49968c2090131cbc7fa429387b600cc01088ed11ee187c40a884312a2264c303832110122a843b588ff0a9236c4203919716720a4c0ad815d249d21de5378877153523fe7cf883516862a6c41987b31ae221dc537480987b600cc01088ed11ee187c40a87691086202247dc72f063a0e5c14548f794fa210c53a48ed80420f6c40388cb962e204a452cdb50e8e2292460c5fb0b3e07dc8ab48098f4a20cc3d280331f3e4c9c40448a59b2a0f0243bc599160521c616291011dbd20264388830806700cc3f78809152e0f6c4038357162e205402f89e307b600cc3f78809152e201c1ab8b17102a1da402f8b850f4a21c6419840703a2465c25f828d0ace1d8a404c033004216d22f7d0910bdd00ce01989891c5500ce40480eb10e21c7c3f783db06420e9c40289eb0bca05e41268e8700a628cc1068033140921c61ed832106ee0eb41a080dd10cf1fbc4f54809901220ee3f78a7690130f6c7bf883f07b60c843f78a8306662024519839b1f661af450289991d0e27ac2f48e8d1de9202616689eb075a1e7c82c8999140a35741bc8cfa8f0f196c3534045a44a01123a4c8431631181e1ed83210c0e205460487690cb2273c41e884313ae3ac44df85930e82270c2c987eb12ba01ec03c807700b6246402b80590e3227146d98b030d9e37fc3b7884d11fd1d0603d807900ee016c02b8059244a24cc4e2890716062b3a303c6070dfb273c32cc07b00f201dc02d805700b21fbc93946078c4a26ec31789bf07b60c845f6899f0c0e16442d289b706823e5c1be89aa8c0f181c4d1832107b61894758883d1e7a1da43fd89bb0cb2035c1a2820d138624ec6ed86e68cb30c843f58eb1107a3cf403c807700ae196444388a302c6257c8ab465986421fac4d1895d123201641ed88971dbe32941be89ab0dfa213436786588dfb1b3432cc9c325be271a303c6251d6220f479e87fb00f201dc02b83db06420e1c02a8341232e2ce406b85a502c61fac44488a512bd11862308e088c0314bc296881489b70c540f7929f08ae018c8fe44c3955618944eb89591336468470c431980e601bc325426593623e3c6d54243898231ec4cc8c74844f0d44109c7f7045d080e3f782432366089c10982030f0e0c646a187e3072e385435d845684871fcc01082030c322a348d080211556090c3fb860084870084555881307aa0992113c0210fe62aac1138a8d2342080c30c881307aa090c132c74911f601ac887842f0df9090e8d087f7242d089e3208b89004246cc10987f31556080c1138a510fee289c08c83db0636350c70a831b13224862113d1b30426080c18d841b07da3bca109c7190425080e01084db0426080c74c4213804216d400642038042080c3fb8a268407008426d87ef1552201c40486190bee3ac410191a123660c6c3c38d430fc61f6c2c686ad0d6e1e3c1098a0f044e1b9c23b8b8f185617345394213953e28f44ac899b00962e946bb8a72840700841998741151a28f418f880709b62a7c30c8959133617dc7588f611bfe29446368c55048623ec03580150352107c132864f0c0e328c35186a524c61d945398be722fe14a4094828d0cb22ffc73f8e851b12361457384c30426080a121c8070ff6090a3a0c619004246cc31e831b0f0e1f6c3f18d430d7618041188d010029136e3fb84da8e0b014c69a44db8042136c51e80210fde1fcc4fa8a27063e1864285870523661d0418d87870fc6283c1d086b7044e1b9c5ee8fd525911c1601087ef15521fcc555831f151a090c7b08bed14a20f5438244db804228f4513831f0c3220ec2da8a0f0fe6142c3a091a1242e090c3b987a309b62b823a0c0211556202430c8959133617dc75891b3056e0c6c3c387db0fc624cc3d18231154a29441ed8dff102a2be46fa87410ed62faa41dc021144e1fcc3f7871d0752186401081e1063a090c8d981ef044e1e1c22b86e7222220ea121c02115562aa454691a11ec22944606824290131fcc3fb80210fde2aa451387bf063a0ddc49d91d1071227d46aa8809258620ee18e91b324a63fd46a18c84901300843f78aa90fe61da440487872365202655587fb0c32468440747bf8b6a283c1c38aa88f4328f41c08a0e8e930084121898d144d142e38c800c848700845558be31552210c636802115562f8c554884322060ccc5528959133617dc7588dff101e204c3b682970e82090c5f3837723a20e247af89f4852f0ce4830424380422f8c5548aab154a210c881880f0eda25642fb8eb10ed6217448288d910e2017c6ff86a113361d043f28be70b2a372c0f9824318ce10740b880ed07960a3417d829d00ea12142858475092612a425b8a63153e1c3c8e486f7141e09145f08a3c848707cc1718021154a0ecc2fb8ca3002a15243a484070836) (q (ReplayFast.packedGroup 6 0xc4c9800d049a00a430383db1e7a204c1628531008e01b48cb81f71f9e1d1c12680291e7a0f6c4098531058a181c42e83211b961faa036c24d00523cf41ed88130a620b14303800d0006011c42988b5006604a4190840d00aa21c41c782e0808f00cc1ed880706420ccc1d9817f0c6a061c7348a89077e0ddc0f784072455000e006824d041a00cc1ed8321066620f479e88130ed20b1429880030c6a18ac0c38e6902ba0efc8ab8377021e101c0fb831d135a264453a86b10516359c036804714ae4aac54182170dce226423b88df09a1000e41e8f3d07b6204c298824d058a00a4303832110a621844448897068a2eec135800301960fdc00381f7077a0f04208816287ef093479e82c507b6204c298860700523ddc43040038006085a1a2c24d005220f479e83db102614c4162860710a6222442e800d06420ccc0f7815d10e20d143f5810f09ca101c8cb8b3903ee030c2fd816300fa372a006c00d07ee0f6c01988072316232a1fbc00d0066201c8c583f717760f6c4098f3d0ed2093410686b10dbe1b9c23b86568dbf0f6c0198807001a462c98646578c5e2c344f443f7806600344c48a8880db0e5c32b400d80660fdc4f88e8b00660fdc4f8806d001a201c19983b314161b8451c837b0dbd1b861cb89c88dbf0fdc2adc03313aa27c21fbc06d001a0f6c40383b3107a204c0ae83f71cd20d121fbc33306ee49744e4810e868b0c84303824d00520f6c4098f3d0a6221c4170d2e30fd50576126883d1e7a0b141ed88130a6200a4303832105c101b612680290c0e0f6c190806d107a3cf44098531058a0574170cfeb070e39a43a18fce82bb20f401991ed12c6276c06586b113cd032e1268f3d058a0f6c40985310052181c46083f680db00cc4f880cb006609340bc8a7d0c0e0f6c19083851526343c36f872d0e3201b452f8a9b0c522054295852502ba126c334879b0ab50576019824d02f20c841ed8a9314fa181c1c28d0f0dbe01b431488150ed60854014899304221c6454d8db3109a228c93a815d10921cb452f80490e1a360c5b688ed232e0b8413b41798a162a4a0afc03313260934014860707b60c84315862902be0efc8ab82b91b31057e314862b00660934303832102be01b4065ca0b0e5e2a4a036c993005238dc54987191b662a6a006c06d001a00cc4f883db06422a4c3978e8714150036019883d1e7a05e43b4850b001a350402f406d8b0a0264126820d00660f6c1d9806d107a3cf440987690c32350c3ec831b0f4e15bc2b4856d00be3f5c3738075090a121c6a681790c221aac06585d682f320f41ed880706422fb48a2406d8b0a0934106803307b6201c1908333076627c406e8e8702f20d045058a3906ee0c7414582830fc6014c12b876911fe20541b58b3f12ea01b2126c29300660f6c1908ca5068a09344af88af156a0a4c019832107b632941a280cf049a257c5548993100e468401383770c0e07bc3708a0b13c60de451c8dc322aa044c53780150a9216443f58ab90a161c6453e8b3f153621dc33285fd102a1b34367852511ba140a55cca6f0b221fac2c28993139a0c6c5608a5f18b62ae46a686192366205453e8769114a1f643d38aa09573161433b856f167e2ae2560c585076a4c242b78619157331643ec46e1900e0a4c019824d234207bc55a832107b632941a280cf12be009c1bb8607063a1cbc27289cd080e465c59c8183016a080400a808f060a0a0c37087da920f009c31b85a5120e2182100c28d03de13944c981a903a207341da90e314be177453785910fd6316c1008ab9109a1b342cd8a9b154202363d1808c9573221c4308163057a43e255ac29300660f6c652824d12be2a4a4f1c14b029e179c4cc49cd83de24ec94f49c9863a385422b88ff03ce096c00a80530625257e40391a106ee0ccc1c38389107a043c8e889f5063a250e4bc81ef253e385449d872f152d24ee2c28d430fc235140318fa6849b0c841ed8345004e181c79e88130a6206444a1824d10a63f3c44487eb0e8e0ef41e081b5016a3dfc0b148af81ba27c2126c32107b60d1440981911e7a32941498033057a38841e081b5016a18941268163110e22bc49d8aa9081a257a49dc32107b60d1440981911e7a0af41e080b51c4206d43128163110a093431784070eda0adc49d8ca50526181c4038333070e043c39789ad139227a44f7914500d61cac71480149393101c4bc862f080e201c5468a87130636f46c19261215a389c93449ad86660e1c087837d1462335492e4979863a26424afc055071d2546020801492870c841ed83450b4a204a49dc32107b60d1440985a506421fac79e805f0e7a0f6c1a28813032214c40138ca5052600cc30383331526261c54b8fcf070e20bc15e8e21021e36f41e08a8f016a1b3c366884f10a222244538f7f081e10444af92ea91830f6c409862b1e7a14c43038321118221c43f5492b8cfe3fa473092250029242e8df8bfc920f3a543f549059c4647ba452c6d30eda229247fc45122c6067a459cbc50f620d247d3429391661ec43d98015085622cc14987b3242521de43b8a7c91db264c4a88ab491670a4c302c833106210a48f7429387b60c84149860511662a1c3d28761051a0ef4203883291670f6c190803305262a2447f8a03070e2be410888b311da25044c1802111ee181c78988150ed6) (ReplayFast.packedGroup 6 0x19644e7871104ee09044d5823701463e74099424d849a0b8670689d2849b275c32c89cf049a269c1708381071626ac4cf8b7d022e2f040788c37136d0b8612689a713ae01dc03c805900f6015c02d80ad138a19644e78711014a028413b823704822f4c4d5428f81e24a5a126c9d700ee01e402c807b00ae016c05689c50cb2273c38880a501420e1c006824d04ee26bc4d5823708620dd486d8f20849b01dc03c805900f6015c02d80ad138a029405083791e9d05264b0822c815b05240ae89a7049a273c1c38e0d13a6270c38c8607135e0a3c38a89b3015a356c3c789a90f56275c41e8af1104e101c32782e109d626ea170c64f0cca19544db8abb137d02b630389af092612bc25584b1136e39fc32783451376194405682e0868b26047e88b8b01d90b8673f85911efe18947be8d090ca2203c19c89d7137e1da43a0428f82921c6405280a104ee08dc38390331e5e124c3c789a90f56275c41e88270c9e03bc4d984ab096226044db8665137502b64df858d107a275c3d581d7177e02b2126c24d0fda274a126c15d134e09344df828f1d010936126828f070a267c7408ba7137d0a3e38f828f06ee0de41c288051356267c2f48f31137e20fc4eb428f8e3e09344df883f10de275a126c71f0142028c1d382359296267a101c0a101460e2c09a420183ae26a4302418780be203a0a4c15d0291057e07e813282bb1fdc4e1415b90d61bba0a4c15b029201ec03c807700b6015c02c92730f461dcc3738c9715623bec3ec415b84d625c40ad823505b2153a0adc26b12e202320acc3870fea269a0a4c05900b601dc03c807b00ae1c6493940ef8142029c26740cb9052209c0de80cb01de2acc4dd8fcd136d03be4bf8fcd12f5032e336866914c9030e7c186a48107079c35d806da33a1f7a023c3a5253d00b61438978801b0a4c00680470f7e37d41ed83210526003402380331552283c12682111afe266c0148607005a01b4430859f0fd643e44528fce80db17dc30086290bc500b61ed8321052600340238033152e0ccc4039233049a0834540850b00da00b431b8814805b148410187690ed61b9c552872b00d600b400a84890cf60ed490c406d852600340198aa9008e283c1ed83210f7e0d041268d7f1336181c036881500522194480885d0422372c06b87eb0d2e38da036c24d00520a4c019800d1552011c5078d7f0c0e214c4448865114e217454b8a810a160ccc403923307b60c843df83410422266c6e580d70fd638dc48386cd154a49d454f877302c606a44994047810601b4135829300660034554824d0052181c1ed880706422a348d087491e7a204c162853110a6222402383f7000e07dc90f40838526003418e803315520ccc0418377071247444a189f481070a4c00683db06420d040418293001a2a5c39783db049a083419083410186298c067831d00da09ac014860703de0ea466a89cd0506101c0479197039a07dc15c814f042e177444c8be718b62192061c31d0e6e359c041c0dd13e901b6149800d00660f6c403832100da468418e80830682302c0c189f50f8a0efa041c293001a00cc036831d100e4684554833306ee0e248e889f512f2101c70a8b39139a056c3588a8080db0a4c006803315520f6c190833310263ab40c38e69151a0efc1c491d1080e25e44fa4047849a465c0fb83f6801b0934014820d052600cc30383db100e0c8419983b3001a000c02391a103de01b4505831d0752139494f840722c6465c59c81f70572020c54982170e5e225444c8d670196219430080ef018618dc2d740ef83de139418e83a90e5e0a0c4e6808f03a206a4441828b253e201c1008163034605242fb864b0d85032e4c9817f02b22e2442286e708b61222057c5dd247d020e126803303de282c2728407232e2ce410680290c0e0f6c1908a93016a060c06781ef09ca0ea418e872f04022734047828280db201c1498033008e46840018993001a0934014860707b60c8410a821100da0ddc1cc8341147233242068183016a465c0578a5f01de1774537859118b6214c432885d1c6e22244538acd08c23b8c06580830c4a058a077c3db0c0e00cc1268029001a000c02388070526468410a832100da0ddc1a080cf073228e46648183081a465c0578a5f051a02d40f7815d154203bc53e8b3f102a057c7e741798b0a420a077ca930ee605e43b080ef2339057e2c98c5a82bb084410a899302ba241c40a415d93261dac3a38beb0fd503be1358999029a2a4c10681cf0d86186440a87690dce11dc065876b01de2a82065c211042a264c01484cc815f2a4c0f789930b1a0ed42f3872d15822ee43278619102a1da43f18315063600548d9868114fa04342fe828f0a4a3f3a036c033052600340018807008e468413581ef07b60c840368a3906f20d0406789e301e2367a036c033052609340068003100e011c8d0826b1526084410a81ef132600a430383db06420ccc1d9915500da29bc06581790e5a1c6453e8999153621dc2cc866502ba36cc05785491b06057c59c88150bfa14946ca40cb87b600340198003008e201c14991a104d6093454981ef22aa01b4014860706420ccc1d980cb13322ae40aec1ef22aa385400a899108a6044c18d8eb30295032e0f788070bce2b045dc8e151322114c18d8e7a80db3b0c4cc83b50e5a2b041b440478066))) (q (q (ReplayFast.packedGroup 6 0x15cc4c789870f1e1dcc39787d8873b0e745d0437986ce00bc4bd85e1155e12b41b989671c2a42b21b9c367005e25ec1b483771c2a36aa1b4c711007600dc01e82770df61be4184898f130e1e3c3b987db0fbe1cb44bb8573099d0d9e4b18345816625ac147c389046b00dc01c8edc8453173c4b542198fee25aa0ebc7ef130d05663f98996805f00e401e802e81671fdc4c340a78e422efa052ca4f1efe290a051cd811435028615682a502e605a4286807480f7201c85e40798e6e3fd203bc07707561c9c3d18e25192e0c7426c87e080ef1fc43f787270f46325c18e86bd00b732e42af87e080b3036489f405781fa0d8c1b287e9037a30c2001c6fd00f601e403b805b00ae01640019272805b20445fd8af08007028410c80a513460c74059872f005a275c00189c704aa1eac0eb80a70fc1000e05289a30166275c18889b30fe6274c75885930e5e0c745bf800300f601e403b805b00ae01643878f7d1826033c4958229016e37dc56740a1816602944d1872f005a08dc00189ab02b20284051831d16fe0a3c4ec89af0fee43244d392bb04690a3e05980a513461cbc18e8b7f1d621fcc4e98f7d1efe033c1ea82292576269c06e899e816726fc1b48344805b00b44e180b306d226fa059c28f13ae270c0598159016e26bc05289a3063a1fcc59089d3134e27544cf81ef0752335495d8e2312763c3a147c02d1386086641e828e82bb16146a286be805b05744cf802d06ce26fc05289a306f2270a0aec1590142028c4e1813501ba1fdc4d340a78b0a0052016c07700f2016403d805700b62714059802d080e0862016c00313560d9c4df837313ae02dc4d78327005a26dc33f815d13661c3c05380a102b2133c2498c9906c10dce05289a300f601e403b805b00ae016410c8407128e272c414878f1fea1dcc939421982ba05640508367137e02944d180a319aa0c744cf8053026a0a241d18218816701dc03c805900f6015c02d80a50166268a016c07b00f201dc02d805700b249cc0ae89b306ce26fc05289a30142029c016899f06e6133c38789c706f344f45cd878f13ae37244144373814a268c249849d2246271a1b3c9c3068b029c05186a90c5e0a3a188c7370b1a32d48f7928f04b60c743d8801503ce11cc03186c482bb05744d380a51346057c1a2899e85c30d9c12d42038f122c920afc3a9062102460488074805b000c4d581590142028c0af400382ba269c05289a3000626dc01689bf05c2364442089d71d620c741018dcf133d0da6421828f8fe6274a016c15d134e056405080a3005a08d2077c257203100b600189b706d202944d1828f136603bc4e3871d005903be387849d01dd0a3e0f783970bce1cc46a8804f1a724ba408985f900ea068c0d29175002a16046b786c0800702944d183971c1a274c00180a51346056405080a306de42b4147400382ba269c20d8427135e000c4eb436980b2016c03b807900f6015c939434582b20284051894a85c3194432d8eb085a719f46fd42039782109c82d8833260e0364904415985c2080c4d3837d13560e244cf8159137e0ddc42182d313ae0da432d89b71ebe18bc4d783db06890da60ac89bf108636421a2c84310250b4e05289a3063a207436c8eb107aa2c62101c159137e080c40e8eb10fea274c421861f1cc5080e4eb81590fea274c4df88410c5e056473189be82b30ddc05289a302b226ac1be8383134e267c0f7831d19aa011c20390d707fe162c4e9820313ae20f411d824d970e1b1211dc54521cd080e2c58e23085647bc00a86c50a8a46d20acc159133e0e240ae89a682f31cbc5bf415986ee02944d1807b00f201dc02d805700b20c7466a8e15139a02ce3979272814b02cc4db8659139e093405180a7014a26fc4208786815b10045dc40a58cb2273c052838b133e01dc03c805900f6015c02d80ad138a1c440598159070e269c3fa89d323f2179c0f78bb90c320ddc0bc8407181a114a0acc659139e0294126883d02b2274a0bcc0b30cb2273c052838b133e093403b807900b201ec02b805b015a271438891f91056193c1da40b38cb2273c052838b133e0e044d58387134e09344798dd3080e1fd44e9883d1056193c7d585dd02f10296059899f00ee01e402c807b00ae016c05689c5014a028432c89cf0e2209dc12089ab046e028c09980f104060e441b842038cb2273c059899f0406086606e89a6816701dc03c805900f6015c02d80ad138a02940508659139e1c4470689d304ee09044d58237073202cc4db89b11ebe269c00689ae8167093432c89cf1c1a274c41e807700f2016403d805700b602b44e28711016620ac32785b30cb608644df40b380ee01e402c807b00ae016c05689c5014a028432c89cf0e22093413b80b30de209044d58237080e209489789b7073231ac1b940b380ee01e402c807b00ae016c05689c50cb2273c388824d1c1a274c41e88270c9e0d142d982d3137e02cc4cf8219876a47e2059c07700f2016403d805700b602b44e28659139e1c441268e0d13a60d14410883d104e029405082770476384c4ae80a31232080c09980b30b7221144dc889511fa1dbc10c833d10210d16126807700f2016403d805700b602b44e28659139e1c4470689d315e2101c05280a104ee09044d58237136e44bc4cf807700f2016403d805700b602b44e280a50142) (ReplayFast.packedGroup 6 0x193c0d581d70d4a29d44a08e1882fb00841d283eb166e108413a886b08a2078c18d817d0036039411340a5962e02944098e3f03af000c0178b17021a29fc5068a7112aa075c54540db80fa0e9406d823484eb0fac79a42358fee4a720c8c7ab0e423b6a03fca0d1086280a03ec23500fa24340358043074a04a426087fb04ea1fd48d0819100fe4abc56182770b36000c0178f39198200c45cf859116aa1b4c365885510da235c15f884c84ef2b0c95787fb23421fa45ac828f04ee2a2a147c7e90cb62ddc1ac85bc84ef000c017832b06521fa4660812906662d5431c827708260d644348ab30b7e21d4070845c84ef000c017832b02520ccc41487991eda21d43fb80e106cd01fe3fd91a104ee1fa419385ab019e0a3c1a887f7001e49dc1e584071056461c03f880e851f0f541f58813149d06463fd91a1098206441ea90d707d6143c147881304ee0c9c527428f8c324a44193840d133a0efc32781570c21064626087fb23420a3c17992af173e33045aa85910fee06442d6852d06960c9c94882e306ce0b7c29380150c9e353a1b3c003005e0cac1948ab308ba236a1a5c003005e2e7c6608f3908c221a4464847e857f040c7704191800600bc3fb92af173e330419980cf03220d4493b82bf1e7221a443a80e1230a391a15fc02f00060644199832b064e0384948887505c60f2c4348407083a0afc29342f38ff646843fb82770fd20c9c2d5800f019e0b8c1a892770796101c20e882b057f20a400a864f0f1e3a0c869428f8ff6468430c8fa904ee1fa419385ab001e033c670822684ef00bc0018f671e7209dc5338a8b12822e7c9498813101e48348b74277800600bc79c8f671bf221a44368ab3119221fc13b893913fe29c45fa828f0b2e380c0848690851f16a4230852f08fd09de001802f1e723d9c6fc8869119200c47e18c2b08c614a423f4275825213043fa800314e62a344ac87fb23423c5c5558c2b10263bdc906868d058e14bc4258d8511ca030a11ac07d121a04a43fd823515021fd4261423582521fd401787fb021a35d48d08b171056149c20a823514fe29c45458eef16b2368426f818313a108d6001802f045229d44a08188845300bc2938c9d25f506ae52181ab1489075e310809f08121292059cc2714e101f61d2822900fa09d42c382350166075c98485370a8a179c0f791590d8e01cc13b87d909da32c48f3869f029e0a3c3d18d570567007c84d428f86960acc98984ab0dfe082c0724277846a0e9403e82750b0e4c240f785e70d8e193c29b85450c3224340358721051e09dc067814f01e226346cf800e851f1d7c8ce87cd03a2115a11ac3a503ae01f413a858703de179c363864f261214dc2a2861900860fac229841f002a15bc4de87d90e5a08d4067875f04ef309c5398a7114d629b441e8cea84eb179c86b822903de010c1d2858d177202cc32587f701d208d2114c229076908d61a8814f24ee45941e84185877a0f0c0c28e5684530e9433b867b03ae005210cc41d07960bcc22741d78bce07bc2c684db177101f62f3807c82572104095406b80d60e044864159874a036e0f78905076902ce2f381ef1772420c26d8453015a47bc8fd81d10d3d02b62c6908309b6172203ec1ef074a02b2035c0430fee281201ec1ef1e3d00de5e28014805f261c017896700d6262c01b917d072e231a01bc96f006e1fdc11440398e46095c7d28287223a26a201bc1d706ce264a017c02f12c6261c01b87f7046a25aa017c02f03ae264c38a897700d6262c01c803d1fce408a02ccd55007726a4875403783ae264c1c38218805f45f4017899b03ae264c035898b006e0e041c5838712de258c4b581171912374c4d888f312fe026c25c825d080e2ab459a8982806f01644b7803712d6261c11a89631f3225cc0068158806f000c02c896f006e00ec13a820d04ee0afc017899b03ae264c035898b00fa00e448883910fea265c41e80b312fe32244b181310266036c067835107aa435c40985210c5e214c75a40b3805e266c0eb8993107a164c3128f7f07aa3fec1a84059807600e480e8372805f0dcc02c8967005e25ec0eb899300d6262c1c391350b9d016602c8983004225fc30d81d7132602cc4b5802f12f6164c035898b17ee258c5d1896f06fa173a02cc06b13161c8c017897b016625ac035898b03ae264c02c828f12c501662ee8fe100b10de639484b10bc226921b4d1ef1ef501ae0eb806a868b20cc41891b701b101ae4c9802f12f601ac4cd834512c60de44c786cb07560fdc1ff8967075225bc017897b007600e42e7836312d60c9c1b4897287ff1c4456543f78732109c6d543ab805e25ec1d5896707020e1c4b7902d12d50eae1bb802f12f60de44c786cb004225fc1d5896f06fa25ac1b4908112e50eae08b83ab17810d161a2899286f31e941bc43ab934203621bcce61006a20ca1b4c3eb1e422fa406c406b80d625bc1b4837d06e702cc4b543698076261c035896f0072407410c436786fa0862035c367005e25ec1b98379130601ac20383ab073a36ac4b3837706d10eae1b9802f12f60d9c1bc898300d6101c04d83ab215a259a1bcc67d24dd01ae1bc89770e1e00f44dc898f166a261c035897e87570d9c017897b0dd209ac1b48263070e26c44b5437387560dcc4b343ab86f225dc387803b006e00f426786fb0df2)) (q (ReplayFast.packedGroup 6 0xbc001818881f700bc00180fa88d7000c23545fb805e000c4a741eb805e000c0f545e3805e000c67a45e1805e000c59742a9805e000c15445cf800600bc71b45cb805e000c5ca40d3805e000c069404b805e000c02545bd800600bc34c45b980063b6201fc02f000600fa2cfc0031ff1162601780031c3d161e01780030ce5158600187c08ab3000c8b8454f8006215a298c02f1b1114a60178de68a1b000c31d450b80063c8a279c003005e21ca277c003005e2ada14ac003005e0a52275c02f00063652270c02f00063db226fc02f0006377a26cc003217d134600190b6899f00bc0019040899b00bc85144c3805e000c6be44a5805e000c600448980062fca231c0031e0911760178e0288b700bc6e54409800638c21ffc02f000638021fbc02f0006360a1d5c02f00062faa1b9c003005e36621b3c02f000631721b1c02f13a10d8601780031c2d0d360178e5a869700bc0018d86861b00bc42842f3805e213a171c02f10910b66001802f1b490b46017884c857f00bc422428f805e000c5594277805e000c4364275800600bc4344235805e000c42a422b805e000c4314089805e000c04442238006214a110c00310c9018600180608433000c43042138006212a0ebc00310b9062e0018b6c82b3000c017885e827f000c57341398e262c7a09bcdb91409008e011880e81b7179c91340bf86e236bc1b640ada4ae2a7a03ec73709d901ae1d2807d00d602960f785e1015a2ee2035c0a507d6435c1ea807d0fea036c58b85e1121a01ac02183a50ff61fdc1a6800f03560c9c7f380bf02aa054409b843f01e2005409c912b234104e64098363141a090454e40bf87aa17840948589026e005405f8315027e174c2e884e119661a6a09bc00f0ff638f46fd91a10c9e204c4ce8aaa817f16cc3fd80151c4602fa052c0db0fea01f42f085b3121a01ac1d281290ff6029409b835102b212b43fb818b028e04e42e881d71a561a4c05f41d7802a388c34d418b80e2062c2e8815303c61a6c00a83150d11062e2d981290ff604542e586ef002a2f1463380be82b30e9409b8351014a01f43fa85e100861fec0c585cd0ba6193c09c815903ae1fdc6df872108a6101c133820b05fa03648c641598902452c2774137814a01cc02182130446081c1028159069e029403880db0fea01f42f085b3121a01ac02183a5025206ac09b8e6d01b106ae0f18115029d05661038223014a01c406d87f500fa16cc486806b02521fec79f801b07a200dc05fd1a1017d00de9938036826f07cc00d83d10d36159c2b792cb0ece08aa052c13700fa17842e980a5026e01f406d81590356178402183a5022a1a6c6b785610ade04e4276835104321fdc1174219874a0d4416890e4814b04dc052807c826f01f406d81ab0fea1784486806b074a12a42568235043207a403a85d1026e4524110835084331fec8d085b3074a04a43fb80bf0ba2045410c8014846b0e9434d85cb03c607440a7844f01d233b20d5c3a503560364214823503d201d41868450846b036421483a508a508be80f822e835717842e68f3f04e9056603e85e102b207a40f18075035608d42e68275895a00da11ac1e900ea0e9406c830d0d1106ae3fa87fb2342078c03e85b3121a01ac1d281290e5a0c6c22881ab002a107405f41ab8bc212b4052818b05b232a20c5c18b06a1056603e85e1074a056425684e102a6055408a80e9002a01d4186845882b31fd403e85e1074a1fec0ac91a10b9a388c06c415981b61fd403e85e10b9a0e94094864f02b20364214845282b31fec22984071056130c54040db874a05640d590d700fa17843fa87fb0042468406d823504ea00542e6864f062a113c20380210ff646843fb8d8a84eb178434385cc846b045434585d484571fec8d08dc11fe602ec54b40db804201f42d9890d00d604a43fb80bf05c6036a0d5c1590fea1fec01091a10355075e0729149029d06ae039807d0bc20e943fd92710b1206ac1f582e30432036c65184ed0a824b420d5c02100fa16cc486806b02521fdc05fc003005e2a5c5238327157a267420680bb1ece15640038d868177000c0178327157a26742068d9f1e723d9c2ac8d87011202fc05d88a70fd633241e182bb0e9905663fa87fb0042468403e85e1121a49c40ac81ab03ae04dc3fb8a970ba2490400741d783c601f42568015062a12a43fd927102b207a401085e1121a0e940eb90d700ea0d4485282210456003c8a4815109ba1f743c78abd152d075e03e87fb24e205640f485e1121a16240eb864f0ba204fc33885350a8247820ebc0210fee003c4ce8a96835700848d0927102b217840d5858909ea04fc2e941ab83d217841d290d70c9a01d40d583510442174c09f8d7b229235a427941ab8bc2062e09b85d282b3078c06d8159194602920acc3eb00860e9420e8c6707960a7415582a725fa089c07681472299036e1f584a9095a005420e8c6707960a9c07640a58bc2173203ec7f500d6243403e802100860e9409483330982036c0ac8b1702fa02940eb8407085210ac00a818b1486291452086510355062e01780030a92043426083271ae60d8411b90b3214e3c1c04f8103046a21a4471827500ba062c0614275800600bc4348875211108d611e8247140d075e001802f0252008405283d5162e114c22881d503c60c5400a87b1106e) (ReplayFast.packedGroup 6 0x162c44e90d7165a070c0f6808f02e917960068a4314ee0c7439787e3171207b47eb8e591a0219ca2d7c5d90b5d176e1c58dec8b8707bc1ca83eb0836114a2d7c4b10e42308c7ea811d0ba514e67b185fa8a0b0c543e48bfc897710a42158015087a018c8da44af84b633542f943b989f6188c2fe43ad8752351a1d3c3910b16161470a8d0c86af20743f98aea863316348398bb885fb1f942d485ab08c211f406f86d30d9e2a62175c31d25750766397831d195e3fd20adca0719d62822075c6330ed640ea019c5af0672205200ec7ef0066076400e87f10d79007601983190bd207643f783570b6a03ac1d6815b0ffe242400e805f14d220541ea83db09ce2f8c41d82fd0cca3bbc1758157074d0eb648486250f69056e484801d0fde017c0ad883b17c60eb20adc909003a1fbc02f85f702b60eb663184e6863300743f787f10f8a20ec1d69181063228721d6c7c510761894075803306ae16d43f7801d00be1c7c4848f4714d21994777881502ae0f541ed82eb09ce0e9e1e683d1083e2bbc331870285d700cc1ab85b50e023c9c383878f041220b420383b881d7007401985db05d603ac33a84af0b9a1c7c25b932b10090bae484883b006600743f783ad0e3e0e9c17544398b263aa2175c7ef05d50eb68c0883b0fe20c6657b8b4b0642056c27342fd821a099e332843884c3288406e89ee803b1fbc3f88319006607644038261097617a40758999075a35740f7815305fa073c133801d0a0912ee484880704c203ac41d89eb01ba2f52130c26103b200cc1ab85b50f461c7c7728701100a124c33c85db07362bcc4918be31076123e6848a688737065c25d426187360c640ec80330f461c7c7728e330e02198c130909315e509863d1871f07363b9433187611a4e07b43bc8be3236609844018ebc86331fc424742fd82aa1b0c3638319034a3932133c5e9074e07bc1d6815304ce0bf472781cf08ae1f5c84142fd875a07bc36c877c84cf17a40f783ad02a6357404c85850efa420c36485670ad643bc0d28475204e31f2105c0150b0a19f48cf401d83de045c18a929f08ae4c0c0d1826705fa082c00e9148895f19f46b0448f83b21af401942618f461d220ecc7ef00660764399858d0b863f8c568856b200d076601985e50f3e163439982d3238a3f8c02886811e2a123c00a85431751056e1cd841b02b60dbc1b683ed07de1bbc1e982fb18bd038607082f310f101a601580270b5d00ce019806881ab32dc99380d903b100ce06a803280d31fbc53482610fde01a40198021107638ac2f5879f14b1113634b847e84c324244338033004220ec6e78e2a830744cc2eb4069889a00ce03483531c5616d441f862f0066139c5f1883b0b2619544158183104d06d632a882b0a4e40dc2ff81b50bc1060e29385fd0bfe06d42a985e080d31fbc0344077816a060c0b0406980d220ec03b85b51c5620fc32a88270f1e164c31791930bfa30f481d40779c5616d4257862f0e3e20fc81d81870ed201dc3d18ee50fb20bd472e826104121d8a034c7f11c5616d441f8068895f1fbc71584af01d620ec2c9862f0f3e354a257c7ef0e4a1ce471585b5107e18bc3f8800509ce2f8c3e084af0956414c3b4805f1e6e3b943d18261041214e23e0cc97030d1ce671585b50f822f8c41d86550e7220fc317831d180641b23e2cbe30f83139c019c03312111ed641d8be30066139a3c3c3df06e5170e7e485c28e9b05cc1e6474991e2325c81887668d8313840eb466385f64bca28ec20504c5113638f886e85f3066437740df81ae037c3034195846e276203fc07f032a16d441f8e2a852720d49928830832b193c41a864f085210ac576801480ff201c327863b260a4684421802114ea0a4c3608b2700fd016e18e872300b61c0203fc64f17823084010807f06fa286c3fb8d8e80ff193c5e2807f22722f04610802114ea198c333859912821474226819505f22a1c194c35b06560ca496e84888a3b101c210851d064e47922acc42b260d01fe89c87110ab201fc01a8015063a4c1a2acd1390e1a4aac3888bc3063a01fa28ecdb30ab10be632781950fd50a4e2cc8843100e0be4610842710723c847bd81950f1e479489c851d0526286a28ec1290eaa2f4c03f82370e221bd217cc12912820be4193831f23ca286c59b842125f20fac66e883722722cb43c7804b00fd0be61c187eb05f206567bd844d217244e20a6c14d032a0332134c269216a14723a3c87f04ed0e7e257839e8e871fdc53b45df8fbe16142c585df0029056e1cd8b7b0836056c88c4741883e4672393c97120951bf64198f250ebd15763b9872f0ebe15743ec46f18136025c25f46e196ea3e7c41a46df97de3eb42108f9f0ace15ac3da46d9a2aa0052360c9e70ca227a2358c1c106dd1aa632786111ae91a6604c8097097a007c134469780c2233a349c1d120991a4608e8ff08a07140c450828e8d132e744d490510029196632c8014842b08541f08c508ce7351400a46719fda319a334d10b151d19662178ed48caf2a84510837d146d194e3b6876b03ad18ee5448a6f22f619440108a7c843735e4505821b14710d6e1ad85be85470a8c03a4229907e08a231ac2d104ed18ae53c8bff14a918a617988888c0f0afc0eb460184ea075a1bfd0c908a10d9607e837f06c9000e0018fce805f00bc00186528313)))) (q (q (ReplayFast.packedGroup 6 0x1dac1ea83e30426114c44681dd1d96279c1cc85dd145e032c2aac31f1e71142636581d90f1e20ec53e874314321a840068a4318a646943798a65093607d441e8827105206f417684f283ff07643c7883b14fa1d0c50c893d0e7a1fcc3d2919d14fe2a040f3883d104e193c0068a43083e08c4362861910260f541f183e10c02114c22a8521063641ac03a41d98e8628640ff8dd714fe142453b81d914f61dcc0068555148515f62c6872d0fb107662be859d14f207fc2848a7703b228046eb8a7f0e86286441d8a7d001a290c2d28a81106e2ff491886b519191696388915b0d9620f40bd8c81128e33ac0de85e08b3b07fc2848a771bae29fc3a18a190e3224cc3ec87db03ce162c18d845300ea00348358a428afb20ec53e8dd714fe07fc2848a77171207b422a8505150220f43e987d5062a1da439e8743143200344078a430c321b143278ceb14f20f2c6958d21002a33cc2be45558796339c3af80910799154e048875e8a13375c53f8743143214242c590c9053514266eb8a7f0e8628642848a7717120fbc14d450987aa375c53f81ff107629f43ec87df063a112c18a8a0117fa2a0441e88130c321b1432785c914ca29dc415870d127a1cb438c8a5514f218ac6628e93171a12743f2859d0372062c37b42f785ee2c94323858b0f121b1422587de85ef028417b8ac50faa340a17bc58b20e244543eb907c814341cc40d8fd71589024615582a5014200542848f5d0121080e732845a83ff20ec53e874314320bdc0ff837d070e0e2453f8a2f1402279c70a831d0b0a1f7c10182ea85ef1d0c50c8dd714fe0bdc2c2844105350bde41d8a7d0c0a2a046eb8a7f107a0bdc203874314321a843ef8769101e18644878af11056106c3278a2f0d8a0c7c7b38c491a2a07bc4ca85fa8883107468f42f788820bdc3a18a190b0a1f5c3ea801520e2107c14d8a7e8883110417b91ef0c9e101c53b8a81107629f43f98b5b14fd11062228441107629f43a18a190d8e1b1435c861914fe154c540883d001a203c521876908361f6453b8a2f0e3202522a9c4210535118618e83a308a10e863968a7686c32e2453b435d88362ec21a3c74303fd030e47480c2866f33747e542f38c32151a0ffca19107629f41c489e706fa28bc1bb81ff1ebe0a6a162c5c924dd07fe0ff883b14fa0e244f3837d145e0e1c500897908360a6e0068a4284870c7494f41ff900e2c5c41d88f714ca204c19d8c2683eb035454041c385e62242097c00d148620ec53e8a81107a31b41ea833d083604bc78986370bca216444681c31d8e279a0e1c93d107629f4540883d18da0864466822111320cf419b81c30b5a11840fa41c3801a290c1d581c3140201347388f78825f0034521883b14fa2a0441e8c6d127a203c6ff81ff0b5616c42ca852f1f3208644f388cd038611fa084ca2f021200345218e75025e20340ff8f9904f641841a141ff907629f4540883d18da24f4532810d229e4a4c613821906721fac23081f98d9e0b42097c83b14fa39d45178109150220f4636893d10260d1c19f8f130c6e179406785a501ba09ec191887d1b86037c532849f194e4b92084c00d148620ec53e8a81107a0f844088813058a18647898347019e169413d8dc30aa600f40f7839914ca090c52a409594f220ec53e8a81107a0c7c36a883b14fa2a0441e831f1e722e0c636893d0212091404a828f0bca37fc1b040958212025449e883b14fa2a0414d8a01107a0c7c79c8b8318da05ec81b8b610fca07fc53a840703f233544f34095848a08dc49e883b14fa2a0414d8a01107a2e0c18f8c6d0e1e1bb43758a5515e21fac0af835d09a2116c13d89e7025e40dc04a4109927a20ec53e8a810536280441e831f1e722e0c636901d02122e344ab90370aaa1c3c53a86fb14ee295453d831d0ee60e82084c83d04ea0a3c11581d70bca2204949880f1bfe14bc64a8108853720f418f8f39170631b40068711042a09046408957051e227c2f2829b1bfe47241b046018446000c45d880f07cd0ffe0de8c3284db20f45ac92930c0107fe41e835d03fe20ac5b0827507fe075c94984f283f30c7c06e8ac70b5604c413681f88dbf0ea4071814a8db326a486346bd935240ca34bc42308a919ce3d187dc8bd735246fc85e08bd30aac00a4417882e17844628e41112643f22b3cd49045114063878c52817b187c66988bf01790d3664e86a3101e204c1a6852b09b111363f28c3e8527113455086df15363e7c3dd8a930ee61d7c2b38292889b3e7c993844d004229f45378599084e1084280444d95261b2c54d86e10e3217ba000c009000211322f2c625127a18dc10941f98c7218dc1a1834103f20f847bb82188aa70c7420d839708a243240bc8a7683eb03742d586390c6e019c2d683370fd607e40fa847e81a30e2406e8c4701a20d1c19182bf07c2075a0fac217179e3b1487841c3927a20ec53e80dd14ee0e243f287e90b2a165c79d8d0f06860f840e1847d03ea173c3978a0083eb083449e847708fa1b9c10c80610ed21dcc16888e114f607dc3a987570aa6148a0e1c83b14fa0e2406e8807127a16b42d887e90b2a165c79d8619162e18dc31c834307aa0f842e7821914020b440fa80dd107629f41c48343041a29dc260812900a623ec18e872f145e2dfc142835f0bca101c2c2845503b2079c64241758b0a) (q (ReplayFast.packedGroup 6 0x9fe01b80450f4a2c9c4b490dd097d076624e835a8333007454940b183321e9456b881f016106663d288310f4a1dcc3af84f90c9e1fcc0108081162e164c2fe401ba292175a008c0210f7200743fc80111e1610c40ec837505f6081c6798d210332008440e80b7068e3c4c12b827f0dce11dc1538be70b51004621881d906ea004410482fb078e3b52008c1d91ef2035405b843106ea00441a383030de23e52008c43107a6008400d81cb00210d1e13187ab1b3a1c647ca856b21b242c2153c0d90ba23e542eb84d50f622e3a0ecc43100420a9c0ec83ca854f0a9c2188021068e0bfc63243479daa0ac403786ee854f10c40108361054e0d1a1b0d16700350d1e008802108620d1c62581cf01b20a861cc8122833310c4010808106c206647ca85c100360a9c10491ef01b20dd454582a114e1170621885c106ea17947b98ed48bcb06647ca8157016e193c0108081162e3bba2e0c0f103323e5432785c10042020433f87f7022e2a2c5128dcf13e517066198a7083330d8421885c10bca06644978ed483330084377806f033232fc78545e5886243d41ba45c186c210c401085c100370f2c00d83d28b830d8417f929a86c302641b081cf1f263e521b0c43106ea0d847ca90d90396403a1b0c01d08620dd411b8aa715461e3c1b08cdb049e331c5068a9d0e2246922dac6e70fee1c9a1b0c099003e0d847c945538aa61d822d0c0e3019915e63d980148a13142459344fb884e139e5fc883509ce0db418180d889cf20c486a80d8803b1fb400e8dd48993008404042cb83d625b2103c20705950f3e6348a668697151429b8762868f08240ec8cf28617026404b865885f3348c03a429b89ce2932124c5b5155107ee27f84fb0c0d002e12481fb0016303a14cd01123d102ee5b083270176001c1a5424b8b420a3a065c2990309021619282d08103020453c829b010a2c9c54040859bae29fc17c8a7b0e86286441d80cb11ee29f41a3808114f20a6c0068a43103a02143cc85270aaa2bc46ba8a2f080e3ee453b87190d122f6c08f8cc719b502160658a751076375c53f88f714fa0d1c0408a790e86286417c8d1b127a29ec0758e2f00c223a411088ad0432226c109800d14860c2c1e781a9010a19846898013105628bc35381b91f7215e45008715049629dc26487190b821a2453243cf8c02197c14742f98196375c58b83cf010229e414d87431432375c53f883b019623dc1a3800d14860be43d18a751a362a0449e8d49101e204c6fc8769058e0f543af876104260ab414780912232155451743cf810229e46eb8a7f1076032c47b87a314ea1484319880f14ee1da438c875f21261c0217cc421228d0a6e6eb8a7f010229e43a18a1905361794540429b9bae29fc3a18a190536032c40e86951bae0be40d4864f107629fc47b8743143229d449e83cf14f618060ac8826879f29dc0408a790e320be40e881cb0e861dcc95a87a31e661d7c62787bd079e1b9a17cca7701960be434d856f0c02020453c84b91b390be66eb8a7f0e862864006808105f229e2300c0cb1bae29fc0408a790e86286434a85e5801a0be22cec31d0e463512284cfd901b103be1cb80ee89ef0fc42108f21106648240e58ad8812b1bd437c86cd0945020653b8095010104be17685e0821b1d7c72e87dc8213149c2f540958b3a20ec0658a750e86286447b83470c5e13dc374893d101e204c1f08509021a00dc04a8109025e28ba2cec83b019629d431788f70e86286440788130a5e16c48a7833d006e04261a386e90e86286404a81088a131fac2d586cf0d9a037a27bc297102503d607a84de88e7104c80043e5858e22e447e8ad307c909ce319827287ff1db47514037806e416c06c40379e9600da1e2c84125b5006e0cc801a874321044ce42959e720a521b0c1cb220d0be697c8a4284f706e41ff41d985f20f4a068c3990c39032e0ec80cb0f8e07d453f80d10c3209ec7eb836084f70764327827b078a2a0213dc1d9019607d453f878f107609ec53e41f58f8e1f243c48ac5164a19240f684550d8a0c140e8856f002903460ec80cb0f9220ec53e80d1107a2a043d987b123de0054459806308e5034662a80cb81a218640658a5504b61d0c50c81f50a1229fc41d8a7d019629542c681d90f1e0ed42f3825f0c9e2a0413dc83d104d07d62c689e700a209ec5fb85b1021a11dc2ec83a109ed03462ce8a790bca032c52a858d2612142453f825b14021d0c50c800d148607d44f38743143209ec06841f58a1229fc41d8a7d019629542c681d90f1e17640fa92c50d7d034641d8a7d0e8628641c381d90f1e24f4532810d1042309c5e886370c7203dc2e780d08b3b142453f883b14fa032c52a858d03b21e3c2ce45e5819629542c6850914fe096c50081d90f1e20ec53e871114f216763d589a91502079c41e8ce30d8914263a18a190196295412d8a010b1a142440d930907aa0fc44f38e89148514260658a550b1a32f418d83a10fc5032e0658a7683ff34a488a40cb83b220ec53e87431432032c38687150e1e280453c831d0fe626a43f18a7f04620a6a065c0cb010105e618e8178827f367c7b180f5027d032e0ff8a7b03b21e3c41d8a7d0e862864350893d068e142453c87ab0e3224cc54081a903ce20f4413864f001a38bc521841f04621b1436387e30c320c7440788131402) (ReplayFast.packedGroup 6 0x3be423a47ef8ed61db45838c6d0426251c81b8d1308260a3a3f6c199103a17d438987f30e9618bc3fb86068fab17cc3e6d311078d119e40e819908ce1c4e3f9863288cf1f3430185f3078e007425d81990faa2c0c67583530bea198432f84670bc2251a233c597160e17d432f85950cc2062c7d784670e263062233c6fb0b2a165c583846711a61fdc17191c91c751f5e91684d48fab17943ea8413082a0f1c2f985f5160e42f485d862f1a32194c81b82748fab007441447cd83321fcc40e81990fee18aa3c9c6450f251f2607683d28f8b0c7c14d80110bc912ee25d829b064242ea25dc7c90f8a17d41cc841b0f9a132412484bb06dd1f360cc87f30f8a04a4583874b002218cc0c447c98bca0c7c85d460d8e1a1c6430647c78caa0d323e2c1990fee01ec71d874b08621fa403385f48f5f106c1e590c317d2114467982c88f27190c03a460d99020f1a103c097040e386a304c40702831fd41f890171e920f343228643122e05dc30480751692183418d801501da114422a84b303e205042eb4749863a3a9c39a46d982ee0f3233fc5bb0f5e4142310c3f10f7a437c40d87ad1a3916ee3458687002915de6e78430898f0e1421844bb81e2045c2bb84d48913183c8d6808086d312d46ce40d981b22f02195c6cb0f262c52060cc7316060cac0fd80c0865b040c17140e18da61b446138c2b07723bbc05a8530814f00dc1968a11142e029c50d84c9123a040c6388599014624a40108a21097631cc51284f71426135c30d8c270c4236d4070432d814e286c71d8929103a109c0108a2106d2210c51284f7178200dc5a187b317ce284c3279319142e287c0d4839713ee1c4458185bb065a0cbc8ad84888977286c71d8929142e028c05e4369814e286c2648bc1006e285c98c861b184e0e6426389dc814f315c71d84bb0b0219fc05389f7062228543878a1d143e1eac48540a79c7612ec2c0867f0e2a1c4450a8a1f0b1a029c1b44581a10a335410d44bb9c7612ec842867f0e1a10a48f79047085638ec01087b10b0a1f843ec8445063a0c6c36289f717be1c543888a150db2287a25dc42923de411c71d81ef0b0228542c286c509760bac10d89f70e2a19fa2c0c581246919fe50887c50cfe02dc26b467f8992008451089f70e92101c33f8a170b322c0c1008a1e8cff0084510867f11de3dec3c79173143d1d261af8add046e287c3a48a1c8f8b1f1401b8a168f8b0c4450a8a11099216643e28cd513ba30c407e864f18f63dec50f47c5863a411c3d885850fc21cbc50e40bd9086166405e876b19a51f063d888388f770ccc1c48727001a27ca35ec08f0d79040612e8100855b0ab400a430193620c0447947298cde402c66240c18fd20302095c65b02550aa624e82a88d3f18cc8c74273908609ca2aec7a70ab9154e81585528c9746fc39444f7806e13da1ecc06f07b117de2fb869e8c2b17dc32545198bee146228fc5f70a3d020630a80808c27184c04047b9a4a20202076c0ed010105be0b780808a23144404046458c8a0202305c60b010105ae0b580808c131824040417182e202020bbc1770101190e32180808d171a2c040467b8cf6020233bc677010119d633a80808c831904040463f8c7e020231ec63d0101145628a80808d0f1a1c04045078a0e020228bc5170101143e2878080805f009c017423b8a7a08ea2dccb6f0b7100b641e802c8aab0df42aa47b5993e42323c3c3dd0f0d1ece2138f4080b31c8402c47a5873232ea3cfc83d25251e760d3913a8eab18cc90b43b98b260ee22edc7150bb50e561c58bcc81bf009c06f4265872a099206dc0db09d903ee57d80fa83fb1cdc0fe4729a57e222a2e7cc570ea900a601485ce818f1ca40634531805614c23cdc42320bd13de05b84f681a33854068439f8e420e7a3bec3911ccd0b5603182d48ec714d447a47318e624ba238dc3a3228108ce38d8232850f1c7414347538e6e49b2169c07310010ab62ec82d281230ab404847498f5640ca3a3ce4b160d1d0e562897c83c300840f0473ba55617d239ccfbf09a91cce94e81988e4f433414d47259842179238fd139078d1bf672f84d4817302e42e046f7905e0662377c8c305351bb68e8824888df11bc77d46eb8ffa180a087c10f0c051b864d48fa481b343fc06c460f8c1e0202308c6110101185e30b80808dab1c3c24e8eaf1c921e6c3ce87468d73175c2af8bcb09791ad618a87dc8d4f28ec8e1880e8b4345242d0469b86da0e441cb8004803b00747214293803a0a4a257c01d095d195e00e86568437007410d463b803a18ea34ac01d195502be00e80ae8cb3007456441e1803a0782324c01d12c9191e00e8d4c8c6700748d0462b803a48ca303c01d2439181600e918a80ab007402a45ed803a17b2301c01d141517d600e8a888be300742f845f3803a2a821d8c01d0761179600e8a388b83007452f44d5803a29ba226c01d0be510de00e85f4886300744f843c7803a2a6a1ddc01d0e750e6e14283a900a50d864d08423166600121adc11f172d06de0158c2b127103062fe8603036e03021a2c39b0e0102c600e87f880430074058834500422a4a1a2c775008a1e9441883450df90d1e27c85fc854f10dc2854021a04202c40228a830162291c40e803717ce01140108b170f4a02c4418864f253a00840408a950bfe113458c83bb0fd5))) (q (q (ReplayFast.packedGroup 6 0x66236cc5851a861f6418e831b0ada01d431e85410cca036c357cc450b811ab6397872d0c061a1609c85c08c1b07ac2c287690f5a1f6438c81988ad317cc0cc86cb0ad20f1a224c29d015e07ac2f987690892066436586d10da60f1c3068619217642f426a876d0ed6037c613460d8e3224cc0f38d550cb1112626a8591089117be0f389a8889302bc0f58c57089242ea2b7c6c50c8e112c63f44498492135414e80af03d6363414d90c9089210c40608619180911262c580d103de2ef41e386c50b82352c31e429d853a066217fc81b197a1abc3569073063615bc70a8454853b1fcc0f580af18ae07ac3a5829d0e5a1c641e3872f0c060bfc0578423062a26442188769089218341d386ad1c760e142f74449815e1d2c14e872d0e320f1c397860305fe11240f5867508460c544c8843123e238ec1c285ef0c3237322f7ce3b0b8f10c406089d50535112612487f10b8217cc365813909a90bfe2e081eb23de172412484d505fe00546a5867685ff352c33d429d815e1da40f584491c2a1d2c14e82ff002a0c544c887e3074e1ab471d80c10977003414d44498b0a15bc3ec42ff878e1a1433d86812626092426a857d1a96170214ec9330bde025c0e581cf1666331c71d90651daa35541bb855b0535048e2c28fd6818307ac0578769083606643f781230db244641e5817105fe01d418d829d0bbe00542b780c085ff106c09183cb0db2162c17f80150cee0dbe283860e8247405c008841b2192162c09183d302ee0dbc05486750b8e183c306850700290dbe2c5836f06ea111c224860d09761b123f7c7690332405c3a2c7f71c761d2c38ecf9b0861183618a83030fbd171e864858b0836430c1ba84491dfa171c36245698e3224ca25dc58b16fe1f7c65487190f85048e864858b07da106c17f82b10976082405f83750892048c0e786c485ff0c5417f87de89770fb415885c904121b1422490c2815f06643fb80ae882718f43208ced082503062b4860e815f07ac38e80c1033217943b48e3b063e17fc057863d0c82432403a831b08261c6439783c70c06090425d835e8827350c3f1844120f902be2f28e3b0182132412481eb0e3a06643f9874b0fe217cc3b480af080e104c30682cd08611c4e0bb867b0c2518360f784150c1a005433d86d90d8a162c864460d807a17040f783151a02162c77e8b7f2496177438683c718a6135220ac5850cee1b12209c0c1099209242f280af082a104c2038e3b03d61c740cc87f30e9617cc583876907aa0f8c32982750a9218340f78c8d0db20052306c60d002a19740f383b108a51836264831508a20ec44da87d4815f1da40f5871d033203043f9874b0bfe179471d84c904921fc42f980af101620a22ffce3b0bca086c1bd872f063a10c46a1844119a902be18f87f30e961dac3b682cd068210c40f784671876164405784d50cea1b0a233c6d10e25030606090bc84630fc440d8cbd063641c43f18d4304621aec0b0cc8d002903062c9871d076617940f585f3160e1da402f876d0c4a1fbc12484670c061fec32988830c1a05840f38933018105862f985e50e3a0ecc2c9805f0eda18943f7824908ce180c3fd8b070ca6220c30681eb0ed21ffc49981a918e6200c218880d09aa19942ff85fd02c21d147c3480d9266201c781880c90072c1c40180d30b8105ce0b981d2901b107c8cf85dd0b161b0c3ce8614900b104c13a48038c4a42ec6488801980a13523ffc5f30bca0ecc2c98625160e030606083c68ffb163463f47fb80be119c2f287f72176086c18f87f987c637ca3f8c1eb00be17cc58387690f1e007438c89330fb61f640d4831b0b16138403a817f0ca5119e3f884d500be1cbc38e81eb08ce26d45ce80150cbb1cbc18e81e716fe3962233c05f0e5e1fbc38e81eb0ed20c7412d8b7f0e6a4324646846703da19723f8c05f0fde17cc12486650c4a164c2f287f71c760c7c98585fc8fdf1c7405b81ea8f93435c2c5919e8e3b01ec38e473f86f610c238ec74b0536003485d47138da6037a383c00d0e95055e0ab86128dbf07b436144bb880e115422881ef0761119e175872f063a2024029873506060a120f5c1eb049217cc25d84670f9a132235acb03078d119e0f5824903320e6e38c886e83d707ac85d42519e4e10cc0f9c11f0ef907ae23381990e3217cc25d81eb04a20a6c1cd8b9d03e6164c21a84410cfe05dc34585638c2e184c29b85628cff00545c5809d0f9115ce327868b0b761a8c4d485730d6910d65ec867f17b507ce0cc871907362e743b485f5217a1db43b584410c5e019c2d485ab086211dc21a85b50b8207cc23c80de8737066440e871309aa18ec2c882878fd61cfc41342518332207438981eb1775087e0f486de83d7066440e87130332119c3fb8e3b0e3a17d42f98b0703d6087c26a90bd1eca0b2c2f2421f880e26d438e8b9d165600542f2840d0536087c1288cdb1daa12dc0e381cb0bad087e38e8b050e0e12dc049821f19b5024e18e839b012507ae0cc89b50e3a42f43f68b9d03d600542f2828704ae047c7da47ed8c7620aa0f5c5f503321fdc71d8b0703d620a23ebc5bb0c251f5639787350fb60c1417f83ca88cf06643f981990976119c3ea85f3078e207438987d70fda1fdc71d85f50e961fbc2f2841b072e0dbc75d9029023e04742dd8ed5002a14440b884b30c1e) (ReplayFast.packedGroup 6 0xb6e1f48bb082af08141be80a7144e0b6c50d8841089e289459283f114261034415864f0caa190c0ab8cc8889f08141be82db1436029c51388411f010dee4138c2d0d450b6e102837d07d21602149c76920a5028e05186f6834b189420a40c7863a14a205cc205210a1cfc71d40a38ee60dec10d820505b60df40538a27210a02e43b48377210e0c743978783171228940f4883d018e069422785810852068c509814f081a20ac0518111134906960f486bd039a07240e8814f034a410c30940c78436081405c82db210a0df4053837b144e421c3c18a25171205fc06387850cae1e643cb8383091600540d4836307d2086c102837d014e289c41e831d210a160450d85ed0c5e0a4c32786a489170b6c10d820506fa029c1bd8a27210e1e3c8df437b840a0b6c1be837b05b608141be80a7144e0ddc8428407081a284c214cb8903d20fbc229437b814e289c3c18af114490b6e3c1874b043602e471d820506f62e2421881e909ca110425d429383c6323c08a82db1e12074a05cc769040a086c1bb831d0e5e1e0c5c487850ee60a4c05c84291c7617d41bd89cd086110a610d831d040a0ddc842837d139a286a05cc6ed0cae05fc10d872f063a026c10286a10c0a10a4842837d070628943258b9d091615e405c464b83d21bb41028377142e2ddc5c984071426432422745799252287c843870f01d620447aa92dd1a260aec1b344298d4218141bb8e3b06f610c40f4857908522e744a383c68af3101c206844f21920a6a214c6a10fd90a4e1bb80a706fa0a4c0cf420584360ddc2f290850dee0c743978205147a13242ac84170ed21e0c3c2819f085200542bc89cd146115e651d86a10e4a334a20bc31d1fea350c2bc420584361bdc397831d040a24b4508870714761a2435086a7082e1e3c3ee8739146a192c650858f035214cc0ac86568e731a2435082050d4e086c37b872f063a105c3c787dd1cba1e443af86568c971a9c10d86f70e5e0c7420b878f0c95105e2f286890e0e28ec10d8377082e31e43a2464b8fba157c32544178bca1c1c51d8af10bca42140f1820501721a243838a3b107a28441c48739002a0b7c0068d1b082e198441347398d121c1c51d821b0dee1cbc3e08a35173a25b439c47c18d4e081405c85e50d121c1c51d883d14220e243878ce9001a346c41381bd082e0bb460c86570f4e1e2628a875e8e8b0c7422783d50d42179451d883d2386204a353c6890e0e1da435085e5147620f435346898bca1c1c51d821b0dee0c74508908506ee28c494f817921921a22383c7f30ded1aee36c86ad8a2a19dc307460d8caa187c2b345c78a1e183a2e0cb2508060fc4562931f0b1647ec8fe90cb03fd08162f290850b8228c42e386ed1082086c102860d0f061da4353460d8d2e2022102c21b0bca42141bb873702be013c18e828b040a42bc489860c8d2f057c39b831d0606122c3d680c68d130034514460d82be013c18e8737051608145d8845900f24a340f189a88b8f1794842821b009e0ddc18e873702be15645e1828b190a14fc04782051fea067c3c189128b831794842821b0b020ed4473869302bd16be18e8fd30a531e245628b25075911260b88080870f0ccc1c3810e884711041e6429d8c7e183a0f5c6191e8618fa0e3d2b10d5906360c685f2834f071c1ba418d99d60f1a09ccfe50a5104d6039806f0c29030638c8688815f0a740f580af0ed2069c09a881b0e96030436283a70b0a38ec70a845306ee0e642e340c1834e1da40f5813503de030414d90bb10361c1a09ac1eb0c3204d431f813903de10c46e68de2827307ac09a8cbd063618fc2c980af034e17cc22a8c170836385471d829b0c1a4a641e341358c32069c14e81eb015e1da40cc81350c1a1c644998e1503ce3f2c2298399072210c471d880103ce1c642d7811f17b6331c5ee81490dcd04d60cc81a7053a07ac0578769031a170409c8c57026a108c3f187350d761a5a211c31d0636266436c8ec30e8904d639789991d8610c409a831b0db242ec7cd874a826b1cbc30185c113323b0c2188049217603741c287070536106c22a81d5026904e62f983c70d96135422484230e5e180c3e0878f02711f0641c8eeb0492352c36cc63d0c8201d2224c58b0b0a1aec70a845506361f3c03a88390c82352c1244423878e13542f986cb0fc61f6418e878f0272180a0c6c199053a07ac05787690b1a1cb42be87e3062a063426a842318ae1f0a211c76904b6163430c856d07f74a8c06d418d8e5a16343f1831504b60ed4028857d18ae17640c641a7853a07ac05787690892108c0cc81a70b1a1cb42ec87e308961b1a0d3d31f0e96069c1f683fb053615a60068e3a834f069c2b489991d8610c498f874b00ea18f43fb856f9f3638ea2b4d26f072e1cbc12d817900a634d403a4423815e112414e81eb0ed206642b484230b5e1a2421281e7023e2cac3628b33198e2f6c2c581491dd9108e2b48449053a07ac057876918ae108c2b7926f072e0c7421ec25b00a60c4c39a4423884610f439a46ad9f6200522b7c449015e3744060856e8ad3066422483d503d602bc397872d0c0626647618431018215a414d456f853610c430183d50ad33a2485d4449853a07ac3b484490b0a15a42b781988ad31da40f5829d089202642b480af0f82092426a81a70c1a0f1c00e86d90d5a)) (q (ReplayFast.packedGroup 6 0x1c8c4da908b0b7612dc34a86e50ac506562848195152d172e39185cb1ae5065618e872305c21d5c05189b5173a172400a81e7062e28cc4f58a1d01ba1dc40ca800e8ee30fc40ffc44108a906560f581ff03ea065438145cb958e08dc2e5416b83ce18fc30981ff02d62b123abc3971746014c5f245cb841a024a291c39707e2106c48f8ebb20523d2466e8ae305610f9e5418da313d505561d281e901d205521ecc3891db907de70a81c680bb0b0c06e8dcf100e172c5fb8dff1bf216c43f2859504ea09dc11a88b911fa0b4447083e703ee148c02e87710ead0c3e187851507b1187670a861c8eff106c7a4477b871227ba3b7d185133901be1f8806e8e9f16ec39f460b8b26186c78043cf94620f3c4f445e98a2e185a037c5e90c1646f439f85bb1a56482403791d707c91cfe141861302ee005236ed28323b1199e4ce91d88c8717342e8891b0dca185a281c5b3133a2af4206864f0ccd01be1f8806f02e2112436e85150a05182e2f4877f1d4e1cfc2248515002917a632286430efe01d4152860a8bc71e6c2e444fd9dae043a275c441219e3d2465e85e8894b06b42048ece87ef0c843328d8d0b3615fc6bf83b90da6129410984eb09fa1d3c1fb83c286fb0df4332840d063e31cc2cd857f077220b483a85350b121e5c1eb85e28bd31cfc2f447658f7e0e244fa81ef20f60b123a3ca3324ca29a23a2c591142d1cfe1f8841f10360f340b4877e8def19ec32b8613222a05ac3bf4535820624da23dc99d1732193c769860e838701241ca813103ba03dc0e141fb8a6a1462017c5930b5616a46ff81fb08f600ba0fdc5931bfe16ac16881fb110e3d5a314c0771bfe18a20fccdb303f21faa376c4d715ed140e69584be86531b2c19444cf8c36096632a85931a92133c12c85a90bfa149c728845f0a0510be04689b5108d10b63ba8553085a190c289442d885a43141e683d1085e0a9400a80750a2a191422446dd8cae184c32280748d7b193c33086131d1e18642d5462d87a219143218dea84b318b412c40778b2601da194c3290fd501de2d580771ddd1a665438ceb15090cc626883308ccf367c05d80f102521a5232bc6430b8d0fe68eb83e50c8a0fe40b8861318ce16ea324c747125103fe07f8274827311f423c813903ad119619586cb0b2612742328c450dba199c0c5457f8b26189c89b45598afe18fc562881902e2319c2ac86128c631e3c2be8c108c0b18fc33a829d0c2647dc48d85750bae177437245ff8e4232422edca2b1a9628b22e0c62301bd15fe31f8712825f06f409745758cea17322b4c5911052329c932812e8ab319dc00a45518c9e2c22261c0df0a1a309a24ac67b00290f963bf83e488db189c82b429d8cea0a72232c47909fe1254236408586460212004c00908ca130a29ec0891b25144e28785530101139650a8a171a96287a20ec32f05c50ede7e688270caa299a14fd19d1abe4284289829f00290db6328865514e502fe12780be86130c242ed823721861544223857485af046474842cb84ba02fa150c82b0f2e0bc465385e0850714543074281883609741b682a106e908a600f809b0ef60ac210dc1ed088a36ea102c63d0db2435c18d8779010611620d5c28105061cdc02941578a1e1d9205cc7d308a1028e10d80a3017214a40ab81ab05ae18ec11484c90dda086c18e80b9076e1e3c10282cb2339105e0f1831d0fc64b1c272853d03a2072430842cb905a101c983420584521324376865702ae06ac16b85f509aa38ec58382cb04090ede0ab81ab05ae17d411484c90dda135471d8b07040a0edc32b82cb859618121dbc2d702ae028c05c857f04350b5e0ab8377043602e412181ef0452132466a85c10e9638ec16b863d22c61054220422982ae42f40d5821b040a055c05180b902520edc3768417053608a40ab80a30bfe0662114c4d50cca201c2fa86330c3e344c114441782ae15a21dbc31d0ab2105c3978198835700dc318821b063a055c71d80a301720ddc20e807b0e961af4324824303561f7c2c582d7a19212ea0d5c5dd19aa090c18e919d0f4e0edc340841f035617548cf916305ae1a643e582828c93055c10d80b9014618c420e86ed1c7619242bfc57f0e5e1bda39cc5170ebd15fe18e857f0fb9192603d86330bea1d2c3c7919d0f4e00340f181150536110439c81d302ee195432447398c66193c324457f80f61d2c18e8e3b1cba4b1c038857f09760c742208d5f260e467235ec31d0e461af4383cc970a66366c33946bd8e460c7466a8ff5139a26a41db86811ee110760ab8e3b083a0a6c00686048d77170466a460582ae42f221fc43f23f610ec40d8d1d23f910760ab90bd0dda086c18e80a30172201c35d860503de33542ee8441083a32c42ef46bb82ae02bc0518199202617fc2fa46318436028c29480b88c1743b4187c2a523821104305830e8b9718c431683e7044622ea2bcccef0dea1bcc12385ca862f17742bc42dd862e0fb415282dc8d4f14541ec86ba8d4b3cdc815875f0a2a145c2878441002a1a5e864874c8d1326a438045818f6e1e221f2c5810ebd0b6e11a890304ea414c16383e50ede3ab41b1901082af086c102837d02ae0f541bb82da8c971d7c67c85818a1e01d22bcc5c91635154e0bb919d0aa514a634b8078891718fc40d444f973e33041474157843608141be837702ae) (ReplayFast.packedGroup 6 0xdd4646845504120b22090c12100f206641a9815d084e44ac7c480a70b261ec43d283e682bb2a0c54b805b10820db40028a4b1482166415083b6824301e40cc805b0992017403740c790822a5a03cc19900b600843ba8079018e0fc420d891f0efe405c673809103362b6c0b6919d12b6069a063ca9700b601dc9248a4480ef016c420800500ee290203cc0210332016c216806f801e00149228a9680bb0fc420d891f0c4205c40bb8399158a07c480b845506361e4a02dc7f300ba016c03c80c70fea01bc5398a2d142e0114100831f17ce4b52037c0c700f2016c037859902422a5c27b81238402135c96a4121808a2a5a063c07900b6315c20b81230fea01745398599222e2a7c552829d02322c0a03cc05d0fea29a402d807900de031c2cc805d024213dc26b92d5164e2d0c2ce92ac8243016c54b40c780ba1fd401081e10eea289c5468a9f0c360db49428c450a52298a03cc05b063a01741cb80c714e6016c02e831d072e031c88b806f0b3201e48c087f5053a0b5a063cbc1084e34143d94079863a1fd40108079144e2a348ce861b084a4c1c90a406f9ab2016e02e881d018e016c170812100de11340ca815d0b26099c534415d863a1c8c4da82310742205c0ae419587e21564245406f80ba29a403786650b32016c40e80c7024209c2037c06f103a031c02d812105c20c7402e87f50c7e135c22692cd0e4626d40ae801502d719ec0b540778cca210430d8b571a92149c03b85eb110a113a02dc0c70fea06540cc831d00ba091c753829f14d60e843d680ab00b50e861f88771088234b400a429f8332031c03787f5032a0a7c3918a8306bb196c4208cf0853f460451a9265143d091e00781af950628cc420876e832b065403786e92302031c21c419580de1ba48c0819900ba031c40e87f5032a06bc3868737233506be1f8831d0e922b1440b844902e22f1c2114195903a135c00787eb193e0f240ca884123222af2037c0c7033220743fa87751bde091c51a8a1f00de0b3434e8121035d01be02e8def0e7a2a148c18841133a29240f5806e848f031c3fa877500ba0a7c1708945059a176c123835789d6405c2c287a720e5091e05184d7001e276453482470cca167a166c7750c7e122c86086f7080646741f2429f8e7a0664166819900ba031c037800f053e0654534429f80de003c06387f500ba37bc3ba831d053e1cdc5c08529164a206c30c8d63081a3b2214fd1852005065664f83c90cb60e82063c05d053a0a7c88b80c705c2048c1ab819514910d5e14f911700ba031c091859323020a741ab8a411b1a378a1abc29f222e017406382e102460a746a58a3f032b1fd427283210b5d048e18e839706f20b8402e863f0f3600542c286770c8d031e88b8a8f053e445c40e8aeb03320a7c063829f053a066402e87f50dd2048a063c6e900ba20740638a690dd24a848c0819524f5031e3cd8397063a1cdc5c08735164a031c5d884591c2a33746a28bc70c2d0a7e1cb831d00f2467421286b108ad01e620b8775063a1f7c03c8e5d15b50a761cb83f106b9065632d8c8a824720740918a67232233a2091d1810b3228746c68a46824307bc35d82ea80bb1fd43f98037152e048c02e80c7033206540908357063a0a7c08b89a1053a16ec2eb8d55215a2bbc00a855f0fbd0a7e1ab8037053a2a0c4208a8f1522477c3048946853b33a45414121806e2a5c0ca812300ba048403d873d0599048609083a9018e00dc18e806f053a16ec32b8b251be20eb422c8bb10f26078c21f829f233a045c35c87de859b2a0c0f5c841099d017601b8a97006e0654091805d02420b34562878b063a1cdc5c08b2503d61e4c2848519001e06645418a332326210455e4519872e1e6c22c85bb19ba184a284c1711d4e1f5a166c31d0e6e2e0459280790e6a206c98983051f8907ae02e8121063a1cdc5c08b2503d606548c081230b260b341cb85231762101c59a8d6c859b164c8c08ea883d7048c2844121863a1cdc5c08b250eea01e47e9919d1792324c5e5405d806e2a5c0918437032a14640f5819900ba0e5c29181210b7617442e6891b0c1e185c3228d7a80bb065495091810246251402e8a1b142a284450f908710823e1c689857880bb065495080a3128a048c5418a8f14662a444f58b4b2326210456382cd1ec64b7455e805c8a33048c21b819503d60a742dd85d10b9a190c08f891b233a2b6a14ec7750f52497c72e922e83d71e0c091c12303de031c1d485dd08023bf488a4123806e2a5c0f582e1032a0c7428c83970bc60de4302863f053a184c48d85d70f3618846bd81230029181628c819503d61812310c3f10f5d18162c9839705c201ec9509181151e2a4450e8c191b1a08dc8618a468b5f164c96a45778ef6288228cc19503d6460421c860483d70b840ca831d082e07ac30244178eea0c741cb879b06f246745a8801486f3079c212845683d71dd40d781eb233a1f7c3af858b0b0a146448d911524461adc2e941eb813213ac37641af81461f9c50e89eb01ba0d040f58f52832b0654391831d082e0de42588b81164a15dc4d487e10e1206ba2bbcbc919261a52284ce3b0aee17d220bc19503320c7439187570a121b9406385af0c421ef472e89a9082e2a5c5418a33148e210447546e5863a1c8c3ab84370f0637bc3724783950627ac6e78a1c8dcb))))) (q (q (q (ReplayFast.packedGroup 6 0x13ae0228bd4899f011490844bf808a440a247c0451999067e022819e891701143994469808a44a2225c0450e491126022871e887f011437e4439808a3ea2216c045230d10ae022869e882f01144c24409808a18ca202c04523d5100e02292908803011431543f9808a1d521f8c04524710f9e02291d287cb011492a408b808a022a1e6c0451e310f2602289548773011455143b7808a28ea1d6c04513e50e860228a9c86db01145304357808a29c21a1c0450c990cde0228404866b01143c64319808a2a52184c0451c7612ec3a542ff808a2a54541873319a50bde010818685cf193c30b42e182860f3463384410b76145430b42d78b76185a065c2450195002e0228a9d02f609dc44d823511c22a8c4c293230016306200cc04506420c7c5278a3b00320042166c7df0bbe162c67f41ffa33a1f643ed858503fd0b265208fb914590b16006800e8543145c3b3429d8caa0a7214fc7690e0e017a14eccd30c3e1da41bd42958b3219947e68b59194e149c29e42718e461da402f87a31fe9099e3a680148213042459a4257880e340a129c585048f07b403d4239881a3d9c14a423185561d3a0ffc315002907e63dc81d283eb164c0fc41f1866e44620dbc9e91f322912077c0ef00a6095c37084252239069e317833520c106963d186a4832b01145278fb9147505c60f79155058905b6190831f05363e642f2416b863a4a3c1cb83790356094c64285c91bf505a602283210f89057612d87692086203c33a861923ed051631281b70311050e0b88d270aa5050631b847d1929041e1c48c6d18b62fdc78887eb08f20c8c1928085057e08641f085b9102103ee2c88c5b122a127463683891e2203dc23c82bf01f6075c28d8106824717642c691f70d921acc2e440ff8c320692063cca704d902c63248188814319d42e84091808a02c2041c675157501ee1f781fe80ef1e8c390858d199e38cc33c831500ea1b640f68fd7082a125202ec31d072e0de4370405b82ee1c4c17386d8808b1fcc3fa805b140a017403b804500f602440a0800f059a1dd450e8a970b2603fc30c931f197a02845fb82b7063628cc4f5808308aa46dc21d80c7192629a41da8c2b184e296423e847901be08e44ec40ff80ba011454b8141001e01ec16687751036445407f83d50a42164c19089451b1a15fc6528d7f06823a1c10c821101ae27ac16885dd08d2123a050ccbd06364c7c3ba808308aa048c17f84250d6e467405041418eea0d5a091c2ff0d8e161470a40ff8eea206c88a858b1dfa1afc0f386b3089632a400a40b58106115203bc19900b6281403b8d5900ba01dc048816b0c7e251450e8a9101fe122c05a81f5158a28cc0f69039082a2a3c00a831508aa1b6c04787d10e163f5c36484930b8a193c73f8a6881ff01740ca800f0d42201c1ea8b250a420c846bf8df5067e0d04108850d01be0eac70540b58c7e122c0fa8ac503da105470a845505ee0c5424a409180b60e1c6f1407780ee017454b859309ee315c091407780b6281404883530146017402d8945143a2a445a5859300ee291c1f880ff03de32340638a690cca4b5405a813714b2048657b86d10da615fc1dc90750a6a254c2c482e300520a3c19f823d206903fe02e83f106a62d2c02d83b113d62fa496a80f30b0a1eb4050864f0cfa3c7453440f38882005406cc1e708a501de4a2805d20722a3c06c80b514b22bdc36986d1081a01dc2bf8d7f08fa2dac4ec8d9f0432075c11e80ff05a102d62f380b481b3251402e86a1000227aa063c1ef0bba0c5c2e485851962028205ac1ef007a16343908319197a07d4722409180b6281402e809103de016c4a28a1d152228cc1cc8593080200f44cc8ec314d20fdc3108a468123016c50280911521027e1908c46812327ac02e809100b613f43508945143a291c000c32101ba164c5fb86270c4636d42d68d7f06861024014888d1d82000407981dd1d9502464f58a3300b6014420d891f143a164c048858d01ba0fc45fb8619202e07d456285ad05ee07b40b48477191a115400a87d30ad613c2048c41b07e229645fb8619202e07d456282f703da323422a85c9061101763fa87f303321fcc02e40778b2631cc6da85ad0b5235fc2e0405d80b601dc264805d1506031c3ba83f10aa618b480b405d80ee132454b805d012201dc2648a83108219245348a1d152228cc46d91850b2230cc04f87470aaa11a46398103173e18d2048c0770992016c0488a83016a031e00780c7000902d61fc87410169024603b84c9152e016c02e807709922a0c4208005001e0fc404880b508821a1c25c8b9d015617342eb84370286051422c831b0fa61e4c80b40b587e205041e681711589024602d8dc1230219a203bc05d014602d42c9807709ee008426b92d5164e2d0c3d58407085612fc2b587eb239608dc1af8a3280ef2a5c54180b500ba01dc1d98090816b00dc54b8a83006e017402d8841000a02460f5864900f3210432a88270f2e149c59a861b0b2636842f58eef0bfa352463980b509fe18d202ec7f50fe60172037c121144d01760cc807901b2024403783f100ba2a0c54b88410c15024603c805b0eea01bc1f8841b123e1dfc80b8ce701220aac0cd8adb02da4674131911e8243284c420800480df01e406c819900b601ba03cc07902420fc420d891f0efe18841cc80a919ba) (q (ReplayFast.packedGroup 6 0x19e003840900ce2a7c6ec8a8d12b212fc5138a0f07f21c44636880f10260b1c1ea829701862a941398b0322b6194c109845b075622ac77340678812001c002809100ce2a1450d8ddd12822914501871118da176c3b98087044628c48538473170608544ab81fd04ea075c3cf8a66810f18942c98bf70311019e2048007000a0244033842b1bca0e846e390370e221714388903707921cf43b981b703d60edc0a1831f0482486c5c18f39203a101c13a828f046a08ac11488a911ae22043c78ea100963a6c41386f9012a11742628f110d79019e2048007000a02443178bf5168a204c1ea808700ce287c4fb834d0b4a193c32a800b1441019e317881307aa0b1c0958b451a36030c0b18a6b1532281c2dc8f990ca627b406e820300cd058e3178813052e346c1638df91a920a440c2931102c50a4668d862f10260f541638df902562d141a9915d12e20a442d485b103723e6491e85a514d90a463b484770a5e1b9c001870d025d06e606e82610b4a276a043c4090c5e204c5fa82c71bf235245a2800513f611a450987110b4a346c001852f202216a42d887e501ba0cf47de8362800f102400382490bea42f471d8091010e06e4134c0af20a506e618e85f5217a1cbc3b980890bca0c7c0fa81b90c761fb44138245880e1e3c11442199b9e06220fac65503e318bc1bd41b98ee606cc1ea90c9067e144c10685410dcd06ce0a1800b1b521a1c2dd826908821ea418340898ee60c742fa90bd0c5e1cbc0f8863b06f5021e2fa90bd0c5e181a003c409000e2a7c6ec8a8d12b212fc5138f611bfe294463684f710260b1c1ea829701862a9436586530ac22c0c43d88d908b607d42ca8be7011228f4122835f203a06e420c80870f2a0a42061c73d000614ac29786a30b52193c2c9800a800f10240488007076606cc5c880c3150a286c6ee8a67193e31b43cf8b9f0462099c518822304f22a1c3658e2f160615a410c91e30109088e3b9822284cf329c636847324ca146c13642318c4a30140c442238836050c11483d30f1e1d741738826818710240d9800707660c74048872f0186088c2d7812b053a061450b422388122e4439e877303d6088c1d08357085a022c1db8b770a4e0d642cf42238c5e204c1bd83d5037b193c00540c3800e06cc2048b91076602441a9841b036e16bc3178bf50256204c6fc82c7142e29ac53683d507c604bc0758fcb00c21c3c0ea80c2836f106c39e877303d608a40a1878f0dae209c28782e68367102400381b304622a1c13c89411bba286c542869915e206f4636840b1c5e088c0eb889103ba06dc518831f08e62c0c231845b048a1bea0dbc3b31f323de40db8ae9124d08c60d989411bba286c54280910ee607c4518831f08e62e0c0fe86250b2602c47288dff09bd07f62d981430bf6101c11487a90b761d3c0fe800a8453050c95a87610ebe192c39c82ab0a2a0fbc13341f18ee60b7420d8529011241548768229219106ce2d9831d01221cbc0d983c91bca0e8481b81f107721b2c6759323128e1984203820f076e0c7c79c83310fd608d460c86fb0b2a235c38784a2841f14a4044905521921444259848508e907c639e877303d6050c0f8864f0016184c0fec6170a6e43220f8c82706f61e3c30c82310ec106ce2d983b3063a0a74829862f168a1da46a488131bf20dec1ea82c70c9e002c04481851442284450f86cb128e03ac23983310a1608d460c86fb031e235c3878b790b610616829862f10260b1c6fc8d49168a31b414b85b902c61b2c3c88947160605642ac85e10b2a23641748c0e82c72d143178003146e14bc80884730b6203741b1408988363e640f8400b8286185c28a8422800f002c003804d0112042e6f280cb8256285a044c409064200341d08357085a39fc1078826809b4cc40958a408017286c6ee800d1489001e204804d000e24a46f28a1f142628843178bf5069a0ffc3b5865f1d5a0dcc4a3400784d61024065800d07420ee420b86cb206e34445b88947157a002c044822b04ee0fc438788991102216c003836c819710242019331126229245258d490d960564300865f0ab2204c4a3812f11a209d414b870f05da45443f5404d863a024439784090e7a1dcc02689291bca287c509862f17ea0a746a48ead102640dc5b883d507ba02241158003114e22242979011019616a40ea87e90b2e3f2c0b184071c2a0f0c14690ec809b02443b9873d063a1cbc0078321001a0e840f590371a222dc4044822b04ee2264444888110b6042c1cb8007021a1e9c8ce8e151f61001e13584c1009a001a085c3b707e2367c55e81b30309001e19085b304d60d4c0fe83ad17da0f6462383d70216001c10b45599a3603ac2ac41599a3605622edca85150e169450145c58772320409745c1946e16944fc45b99a362a6451a81599c5e03ac0ac41098caa187c08445af88120e842168ceb0771032e5088a1f1bca284c26b920f081a27646cf873d1c42032a2cec7730219156671781d6825f251c675812f18310be667c82f88aa7026c3d385de84a71e8c18e87230f7a1f841298d26868f0d1c3af453589c234ec13a415983ae344c0ac88271052197c40245299ef21e6c9874135897642f2022c0450269148e02286148a3301143dd4011808a0042284c045239902ce02280b2802f011400b44ff808a3c5a27bc0451ded) (ReplayFast.packedGroup 6 0x24433a8055012a06c403d810707720eb46e3836d00921c444dc8c9b07b1041e41e8c6d23b606e4083834107c2050496b89fd141204bc38786cb17063e1c2bc4141907a169452e89ef028205ee7658213111a40fa097c9fd14121c3c365817b025d041e41e91db0fd216ac30c860f1236175c07881070b4a297487889ee820f1fa43f389fd020e276a03dc1790e5e01ec86486411712104a0d8c67503de467c2ee86c30b16161436c90c908823bc204ac6750ee6050c04a86d70c7a184a009c013030b376404e8a268027004c18441638e5e0c741bc80388027001c00981630d4202440d883c91bca0e841b68357099e4cc4284870f1b1a3afc6fa86cd0d9e040c62289530cde061441181b507ae143406f80b2836b37d419083c9194a130c15c83bc830b4cc41e48b71030a0a3c6e38d7f042506c6350883d058a24a450f8a13142e1d1450a920d16e21e7c24e8e27194e31ec387822b051e08d406392f5111223a41ee8e570af6204426582bd08f210741e041638026001c04881631bca0e84267933100f2062e94c83b880f31cb42c6877300721ff40f3867b063601e20b1c0910e5a163441e82c51252287c5098a170e8a48346538b7104da0adc1ff86d9144200e40f3867b0d8901e636c86c4802716cc00386a10122004c02a80791bca287c5098a15210e288441e86cb0e1e1bcc24d816280f302440038055002601e41e483a106da4cc420b83b90d961c3c1908d8d0b2a165c37a8b73046e06cc4cc8dc7080a062c7618411075a20b40d88eca8367015433a872f063a06cc0f785dd07521b0c92986d88367014c1d690150509058e413882916e2104427940798122001c02a801300f202d60068a4913f616945254079907a001c048831d016a1da45c481ed00f102d618e80910e5e001c7fa8735060a0c0c66a805305120a141cb820d001a135c62389e080ab19d48fb81630c822e22009c00701221dcc0b180131bca287c509883d00aa27dc8e38a1107d2065430c86d910260c6c1ea80b4832b19d4356860f1236145c2eb811f1852047202aca130ee61cbc18e8ff500721e3c0f383e9157a115c1cb8a1080270244003877302c619d43508013107a0f241d0836d26621c3c6fa80551332371c6bf91c7076e3b0c1d68ecb00920f6407881ad0bae0774249888d1cf211f41094055a6620c843b9872f063a157439580390fc6079c18b83ad01ba311c1a0820d07aa1b9c22a846f1639004e04880070ee6058c2d986a1058a0e841b6933116e206144cc8dc7238e01541db85fb1d86004c76583ac830b1dcc397831d1fea00e43c781e71052101c1f8839708ad058e33a91f70ffa0c6c36c410387420db41ab84170a020ee2075c71101971c3c4fe409d801a294203dc31d02f243243ea8b8903da105403d408b801a292451f8a4119a2140452540799e7a33440164067882a385422b40398ee607fa003c067007217d412480070812024404580050536065c03c408b8072019c2fa8249217a0244003871908120c7403c877303e901e685e80af25d9019e01c90bd0bea092404880070812019c002829b032e09a2033d0bd0bea024403382688073102401c8079128237740438a1a80f300e454689411bba286c04880070e3210240068c6d148a01e40cb81b3150e299c64f8e2f194e09b416f85550a4e28c4327841b011626a414080151b3a06d476a408b82ee0c2c00f856280f337740068a4518da250438c80671f722a1c0758a311c5e299c64f8555018d00e60038409012202741e48dd91bca022c32a8da10c36037412c83ad00f20ecc5dd882b00720fc2045c09d1bca37641e48091000e1c6420480cb000a4cc40cb81b307720d5c21684cf01162e7c5bb8527194e09dc2f0831f18e6040c2cd82d0819710246ec83c90e32019c1dc80cb032a4cc42aa831f01d60d5c267808b0b36113c0accc73065903ae4da85bb02c5032e68880cb06ba0d5a065c50325be0eda04ec0070dd2102404e802512b20864513409d8122001c0758185032e1c6420481b3013a12fc5138aa517ce16ac409880f0ed60ce416384670fd5027606581fb0122027432481b71a9205620fdc12b14d905660ac83af0c0106de8e181592219027638c841b0c5e204c1ea9119079605dc04e89a9050200546ce81b5896a03b20d9cb9d086a110433f80970d16058a0cbc7190f4602343b986a50ebe25c40cb86e7156207ea0c2c40901d6001400740258c3e195430688270a4e35246fc80250a7a18041a640eb8122001c38c840901d612fc51381e11812204c4078c6d07c20a5c5528a510ed21dac7dc89b5147a06cc0c28dcf016106ce4ac8be714e61a34639859b0b110616204857302c503ae048831d0e320a7403380eb07663ee4324862f17ea04ac3b489b506f6193c0b18a6d0592056450b4163973a110400a81770c2e184c3ce8537068503ae0b18a131d5a4b7c075416396224b7c0b14067863a1c643d187730ce6019c352842f0dce134c60340eb8c92058c5098a111442344455e83ff01d61b020b1c00d1452056452540678e321e8c2ce400788120244003800500ce09242fa90bd04d20a6c3b985f5217a18bc1e380c302c6025426a87ed048a25b20b1c5930caa209c3c78346812b050c04a83ef2192192c28787a905ad025604a81b281870d4c11185930369025600583150b75))) (q (q (ReplayFast.packedGroup 6 0x1e7c5ab8e270f0e204a025c095000e079c0d4809900261a8404880ef064200341e483a10b26012c1b68d4b15ee0d5c36786cb0d020ee42bf8773013a0eb42ee81150d861754022891b056612f204ec0dd1e22311c1a0847d0586084c110888d113207747658216809700340f3858d01be0d5c1d083c9013a18640508c27180a1dcc06783ad04b615f42f383b51b8e1e3c0e7804b029e0e641db409d83ce163406f83570e5a00f45dc86c5013a0eb40e88773169a12bc23b805109e21b9c91b8f1a81df4cc441e80ee81bf1a042ec86c6812b025418440b58ab642f204ac0130122025430c80b5028237941d0933106da0c842c98af70d9a1b3c36583b90b5216ac3b9919d08fa202406f8d7f1b8d050605a80950c32004c1628929144e287c5098a15107a040e387880f102604141ee83df1d6e000a05ac00701221cb408180b51bca00e4050d3310642028205ac0130206130404a8619016a289c50f8a13142e20f4332879f16ae30ac73f840f0822389c24f824a816b02340038091012a186405a4103800e02440098103153e289c52885930e5a00e494c8aa48207001c048801302063794998859306420e84396803902632c0c1dc4103800e025430c8103143e02445098929107a1cb430c803914420414388815d13ed041641e880f10260f7c5b8846a8207024405ac72d007220f405a8c5504b502560098095020604142728a26820b0234082810787420d5c6a5836c820b00345248a411a9628fa081c0950026040c4948a271bca287c5098a15107a1c3c5b88eb720863dfc1ee83df08d6000a081c08d012a004c00386a10122040c1e483a126620db4190859315ee1b2c1dc857f00721cbc4cc8dc7238e0edc76183ad01ba3c44024839508fa12941ec4103802603ee41e800d01df24c40434095812a001c048872d002600e401e809d144e379450b90771e99027604e8dd901af2944065c9d513e9027604e8321001a02861d08357245a0ee204ed331148233447a64095800e01ec048408d813a376203dc5d90b1a2ee435f81ed0b922e2418a87fc8027001c0488013011a0c240488013000e01ec046c08d00b7107c02d408d8e3226a404681ed0129023638c89a9011a02565c487d90fb6162c676408d8c820fbc20a8160810705e486482ea80f706140098007010601ec509809100aa28846f2883d07fe285c49487450f3e2e7c9068ca704da0dcc3cc8af080f7024438c86a10b6601ec4ee808d1bca20f450984d71422103479c85388107004c041800680f7177403d40838d42024402a8083058a0f241ab93310772133c04a836d01420eb40628dc701de0edc1f88d3c818b03741908bf70b3639a4732900d03850286162809101060d5c02a9331012a0db4267832107720f2435080a11b8e166c6c68df51afe1b4c4a980cb0c32143423e80c50b5a0edc06b8d9f13b20b8c082823d051d032e6138c2b08fa119a062c39903de105430e40a1a662024402a83b906ae0f2413580ef05d60edc1f883d511aa0c842cd8c73194a0ef418682b90cd5025638c858d01562efc00a81e70cf61b1432086d917123912041c091058a4cc404683f1012202341db832101060db433a86a11b3e276407882370142175c81981b30bba124c3c789a91b8e0eb441681a90e2a012411e854d09dd023638c8b9d0cea01740608e15086a079c08f8cc703f101ee7db81110141015638c88f10119004e02a83c7049238ec00980070122041c2f9801d00f61b2c301809509aa1a1404a84d5020e17cc05784c1025e10c42c886cb16062d34602875106460c94296845f0a61025608380af0be619d40d8843101ba1b2c7aa8751051a13e430786190c821b642d58b8908e21fa480a40558026001c0488095144e2a7c3508107154a01ec3658a0f0e2201545398be716060c8c192915b161603145318c450b0e06ec63d40c597ce29cc6ec86a1098204bc4fa928501ba2d3431b8fbb0a62161c74240558e22041c55289590d4201540d88a6313ea03740248e6522b60cac7658131035a13bc1478277092e11740428b028167287c6f283b30165025604a8013143e37941d98007012202ce0838a2100f616944fb409580260ecc00386a10122041c03d809512920e8454c8a07107a02cc53585910f3e2e7c6368e2f194e084c0eb806104da223444184e10a6a233c0ee816515e228d417480cb1332296c38a8ecb1c2227b410880f701e2381c06282be8197130409789ed169a2bd423f86d10eb102ce1d0883d020e2a644a486a100aa06c452d89ed18da102c717817a812b02440038013020e01ec04a80b3020626641d9883d1722032c38885a514ba29b41548591093a24545cf85c125ea03c407b80fb13dd03de20d81ef07323a7c8aa814b08a6098c0d190268197032c8cc40b380260244003810700f60254260812f01ee0eb41ab84cf1b8e105c1dc80dd0e221b2c05987eb07ca399419288210a5a14c207bc091000e004c083807b025e014404a872d0b1a13041d981b902821c4473285a514da27bc2c8879f184e2d3430c847717a213c407b84930a6239fc410864f0c623f5c5c44141907a2e440ad92d713fe48f4504866f0cda2bc413385ad0d96178457a82e90eb104be1da81ef007a19dc33d86d905a60052083c7730d4e1104114919d0e2618f418786d8812b004c1d980070d42) (ReplayFast.packedGroup 6 0x61409484d70b26027c85e8b071c760a6c26a85e50be60f6c20686250cca0b6204fc593013a0f246f2933106ae0edc1be83b8813b20f405840978b260d5c50b8fff13c90256000809100521c64009800700ba021404a81e7084a025c226809d013e1e7429182cf0b16150436385b5039e331a04fc1e71dfa19640e586d6813b025c0008091000e00a4042805d00261a8402a800f013a37640658a26813b00fc2c9809d079237941b683570772371c06283ac813b164c006809d0886277204bc091000e00a40008085012a109402e80510e3216341198097032e336c66381010152446458786d6812f001c048802900ba0214000801300aa025c0bf809f014b376406b8a26813f003c052809f217902962c9809d079237941ab83b907ee371a04ec593013a003441e802b142e28841ff8b571e9a0bc4063409d81f640f450b40978026024400380290002021404a805d00a2109438c8b89212e1ff418d8075090e3f04373800f09261bfc106837501e2027404f8097144e27d408c8c46813f156c71d409d9bca027c1d640978b2603ec2df8a16812b1c644d490eb20a236742268015096a15ac87486bf0d8e1f640d08b88810b01740f7839922aa021404c80d0810b1c644d480150e0636742c2825d096a1f6463e8b8901c6278a025c04b107a379418f83b680f737641f8804a80cb37641f883e6809720f41ab83ad15be0eda01fce3b016a0a6a000c0910052004c003803f00960004218856f217900060488007002600a401f804b0002376403d8a268003024401f80df000224a46f28a15107a18942c985ab1886063c0c485a918b6203c26c82c70272034c36980028003024401f868103ce025c38c8b9d0002110432e815b17b6065c28f8065076203cc1ea83ef2192162c29d808517120bca042cc431b9a0eb2032c11f198e05ca000c091007e037c38c86a100aa03ec1e49331077201945c4804b075a02141f883b70b9600046e340858d02079c02e8425023e2f6c663816703a50196048803f0e3203ec2c993310642012c1d680dd0b5a0194623404b812e1c645ce8316807f1c645ce89a9002a030421986db171639ac9948703177e0c544da82f50b1626645c4819f1f8e0ec42ee8111029900a601483c70492012c0098007012200fc26a8665003a1aba019d19d0ebd007685e862509aa38ec00e8c0508610076396858d078e092471d803d076a07bc0418033083e072c04285f3015e007498986cb0fb2018c68b4085883e1cb43b992b502921b9c24384830d2d00ce1da85e70e5a163426a8599078e00e42fb85f3015e15ac2768477217a18940199310807f001c01483c71c7642f40258013012200fc38e40499efa42f201fc16d262217cc3b9912d0416107c0ad40298096004c00386a10122021454f8959144e00a45398599009206a432e8a0f0e2202545318999093a0aa451e8b0118f603c401f80f713e902562cc8dd90b1a1cb43128c2b17ee11dc4fa80db0aa20ed2024ca730b3225646ec8a9f012a298c63d80f10c4a309c94280cf03de020c4f18a0f07320aa451e403f807e012411f82e50df102566ec8625250a3764312872d0b1a29cc1da80830bee15ac1fd4029810a289c6ec804b0026001c014841f02b601ee7cd89f48053021404880070026012c03d8a63144e3764312859317ee27d47cc81ef0106082c2bf8c5b1bfe16a451e8a0f191a11e418f83d500520cfa042c04b0026001c04880851bca287c04e8a171a9628540818094813b379441e89290766001c048807b142a029420f815b013902966f28091000e01ec50a883d12520ecc0a0809d93ba164c7bf90431d6e110c26c4085802603bc0428107107a029404e8d4b126a08c204ec939010d0216077804b0026001c3508091013a06a432e841f02b605741d683c906da371c06e859317ee3c4431384791cca0214765415b8d02079c2ee8115233e1b0c0e9858b0336148a04ec0ef0096004c00386a1012205841e483a106da1c3c2c9857f02b6014c1d680dd1e2211e40b28dc71d96012473283d9035a02160ee809d010a223a0b2c72f063a00e41dc8b0318320c7c11b83b7072e0a220adcf990106082c202809b02b505860258013000e20f40a0815d907a476c043415ba33a00542208315048e2e2416641418bba07bc1058315191a34041ea8f6b1df903be003804b0766004c048858d0e5a03bc1e483a100f60d5c33281410ee600e412d857d0352371c3c787111d5e3a6c41084930c52036c30c8477007a0f920a0c09100f60d5c332859307420f2420b83b90282371c3888b031a12128424f85bd04f620b20a0c17904b6020c18e90c9171207b422c8455072e101c1f3407b81be01ea077c0070122012c00980ef0207001c20f80910cba079c41e872d1efe410c1ea876908aa15f418d931319ce1d3411684830dcd03be41e807b012a02964a4823114d5025603d872d007220f426083b3012a410c3b486311f9a29b42d289fe812b05e412d831d251e43245c4878f04ae20a203dc72d00f602540818051014a03bc86484472581040e03d85d90e5a163427a85f9095a148c00a8315048d03be1da81ef191a172204ac07b0bb205e418e928f0a4607b4658824680970c240c280950026001c02589291bca287c509883d0c4a028450b80df0206285206fc1e70b1a037a050c625107a)) (q (ReplayFast.packedGroup 6 0xc7400080a319aa0bac0f78e1512761cbc04840058012004c85e8e3b0bea13540028c390861001600480130c7613541e386af01220024009863b0bea0f1c1248e3b217a102400080a30052001414d818d0c5e030a014c4c10252092485e840906a609ac0af838f046e22d445e8717183217cc04484ba802700240098a270216286a009c009000210241c48091002627944f489f513da000401483c50aed00a632d800107120eb41c3872f063a1dcc0f84013800200240518029006200b41c483530026106c01b8035085a0d5c1d0836d099e2ffa01bca670e762a1452b8a8704f2314a01ac409006a133453540358c5e00dc67e8b9110260a3419d8c270b5616c45368a5323221f942ca847d0ab21d6481b8d32806302443b980290002028c1c3872f063a00c408640298002028c0048091005200d4016cdd9153e2a345f3802d154900d600080a30012024401485af00020e1c051875302be093c0488731001200a4158804f0e5e102401a841b006e0f2c76a90c902ee129c0764035801200d40068a48806b00040068a451496468c016c1a7160500a620480291bb200f404640298ee60e1c397831d1ace013c0af8731081200a46ee83a1005a0ecc01a861b018500b639e824f124607ac0164029881200a401ec035006f2e44043403588361dcc11480319aaa4672016c1571e3601d428b8c7d043d00a6006804d1489004e0458409085a0d5c1d0801306d900665209283147e004e39486d48013002400c8e3b0002028c1bb817108620e14301831d06f2024439781790026014c1898d3501ba172400a80750092161436c8fd68033002400080a306ee05c427e831d0032289c6f280910e5e058c0bc801320ee014c1898d350e6a01d43b481ed0059006600083770012028c0b884fd063a0de41c48765075a248441e80910e5e05e40098053062634d42e4801500ea06242c286411fad004e2c685d904b600bc0b586e300f9002620480091c76024400984310032037402440198002028c71d8431070a180c2fa90bd006238743934013812200241248e3b0002028c00985f5217a3e6460f829a80270ddc12484091f32004c14d80191775004e08b84091f320d8414d400988120004048802909fa1cbc18e80090026289c6f2829d1435004e0048001005213f418e80910e5e10241c489f513d20a741d6400980020ddc0518091005213f418e80350e5e00240298437062616ec2e685d1023e473a004c001014613f40188377063a00d40178013023e047400485110f36005201ac24f2151004e00985bb0bad00c620d820e805f12a42568e1520a900a604880010812028c1bb81171f32004c0148a271bca286c037872f063a0a7400c40298002028c7cc8117002604a4048840906ee0e1c00c80291bba25040c44029805237641d08ce90f2207aa014c00101460d4c204800d0212294200cc39d063a1cbc08b85bb0bae36ac70a856d0966157c3ee8b8902de1682009c409014626841b083871425001e38781d88003000405380910026001c26a8019040213242cc80210be605a435a401989aa132431d80190f5636742498d068033132401085f302d21f32003c0130002029c003802906ae006410083a0803313242cc8019004204c2014c0070002080400380130052000405380210992164c0178031006a3ffc4f640358b2600d48b48fff13bd00d67ff89ee806313242c98021006225245a78a99146a189418f87f9006a296c57b800d05fa1db402a403583de16342f3803d04be018c2828454806313242c98031006a03ac5818325063e24b45168a2b08ca27e201ac1ef0b1a179c01e83b504be018c34191ef006a3d6a018c021129a29b451b804b063e0ed432791ef05be167a017c007002600a400080a70042132405b84d700ca00bc01b82ef006101965a78cd480972a644a68a6d146e29741548a08806f135c5818599001a2902003c0290002029c01084c90122164c00383b707720c7c581839b0741001e0098001014e0084264803725f2001a01bc001099200840538013006e164c014804b02520192025c59300f61124025407b8b264af442180b080cb012c421844b00fe1ed2025c62517ee02c201fc43f089601fc63489e8806f2a1c4a68a6d0c3e210c328859919a6327424c85fd0a4a000a018d311149100be525826117e100a600080a70042004409a80011e62000426480130b26008400880a700520e840c593308053315c0108011000e1322009c037000100262548d2e800f00345888a451496290432880bc8003004c00080091bb2289c31292850012376451380130b26025451e831f0ff218944ac803f0766024401480070106065c5528af70da601543b6802e801300fc1d98095000200a437480130062002485e8e3b086224fc26a40098012012c41e882306ae0eb478e83b68013164c04b86490cca2d6414a8ca716ae149c49b8d09001217840ac828e806300fc1d98095002600042c98029000e02440418197006242f45838e3b0bca02bc2f9831f0ff201563128c73005e0f8440a40318b2601541e48de506ae0edc6e383b9063e1994018836d0e2a0482018c665063e130401e861901c200c202ac129013900fe04a800100521ba40098055007e029426b859300f6025c3328295050e410c032407b907a01ea02ac0910052015404a80130002) (ReplayFast.packedGroup 6 0x24401d801d0f460e8c6de8723063a0784299883d21ae02943b48779101e029c029901912460d1457940a78002186401d883d063a132400e8047002611ec20140a58f461ef2048c4c9006e0074048801d0992028e39e86e9001e28cc54b80a1864e08e204cc00121ae0e941a880e501d20a8a048c00109920e4402087690eee349c40790d700e2186427f806f01722e740e3404180020e4402085810c39010600083910b0238543be91f12562071c054825d002a01040e785e880ef1a1c74e403b812200741008001007620f44c6403b80021fdc000801d012200ec03580770bfe017c0c388110c320f5404a8051013a189404c409d8e4226a44998ccf079a0c5418d8075002a150c93e409983ce19ec32c409580024a3c2f78b2c80ef1e8c03b9045212d00ee048801d00f200dc0008391013a1c8402f881107aa00ec21280d8812302440c8801c81230004204801d0e4202840358099012202543fb80a28027004c51e40a394d22a5c9528013802628c204cc00108120074050806b1e661fdc204801d030e017c27f84032386367c04c80f90a05028603c809f8002027402c80970be21c840c3805f0c32410c7b28051073e1df405484e30c25027600087210722040464b80ab007612ac020877c812f00043908391020212c489380968133414c4f4409780022e741284095881227d44f489df17262792048c40914a227849418a291482209c6188cc30f1e124c34785b6811b18640c3401d803a022e03c8318803b01e400e408995fe062200ec01d0042022462b91810992291c8408a3281130074010808780be0bfc2644085813219dc3558610810720f45788abd06e60ffc51b407180020e4403881ed0c82343420a8e1480ff03ac52d8715140d00c60168030803b007403cc7f70001007618c80370002007403c8a8f152e291c5348945146606bc193840d2436281418e92a513d601ac95d90d70142267431e858b0c9e191a03ec03d145901ee8c180ac80f3000400e8391151e2a5c5238a69128a04ac050859115064a1c5b880c7056e0f741ff86d910222a441d3876900f2343403a8e150cee3f5a03cc6d90a1e1d7c2a3919d0ec6123433d81e703ca1962037c4071c2a20ac3278282803b007418c40618cea2d9a00ec01d006f20f454b401d863200742d980610d422a3c54b8a47128a28cc01b803d881a0c9c4ce8f3916c200f2036c00100be0e8c18e8175040a458402a4063805a0a9c7bf4061805a00745478a971506291c4a28a3323be45dc5b88d13206e0c9c4ec8d9f0f22204c16d84d101e900f67b384f2803b0c6401e8063152e291c0008a8f00da281441e8b71128a0e443508171074e27ac00e880f2086204430c86370c7219d402783dd0d8a018452c81d511d20e542d38de8803b2a3c0258f7f1ca2164c00e862507be0f742d4852f24e501b6000879b107a25141c8831d06f2017400a880f208620442a486190c6e1e1c35691ae80c73704950879b01be0ab202ec001074e0e441bc80558ed201b402f404f800217640c092010ae9012e000805f0722012c1028122809700041c8876900be08140ca403d863200b4000803d0812251454b8a83148e45dc5fa834d030e1da432a8049233a1e9c0f9404980020e4420487390d221d7c3b085150412385434d403d80021e6c01e92a1063a00bc021840923b64a843868a8322ee00d45fa81870b761da42eb811f009100f601e8a96809346740e2403d8002291c204894507262a3c541917716e22fd47568d11206e041440981870ed207ac14783d507ba084c29782990b6207540678b4106a2385428a8f1a807314542b84037803a394451991df064e10344ec80bb1b6604fa01ac02d08122a5c54180318c3e1f1a016c333000100a61f68d24803b10447944013825628b2006c2a50db1002638986ad0029001633784111055000600480050002028c02e810f001a3b5c2638e3a801b000405180050012021404840098002028c0028f310012000400280a3222e043c71d838508620ddc0488719001a0a6c06890e102021eb41b48c7c801b002400080050146445c71d824908122eea004c0050002028c88b8387014e000400280a3222e0e1c27e83770802284c06890c321c21eb412e8c7d096a36740484005801200140008c570145002600080a3000a0ddc27d40058002028c1bb8005005238ec0048431070a180c18e809102c605e4397843d1712067c0f68e1512761162004c0291c7642f4002800101460ddc00981ef22aa02440048999001a0a6c20d80f70852114c089801d07aa005405780ff102900760008377014607bc8aa8013083603dc229811307de00548ce82f8801300040518377000a0244004802909aa0f1c71d8591003a0a6c01692990be500b639683b520ca00e200ec005012200a4004801d025d00a6002800101460ddc0168a271bca287c41e803109fa0c74048816302f21cbc2bb8029128e101c22b8451033e07b419b825b0e0900c6094802d144e379441e8009142e287c49480050d42000405183530026043c38880910e8a0624713920d0166329c5098b71051e2214018864f076a285424e8c5b122a13bc109854f1cae09bc1ee832f25a60efa018c02d144e379441e8a1f000a00244138f8d00f2421a016c00500020e1c009831d01460ddc04881790a3200a620d837e8027)))) (q (q (ReplayFast.packedGroup 6 0x43fb801900362a5c000800506ee1fdc18e805d074e20f4017880f102218641ea864700961182017d28f04b61e3c0178c2f05a900be000802f19b2118470a86770065018641e881107aa0182025c6771c2900be000831d03de090c033863d21ad006e0008019000a0ddc00d802f1ad61e8403585dd03de20f44cc804582a60454105831508b2115c86b840704763bf2017c001003600640028377074e168c027804b00f201141dd802f0ed2005c02e87d9062a1e9c04840458002168c02885d901be48047c88071008a150486b8523045e423a038c0010bb2037c90085a300a23e448fb8bb50b9238547378d0d09021a42027ca0f071627d2025c00100f2012c02783bb0cea01c41d3800506ee20f440788110c320f543628061062a0c6c222809100ea47c4283808504c501863f08c8308a1006e0008019000a0ddc3fb801b00c201ec685883d0b2618942d4802b0106062203dc0010bba07bc66a824300f6074421d90d70b16136c77e40618002006c3fb8019000a0ddc33a807b00c2014c0368d0b0002006402981750fee20f440788110c320f54362846103ce101c21d8af1060a086c5754061800219d403d806101be47dc12d909d214a1b6203dc0010f92090a00dc0010fee006c54b403380e20dbc000871b0192184a00dc00100320c743fb805d003600be41e90428037000441e879b01221fdc18e805d101e204430c83d50d5a11842038aeb15e1006600d802f006601e400287a11ad60064039c381146500ce000802f003609ac3fb8033152e006600c8a82806747d40024019800200b4204807b206e0014094806b128a00647568b711a2209d41b188b105320e341b38327081a388200cc0052506290400c8a3f10560d5466240318c1a00c41c58924805f00043fb8a97000200bc3fb840915062514018402f8002263400087f7005e0014019806f93d601361c58a0480672a0c0178409003625140028377007a013428787771aaa00ca026c04d0a2e14540008e150f4a1df47378c7c809b000486b807f091201bc307835123e21bc428e402f80021fdc54180010fee2a5c00087f7003610240028377005e00f403980af009901ce28780730eee02fc84d40af8a2e1454000879b017e25443be404d9722013403fc02d0c320d0c0cd82e706990136000806f20120202017c02d04d60d4c0028129071a22c445b8893009a344475681db16d209d45b88a8e80371024002802f00fe35ac09487a1003e183400d401f94060e04518401b80f22a0c000807f005e00146b5806b081204a40078a9700d2193c01e91df0f1e00e400d801f097a175c08a82931fbd006e00d803480ff00040178409000a1fdc8fa812900fe25140c440a194620e0c4f44083870628ca03fc0010fee2a0c00087f7007a00043fb8a9700021fdc017806b081204a400780690c9e01fc041878f23bd020e000801f007200d425e850f0b9a175c86b813d182901fe00d86170c1e10e40cd8d272135006e28b891b003500d630b80350c1d01a62b3899d091d00e634385150c2e0a0c01ac19b1abd00be000802f0fee01a2017c001005e003c0028377006a01dc3fb803880931a1c66b4039800200e4343803d0f4e145402482830c2e066c693407794060e2c4f440399c2a02448f882fb1cde0c0c34882a1007900d6000802f060226c408b8dd304ca01dc2dd8237041201fc2eb8493123615b43b387f7010500be00087f7128a00d400087f7000a00bc950879b01220c741bb85bb007210dc2e685d109663e2c08e836b043a06aa01cc0010f3616ec04889b1022e0e7411b85d7092612cc2b680e5019a05bc38d8073124600e4041d181007a1e0201cc34b0b8d00be000879b01221fdc18e84090e6e00bc3128a83030e00e4041409180024c3c3be40838b061e9c3ee40398ed2334a017c001005e1fdc3cd85bb0bae047c00a8583007201f6541803d881218bc0c340398f4e00e2002c0010fee001418c403b86c216ec011400580021fdc002401d880e20ac9314005800a1324048801d0402017c2459042804700041c883711666175c2128e0e800b00dc048801d0046189401d803d01222a5c523805f10220f741ef8945003a008c30c86e922ee1a8405780a100fa00142058b9f010502ce00083a5008e07bc18a831b082a114c00a81cd0cf6052c32380e91c9902be0008391074e191c33d86770ac900f6048801d0046189400e8091148e16cc54b80230c3245dc35080af007a28ca057c0010cea0e441d386c503ce26a405681c71a1a141c5d540ada20a060a051c05f22ee203a041c1d709c2020a050c0a1146d0246051801d04fe024439e86e9152e20f414a8a688147007413f809101461da4053c0372085028e00e827f006e007413f80a30002007413f87a301220e4403483a71dd6492c3af8761055e0d6c6378fde80d318942c980690069024600084c90e7a00ec00e8091014e266405787690eee349c3bc90d7016202cc01b880f0c322a5c01d844d015a193c36f801d0dd2004c05086dc816700041d281e901d2052c2298227039a049a058c0010eee435c3bc8d270ed22664264839100e210242f68a97101e055430c82cb044e01bc0ce8452815f024401d801d014e1e8c3af876100823b4c331870a815b00ec8ec801d0dd2199c41588270a4e28ac4fc89df0822155c29e40a78002) (q (ReplayFast.packedGroup 6 0x2cdc0004047a4060002022cc15000100b6016850a80872cb400040419666000201ecabf000100e61a88000806b0fcc000402f87d60002014c2250001009e1d180008047017c821401f8db2007a006c143001a007e0008143003d003600683d0803f0204004850f0ce1005e00087f7002d006e0008593000a0fac78081e0802f0c640008005003605f41d283eb0252007c4cc801703de011c6468453083e082c5c8806d152e20f40c4401f8002001400d817d074a0fac035841b07ea01642e18409014600a46738d27044e256c09d401b800200141d283eb0252090c00c801706310066000831d07d62cdc2109266802f102403e80890002001420483eb02862afc54b8407037a20aa007c00107d60b82002c079001e006400280171ad6315c0028019002e003c01780770992187c011401780f2000400c800f0992001400b804116fa315c07881171bba24741ab4017800a0064007801b18ae13240108017208601cc375401b8252006400784c9000a006c00f88431b42009c0c4401b801e109c002837709cd006600087f7000a006c00c91f48047210c17b401b8002003c01080650fee0c64043800e8033000400785cf2036003e0008023001e001400c8d6b00d6006c0f789990f42010441e812906ee012c038401b8032003c00286ef0046007c3d08041107a004c1c0923a80330004011800f003200141bb8723063a006c01a8d0b009a20f401c805302ea1f843f189a900ba15140f3844d1df900e603c827119b2025201ac001063a1c8c0218cd50486435c2c5853f258226a40e886468037006403c80050046003c204801b006a02843178187101e1da40524035801e008c00c80790036102418e8a97006a1e3c4d48829080e4c546474035806a006418e87230a7d00d6000801900f2003c0118035000a0ddc2f6803900761c8c86b803d079a0cd438d8343044a480c0678093028e0954229843b068a07440e484eb0c2100f600090d7063a1f742c7809b23f60ad45a081e9252a01d201cc001063a1c8c0528d2701d207a46e2814f2226417200dc4091bb20fc400d40358002006403c8023001e00141bb806b0be200e43d180348073001400780a1007a013201ac723006a00e42558c968073000418e87230a66435c01d8d5b1dca137413e87dd06a2039c693403580020c74391853321ae2ebc901839f002a01d40ef8b2c8063152c00040238002003c0028377004635ac3d0806b13320104018883d03de1774022403180021fdc0008005001e008c00f8409008235ac035899900320ddc09487a10dde1ba403480310c9e198432f803d23be1cf43d18039006a14f428b850f05be00540f18115029603a41a78d2701321d82020cdc707020eda011c001003200141bb872300f20c7401180410bfe014c0ba8baf05161f843f185c90f4626a41e6874322c101060028023003201e41bb803b0e4601040298baf086e2e7400a80491652046a024c4370d2a174c2dd84b721f613ac0e581be80831024002800f004600646858001000a12c40268079009202ac02081cd03824c545a0404980921a52026c3b707060eb2024c64f200a209a020c9a911f1008e00c8079001e00141bb807b08122a5c3918023022a04443444023800a0ddc01d807900460c6201dcae50001008e0008079063a010c391829f0046328401d84b7265237842eb403b8002039406690430f71008e3918b9c801f00043fb8a970032001488b806f003200141bb800f004604a4030804b0631008e00081f70f5a12e433e8c25004602b408e90f31a19003e0078079152d003e00087f70632006401d9117081200140078077013e00c401e80b10081003e00c803b081200141bb812900b22e440c4800f10560004327911700b226642f681550c3a1eb46aa8409009231bc35586a9006a0232024c0010c9e05546aa861d0092054463e8d7b0a22185a024c0010c9e03948d484b50a2243cc1a186a8801f000400283770c3a101c8f88b3304ba31f425a85490a2211d42488521001e1e1c986403b88120064002804d009237644ac8a51141e013c1c58117031200ea024c019000a0ddc026840900aa00bc00c804d000a10241bb805500ee019c21b80310092101c8828cdf1055012600081c723e22ccc024825d0239019e04b801880ab00046d58d551362045c203882b0c9e43da026c723224e0c743ab402f9b8e0e2c1d6401b885a20aa00cc08b000a00bc00d804f107a006403c8945009a062200dc00100aa0066000802f00360064002837700ce35ac3d0806b03de20f44cc807180da4a7c22b90d7080e08ec2c5824c80db000418a831b00661b640598a230c8d019e002802f06ee0064030807900dd018600083a703de455401986c50c7a1b6486b831b008d00ce33b8494805f000400287f7005e47d4000803300ab1fdc00d8129152e012e41e81448067000401787f7063a006400283770066342c02580550b1a1cdc030405d8002435c44e8b2d23f60c141a44055800200643fb8033009600140178d0b107a006c950805302ea20441ea8b2d08c2079c21d83050436466a025c001063a1da412d805302ea01b433d805480670004017801b003200141bb806b19aa090c20383fd21ae18f42c586470c9e19ec21d91fd1a4e2d6c54f8a51147a2f9c57e8aa4805f000401787f700320c7402e80a6805f) (ReplayFast.packedGroup 4 0x1cfc0048c9f0c9e49a4837848e802300ac00b801100260144003805f1022061c0c98619128a00141d9801d0e2618dc01682c1058602744f58a051382296200ec0110145004e003805f1022061c0c98945000a00bc1d98723004e00ec0158637005a0adc812817701da26a4380812d0e0612d4047804a80230014015800f0039001e00280070026008400884c901aa02dc4218017007d004e00384c90042008a003c007006e0162003c007152e20f40154007800a050c00b8039000e00bc98b800b223200f43278033080e10244158013141e2a7c4fa8a7304820d9201cc037009900a600b83cf14ce19945464007800e001400b802f004e012421080c90096011401c8029004232fc4194007802e0014017802700aa013c8c08059107a010c0008be712b22a7c4fa8a73154a0c740ea841b147a342c07e80070652298c02b8737026608dc69f404f804e00140179317009e015400e802b8c4a00ac407401d800a005c01781430016446401e864f0039015601b805500b3017c00283b3101e18e431b8945102200b415d8a8f152e2a448c98f5480ab009c002802f262e0134027c40900860c7407981ed1a4e154a026c04f20860132027c04d0057164c31280050766204c2d482c7005614bc031404d801e0012000c4610001012e7a280008093))) (q (q (ReplayFast.packedGroup 3 0x140008fb9005e0254204800d0c4a061c2048001002e00140f08f330022182c0504011881200043748025005100360028001015626d4220801502ee00f2004c001000a003c004400180f20002001c01723b6001439e800d0c4a062474b8f7f2086004429782c70005000600392a11b8200140008311003100060038dc1063a0014017831925421c3400f8021199e00043c7840715e22a5a010c07d0631007e0038319009e370200ec005005e005c20d911901520102003c079000d00462c9846c801b007c01a800c800f0c64008800725f20012008c0370021004e02d809c8013001400b9317034a1da440786190c5e) (ReplayFast.packedGroup 2 0x1497c800d001618940078037030d003e3128001000a0784129883d00362a0a005c31d000e1c34013801700a60a2c0238001175e00ec002802f00164094158820701da012c4d484e90db5002e00b8027000a0004029901900763ee4017800f02860294005803d07a2349c97f875b024a1a4c23a8030801b)) (q (ReplayFast.packedGroup 1 0x1c00b80010006017c54b883d026e01440028bf5030e18940098a828007002c0038017000204dc7998a97107a00746b5800300220022005c0790002) (ReplayFast.packedGroup 0 0xf2066403c831900f2000400292f90016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444370 : (runProg 6 (evenMask 217) (s2444370,get4 s2444370 0) p2444370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h44 h50 h58 h59 h61 h96 h120 h122 h128 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u106 := (R u42 Z2117 42)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444370 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u122 Z3093 122),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z4039,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1522 96),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u7 Z294 7),Z3427,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z998,Z4139,Z998,Z998⟩,Z1720,Z2415⟩,⟨⟨Z487,Z3816,Z487,Z487⟩,(R u71 Z1153 71),(R Z1874 u5 5),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z635 6),Z3962,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1384,Z2042,Z2788⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3220,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z4058,Z876,Z876⟩,(R u96 Z1564 96),Z2333⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3519,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z4159,Z1035,Z1035⟩,Z1763,Z2435⟩,⟨⟨Z521,Z3903,Z521,Z521⟩,(R u57 Z1223 57),Z1905,(R u120 Z2679 120)⟩,⟨⟨(R u70 Z674 70),Z3980,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1411,(R u57 Z2083 57),(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3270,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z4080,Z907,Z907⟩,(R u96 Z1618 96),Z2359⟩,⟨⟨(R u1 Z385 1),Z3609,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1071 6),Z1799,Z2483⟩,⟨⟨Z559,Z3923,Z559,Z559⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1949 70),Z2703⟩,⟨⟨(R u71 Z717 71),Z4000,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2850⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3375,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z945,Z4111,Z945,Z945⟩,(R u1 Z1649 1),Z2392⟩,⟨⟨Z442,Z3670,Z442,Z442⟩,(R u7 Z1113 7),Z1835,(R u122 Z2585 122)⟩,⟨⟨(R Z601 u5 5),Z3941,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1993 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z769,Z4018,Z769,Z769⟩,Z1499,Z2258,(R (R u120 Z2910 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3172,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z4043,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1545,Z2306⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3446,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z4144,Z1002,Z1002⟩,(R Z1741 u106 106),Z2420⟩,⟨⟨Z496,Z3824,Z496,Z496⟩,Z1163,Z1881,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z644 6),(R Z3966 u50 50),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,(R u120 Z2049 120),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3233 u59 59) u61 61) u191 191),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z4063,Z886,Z886⟩,(R u96 Z1569 96),Z2337⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3545,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1043,Z4166,Z1043,Z1043⟩,Z1774,(R (R Z2461 u44 44) u176 176)⟩,⟨⟨Z527,Z3907,Z527,Z527⟩,(R u57 Z1231 57),(R u6 Z1920 6),Z2683⟩,⟨⟨Z686,Z3984,Z686,Z686⟩,(R u96 Z1418 96),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u120 Z2836 120)⟩⟩,⟨⟨⟨Z161,Z3319,Z161,Z161⟩,⟨Z919,Z4084,Z919,Z919⟩,(R u96 Z1625 96),Z2371⟩,⟨⟨(R u65 Z399 65),Z3632,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1086 70),Z1806,(R Z2487 u128 128)⟩,⟨⟨Z568,Z3927,Z568,Z568⟩,(R u122 Z1310 122),Z1958,Z2710⟩,⟨⟨(R u71 Z726 71),Z4004,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,Z2205,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3382,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z950,(R Z4125 u50 50),Z950,Z950⟩,(R u1 Z1656 1),Z2396⟩,⟨⟨Z459,Z3696,Z459,Z459⟩,(R u7 Z1124 7),Z1839,Z2594⟩,⟨⟨Z609,Z3946,Z609,Z609⟩,Z1356,(R u71 Z2000 71),Z2753⟩,⟨⟨(R u96 Z777 96),Z4024,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1507 u32 32),Z2268,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3180 u58 58) u61 61) u190 190),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z4048,Z847,Z847⟩,Z1550,(R Z2324 u105 105)⟩,⟨⟨(R u71 Z308 71),Z3472,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1017,(R Z4148 u50 50),Z1017,Z1017⟩,(R Z1745 u106 106),Z2425⟩,⟨⟨Z504,Z3895,Z504,Z504⟩,(R u96 Z1194 96),Z1889,Z2656⟩,⟨⟨(R u6 Z651 6),Z3970,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1402 96),(R u57 (R u42 Z2067 42) 57),Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z4069,Z895,Z895⟩,Z1573,(R u42 Z2342 42)⟩,⟨⟨Z368,Z3581,Z368,Z368⟩,(R Z1053 u69 69),Z1780,Z2466⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3911,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1237,(R u6 Z1925 6),Z2689⟩,⟨⟨(R u7 Z695 7),Z3988,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1425,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u120 Z2840 120)⟩⟩,⟨⟨⟨Z188,Z3325,Z188,Z188⟩,⟨Z928,Z4089,Z928,Z928⟩,(R (R u96 Z1635 96) u128 128),Z2383⟩,⟨⟨Z424,Z3642,Z424,Z424⟩,(R u70 Z1095 70),(R (R Z1825 u44 44) u164 164),(R u57 Z2505 57)⟩,⟨⟨Z577,Z3933,Z577,Z577⟩,(R Z1316 u89 89),(R u7 Z1973 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z732 71),Z4010,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2219 u105 105) u123 123),(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3388,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z972 u148 148),Z4130,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u65 Z1673 65),Z2404⟩,⟨⟨Z474,Z3755,Z474,Z474⟩,(R u7 Z1130 7),Z1848,Z2613⟩,⟨⟨Z616,Z3950,Z616,Z616⟩,(R (R Z1372 u89 89) u123 123),Z2005,(R (R Z2779 u50 50) u56 56)⟩,⟨⟨Z787,Z4029,Z787,Z787⟩,(R u96 Z1511 96),(R Z2272 u106 106),(R u122 (R u121 Z2976 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 Z3202 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z870 u50 50),Z4054,(R Z870 u50 50),(R Z870 u50 50)⟩,(R Z1558 u32 32),Z2329⟩,⟨⟨(R u71 Z312 71),Z3495,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z4153,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1751,Z2431⟩,⟨⟨Z512,Z3899,Z512,Z512⟩,(R u120 Z1202 120),(R Z1900 u69 69),(R u120 Z2674 120)⟩,⟨⟨(R u70 Z667 70),Z3976,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1407 96),(R u57 Z2076 57),Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3262 u123 123) u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,Z4074,Z900,Z900⟩,Z1579,(R u42 Z2348 42)⟩,⟨⟨(R u1 Z377 1),Z3598,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1063 6),Z1789,Z2474⟩,⟨⟨Z555,Z3919,Z555,Z555⟩,Z1275,(R u70 Z1941 70),Z2693⟩,⟨⟨(R u7 Z703 7),Z3996,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1431,Z2188,Z2845⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3352,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z935,(R Z4106 u50 50),Z935,Z935⟩,(R (R u96 Z1639 96) u128 128),Z2387⟩,⟨⟨Z433,Z3661,Z433,Z433⟩,(R u70 Z1102 70),Z1830,(R u122 Z2581 122)⟩,⟨⟨Z586,Z3937,Z586,Z586⟩,Z1334,(R u7 Z1978 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z752,Z4014,Z752,Z752⟩,Z1487,Z2254,(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3417,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z977 u148 148),Z4134,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u42 Z1695 42),Z2411⟩,⟨⟨Z480,Z3773,Z480,Z480⟩,(R u71 Z1146 71),Z1852,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z625,Z3956,Z625,Z625⟩,Z1377,(R Z2034 u56 56),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z802 1),Z4033,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1517,Z2280,(R u122 (R Z2998 u106 106) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u122 Z3094 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z814 u145 145),Z4040,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1523 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 Z295 7),Z3441,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,(R Z4140 u50 50),Z999,Z999⟩,Z1722,Z2416⟩,⟨⟨Z490,Z3817,Z490,Z490⟩,(R u71 Z1155 71),(R Z1875 u5 5),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3963,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1385,(R u120 Z2043 120),(R u120 Z2790 120)⟩⟩,⟨⟨⟨Z35,Z3221,Z35,Z35⟩,⟨Z880,Z4060,Z880,Z880⟩,(R u96 Z1565 96),(R u42 Z2334 42)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3521,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1037,Z4160,Z1037,Z1037⟩,Z1768,(R (R Z2456 u44 44) u176 176)⟩,⟨⟨Z522,Z3904,Z522,Z522⟩,(R u57 Z1225 57),(R u6 Z1912 6),(R u120 Z2680 120)⟩,⟨⟨(R u70 Z676 70),Z3981,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1412 96),(R u42 Z2122 42),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3276,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,Z4081,Z909,Z909⟩,(R u96 Z1619 96),Z2363⟩,⟨⟨(R u1 Z386 1),Z3610,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1074 6),Z1800,(R Z2484 u128 128)⟩,⟨⟨Z560,Z3924,Z560,Z560⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1950 70),Z2704⟩,⟨⟨(R u71 Z720 71),(R Z4001 u50 50),(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2196 u59 59) u171 171),Z2858⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3376,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z947,Z4112,Z947,Z947⟩,(R u1 Z1650 1),Z2393⟩,⟨⟨Z448,Z3689,Z448,Z448⟩,(R u7 Z1118 7),Z1836,Z2586⟩,⟨⟨(R Z602 u5 5),Z3943,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1994 71),(R Z2750 u125 125)⟩,⟨⟨(R u96 Z771 96),Z4020,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1500,Z2259,(R (R u120 Z2911 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3173,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4045,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1546,Z2311⟩,⟨⟨(R u71 Z301 71),Z3469,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z4145,Z1003,Z1003⟩,Z1742,Z2421⟩,⟨⟨Z500,Z3854,Z500,Z500⟩,(R (R Z1187 u32 32) u56 56),Z1883,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3967,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,(R u120 Z2051 120),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3234 u59 59) u61 61) u191 191),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z4065,Z889,Z889⟩,(R u96 Z1570 96),Z2339⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3546,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1045,Z4167,Z1045,Z1045⟩,Z1775,Z2462⟩,⟨⟨Z528,Z3908,Z528,Z528⟩,(R u57 Z1232 57),(R u6 Z1921 6),(R u120 Z2684 120)⟩,⟨⟨(R u7 Z688 7),Z3985,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1419 96),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u120 Z2837 120)⟩⟩,⟨⟨⟨Z163,Z3320,Z163,Z163⟩,⟨Z924,Z4085,Z924,Z924⟩,(R u96 Z1627 96),(R Z2380 u106 106)⟩,⟨⟨(R u65 Z405 65),Z3633,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1089 70),(R (R Z1820 u44 44) u164 164),(R u57 Z2499 57)⟩,⟨⟨Z574,Z3928,Z574,Z574⟩,Z1312,(R u7 Z1965 7),Z2712⟩,⟨⟨(R u71 Z727 71),Z4005,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1476 u89 89) u125 125),Z2214,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3384,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z4126,Z951,Z951⟩,(R u1 Z1658 1),Z2398⟩,⟨⟨(R Z469 u106 106),Z3749,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u7 Z1126 7),Z1842,Z2598⟩,⟨⟨Z610,Z3947,Z610,Z610⟩,Z1365,(R u71 Z2002 71),Z2761⟩,⟨⟨Z778,(R Z4025 u50 50),Z778,Z778⟩,(R u96 Z1508 96),Z2269,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3181 u58 58) u61 61) u190 190),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z850,Z4049,Z850,Z850⟩,Z1552,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z309 71),Z3473,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,(R Z4150 u50 50),Z1019,Z1019⟩,Z1746,Z2427⟩,⟨⟨Z506,Z3896,Z506,Z506⟩,(R u120 Z1196 120),Z1890,Z2657⟩,⟨⟨(R u6 Z653 6),Z3973,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1403,(R u57 (R u42 Z2070 42) 57),Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,(R Z4070 u50 50),Z896,Z896⟩,Z1575,Z2343⟩,⟨⟨(R u1 Z370 1),Z3583,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1054 u69 69),Z1783,Z2468⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3912,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1269,(R u70 Z1935 70),(R u120 Z2690 120)⟩,⟨⟨(R u7 Z697 7),Z3991,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,Z2170,(R u120 Z2841 120)⟩⟩,⟨⟨⟨Z189,Z3327,Z189,Z189⟩,⟨Z929,Z4103,Z929,Z929⟩,(R (R u96 Z1636 96) u128 128),Z2384⟩,⟨⟨(R u42 Z425 42),Z3644,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u70 Z1097 70),Z1826,(R u57 Z2506 57)⟩,⟨⟨Z578,Z3934,Z578,Z578⟩,Z1322,(R u7 Z1974 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z735,Z4011,Z735,Z735⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3390,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z973 u148 148),Z4131,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u65 Z1679 65),Z2406⟩,⟨⟨Z475,Z3756,Z475,Z475⟩,(R u71 Z1139 71),Z1849,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z618,Z3951,Z618,Z618⟩,(R Z1373 u123 123),Z2011,(R u120 Z2780 120)⟩,⟨⟨Z792,Z4030,Z792,Z792⟩,Z1512,(R Z2273 u106 106),(R u122 (R u121 Z2977 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3208 u125 125) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z4055,Z872,Z872⟩,(R u96 Z1561 96),(R u42 Z2330 42)⟩,⟨⟨(R u71 Z313 71),Z3501,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1028 u5 5),Z4155,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1752,Z2432⟩,⟨⟨Z513,Z3900,Z513,Z513⟩,(R u120 (R u96 Z1204 96) 120),(R Z1901 u69 69),Z2676⟩,⟨⟨(R u70 Z668 70),Z3977,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1408 96),(R u57 Z2078 57),Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z4075,Z902,Z902⟩,Z1586,Z2353⟩,⟨⟨(R u1 Z379 1),Z3602,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1065 6),Z1794,Z2476⟩,⟨⟨Z556,Z3920,Z556,Z556⟩,Z1281,(R u70 Z1944 70),Z2697⟩,⟨⟨(R u7 Z704 7),Z3997,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1434,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2846⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3353,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,Z4107,Z937,Z937⟩,Z1640,Z2388⟩,⟨⟨(R u42 Z434 42),Z3663,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u70 Z1103 70),Z1831,(R u122 Z2582 122)⟩,⟨⟨Z590,Z3938,Z590,Z590⟩,Z1336,(R Z1979 u167 167),Z2736⟩,⟨⟨(R Z760 u32 32),Z4015,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1488,Z2255,(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3422,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z978,Z4135,Z978,Z978⟩,(R u42 Z1698 42),Z2412⟩,⟨⟨Z481,Z3797,Z481,Z481⟩,(R u71 Z1148 71),Z1860,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R Z627 u69 69),Z3959,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1378,(R Z2035 u56 56),Z2785⟩,⟨⟨(R u1 Z804 1),Z4034,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1518 96),Z2283,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3103 u123 123) u128 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z821 65),(R Z4041 u50 50),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1532,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u7 Z296 7),Z3443,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z4141,Z1000,Z1000⟩,Z1725,Z2418⟩,⟨⟨Z493,Z3818,Z493,Z493⟩,(R u71 Z1156 71),Z1879,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z641 6),Z3964,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,(R u120 Z2045 120),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3231,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z4061,Z882,Z882⟩,(R u96 Z1566 96),(R u42 Z2335 42)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3522,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1039,Z4161,Z1039,Z1039⟩,Z1769,(R (R Z2458 u44 44) u176 176)⟩,⟨⟨Z525,Z3905,Z525,Z525⟩,(R u57 Z1226 57),(R u6 Z1915 6),Z2681⟩,⟨⟨(R u70 Z677 70),Z3982,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1413 96),(R u42 Z2124 42),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3317,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z4082,Z913,Z913⟩,(R u96 Z1621 96),Z2365⟩,⟨⟨(R Z391 u137 137),Z3611,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1076 6),Z1803,(R Z2485 u128 128)⟩,⟨⟨Z563,(R Z3925 u50 50),Z563,Z563⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1951 70),Z2706⟩,⟨⟨(R u71 Z721 71),(R Z4002 u50 50),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,Z2201,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3378,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z948,Z4123,Z948,Z948⟩,(R u1 Z1653 1),Z2394⟩,⟨⟨Z450,Z3690,Z450,Z450⟩,(R u7 Z1120 7),Z1837,(R u122 Z2587 122)⟩,⟨⟨(R Z604 u5 5),Z3944,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1997 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z772,Z4022,Z772,Z772⟩,(R Z1502 u32 32),Z2266,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3178,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z4046,Z845,Z845⟩,Z1547,Z2317⟩,⟨⟨(R u71 Z302 71),Z3470,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z4146,Z1004,Z1004⟩,(R Z1743 u106 106),Z2422⟩,⟨⟨Z501,Z3866,Z501,Z501⟩,(R u96 Z1191 96),Z1884,Z2647⟩,⟨⟨(R u6 Z648 6),Z3968,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1396 u32 32),(R u120 Z2054 120),Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z4067,Z892,Z892⟩,Z1571,(R u42 Z2340 42)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3550,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1048,Z1777,Z2463⟩,⟨⟨Z538,Z3909,Z538,Z538⟩,(R u57 Z1234 57),(R u6 Z1923 6),(R u120 Z2685 120)⟩,⟨⟨(R u7 Z691 7),Z3986,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1420 96),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u120 Z2838 120)⟩⟩,⟨⟨⟨Z164,Z3321,Z164,Z164⟩,⟨Z925,Z4087,Z925,Z925⟩,(R u96 Z1630 96),(R Z2381 u106 106)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3635,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1091 70),(R (R Z1823 u44 44) u164 164),(R u57 Z2502 57)⟩,⟨⟨Z575,Z3929,Z575,Z575⟩,(R u122 Z1314 122),(R u7 Z1967 7),Z2713⟩,⟨⟨(R u71 Z729 71),Z4006,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3385,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z954,Z4127,Z954,Z954⟩,(R Z1661 u161 161),Z2399⟩,⟨⟨(R Z472 u106 106),Z3753,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u7 Z1127 7),Z1846,Z2601⟩,⟨⟨Z612,Z3948,Z612,Z612⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2003 71),Z2762⟩,⟨⟨(R u96 Z781 96),Z4026,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1509 96),(R Z2270 u106 106),(R u122 (R u121 Z2973 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z4051,Z856,Z856⟩,Z1553,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z310 71),Z3488,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,(R Z4151 u50 50),Z1022,Z1022⟩,Z1748,Z2429⟩,⟨⟨Z507,Z3897,Z507,Z507⟩,(R u120 (R u96 Z1198 96) 120),Z1892,Z2667⟩,⟨⟨(R u70 Z661 70),Z3974,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1404,(R u57 (R u42 Z2072 42) 57),Z2819⟩⟩,⟨⟨⟨Z88,(R (R (R Z3260 u123 123) u125 125) u128 128),Z88,Z88⟩,⟨Z897,Z4071,Z897,Z897⟩,Z1576,Z2345⟩,⟨⟨(R u1 Z373 1),Z3585,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1056 u69 69),Z1784,Z2470⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3915,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1272,(R u70 Z1938 70),(R u120 Z2691 120)⟩,⟨⟨(R u7 Z700 7),Z3992,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1429,Z2181,Z2843⟩⟩,⟨⟨⟨Z190,Z3328,Z190,Z190⟩,⟨Z931,Z4104,Z931,Z931⟩,(R (R u96 Z1637 96) u128 128),Z2385⟩,⟨⟨(R u42 Z428 42),Z3645,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u70 Z1099 70),Z1827,(R Z2511 u50 50)⟩,⟨⟨Z579,Z3935,Z579,Z579⟩,Z1328,(R u7 Z1976 7),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z739,Z4012,Z739,Z739⟩,Z1481,(R Z2221 u123 123),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3412,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z975 u148 148),Z4132,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1687 u105 105) u113 113),Z2409⟩,⟨⟨Z477,Z3757,Z477,Z477⟩,(R u71 Z1142 71),Z1850,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z619,Z3952,Z619,Z619⟩,(R (R Z1374 u89 89) u123 123),Z2016,(R u120 Z2781 120)⟩,⟨⟨(R u1 Z795 1),Z4031,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,(R Z2275 u106 106),(R u122 (R u121 Z2979 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,(R Z4056 u50 50),Z873,Z873⟩,(R u96 Z1562 96),Z2331⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3505,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z4156,Z1032,Z1032⟩,Z1754,Z2433⟩,⟨⟨Z516,Z3901,Z516,Z516⟩,(R u120 (R u96 Z1207 96) 120),(R Z1903 u69 69),Z2677⟩,⟨⟨(R u70 Z670 70),Z3978,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,(R u57 Z2080 57),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3265,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,Z4076,Z903,Z903⟩,(R u96 Z1615 96),Z2357⟩,⟨⟨(R u1 Z382 1),Z3606,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1067 6),Z1795,Z2479⟩,⟨⟨Z557,Z3921,Z557,Z557⟩,Z1286,(R u70 Z1946 70),Z2700⟩,⟨⟨(R u7 Z706 7),Z3998,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2847⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3372,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z939,Z4108,Z939,Z939⟩,(R u1 Z1644 1),Z2389⟩,⟨⟨(R u42 Z437 42),Z3665,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1105,Z1832,Z2583⟩,⟨⟨Z596,Z3939,Z596,Z596⟩,Z1339,(R u71 Z1988 71),Z2742⟩,⟨⟨(R Z763 u32 32),Z4016,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1490,Z2256,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3424,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z980,Z4137,Z980,Z980⟩,(R u42 Z1704 42),Z2413⟩,⟨⟨Z484,Z3810,Z484,Z484⟩,(R u71 Z1150 71),Z1866,Z2630⟩,⟨⟨(R Z628 u69 69),Z3960,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1379,Z2038,Z2786⟩,⟨⟨(R u1 Z806 1),Z4036,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1519 96),(R (R Z2297 u61 61) u173 173),Z3070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3158,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z4042,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2304⟩,⟨⟨(R u7 Z297 7),Z3445,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,Z4142,Z1001,Z1001⟩,Z1731,Z2419⟩,⟨⟨Z495,Z3823,Z495,Z495⟩,Z1158,Z1880,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z642 6),(R Z3965 u50 50),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,Z2048,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3232 u59 59) u61 61) u191 191),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z4062,Z884,Z884⟩,(R u96 Z1567 96),(R u42 Z2336 42)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3524,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z4165,Z1041,Z1041⟩,Z1773,(R (R Z2460 u44 44) u176 176)⟩,⟨⟨Z526,Z3906,Z526,Z526⟩,(R u57 Z1229 57),(R u6 Z1918 6),Z2682⟩,⟨⟨(R u70 Z679 70),Z3983,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1414 96),(R u42 Z2135 42),(R u120 Z2835 120)⟩⟩,⟨⟨⟨Z141,Z3318,Z141,Z141⟩,⟨Z916,(R Z4083 u50 50),Z916,Z916⟩,(R u96 Z1624 96),Z2369⟩,⟨⟨(R u65 Z396 65),Z3613,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1077 6),Z1805,(R Z2486 u128 128)⟩,⟨⟨Z564,(R Z3926 u50 50),Z564,Z564⟩,(R (R Z1295 u58 58) u154 154),Z1952,Z2707⟩,⟨⟨(R u71 Z723 71),Z4003,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2203,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3380,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z949,Z4124,Z949,Z949⟩,(R u1 Z1655 1),Z2395⟩,⟨⟨Z453,Z3694,Z453,Z453⟩,(R u7 Z1122 7),Z1838,(R Z2590 u113 113)⟩,⟨⟨Z607,Z3945,Z607,Z607⟩,Z1353,(R u71 Z1999 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u96 Z775 96),Z4023,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1505 u32 32),Z2267,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3179 u58 58) u61 61) u190 190),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z846,Z4047,Z846,Z846⟩,Z1549,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z303 71),Z3471,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,(R Z4147 u50 50),Z1013,Z1013⟩,(R Z1744 u106 106),Z2424⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,(R u120 Z1193 120),Z1886,Z2655⟩,⟨⟨(R u6 Z650 6),Z3969,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1400 u32 32),Z2059,Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3257,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z4068,Z894,Z894⟩,Z1572,(R u42 Z2341 42)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3555,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1051 u69 69),Z1778,Z2465⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3910,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1235 57),(R u6 Z1924 6),(R u120 Z2686 120)⟩,⟨⟨(R u7 Z694 7),Z3987,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1421,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u120 Z2839 120)⟩⟩,⟨⟨⟨Z187,Z3323,Z187,Z187⟩,⟨Z926,Z4088,Z926,Z926⟩,(R u96 Z1634 96),Z2382⟩,⟨⟨Z421,Z3641,Z421,Z421⟩,(R u70 Z1093 70),(R (R Z1824 u44 44) u164 164),(R u57 Z2503 57)⟩,⟨⟨Z576,Z3930,Z576,Z576⟩,(R u122 Z1315 122),(R u7 Z1968 7),Z2719⟩,⟨⟨(R u71 Z730 71),Z4009,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),(R Z2218 u105 105),(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3386,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z959,Z4129,Z959,Z959⟩,(R u65 Z1670 65),Z2401⟩,⟨⟨(R Z473 u106 106),Z3754,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u7 Z1129 7),Z1847,Z2606⟩,⟨⟨Z613,Z3949,Z613,Z613⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2004 71),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨(R u96 Z784 96),Z4027,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1510 96),(R Z2271 u106 106),(R u122 (R u121 Z2974 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 Z3201 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z868 u50 50),Z4053,(R Z868 u50 50),(R Z868 u50 50)⟩,(R Z1555 u32 32),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z311 71),Z3491,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),(R Z4152 u50 50),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1749,Z2430⟩,⟨⟨Z510,Z3898,Z510,Z510⟩,(R u96 Z1200 96),Z1895,(R (R Z2673 u50 50) u56 56)⟩,⟨⟨(R u70 Z664 70),Z3975,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1406 96),(R u57 (R u42 Z2074 42) 57),Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3261 u125 125) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z4072,Z898,Z898⟩,Z1578,(R u42 Z2346 42)⟩,⟨⟨(R u1 Z376 1),Z3586,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1057,Z1786,Z2472⟩,⟨⟨Z554,Z3916,Z554,Z554⟩,Z1274,(R u70 Z1940 70),(R u120 Z2692 120)⟩,⟨⟨(R u7 Z701 7),Z3995,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1430,Z2185,Z2844⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3351,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z933,Z4105,Z933,Z933⟩,(R (R u96 Z1638 96) u128 128),Z2386⟩,⟨⟨(R u42 Z431 42),Z3651,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u70 Z1100 70),Z1828,(R u122 Z2578 122)⟩,⟨⟨Z580,Z3936,Z580,Z580⟩,Z1333,(R u7 Z1977 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z746,Z4013,Z746,Z746⟩,Z1486,(R (R Z2222 u105 105) u123 123),(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3415,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z976 u148 148),(R Z4133 u50 50),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1693,Z2410⟩,⟨⟨Z478,Z3769,Z478,Z478⟩,(R u71 Z1144 71),Z1851,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z622,Z3955,Z622,Z622⟩,Z1375,Z2022,(R u120 Z2782 120)⟩,⟨⟨(R u1 Z798 1),Z4032,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1516,Z2276,(R u122 (R u121 Z2981 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3219,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z4057,Z875,Z875⟩,(R u96 Z1563 96),Z2332⟩,⟨⟨Z315,Z3517,Z315,Z315⟩,⟨Z1034,Z4157,Z1034,Z1034⟩,Z1760,Z2434⟩,⟨⟨Z519,Z3902,Z519,Z519⟩,(R u57 Z1220 57),(R Z1904 u69 69),(R u120 Z2678 120)⟩,⟨⟨(R u70 Z673 70),Z3979,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1410,(R u57 Z2081 57),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3267,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z4078,Z905,Z905⟩,(R u96 Z1616 96),Z2358⟩,⟨⟨(R u1 Z383 1),Z3608,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1069 6),Z1798,(R Z2482 u128 128)⟩,⟨⟨Z558,Z3922,Z558,Z558⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1947 70),Z2701⟩,⟨⟨(R u71 Z714 71),Z3999,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2849⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3373,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z942,Z4110,Z942,Z942⟩,(R u1 Z1647 1),Z2390⟩,⟨⟨(R u42 Z440 42),Z3666,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1110,Z1833,(R u122 Z2584 122)⟩,⟨⟨Z599,Z3940,Z599,Z599⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1991 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u96 Z768 96),Z4017,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1491,Z2257,(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3425,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z986,Z4138,Z986,Z986⟩,(R Z1716 u50 50),Z2414⟩,⟨⟨Z486,Z3813,Z486,Z486⟩,(R u71 Z1152 71),Z1869,Z2639⟩,⟨⟨Z633,Z3961,Z633,Z633⟩,Z1383,(R u120 Z2040 120),Z2787⟩,⟨⟨(R u1 Z808 1),Z4038,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1520 96),(R (R Z2299 u61 61) u173 173),(R u122 Z3092 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444370 ok2444370)
