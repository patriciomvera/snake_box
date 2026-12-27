import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2072701) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 16643981317) (lf 55528894275619) (lf 55528894275619)) (lf 46734143692867) (lf 105180088500219139439820828)) (node (node (lf 647199) (lf 3227925) (lf 647199) (lf 647199)) (node (lf 3288703013) (lf 16643981329) (lf 3288703013) (lf 3288703013)) (lf 128107132035271) (lf 123709622460577)) (node (node (lf 47830836387863) (lf 3195205) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363464596172608782356) (lf 117661971955796) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 13893198023) (lf 66528037642313)) (node (node (lf 4093878299) (lf 3285391) (lf 4093878299) (lf 4093878299)) (lf 855787295844155546) (lf 1540282755446358086) (lf 7449927759))) (node (node (node (lf 1335443) (lf 210014103650366) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 13422362631) (lf 56628003266595) (lf 56628003266595)) (lf 125908377182403) (lf 8265136760400524181660)) (node (node (lf 401425) (lf 3277083) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 136349643374616) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 59930162520101)) (node (node (lf 118209782210711) (lf 3342667) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 138552827412566) (lf 30239992635415) (lf 30239992635415)) (lf 101553901350691461298487312) (lf 16712016101)) (node (node (lf 14832607389) (lf 3187075) (lf 14832607389) (lf 14832607389)) (lf 12685058205) (lf 119311441764505) (lf 62129856946281))) (node (node (node (lf 319495) (lf 3195139) (lf 319495) (lf 319495)) (node (lf 11879637157) (lf 16107044871) (lf 11879637157) (lf 11879637157)) (lf 56630687883331) (lf 6376087631)) (node (node (lf 10134659219) (lf 3244337) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 109963377180726) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 127558718357668)) (node (node (lf 101715094462613) (lf 3473751) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279119897) (lf 131956697071716) (lf 66524279119897) (lf 66524279119897)) (lf 6107603027) (lf 68727060930637)) (node (node (lf 10671579287) (lf 1105925) (lf 10671579287) (lf 10671579287)) (lf 12819292319) (lf 136903761928345) (lf 9445818464107210014896))) (node (node (node (lf 630813) (lf 3227913) (lf 630813) (lf 630813)) (node (lf 1044936279761125512) (lf 14227767313) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 8486466157489772093574) (lf 53332690051153)) (node (node (lf 117108257235091) (lf 3227961) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187603) (lf 125356808634426) (lf 3557187603) (lf 3557187603)) (lf 8707854109071898132676) (lf 131407143297191)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (lf 12416622745) (lf 1531274456545771540) (lf 132507057823917)) (node (node (lf 10805813401) (lf 14227767301) (lf 10805813401) (lf 10805813401)) (lf 1153025970829459616) (lf 999920078253801626) (lf 141303956185273)))) (node (node (node (node (lf 286727) (lf 208915598639164) (lf 286727) (lf 286727)) (node (lf 11611185315) (lf 139271) (lf 11611185315) (lf 11611185315)) (lf 46734412161093) (lf 123709890977949)) (node (node (lf 1433745) (lf 3227927) (lf 1433745) (lf 1433745)) (node (lf 7315234853) (lf 98966247473176) (lf 7315234853) (lf 7315234853)) (lf 119311039013061) (lf 9445746397716005126304)) (node (node (lf 84022336846697872777953286) (lf 3211591) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 126458065109076) (lf 103916265447573) (lf 103916265447573)) (lf 16040845519) (lf 128108608659657)) (node (node (lf 6241394717) (lf 3408241) (lf 6241394717) (lf 6241394717)) (lf 68723570860077) (lf 12617996332616565440534) (lf 132507192090831))) (node (node (node (lf 1089541) (lf 141304224751841) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 14362001415) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 125908377247941) (lf 9298167940976408625308)) (node (node (lf 1450129) (lf 3424547) (lf 1450129) (lf 1450129)) (node (lf 7449468971) (lf 109963242962996) (lf 7449468971) (lf 7449468971)) (lf 129206509478091) (lf 57731139018789)) (node (node (lf 1253401) (lf 3162451) (lf 1253401) (lf 1253401)) (node (lf 11437233557518980268054) (lf 15705260122) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 132505178595529) (lf 16175145161)) (node (node (lf 4228128799) (lf 3416479) (lf 4228128799) (lf 4228128799)) (lf 9298010295745849426076) (lf 136903762043081) (lf 13577312605488510992432))) (node (node (node (lf 1368199) (lf 3260675) (lf 1368199) (lf 1368199)) (node (lf 15637815463) (lf 16912449543) (lf 15637815463) (lf 15637815463)) (lf 113812943986883) (lf 105784551419033653416149022)) (node (node (lf 1220629) (lf 3424565) (lf 1220629) (lf 1220629)) (node (lf 1369121227842879504) (lf 123157516910646) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 6241755205) (lf 61029942616163)) (node (node (lf 88520954912905) (lf 3391835) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639157) (lf 131956831289446) (lf 12416639157) (lf 12416639157)) (lf 5839151171) (lf 13429734148748914294828)) (node (node (lf 14966579351) (lf 1089553) (lf 14966579351) (lf 14966579351)) (lf 12819341473) (lf 9150562459341049888920) (lf 9445818463007429755056))) (node (node (node (lf 1679505) (lf 3260685) (lf 1679505) (lf 1679505)) (node (lf 1342097980676988962) (lf 14630469649) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 57729259987013) (lf 12986944728738600452128)) (node (node (lf 99516339658901) (lf 3391803) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959840787) (lf 136351925076026) (lf 3959840787) (lf 3959840787)) (lf 6376005711) (lf 127558852591782)) (node (node (lf 120407194837147) (lf 3457381) (lf 120407194837147) (lf 120407194837147)) (lf 2039993) (lf 121510599237829) (lf 139104127590573)) (node (node (lf 2617548835) (lf 14630469637) (lf 2617548835) (lf 2617548835)) (lf 1597507) (lf 68725987057755) (lf 140754200363192)))) (node (node (node (node (lf 548899) (lf 17249050861) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 10200743943) (lf 125905692565667) (lf 125905692565667)) (lf 97926090784102505085681668) (lf 123709890928845)) (node (node (lf 1695879) (lf 3408153) (lf 1695879) (lf 1695879)) (node (lf 11879686309) (lf 116558433779736) (lf 11879686309) (lf 11879686309)) (lf 128106595131529) (lf 6778806339)) (node (node (lf 100615582834835) (lf 3408201) (lf 100615582834835) (lf 100615582834835)) (node (lf 101167217803412) (lf 138552693194836) (lf 101167217803412) (lf 101167217803412)) (lf 62127843434569) (lf 16175145191)) (node (node (lf 10805813403) (lf 3359091) (lf 10805813403) (lf 10805813403)) (lf 11658617006051033448476) (lf 122060287959238) (lf 131407411994831))) (node (node (node (lf 565253) (lf 17249050849) (lf 565253) (lf 565253)) (node (lf 12282355879) (lf 15033171975) (lf 12282355879) (lf 12282355879)) (lf 8412670172895966150788) (lf 6510338139)) (node (node (lf 3422724115) (lf 3309861) (lf 3422724115) (lf 3422724115)) (node (lf 11879702699) (lf 123157382692916) (lf 11879702699) (lf 11879702699)) (lf 129207314800843) (lf 13134550210374361710628)) (node (node (lf 31338296188949) (lf 3391829) (lf 31338296188949) (lf 31338296188949)) (node (lf 104465954168982) (lf 125359358771296) (lf 104465954168982) (lf 104465954168982)) (lf 132506252353741) (lf 131407546245323)) (node (node (lf 6375596059) (lf 3539325) (lf 6375596059) (lf 6375596059)) (lf 4228341791) (lf 136904298930389) (lf 132507192107217))) (node (node (node (lf 9740205138888510980100) (lf 3350935) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 12080021521) (lf 11879620745) (lf 11879620745)) (lf 127007486189767) (lf 123710025162959)) (node (node (lf 29139004497941) (lf 3359031) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686383) (lf 131953610063926) (lf 16174686383) (lf 16174686383)) (lf 13758980293) (lf 13208364209916567371846)) (node (node (lf 7969822190145161576596) (lf 3342685) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639129) (lf 16644915320) (lf 12416639129) (lf 12416639129)) (lf 102157552558725185994768402) (lf 132507057873069)) (node (node (lf 53328528793625) (lf 12080021509) (lf 53328528793625) (lf 53328528793625)) (lf 17248542881) (lf 51133398278171) (lf 203416228479026))) (node (node (node (lf 918828892453732484) (lf 3211535) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 15301640209) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 99135754491495030974873608) (lf 1585320401323032608)) (node (node (lf 6641530511650192507012) (lf 3277117) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638579221) (lf 119860189937736) (lf 31339638579221) (lf 31339638579221)) (lf 7449731147) (lf 66527500755045)) (node (node (lf 120407194820755) (lf 3424615) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399003) (lf 120960776315028) (lf 9298240007368015970476)) (node (node (lf 3422871587) (lf 15301640197) (lf 3422871587) (lf 3422871587)) (lf 6644342851) (lf 68725718605853) (lf 1153058409375531192)))) (node (node (node (node (lf 1597573) (lf 7449862207) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 12214255623) (lf 15369412773) (lf 15369412773)) (lf 117111478853827) (lf 139103322218653)) (node (node (lf 927837191354318982) (lf 3522841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218149) (lf 125354526933016) (lf 15906218149) (lf 15906218149)) (lf 8560226109437932765320) (lf 1876069)) (node (node (lf 118209782161559) (lf 3539273) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638441930775) (lf 126458199326806) (lf 34638441930775) (lf 34638441930775)) (lf 62128917192781) (lf 136905372803301)) (node (node (lf 12684894365) (lf 3506547) (lf 12684894365) (lf 12684894365)) (lf 16980091067) (lf 122060220711062) (lf 1080995317913600174))) (node (node (node (lf 1613957) (lf 17248952545) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 15435874311) (lf 127005338427555) (lf 127005338427555)) (lf 56629748359235) (lf 6510338127)) (node (node (lf 5570224147) (lf 3195179) (lf 5570224147) (lf 5570224147)) (node (lf 11745452199) (lf 131953475846196) (lf 11745452199) (lf 11745452199)) (lf 1053962173398221003) (lf 128108474179749)) (node (node (lf 10330428900450345598984) (lf 3539285) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515577) (lf 136354475212896) (lf 1515577) (lf 1515577)) (lf 8855446076609906966672) (lf 1941613)) (node (node (lf 10805829787) (lf 3441023) (lf 10805829787) (lf 10805829787)) (lf 12819325111) (lf 136903762026649) (lf 132507057856721))) (node (node (node (lf 368657) (lf 3514795) (lf 368657) (lf 368657)) (node (lf 15637815433) (lf 12482723857) (lf 15637815433) (lf 15637815433)) (lf 127008023044291) (lf 1008928926708908190)) (node (node (lf 83417800140907063963435012) (lf 3506487) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1974449) (lf 116560715481146) (lf 1974449) (lf 1974449)) (lf 15906513101) (lf 13208364209366475784230)) (node (node (lf 1269787) (lf 3408225) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 138555109113976) (lf 136901614297241) (lf 136901614297241)) (lf 46734814781461) (lf 139104127639757)) (node (node (lf 10805829789) (lf 12482723845) (lf 10805829789) (lf 10805829789)) (lf 17248526497) (lf 12765570287955624935450) (lf 991288))) (node (node (node (lf 253959) (lf 3326223) (lf 253959) (lf 253959)) (node (lf 1417261) (lf 1916945) (lf 1417261) (lf 1417261)) (lf 114912455614661) (lf 123710025113761)) (node (node (lf 1237015) (lf 3309887) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 15705112648) (lf 33538930286629) (lf 33538930286629)) (lf 14027448523) (lf 66527500755017)) (node (node (lf 981886983952629915) (lf 3178857) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584834534455804051482) (lf 1761367) (lf 7584211047)) (node (node (lf 11476967587) (lf 1916933) (lf 11476967587) (lf 11476967587)) (lf 13624713411) (lf 68725987057741) (lf 1925339))))) (node (node (node (node (node (lf 286725) (lf 68726792364093) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 16644087928) (lf 55528894341157) (lf 55528894341157)) (lf 55530236715075) (lf 105181121531399715726917660)) (node (node (lf 647215) (lf 3277077) (lf 647215) (lf 647215)) (node (lf 4094042157) (lf 16644186232) (lf 4094042157) (lf 4094042157)) (lf 114912455614601) (lf 9445746397716005191888)) (node (node (lf 47832447000599) (lf 3227973) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363446580124630417428) (lf 119860995244116) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040714443) (lf 13282160193960349040712)) (node (node (lf 6241361947) (lf 3309935) (lf 6241361947) (lf 6241361947)) (lf 1548349) (lf 1540282755446358038) (lf 7449927727))) (node (node (node (lf 1597587) (lf 210014103650366) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 13422878792) (lf 56628540137507) (lf 56628540137507)) (lf 117111747322053) (lf 9298167940976811344028)) (node (node (lf 663569) (lf 3178785) (lf 663569) (lf 663569)) (node (lf 4228259887) (lf 138548666662936) (lf 4228259887) (lf 4228259887)) (lf 1486230763086635074) (lf 55531981545509)) (node (node (lf 6715326495144419672198) (lf 3178833) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 123159932829786) (lf 34638307581975) (lf 34638307581975)) (lf 114912858317001) (lf 15638241481)) (node (node (lf 8117414157133615939732) (lf 3219847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16980091061) (lf 123709622509769) (lf 62129856946257))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 12416508069) (lf 16107233392) (lf 12416508069) (lf 12416508069)) (lf 56630687948871) (lf 6376087583)) (node (node (lf 10403094675) (lf 3309873) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 129757741613220)) (node (node (lf 119307280507029) (lf 3490135) (lf 119307280507029) (lf 119307280507029)) (node (lf 1405189058262908952) (lf 136354743648356) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 5704933443) (lf 68727060930605)) (node (node (lf 12819095707) (lf 1089543) (lf 12819095707) (lf 12819095707)) (lf 105015911309471) (lf 9150593986187843240136) (lf 8892402629997261095088))) (node (node (node (lf 9887797121271134814212) (lf 3178765) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044936280432230536) (lf 14228267092) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 8486466157489704943750) (lf 53332690051105)) (node (node (lf 99516339626131) (lf 3277113) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 126456320278586) (lf 3959873587) (lf 3959873587)) (lf 1695823) (lf 130857454854342)) (node (node (lf 10404224882845128286226) (lf 3375461) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622837) (lf 1531270608053633044) (lf 139104396091597)) (node (node (lf 15100813469) (lf 14228168788) (lf 15100813469) (lf 15100813469)) (lf 1153025970829394080) (lf 1810525) (lf 141303956054201)))) (node (node (node (node (lf 548871) (lf 1711436585126035516) (lf 548871) (lf 548871)) (node (lf 12148056227) (lf 1187847) (lf 12148056227) (lf 12148056227)) (lf 55530505183301) (lf 121510733455565)) (node (node (lf 1695889) (lf 3277079) (lf 1695889) (lf 1695889)) (node (lf 7315365933) (lf 100065759117336) (lf 7315365933) (lf 7315365933)) (lf 128107132035269) (lf 9445746397715736690848)) (node (node (lf 84023517438318590189256710) (lf 3227975) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 15705210964) (lf 103915996881045) (lf 103915996881045)) (lf 8781650092566125297862) (lf 15638257893)) (node (node (lf 4093878293) (lf 3441009) (lf 4093878293) (lf 4093878293)) (lf 68723570860061) (lf 122610110881991) (lf 132507192090799))) (node (node (node (lf 73733) (lf 17249050873) (lf 73733) (lf 73733)) (node (lf 11745419427) (lf 14362402902) (lf 11745419427) (lf 11745419427)) (lf 7822338331541218279556) (lf 1826911)) (node (node (lf 1712273) (lf 3457315) (lf 1712273) (lf 1712273)) (node (lf 4228243495) (lf 116560312827956) (lf 4228243495) (lf 4228243495)) (lf 120410282221763) (lf 59930162274341)) (node (node (lf 18143619768341) (lf 3277139) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437260579116744491030) (lf 131956025983066) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 132506252353743) (lf 16712016073)) (node (node (lf 6375612447) (lf 3441021) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 119311441666201) (lf 13577312605488242360368))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 15637880999) (lf 16912539772) (lf 15637880999) (lf 15637880999)) (lf 118210990497987) (lf 123710025195735)) (node (node (lf 29138736029715) (lf 3473717) (lf 29138736029715) (lf 29138736029715)) (node (lf 1369155862660481040) (lf 125356540198966) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 7315497029) (lf 61029942616135)) (node (node (lf 101715631349909) (lf 3440987) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107974297) (lf 136354877866086) (lf 101717107974297) (lf 101717107974297)) (lf 5839151123) (lf 132507057873125)) (node (node (lf 14966841503) (lf 1187973) (lf 14966841503) (lf 14966841503)) (lf 17248542909) (lf 9150593986187843141784) (lf 811091))) (node (node (node (lf 1417373) (lf 3293453) (lf 1417373) (lf 1417373)) (node (lf 1342104577880981547) (lf 14630920282) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 57729796874311) (lf 1585320401457348640)) (node (node (lf 117108525703317) (lf 3440955) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 138550948364346) (lf 1482805) (lf 1482805)) (lf 7449747535) (lf 130857387475110)) (node (node (lf 102814874558611) (lf 3506533) (lf 102814874558611) (lf 102814874558611)) (lf 16711622809) (lf 119311307415701) (lf 9298240007368016167116)) (node (node (lf 2885984291) (lf 14630821978) (lf 2885984291) (lf 2885984291)) (lf 4765294659) (lf 53332555816989) (lf 140754200232120)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 10201653272) (lf 125906229436579) (lf 125906229436579)) (lf 97926681079912863791333380) (lf 139103322218709)) (node (node (lf 1433759) (lf 3424537) (lf 1433759) (lf 1433759)) (node (lf 12685025453) (lf 117657945423896) (lf 12685025453) (lf 12685025453)) (lf 119311039013001) (lf 6778806307)) (node (node (lf 118207768879251) (lf 3424585) (lf 118207768879251) (lf 118207768879251)) (node (lf 103366241058964) (lf 119861129461846) (lf 103366241058964) (lf 103366241058964)) (lf 62128917192783) (lf 136904835915977)) (node (node (lf 10537361557) (lf 3391859) (lf 10537361557) (lf 10537361557)) (lf 12685107381) (lf 122060287959190) (lf 131407411994799))) (node (node (node (lf 1122437) (lf 141303956250849) (lf 1122437) (lf 1122437)) (node (lf 15503581351) (lf 15033491552) (lf 15503581351) (lf 15503581351)) (lf 8412670172896167501956) (lf 53332690001999)) (node (node (lf 5570207763) (lf 3227943) (lf 5570207763) (lf 5570207763)) (node (lf 11879702695) (lf 125356405981236) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 13134568224772871192612)) (node (node (lf 10330320810210796666888) (lf 3424597) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 101167352037526) (lf 126458870415456) (lf 101167352037526) (lf 101167352037526)) (lf 132506252353737) (lf 15906726059)) (node (node (lf 4228112407) (lf 3359103) (lf 4228112407) (lf 4228112407)) (lf 4228309039) (lf 123709622493337) (lf 132507192107185))) (node (node (node (lf 13490135177) (lf 3416479) (lf 13490135177) (lf 13490135177)) (node (lf 15637815461) (lf 12080783412) (lf 15637815461) (lf 15637815461)) (lf 127008023060679) (lf 123710025162911)) (node (node (lf 46731190542357) (lf 3408183) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450157) (lf 136351656640566) (lf 1450157) (lf 1450157)) (lf 15906480331) (lf 13208364209916567371814)) (node (node (lf 7969822186296669536392) (lf 3318163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711622839) (lf 16913350780) (lf 16711622839) (lf 16711622839)) (lf 1744981) (lf 139104127639781)) (node (node (lf 53328528777241) (lf 12080685108) (lf 53328528777241) (lf 53328528777241)) (lf 17248526521) (lf 52232909905947) (lf 2039929))) (node (node (node (lf 253969) (lf 3244303) (lf 253969) (lf 253969)) (node (lf 1053944579064430763) (lf 15302008932) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101532526851584983048) (lf 141302345490653)) (node (node (lf 7822122132367603810436) (lf 3309885) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33538661834789) (lf 123158724870216) (lf 33538661834789) (lf 33538661834789)) (lf 6375989319) (lf 57731273498697)) (node (node (lf 120409073901723) (lf 3457383) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487963) (lf 118761551593620) (lf 9298226494919463764140)) (node (node (lf 6644129827) (lf 15301910628) (lf 6644129827) (lf 6644129827)) (lf 5570617411) (lf 53332555767885) (lf 2072811)))) (node (node (node (node (lf 1204359) (lf 25636487262) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 12214919222) (lf 125906229502117) (lf 125906229502117)) (lf 125907571876035) (lf 139103053717709)) (node (node (lf 1187857) (lf 3162395) (lf 1187857) (lf 1187857)) (node (lf 15906349229) (lf 126454038577176) (lf 15906349229) (lf 15906349229)) (lf 8560262138234951729288) (lf 59930430972003)) (node (node (lf 100615985488019) (lf 3162443) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772698647) (lf 15705227350) (lf 31339772698647) (lf 31339772698647)) (lf 62128917192777) (lf 132506789388489)) (node (node (lf 14832378013) (lf 3539315) (lf 14832378013) (lf 14832378013)) (lf 103916399665325) (lf 123709622509781) (lf 1080995317645164718))) (node (node (node (lf 1105927) (lf 1157563659344281824) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 15436144742) (lf 127005875298467) (lf 127005875298467)) (lf 47834058006599) (lf 6510338079)) (node (node (lf 3422773267) (lf 3244331) (lf 3422773267) (lf 3422773267)) (node (lf 12819226795) (lf 136351522422836) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 130307497435301)) (node (node (lf 10330428900450345582600) (lf 3359063) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339772813337) (lf 138553498501216) (lf 31339772813337) (lf 31339772813337)) (lf 8855446076609906933904) (lf 68727060930661)) (node (node (lf 10805829783) (lf 3473791) (lf 10805829783) (lf 10805829783)) (lf 12819325103) (lf 136904298930377) (lf 141303419347153))) (node (node (node (lf 630801) (lf 3547567) (lf 630801) (lf 630801)) (node (lf 828759099600830600) (lf 12483436602) (lf 828759099600830600) (lf 828759099600830600)) (lf 127008023109831) (lf 1008928926440472734)) (node (node (lf 83418980732527781374738436) (lf 3522871) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 117660227125306) (lf 3691421747) (lf 3691421747)) (lf 14832738501) (lf 131407277777095)) (node (node (lf 32437673631771) (lf 3440993) (lf 32437673631771) (lf 32437673631771)) (lf 1515701) (lf 51132995510293) (lf 139104127639725)) (node (node (lf 10805829785) (lf 12483338298) (lf 10805829785) (lf 10805829785)) (lf 17248428193) (lf 12765561280206010400794) (lf 8121024568))) (node (node (node (lf 385031) (lf 3490067) (lf 385031) (lf 385031)) (node (lf 3020251173) (lf 1917073) (lf 3020251173) (lf 3020251173)) (lf 119310502125765) (lf 141302345490593)) (node (node (lf 30238247673875) (lf 3350935) (lf 30238247673875) (lf 30238247673875)) (node (lf 33538930286613) (lf 131954818023496) (lf 33538930286613) (lf 33538930286613)) (lf 14027448519) (lf 66528037642341)) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 52232641470535) (lf 62129856897071)) (node (node (lf 11476983971) (lf 1917061) (lf 11476983971) (lf 11476983971)) (lf 13624729795) (lf 68725987057693) (lf 1925307))))) (node (node (node (node (node (lf 548869) (lf 208915598770268) (lf 548869) (lf 548869)) (node (lf 10773132750418740527108) (lf 16912449541) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 55530505150531) (lf 123709890978005)) (node (node (lf 9961593105864873607174) (lf 3162391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 16912449553) (lf 7315267629) (lf 7315267629)) (lf 128107668906183) (lf 8302034753247350751392)) (node (node (lf 47832446984211) (lf 3342661) (lf 47832446984211) (lf 47832446984211)) (node (lf 11363464594523139899412) (lf 123159530176596) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966972615) (lf 132506789404901)) (node (node (lf 2214830101) (lf 3342703) (lf 2214830101) (lf 2214830101)) (lf 33539064504349) (lf 1540278906820018198) (lf 13503521126143398363182))) (node (node (node (lf 1597603) (lf 210014103650366) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 14227767303) (lf 56628540203047) (lf 56628540203047)) (lf 125907840344261) (lf 9298167940976811278492)) (node (node (lf 1187977) (lf 3277089) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 100067638165556) (lf 7449485359) (lf 7449485359)) (lf 113813212455107) (lf 59930430971973)) (node (node (lf 7895918115861830975622) (lf 3211601) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437260579666835947558) (lf 125358956118106) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 132505178595533) (lf 136905372803273)) (node (node (lf 1302559) (lf 3375485) (lf 1302559) (lf 1302559)) (lf 16980091053) (lf 136904298930391) (lf 62129722695761))) (node (node (node (lf 1122439) (lf 3227907) (lf 1122439) (lf 1122439)) (node (lf 11208532105) (lf 16643981319) (lf 11208532105) (lf 11208532105)) (lf 98530627489893313900199942) (lf 6376054863)) (node (node (lf 10403111059) (lf 3375413) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 117659958689846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241787981) (lf 1062977070777794724)) (node (node (lf 119307817394327) (lf 3539287) (lf 119307817394327) (lf 119307817394327)) (node (lf 1405189058262892568) (lf 138553766936676) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 5704933395) (lf 68726792429645)) (node (node (lf 14966579355) (lf 139269) (lf 14966579355) (lf 14966579355)) (lf 860289795624386718) (lf 8265118743802991411352) (lf 9445818464107209818288))) (node (node (node (lf 1286289) (lf 3195149) (lf 1286289) (lf 1286289)) (node (lf 1044936280432214152) (lf 14362001425) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 1646665) (lf 53332689952801)) (node (node (lf 117108525670547) (lf 3309881) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405347) (lf 15704997946) (lf 3691405347) (lf 3691405347)) (lf 5436465227) (lf 130857454854310)) (node (node (lf 10404368998033204142098) (lf 3391845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280857) (lf 12544200348022960848916) (lf 139104396091565)) (node (node (lf 15100813465) (lf 14362001413) (lf 15100813465) (lf 15100813465)) (lf 1153025970560958624) (lf 53332555817045) (lf 136904835801273)))) (node (node (node (node (lf 286739) (lf 1711436585126035516) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 1105937) (lf 15369281699) (lf 15369281699)) (lf 55531042054213) (lf 139103053766869)) (node (node (lf 1302663) (lf 3293463) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 102264782405656) (lf 97318390292645) (lf 97318390292645)) (lf 128107668906181) (lf 9445746396616225063072)) (node (node (lf 84023517546408279781031942) (lf 3342663) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103366442524836) (lf 131955623329876) (lf 103366442524836) (lf 103366442524836)) (lf 1712209) (lf 136905372803303)) (node (node (lf 6241361941) (lf 3457393) (lf 6241361941) (lf 6241361941)) (lf 68723570810925) (lf 119311441649815) (lf 132507192058063))) (node (node (node (lf 172037) (lf 141304224686305) (lf 172037) (lf 172037)) (node (lf 12282290339) (lf 14630469639) (lf 12282290339) (lf 12282290339)) (lf 8412634141899923931268) (lf 53332690034775)) (node (node (lf 1204243) (lf 3178789) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 117659824472116) (lf 7449468967) (lf 7449468967)) (lf 129207314784459) (lf 13134568226422340206660)) (node (node (lf 31337759301653) (lf 3342675) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (lf 123709085556937) (lf 9150666052579048063176)) (node (node (lf 2080595991) (lf 3473789) (lf 2080595991) (lf 2080595991)) (lf 4228341815) (lf 136903762043033) (lf 13577312604388730732592))) (node (node (node (lf 1122313) (lf 3293443) (lf 1122313) (lf 1122313)) (node (lf 15637733513) (lf 10200743953) (lf 15637733513) (lf 15637733513)) (lf 127007083520195) (lf 123710025195727)) (node (node (lf 46730922074131) (lf 3506485) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450159) (lf 126456051843126) (lf 1450159) (lf 1450159)) (lf 7315628109) (lf 61029942616103)) (node (node (lf 119307817394325) (lf 3490139) (lf 119307817394325) (lf 119307817394325)) (node (lf 136901614297269) (lf 138553901154406) (lf 136901614297269) (lf 136901614297269)) (lf 6107586627) (lf 139104396091627)) (node (node (lf 8191210140627843104918) (lf 10200743941) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819308705) (lf 9150593986187708924056) (lf 811059))) (node (node (node (lf 1679517) (lf 3326221) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 15033171985) (lf 129204361715875) (lf 129204361715875)) (lf 12101532530700077023300) (lf 12986944728738600452128)) (node (node (lf 117110136316053) (lf 3506491) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538930286643) (lf 116561655005256) (lf 33538930286643) (lf 33538930286643)) (lf 5302214727) (lf 1908841)) (node (node (lf 120407060603027) (lf 3359079) (lf 120407060603027) (lf 120407060603027)) (lf 16711622809) (lf 121510330671253) (lf 9298240007368016167084)) (node (node (lf 6644080675) (lf 15033171973) (lf 6644080675) (lf 6644080675)) (lf 5033730115) (lf 68725718605909) (lf 136904768684216)))) (node (node (node (node (lf 1204357) (lf 16980353213) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 12080021511) (lf 12148121765) (lf 12148121765)) (lf 97926681115943859833552900) (lf 123709890928797)) (node (node (lf 1695903) (lf 3473689) (lf 1695903) (lf 1695903)) (node (lf 15906250925) (lf 119856968712216) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443769540) (lf 6913024067)) (node (node (lf 100615985504407) (lf 3457353) (lf 100615985504407) (lf 100615985504407)) (node (lf 846777897163456660) (lf 123159664394326) (lf 846777897163456660) (lf 846777897163456660)) (lf 53331750395977) (lf 16712016103)) (node (node (lf 12684861595) (lf 3424627) (lf 12684861595) (lf 12684861595)) (lf 12685107373) (lf 118761685827734) (lf 1080995317913796814))) (node (node (node (lf 1220741) (lf 17249018097) (lf 1220741) (lf 1220741)) (node (lf 15503646887) (lf 15301640199) (lf 15503646887) (lf 15503646887)) (lf 1630279) (lf 6510338135)) (node (node (lf 1812127763) (lf 3260711) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 126455917625396) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 13134568226422339960868)) (node (node (lf 10330428900450345598996) (lf 3473749) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 855785096552431766) (lf 15705309280) (lf 855785096552431766) (lf 855785096552431766)) (lf 8265082710607389065360) (lf 16040943819)) (node (node (lf 6375596055) (lf 3383707) (lf 6375596055) (lf 6375596055)) (lf 4228309023) (lf 136903762026697) (lf 132507192074449))) (node (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416491657) (lf 12214255633) (lf 12416491657) (lf 12416491657)) (lf 118211393151171) (lf 122610245099727)) (node (node (lf 46732801155093) (lf 3424567) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 138550679928886) (lf 16174686381) (lf 16174686381)) (lf 14027432133) (lf 13208337187768711561254)) (node (node (lf 7969822190145161576584) (lf 3342687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 136355548954736) (lf 12416639129) (lf 12416639129)) (lf 51132995625029) (lf 130307900350669)) (node (node (lf 10625473221738958618640) (lf 12214255621) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12685025441) (lf 12765570287955625001034) (lf 991336))) (node (node (node (lf 385041) (lf 3260687) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 15435874321) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101532530700077023240) (lf 123710025179345)) (node (node (lf 7822230220957683957892) (lf 3162431) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538661834773) (lf 125357748158536) (lf 33538661834773) (lf 33538661834773)) (lf 7449731143) (lf 66528037642343)) (node (node (lf 120409073868947) (lf 3506535) (lf 120409073868947) (lf 120409073868947)) (lf 34638576115739) (lf 120960574849172) (lf 9298240007367613317292)) (node (node (lf 87650737709102135901454371) (lf 15435874309) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 6644359235) (lf 68725987057749) (lf 2072795)))) (node (node (node (node (lf 1335431) (lf 25636487230) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 12482723847) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 117111747289283) (lf 139103053717661)) (node (node (lf 139273) (lf 3195163) (lf 139273) (lf 139273)) (node (lf 8707709976289488486564) (lf 15704719384) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443769480) (lf 57731139264549)) (node (node (lf 118208171532435) (lf 3195211) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638307680295) (lf 131955757547606) (lf 34638307680295) (lf 34638307680295)) (lf 101553310987325458780586000) (lf 16175145189)) (node (node (lf 12684861589) (lf 3252619) (lf 12684861589) (lf 12684861589)) (lf 103916399665309) (lf 119311441764553) (lf 1076488969238724782))) (node (node (node (lf 73735) (lf 3162371) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 1916935) (lf 127005875364007) (lf 127005875364007)) (lf 56630151028807) (lf 6376087639)) (node (node (lf 5570256915) (lf 3309867) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 138550545711156) (lf 16040452267) (lf 16040452267)) (lf 5436448843) (lf 129757943210180)) (node (node (lf 88520954929301) (lf 3408215) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524279136309) (lf 126459138850916) (lf 66524279136309) (lf 66524279136309)) (lf 8855446076609772716176) (lf 62129722662989)) (node (node (lf 12819112095) (lf 3506559) (lf 12819112095) (lf 12819112095)) (lf 12819325087) (lf 123709622395033) (lf 141303419347121))) (node (node (node (lf 237573) (lf 3383707) (lf 237573) (lf 237573)) (node (lf 1044936280432230564) (lf 13422362641) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 7896134315035445444742) (lf 1004422578034032798)) (node (node (lf 86321931657363) (lf 3178809) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959857203) (lf 119859250413626) (lf 3959857203) (lf 3959857203)) (lf 15906480325) (lf 131407277777063)) (node (node (lf 50031738724379) (lf 3473761) (lf 50031738724379) (lf 50031738724379)) (lf 12416622745) (lf 1531274456545771588) (lf 139104396091621)) (node (node (lf 123705863954585) (lf 13422362629) (lf 123705863954585) (lf 123705863954585)) (lf 855787295642878112) (lf 14967087323) (lf 8121024568))) (node (node (node (lf 647175) (lf 3178773) (lf 647175) (lf 647175)) (node (lf 4094009387) (lf 16107044881) (lf 4094009387) (lf 4094009387)) (lf 128106595147973) (lf 141302345474265)) (node (node (lf 47830433718291) (lf 3547567) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339638464533) (lf 136352864600136) (lf 31339638464533) (lf 31339638464533)) (lf 14966989007) (lf 62129454227529)) (node (node (lf 2214830107) (lf 3342701) (lf 2214830107) (lf 2214830107)) (lf 11584834533905444192282) (lf 47834326425623) (lf 7584211023)) (node (node (lf 93469629776035) (lf 16107044869) (lf 93469629776035) (lf 93469629776035)) (lf 111063963566275) (lf 68725718556749) (lf 1794235))))) (node (node (node (node (node (lf 155655) (lf 208915598770236) (lf 155655) (lf 155655)) (node (lf 10773348923200854310916) (lf 16912523388) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 55531042021443) (lf 123709890977997)) (node (node (lf 1302673) (lf 3211543) (lf 1302673) (lf 1302673)) (node (lf 4094009381) (lf 16912621692) (lf 4094009381) (lf 4094009381)) (lf 119310502125705) (lf 9445746397716005191840)) (node (node (lf 47832447049751) (lf 3162439) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363464596172608667668) (lf 125358553464916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714439) (lf 136904835916005)) (node (node (lf 4093911069) (lf 3375473) (lf 4093911069) (lf 4093911069)) (lf 68723570860085) (lf 1540282755446259734) (lf 132507192090855))) (node (node (node (lf 873787397950718084) (lf 141304224751857) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10846928735012479320070) (lf 14228185172) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 125908377215173) (lf 9298154428528259072156)) (node (node (lf 1319057) (lf 3391779) (lf 1319057) (lf 1319057)) (node (lf 4228243499) (lf 102266661453876) (lf 4228243499) (lf 4228243499)) (lf 120410416455883) (lf 59930430971941)) (node (node (lf 7896026205551422750854) (lf 3342673) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437260579666835947542) (lf 126458467762266) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 123709085573321) (lf 16712081641)) (node (node (lf 2214846487) (lf 3391869) (lf 2214846487) (lf 2214846487)) (lf 16980091037) (lf 123709622509721) (lf 13577312605488510992464))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 15637733541) (lf 16644104312) (lf 15637733541) (lf 15637733541)) (lf 98531217785703672605851654) (lf 6376054815)) (node (node (lf 84672462880915) (lf 3391797) (lf 84672462880915) (lf 84672462880915)) (node (lf 1450033) (lf 119858981978166) (lf 1450033) (lf 1450033)) (lf 7315529805) (lf 1892455)) (node (node (lf 119307280507017) (lf 3359067) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639157) (lf 15705358438) (lf 12416639157) (lf 12416639157)) (lf 6107619411) (lf 68726792429613)) (node (node (lf 12819095703) (lf 1187845) (lf 12819095703) (lf 12819095703)) (lf 12819341489) (lf 9150593986187843240088) (lf 9445818464106941382832))) (node (node (node (lf 1417361) (lf 3244301) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 14362484822) (lf 1400875) (lf 1400875)) (lf 44535120453701) (lf 1585320401457348688)) (node (node (lf 117110136283283) (lf 3359035) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840803) (lf 131953878499386) (lf 3959840803) (lf 3959840803)) (lf 5436465223) (lf 1071984270166769830)) (node (node (lf 87421711769747) (lf 3424613) (lf 87421711769747) (lf 87421711769747)) (lf 1515673) (lf 1531274456545656852) (lf 139104127590605)) (node (node (lf 8264866511433774596240) (lf 14362386518) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1153024871049330848) (lf 53332555817037) (lf 140754200363224)))) (node (node (node (node (lf 548883) (lf 1711436585126035516) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 1187975) (lf 99517413499043) (lf 99517413499043)) (lf 55531042086981) (lf 121510733455517)) (node (node (lf 1433735) (lf 3375385) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 109961363914776) (lf 11611234469) (lf 11611234469)) (lf 119310502109321) (lf 6913040483)) (node (node (lf 87421443301523) (lf 3375433) (lf 87421443301523) (lf 87421443301523)) (node (lf 103366442524820) (lf 136353669906516) (lf 103366442524820) (lf 103366442524820)) (lf 53331750412361) (lf 132506789404873)) (node (node (lf 6241624093) (lf 3482023) (lf 6241624093) (lf 6241624093)) (lf 68723570810909) (lf 122609976533143) (lf 132507192058031))) (node (node (node (lf 303109) (lf 17249050865) (lf 303109) (lf 303109)) (node (lf 15503515811) (lf 14630838362) (lf 15503515811) (lf 15503515811)) (lf 8412670170696942895236) (lf 53332690034767)) (node (node (lf 1812111379) (lf 3227941) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 119858847760436) (lf 7449600047) (lf 7449600047)) (lf 120410416439491) (lf 13134568226422340206628)) (node (node (lf 31338296188951) (lf 3375445) (lf 31338296188951) (lf 31338296188951)) (node (lf 104465954168998) (lf 138553095848026) (lf 104465954168998) (lf 104465954168998)) (lf 132505178579145) (lf 16040960235)) (node (node (lf 4228112411) (lf 3506557) (lf 4228112411) (lf 4228112411)) (lf 4228341807) (lf 123709622493385) (lf 141303419363565))) (node (node (node (lf 9739988966106397196292) (lf 3326211) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 10201735192) (lf 12416589989) (lf 12416589989)) (lf 118211393167559) (lf 123710025195679)) (node (node (lf 46732801122323) (lf 3522869) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686383) (lf 15704965174) (lf 16174686383) (lf 16174686383)) (lf 14027432139) (lf 56631493189671)) (node (node (lf 6789122479188201341064) (lf 3277149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515703) (lf 16108044400) (lf 1515703) (lf 1515703)) (lf 6107586579) (lf 132507057873101)) (node (node (lf 1318945) (lf 10201636888) (lf 1318945) (lf 1318945)) (lf 17248542897) (lf 1794139) (lf 679987))) (node (node (node (lf 1679533) (lf 3162383) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 15033573472) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101424440460528091144) (lf 1585320401457250336)) (node (node (lf 117110136348821) (lf 3522875) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638579237) (lf 117661166649416) (lf 31339638579237) (lf 31339638579237)) (lf 6375989323) (lf 62129454243941)) (node (node (lf 120409073885339) (lf 3408231) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 120960776315076) (lf 8855504637150434525356)) (node (node (lf 2886000675) (lf 15033475168) (lf 2886000675) (lf 2886000675)) (lf 5570601027) (lf 68725718605901) (lf 1153058409375531192)))) (node (node (node (node (lf 1335429) (lf 1153060608667254972) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 12080701492) (lf 15369347237) (lf 15369347237)) (lf 112713432342723) (lf 139103322218701)) (node (node (lf 1695919) (lf 3490073) (lf 1695919) (lf 1695919)) (node (lf 12684992677) (lf 123155503644696) (lf 12684992677) (lf 12684992677)) (lf 7969930299079227113608) (lf 6913024035)) (node (node (lf 118208171548823) (lf 3490121) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 125358687682646) (lf 1499191) (lf 1499191)) (lf 62127843418185) (lf 15638257865)) (node (node (lf 10805813397) (lf 3473779) (lf 10805813397) (lf 10805813397)) (lf 12685107357) (lf 999917878962077846) (lf 1080995317913796782))) (node (node (node (lf 1351813) (lf 17249018081) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 15301927012) (lf 100617059360931) (lf 100617059360931)) (lf 47833655337027) (lf 53332690001951)) (node (node (lf 3422740499) (lf 3162411) (lf 3422740499) (lf 3422740499)) (node (lf 16040468655) (lf 15704948788) (lf 16040468655) (lf 16040468655)) (lf 1053955576194228418) (lf 130307766132933)) (node (node (lf 10330428896601853558792) (lf 3490133) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 104465886920854) (lf 131956428636256) (lf 104465886920854) (lf 104465886920854)) (lf 8855378520966094717072) (lf 1071986469458493610)) (node (node (lf 6375858207) (lf 3408255) (lf 6375858207) (lf 6375858207)) (lf 11732412989545260630046) (lf 119311307448473) (lf 141303419363537))) (node (node (node (lf 237585) (lf 3482023) (lf 237585) (lf 237585)) (node (lf 15637717129) (lf 12215001142) (lf 15637717129) (lf 15637717129)) (lf 127007486173379) (lf 122610245099679)) (node (node (lf 46732801187861) (lf 3473719) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686381) (lf 109963645616186) (lf 16174686381) (lf 16174686381)) (lf 14832771277) (lf 13208364209916567142438)) (node (node (lf 7969822190145161560200) (lf 3375457) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622839) (lf 138554572243056) (lf 16711622839) (lf 16711622839)) (lf 51132995624981) (lf 130307900350637)) (node (node (lf 10625756950164884652048) (lf 12214902838) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 17248526513) (lf 12765570287955625000986) (lf 8121024568))) (node (node (node (lf 647185) (lf 3293455) (lf 647185) (lf 647185)) (node (lf 1053944579064422562) (lf 15436226662) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12101532530700077006856) (lf 123710025179297)) (node (node (lf 7822230220957885309060) (lf 3277119) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 29140480991253) (lf 126457259802696) (lf 29140480991253) (lf 29140480991253)) (lf 7449862223) (lf 62129454243913)) (node (node (lf 837756402579759250) (lf 3539303) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051498) (lf 990910679573102740) (lf 1957999)) (node (node (lf 11208532131) (lf 15436128358) (lf 11208532131) (lf 11208532131)) (lf 13356277955) (lf 53332555767837) (lf 2072763)))) (node (node (node (node (lf 1597575) (lf 25636356158) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 12483354682) (lf 1368103) (lf 1368103)) (lf 125907840311491) (lf 9298167940976811344076)) (node (node (lf 270353) (lf 3244315) (lf 270353) (lf 270353)) (node (lf 1433647) (lf 131951596797976) (lf 1433647) (lf 1433647)) (lf 8560262142083443753096) (lf 59930162520133)) (node (node (lf 118209782145171) (lf 3244363) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307680279) (lf 136353804124246) (lf 34638307680279) (lf 34638307680279)) (lf 101553901283135817486237712) (lf 136904835899593)) (node (node (lf 14832345237) (lf 3449251) (lf 14832345237) (lf 14832345237)) (lf 12685058221) (lf 136903762043093) (lf 1974385))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 1917063) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 56630687899719) (lf 52232909938719)) (node (node (lf 82814444134824463330082835) (lf 3211569) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226791) (lf 102266795671606) (lf 12819226791) (lf 12819226791)) (lf 5167996997) (lf 129757943210148)) (node (node (lf 84122774184073) (lf 3424599) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279136281) (lf 15705342052) (lf 66524279136281) (lf 66524279136281)) (lf 5839167571) (lf 62129722662957)) (node (node (lf 14966595743) (lf 57349) (lf 14966595743) (lf 14966595743)) (lf 12819292335) (lf 136904298930329) (lf 9445818464107210014928))) (node (node (node (lf 630789) (lf 3211529) (lf 630789) (lf 630789)) (node (lf 1044931881714614408) (lf 13422960712) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 8486430125394151096454) (lf 1843297)) (node (node (lf 99516071190675) (lf 3211577) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187619) (lf 123157785346106) (lf 3557187619) (lf 3557187619)) (lf 15906611405) (lf 128108608413863)) (node (node (lf 50031738740763) (lf 3490145) (lf 50031738740763) (lf 50031738740763)) (lf 16711622837) (lf 12544200348022960848916) (lf 132507057823949)) (node (node (lf 15100813471) (lf 13422862408) (lf 15100813471) (lf 15100813471)) (lf 1153025970829459632) (lf 14967070875) (lf 141303956185305))) (node (node (node (lf 385055) (lf 3195157) (lf 385055) (lf 385055)) (node (lf 7315234859) (lf 16107315312) (lf 7315234859) (lf 7315234859)) (lf 119311039013063) (lf 123709890896033)) (node (node (lf 30238650343447) (lf 3178821) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363464596172608782372) (lf 138551887888456) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040730831) (lf 66527500738633)) (node (node (lf 1946378261) (lf 3162479) (lf 1946378261) (lf 1946378261)) (lf 12819341499) (lf 52232641372183) (lf 7584210991)) (node (node (lf 1351717) (lf 16107217008) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 68725718556701) (lf 138554170359994))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe8c1a383e7061a09041994c658efa206a631c85d1366207a630c2d907c9317e018802d18a93176018802d00562f241a687eb0fd216c42dd86ed13c2277429f85631262214c4888c5b88e610fc11a89f498b310a40384c57806200b44668859126e0d5c3f585b113c2315629f856298930d341984769883a15ba146c76900e1000e00183ab01f2312414689d518970d4c198428d875604bc0e781ad02b201744e2802f005a00044df831f189627d41d683b313b2058c146889b113a274441f88430606228c43888c503ae021442e8639136631446274c538bea159a628c83510361df44fe4c4f8e2a31361b487e898970eac0e7815900ba2714017802d000226fc1d683b313b2058c44d889d107e210c451887103ae02143c08639051a274418188c510ba26cc40d428d86be0e4c1ee8381061a1fec14682b103f209c2624c12f17a1311e4d489a6981b169442dc8370fcd157e60188c4800727946068a01000604bc0d680f900ba00044df855f13aa04344428887111220fc421884711462274439816310b60592622c59f0fd9310e1ab8c3e9883167c3f5485b86ae216c4fa8c3f846a0cca42dc05d138a00bc01689bf03ae18c461f89d105ba0c0c462885d136620943c0885a987f271c4e089c5137e2f2461882310782026427180850f0620944d9885d125e2f3c4f08bb70b3e14142ca4bcf806200b45e74c3d8b3e1f9a61bc59f184b1c1c3f64c0b86be1fa22afcc0b13a200c4016802b0abe27d438a836318121fa42d2859f0b5227b44f089dd106a20ac4fe8a050a3617d42b3892f126224cc42e885310aa26cc48889ab103a11dc60ec7a11009302e017802d05b60c0c1928b891189157e61b89ed06d230743e682db05c627444ec83930abe0c3460582190e561c9c4f889dd184a27f260ecc3713da00c40168325183a234446a859f10ba21544f0892f1372159c331881e9877159c61cc5e50bea27a43fa8a04986f00c401785a5183a1f3416d89d11812157c390872713e227f4358877912ca1b4c429896e983b00bc016832511a22174462830313a230242af872b0e4227744f8868f183930d6318881e986718ac2c94c31868e0cc2617c6570b3130b637887da985718ac40f4c1f85b20f9a5e8c7d91401000e07c80030206275410f8bd1181b04bc3ec4bd19402233e1ab833290b71e0c042484b90b6233a001c00313ca04bc0ac80f90fb22804376821f0abe212c4fa4bc386d222d616c8262909704a44e089c700522f0c02a81cf06d2098c1668c0c8abf1bb41b487e90fda20d42d489fd0dee2772190c3a500e1000e4f2821f025e06b407c805d138a000c00089bf064227540868885110e222c41f88431096228c44e88b502c6059411382ab064627443ed8a0117d22314466885d10b226cc49b855e86470d24199432193ca087c09780f906420c8c3ed8a0117a21cac39087270e2a27744f889fd13ea1a3c6128c1f13d930a62b18c2790b224da612c031005e00ac28d8c2388ee244442989650d61308641587ea983f169460ec031005e00ac358896510a6244423984350b29306e3588c198ac625a64b4898f1269305e1818c15926e304e4b088cc97a304a44e389c1006200b4015802906d2302c4fa8bc300aa277413182d913fa2f444e88c090fd216942cf882b13da2784502851b0bea11dc2b38c119222303e4d48930981b271c4e087ed0fd21ba41e7845b0b16073404c4c0b806200ac3f687e90b4a16a441a89ed13ba27f428d877908ee2074601890e97a300c4017802d00560c0c463885312222f42604c3630fd9301e5d288ca980b10d42cc4c03936a26ca600c35b07262ff25ffc9f117fb08641864bd197a211ca5fdc5e910112fe621e86d097ef1a3c35848b3933a22ca5fac82b17e70d4c3f44bf197c21fa25f7cbe913a12fb642e88e697d7271c4e08353066a0f041df809889eb160427a881a97d30b74017802d06052f9e1a987ea97cb114c5e64be3884e127a5f0c35f060627425efc473122f216448b4bdd904a2f6e49f899f13712f661af8bd7906a1fa25eac4530dd1242e4ce890a97a7277421f847297970d1c5e54bd1886a1ba25e7c5410ac52f362ce85948abf075c40f8031005a18ac33185d3176e157c4f04bcb87460f9a5e4c34d06652f1e3868bc590661f9a5e1c4530e261ba25e0c2dd070e0bfa5dfc9b512d92ef620686b097771a3c3574bb981ce15c25dbc59f0b252ed636086bf09ba1d840384bb38d821afc26e842a975f141c5d74bb1845e1c543744baf858602625d6c107020a2df25d5ca9701aa2ac24b9c98f12e52ea60648560974f07fc3614ba590ae25a25d1c103064d2e86206855c973f2a5c5cec10301aa160c2b08b9b972a24ea5ccc853118e0c025cbc0cf0ac12e5642e892e9717004c1018b8a972721c45c8c06310cb210c4324b8f907a004a5c6c0131717018c41e89a110c52e264da88d0970f1d6c3ac8070970b0eb440e4b8388a616425c0c40d15e52dfe25783fc96fb088c1128b7b8026021442089a310e12de6438808496ef20145bac85513552dce1aa815496e304642ca4b6f8dea1f5a5b6c45316d708d43744b698df61f5a5b3c20b06212d96076857296c71bd43ea4b6184321b025afcab50dea2ae25aecb090dea2c325adcb5b16862d2c3778b5496b72d6c59e86f516812d6e37886fb1691) (q (ReplayFast.packedGroup 6 0xbc016835306be27544e8831f06052fae41a89fd1056281441b89ed138e2704018802b176e165431584350a0a31cc4ee851b08de244c42a895b0cce178c2f4856f13d20fdc32b845f0132324c4ea823d17d5324e1d687fd13b1318e4f280f9006200b40158837105620d44f68a0513fa318c2cf85a913c22774648c5f50a36159c4988853122225642378c910ccd318e018802d005631cc4ee851b18c627842fa85671262214c488895908de199c21a862b0b2d318e28d803100562edc2ca862b086a11bc631890e992318ac6024c8f869a1fb2646c75f00e1322e39587ec99131e0440d4c879806258a191c8951011000e60c8bbc800303e4000810313aa000c1918a0097ef00c40178bf69903109c35e432399021f6419c834113a2271c4e08c3106460efc1e08235013227d45e8cbd10fa932163b187c897a3271c01486ed0df21bd43788bd113ba27f44f8839f07420f1c294807119071d7c3e44c758ec631d2640c7d906720d044e88c3106460f2c11a89f518972f443ea40038002040c4ea80f900060eac625489596ea2322086c5f517d2317a02ecb751265000e07c80030002040c4ea805d0672043444a8c5b90ba25b43f48c4f0dda1cac393872113ea27744fe89f1087e310e3bc8bd38d1e1b4244ec68f0da9225619c8871921e1fa437680310056313c3958bd313e9043602e8339006200bc41b882b106a27b450289fd0c6a207c4d9885d12ae258c337866b0a3617d44ee89e10b6a1fb4376871f13e21cec35a405f8d1e1de437786d280bb00ac016813b112a215c48a888f10ba26cc02e810d13a2017c4488853118e00bc1a9884713b20dcc181484787720cc2421c2350dc90436018802b17920d343f486ed0e56316c4ee405d906e27b4002c635103d00060d680f900ba00044df89e510e20c5c08688871112210c423889d10e605940028c43138e27044e289bf0fb20d044e88323046a08c461889f50782026427180850f0620744d9885d125e2f3c3ea89e10df227742278bcc98870eac62183390661310e000805d035a26fc18b810d110e210c44e816306e20eac00180f900be30c44e84bff88a61b8a5e8c6f117fd208611a8322800b01740d68001137e21c418b810d110e210c44e816502c6279400180f9006200ac500800507560dc462489d100be0ce462189f510421fa43f586ed0e561c9c2d2859f13ba27f44f689e10a362f3c6088476904320dc415883513da28144fe86310bd21de4335866990361396601895680bf00bc016802b02760c1c6118890800b280402e81ad000226fc4388317021a221c421889d02ca058c444884710e624744f28003006200b45e8833910421fac2d2859f13da27842f285410ace24bc498885d10a6251c4ac805f000a18c42ea866909ca128a63fc2bf013131f62b3851b126619c462bc85512b520864e289bf106e20ac41a89ed140a27f431885e90cd6255c42e89b310421df43bf808497d324dc4048859135d2e565ca89b297a300c4016802b02762244449885310aa231c498895b17d2274462b8bd10b4a167c4f689e10bca159a62bc837105627b450286310bd219aa5efc70d0fcd2f461a687ea90e3279400181ad13aa2f7c18c831f10e2315c5e844eb89d6206a62bc031005a00ac09d8891112a214c42b88c7122a2fc4376872b13ba11dc1b487270fd627f42d2851b13d931461af87ea90e321c45e84c239352231a438c05d138a00b40158001137e20dc4f683b3075a058c44e884310e2021431c8c5113662174447813a97bf000c0d680f9005a00ac5ef8c23063604ec447889510ba215c4d9891518ad2fc6017802d17e131ee018802b0dda1c9c23b851b13f9315e62b8bd098f3192c2c94c5798ce315c4ee4be1805e00b45f087ea98af00c40158c57103e27b431585a5181a165c376843508e5319e2d48c6c98472f7c00180f9006200bc0158c6706720cfc50087e90fd6313c376872b0e421c9c2d289f513ba27c44fe89ed0a361a3c6114c77922225964d4896498eb1d940384bdf800606b4016802b17be0c6c09d888f10ba26cc63a89ed18af01744e28001137e207c40e86390c620ab462b4c75906e2f42639c72b18e30da43f64bdf800603e45ef489792c2225a5efc031005a319c19d833f13a2280441b882b106a27b450289fd17be27842fa8567125e24c4499885d10a621544d989591356207433887a310092f7e018802b0b3e2edc60485950c561bb43958435103e27745ef89bc98cf00c4016802b0276223c448885d10a623444d9893118cd31be39287e698db1cac3f3489b9342226a635c72b181113de40f84f71039319e40f83250fb218ac3e78a010ac62edc4f04c57810a059443881d793462272001c1ad01f204bc001810313aa075c4f68c5707560ee44ec86350fb228041a98c67140a207c4d9885d118a243c497896318d200c40158c5f0fd21fac4f086ed0b6a2774239843f189e27d2634c3530772276441a83cb13fa00bc5e089d117920c340178235043227d44f8873b0dde2eea633c02f005a319c4e882dd0606318c4624c6786a620ac3f483a317923176123830c894b12941fe4c5793aa1f646258a0083af27540e7805d138a000432f81d7114620fc44d81630fb2280441b8c67140a00bc62b8c5d17822742633c837005e00b463389d105ba315c1814c679062) (ReplayFast.packedGroup 6 0x1e9c6b9c9b31ae326d44c34d6f814e029419c833d067e294c52785a101da055a6b6cc87101135ae3ec8a829ad31f243e387390eee359e4028d5b990e206a339cd4d150e18ac2f18d5b0ce60d3c6b2c0a9014e35944d9885d134a335c4044d658152029c6b1c81f07560f926adc08b010e356a6b0c6731ab5357e1dc8a5a9abb356452d4d5b8bba19626acc7fb14f5355e33588091aab311c4ac4d5386a61fb26a8c0a7014a04646a7c35902a93536694808b010e183430986589a97046465c4c958b5a32526a4c7771035351e39c86ac9a8b1c043ea4d438156029422987130b5212726a0c5a90fd934fe06a83029a7b146c3334d3b81aa316c2b04d39864a34de4dc88d5933e235269ac9b912e3267c4b84d33937a309c2ae4d2994f61fcc6944d318fe629ea697c11916e534b605480a70112021c5e583c507c534ae3a68a7a979702a40538bca9a53348c03480650c52192c3134d27887e146c2c0893b10ba255c3334d259286258446c4cad927a26a44c94931995a24c25cdc53f087e10342c08b9b0ab9348e04580870bba197242cc859126e344a631cc631a25348649d885d12ae19aa68fc1030b053476497810310ba24ec2c14d159a2a0c0268dc7770f85346629f855c9a2f02a4052835719a5345662e88c49a2714fc2b04ce98152029419c833f19d1344611d86ea9a1f02a40528d0d8dda0992685c63510352dd65ba89669a13146c3d34d078a361eb2682c0a9014a0d5c1324d038de21f52680c34707cd33fe20586ac99fb152441f4cfb8a8615145c648d191a226d44474cf981920c4267bc7770dc521064d1884097272e4c0424cf582061612679c36304c9315606a8c5499e308d419b4cef90c6018a676c62b0d1133ae05480a706720cf41ee83b914ad33a6131823514ad339e29f8ce581aa1582671c40d0d59306660c86ac971f10d41ff8498907f20fc5c74ce1887e160266fc40d0d5a25a42ae4983810a1e1443b8953130533764d0891a99b70fe4268843099b320244d2885d13662e1266bc38307cd320e2988c8299ab0d3c669c23504c50c861d3832099a3136426a86bc999f1e3c11c86e4999b0d3c1974ca188b63282665c4df00e218643b94cc9998e2bcc2d28aee998f16a42dd8b14998b136c2184cc38d8227ca660c1bb038e0f8a651c367194532fe2de868a997b0e8c1874cbb88a21b8a65cc5a10b2932de3288682996b114c2ca4cb384320c42658c2d907bd32be1198263056e1b92656c85312b219aa655c20b195308ac1304ca7845a0cca48ac98f122932962278596994707940aa4ca18f1a1b8a64fc7390d793276316866a99370eb40024c99843e1b9264bc4270ae532561b287ea99232014643cc03134931f62d687ec98f718d40028c7797b61602639c99f127d31a610c826098c72e6c2c04c5d936a24ea62dcb951035315e5df896291ef02141db8875130223da629c2190e3a1afa43cc43f0da100060008a0117a221e261cc34f108d2f461a087d890f30004500887913aa03e44e88c31138e27041e083bf01320d1c199823513ea30e45e84c4b84321c7461dc74b0d7d30e61e58c4a910b22144d088a289d713a42754c1f86b631824aac35b183d239e018802d18a5231e1c9830c90f300045008871867e1f62428c35b05b20f72332c955021b021442888788003199408189d501f2000419c812f021a21c242bc38706f1043619c802f005a215c47389d1106e20ac41a884713da28144fe89d90c6a0b741c3810d060a278446385b510a627744ac851b0cdd239e42b8c49075620dc415883513da28144fe8635000a26cc42e89570cde19ac28d85f513ba16d44f0485786721fb43768837106a1c5439089ed13fa27d44f886350ef22fdc643881a8003199408189d501f2000442b835310e3316c438485790ae20dc4f6485793aa215c3f1882b108e28144ec88e713a230c41d5800513662174462896318d130161d5800490af27544158353140a211c4ec88e713a2215c3f648e7805e0b741c38bc1118a2174473837917e30eac198485786a630c45e483cb18b919964f280f90cca04bc42b8bf10b5227742d289ed067200c401587e90dda313c393872113ea27f44f8851b17ee31dc23b4bf186721faa42bc8570b4a167c2d489ed13c22774018802d105620d450289fd0bea31f25f7c931135225625f0c2410619215e018802d106e20ac41a89ed140a27f442b89e10bea159c498885312b230cc3354857867200c40158bb70b2a18ac3f684350dda1cac4ee851b08e619bc42acc57122519964f280f910aa215c2d2859f0b5227b44f089dd0cca0eac5f88931126e214c42c88cd17c227541a9884718922fbc4ec4bf1806200b461d4be1980a1fa45f8835f17c130164888c7a97c30b6c4e846658b4a27b42cf89e10b522774018802d00562f8461c8567125e24c442e88531366244440f862b0cca30142374be1806200b40158c7290af21544f280f918a227445f389d505b6318c42b88cb17c131ce09d889110a624c461d4c638fce1bb42ca8435006200ac48a84730e5627725f5c3f708bd21564f280f9006200b401588550b4a167c2d489ed13c227744158835140a32444fe485598c6279407c8031005a20dc415883513da28144fe8beb13c217d42b38933126e215442c89ab119a201439d89f118e6324e39087ec98e7))) (q (ReplayFast.packedGroup 6 0x2ac29b40f1806a03c2079c03501e503d601a80f480ab011402a41e7814e079a5d7c04b175d048e0238122824b011c0924127808e049a215c039085503de01a80f6847f012411f4431807210c2216c039085910ce01c8432843b00dc10e4de1814e388a66dc4d11bc122b601c8cda907b1a3c34a86970026081c41e89a111593a8e3aa86be9d43014c0aa4e9f8a46125a74ec4fb0dc53a6e22d86ea9d331a2434181e50b913a5e0f083e69d2b142427e87c69d271f0427f87c89d23119c3d34e8f87562072746c6ff0fa93a2e19d8ba29d13342c743c4e50cdd3a161b48e83906a35c2740c245093139fe1d9881c9cfb014c0ab4e7b8eaa1b1273cc4250d8123264cf88c89cef085c35f4e758c6a3492739c41b07f939c62a38b009cdf14c43444e1b8e9e1d44038486f90de021223bc43f1c35105623a847707d61052736c5fb071e2022735c2af055a0c92734c3b51ccf18ec40f4e6581a20e3c1804e63831a0c02435c06312a621aa730c63d1cbf151c2c04e5d833e1a1272dc5e916051a0634087c89cb31f0426c87c69caf146c6ba8d0a931b26344c7895c9cab06fc1f24d2585b6040c19d83291a4a161a729cc471279384e70987a69ca317e44024e4f8d1e2c1a420c84100252196164806310ca22fa481c99d1205393615182a10649392e3bc8d0a9c932494480c9a31201391e3958e458b821fba721c1f904393906029814e9c7f1ddc71ec4350dc538ee6858d730f5138e602985c102a938de2f488049c6b040c5484e3383fe087c12e4e3197b6347a717c053093d38b664388069c5717043f64e2984461a5c3694e278a5a1a12712c72b0b521fba711c1b90322079a70dce1b0da1388639387e89ae31c843f4496d9ae225b270fc72b1a8138762a38b029c371f2c2c24e198ff62c2a70bc8390a661f1a70ac7a91c27201c708cc471311323621286bc8edb1d84646476b8ed601bc3b649079342241a707c6af0d6a1a442084e0d846a0cba705c2e3075a0de2704c23b066d381e036806b0edd38160e381cb176d380e37c87d49b8726ac4ad85fb1b862022700c3b50c8e207a6ffcd75170937f61e18bae8c3b187430d80709bf7185c30c80709bf30c44186819d01e537de1e0811506612ece5d98df580721b026f9c4d90a69337e3478cde9be31c9c605499393261f426f7c4670ccd37b610686be98ff012463f4deb806a00e42b94de98a822e82637c5a918dd379e16e82db157d37962cf85709bc71a3c5a3486f934221ba6f0c3f9096d377e59685b515e1315e3688c570d59377601a819d18e932b63e88cad0b01376e01a80390ae9218e031878510c625fe4d0897e9bab10d46ea488b810a042443a89811115376616e82fe9baf15744b486b09bab03e42c24c118dde10342368c110ab9374e3928d9c9ba3087c36a4b778d5a259e5bb896690b3035442c89ae9b9f1d2c53d4d9b8b6a366a6e6c73b081a201402e855c9267267c4994dcb933e259a449c99f112536fe6df89ba9b9320d46284dc78f9e15826bbc73b188635dc4024913933e244a6e2c59d1705370e0c3866a9b83039c18748db91fa236a6dfc9730da136f637886f914e6297c2ce8d969b77086412d4db980461164091859899c71a3c39d8ce29b6f10342b34db58cfa36ce3fc8a7a9b630d9c1ee4daf887e36b62c086d11b5725cc4a04d9d81560294507808b093a127c20c84628cfb34c433e4d2b815602a46954d999a6a206a33ec67d0ce602ac053806500d218943458d9d1b3229cc33e806500d2189433980ab014e1a2c41c8a7f1b531bec3ea493f900a24fc4d54d7f815602a439c8d7f0f85369e11786e49b4b20e453f4d978dda1be46cb4da38e721cda6d0c3ab065d367e38386e49b3319cc055867d014e01940348d310c4a1a2c6cc8d9d906e2a0a6ccc67d1a6201a403286730156029c312868b107219f4698806900ca189c53f8d990fa924fe4cf893f0b01366e38f8be29b331bb43808d9797c6297a6cac21914a52f8e05580a517c5364e4dd87ab1b23263c4c64d8f887e363628d846c9b171c246404d898e3632026c1c7190f9119f603280691b0619f4533859b1b11304e10c870b0d8124de49b8c13060119f66c1806500d219f454185b11b1334c43134d878ef210fc6c2cc771035359669283269ac70c9c5d6832490e721cc042467d94d618f433e87d897971c1435e467d9b0619f453585e31aca184c5318bcb149e16f452f83390a8e02a40538d85133e26e46b14d85926624fc2ae858108d21f525e5c33f0682295c5e58a529acb0ce46c1867d0bc63594543491b9342246c2514d8380ca01a469886249b0311ac3334d2b8eee34ac3e24d7f8f0e29ea6bec7770f8935ee272866a9ac319c44afc96112bd357621086db8d7a1b6c1fe493b8a8e347a191c32305fd217649d885d134a20226a6c387101134a666a8a769a4703e406349b398ba255a4d3c6ed0fa9214e42989a7100919ce69186731ac23534543862b0bc63592339cd610ce6295c6a68a871a5218ac2f1833906d22a0c6ae8a7f136616746a28a5e9367357453f8b69136629ca6bcc779103535766ae8d698dda1f5a6aec0ab015235a24d9cd7910ba26cc40f83ad1ab935e605580a9014a26943eb88050dda1ce43e48a7f0e022f8c52f4d77977e26920a0c087141e050406081229ac3022c0438d609aeb) (q (ReplayFast.packedGroup 6 0x1f9a7c5c9e71ece273a7c4cee91da219aa7c3c53f0b053e1629f88aa9f070b741c280d706013e060df83e29eff007c00d80489efb02bc0b24f7b8e0a1afa7bcc7f916a53dde5ab877916993dd63c386e29ee72ccc3bc8b369ee30ffc2b14f6f8bee17cc5c8455986061f2c2ac86b09edb1de45c24c07980e0c0a60bc0d5182e33927b5c5430a8a20fa7b4c5f30a293d9e2d68ee09ecb1fcc51e4f639a7a2a7a7b0c5410bca2e827afc11902a13d7631580f9176d3d6e2a788449eb329d451c8b929eaf16847aac1190b253d4e2a689469ea316842b74f4f8bce145628a86669e9b07fc35f4f4b9b8a2f945ff8509039219627a4ccd10a693d1e1a88f4582320cc27a1c90711fd3d062a7854d02be2dea79fc35315813cf65a7851b15f13b9e29f89b9137a24cc6398ee711553cee5f7855c9e73257c3334f3795de3cd63bc86691a793cce2b183031e630ffc0ff86c09e5f26cc69e4f2d97b6206a795cd8715e53ca606a85e50ac13c9e6c38afe9e4b0dac3f84f23875a0c9a790c9b710353c7e283845c9e3b347c5684f1b8fe62be278cc7f3169d3c5e3f98b469e2b1c1c3714f138e321afa788c0eb0aed3c3e21083fc9e1b13ec29a4f0b968a3c263f98b3e9e0f0ec41d78b929e0b1fcc5a84f0396421fcc58d4f01825619aa77fc70d0fd13bf61718ed69df716e477cc3590fd53bde55e8ef58fe62ada779c16117193bc6420888702113bbe2dc8ee09ddb146c23a4eeb8fe62b3a774c0a3013e19ba535ca6b003e006c00e894c9dcf257c2c084e70ccd3b962098edb8026241248dc91b11fd139e1fa84e70ac21574067846709863b6a771c2dd128d3b861b587ea9dbf2c4476ec7f316153b6e20988ff120e20fc34b84469db328cc76bc947136d3b5659d8ed38fe62cd2442c1a702ba05840ea888502113b3634986910d1e010c2ae8d13081a033c7664ed183aa3b3e42788a49d9b111c009890c9d972cbc764c7f316513b1e2f98ec5881e1572761c4a3108a247a760c8a303a9247648e84a29d7f151c2c14ebd9d762c8c31e8b149d7718c431a8b129d730b8c1924eb7967217a45964eb589fa141424e4eb38a32144c5c94eb1891212343e14eaf81de0e841874ead8206161a755c08b010e1962721c1bf03cd37d615e82c103f9310e11c86ea94971c3c3714a478096011c2ca4a43951a28cc5454a3b94762b9251fcb350bd22ca251dca33159d289e5138b4e946f00dc6fa4a33875a207a517c0930cb528ae01b80350621289e39d8b3e94472a540818ac6943f15cc0cf856e9437047c1984a179a9a201439d8ab2942701b40bb4a0f80960124375457d8afa0ca2506c42d0add281e2da89ff8e261fb24f5c421139712cc1fe49c18b6a26d638f87ec935319b44c687ac93471bbc621402793fe009a4d0c9e71345267e4f189a0933b275c4cf499b940e26724ccc9ef1335265e5018998932b27ec4cb499393be26524c8c9d31325263e4e78990930327dc4c7496193e626024a9c9db12c125364f589529293272c4a648fb93922522022c033008900ee4e1803a805300a447d4099806e390a02ac03300a9013e04e804e80a30274028404f807a013a028c03d00a1007e00f8098803b007404c401b80360262013ca43004d268e51580269343289c013499f9436009a4ceca4b004d266e51980269333291c0134997947e009a4caca23004d264e50b80269323284c013498f9476009a4c0ca37004d258650f802692a728bc013494d941e009a4a4ca0d004d023e0478026811b0234013404b8096009a024c049004d01160228026807700ec01348fb9382009a048c091004d011e023802680c723ec031401391f6004a042c953010921364a9884c911b254c4464869930221a2427c981109d21264c08848908b267442248e1933a2382457c99d115d22264ce8888910326744404861933a218248ec9a3123922e64d188b890ff268c43f487b934221ea47ac9a111e922de4d088b69157267c455486d933e21b24a3c9a9132521d64d48874928726a44a448e9935223a2454c9b5115123f64da894691df23f4477489991fa226205fc961017d24b64b0894c925725844a141f5931e07d23e8c99b0fa124a64cc87d0915726543e848a993221f42453c9970fa11546495855090f724a42a84877925a15420fac8ab03e921d645381f490db22a40fa40bf90f602fa042c877010921a643a808480c721b4031486790ce018a427c86900c5004e4278012909b213400948499092004a422c845002535de3778d7698af1a3c62b4cdf8de6337a5d6c03f17592df60208b7c99c71bdc6714db9803e36e241ec02f107934b61d18d2c9ba716d46e94e4786da391a6fec04b1bf93aa63908c4c9c730db471c4df786a237da753c33d0fb1042e01f810a8597028416541d5813e075206dc02d01b50b2605082c8840b00bc1024207805e081a084c03f021108a60208228844f0104113444580861112223c043088d104e0188412882300c4208451d81461472027c02b009d148605185208a3f028c28f40518056014206cc02d01b13a9638f8d409c870a3c7214e2386be231a6f9c0ab1be535462d68d5097d7012c5f54d178e2a345a662c039198914ee055853a88c7012c231445d80961172230c04b08c1117e025845e885f00e4217453d815614f229ac0ab0a6914e605585388a6f) (ReplayFast.packedGroup 6 0xc440ce807092db29bc00e801b1331242634982df115514761008b8a898b017c40e821f1b410c761c68747100d0bce34982df128d0a0e39d868f0dde1de4748881d12da0a0c3688c571aee25bc4b8803109922594623898b1776201c82f87a9031e0a1c43242838ef23a4440e896d0756206c377868f0e76010c14184f3098a262c4c48dcb12e2311c5dd86ad17ee017c402880707d6087c264818f050e147418e8909088a15ec179431d8992087c0f483ab12022104208854505e71f544558a81063a0bcc52a8a510cc30d34197451d808642ca262c7791d22206c2798283008620744b681b70dde1a3c39d905f0f4e21bc0868923121a42ec3568ba5135a201426286610a3942ee27983eb0986111431a851c9d231de4377868f0e7626e44db89bb1b9625c46238d9117761ab45fb805f100a201c82f87a9050e1324150818f10c90a0e3bc86ef0d1e1cec141881b137226ec6e58d911d221ab2141c43f086a1de4377862b0506417c532898b1b96338c53087d51502421e2cf8590850718ac21f87790dde1cec85d87a70506143428d8bf713da27945d289ad0faa201450085e30b4a421a85dc0430ef21bbc347873b131626244c38dcb188e300c5dd86ad17ee2014403881d050e102c0c7896d21672e44859428380861de4377868f0e761e9c3d4851708ce1ab44b18ba5180626b440e8805100e25b4859818f05062e424b6c7790dde1cec15582a300be25b43d450b9870e17b485bc301182a158285ac1c1024542ce27990b1836e2de2857c32705560ca221bc549086e1612856c23506ae0982855c0cb05c20c027e5c8351f9531662b8857303423162854c723214f014c24d50a5803a007c02350a383ca055a850c6411911427e3c386e4996f14ac65b509d8ff2336c2f0509b8b2a14145f550998a0e2faa84bc5b117cd42562148bcaa12718f458b50918a621a32847c5410bad423606080f09b0b1df421d8d84a11707b4103508981aa04da843c8370d05421641b8eeea1071a544555081906e2f9a83fcfb7165941f639d87a692f721ac4bd4f5f83ca3d7a83dc5e31a9941e64d288fd0ba941de47789b0a0eb1fe45964f5f86a23d7a839c56320e3309c494506f83ca1a1a836cde50ae61844835c47d07ee10b2834d06916f1199630285708c93199432450699f4222a2833c6870d1a13f429b506597e62b52831c81b0ef22d1a7c6c8370b763e32830cba5114d417e05180a10f55416e1d787678efe2072146c7670519402e444900a8ce7416c05380ab0ce61a3282ec1e50b4e34ba05fc54105ba033c0b080bea0b7029c055868aa0b3010c01f8584a0af1fd4516505580c6249a7d8c2dd070a3ec2829c5a71ea941462d786051f792e0e2d18b82a09f41248268cef0bf21d04402504d8bf60e2c4044ffb8a3634f428a866f0bf63fea825c95b1b86145467750498712411e3a18806825731cc4998f870256344a822c81b208726e44de8f01926631cc4af8d131e023e1a820cd55100940fe1c48806a07b3f645574985930a1e1281dc6e3156940e61fc84d1085940de6aa866ca06b355433850339f9e3532818c86110cd40be28c84cb0f4d40b62a0855ca0571fd475e5029886e4062813c0c90ae940962d0857083e707cc13450238b8226d2810c7410f4d407e7d98ebc912b22546a6501d95a22a7c7d78b1ca03722541804dbf8f0210f46df8c88a03315242c050178ff22a7280ac7f91635404e7ab8a64a02334f46aa8d4ca01f35346aa8666a01b1fe453c4eb381463aca4bdc97b0e91402e21a80b8a0131fe459f50078ff22d1a802c7f9169d27fe1b589fea00714fc2c049ff8b8227fa6a7c1190b5a353a1fac3f5088d40062d48b829fff23f44ab4ffd8d1e22aa7fdc1d117253fe62da8fbc9fef1d2c35e4ff58bee035c6894fed8bd63fb2767c66b0cce069c0ea85191d9d3fce28286589fe3146c69e81890cdd3fbe1d68ba29fdb05742eb48a583aa21a44524237846e0cba7f5c193018603c27f4cf79165d3f9e3fa8ec89ddb010c01e8eed14413f964178ad09cc70b741c28e629fc70e24403827f06ed3f861d883af16f13c8e1718f229fbf207c1d783b1101220143338f930712131c5c94fdd899e14d27edca530036007c00e89909fb31fe455b4ec1988e353272dc5f51cb5061643781851d813f5e2f486311a9a3f56643881e897b128c49080631412004a0d6c4bd0ccd02d60d680b502c9253e15382688c031804427894e9fa700744cb4fc795a63f1c5504fd18fb229127e7c9af12be19aa28ac5f90a2904260f5827b04d102e62c38581017204227e6cb75100d3f2e38c8bf29f93143c3374fc78c5618d47ab8b1e9f8b167c2dc8a929f871fe45854fc1884e1b127dfc11902a53ef6213856e9f77152c05a85829f7310842b74fb78ff22d422a8c00d002215427dac1a90cd53ece3fc8b349f63035c1824faf8b5a3d525cbc545172d3eb64b988a69f5719142c147ef8e4a1fba27ac64509e93ea63228c7719113e4e31c8f929f4f2ae43bc8ab49f4b10342394fa38e1e2ffa7d0c6930d2221027cfc6351f0d3e767b78ce51f37150c2a288409f3338c400241fb83f609ba619c0f9186532d62d58cb49f2f10342b143f187e2251a7cac86f16f233bc7b7840f0acd3e4e27586669aa3295c5278d5114cd3e46233866e9f1f103435a4f8d8e3e)))) (q (q (ReplayFast.packedGroup 6 0x199a28ec40f080e14720d5c7870dcd04d60808583035604d2676c58319da04d24cac34f1329338e10082df060532661a783349457040c09a4a03906e425a4fbc7271789225644a8bc093e71ec434449ef8f0e278e388884293bf1ddc64c49c98b761f9a4e1c43f0c7f151c31685808073151c31e8ce0806b040431f8f86802b00541a789c28067190c40f4019871e034418340178c8a322200ac0350066006400b80151f1600e44f98019002e005488a9047219d1f761418026806b00cc00c8017002a266c01a911b1f1500d601a87dd0e56280a3eec6ed00661f72159c2b307c900d60198019002e00544fb86ed006a1f744cb4995877238324b5c5471bd500d64fb89df0032005c00a89c912d600d44cf49918782049201ac019002e005488a9047130200d4013496b8dda00e44f989ef002e005400c9115208e2604013851b19c600e44f9840d002e005400c8a2b132225ac613891708da10fc4d08995131e03542b385e50bea439c4a649c9807227cc00b8015003228ac4c889df1386272441b898f212e278c20680d5222625ac61385670ac6178c2a0853f129a268432585a50b221a0c88a84fb08bd444e00c8015002e270c41b909713c600e44f98727004e4454671898093ef444c5018019002e005488a90471302009c4fb87e8a227277c019803913e61bfc3ee50e181f23e7a7dfc21f04c137ae31e858297e314ac3df49e7839e39024e7c0f917e1131631e881e806f151c31685828067006400b80150066279c4c040338672006400b8015098a267c4e78997138600cc01b911293cf006400b8015098a267c4e789970072340c4f949cf8672270c00c8017002a44548238981004e27dc84b8035807227cc37789cf13ce1a3c00b8015003227bc6f585b513be10fc7df899b006a25342a3862d0ef236b27dfc039050627ca4fbc03913e6006400b801510560a0c4cd49959f7e270a262c017002a006419c8995135627dc50189c3134a300c4b88039098a27ca4cac339007227cc4e18019002e00544fb8a03132a25bc4db84c5a22a411c4c080270ef213127dfc5ad1f7d276e2fa8d18932b438400b801500320ce44fb8a03145626444e183b913b644644cd8d4d0bda26543fc894ca2330ce441591190fd143864e189f714060ce401c89f30032005c00a8e0d2232260487080270506266c88dc82b0fd1438619c90e0a23300e44f98019002a005c88a898112ca1c9c395802713be338e6719117a1ee266a88ac9c3006600dc856c715215927de19c803913e6270c01980371a0627dc889c235134e0982888c53f0b09443e0d481ab103d330e1a88c798232211a51bc1190b4e31e201cc03914061c8451b40398032005c00a8039004e330c3ea510d83be1a12885c34906212e362008b8ca213040c7c34ced839e33b2883c5ed101144162a085ed0ac1440e28d87aaa20317d46a650ff8b4215ca87ec8af040d43ee27986d0a1f322cc11450f78fe62652879c64508761602878c7150fd9192640f84f70c91439e3fa899aa1c718b468f493781aa24dc6734d1d8a82339c31e8d1c91a304dc4688328939316fc4e447ef906a1fba869d01b100d411e39390e09387411c4e150d1876a0c9c0da881ea147132440250478032005c00a87fb132932c61c6904681ff0ed407f83268073438c01c80370e3a1b124fdc9290fa2309c425856306061aa43ed4035807200d487349d788a212624e9c82f1961273e2cf8dea9387005c00a80191386266c3f989fa93930dac4e749c393b6270c4eb89c921e2274a830c5fd1009376e1ad83109393006400b80151392376c7c5c7d9132d376e4e48387075a0b8c00c8017002a376c2d285b10b7e279c4f1898f020603548304ddb906e0da43f887270032005c00a90d3004d273e01a80332145272601a803306720cec19e89cf140616fc85149c393b6275c1d682e31392270c00c8017002a27bc87889911fae0e1c6ed8d4d19b226ac4d288c911aa300c5f68e69000a13dc1bc837713420aa45bc81d721e6280c1b490f70676273c7c585ad106a1fb464990d1004d43de180832702fe02d2879d0f30fb143c601a8019002e005401b90f10622265c87ac3390fb135960818d651a3d42e62a090b89f6b18dc7da4107820e160a478c84f11e20e42661c6ed007200dc37d8cc2a173035485c50f1806a00dc87850f386720cf451589d2a1e30d7c1884e678762399a726ce4d0f55063e0c7818b1a2543be3be8639103536163228d84a1db08cc16682c4a1d718b469e50e984620efc19a4ddb8032005c00a85e30bea376c4cf50e78c1a15d234fcc470d3e20122adc55b060543963c38fa28d3f303c4a3869f0ab9438e3a589faa1c300cc01b90df85b2099286ec5a521b720dc62850d98d221a4c41f50d7926e159a70ac7791c293efe01a80331f7d433e8678026a1ab1a243ef8684a1a71c84868c71513e6433e14189809a2b14fc06a8d151a3d349e29f8d26a083410469e50cd8e76009a865c40f080e2e32864c8a913492e7629f8b9ca18f073c33550c58b3615c23abc7570eaa01c2861c365218303b418750bf80da01ac3b94dab9b561b5285ec44108862dea85dc5411e5142ce1fb84628c6718cc7565061864e2e665cc88d2a0bf086435f4e919b9623243578da18f9a0bfa6bbc40d0a822fde83086ac971708643ab8755061a) (q (ReplayFast.packedGroup 6 0xb6c74551a59a861a640c28a631ba636d40328069141a15c47778c5101e128360118a0ca2c336d403280691bca167c8978f6718a210b489fc02301e1374e4158835227d350e0c28a631b6a16d46a18a771ba629fc1418a8710562f9c8b08c3d1bca44bc3f5814108fa2f328d1cd351045374e41a8c6f1ba5350e0c28a631a570da450341858ce629bc505809b1a5629dc8d18a87228217d440289ab134a26bc6e589331806257c8d28a5f1a86299c31a80051a16344c3358f931f6a0abc0958184a34b02a4052840d0aba1f2c35986ad03fe1bb41b48264a34734ac53b91a19056313a695cd2b1a622a1a695cd2b0ce629bc14185f514fe20d41b480a9014e0f941f383ab0706467e6b6881c9a571a3c3398a6f015602a43bb87791a5629fc54388350f8a1f1c39c86ed0e4a459452f519d8bea201249fc6350a7e17d449f519b8e4e1fb27e4c6391f91460e376884296db1bb434c806723062db454183571a0a46366d2821c96db1bb437886ff14ee2db452f51838dda02a4052918315061bc453b834919a5460e376834d0fda16a452f86f31a2e29da8bac68f0da545862da872b1b39450639d8a7f0e1a35fa82ec73f19dd36ce08189b918e63e1a695c77914fe209c6954da58152029413281f704c535be132826303ee08725b4c3fb08bd19ce8b08a63014e46340558db314be16bc342867316d22a0c04580871a622a1c6cd8a73106629fc1418a771a86460a5b4c0a7231a02ac8b08a631b66297c2d786850ce60294043808b22ea19747de8a7316d235bc52b914120ba29dc527871719d12da63398b691b494666394849c96d345845318db314be16bc8c68fbd16d229ca5d3c739174d465e3fe8a6a9b6719cc41b8a831072351453f46739b66458453186730b3602ac053918d0d12021c045865ca31b458453186050cf945868c691610156029c0448087011614fc2a08a671b6a29ac2d3864b0d0946368b0918d0b7e16f4541919114bd465640f91938366160a8c8c0a9014a0224043808b0faa1f6437686f90dfe0ce453b8a73231f33541328a5704320cf47ed485390a624f28c6d1611a622a1c05580a7014a0224043808b0ce620dc41c8a8314fe36d434291750c5629ac2f68c1d0ac203241b38156983b24bc4998c031356206c60e87d4a31717fc40451898bfa10242ae5187814e0294032815702aa030407a4dcf9b9e29ca8c2c7070fd145de34f8412a2c345848bb80ab014e36d434485790116021c8c1cdb30cb9460607c8c489cff1dfc73f517f869e3832694c0a9014a1bb437a8d2889eb317460184f4a2f31e0c40e5177949e02a4052883710722a0c53f8da922ee29ca8b0ca6722f22a0c41b9160a2fb26e44db8933188e453c2ae4c9f87fe327a8bdc05d220945e6527917914e61f643ea8d030dda33a453b5179949e02a405291778fb20ce41a08a531a1b1f5410c8d0c96d71c2c5b551758156029c342864b0476299a6fcc311018237e28b9c1d10cd5092e19b824b066145c605480a7014a022419c814f0222295c11f833d1b76294a82ad0550a3d2496492851ea2df04c43354b778e762dda8b6c5ed100945ae4b989bb1a1545a629f8daea2cf1bdc68451658bea458e2068b76a2c31694339515f91a62e8a6afc2db05ba357c52b515d8a8e3b5c262515b8152029411a835504c52f8e3848be2a2b30ecc3bf8822a2af300c632515588ba1b8a8a9c3ff0d79452610f86e88477452453b85790152029c0528087134e08ea8a8c15702aa0304093514f87fe327c402423b8fb20ce4674823b04c6293c0118235024e05528a6cdb314d5452e3f98a86847702a405380a5010e0ce46748a4f02aa055c0608127129208ec13151498af21f5436380ab014a022c37686f92166297a8a3c6d7055620728a2c1b310e5450e0768570a1671274859849ea28320c441c913f950e0a0c53f513d868e0c3a89dc2d90f8144863859120a2731c9c5f9457d8f9e15f289bc02301e50e761cd839d00e11d9e188830d0d7e1b040ce84dd053601c2151c2a30ecd44d638a8c08a26720144048741071633ba898c2c3078a02543cc512f8b3e15ba7adc4df034201c20dcc54d1eb506462f087fd037206440bb512d92861754847881f09e206bc057817f055e21a44398b79114221147d0816305ce251a895cdcb1192368435851298a6616bc34151278e2233fe11986e491eb1d1467f450f870e0e341db88f519dd061e28a86670cd6143c0c38b92a24b295c00e801b003e2672891c82f05b21f22890c7110ee9447e29988390d194476018802f0d69263e527801d003e006c4c750a58a3217cc6f54c19881a306280cc0a9014a097c3f2825a87d70fac80c4015802a4292146c01505191d5e00a8756971700545c54c59802a31627bfc0151efd023e00a808e811b00540464047802a011a048c0150121012600a8048948f0054523404b802a012a507c015141d187600a861c8edb00543b64dfb802a37ea70dc0151c3537e600a8df8999700546654c75802a31d2190c01506412ed600a8bb480e300540384b87802a2e1a88cc63d1035445626884b4a22706540bb50e78df608644b05097851e09ba823c015208d0f361d183cd212d433e3fb83c4a163066c0f35097832e0c3a6ddc35b1b7513a627490b0a08f1ddc3bc8a0f13013e2e1b1830e845307bc1144deb8c6a) (ReplayFast.packedGroup 6 0x373a6a8c18514e6269c3908a829a2f026c5434d0d804605da682c5ab093d203e8be8d0a828326ac78089ae814f1c645ec409b814e35ac33e809a814f026c19c818514e602a4052867d1a1a2a0a04dc09b0282298c3398a6f0bea20144d7895f135624cc4078339011602240438fdb0282298c3398a6f0bea029c52b833b149e461c2e085ad14be299c68c86351bde24fa053c3390116022404380a71fb533ae8708846814f06145398fcb14fe0c5c4d28c0313562324499867314de17d405480a70e42345c6828a7703fe1de440e8d0b075635441ee80d519ca0e0c3e78304901f0ce40458089010e3f6c0a08a630ce629bc2fa80ab014e02945418341149e461c6ca880f135624cc639919114be16ac533853f1a26346406483ff029e375424c480f8ce629bc0a08a630bea35344078a5b070633aa6cac9a71505139e0c28a73015202943858cd48137026c49984e68137026c273c9ab0282298c339919d14dd026e6ca8a5b011602240438fdb18e6365c0a08a630ce629bc2fa8a671a3214fc0c28a0b138e1ff475d8805127e0fac4d289af013622a44af84e71bd5365e6ca8a5b011602240438fdb0282298c6cb80d5220a465a6cbc7d91506050452785ad06d6461a6cac7d91506022c04480871fb60504531867314de17d405380a5070e0b7440689ab1266232418080c901aa293c6ca853f14ce16b41b681569b2b2f040ff867314de17d40c28a730aba0ffc39086c099e70e1c869446181aa0cec18041418ce629bc0c28a7308c22a0c6cd8a5f01160224043867d1fb61c846da814114ee365c6f28a67087e15d4210863506d236944a48d9501f2161c679893c9b2f11845418d97030a29cc6cec7212349365e2308a830cfa019407880c106d23656010867314de022c044808708c22a0c33e8fdb030a29cc39081410152029464982630b3e08fc5338331075600144db8cf3988e20148c1916514b519f60c28a730e4202a40528cf288c30224043808b0cfa3f6c2308bd1149d294e31c8c8888c30614539846114a608344a4814101c245c43ec4a5386ce02a405289a704c927ae0768361062119f60c28a730cfa050453b8d970fa919f60c28a73043219f42b590f5062119f60c28a730432269c3604461828229dc2308dbd0fa911860c28a7308421f4c33984610ade15d433e821901da1b0439185ca8cfb0614539842108c215d42b78023028229dc03280f10b6e380c52f4461830a29cc210814108c21c8c3608d9d0b6e293c5e88d9488c319f40a0818514e6022c23089eb14f505060c28a730e1602a4052814114b6456c5418d1714ae458451989b7188e460c5298cf3843233ca8c1c387100d456e0c28a730e1602a40528089010e022c3ec8339231d2f8e10c823b86b60c320a0c67317c60614539870b0152029404480870116460c0a08a6723562a0c11d85cb22b6295c1b3826504323a9c7ed51ab830a29cc0458db5235615d4210894908ba2ec28d5c18514e601948d585b90ad6304c07851ab830a29cc3858065184a3024755c36d01e105065f18a5f030a29cc38586731b6a1ff475591911506345c0a051838ce62f8c52f91831b6a1ff475591a72353464454151a79bca03045db5183804619cc5378be3030a29cc3858089010e022c533845d0c6a45943fe8a6b0a8e460c5418d171e2a295c3bb881b137231cc68f8a4f234b16e48c6c36d0fd9460e3398a6f14ce18d452f8805135626bc639895f0faa36042c051658ce629bc0448087011617a48cb4be3830a29cc04480870116366c5f18427150616dc6098a4f17a23f6a8b0cdb50ce629bc315863514ce05066f2859f0fda05045db457d8afa347a8a6c8351e4945163479164a28314fc6e650419356201a6e9c5b70ae13746116832e9aff008407a4d5f86c216dc0768e7c8c67110c3194d598e7620126a1c2db065134c620685f516ed343e34981e90d5d33a60648383061d2db63c1881d055645d204dc67314de18d462e8c031416026c4e387cf05c20b7c002881b09ea160c42282af228906160458089010e2db47ed818515062f4452787d516da1a6403386ed06ce46346874b6d830a2a0c05380a516da298c8c887d50fb2340c52f86ed067229dc6748a4f01da16dc0ab4b6d9a622a1c0c28a830ce629bc2fa8da914fe2db44db8c470faa340c40286ed1afe29da5b6cd590ce629bc0c28a831a86295c6af87771a16299c5b687d49abf061454187d51a06460c53b4d438ce629bc0c28a8314b636a453f8b8519361ddc53391911a06297c7d18a769a5b0d748604a0d8fee204469641859a8606145318db50d3201940348d5f1ba228342b88dd301e240661b590f09ba7357c89a8dd1830a298c2cf8a670ce629bc31a8d5f1a86297c0448087011637444158835150e29fc8a090410bd245326e8cc4f1abf350c52f818514c636d434c80a9014e019c032806914ee1a3c3798dd3234a29ec6af8021004610b42ba80e7043a1fec3f9901907520d4c1f34d5f94ee45845338a5f087e16e404381251abe19cc53780a9014e0224043835f07ca0f9c1d58393000a0f144dc8bc912e237426afc5b922c2021c0928a7714ce19cc537863514be10fc045865b1b6a02a4053808900ce01940348fdb01e215d4216802507f2087480c8353108e0f940bb8d5f0bc232b42a38a6aa033022411f90189d17))) (q (ReplayFast.packedGroup 6 0x1945d7407180ca01c25c3c065170d476614588f0a3af150c2a28b7ca3ab1c3c3c684510dcd474e032808b0036007c00e804b0dcd474634786f10d59473e032860f0c1601c28e6c1992181056e433815b10e5472e14b821c9fa7019400f8fd29a2314142848d10a393019430e8770a38f019410c8766a38b20cc637439d80ca0e728e1c29b05320c524f9c5910b3216ac09147af8f5e27ca5b4c06506661ba45b486e49c2338443d351c18182048a8dfc023004210c4037821ca37b15c42ba85af085946ee03286110c2a01c269acd3522e9468e3bc91a300bd254e032801d0036007c4a951b985162e428dbc065084e3ef435e86c1143e137c14c8070a3230da48788ab523362ae43f58c9310564642725c9731376392a8dac6351b0d466e1b4919aa36714041fd84b497ab1c5c5ea51b1823e0cda6fac20d1be946be049809708ba008c0924dcf8382373a8d6c6870f761a128d5c7050dc946a63788ab4a34f113c2c8437386e6175a8cbc72914fd464655982831579463e19f8aa4a30f20e489d517183ca1a2a8b2c8b719dd458e39487c8a2c30b5c1f3515b83961a2208ec11d0119454e39c850d0f7d41562fa8635173614fc4dc89b7137a24cc6398c4712be34646898581100a20246f5840f0316110c3a39054a2970db473e4fdd89f23f728a2c9b71709449e1d682e3065543d6087808ca1d30a0c55c467980ca19e40f18e1b0f8943861188ccca17b04ac33550b9845e098285ac11d02e2031a84bc5a50b2142561d689471eff26dc4124f598a0a026a4c1cc0311fa207c40d85d5055e13c44c14ecf8b763b361b487ee9d772a9c1718aa49d5718b43334e8f8a7e396e86488049bab2b9c39d8ae09b9f03140bb4d8d8dfa10346c64db58de61bbc57d401580ca006c00a4da59cb62c142f68b229b37044c07a81569b2b135c3144d6b89f2133c29c4d31822e164a694c231065d345629f8cad0fa2110c22088db1ac533b616d853f0206035419d8ba311a623646078897125615842f18cec97332e645d14ceb80ca007400f801b133532ee2318c7f8936127426a843096d3071c5d74a8787fe126a541c05304c929fe029826294ef0b040454a738242164a045c065011529be72d880494c714fc7664a4f8de6298a3cbc6f322891e5616d8a4e8c471e5404b87968c3f187c036862294cf3ba4767450f871e143a531c68f22c5297e37e8d308a3b00bc28e4a5b808642f252bc2dd2171293e19d8d14914b027c4524a0f93ea3d624e3c75f212926063c7912689d3028c2744949869e43a20f9c27f03e507ee15c81fa901f14045b441f983f2425a339c0c52169139e24d84fb093d0616032801d0036007c4c040ab9976019400d801f003a283a052c2351695026e0328c7e811700747bf408996223e7c5904087913224e2033c359204501960458089010e019c7ed806514be0614539809b15061c7c05280ab149e0cec52b8bf309ce20ac54344e781362a0c0458089010e019c7ed80a50156293c19d8a57030a29cc0328a5f06723a945338d9b14c61c7c3398a6f0bea2524497893318ba26ac6a68ceb14b502ae0528339030a29cc0328a5f0136408c54140a5830a29cc0328a5f01362a0c6cd8a630e3e19cc53783691d4a299c29f80a51f962fcc2738a7f105629dc5438779015317d440740a5830a29cc0328a5f01362a0c6cd8a6306d23a94533853f01521c7c052826503fe022c044808700ce3f6c3398a6f14ae02ac16d8c4f1056408c5438a4f0bea305a04dc06514be061453987230136298c6e78d9481370614539806514be1c8c0458089010e019c7ed809b150e35ac53f87d9067a271a505cc031a15271e52b8d290fa902ae0c28a7300ca297c39180a9014a02241318da5047d026e04d87390ce629bc2fa8553030a29cc0328a5f0e46022c044808700ce3f6c50580ab015202944e387d906720cf41a0826314ae293c11a918714ee16ac5b18a6714fe14fc3e187771a1618d44dc8ee712660bc42b04d9580ca297c0c28c8114e535ae05580a91ad620bc3e44d83884e15d268bc4350dc619f63bb8d0a80cf19f46ca8066941b3a3c1974067830a29cc033905e80d30eb475c406780ce01a46b58d17141a1dc26a8c0c9061d252604d873900ca297c0c28a730d7a25242138a6294f71ce439186bc92930614539867314de026c2fa873922a634623cdc0c90acd01966e791a9030a29cc05580a900ca1c6441a87c880cb29ec045808900ca29dc53f87790ce629bc28d80870ff21fcc5358a8709cb18c440d89bd12be434a032cd5100d211943cd842b030a29cc8d4808900ce022c38386bf00ca00843fd84e504de1fe43bb84b50e6d1396272914a80cb061453987071b6a01944a482131d76167c6f28eab0fd913963398a6f14fe146c6a8806908ca1e6c21591a91b6a0224043808b0ff229ac32c85e9234e299c68584e51bd51e6e6e7867314de06145398d510842298c8d483ff0112021c045879b106a20ac53f8a870a3617d453d87f914d6150479d90d28f3746a46a880890116360c53d8dd5189e1e6a6eac3f9004a02240338dd50e6d360e0c28a73015602a46c150d38c6217a43334f01981e346275dc08b004a07dc22e86e89aa335440c28a731b9e1af26eac7fb04dd373e53d8d17830a29cc39c87531a2d36f631a8d978b0e2f6c0024d6b830a) (q (ReplayFast.packedGroup 6 0x25c04982c3057e0ad466d85e11a2215c4246848b077e05dc2d8859b0e5a4b0c375417799b617846888571091a0ffc37692c11bca16e43ef87e51bc20f9c0ca8177004610b422e926b0dd60c440ff91f3253e26e2960c48d02b20ffc376872d10761bac1fb842d08ba16846f08f79144e4a6c93583e706722b943ec92c115754a6e1ad830f06220e0c0ff8a27252e26ac6e586b525354b0e1fb845ca55337942dc87e506664a160628124891708240498d110ae20ad416180970dda122c2d8927c89171bb424587c50fbe49f2509c361061d122e24584d50a6908263fe82088c47006c01345df8fae2d42104c7f5250a124410488ad2552070c2ef86b91426142c39487170c45284e00f801b142610c2954c8ad07560ffc37692bd25524a1445685e103964af431583ab07fe1bb4217801f0c9a1c9c38a92a69a23030c688485790ae23bc3e852c19bce48e2942d2bd213a4a12953cde3103e26e44db8dcb188e2d4c51392a6a50b1cac9425297944e201a942c6ed07fe1fd410482bf05861bac6f18093115a0eac35c92850bc1427639392bc98870a0c5aa46b9885e10cc0118a128923122c26a8432841311f41fb842e828f1ff40a38273003a0aec04d82090d7207f2139c1cb03864272104c7f90922024c15f82bb041212340fe8021028e336c1398c4307fe4a5a139c2730bc10826621814719b6024c012802107fe10b403681770bc24a5c1044c4385864b0423e8c42a583051c66d8093004a00841ff842d00da08240bb85e10c561fd40ff83ab0dda1c44105881f137226dc6e58c4716a64afe51386b5100e2b841c38ab289231ff424852ab944e2d4a93fc283169d12460a384910d7208243fc8cdaa3e7207c40e92890ef24a2a248c14723e611f401283ff086222b4248806d041200840bb85e10ff218ac00e82c303fe1bb46218de3257a1c945a78b3f0d6249fc4b152a390721f1294bc1ff07561bb431592a2a3e70094217842b0d721344104c2090923072c0e185e08413007404d82bb03f9051e3fe92ab028e1234248847d08461fe404a809704120f12139cd110ae1082604b80950ae209cc32a820884e715c42c88209804208b41a7833304e608248f981249a23064c0bb41478ffa4aac68886b90ff2025404b83c5045a4a5c1a7833300aa04fc0a38570a52f08b41a7827383fa09cc12d4d11812a1ff404b83c5004a00841ff86ed085a01b426881770bc21fe43fa862b1a224af43939296a57b1bb493e52bb85ba215a95cc68307a21a1295bc53f163e2b147538aaca56b2c3429f8b1ca5574aac959c72125494ac68fa92af868e0c32956cadb0a7e2b62955c7fd012a009401083ab07fe1bb421888ad085e01b40bb92a525531c9438987f90fea17846f192858c562d4c5139284a54f1ab44029279a4f22c1a952c6ed0ff249f2951d2a1253f378c6e5929ea54326e440f529f8d622cfa94ec5f50ab94a6e3ea8b42a5331bb494bd29316a54a561b191e2a527378c5139063969e4a0c831529186c60c32947cb210c6a2cea946d28b050649ee93d8b16a5172ccc31a8b18a5132c7431a8b36a50f2d2421f8afa9bc7378c59f5285903e4a0e4dc92759b9649d2940cb1f0c6a2ce293fcc0320c549f63ea8b50a4f718d459852798bea2cc293bc30d06260d8407952758d5a2cfa939c4d508551f763ee8960a4e307040628126a4df2d342f68b26a4db10fc29f846d122e24a2935c06d00de0ea28b8c83922e149a610c835b0629424641c9090a4cf135426d868ca4cb0b34931c3bf07c9498616c871104c515f649e88d30af9497e68c855d0a822c4a92ec4170932496e26783fca4b3082c85c525789b647d265fc533197d495638e91c6a4a716bc91d525185d222a2927c22f2451493638586e2a497035455252498e1608345d9524787fe304a922c2191765327e6c889150f4e327c2365243842a0c52920c5a1228543fe07690fea47f1c2c3724ef382ba3bca91ec8ad093148ee38491b6a4730e1c8c1907706f148de2d38592a46b16748db52338b3a469a078c573143e03c2918c2cd04b548be11a8bd4a45b045419a522b88b2012a914c70b0dd1489e1a78c3ea44b08d41a792238e2248865b4917ea43f0ad43e2521d832e079a90dc11f0b3109ce1698272a4330f0404d8347077e005419952178f261e4400a52158f1a1e3c00a5213915e219a908c3491c19483e22c845b241b006c025520b803e006c00e89a0a413067c079520780e210a42b7520580da065c29b8684a407311c71b520189f611728ffc5b3237615c28fec2cf0f8547ee1b381e502a119a6334866ca3f314fc65651f78e22448a2edc5ed0bb547d61d0839f00e147ce07580709ac7235445586951ac547c641a8c6ea3df1cac2da8d52a3db08b40244f3b8bca103479d8eaa847b08f419751eb96322c5c1418f02a3d31c4c88d51e7841a1b028f2c6151c35478e105830c9e3f1b9478f86e8a3c309b400e51df872e0e5403851dd8e1202aa8edc3b9065d36be31e8dae9eb72ce42f28b2c80cb01947ad476780ca1d9a146c06505191d5e0328756971701945c54c5980ca316200ec0650039006e032801a803f019400f461d80ca18723b6c0650ed937f60328dfc9bf701946fd4e1b80ca386a6eec0651bb9332e0328cca98eb019463a432180ca0c825dac065176901560328054975f) (ReplayFast.packedGroup 6 0x48e62f18c91992220727e9c01b1fa547b62d39170a2270e3440450d58ade15d407685caa0d7344c58d424b827e1c54952413f8fea092c09f84db256610cc39592b30dda418c125813f09b64acc91c50638faa310a33fcb050a362bb2139c67f07c5092e952813f0c0a183412584db07fe1bb49af827320d6421c8f647e58d1e21e235cc04b008e165a139c42104e5177656b8adf15b2349c571449187c61f841ee424b8bba04fe09f827300460fe41fb92a50ff21fd483185e10ffa1c9c3f284910e421cac1ff86ed0d720704617871504964a0c95344918322435439084908fcb1c9c1fc87fd004606441fb83ff0dda108420c9087083a1f949464d119a22444c7c547e58b621f943425063a6be1fe483192a4a54f4b8c95350638c561c8495583ff0dda418a9b2c5090f31418e38a9062a6c72b242fa8ac2a6c32014396c72d16694a3638a928ca0c7378c831535f8e4e4a929aecb0f0a7e2c7a9adc7f9268626e46398af916162d1c58d93598a7e33829abd2c7156d4d5627e85090f894d4e55c8b1d161a4a4c5688b9d153d364e6c9881aa6a32d1c57c8b1b166a2d3c66d8e4b10f14d2e4db8c47252e2d4a9a3cacf16361e5454e534399b6206a9a0ccdb1ab54bc657c8b4f236a2cd274cc8391d314a4e99b8b0c84e71ff413951eb872634b2139c7f504e528be7cf8b1884e74a9438a92a50e4e09ca217c097145d09ce9a592a5085e4acc09f83ff0dda4d1c81c842d00da136c8f5926b04e6167c8f6c7f9251909ce1b486ed0ae21fe48f6928d268209cc32b86550fba117c1668595027a0f72946cb53169e4a34949528396a64a2c944935105062c5a8f5d039085a01b426d83ff06c647ac2b587df0b72376c12983e51c8637842f051eb8dda15c48a187f925e24d0c6f192ab16a62d3c8f59351250628ea9a8d28b0c6a0a0c598534f811e024404687dca69b0a0c570534ba54a1b7c21753498b62436a9a3c72b254910be95292b30e5610ba9a2c7790dad4d067f593410bc14d0e13993418cae19548e0845f0b291f9629b809509fa1f92139c2730b254cfe2df90daa67b34f457c533ba6122c2299cd31116414cde5ab85f5166d4c269848b4ca66b1fe457253338a0a117a998c33d156d4cbe1a08a9ca65b4a2c980532b95d62b7c2fa8ad8838307240e05329959218d456241c183821782993d30310354c9603880eb23fd4c8e023804919314c8656f863515b50a4e14983a8a63f0ddc0d78164a63b2c6468f8a9a850b1eac14287a6929f0dec4a78378a6372b6c9888d4ca6332b046708acca62f2d4c58d8b3513b62c2a98acb091602338457653139dd229b2988cb150bea2c02987cbb9166908169098204a61b0b8c5694147828e2afa985c0c1008d4c262fa8b32a60f0cf41a08a8aa60b2b845c28acaa6074c043bc8ad114662b9a980cae314662b323eec01b19d6061400e87dca5ff08ac0fe52fd96422c4455e8c5515454bee5738d4d15714be60b8808ca5ef1cec8c152f5842a0c32979cacb05062b428f6c24b199a03048f652f184960d241978247045a0124060910aa5df077c88f52ed870e0dea75dcde71d754bae1d68ac2a5d3005419852e7875a2b3a972caeb075a2b52971cacf25c30eb457252df99b620744dd8d910f562d3a96ecacb067a2aca96dc71d0e5210b296ccb21157a2b547458aa2a5af071c00a413f8ff204fa96acae91a9a2aea969cb110a7e2c82189c313061a0d2c07952d19a9a2ada84ec35d061904fe84e813ea573025495c52cf956e353457252cd95b6040c54652cba3ea49a2964c34b062104fe3fc813ea53318d46b35275a3ea0c3a90fc2c3243d04fe95e813f24ea18342f183ff0dda1c9c38a9298a57f2cd431a8b1aa573025c1e252758fea49d2954c82b17cd4a6e4158f66a4eb0ffc09f84db0866178c5a986ed0e524aac38b9274a5332d4c95592759bc649d2942c7d516b149d64029275135548e63948432827f1fe409f439d873a0c4a621cb4316b2310c5a550c395960cfc54c413f827e427639092bc99b72d1c3bc8b4e97732024396c5f516151b7616e92388ce716642c885ad0ce5122e26883f9085509ce6e785e084132ba455d82dd06f105de6fc8332828f4ab456d8d1f151904fe3fe87f5041209cc0a383ab213a1b741e282bf056a05dc09f848b0dbf16c42efc837091b0da43f5448b8c560ffc376848b091a10640478bb90bbd122e37683ff0c562d4c24585df0dbe15ac94d45df96a6207c4db8c471372372c2ef92bf252e0be455b46dfa28615c402a80e701de096c0478215083a01c209fc2730dba0f1404b865b257a379496483c5012e196c2cf8de50c560ad415f92ab07560ffc376871517d60da42ca87eb238204fc1e590c304b646440ff881f137226dc6e58c470d6a2b848c18b448dbb1b7431583ff257a1c5494c46dd877e09cc36e8a030dbe336c24685b32072178494292270e59336e13987e519b613e495c46df8b364a7a36ec3bf04e60eac1ff86ed0dba378c36f8b53144e4a0c8f946dfa53e12342cf872c8dbb0efc13992bd0e2640e42f087e51a224aa404586df0dba142c26a853c8fcb1f942f04c57887e315a964c47d08322f34060808ea58f0cf456752c5906a2f9a960c01f0036291a94fc5930b22005408f845500951f96688857089170ce42ef4273812a09ca0bbc2090756))))) (q (q (q (ReplayFast.packedGroup 6 0x3e760ff8fbe94c7064c62b88330fd1064e1b4819314c6358e59d8b3127aa2cca531cd6303262d345848b3d26762d2439d93ff135624cc63989a5180626bc4af8c571f5e2ad457182dd14c60e1c4648a75147227d4733905b203a2a6c06a8f93060a2de410182011f39298e4fa8b19251614fc74785811f26298a7d7cb491f5e1fb42d48af714bf297c3e58dcc9f5f46049964d639ac63de2715cb21251e4f7a6b1c1931ac6315c715901d03264d3468a85f51f5e454c3bc8a170506321c98251539d762ae45688a9f25f60e1c19d80d52035407662b8c7c9f5f064c68a85f50af24d3418b8faf22a640743bc8a17050626ac4d689a5135e27c451a8a7115ea2a6455989331b22300c4af851b0dee035440e85671f2619c41428409275d454e2d485930b224f4c090844f08960efc3ee4e2ba66e38ac68a85f5269a4f249e382830c6a2ae454f92fb206604ac4d54d638326358c8a98aeb16222d14590928f16ae508c347853f103626e463989711156022402f82e32835358e0c98c570fda16a46b15153832634548a9926d279317d4a0f8b17153249ec822526da78e0a0c31a89fd14fa41549e6515383264cdc62b8e2a9a2b4f24583419386d2064a453c53f0d1e229c5d2840d0de61f9493686ad0eee454a5ebc33b1a29064e62b8bd68187030c0c980f2a87316b48c64ba98f9e2ea418754378d1e1034a195411a8222b82a1ac4df09ae1f22608c53f087e146c6084c578fea315aa19d0710ab950c62068dd6a85f0a641864c5798ae401a8c0cb33163247cc7cf83ab230150b67d68878a85718d42ee54298ff21daa6b1c7f91ac540765868b4115f64a4c80e8ab925f6103406a89ab1266159a18dd34d05062c1c57a8acb162e507c29f83ad087e2b2c5388a3513e24c144dc8d850635509e5028a8516ae2d1457f8b212846180a6b1d2ab16a6358c59f5425857e08faa11c77916ad508614193f4a83f1de45a053f9a7f22a8aa0ec4df0ee94d7e30285b10add188e00e862298af4a943908c56a6a3321c8ce527fa6a22c6c3e592f09ac70a0c9e48afb0f2e2cda62bcd631ef1180e29f840d0fca315c4b7873f0e7a180a6b1c7f9167e1fe49af927e863731cc4b88d630b0a0c6c36b53f595ce2c7495a9287153e2b4467a93f5127938467088804a83703e410f8bc915a94fce00d93f299f307fc67c534da69a2b9a99bd33715ea2d045838b3124f249ec6938b16a66f4f1c9e48283266e2bec9448b9aa8274f1c9e4828313fa29f459b928928262b4277cc5bf1df150664958928a82f0d7c8fa8003881a0c3c18680c903fe000aa0ac1f7009131ee21f8c7aa8232b6c56c8ad715be4caca085413a0aa28caa08c6351735180e60786031a31503e0118122a5d74bac56c46038c06158aa06c291052e0f8a301c18d0c054f8606b93e09d1f17d47474f859f0a2c7aa05c503096d442e10c910aa3a313248e854098a0e140c1fe8090a80f1a542095405a6362ab2a01c35b26e105560de81c702a9433600d801d219a2582a00c35b04160c5293ac35b24e94ffe5a48b3d267635629fec35b061d4fd695a93f515a14fee16983dca7f32c445908ce715794fde2a5863716f94fd61718946a7e7007400f8960a7df4fbc57a53f18e5a2d4a9f7cb3d160e4d6458b53ed95c62b6c56b92ad19c14fae5848b010fca2bb29f4c1e30d114f9e1b383e4a7cb0d840ab825706294f8e089804694cf299c7c353e1819e14729efc53f1e414f762f98566a7b72a9c1a08a8c9e433b8c79053d981d619928e1d1c3239d4f5e17b86b0a5eb4bd403853d585062cda92bd0ff2782495c69653d38b22112c1a78a1b1ba24d3a9e8c5e313761a146c8850d0f4d4f3e4d38c4292a308ac918460380c6254430153cd8ff24d0a9e5c19703320c3a9e4cb0d05062c429e3cb1d05062c829e2c0b301b543861df90e0a78720bc40b83e703c231d21cfc39f25e94f062db9142a77f01c410a92b0a4a33dac928883e9f03072c7c0467985a21e2c33c53bd8a7e2b0a4b6c01f12d915664b28c230ab2251a9ddc02101e54ee61ad821504b54ede1a793239ba2286c99153b595be0b7455853b395de18d457953b18146027c33853af83a63c1a9d6c0a3013a299421f8474a75710fc75653a98402253a9d3c2f70ac54e1681f9384a74b0b641ad883923ea0f7a256c53109594e8e1a48ad299f7159c2ae80d719f50e6e1cd92f4a07f1d1c81f53a1863a33ba9cfc20b24ed4e7641c8954a7372b7c6a68ab0a7330d9c0f283e6a72f20e40ef8954a72b085414e5393835219b29c8d10f0cd94e3e3c084430da14e361a3832ea7170eec1de8fd2a7131d142bd8b7523394e1e6448f07103d4e168268f06a707248c28f44ad8e9e092c25651d1899a1ab2256c74f095a181c27050a3988e25943a290a323a14e0602180410da9462e1c7918a9a8f17e43a28804827f1bb41ff8d47027d15ee20787450d5913ce279857b07e6111265fc83903ca32fa416c82d102d4dfe29985a30d054df6225804aa6f74864198537981ce15d29bbcb4f166a3cf43d3537595ce2e1456853738bfe17f4677537184322e2c361536f8222011a9b6c0e906294dae34a86d0974f308c6239183174e2f029b4caa9067a2b029b3caab067a2b0a971c38705ba0dda959c38719b14a9e5728387156d4a3657685f515e54a0e57f843f1641) (q (ReplayFast.packedGroup 6 0x1e5451c8b33161227d458c8ae30a7e0b7477188ab125225644db89ab184e4ffc3fa93091dd22d323cad41b0c560bac3ca8d37163a1de440d89b7188e50143fa8b209a6f1e543158d371c561fd45738adf0ef214fc575932b269a342c2ee871f22f938ae69b87950c561fd429f8e2b287a44cc59b4e2ba84638aa69bc7950c562b645868b050ef2206c4db8c470fea2ee658883871771273e02e88048f2b1fd4315879515b64ab456c8adf2656273c546933927da504449e8fcb1bce251a4e7cce5173a24bc55f8c0318ba0d4c00289cf1f0d1e5669b8794a6730dac2e087ee9a6f0dac41a82d90e4e3a5432d81cb27e91e5617587f5106a18ac69b8795287e2c5459093392636403c4d2850d05b21c9c6018d490f8d50fe7e582dd0c5614fca1f8a3114da2a5c59d8b3101aa3b8c1c387d1115224f4425892f1f0e0c1462a8ce701fa17fc28e543f85ba20d4315943d23f210fc57f872517e51e563ca8b21158a4c6c5ebcc8714651e565eb8a9716762b241c3879497af0b74a1e8a05150a292455192e517ae2b52a1ec53f219134de41a8b01227234da71cc01b003e50f20dfc5c100a61cac75a865b039206fc71c49938036007c00e8992a87b00744cf543b89b214e2a15c549088232b2a13c2d3042e2a0a0eec5bd03ba1a1aa10c42500e1506e0c98fb6990b14bc64253ff81ae17dc2b053f583b60f92899c7791e411cfe39f8203177544b62a0912c9fbf41248994b9985b62e623f2c6f30fc9176e2a085da9dd33ba47ef512d805a44b20c3cee9030d180e37e86028d0320e43404f3b8a7e3cea707d11d1c1d4f4e1a393d2a2af19148ab4fa988863ea23eec01f0fb948160cf9204a19b1bc45b6467b803e433233cc67b0cf1492601292489d5717947554cf385ba33ca9ecc5b327b14ee616993b8a5db0b749765265869e49927afc5a71ebd472626f91c88c1b18342b75115868e32f21fcc3f92229019614d8064a1930b742fa90c91a992a0e1b38a82a05f40bc20953df815e253a0c9c7f503253c7695a8b1d153e4a2478e531da63a2b329eac4d30edd3a163e48e930a6938d671a8b0083273a140c98c571819064e1b48192a7a7086495793cd87ae09929e4c21304323e0e1328261059a08fa0c9cc570326471c3fc8b531d0a064c62b87f90fda16b47e18b3515ca17d455b92cf070e0b744d5893311922a7406a83051e62159a742cc571f063a14978c83718153a1662b81931f060d7c74292f1169a2c4459d8b2116ae4a3ca11853f1036361c4dc8aff18e6022407c93c915aa2fcc8da8c48a7932c4429f8d1f265b408c55152f1a02a315c0c98e85015149fe3fc927e81533f0c3fc8cdb166a14fc05451b58796460610c92ae99fb152c67e421384261d9a533d0490bea18d4473904d14cd1b3e29f86cf15c62b7c5738abf151a18d43bc8e3110351b3e29f86cf16662b34945931d22a72f6c64d46cfa08a1de48a989b9137a257c36782e315162b249b1863521791b3e4dc8c7311aa14fc455917d25d64d8c54b83ad02061614367832aa08b4bac59b4f839ef2315c0c9918117e60d4c3f688371f960c5c3e9904516322c0499c8adb163a29945148b15155a4c6c16e83870ef226ac4d289af126623244b88c0312be47cc733881b20b63e4c7f0886f10e6237448591b50252019c1a18aef1f06146c4528670a36b28a44f28b010b8a2a4c23280d519ca0c143e584f31f3607a436c504598ae064c8c08bf3106e3f2c822806725e22ad45558ab115722aa429f91b4a5e3315c0c9918117e620dc7e5904500ce4bc456f932b28562b9a978d2f126762ccc5a4928b20222bda978d32d0ff24bc299bc2dd0a7e35348be89ab23e6342c00b8933115627b45188a6d1fc22e5c34a8697108106d61c382dd13fa29049498afb1a9a06d44d552f18a7e4bc2996d32d15b1411662b819323022fcc41b8fcb266e2aac5588a891f4e17d431a9044a66f315c0c9918117e620dc7e5933715c62b6456f932b255a2b9c546863519ca1de462d533798ae064c8c08bf3106e3f2c99687f9266d4ebe99d885915354cde54e872d10b321646a6532d870e2c245828b0d0c6a1de440d89b7188e2ee63fc8bb8a303064c8c09303906e3aa25ccc0d506762e628c0cf791d0a1fe48c04ef18ef20eb440e89b711d2311c4dc838719b217fc2fe8ef0a5d714fc2fa863522fa4c0c685514b8b82452a8c0cae51636336c8a989b7188e4fc496851539a162e1456450658676305a69bcb0515562b0c9758a91193634dc7454e859d0a064a778ccb1230633bc44d88b722a506d649981b51e6234620dac43f0a7e232463988ab060a4d642c286950d2e033c0da8ef094c70d94811431b86da408a0c9cc570326303418d8b4516222d3457581930cbe315c2e78b21106e272457f86f3284e229c1719064914f14fc34788a68637064c62b8c0d14c6064c62b883723022cf44e48bf315ea2d0437b8ae115960b8c18d49c9906e27228c0d181200d4c1641b926d8b7e3c928c0c193106e315c5f9868f032620dc5318c57230236d493687f106be0dac75d831b27e949b634785bf284146060c9883718ae27228a9c8d505c6382c4558377016a07cc1129126a03b0d343f44fbf85064ad27d7cd1516113eb621a850d0929298e1b48a628d030b64131826503ee472c10e83e705321a02453cfad114d) (ReplayFast.packedGroup 6 0x1182a28ca9b153e0a0c54c544f8e76293aa25c6c105321af29a0ce3915994cf61b68c92942f285c97d40a981521ff40c9862b0ff24cf48f8944b0fea3ebc6b192ab268151366b583fca89702a4a24933d9c421ff43fc81930c561fd499e544986d23a92874cab5157a43a4559544781aa0c129a0cb530bea4d0440254458db22d1a99ed33d2685510e4fc8a3d14f22e4aa20c9f1146a29c45c9543f8096011c2cc543d957a2b5416d8abd15aa2a8c69fc33b1a7d38861b488351c41506e11f8262a83304641ac931b1e89505e16794138462098aa08c727287150160908014a7eb4fc440453ed859e098a29cc49d0936135429c53c78e5650e29d7c72106c64f229c3c35719154cf64de895f166a2c2c5a78b530bea4cf29b5c3571ae14d1e10b86c4a66f03544684ca78232329a219c4dd08654c6e04d833281531f4c3fe80a89a7334e440e501ba0362022980d07119c94bcea0f8d0aa5d717d431a881f172a344a943cfcb159d49fe3bb913a98c714fc63151b580da01ac3b851a380d6086c5da4e458e3e39128c6c6c304961afa881c6f7220545a616f8ee4a29f1fec5a7501599ce315407e9014a267334429c50bd88824daa822c7191fed40562f98ee49f7f074c3354f2b8b823456395918c8cef16ec38f87f08567064c327864d05661fd41af88370c5619dc3ee8d1516122c6459e8b4d159a2d2429f873b260226e44db8c73188e347c4038a9b070607941f382b507c134563fa8d151bcf4f1c58b4d159c72345429f8f251bce177271cd2f315a919de0c9864f0c9a0d7c41b8677030a12b45a346778326193c32682b31e5638e2159c35f106e420490c832f0cee0acc9744f2b832619341af88370c9e3cac9058b1b095b0b443c5867907ce47d42568e589e57064c3268ed70c9e18ac795868f15ea2b2c9ac8fb797b628ca795c53f0bba2b2c8928ac105a21bcca0b916900da14c43bb8acf1c364a8a71cced706be20dc71c82d11e56420490c867707c93cae5838aed160218ac561843f0de61a3c4f08a61146617746df89b90a9231cc4b8889d175a161a76bc7251dad3bf639c872120bd3b663908c089daf20cc2dd83630fe1299e1b18a638e42471a367c7f9252d02a60548fb68bbb0b8c76c455f8bea303c623914f13b506fe39191c68153401c3fa8f790152157c0df8fd90d1e1b3c2ee8fcb0ff2378a367c0a715c117762af81bf1fb21a3c3e581930c56029c58b8acb16620eb40028c7b13722bd463993391a3e2a620dfd007032618ac53387f51c5606fc56d8ae715d64cac2ee8a63269906fe3fa8e2b032618ac0df80a916762d5ca11881b137231cc04480f918922f241d5821f23462d148da8fbe815340543678a6301521bb493f4a638e3e02a2367cfc30fea064c3158d630ff24d0c9559350837f1fd471581930c561b3c5908b111676508c56a92e50a7e206c63d89b915fe31cc68f81bf15451b3e80a81931c561fd43158ed71f863cac29f86cf208a1de46c3881b1dfa2b02367ca630d9d3b5e6b194131a2a2b2c29f82e31dae326a715c72717b1299e0c9862b154e2ab45588e2b15721de440d89b9136e26f4623895f0fea31cc4998aab157a299c2fa90bc9c571c9c7154fbfa03a3cae376871f24fd3c9e6aa8d3c9cab0b8ca0c8d1e8f2b20e4168874b0f161f022afcfb7036b506c0da855f266a18ac80387f51f863c943ca93031bcf1a3c3e58de7162d1e565dc87951f961fe472a479580aa0bac3ca4f25906e37ce2dd8c6c9bcf2d046c38af49a532f6c9ac455fa83606d4315855f1a521fd45a64d29906e2c2458c853f15c60b7445488c51252309c1c38d2917723b3c54d8af701aa3154180840d067235c459e4d2995c60e1c16e88a9134a3b8c4db8a7513ea28e45a491831e4220248c58cb1103e13343be8f06995b1c9c792455fa83606d4326864f0c56157c56c895315b60bac6568ad7087e47e475d8353077e34a2656d2ad0b763b3c5738779103642044dc8de71155157e3fa855e90bb1bdc43c455f85ba506c0da862b1f86157c590853f1252251c49589b726b22bfc2dd8ecf2846209484092e48abf193c326862b1f86157c6f9885d0e421cac6568b169be720dc315930506d21fc433b85bb00aa32b490582cd07ca026c1314cad85ba14fc6569133250d217616e8fbf1152251c4d289b71a9a462c8c1831d0bfa1cec52089fd14fa4e1a2afc3871f860b745dc885d0abe3b3c6f9455f85ba2a4c58b8fcb158a28cc2af84609be714fc656843f0ff22be25dcc72726092176393869905d63b3c02a86808f2b1c9c340c3690d02466a0dad41b0f2a1fd40da8b1916122ccc57187cb0c564c245a693af201e35340df89ab15ee24cc63989db08ce16020dac7f5266a1a3c9a3862b036a2c7459087791ab64c6a0dac7cb0d1e4d1c5dc86970d2a1f343158df3025206fc42e87211db606d47958b369db71f2c7938b56836b17d49759337062e1de40da4df39f660bac6f9872127da28145248b5728462a8c6c3881b13723b9c4998c730be64bf47cf841301fa3b6a9f6c5f510b24cdc3bc8a9e977318ac5828b0d0ef2206c4db8c4717714d1e9a387251c554d1e3fa862b10ba1c64715485d968a49e49f7838710b939565a98387268d38ae41a836905b23a5432d81cb1ca937ce5a2927910b22a6269bc7c71be61f023cad41b0c56))) (q (ReplayFast.packedGroup 6 0x127406f84ff10862ffc09341458e2e0d9c0299259018a043c0e381db011a39f422680e9093a126c26a8143a3ea4fec03840c586ce014c655871724b2031404a951f2a4247d2062c05306ce32ac38b8caf028605142d585b70b7a170400a8451018a47d4a91951d0629548e8fa8717195e005422892cb19aa049c0118cbd08620f9c24c852910750316655871700a60314a8d5521821e53f4046551f828632ac38b836700a649640a283152a12005408781c7011a0f74226951d84821ba2a8dc4512a33148c24c40c5828632ac965871706ce014c92c81450b5616dc2de85c1082e137426d804729fe04440628cbd061e22b438b8383072654641318233078a0f9441d92151d61546607c82d9059a543c00a947d0bc14b2e96584251825543ea879517968a2d5c6d48b58aa1f543c4d58c732a2e54646d48b2d163e00dc59c551996562cdc01b8b1caa2f2c945988037162d543e6d288089957014c1b381432a2a1704655950f062a0e8ca835515a2161c8c9e4550f86ce17040a18cab043232f4a834cab828a0d9c02982d90e52465c54181f72a1647d4105821902861704a8780472a2a105c6559506aa2b050ca89c367197932ae02987290a5e32ac24c550f8432050c2e0836700a6044465e95070e5214bc655950eaa2331747cf550f8416086424c84dd197a541c16c87c304c60b0411f550d9b4a1794597550baa12098c1ee832d047d542604b8093059a098c04d83dca4870d9c0298e7d093a126c0f084d5229747d4921807099570d9c029914b0226113c2258117008e32ac00a514b86ce014c8a58263150607dca818df7022208c400a84492a09540e11f80970126540a8a5d50b07b6452ca84550b9816542616c8367197a5284a83cb5b20c554160238127041608b4130550388c6008c0935501838e0f12a7fc10f03b63902a7ec44d24b953ee706823516d153e638486bca39b13fc284868a86cb03bc1b285b9239a055a871c54721c5162e5748cf3157506a632a858b28bd069e0d481a7064d53de38594a0a9a3534458754f58fea2d4a311c01f0c4553ce0b2894ea9e31c2c82f54ef951a118455350618e8241829f3c1db27cd53b638a8c0aa9d72c445868b070cfe2bb437e8e10a9d324ac2c254d98e0a1b8aa67cb4d1a9a2ad29b9d4cf15cd41265738da915c13f7e82493731fbd1dee3bd94d8a9cf2a0ca72c1f7047d538e5a78b63168d5386562833d1559537e568833d157153760b2837aa9b72ccc6818b30a13b086484e54d9844a45d28c6c1ff2319535e11a923ea223010c01f9111145153561178676a9a7526c5aa949d96821bfc57d549ba93a526c57e54d195fa10345a14b81960a2e0459854cf95b22b7c5708d8d15ad527637d949ca99b1bc459f4637976a085c03841078c6e041a91ecd6b2479532e01f888aa9932b9c5b18ae283330f7c1f291df23ea0a6c0cc83a8a98f1be457c54c596661be457954a7a94e2bdc37f8b3ca92f1c5ca4b4def95f637bca3d467f8cfe2c32a54d4a915ee1c045a454c3960a344c58a414b87c6052c1ef54c1a1620f8aa5fcd0317a22a62853c5b7214d52f61aa8053282d2f4e5a28bd31699479e39191e6a31f4c1c8c78a88a8971c24a254ea186ce3a82a5dcb4f0df62cfaa5ccb5715720e1c57354b7867a2b32a5ac1d11d65132626484c30ccd52ce22683fca9632ae437d8ab2a95f0f4c1ec915085630ac40fc54ad95ae2b843f28adaa9571aac236542b8d2a50aa837c5b320dd52a637a86f915f50b5616a821504c9346e2868d1a8423084435f54a78de21be457a54a581da0c52a51c2d504ca0a643e154a186c2471a149c3e105260f92a4fd20f0dc552763808af4a9371bf45a1429d85a60f74121829c8d6f1adc1254db183b636c2a4cc233247d525e11986e6a92b0fec37154939a7a2aa28e1c5b9228603b41b291c30b720d945b2824b0fd915f64d58c4718e615f475654918b6a31aaa47c739243d31b62da8c6c99ff1e4c67f5221846a0d5c910548d90521f9aa3bd4771635522e28083fb14fd522639c86bd2555521e5738eb915a1521658d93f118c5520e41a8bf2a903333c00e4d6d9ada206aa3fcac5277a1602a3ec5050a121b8aa3dcb1d256a160215ec2b9057a1b92a3ccdcb0d660bdc4555477a2822be2a3ac6e10f8551ce53f809b175e1b92a38c2c30f3151be2fa893f0aba1034577546d8092012c3744fd992262cd45a78fd9167d2dfe22b8b7ea8d710d4a31546986d208cc166825ca8cf4aac94ccb3516362d4c9f89298a8cb3394556546396162cd458d893f16a5518655982db1595517e37486e305821e62a2dc71504661ba2a2bc7ed090e098a9adc3571c193f666c68af89daf2c1c58b927b200529fe3748a770dc512b638a845d176212b2280c5030a021b8a33bc6e50a0e1ba2256c45d00921ba2159c72b06da29fa0dac01528ad064e05481b50c961ff40c941b581521f4c25687fd036a3f6441b835f0fea3b5c33b82b328b549b6a288aa292a712ac27044ad81521f4c9ad88330ffa06d40c98fd90c9a193c1af80a70566254c2568ae48d0320cc393868124da0152716ce2d103d517614c821ca6b71ff49ad545b95c22b8c573828315d54d6e0c9862b26b551662df8ee0a8af0d5c467809b0661515602a8264a8a7512c35e84d300e14ef69de8ac49bcf379c58c446185b6) (q (ReplayFast.packedGroup 6 0x4a042fa8c62857f0afc58383139a062c2215fc7d529b614fc15f893d181e158499d85f50de22d1215fc63520050646087814b08f612142d585b70b7a17041b3805301be05341898b61057e082c185804b0892007c27e826305b2064227ec24109fa08fa15fc5c119562a0a0a5c14b0e4652820a5c10f1026053406f86b90c3e052c04b85ab0b6e16f42e0836700a60afc655826305722a0c0fb830b028a20ec68048138d72187c0a58097021e16ac2db85bd0b8203141b380532a2a390415f8cab057230c41e4830e8d7303141b380e903c2390230fc367037e0314029836703b6053c049810f0b5616dc2de85c1057e32ac54182b9061613f61e08db085730d9c02994e704c5052e08785ab0b6e16f42e0836700a6052c06f801b2a2a452c16682b9057f1ca495282be8573098c53b81910a5e1f0c26e849883230afc62187f929c5052e02983670296043c2e0819105724a940a28313011631a43ee4313818a014c1b3814f059a54241858a828573043c2d585b70b7a170415c87230e520afa15cc05306ce052c08785ab0b6e16f42e080c5028a0afc10c93c91506252418983c725d105161b3805305aa0514038419180a60d9c0a5810f0b5616dc2de85c1029a54548a58191057e1ca40a241918b7a16ac32d85b70b82014c9528145247a4d3c20b819109ae12620a2c36700a60b6429791970932105c024410f818a0d9c02981531946187c75080c901da037c0e781db021e0514409814b0d720ae44f984fd01524a9449849f38572204c0628ea103b6014c1b3815301da1c5ca7b8caf003e31fa27ec4fd126342cc24d853909aa0b5403844fd8e461ca439582be85730314029836702a6037c0a28ea103b6204c0a586b9021e073c07680c90c3e328c025844d07f624c415c872b09f90ae60628ea100a60d9c0a980df1946187c076810f028a204c0ed814b0d72012c22683fb1262007c4a482cd086a03248598f8304c64f2410a8a77057201c426c852f0e6e3af4a428fae926302a495281911b2a42ca35cc59708961ae2409c145018a3294498814500a60d9c062815301be03b4750861f1946204c05492a513e60b4c0388523094e127c26d819093e724c4062805319460d9c0a980ed01524a9406f861f04c62a0c0fb8049042a112492e80709263187c029871708a212742918071115b08541698a829027025c0628ea103b60d9c02988130e564e1c72394af07b64a54a0d4813821e031475081cf00a60d9c0a980df01da032465184fd1026528415f481386ce014c16c852904c62a0c24e81f70892012215fd41316b60afa27ec6ed0e461ca4a0982bf8faa2c3c5968b1f1eb6540c3168930828b043c02981451d6a1bb439187290e2e1cac83142b385062caa0a2c0c51d42076c029836702a6037c651865b02964df402980c51d42076c65181448297082c4a8801c828b165432d410f80a60d9c062815301be03b430f8d5f21ee0e8c75081db021e112400f82cd028a465c15f89d2828b0314029836702a6037c076861f1abe43dc75081db0892007c166844d028a026c6dd82b3042505160628ea100a60d9c0a980df01da187c6af90f703b6112400f82cd089a0e8c0a5882b028a0864109cb5b195105160298367018a054c06f80ed0c3e32ea087c05306ce03140a980df01da187c6af90f70746328c0878071042a49da087c4170936125c394944c818b031408792570226046408b861f1026357c023844b13e603140a282130e564a9408792570c3e204c0898d5f008e112c1d181170232014c27e80150cb20b34418939889fb025c27e823f092e4ee420b80708c3f0d9c07481c183c239f2088d3b900e1043e0298367018a084c08781110c3e0704074813d115a1cac39487230dda051483148ad8746357c189930b042a094c03883dd082e48642248e9e90270514109872b0e521c8c9e741c18c3e084c39592a50e521c8c37680c501f20d9c0e08e7c8c3f031430f410f818a043c30fc0ed0ae64f0426d9274821f084c39592a50e521c8c37680c501f20d9c029810f22a207060e781e5038211f63ea8b0e8383504c3ea8b2d163e3d6c3168d21006d043e109872b0e461ca43768145018a0d9c0298095021e071c0ed8e7d01d2050c03781c108fa120423183fb115a187c6fd90628c3f315c30f83a310260f82456c1c702861bb427090630dda2e1c93e41c1838e050c0e0930b082e496c24b41c1838e050c0e4872b0e461ca437680f9004a490c45684970a1a35ac26b81c128261f549cf5503a87e54342b0539f961e2cb458f803713663aaa456cd5f004a03e44568cc503824e7c1c1950ea87f150429f8b12a8272ce459b8da91661490e2968497198a1a126afc20b19770e8c93b4213828a03141b380530426025408b811503b64f246af9243004a32ea921c213018a0d9c0ed8e7d00a6051408a8f83038e0c2c42893c918d62d6ca838ca98fe649f2109c145018a0d9c0298213248654546358ca9002a113c22495050042044465e823f04c632ae16c950699530314921814506ce014c1668a8304c6082c11895030226112c2c7943e84270514062836700a603b406f80e9027a084c9858cab093611242258015024e0b34a094213804a082c1098ca9003a54142278c7e99574c2c20b91f500e20b4ca854145818a0d9c0298717195e051400a84512486) (ReplayFast.packedGroup 6 0x220c482897d0bb6003c06c82f50912251a007c00f016245da2edcc0f0a821574265840d0e9113be00780af0bb6423c27784a29e7318c479c89bca0931de437b902b0c6a1f2c6c350418c7a151c6c346b78d6e4d7a815d16b10f10d962dc8365238643fc8a1862589b6189280bce9120813f3e2d886649f7f18c45974f019e0224f27bfd4950a0245527adcb15164217a45894e9f8e1a488273ad36315a938ee3868bd89c3b405c54a4e058ffa2ca26ddc9b911aa3c8a6cac0251e3d357e3fc93f497032c145c0855c9a9f2c5429f8b049a0318d40028bdb200533e631e9002993b3274a1f8b009977288c5894caba20a158c654caff081a2d12652c5ed19213276a1f8e1c991b48e40d1480b903e26e44db8c73188e16044058b2098ff24c45f58095238131a61ac8f571e8a04646a585051c0a4c6a5dbd42310352a1e4028809098227ce0c091d893432b243188ac6933718c469e4999915a4702091c82b0245265e56f8ad71a7a2b9a498c59f1261048e2cf8c6d187a1fac77787210e2a0d8c1ab80f1024624c684d8bb68247167c09188ad812a072430dcbeb210d048e8e081230ae2008c30d842c81e315cc07880c100462edc99985948e7b1cf482e43d19a9e0f447a2488b849e1fa23dbc75d1b1110f621c843d16f51ae62f58fbe8cf73d6c5874621966e35e459944fd960e2c942f28b30896f36945978b3b0bca2c42244d0d90e91121638a87e888ff10d4543447b8e2a488222eccf90ac5105e23d842b08ba15ac86243c795b62afc56f8aa71cea2a32109c501096d0646086890d0a7e3e1c2c0888b001e111a0a5d427284105160298367195e052c2db85ab0b7a05120a5c49d02aa113490641458322014c1b38caf018a084c1ea808b03b605141698a83052e0f9a0a2c0c50426087454183c700a60d9c65783d501160ef40e381db029e03240e181cb0322391c11a83ab021e105c0a2819f089a1b8c91e849928be1ddc2f083ff1d7a1fcca098f7f181e052ca818aab1efe303c3ec833d26ce4ef42b144178192070c0e583ab00e203d401184170dc610d424287f316a240ac23f448589122c3c5ac8485163d122623f92891b5249ea23fd2a118e651ec6d48ed6882f1ddc370923d0932137466288170bc2504c75e8f7f181e052ca81904915562c0c7eb8b1087ab098c13082bf85a60872109d427053a014c1b38caf057e474c1de8212857f509c14e80530322391c0878367195e51c415f849907fe084c3f983bd1c324e2c675896d2416188c2fa89db0c6a30720a2c08b028a012215fc29d06ce014c3708baf04c60ef41698212853b210c5b583c1175d084e029828f06ce32bc1e281db038e072c0e1814f0192023406e8071051a109424c8435084a53e4a29875709be178475e82131d7a303c59a8a3b2a0626e45808b0318e618fa0c8c10f00a60d9c65780c5079e0f4466a82631506022c0aa81c7077a17042de85b70b56053c0c8883a851f113420d8498851b01c41468c8c8323032475d81ff0fe61fd475e821303222ada109c9b7147506466078c2306064b1c0a5cb0f1eb650fc2b0410f80a60d9c65780c505b24984541808b03b6043c0358299051e0a5c10b829d07ce05540e385b7029e03d48df814b0dc211fca51414b89321edc525410f80a6031416c836724c22a0c117810f03b601c410e8145282a113420d849902964f9c1f381c7033a053a0a5c7bb29f105161b380dd29fd043e036806f0a5e0874212876d28ea1262062c36700a6031435c814b0e2e32bc92c821300e2043c16c92611506064404581db029e037c0a2844d28290646297951b0f1a13743e1410f8296014c1b38717195e0afc06f94ff0156014c0a5871706ce32bc15f80df29fe006c965810f0b7a06442db85ab0eee1e44a3342bf83221ae4109807102960d9c029871724b232bc08785ab0b7a170415f8717084a105c04883d4857f064435c821300e2052c1b380530e2e4964657810f0b5616f42e08c132a360afc1eac999011a2684024899b132e258401391d304c619ec37d8777058e38ea15fc6b9042601c4029814b0e2e53f20c8c6b9042601c40a5836700a61c5c92c810f03220f54a8980df21ee113420b84988427052c38b88ac8297043c2e0814b04261bb465442138296064435c810f0b6e170415f82d300e2544c06f8d5f21ee105c5b08212857f052c1b38cbd0d722a0c10a807104160d9c029826302960e8c08780df029a5054a8484fd057d0f561d185bd091211fc6b5830f07fa037c87b419187461ae408785b70b7a0d9c16c87290fea31d49e1912309ae18820a5c10f0b8216ac2db85bd018a0d9c029814b0192545472081cf07aa24c416c8191232d24c6029836702960324a8a810f0b82541a1eac6ed0e524a943ea83d490272c445908b2f0bca32721ead41316aa2c3c5968b5916862c7c39d8f5b0c5a3f3c71b42bf882e007c224951883230c3c0a580c90322090406283671c821ae48a580532a2a043c2e083c907b230c415c82c11cb2541a0c8c0c506ce390418a83d51505052e1b381bf018a014c1b3814b039e053c06f810f0b82064421a95070d720d9c16c8729232e051454180252829064608785ab0b6e16f42e082be8297043c2d585b70b7a17041b38053029610d40c89515057f0afc58f861f9632340c58b42bf857e2c3c5ac84859672)))) (q (q (ReplayFast.packedGroup 6 0x13743fa83fd086a48ac75e87d50cf62c7c6318b0e970f2e1c1d1823a970f0e8c1ad87f71c0d065e1d1835b1022065c65e830d01c603045c38c75244e1fdc8cc8e079c0e44c41ef82cd048219de37286770f3144c60de92b928e5381e1f383e1048244c4372419787460d6c18788110746023c07981970fe646fc4aa870b1c0d46fe1d1835b0fe60c3c8e380f31c0e4f2c4aa51998eb24af24c8c0c1132145ae56385e51591456e80a87d91b522b4419f8a9ea24b16642c984530b99437e37d8b2aa02b430c3ec47598e2a439a047c35b0122137426984d909be4de4047875907460c34860820b011a52cc1fe856f00aa115c9159015195e005486f90d521cf20ac60550df9062077c8ad83e0a02b10d41ad83a3061a430438a82530b961fd441883df07562c6c5948a6b8a8e29aa047c09109ba137c9bc8c1306b6023c117820b03fa3edc399876a9f6f1c4416c825c811f023c1c9809109ba304c269835b011a52cc1fe901508ae48ac076830b00aa288c6cb8fb70e22437a7dbd1250ed5365e1ad8715279a302a511d2192421023e04884dd1826137c269835b061e0c3486080e704160234a5983fd144615bc22b922b0dda1c4438a82530ed6172c3fd87f91b2e00540ef83dd0782023a6cbd0e1011f1f54718408d811a023a511c35b061a082c18780e72182024426e8c1309be134c39c94b307fa15bc02a843508ae48ac657801521ce1dac8b585b124421fec3fc8ebd14462c5c5908adb162a2b1458e8b1317ae022a511ca23152e2b2456f8fb71d59288e51185470b0231cc4d589b9103e38dc9724a2394462b1c56e83ad1b2d45ae04884dd18260d6c86084d32966137c2b7830f01ce0c3410583fd245601546578457002a439c3b587fb29f644963fc8e31222f1f54a4d949ca1cf38ec9cb85ca81230d6c75791f525e9023e048808f002938c65508b2d15a62ba458f863d0a8e38c451950bd900a18f45eb501586b60c3c93a806509ba15d2267c78700de1d3c3e184cf0ff6405439b50658e9e14c43df5047a3be0ef41f1501583f6427a7edc1e50b7a3a827e9c36b0b5a1fc27c1c7270b7244e402a916b04c53cb658785ed16593bae3c7878d002936d634486870a6617226d7c63d165d33ae418832107c131de2288a4a98c335b45ac4c33a92e005260bc34b1e89044e65085910b26044c08b948124552fbe3188e69030f0abc0c34bdb98663c8a013c5bd00a6009a5d7c5411cb52eb62628bdb12d529ae31e8c770989267ea6b85db046a2dac5d781c70665267601f80411a862862157c81b055e207a4c9c36718c1263e0b0894e92db1c8c64049619dd64d024a6c5411b5d23ee88c8ac4919f20dc3f848b586be30823eec4dd0add188e2068a8e8c1b0d3418745df96062c345618e350ef2007229ccdb50da512b628d8f3a836b17940d5cd3d030b2fbc6f4408b8e7638da025c4c90ab901167c9803b914a19aa014c5e50a82305a013c5332331007e16c87291c2d006e38881aa802b00543118fd2802b006c00a85df12d900764b5863d1e59006e00d8715004d006e00f801d003651b4013c1b52416007400f801b002a25b42d8899f0a7e16ec4c990e7004e06140c98a6b0c7a361a00ac4ad1326007400d801f21ce009c01d81850ef206d432f801b003a007c87384ad132600ec0c2920b0c6a009c0258045002a206c37686ef137214e49f98dcb126631cc2e088b50052263c68f912480771c4ca364015836a482c31a84ad1326197c363881b1372372c0148971002900a60da920b21ce007400f801b009601143e5853f0a8e267c4a685b50a721c7c4b087dd027e183200ac1b5241642f431a84ad003a006c00f88fb00520054045881b1f5226e44998c730b0600ec3698bad119e267245ac01501162f247ed865f21ce007400f801b0096011438f80670a72263c2da899f032642ec535403b9326197c0da920b21ce007400f801b00960114014803b002a022c347869727e61c7c29c85c10b6a263c4cf8d1f202a26745e48fda895b06d4905801d0036007c8738027095a41240c244ad8036007c23284ad036b06d438a801d003e006c88b801f23a6169400e801b116a439c2d4802712da264c28d819314d6411c27241b5a3a616944b6801d003e006c45a899f237e064c53585e50a820da40da91250b5a263c2d4899321ce009c0228f83223607fc6758dcd27e64ebc7ed82db20c9474e00e92c0a37f007400f801b0096022c37450e78116007c00e801b008a2f0e3938bc29d9b16d47664a47906644e245ac59f148d188e3ec87d50dda0ce400f801d0036011404590e7030a2d8c45a8622a1cf1bb419c801f003a006c022801501164984130802721ce3f6c19e8c3f1339364e31e87791b2546c621f8e4b134545de2b984db1bc945be21a8eac9a2b16e468a516ba9ca09927dcc5b31f71389e3088e26a2ab32a48168b2ea25b045c0899481008d43de2c781c914fd426e896881a933717942a0840d0aba303c4ac899aa10f1fec56e436590560d9282ec3630e2a1fb470f8e3b0b4a167c5788b2b16521fcc6facb0316462cbc25b8a5e92fb1fec5944749996a3e8c08b92148bb72dac22c82350e1619dca6b91b128da38246fa9404891315042f287d922de15821cdc357192502c61ad839a801f311c6078541220e20142ae828b0316132c677884f00c6) (q (ReplayFast.packedGroup 6 0x338230bc617064137766ee83e6904f1c9c413480b90162c0a9a7caf10a822bb299dc7f31bc5209e4138c4ca6670254049879c818f031c046411b957e53bc56c40478236011a906d20d1535424e8498b24a63716a43898453200214245eb52f583ca20e41f3516189be0a6470d876d0ee522162a3862d0bd240cc6a689ab134a31cc47e8037110a175a1d2cdfb074a4582931c2d124c54ba64548963125e2ef417ec2fd0ac5188e3118a90905b184c41652cb86c24db2963c66b296a199a960c831102d4af631a8aaca5430dac88d5273886a49ca94ad4ed250b20dc2e24d278c5a349a93ec3ff291149de3188f34a4e71ddc78a52698e42302a071c0e3011911e623c9272a45b030c187522381f200728c4c82b1d513c4e3a58f12a2ab1c54a1c4f978a0a072400a4f2fa9d224a2761c23524453a6e1aa922c99d320d489c4bdd9aaa43aa5e7c5b5236d0fe675e8d3c85631efc3e0852b07f20ac439b478b8f121e2c00a4bc9953e2b4458e89a382062eb2202c841080a2e424c8c7911d3520960e5801489db136c2b9440f81d606842b841f19e5e270a05dc68f080e103c01889710a82017c3bc89a311564e0440d81f1136e250c84785d5017613b476147df96823cd457a46038e2a1c841b186030fe62cfc6f185b1032616fc37687df1616378c2bc8c9d0746000a3efc579193a2bc45e78ac08c0716c42df865f06c60c5c3018df9048e26443ef46038e2a15e439085b1062e064c64e865f0e4e1bb41b1880118920ccc1d58247062203243f98cdb0c0620944dc893318e625c49f793eb1f2e1f7a301c63d19b627a45348b031656180c57849918af21c540c98c9d0cbe1c9c39088010cc22f241d580f90fe6264431e8cdb13d229a45818b2b0c072c9c3018b249323160c66d8bdc8fbf1f7c2bc8af3158216fc1b183a3222a0c34129824707be26445e44bcf951e1fdc56b863d1ca927ce4ad89591266311c6558ce9220d034e3fe836f06d21fdc70f89f30e42300463e89d114a22abc55c8abd15522a242a086311a7a256c4ac8933188e15848c48805220e034c8ec49f38fee0da43fe836f13e62bec5788aff15522bd42a0839301160c3c4d580c9126632aa4f9c23b24ae27cc69e8f69262627f45ab9239126626ac6e1880523b2441a4f9c54112b625644998c47128645546f48bcf2312201488385d714e227ca11dc631047612b292dcafb15fe2bd41418af6a4af2cac921cdf5164948f61d5935a83572d2457b81ab167948e657d8de9168148663bc9118973f2ac45cf8b14a42b18c46b340e581ca0232906c19316122c9c68e87f724dd34fe16d8d3e976f2edc5a6520b960a2c0c33f90d2a40f45ec8b651e7a796079a5c6c541220a15748c480d3019a2e328f0c783075e207283cc5e920f238da8dfc83927d146663fc91b30e6d3d4e34a8f52a21b109c8f350df889a0b1620c84948473005411c91e10f260b1282ec65322193e6622c8e078b2219445ebc59521ee16425c5d1bb240d29fe0dd8684939703bc30a8570932f51f453f44578e16471a120d0df164901263fd80490ff21c546058837032e023c1208755096e1c5439c8f8b2442032439786e3086a115c5818b1115b22c14561880508fb18c45eb4457896e115c2a08561125e24cc60189ab100a2bac59d8ad50c6228ca22bcb2f164a2c8c82e893f16250906024819706b60c345c582990ee901260248197011e1ce41d087570ff21c5460583cb24220e4c1c1835b0fda20dc25b82410b5201546cb81ff08ae12b482e875908fa202e3188b048eb318c457944ad966218c4592447da0ba10342a0855d126a24cc5d289ab1f1e201c37e8b5688af12dc22b847d100e26ac4d7893312be265c5198ac715962b042568541158512b65c08667174219fa23ecb5715fe2d145978b11036a2cea22bc9b9136e24cc623880722aa2c42120c4b7193a3af41208aa316422cec56a92e51f31090640389ab134a31cc601814708fa10d437187771ad901260cb808f0e7203143ac875700920e0c1c982410e2a302ca1c9305079648443fc8c9d1d7a12dc22b87770dc610d440592e5100e26ac4d2891318e6300c9b9847d946651fa22bc4b71d7a53ac22b847d16ae2bfc5a28b2f095a2cea23ecebd1ad9115e6b68b208483023c0cb87590eae1fe40628240849301742b24241849211f42a09117165901261ad93fd01be01248f1808c84772cac6fa8af0809301249fe80c9011e03140cb87590eae116422b823b0e5e1fe412087151395090664e8cff0dca00541208db10756272c9828ebd096e207c4dc89bd1266257ca6185610cfe199a4e5cc9d0493545c124847da22e2c3a124d117233101261ad80490f2246fc1864049a7fa037c04780c5032e1d643ab843306b61cbc37186eb0dda1c54119822f049209340248e07002a05544e581db07ce20ec2d3847d193a4a143ea9198a3a7094ca8e51bf8dc6091c375519996aa2d0c7968dcd15f920461de80148eb301b403583a101d249a43ba4197832e20443f9875890230e8c1ad82d9105e31d44aa819b27851d664088758a26348ac371940928bd381e11982491b62005265ecb1f003a2cb23acc35b032e0e8c3ac82351042484488a92af027a2da45c3c25307cd1d660478759170e1c2c376835b032e0e8c65e830d0192037c14c820b04a602343b793d52732) (ReplayFast.packedGroup 6 0x348c9448b371a22303c4ac892f12664de458e812914822c3495a8d9710562d5a6cbcc5d1f3e300c6e185f5000a0abc27a866b03662292691c83726f1344607b937910562d5c8aa8837166e2c7458689db1a222d0420689ff15f534469bc882b106e4a4c586915525122cdc5ab8b1d06361c1c2af893d12b237ba638c6350bea276c4978c0f1266300c4ac89ab103e0abc28a88091f6a143a01dc635125e303c4998c0309ea25646e18e01055e00ea5b3cb0d16562d5c59b85e914fa29044fe8c0f001e540a50dc45917ad0d661ac85ad1eaa2dc46388a1b16cd31c62d68b7108b63d540e5941897c30e841ee4b67a456163c70443c3839651ca0b8c71302e1061e58683c3153e2d9c38a872b0e422d240c98afb16821a3c59590bb0bca1504613935b15ce1fdc0c38b5687874f1c5868bb1165615042f285ad267a2d0432f9239125e309c8aa8b490d1e22a49ad82db15ce2b447a38b711eaa0f0c7f94bb18b5a4cf45bfc7f907b52d9e1b482eb161a197c54f80d522362d5c949895315f601540c38b2b03261ff457394b925f60b744d5901b11920ceca238ad103fe42b20c3ca4113fa18c485d892f181e24cc6018959135619ac88381d1071a061a4a9c3691c3d1e660c986b7018216c44fb83da8ce71c9c1b4919b106a0b642da8f83012e34da2bec59f1b910f6e10e80c10fea1dac1ed86ed0e56092c3fa935f1ac64aaca7a84931bce44bc2f18805135a36449558cdb26ed124e9558de319b6496c8158e5716910f6e1b487f5018208742498d63091e379c3f685b507b6496c4dc89710afa2d048248b3c8afb336c3f28b468a7710ec7fd4493818216c43f6448f8b3e31c21edc6352685087606087f50e2a03dc0d4859f0b6a16c402a821d1c76302c1b1925925561dac65783cf07b609940ff8215239e123c1c18393061615d41ff8b53092614ec40389a518062be451d86fd251114ee93d8acb15c20eb47164493967e3f3435a448f9b820854046830f239e03bc2b5807116fe14ec4a943db87ae2f8433b43cf99a60f3c908421d818203dc0d485b500aa167c38a836907aa08d438a80c10352167c2da80f700aa0da41ea822f043e38842478265043a09e43fa92ab0b6a2d4c55b83db169e2cfc37e8af887b716d457c8b4f0b3e16c42da8a7913f22cd454e8b1b159e124c31a81031cae15f46a1877f100a39b41ed85f910c9123e06081a90b3e1c542da80f700aa0da41ea821f1c420b1c55b8493091d163654b833b1591124e567833b1539123e2d88b350b3e1fd495585b5159e2a741ed8d4302062c6a1edc8d71b222be45a78d070dfa2cfa1eacd9507a90afe77586e68427517410e806f1d0903ce38a835701e506a61b490f081ef16e480c40c18182064c8aa80f682e34c6c5ff40f7832603044ff87f5018238840c98715260a2d4c59f8b4f27e251dc58540c19c420302079d0ad057e334a060c0f303261c541b48171056e084c0d480c104ca51a402a80150cae4002060c369004203040c98715043a01ac07b8e1f00aa32bc85a8014856f20dc627421386d203040c987150ffa1fd4a7d82b6835303cc0c987150caa116c90d848e82e30da41668213106e0f6c1e780f30182064c38a87fd0fea11ec15b90f10352123ca2f80150b1a05c40e6448f8fea2b3c5a992ab03261ff422d85010dc619cc3bb85e10bc64b8464842b789264a9c5a94213989e064a079c1930e2a03cc15b8213106e313215bc0250e2a48ac9cb945b0dd208d444942138fea064c955871528d64aac3718777253103ce0c98715011a53541178bb10dca1e6415b80f306d2515a079c1930e2a535411786e50f320adc02a836904c503060c987151c7644d41b180c11a4603cca3e81a928be1714243844d24b20232079c0c101e61fd40c98e3b0e2a348c1b187fd1a2217849048b67004a53ec18792750706136c898849281e7064c71d87150426123c03680f316cd344606080c31a222d9e5b3808c9a23030c0608d2303261c541b18e3b0ffa1fd401294fb061e34441c18095092648aca2f4d2383261c54978448f8956084a060c1930e2a302c41b8193091e3e2c0608821019244d43fa8e3b25560d8c3fe8d231c3e365c4998b0b27e241aa6cbc9ab137228ec9b0928e9a471fd495585c516a6348c4d593609a471fd45a992ab0ffa2cd469189b7188e46745854d23947618ac5858599086a3f62247c7f5032638ec38a8c0b091e4aac1b187fd07060c2c1eb83cb2422124c70f805516a6098c403821f1356269446a8bed159e2b94705912702b2348a249d2bf2695123e9cf8193226a1c5460587f51c761dac95583630ffa4a446fc83110706208406480c3033a01c441b8d9728d20f2c1ec8055090e124c70f848f269618ac94781cd100e00544d584a71266138428585e30eee530c6488635158a0eb456d534ba69628ea9cfc06f042a47d494850b187ce0f7c0de90b0a7170d5c8784b6786c62d9a109d38b292a084a9cbc4590dc54e2e28187992816024ca45537da8fa196a9bcc36d090949de33789b31a3d1f7e2f2927684771b1c32f84b724b608eca1b87dea6e70eb47eb462399ca15743118a98a0e342ec2a09070a6cb2c2c59a8a9d165242ec55b4f2995362c9c5998f29156936e61178bd491274d943cc80951b7104e64498138a6db1fcc572535b85ba24a26d5c43f1b56))) (q (q (ReplayFast.packedGroup 6 0x26ac4d28b391192300c23084c514662a8458f862b0b4e34c490743fb8dda0ce41fd836715410fee1b78fef0ff22cb43f98b59161e04a47188a5708a611649228aba814b1bb45aa8d2915fa534c37b8b4b14361cd442180a51e6253ec2838f1f06aa4b0c1fd86db0e5e19dca3891af066d1cd67e68ad3075a1cd421a8d2684232e2c10880e09a4f2c7c5a887f914d62cb239acfcd075a0b8c58f836f0dd21b8c927821f0eee34e45c28339137226dc8e388d5188e2aec7458aa116a21fcc3fc872f0e6a2d6435f8d5d25aa085c07091ff1d6d286e5aa8d2915fa534c7e68b510dda1fcc3fc8b59165a286c2cd8b391d6e18c428d8d3d201e255c55d8c03238e28cc9d14a1b8dda1bdc5a581fd0ff22cb43f98b5919fe286c2ca859308b2483c32981c503962ce40638d27011a2b4c9b98aba9437286c90b949e94370254399ca1b023907f6106822f0d7e1ccc0fe4d298dda2d446948b1f0b3a46dc5ad8be51b8a2ffc833c1c9242d34a65a887f9165a1fcc5ac86ed1f9a0dbc5aa85791a5246dc21385b70b5e1b047188eb720aa2d2c90c89b7188e086496a505599021cbca6b5023808e04940634d2996a21fe4596863d0fe62d643768fcd06de2d545a18b5b0e763fbc5698d29217a02442f18eb7084616bc2b74fef869e53ea7e6cae90ff62d42798cb4b0dda02943744dab8a6e13ec32885909a4f1bdc2ed8b4a99db1a3c6d54ca59676146c5ab40d38cbe034a64fc5532a052f861419054979315e4798477b8fa6445a29cc68f0a711cfe1ed92a482eb0b8c7f740499c7601220b5c6ef0e7d039e377877a811b039c046416782d60232092c1670119047e08f808c81bb037404640e181c2023206fc0df011903d60ba808c815b02b40464023804603d2010c0210249049e0108126976f2a4454a910715452dce8bd910691af083412d825d0e460152310c35b17c1177e0298b7282371fe43ab87550ea61d2c39c8a671f9a4204310811b169a2cbc5888b21284618f488c89b918e64d647928afe82371c849828f25023620dc9b5411b8bbe20dc08d45df9612177c580411b8e42235c08d8b131526481c06a8aac82370eac64e836903c60f841c191df100e26ac4648c7302363cc41d6863d158d235e5e48ca511ae2a4c5478a9b04b22a5246bc0d5240e2c9c5898ac715e21de467682db06762e8c37b843f0a1a327c46b462186d212dc3108ff3176e2c449968d26976f3fcc83388052046269454d8a951526300c90c46219d7a12dc64e8129176e20144d28c030c422c346bc8b08976f4fe45ca8bb68c433af44d58621126604aca3250819f9a1c8453387f90ea61d2ca1c906b21022af45978b1116762a8c85d892f180642b67df8bb6a1031ce43a587530ff2299c7e6906b096e1c84a1c8805135626b44d789331b22257c1b48ea524163d8c840910501aa3e9c1e88ab0a1032cac5938b2315e21de48b3506b8e4230327e6c721091e3e0c3ab87550e963f347c187f90ea61d2c39c8edb20cf419c5a48b2b15f62c7459b80391ca638da833cebd20ce3ff42f48e37134a26bc601895f0cce146c6bc8af6a0cf2c8c599901995e6410458a50018ff64c9a7fecb2b164e2bc48248b129fe7061c54f4f63951e2a5c77d8f62994b2abc7d38ca5155518864d289af1806257c33586209fb317b468e4fcd906e18542d88f8b83c6419a693cb4d165e2cec5908d2715fd118e01284629f071c7c5e74f31a63a4c642c18ce102062a3a77dca970c622a5276dcb5716422d34597904115fd2f265e48b2a9c972d8c5a64ce58bea3392704c9331192159c7988d3e9bf32f4454d4defa5ca4b6242ec77916764a3c5908aff1db6392c42e4d9795ae2b7c8248ada82db05b40464d2996b22aec5748ad3075a0e1c7164d118a7e13d25b3c1e50b7a1a12442c7cb100a1554356429589be0f841ef819b052a01c211dc28b1da108168bf87d50dda0a74a6941978e16065c82f41a195f6061c5aa8e031691061e0948d1116923cac57d81a103262cac0c385ad0b7e2c7459b843f0c7e24f478c8b66830f3c6468881a103262cac7958afb1692081449e818700722c720c3c187287108166078d110342064c5958b0d16ae17b42a0812914fa29044fe8884830f2d5c68881a103262cac5868f2b15f62d24094836b1b2e34a458e8119108e2b9c8408b370e42064c5958631161a2bec3768b570bda15045a48a7d13fa2d0491c823b0d1e4e242068797030e24cc1738dd70e8e370c1024d9795a234440d0819316562c345ab85ed0a823cac57d8b49025229f452089fd1a522c748a78ae705c60eb46cb90dd166e18c440f89b9136e24cc4424d97a5f61c844d58ffd168134a62f68a7d148227f421f863d19f2318c007893c910b003c2b04491906e3d9a12cc63d1a5213120d0cd9d0341093607692c8834316e46888b4906d613b45ab91a5049a01ac07581e10ae2055c30791bb034209645958b3727ca124455c83ab1fae453c9a644ed86d616e4610424d86d616e412680ed229613b48a1424d957209345ab8d11210a2cdc4428d971b831fe45954d97a10a2cdc55c8d1116924dcc6cb488596ae0f6c9558cdb16560f462f49214849b2b445018b371df63cac688836b0252221458e811907a20934199488596ae2d2457d8b410de6124c3fc87fb165622145734d978ff64d32688c0f722aa) (ReplayFast.packedGroup 6 0x1ad2467c4db08592336644878121f5224e3c08bf88dcb1c4416c913b0f8620e47ee46a383ca20e44c941f584d607d22adc6a30ab513be0d9881e89971c4c6a943c786ae267a09ac353119d00a60148abf08f6132a014c029026a0f1c56c84cb0e262b5c3838ae1081a1bb47108ae70dca1f2c2a08b77199504d61e38ad9099600a43898ad70e0e2b847108ae70dca2b946e684ee805300a44498c0a80530f1c56c8bc7151a00a456d92cd062e4ab437284cb0d8e296450e8aa71d76035419d8ce7125e24e45c48c5d1132212c6a190af1f5604d469f81e921f221ca449cbc700524b3456d8e21078e2b64372882b106e2bac56f8f9f127a311c2af8d268053132c0b8802915c22f1c5468e21078e2b643728ad711262a9c06a8db712660da44d5911b1a4e2baa449ce2115ce0f1c56c86e521ba439c56f8a5f15d500a6014918915d500a653384cb00521ba410f86e30eee0da45e38e21181a512402a8caf15be2b9c56b851b151a0c5c1e38ad90dca2a9c75d80d5067634e480d83ab0706233435f8bb30e5e224a466c1ff23a634fc1ee88cd039e3582014c4cb178e3034a248adf151a0c5c1e38ad908b22ecc0ff8219154e3aec19d8029222d2f7e2af8958978f2f1c9508aea978f2f1c5708e2115ce0dac1e38ad90dca132c4ff8c7d15ae450456d4bc79c422b9c1e38ad90dca132c98289ff06d62b7c56b8c7d0a362b6c505c55f12b237aa29dc5b1178d0f1e9b68d1718ca1b942658aeb1c921c1c1e38ae710b62b7c1b48a07188a2b5c56d853b0a3637aca6b89570eee282a42dc5b110b50f1e2658e490e0e319441a8fcb17be30f42d883c69c9345545758d1718ca132c1b4871521e2281c2d8859f15ae01541ea82350a75345e07b84ca98cb132c07b83630996281c56b8e3b15ce392456f851b151a319455f86e50e2a44d42cf8adb1bd618d44ad895718e6300c68b8eac9c93365c2654c6589960d3450380f700aa1c541e794ec8043071c01046e58dca20dc6324d978b6244d2632c4cb18ca2b6437285b10e2a1f9a1e3c4cb0e1a16e45728f75078e427a372ccdd15be17a488b453b957e4b3456d8adf0c6a2a344ec8a59143a2a9c75d833b0dca342c4dc89b7137a23546398c4712be42bc2c38cb10a751b9626587770dc61b941e3c435043e0f1a665d0b515d5021e2b18087026d319666e85ed222d2e563228c648997365c56c819315ba392426547df99ce2e5490c44cb9f9a1f7c7c683691b2e2b642658a8d15be332c7e687df03262b745718ea515b63af4821921889973f343ef871f260a132c56f4ccb8fbe2b9c99c8fcd1f961f7c8f88abf1b2e2b64546819315ba209c57585ed1f9a1f7c665871f15b62e745ec8aa69c9317b466e47df95ae365c56c819315ba15047e68ae30fbe2b9c41387191f962bac55f85ed22e630349828adb259a10fc2c2893d181e34641ff8e48a2e73f343ef8ae71f96365c0c98add15b220d438c8adf09962a3405387e9154e3aec19c802903fe3c4c572516783fe34fa3efcad71f9a1f7c9818ade8fbf2b8c6cb8ad903261f7c56e514d8b7245328aace2115cd365e1b49155106a3f343908c4515b645546cb883715bd365e7e689c10af22b9c6cb8ae2a2ab35c47e6514f8bd234863168d21138544c62d8919aa22f4cd456e4fcd9c423f3457150cd8c6217942a086ef243226e449980bb0ab93f369a68cdc9c8b18b42f681410115132e1b58e8315c62b9c7e68ad903262b742f2836b0ef218c479a881b15ae26e44db8e451266311c4a1882b09962baa6cbc65f1b2d42d63fa8adc9f9b2b8c2dc836b1f9a466c56e8ae70c621de440d89b912e2324c5738779269a2bac415929b1c8e52b283bc7210d7d3f3657181930b721fd48cd8aeb1b3a4d322acc2010ab20bca1a8c1e506a20f92798cc031c013a2e22d859099bb2b94277c7f315d5132e4ec85410bca1584404818b0aba20142658a59051633bc66e889b0baa0fb42774e49a08a2b92718c4131c92147a277c5410bae175427781630102128a665c63115be471431e8ada8ecb0b642998729003e1f243a6875d0eca31d466591bf03c614247c083e3058600526eacc830eba0c847bd8817042e37ea6aecbb507424b2a694c0c9018d2e4e85190cd1725349e6ea880490eb09ac43a4cb58c7645ca617c70b053a45fa007cc0f001e44125ffc2e1019e0c0a2acc7cb0f9e1562202cfa10d5e1ab4100840494372b2c37d8ad08db706c40db82088d37460c83b92e28cf713743b8464183be1a2205fc08f20bd02963768fcd014a2c3c05f8b4329a62d6c3208b1f0cf63fbc569467b85c60eb483f915d098a1a6c4db8b51188e1fcc8b68b588c83114c5ff922f17aa0fec3bb8ad3043e2ce417183ad170a34e44dc89bd11aa257c89380f9196a1664550862b132e04bc617867b0cd50fee22985a31c0d02fe0528b0f1f9a0dbc5008a4516aa2a041fd8b4b0ef21bdc57e8b510fe61fe45ac8b2d1e5a150439a8abb0db60b741c389ab135e33646b6919f11562b4c32083ab0d2a1a5c1a78fe10662210407c80be8e6b0d6c0df43fb814a1bb47e6836f07f61ba43718b6b043e1ddc5698b8505c60eb44db8d39188e0ce48e38b510db71fcc3fc8b591e5a4b521fdc0a5161e1bb47e6836f16a21fcc3fc8cff03fa2d645968f2d1fde2b4c1d683fb238e2aec96a838726e6)) (q (ReplayFast.packedGroup 6 0xfc6350908a87df0fbc1f8513f85a220e40f292f507ca019490f4f4388263d0c223462f883244fc2b945138a2618bc3334385870a253a937c69324b30b9c454524f846a097214bc297033a01c2922c7f9017d424e8498a991596442458b49678e8a259c2bd523b85062cba91cc2830e7649bc402522b9ac612b491586311f7e0a0c593522b965618c459b521b9fe62c345958ad11fb22c7290acc8722d945a62968425093d3eb668c83ff0cce3eb480150a5937a257c4dc8c731266346462f90a507d62e5c8b48ee6a4132e7c58251c58ff23af28dfc505283145be0148f3d870e406a780c0c90c1938163fd802894e729cc3d54101a83e2cf207ec10101fa2dea6c5c82b06be0e8c1ef83e7037a0f340f34bb38aba0ffc8ca4a3f9e02400a4fcc5b5247502fe5a78cdb017e27e407b8b0a93f302fc8df836d18fa02fc1b68cdb163643c42a980bf238a2d4c8df85c10b7e2be459a93f10a36297c6f58bdf167d02fe4fc8b0b017e2cd48e28b53147e17b4594930307b528fe4fc8b0b017e2cd48e28b5319b646fc1b488371e4a46143f88b3f0b4a51da4fcc0bf166a46fc42d42b58a8e2c6a05fd1c516a6197c05f8ab713f2256c4ac89331226311c5d982b5100a460c68b8a3e856b47145a98cdb0eee1ce415a87a30f42465478a8d8b07fe10d42368af897672d4c9f893650ffa4b3a4fcd1c516a602fc55b8a9d0cbe1df43bf8cdb13f22c2c9f880d5196a11ec56782db0676406c5d9838f071a1d04a214bb3a40e33cc70249f9817e2adc54e865f238a2d4c53c89f9147a1df43bf8cdb237e1ddc1b4848f140e2c6c57c8f3d0c6a37ac7fd8a3f19620f6c91089ab1e2a2b3c639916e817f2a748e28b5319b646fc3bb92091e7a48548698b2907b6304c78a821907ee02fc5d95215953a336c8df920900aa302c1af83cf159e256c4ab8c73180648542478b1b0c6a438c51d8b2918020f6a90aca790efe28f43be91c516a62a7466d91bf24120154605835f079e2b3c4ab8c031cd221bc4ac8c470fda0bac32f89f916164fc42e2904f01a600a2904d1bf06be1fb432f91c516a616a42da8b1b16164fc48e9895b12b224cc623931724fa46728e9c6351bd619ac3d1812b135646728e7c4351cc147168d08cda88bb2594607845d0d6147062f29238a37f1c5466d4f278bd220143188f268fdf16c43f787eca35f0e1c23051958e0e1af28bdc51b21a545262cf85a50e5a16942cf87f91b4908166a58f570a0a2f1c7a241a1830e2d5410281a098b31c5c66947ad8232289c7ab89490ca2005210dc3110436316418742a58f4e1eb414082a510c9444e06d800d27bd425e081843520db45248934fcd8bd2444a63fcb2b1fe642ec55c4be7906e12442d28c7f212e16543298be722f647047e64be78b4a2f9a63fc5a50fd630f4836835718fd41b62d2906c98ff30f424891950e2a31fa8cac5a5187a4374248871501e145ee2d290970b2a194c8e0940f085a15ca8aac07123761a0c26a856ea2630b0c96b511783be0052706c68f081a30a6614935a9b3f2b3c3f98ad49ae7087c6cf4b8d8bda2e32665ca9501aa2c0a637caa716cb1fec55b4a739ae64462007c5ed001d0b1622582c4944f194c53942ad8daa0ab436847ef84964d7a00bca2722f62d4441a801722722b3a00bd1170fde2be48bd8b5122622d942cf8b1b087e16e402a8a9d002e2adc6378a271a4a087c5e14b65a2f62d448cd8a268fdf45ec5a891311d9a289a00bd13122f62d44513835f002e2be42da87ee802f445c513917b16a244c42be8b1b06be31bc41a8e0d16ca31cc4dc9155203a1fc456785b11c02005c1578b351b86332a8aaca2722f61c9c5a84b65944e45ec5a891310afa2c6c63791170e7233848aa8547153a2ca48a685b904962d928aad117144e45ec5a891310afa2c6c21f8c6f22aa3ab45675155a2f62d446748a26a26345ec5a891311c56289a898cb0b22f62d4415a8193165217b46378a270e7244c459a88350e4e0da416c915522761f240e787770a1a19a2898d17b16a2289c792868098df289c8bd8b51056a31bc0c98b290c6218f459a8b1b1d9e43743404c6f944e45ec5a88c6f22622cd2637d17b16a2289c41a82b50e7218c431a8b2916363d9c6378c3d0b3e092c6e480f0a2f7445ca6687d4a2e703840a950a78896106485351638b56014ca5e8d2f03b63d5475a8014a2ab0b6489d879d05860f92896c83905b214cc8b15117856a2d1a837d1bb20dd43ee6f48b3e9a2f1ff401442b5856a43ec5a842b5856a345a753ceeb0dc6116c74fc9810029345e5678e9f1a2e1f6455b8af9067e031454e4e9f9d4e2b3a706c745167d3816702802898ef19443298014856b289c74f82b51a2e2d4261fc78d18ed0ad657c8a270e720d3c11a91d50e1e383461f81c7002a3bac15a9417292e120c3e144a5812243841a78c311ba2048408f801508aa1074252479d8f823a4c3ce50fb9c42289a7e6c6111bc92fc641c8eeb17e23f3285ac8390ca2194c7e6ceeb002a0b443e04fab84163eda6a9c3551aa53e362ca8591022e265a745c4d70a69392622c845b2259358677587c29aa7046461f4d2785b21f0a68bce8d167d332e59f874728853196323919497f320d477f4bc7877e0f0400a4ae7896e2e6a546c83923ea0f841ef81e305ae01c239ec59b1d151ad6677873d0406) (ReplayFast.packedGroup 6 0x92c8068a01161e3f7c45b889b23163bfc1c38809230623a461182dd1f723cb4182500d9dfe3dc662391830e7632c41c3880911d23dc47dc818325da0a9c0f590fd11753ee60178c4723061cec1c38809099a32c410888e905ba213c4358a37114222c445e8947040e0a9c05e81eb263d357e623918b070e20248c188e905ba155c067894702ca06bc6af4f71988e0e1c4049183099a32c410888e918460b746ec8305068200b40c6884f10d6228444188bd22263cb62ab80cf128e357c0f9c3af076207cca6e4d5fa5c64aec6af81f29dff311c1c3824b1012460c2668cb1042223a461182dd0b9e441c2f88f2d13c22894427886b10ce220c45e8c371bb20c141a09112986f311c1c388090be2460c266821111d20b7461b8efe9e9b04249714f1f9656441c58642a7870e0b741bc92ed054e042277fca37128d3b062f190c51e59374e1ef926b03312dee5228a0116f5370638e913a99971c7416c834f04c930de2e881b903d64bb251bc28924260fc21e1d47d078516361b48c928497092c41b8ccb091b16c4246424b9996308c1c38c37049620d451b8dd90e4e44e48a6858c849730dc62391830e72092c38c8f4d186e092c1c38c2305ba0c140168699188e20248c184cd1cda2fec3cf821111d225ec7f183ad1b821fe49434dc19f962b1a125cc47070e20242f19183099a1ce47368bfb186e1e7c665821111d2308c16e8dc1164a27c441a897b05123f8c18283ad01922b2c2ba824b17e537066239183070e20242668e6d17f630dc6658211063a19944f4886b109e20d445e88831b8228de0ff8a369b83154c4748c23070e0b746ec830522260cec89c8ac69b770cec6dd8a32986f311c1c38c370d324bdc94b8b3717f637026b4c1091abf01fc0b24c37988e0e1c4049183099a1ce466585530422308c16e8c371abe2ccc4f68b31166e3e0c6588af30e42123c35f8b1503fe0c140c690410c01357e61b8d5f070e311c5fd8d69200a2caa6b4c387188e2fec6658d69200e2c9a6b4cf830e42123c7fe87f915f2412458d4d5f988e0e1c5fd8d68986f311c1c38ccb1abe2fec61b8d698d9e2c9261bc387188e460c39c8c230e0e1afc0ff8dd9186e3fcc910833b15a130de66583871846311c8c187390e0e1afc0ff8dd9067230dc16e8305005a3e0c40485fb17f613342a9821111d232c4827884f116e220c889833b1ad248845674d698e0e46542108f1f046a1fe45634d5f988e460c39c8c23070e2cc438386bf234a07fc54b8dd9067611ec5644ccb8d42311c66583871002357a665c6a1138b0adc0c946a1988e3b041b48c471ad2332c41b8387230a374c97b8eff188e0e1c58689c513fa29042f686a11019374e6239107160d332e41b8c23188e332c1b59305230a1c3459292f71655332e1c382dd19960c0419c84849ad308446118c471ad2374c5818b25164e3b0441b8f71152a46bc9b58ac69ee320dc4f48b031df24c147b38ac70e3232747788b2a9d83200425b8d4c9ba735a462383871ba62c1c4008809260612da6e9cc47070e441a6b4cc47070e35a45849107164d1a863a28747042223a4611838705ba3b8c17986910d423bcc4a78fb122c935a662382dd05061a3c4a38c9d138a2cac8cd91491a9927166238541161a353464e9149233508461088a811c42271251bd19b0e4e0da416c85b90b6a51524e2c211150228dc5308c47138a295453e8a3714c208445408c23188e460c39c873b14e235a45e081ff20ed35a619d8d9d149928261418c9314e127161c38a0314da2fec42ad00d14d10846611838705ba2154064805b00ae01d403b805900e60844a208305040228244e288e9188e460c40480170d42251c3fc8a690ba206e4691c8bb129d215602d805700ea01dc02c80730422510451b8a61188e0e1c42a8a6917f629b46918339068229340f285b31cfa3a3452e4d23870e311c42a8a6917f629b4611805b00ae01d403b805900e60844a208a3714c20b745e08d23128e151c6b48a649a471a848c14a738e2244ea42ac2110ccb311c8c187f9002d084651b8a611846311c1c382dd14e629a48c188090e72178c1088a6d0cca21548c68bc090ab15c403b807500e6016c04f80570146016419e834114aa29346e985a114ba29946178635141e19bc37c885527591996064918d06090846623838714e620242f191830e7228dc5308a690fa6348c1a08a4d254a16cc7dc93d904221992691cc4723061ce46914d69a0f643125d3c739230529ce6239183146e298439c8ec10bd229b45d38a731a47308c5e081ff1ad21afa539ca7d014201dc03a807300b6015c0518059067a0d0452a8a4d12da16cc52e8701185e283c3bc8a730f5a29925d3cba7067a0d0452a8a4d0e3a0b6441c83511d262f1a5d3ca3714c2308c5e08ba703fe10a421092db0d7d28de6238d4d184617d42f68a6d14d228dc540855303263dc46918a4c9ee3154c0c991af08f6295251bc5ed14d217d45368c23070e0b745e88a4d1ee214fc2ab8a65060228dc19e8a549ee30b741c385ed188e460c39c87d314d2308c607894724ea033c18281ff0d4229c49528f710d8949d616e8947188e460c03a807300ae23a493a889f117605940f992eca4eb0b744a38a09138a01646118387115e0fc46ec833d14aa49d4422869705e6422a93ac6910d2a422e5388c2f14e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92c4748c23188e0e1c16e8809016a00342fd85f10306398c1bc83ab05b207cc1798b23254a2a0c0d08207a98a1f52006cc4723060e1c40484cd00220a24017821111d20b74427886b114222f41038a37128e09ec221827f001a07ac1bb837b0762059213fc011188e460c144838710121334108802f10d622f442788a111d20b744a780bd02ca01fc0d78f4c84f7001c03c800914622feca794207802200bc6239183070e202426682890422213c4508cef016a02cc47482dd0cbe20e40f28a37128e264c1d592e3257607ac05e85d10c02059403c8f6a816b0a9c52084431656092c6239183070e004405a86990d9d02d6595873903fe2d0495286be81670a9c12580b316aa2f4454f40b3988e0e1c05980b5040e09ec5fd8a31088509ee5e88a94840f092c62391830e7200440ff92a50d7e199205acc47049602cc8c183871012133400882890e7200bc0ff821111d20b745508eb71672173c95291011cda2c3c43588bd146e0b644a380b515a60d3c13280551f822d0c5a8820107e2253a05ac011005e311c8c18387101213341448211109e228412588e905d60dbc70580bd02ca02d436d8dba83430d3c92740b384961ebc550827f03422004175836f01662b4c19d8206816720e41a780b2840f1ebc1258aa118460e1c16e830101aa42ac7328a4504fe068432f8011005e08444748c4715a6382c1d692e303d609ec3eb880d1092219c30088af108a17441038691128d2126623838705ba08441258011034209fc3d78c2315423994855830101aa2c3c4748ad31c160eb497181eb04f61f5c40685e3019212ec2f78849113e22ec6b44849948a00bc4578845040e0fa434c91bc8faf0b64522883903fe1ce489d912d00aa097c53b81a50fae1d1435f8b428faf00bc4278867146e228442289470a9a05923d7c27f0342308c623838710020dbc40487d71cc61eba3ebc83905d60ce405993068f5f0b741088011005e311c1c388092306133451b8947051221ac45e865f11d2308c18085570c02110c2e88009129d09fe13f87ae88870044623918305120e1c40484cd005e084422147af8dda0044017824b042223a44b2838705ba29149528b2d0e3a1ca43888b4315fa2d2c10182011ea61a3c4a388f503723bcc69141a1907214ac0d0827f0496025462391830e722d443c582d90f8909fe008802f049608446238387230620242668289254a09fc5088a95088717c461b886684ff1bb41a087d6834320e462391830e720b64749418d83ca011c97a40b385b22f1c1f28dd303be44b400a8055282d011e2958e930f8e3a5403287ae8023308c16e8387060a00b41538211188e460c40484cd031a004434c897b18460b741c38305188e20240c691831bb223a413f8fe306f606bc05780470bda511c0b2889f11c202cc1d683428167308c16e8387060a311c404818d11d2460c13f837b015e3f8c0d780470bda05940eb94470bea154c1d580b303423764108880103e6110c54e87f9176d110e1d584430bea154c1d58801166a28c44f78fe126123d1c7d4931083e70cf4424404798460b741c3830511d2311c8c1827f06f602bc0ac8fe3035e0eac0088809031a1ce40d080c91bb220040f9833d0682036c43e889b02ca173c5fd804710932b243519306808f011c54884b708870b64179c83906a1011e38e836f0d7e1af41068421018e4dbc0238a97153a1e2c41c82b083e7308c16e8387060a23a4623918304fe0dec0578fe3101206346ec824b161e0eb40f980db10fe237c1a141f38342311c8c187390022092c5a88d8905ba23a47f183ad15a60ebc6118387060a09fc1bd80af02b206bc05980c91bb20ce4108812900aa332c38e89ef041a1af4a0b8b4b0842251c34b869516f6031c2718047002902ce0088c2305ba0e1c1828c47101206348c18dd9054e092c10888e90aae02cc0f9827f1fc60dec0d785d102ca227c44080db068241fa0f9c699031a1334016897a8023308c16e8387060a311c404818d0bc6460c26681a1019200b46ec824b042223a400b81f30aae02cc17980db06820cec0968a4516862c3c569831d13de21ac5a588bd07e20de4976894f1e0e00440f787810886173c75b90c51979110e3c08cef0f96180443d8a53088626e44b886d887e3174483a42f3988e0e1c4049183099a084447482dd10fa220c44d884f04fe3f8c1bd83b10ba205920f9cc2305ba0e1c1828c47101206348c184cd005a37641258211128e07cc1a080cb148a2d0c86c93a083e70b744a38c472306005c6118387060a20240c684cd034200b46ec82a70496084447482eb05e62d0c51a897b25ba09fc7f189ef06f62cf405786970d2a212442688a1110622f40f9910701b50bce6238387101206348c184cd005a084447482dd063a0bcc427886b1142220c45e9113129e17b46af41a1854e0e1c6118dd904962d541a08a9f067a2b4416e8305188e20242f180c903420e1c62382a71e3e0a9c80241a18ae216dc0d042a7849608444748c23188e0e1c16e9183101232c439c84cd0e763bfc2a98f2d0b9e17c41538dd9060a00b40648b91109e21ac44188bd22260d040968a4516863adc4b68ec115fa2c7c2a38d851fc22eb2153cf2d11d2311c1c38cb11012460c26682110be200bc43588bd054e174445882dd07e2251a796cf71049641fa77fcc470422) (q (ReplayFast.packedGroup 6 0x29544ad89591a4224cc6238a5d23de298440490bb193e0e0c7808a50814311fc09484d1150a01cc03a805900ee015c02d8139141e0fc4532800d150218f405085b10b76298452e80550bda10fc8208b9b18c629f453880d510664dac9d78a50890b00345e28a808143003454080a1090a2f1453e40a1801a2a043768727014111fe2688a8500e601d402c807700ae016c09c8a0f001a2a04526836d08fe29b42df8bb9141229f223fc3f114ca00345408139149a1fc40c98a690c7a29842688a850bda01cc03a805900ee015c02d8a0f013e028c7558d2112b629744998c730e56170402989db08fe400a050c0a114f91fc60068a810b720db42688a8500e601d402c807700ae016c09c8a0f10aa1fc46568721099921560068a810b720db42688a8507e22994039807500b201dc02b805b0272283c8cd883714fa29b4141904914e2270452e40a187e22994039807500b201dc02b805b0272283c05080a31b2512161f88a6500e601d402c807700ae016c09c8a0f001a2a04792904114b90fc60068a8100e601d402c807700ae016c09c8a0f07e22a1424285a52606466c266d441050629f2242c3f1150a00345408369090a29f4393919b106a3f4c2d48ea900aa0682242ca6d001a2a04039807500b201dc02b805b0272283c05082830ef229c47528c9314ba13344c6910287e30034540836900ee01d4039805b00ae0164413918902461fd46108e1f14fa51045308a690b4a29744cd8a6c8273220c532813914a21214536887f0756484452a8a79075a0fc2242c00d150204e452887151812220c2df85bb0b624a5209cc00d150204e452a8357090a20dc0068a81027229544418a6514da48f443f41399106299442a8a85001a2a0438a809d013e0da444680f710b643c452684cd02060cec09c895a911b220c5328855150a0034540871514c2223453487fd14b2092c1c383ad136e2e6464d8a4d260a29b2446c88314ca2154542800d15021c5404f80a30bda18f468e8a4d260a29b4755866912b61ddc6398e3d1cc1220e0068a810e2a220c6068a6c91072154542800d15021c5432f836908f6311452a8a610bea220c26685ad0b52256c4ac8a4d14ba2324623919d0e72388453e8a5f14e2417c35f916714a1220e00681a9150121560068a810e2a215488d487f813e028c31a8e87000921560068369150120b63ae83211059213e2958014909b184484847d785b21f5a424c05306ce07947ed91510392071c83782d327cd1d9689687650ec60c823ebc367232d1d9e0758b8a876f07941a785bd0e463f6c0298e7d284e04548b48071033a067ca8480150a4e3ad45b3400d801a1f620dfc349037d0a2610c86ce801b003453e828914a20cf44248a548513003453e8da914e2086419c87d50dda1d9a006c2890fae29441a08a4d067a29540068a85105e0b6419c807700ea01cc02d805700b21f5437683b714ba014ca5e8c59141e340c53887f30eba1e721dbc6ed105e0b642328e8d0df229c453a875d23ee02e66688e84801b1f5c528833d14aa0d04526828914da0ce40068635109e29945308c790bea29641c3884c801b0a2453687d714a2027c051866f067a29541a08a4d067201dc03a807300b6015c02c895b12b2255c639800d1806296440f881b132a31e41db8a0f14ca23e444687d50d9602e2427c62b0c6a404a426c09f014640d440447d785b20ce43eb8a4d067e29544268a75046a288c3888cd323aa0152426c33905121f5c526833f14aa21345428a6d109e17a442a484f851229b419c93b112b2311c681880914e20e0c5fe484d85b244541d1882f13a60f9c1e0921c8faf031452e884d23ea1f5437f87d714e20864965484d818a297403687d50faf1bb437f8a710eda417a144c7d714aa0cf419f8a51149a079442682d910721a8c14483ab070647d41d183930a622a1442786890c56072c716948f0789213e2f184df1afa467a426ca7d018a351452e47d78fae29341a08a51109a01dc03a807300b6015c02c82d91072213c3ea86ed10fe283c3788a710432320c958487f8f1a288a43dc71d1905213e16c801f14ba01543ea86ed0df2335453a47d78fae213653e88498faa1bec37a908a8faf0ce43d7c2d910721a8c5e389a703191b6e07689eb042a47fa367c3a3255d19963d587f3017d13463f984d08c6715044f94625883215ba268c05900ee016c03a805700e6510a266ca6d26264ec431a914914c9110e3fd81fa886f1d2c7fb840f8f0e1fe439b84d123663dd21f8c7fb14b10dee22c86eb0b22419c2ca43798dd6485c19942f3945a446451442a785460b22149cb2f1cc22c82144c35d25e909fe1ad88c684f70b4c038421381aa3832108d41d0fba1dd20f5c36d01da43048a191c30ae6103c31241a186d220d416c8727178637c413281f7042502d621f810306762e2462e8d4319ea10dc9d5863327ed02ce30a8bb4805f16cc2d3935c80230034059801111d2311c1c38809016a068497181eb188e460c1c38809099a0044144802f0422219c1258a4505ba28dc61b827f128d0686008802f188e460c1c38809099a0a2410880b3001a02d442788e3110604a461182dd075a28dc1a18301128e155c9e240b584960a9c5aa88e918460e1c40082dd05d60dbc0bd85fb0306398c59c8379067220e40f283ab05250036059801103fe) (ReplayFast.packedGroup 6 0xfca88890e836b001c51c8707144a04fc514911b149217d4505408788ca04fc0038a390252021c19c81b5184a4a148c241b5810e0ce4232812900aa04fc0038a39146a06d450a833b14321c5411a83d4836b2894206813f145214fc0038a39007a010c71d8a410dfa11cc0da890e810f04fc5148a25010e28d438c853f007a00fc06a8137111e06d662e9058810f04fc5148a250a7e001c51c803d007e010c206808701aa285471d8a410dfa11cc4878c5d090904fe0038a39189e0ac482b800714721f8c1588837146218c44138a41027e28d40da812314490ac641b8a31027e28d4179859f0b5228845248a250bea297c15847e382e22882179c007035228e209fc13f05e6462452442f38fd228b450c82f30672001c51c87071116285416d899d11b2257c3f187e7106a290441b9449146245ec510488b86c60bca3f4ca670fea29241798339142a2674469824b1a2d1f8e1798339000e28e43838041007a00fc2cf85ad0fc6289450888d101aa302c50a42f385e61c665338a1485e7001c51c8707188a0bcc51687fd143a31f45088a2501aa0b7438c8041007a00fc19d88d085e7001c51c8c250b4a28c43838c7d14223114512803d007e0bcc49c889914ce285406a813706761c661e38a1885e717942a08007147242ec2ae9247142904fe00383c71471001e179813f000e28a438c87e9146a1bcc6338a208fd3001c51482f3027e1c643768c3d144a010401e803f0fd21f9c19c85ad14224dac9348a19142a0b6c99b4719800e28a4179813f0d8e0104021889f0d1e28f451a9081111a1b5c3bb877914821c64789888b0f81227e4579381111a28d44bb88db12ea245c179813f000e28a44588e25113e2882458c33906ae267244fc00714520bcc09f803d0086227a457d381111a28d44ba8917000e28a4179813f007a010c50a8c6706c6288444fcc411f4a2892446c2f3027e22349348a14911b25dc46d82f3027e22344ce83391ae12236179813f26d50bce52282f3143222345208b6f067a0cfc50a8a11018a3514510488d85e628644468a11067e30b451a8a3d0e96314c25e488d85e628643ec833d142a031442a8a211d1a28d2179c2f31c062882441c355194d0bce1798007145221fe2d58b71089e2f1c7a342f394220bcc25ecbd114290bce5b18d031482215451a413f897a04fc52282f31a0628d2179ca4105e6285442ac35b24a9133638e821907422ed225ec13f16c62912238c33d14310bce09f8a45000e28a4179833906820cf45088a1918f2287425e8a49002225bc2388a41099a1bb437c91631441133609f87d5148911c6020804308e112f609f8a45105e2d8c52044718dea4d12179cfd1027f04fc158c835148104fe09f8a35050620ac524413f800e28a48c48a490e421b1c0058a25032628b42f68c0d106a0da45188a411d4a18c479a8a208017167c2c6400788e213345168547027e00fc021863d0b1224f46078c47147a001c52286f50df21bc45208a21146a1d2c82f8d89142a289400587f31491002e2f687d9220a002617d8808800f010c2668a2d0a8e00fc31e858918e626e449e8943188e01f40058009000e26fc1588a311af229044138a490bd217542eb82f31c6e20243a38745030212f2179c4cd145a151c01f80430c7a162463989b9056228c46bc8a41104e292449e8943188e26fc26842b1808613345168547007e18f42c48c73137215e417984cd147a11c409f86c70eee1de45208833056228d43798df314410ac6419811b208a3c4c3fd82b088e313345168547027e1b1c020803d007e26fc02187d5148a3d94524863d0b1224f44a08c47128624544b9889d0dae28d43bb8a3d02361af41ff87791482134451888330f7e143429984711441134600685e91c6e20242ea85d7051613040c0897a899b1fe451e413f8d8e010401f80430dda269c52284d1146a1a3c44e896f12ea25944958485144a1334516813f26be28c43f8c6350b0d133602180410dda134451a889d12ea24ac01f84cc89a3269c52286ed0082010c38c871f148213445188eed121e2efc62e86d50f964162268c9a7148a1c6452086ed008200fc02187790dae25d44958485144a1adc51684cd8a8e18f42c444858af244421b8c5d706e2207a18fc00d18ba3e1c0828c031a22207c157831f20d111fe11a921106922da21f8d2bd15610f5e394913a87372cac4138b2c831f076c87a8ea08273022c8494133805202844dc89b711aa092c6f740a39b5e2c82050cb852652206a04fca5f158102766a6838713562324a2340778d02068203ac3d700e7098c132822f2395016e0458af480b30034730893d181e311c883916d20c2063c8dc40578bfa3b12015c00d005640c4028400d80b2015c02d807300ea01dc0068a810272283c2688a85014229a40c987f10b62027452e872b20a21214266409d814229a40068a810272064c3f8935f07fe3f3c06485b108fe0fc4532807300ea016403b805700b6283c04e809f014610fc23789111232259444c81330276040c19c8a5507361fb4a20868f027d1fc60068a8102720284534819307e22994039807500b201dc02b805b141e29b431a931312ae300c68587770ef219cc53e40a188fe134454283f114ca01cc03a805900ee015c02d8139141e0034540809f0146173c2a380a114da18d493b85e90cda))) (q (ReplayFast.packedGroup 6 0x2ab42a38aae9423393c5844a0f8e42496a505d141167925ce4a589ab1372175c2ea8a3312e528263f7853a93e72d044138b44863f1f8c29d40b5969a028c7bb92831b322f4a003c007063d003600680b493d700345bd497b801a25ea4dfc00d1da126ce00390a4801f001c006800e81fb001c00680fc854b003415246b5801a1ad2324c007001a1922202c00d000e101247bc007001a23da4cfc00d000e2e4a01dc007007526760068c709337001c5f7498d800e4b1a21ec007001a10f24c1c007001a2e324bbc007001a426a0c8c007001a06424bac007001a432a4b9c00d150d25b60068fde92830034a65493f800e33f2495c0071dc921960068864923300347784917800e494248ac00d000e4e1247cc00d000e4f82478c00d11e1238e006800719f52386003800d1de5236600390d882b70034003815a91a300345f048c7801a4762458c00d23ad22be003800d130506e600381b88a3b001c006851c89d3001c27448a5801a412a44fc00d209d22660068a5a911b001c0068ffa9117001c7cd4873800e3daa437c00d1edd21ae0038fa090d300340038f9490cf001c0068fe090c700340038f068c0300343004845800e2292420c0071d6520fe0038ee88027001c009483d800e2102405c007001a3d023f8c00710891fbe003883e8fd3001c0068b788fcf001c00688728fc70034003886e821b001c006810c8f47001c0068868810b001c00680848e7b00344354063801a018a38cc00d10cd1c360068b908a770034677450f800e3b9a265c007107912f60068b7c892b31944d98fb487f710fc631432f8e1e0fea010c33300420cba242cb2f168a2c442a08ca91bad11ce9868ae888e31ca424a437995d22d2c5a18ad305e71a3c2ee42d786b6471a10dcac315b2202c519407983ca16ac03c911e836b076c08b8150810f4f8c0a8407d839634c2022c007055e370c02240798a6645c489f8c76807b25ac18c84c4800f01e4522803d05ae01f40038a19067e0314508400780fa0b5c19c803d000e28e45118235012a11441bc8a3c80fb0b5c19c803d00f229140038a39142a0cf450c803f8e2e53ea01ec007147200f401f807d011e285203ec079148a1f6403e8a41000e28e403c8a45067a489450c407d810e288201eca21010e00f452040438ca21cf201eca21007a28d403c8e8d148900f65108007147200f402187050d7a0ffc1798a31036a3bac10d850d1e9211bc650890f1452317403e421b800e28e43828d26836b086c01f800714721c1435e84211ef6271c0da803f041a085c03881d9024906d60038a39007e271c03c8a4523ea28540da87d885e7001c51c8705043600fc35e84211ef6271c03c8a4517e2077c10b8071041a039409291ff23ea12f4508412581ca04940d1421b807e001c51c87050d7a15b42b482d7007e01e45228339043628540dac341036a284216bc0791fa108ee742881705ae187201fc007147200fc51a870b047500fe01f8a4100f236a4522403f80f2291401f8a11000e28e4388823b146a2f443ec8e8d142a0cfc5108a19046a475451142b1869e267a11dc079148a00fc5088bd10fb2285419c91c6827f0b643888dd4807f289403c8a45000e28e409f8a411a8a288403d87d522221f6437d8945146a236c617803f143104fe03c8a45027e28843ec87d50dfe28d40dac00714721c4403c8a450082286419e8a1504323572020c711046a278c14e8e9b1dd500fe03c8a45008200fc893833d143a300450a413f800e28e43888079148a014c3ec80c505b2285466a8470810f01e46a28a4480f71c5c22985ab1f1901e603d8a3100f2317409f807d145101ee0038a3900f62884389885b027e01e462e9111144901e603d8a211e4a28c40038a3900f628843898079142a0d7c6058a07036a289203cc13f145228c431a8007147201ec51087130086021c5129003128a236c03c911b17ea0ce44ce4079801a2894497813f145214fc9ff863512ae269403c89bf008629242fa89db127e33946f588090cd6130c11d41b5827e28a431a8043200631cc4dc8957106a20ac5208a490bea24fc68587a31bd5021e09f8a29146218d40038a3900f628843898041008616d48d284cb1422349450c407d807e010c3f8407b810e001c51c807b01ee284203dc07b0f3e021c09f8a29000e28e401e803f008601f431e8635145a28c49af8fcf0b620ffc06481b508e6246444c813706721fbc61287f5285106d604386ed10b501f609f8a2900f6119401f80430b0e250448a807d142a06d45188eed0dfa299c51a41b5810e001c6cb8a3880fb010c09f8a29010e001c51c80411a4a286403e8a310b624e2a03ec043027e28a401f858718e626e44a0891500f611940038a391dda1bf451a8d4929ad01ee006813f1452021c0038a39148214ec518882714921c3403e807b007e26fc02186350b0e36f449e8c73188e256c4dc8515229a342c50881b5146a38ec6e18a15063a218a0dac00d188e209c524813f145201ec0208079137e010c5338a1504963494014850f10121ff42f48a2c810f04fc514803d008628940438a11036a28d420682b1146212144a0891508e61bf45dc8a40856328940da8a35081a04fc514803f056229044138a4913b6544449742b180860ac46c641b5810e28440038a390e0e0dac5fc9305148228c428d81b48563) (q (ReplayFast.packedGroup 6 0x33c06b8a088d433f7439b4673a03e18d48e28b1a8bbf0d74a524523a31e1f62273c0e127c6054a0e0c0eb038110666e284530cae265a0e0c36703810fe6228852909390f56029835506da0054118829100e2108c24f84d70add0e6e08a85de86db014c1aa836d00e2139c20c8291045a4dbc8b9429184c20a44131436d8846148c24f42b7801a1f5459642b38efa1fa2152c93318e6287208dcc0318ba208c71f9002801b3b24006839b096e046c15b8b26823700341cd84b702363c94578411b801a0e6c25b8b2f02362c941418b2b10661c9c60584650d01003608d8b25001a2a5477780f7234a2c9c3938b2b054a2c8c414923a854b003454a91a50e4e2cac07b8b2706da267408d8b2523620a0c5898123165d06a602788610fcd00360d482b3164e00341b18df1054900361598b27035200341ab9139054b310459586a11625003608d8aaf164a06a46368af105662c9c379868f07f204a41cd85e313d22b1c7108b2b0a361b7c589800d12c6261c462888f121e47446c783ff204e0cec16d8a2b0606074c35582a48567313c0d4c12903522abc1b1949100aa0f541598715079d0ace41a83f903522abca488ffd02362c9459381230afa0acc59743d583522abca4881290736178c1ea867316261b7e89789991bc919ce0d48aaf07aa0fe4a4885790cbe046c59286731ff90f56563812903522abc1b1899d07f21c546228b131976254c08d8b251c762cac37e87150e76395c3bb80bf0ff61b8c5388028835320d408d812905d61b7c593847b158e1c540d48b1307f2197c5928b2b06d220ac4ce8a071d7a2cbc37e80550e760f5472b821f0eee38f469246df83522c4c41a8b2b0d430fe408d8b2523620da44ce41a98246167c59781a9164e29d453e43f98dbe2c8a1cdc39b16060fe4350848d16451a863508715164e0e6c58183f918da2bc4710865f06d231043db8b128d4331341fcc83512a60e6c5818a79164e1c541fc885b16450fe61cd8b0314f22c9c38a86a1135e257c595865f06d2267462283f894f32cac53ac11b05062c924cec7d315e2377c645495390562cba3dbc11b164a2c8c8d88b2a8737046c59287b7152a254c5918a791c8e2bc41cd8aaf29da37c464a8b2714ea2caa1cdc11b164a1edc54a8a791c8e2bc4206895316460e6c597855313d2495c65685ad1626327492f803b133929e653c8a7d906a2caa53cc7b7152a29e47958af094f3254c1cd85530236490a1cdc82b0f6e2a547958af10fa60e6c4a98b2302362c949bc8f67164e29d66088b1292a71edc54a85bf12a620a477049538f6e2a545dc8b2b0b7e0db408d8b25165e0a0c8788b268f6f3b2c3db8aaf12a62bc463585a9162616ec591811b164a3af453a8b271c762cac0a0c73b0282201253ac11b164a0a0c53a495392a629d67108b2a92fb34d440e495382362c944a988010aa637d408d8b250b4a450458949538f6e2abc08d8b251b9244d4595944f164d1ede08d8b2501aa254c5788db71d921edc59749538e56254c59783692235254e3db8ce712a62c4a3dbc93313563884350c11b164a3564595467b92b2474a08dc97d1d52046c350804986be3a9441a882b0e420864a1c805527a609949e482d31826417c024867a8d433aa441588370f6e12dc59788351d7a1a8438f8be304320e0c8fa8d6d1d4602fa350cea9106e3af4589882b0f6e12dc5818b23106a2cac5978af11ffa34f43838bde823700a4754882b106e1edc25b8b0316462cbc5578d4d0d4226ac4d2893d136e24cc08d8b131d7a32746738f9f19360abc27a8c65172e250208dc721155e00a453a811b165129d6754882b165e20dc3db84b71a9a26ac4648b0328720f1c54a91af158d046e3908ea910562cbc01488370f6e12dc5578d4d1356232435089b705ba0e1c581883516562c9c08d87790d7e206c0ff9439288e3bea3dbc72114821eda538c3ad086a36f23dbcea9106e2c8c41a8f830b1a167c7fe8b131d7a2abc3db8ea9106e2c8c4158b2f049626dc40d8c9b0eee535c56347b792fa00a2113c7e71166089a11dc7b7047510de382843694db500c214809094d33fb47ff86b894cb0c84960482d9f4637145f2870f0f1a43da11dc75d105e271c3828321105a08ea530c1bb07b91e6631585e11d791b3e3fc879884a71b3c1298d8a94bb0da46104999933224c252dc3ad005129665198f5d1e45295604a809308be009411f4a5183963d62150c9711b22017c14282a1220522b645689308c37196430d4a4d835e175a150c2a110c92926046857086c303b41b08cb28d8b10a43624a458b2648148464a419b3a0da44e080551d5215ac9e993ae947b08bc6ca456b843244d41b18c130ad60c4238dc71b1f81068e07581a294731fe451bc0bf16a128d63bb94d719b51b163af86c484ff082c13f4a319a064052516d35716a128a600b8804944b143c40f4a21a7c6164a50ec95f1f5928661d98e6b044a34e20f6c5530b6a16e45478a97139a17a40f6893d18e6311c4ad89b910123f344cd41ed85b617a450c8547205243cc01b810703da26dc4de8c4712be39b47e68f4f1f1107b608282db000a0abc02283190fce232444087f103da3684181838f01b501164ad80449433151c8ae894711560ed449e8959136e438c0224673964e1a3c5918af10de640ac3bb867286130c2c1848264942b) (ReplayFast.packedGroup 6 0x2ac44e78ce68543068459b8b310e76154c1238da500b20a4c2d48cc70b820a84564901d100a26ac49994c3019218341e5921085432a5c339885322110a4e123800d0a82154c6d28059052619cc89a938b159227fc5cf429382e20162123c5530181068602c91f100b23cac0d085530326369433980590e4a353c41a8bd917e6091a0d0c553052600346a78673162a0164392933917b22eac882892f18ba0682149c5531a9e19cc58a80590ffa38ec0148ab1049624f40d0c72526722a5c68f9483159101660d08e2100b22cda0d0cfb3001901662f685410aa60a841af8293135624cc02c81a11702461461280490b89016602c85ed0a820a9457942a18bda150457982a1054b373459842a18542016639085ed0a822bcc4f69439162a19cc80c8d85166645f488c84c5055e1ddc78a843519f2016449e87e912862932150c5ed0a822eac2b0893313562cd43fd939a852717b4402873b1dfa2cc2123d2091591061654b8b330aa6064c00685ed0f3e3dcc0d0858d0e3e061466386730fbe35b4558838317c506162bc855303260034a1c858d030a33220d0c55303262c8c57981858a8217b46e68b311666410458a818512663aa42b0804917550616599879f1ee627b44d589b922da441c83090a1103a1d0c59a8e050716218a0bbc6311af628ca05ac7f700bd028e02f87f700be028c05a93031e12017a05ac7f3016a436c97890dd0c062c6a05ac0b50b62297205ac7f300522c2c3f980b5153a1fcc57c87f5001a150434c87f3105210346278de3156e0354614412b925e231479940b590525162051c05f011316ec395948c80bf388402f80a302e2017c05185a918d62af40bb8ad505b604ac59d80b5162202245a28b4d032642b4347800d13721504455417780be028c2d4938682573c9402f40a3816a0a8459080b525a62d5c02f8b1101122d1400680a30e563c9459d84b7219a2d3423d8ad502360a4c8848435154633dc2e080d91035046e49e8c73181e26e468c8561080e25da06cc9b9054a26f202fc0d900be3de40068aff016a2c440448b4508f62d3434786f302363ddc095894d09222c8208dc05f1ef22bfc05a8b1101122d145dc8b3b096e3efc5cd94111641017e05a8b111ef200342a080d9011232a457f8b451546015408d8abd01aa158c4978bbf08f62d347068aeb02ee087c02f807716ad05de1ab91da8237036423d80d9069a2bfc05a8b111ef200342a0808919522d145a6868f0de611744b7818502ee087c02f811a830b3de40068aff016a2c445a680d901122d14379834d19521504347845d127a00e459089b703fe121425b85a5191e37241238f771419036657f80b501122d1406c8055030a0f3c00681a1025704ac5ab43cf816a0a8604480c0830b061406c83cf011202d45888ca90b4a0a8459780c18ff20302150caa315aa2c840818715016a25ac49e8c0f25e24bf20c2c3cf011202d45888aff168a2d340c9868f0de600342a081850b4a2c8494180a31b5a3884a114185816a204c08dce2116ad03661e78aff016a2c440448b450b7e16b4590928f01b22d340c98ae681b30f3c2df85ad251e02d49698b21167604a456a8089162232a457f8b45140a1c547108b57194a1bf479d8b2f0ffa00a497282a10bba046c0828963125e255c46c85631d8e3fc443e86b501b104ae58884b7030a04aa1e7caff23362d5c1b480b521e21fac41b8812816b388405a416b89d61f8c9c140b582d602d4079c715091d02d605a816b0e2a216a05acb2102d602d4551808916761c54627836901ce015451e80f315aa040c15081eb8ff61ff405f81ea85432b5438a802925ca326c6de89b9086a235483640f386d21c541e780f283d70074006416b9ef200340448b4516ae2d343778f77140a0da40738aff1db62f9c59d8ca5245642b479a89b9137617ac2f382a081cf16d464540b5811216e479591a501ee2bfc37687270d9e2b5405a8b3b03d62af45bf82db01122d145a6868f1eee2d5c502800d215a26e44dd8dcb12e222ac6c8816b01ce38a40dc910311820b22367c0f7169a46943938f2b0b7202d43e98df71eaa46fc5b840b581ee469439386ed1e56022424886cf016921762828333078f072c04d429d8ff628da044c3c701120a745a693031c421f4a14ec29d15aa1c1c7bc800d078e2c840448aff1c424c0c5ab8b3b066a04ac8d28a4115462af4871833b0206251400e88db0eee35cc6a1433592b6255c6398c031cc249cc88c429d8e0e3de400683c716420d4c14e8843046a1ddc91183348fa721745ab46b78d6e216a1e3ce2101122bfc5ab800b20d6204c1e388610ffa4b9401487072872015458887d3189e01241b4888f137228e440e488f95462b5455e833b11922354a1e8f9d1d7121860448aff16ae002c83588130e0e50e45518b3b16220034095895b189e012449990bb1579204e59d8b4d032612dc7df8f3482572cec25b8fbf1a790226a24812b10262b54590871f06362a8c08189c91676022449e8c73181e26e400292e518021ff425b93f8825727e40954813985e04ae590871f111e019c55183531f9627244e08f7716764a3c0c98b11103621844dc89bd0256257c409488f9e562b54590871f1546040c4e48b3b251e16342da8193162202244308b9d18e62af44dc80a7215921862f18ff9096d208e45c87e88f6f)))) (q (q (ReplayFast.packedGroup 6 0x45bc820920c814f027c033868100b1027e981805880cf3c9402cce2100b1016e3188c0311fa207c1578a530bae06bc47b4059813e0164053867301a604ac02d810100b2027c053867301a604ac02d8553032632742fa934310363e9c0c28553032626ac4d7893312be31fc69e877915ee019c794405b8aa6064c64e800d062e20042fa90e91bce016c149846503020abc0c289ab134a24cc63984f518fe42ec6329219032106168808e048303154c0c988010bea26e44db8933188e31fc91c89b282c726f44af8d3d15de26cc55441018aa6029c0958193193a01642fa872122f9034e04f80d30e2a11fa069c09f069a298c2a98193001a029c33980590bea20046f3805b1e5649b482180591002379c2a98193193a0034339809f0bea47cc68583ab189203e47cf811b0201016e2fa880124b6016c0d58b9b25e5029e04f80591002154c2fa80a705d60d340958193001a18c40698e1f0052058c92d805b0356294c40f8633075e0ec479a866b1ed21f8c4fe8ff31682074c29d8747149d058e024936a825711ec04f40a7813e016440085530bea0d5c70f80a7100a2024145812b08f6064c006863102c62bdc57d8aa9151e1de462d90ba82c701642a98193001a18c42a085f502c627f45a48ff318fe24bc6078933180625644528a53055e32d43f141639a7a256c4998f351e5104ae04f880100b217d41ac81870b5a2ec491c933d15ea12b4057cf351679029e4d7895f014e0d640c385ad17624cf492d922b1a79029e4d7895f135624cc2a9847b0326003463f8f630c6242eca49409f9c42154c04f8059014e00343fc87fd0052064c38385f5100202fc057948925ce3242057c0af0ce6154c04f8059014e00343fc80bf03261c1c3fe80290bea0ffc09592d1287226ac4d289331806159c5c2924b151504ae533809e815f154c04f8059014e00343fc80bf03261c1c3fe8029100217d451d8d6d137226dc1c183871266311c55b880529120d7c18783ff0f35029e02c85f5014e26dc62388050c6215044a185d50982202414585d7030226f44af809f0d3202bc01883ed00c624141508412815f029c4dc893300b2150494e40a780b218c42a085cf013e154c2fa8185015e15741ff812b208a029c741836b26c904ae8009342815f0164095809f030a15042fa80af0e722eca057c631055e206c40f85410bea38dc83c89a5135e13c447e895f0bae06bc3f481d7054a28cc2b080af02fe058a152c6c70c6215045608d3d115d061631885410bea24bc49988fd135620140c28808854334f426841858516175c0c085d50982207c40d82af06e206bc27880290ff6510a04fc12b00b217d404f800d0a8218c4150818513aa2b045658acd054a1a3c52786f3125e24cc6e18dbf0e8a1d1c60188fd0e1a207c15785d7035e1fa20c2c0590c6215042fa8363137226dc4de8933188e250c4af8805101217542eb84c103020a2c0c28de913ba2bdc39e868f11e622ac2ee82db07210d8e02c86310bea28cc0148363126626ac09c436380b218c451980290bea1fec87d8af88543016404f800d0256388415042a5958237a456542a185421b1c31885410bea016c40d82af054a0d8c8e08ad1125e39a445743638bea2024402828b0efa022c8308acb156639a47369440854b18c42a9805b055e206c40f85f505421b1c2a089ab134a26bc49988fd12be47042eb8d3d0efa06bc5608af515521f9c39d82db0c46242c72d871528721a44223946e854318c42fa82eb06be38ec149805b103e0a9415089af12be34f456087fb14b50a8604582a0854b18c42a085f5238227f4568893312e50a862fa8801101220141458af513e22b2c319899a80b717d44dc89b7137a24cc623895f238234f402d4293817e356c514409f825601642a985f503261ff4014900905260a8471d87f9017e4dd45c2809e8543154c0c987fd005240241508293025601642fa8e210e2a0a945608a5f15a10a9602c9101135623242fa8a33235e19cc7f9943914be2a3a150c12b00b217d45548a5f1c422ae2149c0590bea26dc62387f91451061657a89f11a7a25ea007c0d5001d05064ac8c4702731fec514412b8256154c02c8f2b0272064c3fe802902e219cc71085f5030a14fc0a08a8b14862a6417182478d3e26da0c2cb1d158a2c5c519873b26a105062fa818515a2050456541859b6628ca09ccf2b02561cac02c800d0c6238841b48d410272206c05f87fb0c6200a45218a3315a22b2c7228ac48273154c4dc89b718e6311c09c8f1c8257388418d872b08ca01642a985f50b1a0da42d48673048e064c64e812b22fa061460093268257154c0c9812b2435091e2328553100206849a9812b030906865fe8c13084a47d20c2ca89155a2a942af893d221104ae34c85f502562a2c56289b30abe19ec685412b8d3217d409580d501ae2a4c4d9855f1a1639a415789590efa2114335412b8bea04ac549853f0076344a095c2db0bea2e7419d8e0913ca406c4ad89b91b860e34157898c80b3154c02c82470e3e0a4c558831b152e2eac0c28ac905b60cec2c69449198e19cc6a7812b18ba44220c2c24700b2068418d8185166d0a4e12380590e3e08641b18bfd1cf247d20c2cc2f0309091e0d080591002091c3898d62848f06844008d6303422cdc598873b00b2154c1238da50526331c2e08a970542) (q (ReplayFast.packedGroup 6 0xf7a1eac7450e190f0e63b91a6856f024430881011072424434182b7079237441d4c76914910cb61858570856f024416c83df178e1f749aa424183ca16cc42691f51a59010682d87e312d900360068041165a0adc592832d158e0cfc1208a9515e208640068b2d0faa35143768d5d16550cb602082b7164a0864957800d165a30bc26683a8856f010419c800d165a0adc37686ff0de22bc45938241158e4844196882084830034596833f018a2a52020c00d165a2abc19e8341152a09040068ac7165a01044d3839b8b6e07041ea81db073501060068ac7165a2bc41e18041164d0f0e0068b2d1c062bc21d4cb2716c62caa1c0c6af05f2201a020c7d51a8a1bfc595804116490b962d981e500a61c5c0e08e27052201c212ac5b30f5909060068b2d06822a5419e8ac70482003459687d50dda354c5938b630df22cac8b18af084830034596833d158e2c4c1208b2304aa2c9c4ca8add002226dc3ea86ed0cfa210a120c00d165a0d0454a833d158e0ce41728b2b0faa2d8c1208c2f164d00260048d1285cb00343d78b2c84e30b6497a42559606200425b8b29001a2c8c5968b1304aa24cc4ed8d030faa2d8c1ff8b250dda3fdc595425593563534843424fa1f21f9a121cd0f05ca0c920c5c18b11e1079e39191b6833700343ec8b2c829f0d9c06e814e81cb1c246408739246a494c8db85b50b6e44340f387530eae090c12780e51b06066c1d584908337093c3848c8103ce1d5c22e874b0ea6109c8db85b524a61b0441d819a849f1c2464081e70e96109ca5987310909066e88680e51b06066c127424383ce1c2482a41e7a21a109c6098709236e16dc2da9253246a512c6408739091247246c18feb04860ea4072930b28a60a343cc81e719e209441c182550a462d6212ac807134a300c40d8523146d0946138838083cf1c248db85b5084e304ca258c81091247246c1910d07520394146824328a61ff492992350b6e3fac3cc87390756207c4dc89b711aa311c0f3947129ae4b6440285231d6d079e3849235236e16d41d492530912109ca258c812392360c88680e5051a514c2db8c131fd61e641d5881f1372235441d80710d821ce404a84512a36079c5b5825504a24b6466b8e2c87531c2421384890d82113421282452451090e3848c81084e512c24491c91b0644341d482430e120f0c8db85b7084e304c640944b091247246c18feb28a60a342f087fe890b1c2421386c1089a109412286e684871c246408427289612248e48d83221a090c1d4c06d236a03943fa84852965090e38491b70b6e109c6098c81289612248e48d831fd616d492992350d82514c14683a9048510be3ec858a849f0f8412783e284871ffc41d85e1085e390c33b824307c112462f1860f1d7a0a847ea880489131c24640876d08ba109c3ae89c7221a512c13889810912124425c844d01ca360c30787fe89731c2421386c11902536491487b11d0112463fe8485296603940b380c7038e0e02244ceeb23b9121628084b888bb06740328d82857b3bac8d54271857a09c2212d253084e1c24640828f296613e4a1d432d865a2da2206c20d0e1642e21e7c7870f850e460e48a7e871715bc2b8842301ca01c21b8c2d9099e02421b1c2d907be255489d81bd1dd50ab6347889d055a089a099c3911b3e1e7c1c58ac506e22b240998acb0e760d8c56086fd1e4e395c922800c86c700d4561835786d2039a099c03515860d8c38a8133179e2b02099c03515860d8c2b58aa50f3e0d5c1b88ac907162b1499481331a7a0cd41e7800c826720042f4800d248a1ff409943cf92ae300c9228d0a87233884568438b86c61c542478ac3006a468456a437186c61c54051803510b62b0a1b1c36306e22b2405185b113ee20042c6934086e30d8c56683691c420dc40738ad1158a4124560437186d20d8c2cf837118890d8e561803501462b2456a836922361cac560872715a21c845658acd07220d8a1b8c7270e420da4610934086af0d5c2dc837107161f8461088350e4243c49a04391824646c4562438ba34a0d5a1b8ceef06ad0d8e561803515aa209c56880a315922b340c9916b13423cd21abcac3006a367a1a6cacd16c628c442a8ad0854b256c4d589b91b86199c4028809107e131c46342a196b22b544388aa2822314ac2988839274a47d44aa81bd03c6026c088428b9e2e2d320ebc2db215d064604288c2830b085c0c0c5af23763ef2095c3671d2d04061a385310a562f1c54640c185b24e6204fc3dd0f7a0f82033c94b128624cc4ac848880b32cfc6818b46806b016441b8ea9006a402404f805921ba2c5c0608b4100ce2bd441b800d2082313c59e403580b2027c97886ed00ce437499f883706be03042a9812b001a32742f68035135624cc6278100806b17b4883916d07061cec54f8afb163a1034001863d0aba1a3c08d892f006a22ba095c553138a0162080c8011742496a069d2150989030604f8059106637c2053c02327c5027e02c80a7148e019c06980a7013e154c40080c108f60034a2890e90a8217b406a92071956005c49989ab1a9a3812069c0a7013e019c400855300b216fc77c8833030e1244060938b001a496c6f385ed2082282a053c059106e516402c8837013e019c2a98801014e0da462787eb0326514492d934121d21694006921b01aa0cec16d8de70bda) (ReplayFast.packedGroup 6 0x5c6040800b00522ae458e8011043904d600680af0bd202040058029156a2c645a4801112b243aa078c0af001a020400580290b3e18c409a92a9258a017c2f480f1156a40445a440f1815e167c09a92a906a6311437692c50cbe02042328c6901e20ffc456861b09c6163400680af00be17a43188081001600a4874926d142e3f5c0088f35135625644fe8b411b961ae428a868f0d62080c4314135815e167c006800b005204cc09a84ed00be4dcc8c841358b3e020423280f10dbe24c445684db281e163421640bb9e2e017a057c0a9015e02ec58280e78b3e04d407392a9258a16346b1413589da469477788350e42358a073c00b005204cc1d6859f276a2ac40408465152e03c419d893101f20c9c24988d28177169405480bb01ce466c58640e78146200441b879f1d520d5a05dc83701cd02be0068135015e05c405d8ab682e3003409a80af166904d60058029105620dc41a805f15622ccc58a8b37002226dc90c40af815202bc05d8aab0b62464205dc0a3015200340408465001600a4008893d0176151c31e813516123bbc5018bc8826b003405480bb001600a40518011127a00e404040bb891a2c02057c00d0102002c0148ab116662c543f9854700be19cc008893d19c102a601a805f01463b4c00685e5006a017c415863101523aa404440a98c6202042f2803500be209c2a0800b005237a460789591a7a2d247f982131571022601a8081015e27ca040c00b005202040448aed006a017c05188270fea2bec006934f0eb202a455480bb15ee1de479091890b5902ee044808115da00d48d0805e815302040448aed006a017c87380a90e2a2bda054c08101122bb401a805f21ce1bb41d1835f01462bcc4138afb0fea00343ac85e5269e1de440d89b9136e26ec4de8933128636444af855d1752175428980bb07de12fc48d902e8113020404481350266002c01483ad0e3e272418d836923123a9402f80350ce62c045488e35175a36ec0068aab034202a209ac71f001600a41a98c2f1f962fd4752819300be003401a8b0116122c3490c89b7238e004455540898102022409a872b1c422fd41ab41358e2611fc1a991e900be00d43898135160a05c4580800b00522aac0088235136e301466641358b7604d2044c08102e204cc04491a100be00d45838f25010200d44f08b01001600a41d682e30ce62c1464d89b9136e372c46a8c73188e23a4008904d1fc6351c55587190a7627fc71d8903152238d458685871a3e449c39d83f30f9624fc20881e90d650226099817106c20d5c044933b03263af464e800b00521774099436182e2064c64e800b0052209c767805f1d7a00d450885dc82e316a48cd81710b5229741abc05f006a3eba040c35701022bbc2cf83610afa22d42da858d24b517162cf8ed88b6b02045778361088f0d7c38a8c4486c302045778361105620d42238c450e2a283a223c00b00522aa41b0882b00be00444db88d301022bbc19c8a591e7d0d860408aef01cf0da46204081801600a404080e715e6028c5018837210a4d242d881330fd62a3c75d8aa9075a0ce4008915e81cf34ac76685b506d226d43f58c21106e358a040c08106a6039c78d808108f62bdc02f808106a6002c0148e2115f6496c5318aa90ef2059600889b71a15020631a800b005204cc04084ed1dde017c41a83ad103e26dc0088d15155203dc1b0925a810304cc005802905c618d4710836901ce2a3c57d89dd0206171400687f500be0eb440f8dbd137226dc46a8c73188e23a489385830a96152444f904d1136241c49f822303de111c1be808102c91716005802922a600da2dfcb7f001916e64058d228b5b1a3c57a456b802226da249cb3500221fcc02f43db8c7236fa0f6c63d02471fe400640b58022234a005c5bf07b6048c175800b016a16e43fb8e2103d902d605a8a5d00bd02d61ed800b016a1fec40083690b1a38843f680e71ac6379c376849287b7028c01a8837091a3862091c1230ff62adc051803526923862091ce210fee1fec5b28e230432048c1ed800c829b05348f3421d927a270a091c7fb017e017c00b80b50b89002e71085bf0246017c05a800b043a1fec00b80bf07b61714006421d9e4a2f9a005c7f7001616b20f5c67312762c5205ac7fb0b7e18342b5821d001a1fdc02f91350b62167c3398e3b017e005c07b80b50266206c4db9203162a2a5c08181ea8c1b1c542df80f710b646841b48e21188a43c40f6c7fd0ff6017c33980bf001a2c6c05a81ed0265180e3fe800c8bd7480c4db41ed83da00722f3c4df0fb907b62d8810303da2a222e2c3d11ac50a4e2cf9176816b1ff405a83530b7e0a4c23d8e830b8a211c07c87fb017e2704400800d1926167c00e8673162a2c6458e8f5b1e6d0a4e71085c5001a1fec59a85e90c620a4a2e2ca030b7d17065998a2f161116fe3fb85ad80be00d470c452380522ba21c5c61d0715146638689248a1316dc64b4013802621da264c4c9082114061d5917e89f308d44c88bc722fd133628c9020898f07e47bd42278dae1a5c113438b8c4a0e2a260c625149112e6086898489231ec43d988390ec631d4190861903c60f8c34482c30396142400a4489907239bc532448585b221ea22ece7f0fd109ee418832119d60f7c0f1827a863f0eec408419b8e820c7a006cecb001a066a212c2d906b6))) (q (ReplayFast.packedGroup 6 0x27d205dcabd0bd22ac205bc745240641e44ac81ac815f3afc2a380b71f7624a449685d68153023452488cf0ae5028e7468ac08113151c72d40818e52014c2de90b280ef000c5698b1f15d23954550405f89aa3ac429a404981ba031a01ac00316a100a62db91b680171bc437c8ab30a122aa2001c0a90266000c0b8800d00ee002c01a80f7011201249a48029075a207c4dc8c7301e202bc05481331c42028c3f98049001600a41d6881f137a257c4dc8c7300be05c400680810bd2438c69e8ff2815f02a40998e210006028c3f98077269201240058029075a207c4de895f00be05c4006808901022c548bd8b1c815311ec01a40a3806a01dca7680a90146388405f8171001a20ac02f92ab07a102a60b8800b23121ffa051c07700064d2459a4035806a028c0064035806a02ec01a80a9167a022458c8e21169201dc0019349166602042f48bdd011502a65338076814700d480340899c4201dc001835f188a02242e287f90e7d022601a8e2101122d2403b800326922ccc2cf88b500be0124040800d0bd234f44ac8c47011602a459e408980ee111c0014049800601dc1af80890092167c6228631001a44d462b40898006012403b9349006a111c599404980ee000c9a48672806b1b1c03b800326920d7c01a80491f8a314445a87ed015e022407683650526095c8fa85de811338840018077015249b2024c0351c423fcc03b800326920204024800d2386412454b4049806a38847f99041010100d601a87cf0f9604a43638e2100ee000c9a480810152022407380a30092017c6b18171001a153c2a685e91e6a388403b8003015200342f4808106be31143768dbf05d627f45a082a51b96235447a8187026a2694601881f0756129209ac07705d6020415289711c4211940058029207e413409a853b0f061fbc1108538830f38844fe800b005204cc1d6817703a212f4a43812f065505c603b80031c4202a45bf40e780ee000c0548e210a8e16fa024ce210146379a01ac07706be000c36380350252028c0578c450dda3104710934900be02241758081001600a40248d6301ce0c5c5bf800d0bd23cd44fe8b410d1e0a946df88ab12e20b9c174817112b226dc65a82af087a0ab20b8c00b0052311c4a183731011039e09486c71c42000c0408465001600a409986df0bc63cd41798b40815f388400180771bce02a63908a408147388403b800326920d7c040800b00521fcc41590e71b16028c62086ed058e04cc58e8b15075a146c96f408980ee000c9a4835f01121fd44158c411d790226710807700064d241af86730b3e311462b8ed9245500d603b800326920d7c040800b005215e421f803507560eb409986610662087c07c858518e626e43398e2100ee000c9a480811b0e2cdc04486f319d9028e03b80032692094c87340898d8e388403b800325e629b49a14035810215e4710807700064d2401a8b370ce6361a01acc7b0101000e03b808108ca002c01480a3015e000c41388351c76017c64a8193006a19cc00684b7193a27845829315127a31cc623894312b626e47f6883e800702bc051807706be020423280a901ce1fd487383a32536003464e86ed02e23af438a808900061a3c59985e50355022603b80e721ce1c5405187f5015e4a6c75e8171015213f40448b3082e33b74073c05f006a039c58080a3010202bc0c380a9160e1cec37e8b051cae02fc3fc80a301021194057818700be02a401a8b070e762c145378d552415039e057818700be02a401a8b070e76020437e8465014619fc582800b00520d5c1ac81331bfe02fc3fc8a6f190e086a054c0af030e01dc8c48171009202bc0c3918900be00d4051808108ca19fc5828b0120922c2407380a882e3028c02f8035160a02bc03b835f010232548c286731602064c584800d096e07c2057c0af006a017c8c480a300ee02bc01a805f0fea20ac0b884fd166212b4a76808882e301dc057803500be439c3fa800d0a82020423286ed074620ac413835f00061a3c0b886310bca53b40d5417181463b4a057c0771c5602ba09ac00b0052413448a870d103e1fa44de895f196902be0408465014619fc5868077001602bc02f87f521ce362c3768253058e086c4dd8d910cc902be0518081161a2c1403b8fc3001a3c9c39d8a67160d02a67e1800c8147028c01a880100ee4bc438a93031c423eba03bc077106e313c054407780ee4684054407780ee02bc0408465001600a402f8035155600444ac8fc3241501de0548bf906d602a441a8369230a0204232805500ed03c60f58a96815f03c405480f70e2a11ec8d0885b026602bc02f40f3a162205a078c0f30151039e19a90d2815f19cc054800b005228cc4dc89b711aa31cc0088aad1512425c75640a99c4202a43fc80a9032602bc09a80e701e104d60c986b70e7e216a078c0a9015e1fd402f800b00522ac4339824b136e4d0a057c0a90fea017c0058029015e4d0c55b824b136d02be054865f032619cc62b848e815302a40788edd015203c4555805f015e002c014801112b2197c04084651c42482a078c0f1015e0034040800b005204d409983ad02e2017c9b98aad156a285463d4135826a05c6057882701e21fcc55b80bf001a18c400580292312378c15a8f20826b03c402f8ce9015e00342f486310102002c014813502e2146c824900f1559) (q (ReplayFast.packedGroup 6 0x328c0f2819f039231dc8a8419f8b7a014c0f2815709322d9c345819f10620b9411f9341221a35fa172c5bd03ca014c03d822f089a063c8a842918b7a014c0f2815719460fdc566871700f632bc148849d093e454424b8f9707220b940cf84db0c4e1c4a1fbc5bd00a607940ab826305a6125c71c872322d21274130849f00e208341fb80dc892f20c46fd868c84c7098c1f28723106238e2235c5bd0672014c0f281571946071c8a8807b159a11ac2c7849d092e1264391865118ee38e404d82cd1062499c2b6458f867214b42938015059a026c2b6c26304b61c8c14b8e3910622e1a24cc5bd00a62d9c24e8497033e15b43918023198911ae02985bd0672079465181c722a201ec566844b089e163c9f1801501360b344a88263041a120471c88310d1511a68c78665197e009c52887d688a3092c4d3846b0496463c2be833908a2143427f866705b2256c63990030faa11a42c587d70a5214bc541810f064207dca1289d288a311ac1ff824b231e15f419c872b29be35142c58053093210d48018c6318e603244ad866b0faa2d8c0e785b1159a39042288caf081a0a3c330472b905e0b64891876318ea0c84095446b8496463c2be83390faa346451f86ed125e303c21a8c5d12b23e1c335866701f2073c286846b0b16014c72084990e5620bc16c8ddd22451cae125918f00a60ce4a6f85b10dea1c942068acc89ff537c27f86fb9a8a162a27fc57d29be2d8c3ea86fb0b0a13fca5b8ab48e4f36a42c244ff8a1a463c0298339081a1c9c39284fe8e4f15e432f80f90e4e0cf49948f8718e6256c75586671fce39d2393c57901f24af47c38c7308e6256c75581228e4b014c20d814f029513fe029840d0e46197c6b585bf2966053c66880708157014c65783ff200610d424c8725012a13fc05547258cbe44ca390c72101ca1c6c01a87d90e3f1f5429c85dd8e3e1772390c723084e2d8238fc34116c62a7a38dc72300510cc63919234847b08f4a0283308e2b496448b47138c0e1824038470fa25a0154a0b879c8e13077c775448590721212383c2d105821f1237ec31f07c11bbe29586250d111b9e4c181928dbf1c7441c82d903be320c82346cfa3ea14c48f646c18676064a35cc41b051a053e0f0814e8cef08d433b413385b204cc7db447984be095c0f5844714490b3e385878f04660b3c37387c308f21af235bc4210d791ac63858e7681eb03d406346918c620a9233ec8c910de1c3433e8fb10402222a340c1ad0b2119fe31b861d002919f606b8933119215943558fb0830b03340184181830a06043b0871a8cf7546c00a4673869e0b64870911707c91996351918e8cc343d400a465d8fb2068232cc36707ce06740a842bd81360af232bc11916e221747aa46558b4631dc8d38014859731dc829411b8c7a046a153c2a705950d8e38883628ab71f342ad464f8a8232aa2e7c5cf0cb919362e787fe8c97173c32c46278b9e189a25ac5cf096905e62e78178801b4be400640f581ea00320b6c16d001912be257800c8c17182c006460f8c1e00320b4c169001905be0b7800c82e705cc00644ab8956003231bc657001918ce327800c8c4b193400646238c960032304c6090019181e303800c8c0b181400644b18962003230ec6550019129e253800c896712cc00640b78bf202da08dc54702350d8e1ad836287a716dc424407587a601d2202d11d0809051638b814486cb04d41b2461b9a8e245230cc72906e10ade1ad82b6883310647a5436d8b6e0db204ec2dd0139063641c818c8c1b01b47c5453d9b5614f22f0c29b285d105e1fb8416817f02fc12b44c38e3a18da07ec4c31c6100b601687b68003000407e45df8e52458a2eecdf9030d0e9641883a482971c8c0a5410f8e2e043a0a1c35b028500c601889748b9b532429145cb806224aa0e0c5b703810fe638783f88b931c5c7f742c58b3a0b122e3c34726f50a56032829483fb1c2c0fe45c590621d922e1c5af1c4d16fe39194268b770d6c8a5428f8e120a3a2dac729297916c650d824a8b5b31d48b045a9a96206822d2d4c504bd167ea7081ea8b1b4f6c291458ba6d2084a2c2d2dd02e115f69b381aa8ad72d740d5453996be068223cc3f708f1142620d90a8878f3bac4f143339e8e0f1c19944fd8bc20032276c603154d12de394872321d112b68298c77094b08c419944939c062aa21aacd89084e16dc50f876c866704641aa8332891f088412f81872206084a246cb571c96086a23fc5f514bd11ee56a9363100901269f18048869b28c43ec834d067e2a6a150c56b1465000e00182a0885f000c2174473800628b2223c003250110b600184728823000c89243f3800627aa017c003005d0de60018378814b000c05243ef800636d21b9c00318c10dae00194d286d3000c2c543658006418a1b0c00329a10d7e0018f8486b3000c86a435780063a621a9c003188508260018208866b000c96a431b80064ada179c0031f8d0ad60018f048527000c2e1425f80062ce212bc0031401094e00185c68497000c569422180062d5210ec0031075086e0018b588427000c57e41f18006172a0f5c003163d07a600185c8835b000c2e641ab80062c3a0d0c0031575064e0018aa0830f000c5a5417180062d0a09ac00316b504ce12f836700a903de10592fe81e318c409140e78ff6148a05fc9f11a06) (ReplayFast.packedGroup 6 0x416c7b688c9006a1ddc3d187e9030e1d5c45088b908f605ec08481eb060a18f47be4537822e149e2d58ea08933014c3918d048903136429b41a385a60a6c9cc40298912002419c81a30902068419d81930932084c39180290afa0b9432f8739043608748ce89a5180600d43ab81e101e2207c51983ab0a460e5c1f04499801212040d0833b091208840d1873908e61d5c3a9821b01e2146c0bd84e309321dfc28b8805134a26bc601895f1cd2211433645178bd2048a24cc3d10245120624494df0df609ec0bd848929be002419f833d231e068c2718739038215f42398753157a17d48ce89a5135e300c4af87d51cfe39a429c884500f64af433541a3867200240d1833d1562463c0f2848929be11cc3ab86fb0857014c39185270b7a39f475a8e5c8347068c13dc75708e5068e12f800903420cec0c98489067201b403581a3058e09ec3b8821b074f088439c87fb02461cbc0528523075a00441c389b71c5a3854262862b030e11ec0f5427b812e0254867827a834700240d0833b0326068c41882a3874e04aa0d1c339001201b40d0833b032607940c7806b02f60b6c244822104ae1ce43b8821b03461bb439191210426061c3bc881d137226dc4dd88d512e2311c6c88cb10f521e9c28b8865044a1b5c1958435087e03e40f585a70ca2165a0d1c339001201b40d0833b032607940c781a305450e460698122854707ac15189b7098a048a151c1a103e7004407341a3812e169c32881a30f2211ea0d1c1e50572061c10986f70ef220749e88c90831f0eac1d683dd23be148a0b7c65f088e07ac40f8e2d136e0e0c17d8387188e4bac2918805035605bc2f181a28013063c1518ad10e3a0b6400481f30cbe126421587770f86163c5668481072214d2240c499031e0a8c568871d05b210ac3bb85b088571264004858b049607cc2408ad5031e0a8c568871d05b22a948c78339085615b41d5881d136e00447018abf159a0c7c1de8eeb0b631f0c27d924c8857092c8c781db039e1264004858b03e6197c1518ad1031e16c421582cf802a1c7477582cf23fa271c29a45b1893207cc32f818f05462b4438e82d90b1e2b343c68ca10f86167c994850d1d11163e004858b1c06092a2b6c65f04962b5438e82d9154a0f742c793290ada3284215458f8706197c125881b1ada26dc9b180111c062afc56689c723bd15b632f824b0c564ca431881730857380c56641738e3a260400a8117039a164c2cc817302d2168422c926b00e210ac9a3449985462b44244818e83e7092c2408ad5031e0a8c56882d9154a463c19c8ac903e620e497a84850756477c55f8011136e20743bb8dc109131d2c2394481831e0a8c568871d05b200241258aa5231e0ce47f2875d0e563a4c2408ac903e607941cc92f48903197c7a4447b8e16169c9cb923f045e2882151c2a3049511ae2d38f988547002437d41918c7618e440c87ab050a0a8c0c882a688c7386c239439990720c841d3839918ea185c29892b9243e209424444519d1a162a1fbce8d0b090e46267847284c73514a6f41f78126025ca39418f8b0a00242c58e8d049500261c8824b231e063c1318acd00f64ca42cf871700120e0c0fb94df1592119455283410d3216fc072857d051a2b5473a8c1d1ada355c4d98ff50efe1df48878844851b0e9c1464263849607dc0a2cb6329bd0026125918f001207840ed805306720e442df8723029601c41318144814f35fc05340098012051612581f707ed002600481f70496463c0c78ac900a60ce438b807b0b3e0e442df814b081a0394038951b051a13fc10e814507c10e4612581f701bb1c9ca6f4009849607dca6f8727049607dca6f83910496463c0e081f7031e2b24029833900f610342cf84ff051e0374004831b824611ca172c75308e507de125918f031e014c552833905b21ca43eb826503ee0b94228876d0d76078418d809f025650943dd89d7021d0c6e125918f031e0b941aa8aa5067211443ae873908f626ac639876d03c215f40ce8e7d1c8216ac07c831b0b3e4ca42c1445186aa16fc16087290fae014c16c826503ee2b246e087c3105e1434294852f15aa39d40878071284a07841ee819d072e39f455f85ab2652403a172c24b231e0b0419c872900a60b642c282e51add0b063eb872905b20b0415c878d021d0b960298729294614a40878acd1a06092a148c72905b2025c2948d610571098e657867a847f1fcc239419f8ff611ca004c18f15922a9419c8e7d1c8216dc2d580f90afa167c99485e5006e114449e8ad5181e311c004418f8496067c293846908d6014c2de8ca303ca0ce411f818f00f6045c5668015059a098a0c7c23f049611a419c846b033e14b413d85bd00a607940ab8ca3031e0a449a087230a120984106930a85231c5c374418f80a616f419c81e522a2092c23494df033e120413087d50b621bd41068acd089a063a11fc339049611a4235819f0a5a09ec29380530b7a328c0f28291002a045c24c82e508c608fa24cc0530b7a328c125819f0a4e0ce40f2846908d614b413d8291002a126438b822f0936063c20d85b10fa91266125846907ef537c1c8cb6315990a460298093046608ac8a8934107224f8a0cfd18f08d211ac02985bd1946079419c8291033e024c1668233045645441f28acd27c620c471c8391889614220cfc0530b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x41406e8155024e097c10d81a106720b6439c800908e61d3c70d81e1031e03c4716838701cd04ae29193730245049e08280dd033a041419c80290b0a037400481a105b604ac16c814f02aa4bd441c81a3042215f409385a703d601940f2821b042642fc1cb872f0a460044488893d03ee1a2428687b91ade229c02681871c7a11ba0fbc62b0cea4d643e38711030d049e16c92f500ca20e40d186a303ca053c1098739212246b4346807123be072c29587b90cb20f1404d825d2396049c0fb8623030e150434786f317ed08460f285b3109a4c92095c339020a00a406e82d9029e0ffc1b0812b1072079497a85b3034621340328f1100e1022604481ea82570ce4082802901ba002416c814f06c2097c1ff815504361ce409585a10422118c03681e101d6063c2bb881f0bd6183a108c25f039b18c418d412b8672041401480dd0012068416c814f04be084c2c2840b02aa086c12b81eb088e04ac4ad895912ae31cc6238c031e620c747368005055e1c3418c87e9035310ec2c3412b820a037409581e108c504ae082802901ba05540d0833905b2053c109821b04be111c09581a903d61ce404f83ab14d605bc23141a98e720ce423390d30cde073c04f83ab02de067670d80348257111c0958339020a037400482d902aa086c39c838307b238b40c7874f08e504ae19c81050052037400482d9029e097c0aa821b04261ce40958383100e26ac4d289af18e6300c4af819d03d6111c00283ab0632264c2c381cf1f21067619c81050052037416c814f06c201941ff85a10aee03ac231412b820a037416c812b08c5055616c8c75105e0a8a0a7c0530e5235bc14c8264820b00248c786c10341037611f814f0f960414014815506d6037410982210342161439c80090672086c3b58353039a26dc0ce81e50b4e06a4021848104220ffc1148065283a137c30293fb05a6063c18f881f0a46174c36e42298086169c0f2905d0d0a15dc00a862b059a08cc40f837b075608e407042118f961ab45bb8ba50bc626b482e92f7100e00542918383059a0c7c1ee41a98afa1504091419d843608840ce825e829f0414014815506d603741098221034216140048339029e097c0d4821b033b067423f85a1035506a606e82b4833b088412f851b034204a439c821b0ed60d4c10e8211033a0054114829f04661e4c0e786eb086a07cc4888959136e11d47e48e690351067604b845b033a1642114c21b03421ce400a82cd045226dc1d342118126045c2c9819d8cfe434c9018958829f08840f285a7033a053c10d835305f206ac02182110e7209e403782d305360f740c7831f0a4600441c392f70dba1a6c4db8e2d135639fc27b81b11212208c134414f8eb6053a17cc2130442086c1a98dcd0bc617b431185910d0a116c24042e585fa3e3a147c5110efa35d45ca410581ba00240148585034205540f582b506d61ce43b5801d02461daa00ec21b0442095c13d85ef0be20a3c4b189a5063a201c29d82f9003a1abc08288d8803b1c3400e877f0efa1fa41da8bac851f300c62e803c84f7086c85e80e682ab0374014833904f616f40ce87f302aa0d4a0cec1e5033a1daa13dc473001200a42c280dd0fe6097c1a9807b03d6111c052822104360a0c23281a104ae1ce413d828f12ca311c18e8807233a351c736806305f22414707428f8f9624f44db8b951cd200148ac87e70632242c1fa858884f71dac10d81a10e7207344db8c9b01cd07364b28c470701055603d805303ca16f47ed915102aa07240e6806527f650720e6c7170d0e1a1403a852d27f61dd20cec83103461dbc26c849682f7002419e8ef4829f37ec41884970c1a136403840dd81ba00a6004817b067a06740e6874b1f4e537c8c7875700520ce413d86fb0e16014c2de8caf081a50ec00a828f21ea053a13dd18f03c20ce413d82c780a639f4750840d26161134284427b8df6537a0e6c009266205ea0cec473033a15f40bd918f0e961d5ca6f81c10df50676004817b067a463c01487390672154c239874b0eae1d4ca6f81e1157a35142c5872302ae2ab40ce8319075a0074276419d87222ab20cac76d03c20e5c04f41578b56014c293853702ae0054053819d2a1105ee244800903420cec0c9817b03c209ea0bdc2e5032a087410d81a100521ce419c817b136e311c00888070a460e0c37e417b85ca065410e825f0436088400481a105b600a419c8e6902f60f840e683ad058e148a0e6c1cd04bd05ee39c83ab063e207c40e84f70a4600d4318877f0f461fa41c391830dba1a6c3ab88a1117226ac084817b11923df418243a784be0f941d581cd903e03c401a419585ca086c110800903420cec0c980290e720ce40f28195002a0b3411489b7074e0f741d581cc874f0ce439c81a105ca086c004833b032607940148195002a0b3411489b704420b1c29183ad03990b1e1cb827a8453311c00888070a460e0c1dd83dc839b20743bb87792932061a0cac00903420cec0c981e505ca086c11082db00521ce40d2847b058e0e0c40389ab134a235460184730eaa1d5c8ef81950a460eb434d881f20b63db427b862b0fce073445980f904520caa163c27b067200240d0833b03260794014822105ca086c23d83dd058e0e9c8da447b834a0b6c39c83ab063e072c2918011070e460c36e869b136e38b44d5881d09ee) (q (ReplayFast.packedGroup 6 0x8fc10d82210342041409480090afa14fc2fa803b0ac24ffc17d8d571012321c07541d58b56014c6cd8526828b18c42a085e51a7a256c4ac89571266250c601855d0baa206c0a28409080213c448e41b192e224cc3bc86f7172e15843e58f350c76067200ec00b056a00720cece290da61b44112843c809f06e484187f0803b002c10d82210012068416d825700520414027865f033a1ddc51b87790efe1df40c380a50362161439d801d0af21fec29183ad00220e1c97b86dd136e38b405389aa803b086c110873b03d6007409141cd875a1a6a0d8c70b03621cdc3fd81fd0d6233fc13741b18d7a122c0d886b1237506c62d985710d621d9a0d1c01103110676005821b0342068c4db80110339068e0058009170a06220cfce7f103613a440e419d833e148a0cdc5a718ee11ac51041898a4605f63fd803481b700d4056d2b301cd013e014800b0342086c12f8009020a02b402781cd0442084c12f851b0436095c06d81250bf217a40be870d071a1d0c71683ad02dd05f6110825f043605140bdc9b7002205be301852282d31dfc15941459cfe39a4159881a824b036c336866912b2255c3bf877d188e300c65888051cd2066a06dce6d0bf640da027c1eb04be086c027838f1cda06240be89a517da382c291819d053a0dca027c25f0436088412b8129009e198c31d8639108a1dfc1d98c910e821d0c4df404f84be086c110812901d626e44db89bb137a244c6238d911962257c110821304be146c12b812901b6013a075ce7f1cd2206c3be8844810f1adc6f680e1010d036e110821304be146c376836b0cce178c2fa81ab0b421adc2b88ded01c102b611082130a360b6c12b81290af2412431a8187028a0494376836b02d234f4869866f0a2a17d40e780eb0356269446286b719621ac46f686bf0d7a02b438c89bf03fe10a444083b500e2036c0b78803060905a631a814512b2255c6238c0322ae3cc46588e7f1a161fa43d08e510e19049631a81450a360494337895912ae311c60191571e6232c473f80850fd2230c38682a70e8217e44d441459fe2355473641258c6a146c07589a512ae261c4878cb1009f34f428a870d0e3217d44df885f117e240c03f804f0592105439d8d0681d7300c8ab8f311cfe2112055ceeb0dc5002e004833d18de002419e817b157a05140828129075a03ac2be800b024a162c029871700f62ab429f80ab156217d427f8d0100762e3c68c40ab801602aa0abc1e50b7a0b1a092c263001705140148105021e162c1fb8145020a002c1c1833905b24bd4014810f0e2204947a483cf08e504963c68e9d0f85043e0878095052103ae1b7814500160e0c01481050672055c075858503461142075c2d925ea1c444e380e50d6e2f2c2618ded03c203ac1ee92b9059e071c092856902a1055ea6f8009067a05146a2858b01ca16a43ea414580120cf455a814500120cf455a800b070600a4082833905b21f5437686f90de2162c2c28053058216fc15c95090f860784297807081bb45440e481c70b8601c41e9807527f5029e0d887e90c9205842e9886b1155002e3ea80dd0eee029c004833d0052041437681570d6e37b4070800b156a0394358858b23fe1af4380842915720b643e18f0d0dc5055e3768009067a00a408285850b521bfc37882d90f86162c55a8529021d03760538009067a00a408283390faa1bb40b480dd0b0a16a437f84690b1503762d981e50d6e37b406e80e1157a055c2b841a380a616dc1fc810e82d3002419e8ab102d226dc5c2881b154e0676318860282d3002419e823f157a311c40480bb0635055e8dd82d30bc646ec66c919f154e0eac1ca83dc824f0b041eb40dd8c2616cc2b7842914c9029e004833d014e08fc55e40a78afa029c2f68009067a40f2055c10503ca002419e94df067235142c585bd0faa14e416385a8814f0414004833d01562ac40f2880101ba537c2be8339101226ac4998d450b1616f47ed8e7d0192344c2cf807b014e43a425b842b02ad02ae004833d01ba537c2be81050672197c2fa8da9101216144d5893318e635143ea858b0dda14e403d8aad07e202ac4ed40dd8afa002419e8029020a04a419c82d901ba4bd45588127157a17d440489a5135e300c4af87d51f261bb40b48aa7033a0f746d881cf0ce214343e182c11dd6162c7018ab4833b002419e82d9005204141d5831f077a467c14887770b161f0c70184fb207505a640489a5180639a44d7895f17da0eb41718cd91c160ddc3bb82a90f861f8c28688a30ce205f40ea412785b24bd4558882f27860f9c2f181cf0fee3f9c0bb8aa681bb002419e80dd157a0c844d3882f00120cf416c8029020a1cac64284d50b163a34701858517962ad206ec57d00120cf40938ab105b200a408283390bea20244d289af1806257c3ea86ed02e60fc406e858b0e920b0415c83d7012e0f640ab40dd80120cf43ea86ed100200a408284651d1a380c2c28ab501ba0f641e58ca102d105ce40d8d1b0ccd05a6315863102e5037616c80dd22760eac9f38eea824f15f4004833d00520414332883903ca0eac1cc8abd01ba441c40485e30dde0c7c93587d500120cf4234858b107200a437686f90dfe44ec55a85851dd62f2c26181690c66122c27e40dd934a300c3ea881d0dda49fa014c127020a0374014858506720b640a78450824f) (ReplayFast.packedGroup 6 0x14ea19dc2d90e5220bc642832107ae1e7440b933305865302151c04b07a61fcc16c8729105e32141908465056a2c2c0cb8de3074a012c16c882f0a820a8c1a787f707ce274c0e783ab067618c42f28d7b18690cee5988ab1276a2a5c5d5834113f50a8e2a08de300120cec15183dd16622a64a30907087bb1bc45998acd026e2a6a1e9c7f3032e0ef401a43cf9566340c55a43bda94e1f521d2c04b077a07940aa83670b4e0e948488a64877b065c02587f30b8a00d4a5383a70fb509ce16c882f09221e7489182c30a620c841398a64870b077c1e083e4832f012c3888fef032e0cdc01a437b99823e04208413781aa0b6c49487d12602309c44b884b0be617dc2b18d3f0406147401580fb026d0a2618f83e2847f1c4449789391712212c0348d3f043e07fc0994197905e1e1c3a68a7280970ad402583a317c60dea0b5cf930cce19ac0b580611089012e7f3804b169e0a241bd87530faa1f6400483bd185e52a2025c38505120dec34c81970fe60cdc51a8b350c62206c4dc89bd126631cc4af823f185e014c3188b63161215042f2804b0cd62c640e785ab1a5d08fe51a86311036351434c8aed16c6179457b823f02c50ef62df872300a637b435e86b908364dba1c2cf1906f61fcc3908d4515f10a261c283bd05120dea1dec7f3156e0eee5e88a9c847b2f1c11e43a7a65e2ada1ccca9106822aaa035c34f0b3a4c8c6e8806b0c5d0e5628d8190800f14fc6018e69000d0e4656f8ae115b23d8456b4147a642051a1c0c7170831065e1bd8197070a0e043f98b4f071735145b187d915ee0edc38f438586f60cdc1c0c3a317c5065e1bd8c2f032e0bac19b41978fe62adc0cb837a86ff158c35a80cf11b10a46148836a86f71fcc59f8da9169d0dde555853f15590dd62a08e70869752a43ea433d8b921dea19dc0090fb50cde00487d886370fa41f94319844621d2025c5e50a261574316863f21d60fac0258f4286230d2422b42fd8f0e46aa025c5f300950be62a08c350bca34ca171c0df06210b4e075866a859f317c4f242cd966e2d8c59942c992ca303c4a393a70d650b1e2da82ca8577305c1a586568567278c11a877724460cda151d1a915650a7e5ff886a8537188c2c842918b461bb409a84531c0d099e229949718ee2e0a131c1350fa909764b28c0f128e4e9c5de423f8e16535c2ed82c30ced08e616e81b911c222ec1c2871884532cc437f8af280d701ac1c54225a232206c3188b14836f135429e41a9986a131458a41a5875201c20cec1f107520086116802082f312ac046416182f2031a051c0a31595041e32281a8820b07942d9884c815b06dc8c940878f9e0dd42eb40798496148c2169094808b17b44e7864e807b096c12e872900a900ee8f1808c805317b45d74023883a0b64539871110721f0c9cb852f09ae0d6200ec03b13b50026004831a8017048c01a40098016002411f821a8013008c00e879f0012002c0d08105025200a4291807904be17a40f5863d0a8e095c0228c73020e00f44db89bd188e250c901895f1cda3f3426887451f1101e600e8105067209c41bf86a2808b26e40f5863d04be17a473480448053002c01181eb0012068431e82a0804701e400e82d90012002c0148105067211cc3f9821b03da061c05682710d460e0c0118585010e4a8c298852b23be048c10986f30d1e0684291801112de224c46983ab0af20b6c12b812902c2089447588ed11de372c455892d136223d42a081ab034a01fc3c1819c834b15342bc8129045208e40d28643002a0aec39b84a1207217642f18f50847312f43f391271112042a114c15f02ba17443f4880d0e8e1c32112c1a10a4600444b7889311a6095c10492e302be099c0ce87370f0612d43f383e9111212f4085912682c3153c0b08856810f169c351827105b21e2c3c491310ca60ef40da859723da49ac14b8a550f6a0972011c5a70d4620e40f281ed05b21c746e080870f2a06343c5913118ee06d42cb86590046117a056c00b08e602b4004421187661e0c112897c83fb351c5ba88f4810f1c7404341f7877a36c2056c25f0fe6086c05681a083db0b6438881d503bb3dd42678f0d079d075638882d90d46461c0c68eeb2262194c91b415787321a8a095c82f07924ae41e288171d16487a03cc01d00160684014810500120ce403c82c107ae097c417821b015a00d206ec011228902b63fd812a80eb16dc0e0807b0e2e014c0f280dd1fb50076239800b047e086c00e8029015a01d43918c81042101d603a800b047e04140ab801c815b01d4005823f003a0414056815786a601ec0f681ea815b01d411f801d001604140048339015a01ec0ab8446815b086c11081a1030e1de405641c987c20e5c0ea4075801608fc10d8221003a0684082807500f6061c3bc881b03e626da06dc9331156501c2b24075801608fc10d8105003a014c19c81eb03ee07942de8fdb22a2071c0e480db0bc60774342852d03fa0d4c38b807527f601c40e082118afa17b409141fd803a04142de800b047e086c11081a104ae002419c815703ce061c2be853f0bda246407340db803a04140fb8339001608fc10d8221034200240fe873b02e2055c0c3877901b507f600581eb047e07f400441f7801607ac11f821b0442041400e800904be07dc38d85850e76145c0fec27b024507de005825f03d6))) (q (ReplayFast.packedGroup 6 0x330c125402785b2007c41c834f070a00f411883c314ed006e02681710036061c34781ab0342009c10983610de600ac01792e90a82002a017c04b030e1bcc347821b04ae197c3cf813b0a8a150c017815304021fc40aa8203057617f438c4155871e17fc86b4153980e2ef2017c04b0f3e197c12b821b0276150429f81eb0c46150c2a286f301aa155c0c9802f1eaa092c527810b81aa035c3a387450e1a00b444385590446234c6a183250366042a09dc6f30d1e0974a1b827311522fdc839891112de17f44b18747019e224c5de8201031900ae379868f035600ac039c7cf05de0bc460d402b8de61a3c0d587cf04ba25bc449891105b6092c16e85230f3e00ac60c8c1b0e7200d40ff83b90d4601ca015c04b05c20b7c3e786f30d1e06ac10d82570cbe035c17b82f5286244ac2fe89ab063a0632013c01b009a061c0d581a102e200ac19c8009051a009c29f854103d6168c513829b02aa112c227811f002a0efc11b402780120ce40d581a10276012c34788a9118a086c01390730d520c141c1838710720b641ef814f8772148a013c0c901aa064c2de8053004e0b1c0a9843503d603e4797413b8d1e22a44b1894712de0ce43478729225a007c16c87390eee1abc719917480a3007c3c580348057012c00d804d02e2061c34781ab0342086c028802b0e8e0e3410182ff119623144648ba5115226ac3598555101900ae028804d003600ac0b8406185b20d9c0a7402b830e1a3c0d581a1005601842a08623107244b49bf87130ea200d2030c04b0356086c41c912d0e7200a472d86230bc64dfa015c04b04360c3423281870d1e095c0f5835f0a7e3ea44dc89471152224449e896f125e319402b870d00561fa43c182af103a18ac1558cbf0db2064c2bf908880a3012c026801b030e05c40d580510dda14cc34781a1043601843a3838d04060c744d58dcb11921acc18383ff01aa064c2de8e2e80c3012c02681a10036061c0b881ab0d1e086c12b813b05be1f3c030918b0bfe035c0de82888277012c16f82e100620b6c12582dd0a461f3c2328839225a0b641dc834f0e720d440cc83e50592064c25d81cf11220354015813a80a3061c0d08171024e0a8c02842bb8a8a21cc018853b0ace25a42bd40518096068410d82bb0096086c0d08051061b0e3c2ff80d72035014602588390b4614cc232868f0436095c18685410a8a150c311937f197e1a2c2f18193039e259c06a870d0e32217c3f8855911220142186c04b08ca1a3c10d8257128e22a444888d312de26dc4b188cd16da15ec386885f0fd2443c868824b058e064c06a805180a204ea0dec38f0bfe06f42b042bb8e8e0ad61c68203202d0a8e0d0828d85ba0622144c05d11c509ce1c785ff01ae42da0dec9391266212c4d583070d562032093c04b03d614fc0c3868f0436095c7d4818f127a25bc4db8c6516da1f8c093835f115226ac4b1831d231615ec29d412784ae0b6c16f8126831f25946078c470ab2251c18e918b05c200c49eb8562831b018c29d89270fde1484201843908d9049e17088990559013600d83bd003601340938b3d031a52fa093c01b077a049c0c6ccbf004e1f5c52886a2824f013400d8126827b168c299937f0d1a19e463b41278faa1bc46fc407390720b641a78385007a1e2c118884f254501361e7801b824e04f400d81bd0069006e093813d04e60a24109836113de0024125804b0e22068416d8787043620e40f282d906ce1a8c0609065031a063c3e3831f00e61434291804d0022234c488832508de087c21a801a8513012c139812703d606ac0b8821b0246055c2f6811a84e7049c01a423b80222b920dec7870e2233fc6d3819a832f1e1c00f41578f0e048c8e78a4a82ab188c2c9414d8b92002209ec04b027a086c0d081ab032603540a6878713de002441c8a730e721fec1b4414d806a04f609e8336827f188c5c1413d827a27bc1dd413d93de2ada095c3970511049e05c833681e7012c5a940b990720b641a78385078d01f616c871119a901ae58d8acf0c6a001a025c04b00d604f4079804b00d61d7438e9123105e0b64749834f178e0f7c668832080d71fdc09f804b024e171405c8055025601ac3f9807d163504ae41783a312aa10941e6811103be31d490f90ce80fb3f9c31e85470fe6012c093813f01723aec0048ae5159e01f454e40b9905e02e2079c0f30095049e025813f01e70f4c41783a306b6255421283cd0fee06f463a812b05b220bc3948c85024e0c84079413f80961fcc9128059056902e60f28157018101f61d68d6480d7012c41782d900fa01ac3ae871d0fe6448c09e80b907ae04fc19d40b9905e1d7405c413f809601f4035813d0e3a1d74891882f05b23a4c6e0823b1dd61ac47a4828d06f504f6417871d0fe61d746e0813f04e501f641783a306b610944aa87f7079a06f463a830f102e0c3410a8dfb23ce053406282bb025501ae0258197074a0a8c03582d9105e05542d0836707ae04f432b85a1027a01f47f387f7105e4ae4325812b0b220f9c5f588151ea104f641783df07ca0c8440a8f51204a135409e87c5213232e2035c2b500960a8c417819705b20f4c03583bc87a70cdc15a406b80d61ca45e38e9524650a8e025882f054605541e983d790fe049a151c2a31fcd0a1e16d80d5181e308c230830319c60a1c354887327ba) (q (ReplayFast.packedGroup 6 0x166c8708136831f006c09e82d9069e09540aa803d101e07fc04c8da3177505562cd859118ee19e4932413d907204f48f2912c829b16bc00f92ef0f15007641c878b0f7e1f04295801c8283151c2a4854b0c0a20f48948867185504fe10f81328273067c3d5413798ee1642095cb8918060eb45ed881e824f010c2298bd681ff166c07f4115875a01a427b8243049d042e0258fe880eb006c1b381c11fb6014c03a8caf022a0db400a40ff8e223e643c38f7519fe369c9078c77023a164a03dc73903ba005a039cc5d1806151c31e911909ea319415784b880c31c4439c80170f0e461a02bc7110b5e14cc86f8db904ce2f9408e8eea809b14ac01fc1e30255007616880148037012c00d801d06a6012c00e81ab043605c400d8221007e097c23f8213029a012c00e81710436006c110873b007e06ac12f85f5100a26bc4af89a5180626ac464893308fe084c0d082570b92092c16d8e691cfe0c34026807b0326035469f8f93040621a2026c04b043606ac12f85f5088e08dc169403f809a002419c801b00ae00fc1b54057809a012c00e800902e2086c00d82210e7606ac0d080571356372c49980730f9614fc356806103d501ce0d581710b92084c1b082e480af012c10d873b22da01ca026c01b003a01340d581a102e208841b58057136e03fc4d588c911a6095c085813f03d614fc5ca85c904960b6c8688e7f11561fa434e829e8217012c1b581710436088439d85ed0b92092c01a829104f607aa07fc04b04361cec12b918b25ee45b40858523027e26540f5824b1c022e5422e40578096086c39d8257188e308c008918b063a41848b685230a7604fc4ca81eb049614fc16d894711b21a745ff404d803a05c40d5801b044201344698989136e015a030d22f06c1015e025821b0e76068412b806104960b6c8688e7f061a03fc08589ab1b9624cc093870d080a151402b4127871a080c748410b863a418438640ff8fd205a4275907c80c3012c10d81a10e76018412b8073135624cc46486030a460da45e080c901aa064c07f88f91ebe34640f540ff8bfe17f446489331b961cec5e08cf311f2155c1bf947880e7012c10d92f702dd01862a085ed22da481c4d58dcb1266015c2ae840711f23a44357838d0d2600b2026c04b003a05c410d801b044206ac0d08257188e418439d8805231625944428c23181e063c2ad837e803b012c00d801d06c900c60918016803b007400d877a803b05343ec401b809600740048317009a086c0d5801b04be17d40d0817104ae01840c3868f0062084c1b087970de601cc97480ff0e8e1d142a285430216064c1a18cc311be148c19a867d1355042e025868f0de60f6c10d85f501aa36dc4978935181e300c5df8ba512b22db45de8cb504020fca018c061009a061c00d801d00120c5c12f81ab034205c407f887f02e2061c34780090342064c018827281ff012c347821b04be17d412b844703d614fc4688fa92192207c157849511ed018600e800900fa053400ec04b0036013412f81ab00c2084c10d85f5034205c412b801d030e1bcc3cb81270af203fc12582db286e15142a1810b03e903fe025821b04be1e5c3a3868f0de64e242fa825701fe0c34a1b82790a76064c4398cc30402225429140ff805609740c9401d8096006c026825f035601841b0821b0bea068403e824b0e22007407f8367006a427c0f6821f0e721fec40285231356235403440ff8096084c10d81ab04be17d40b8819301aa36dc499823f135604e4291401d8096086c12f85f503d608dc29f801c80c3013400d81ab009605540c384650436097c2fa81a10e520b64144824b01fe064c160806100a61f5c1b382b915061f0c6b7822b284a07fc8e5850d27f622540e78523028219c207fc04b04360b6c18681710d1e097c2fa825701aa04dc80d85450a860e340fa828711a625644db80ff1f2622c419283b307e621a460a8ce283eb012c10d825f0bea0b6c80d838d070e0c340b8868f04ae4e2410882bb0a7608046718223116e07d446542898096086c0b881a104be05540c3868f0bea0a240188279032621fc0f5853f1d1e1a94a1942798096086c12f85f501aa41c480d838702dd00c6025834f05b21ca410d85f5034205c43e782dd05be0b84291828d19ca15749ff81930062014c13c8d6e851b0c5c497805b0c050a260b8825f030e1a3c09385df03260974139d07100150976025834f0d1e086c2fa87cf05ba0b7c170818f0a4625644b789b707723e4c65a8b6d06364c8a11bc04b0436097c2fa8447173a07aa087c5c900c2043a0abd0e500690556025821b04be17d40b8803521ca048c0f5811b02ad01363ec8009009a0ef403ec07d02aa01520dec04b1d1a2bfa0aac235078e0f0474d404d8fb200240268b070b920c4a026c04b0fb2002400d804d168a49e45988ab3031a0d042e48a99167a177c58b8b3113e249ec3ea81538a1e206c36586c923f101363ec80090b92054c3ec801b001201342e4834102aa21fc0d9d4bf153505563ec801b009a00241a085c902aa063468185f505b21ca454d8b192516018429f869f12b226dc0b9418d8bea0bc41768be91b8d05566818b3282a7012c6818b4c809b0f3c026813ba45e0022026c04b15622af42fa89d100120fc455682a518e63e7c07c9226805f20e40f29263059500ae16e82db0a46) (ReplayFast.packedGroup 6 0x684019818701ce092c0bf852305b6004c00d81710de6084c3478035225a1ce410d8603027a05342f1808881cf004c00d87d9006605c40c386f3042600d40d085af01ce14cc10d8011136e20e400f912d069e1ddc40d881d0c560eac14a8682809b148c0268034814b1f6410d81a10022234c0ba81930026006c087806280af1f6410d81a10022234c00d80130b361c44912805704963c8c03480f9043e164c0998c77216a333ca2e4083826e0ee41658455276d018e16d871105b2086c00883ad11a60c941938ba3043e03e40c981330b6604149cc829723f500ce3ec80350ff61f6410d8171034200cc03182210e760ad40f582570a460b7497b8011070e26ac4d289b7202e2fb45ca82010246151c26288ab10ce21ac45c898e80c71f640f5801300c6048c31e808301cd01363c3883905b21c4453987c7009a386a041c1a104360a8405c824a80c71f640f5801b002605c40d08839030e018c073821b056a1a3c12b82dd00220e1c8c1896f136e405c4d589a5271e2db41008dcb11562fb40a086ad0a92152c109840b0fe222ec0ad894e80c71f640b8818703d6086c3a3874500c61fec2a3863d0d1e068410d82570a46029416e8f210be245743c0886280c71f640b8821b0342006c00986030a4600444b789b716da1a3c9c789110e8a1d1c39c865f0aa60b6489682130fca10fc3bb86d52546143403194ab1129018e10d81a10a460e1c16e82570c02398c0c188c517da22a497682090a92152c0f783b107e500ce3ec80350036004c2cd87d902e200cc13d87fb0442068410d852325ee13e44d2812b049500ce019801b00261f640d0812302e2039c10d825700c603fc0c340638d1e0b740088387230625bc4db9017135626944668b6d040608046e588ab17da018c8e880828067006c00987d902e2086c39d822101fe1f6410d817102461d143a381a1030e1a3c01987fb014b068410d82570a460cd416e88951356269410088ab17da020e2a68238806705c40c3821b0e8a1d1c12b85f1047e039c347801112de26dc4668b6d10c600cc3f4406385ba396c0dc85b880970a7429140138fb2012c00980a4809f0c746a38e6d0e19006610d8387054238b4280824a8027012c3ec8013088e068400d801902e2061c01a80e70de6084c37681eb088e097c10d825705ba00440bf893d136e092c529881f055e206c1cd861b0d96064c4d585872856232400082011781012e3ec801302e2018c13d817d044207ac223825f0342086c2918011054224f44db824b1cce416c40d8b95046a1fa43f387770dd6090c80540198312068410d82a1244a092a009c7d90036004c13d801907020daa00cc7d902e2004c13d81a1006a097c073821b04421cec97b80111356234c4c489b71b96006427c922f146e3424109401984360a0c39d824b1cce416c08a40138fb2006c0b880630026061c376801903121f640d0821b003600444699183135623245e081ff244a092c034882d027d006610d803521ca012a009c6ed04be1b1c3798213038200d40c986f304261a3c37681a10436095c00c801306de048c3188e3707a2480c4d587810f061b3446989b71192207c1d5808304960b6c86883290fce1fa407d804f1172080443682ff04fa09aa041c2cb276e14a4162401383260b6437982130d1e068410d82570a460da416e80112306032c4db89ab14a6399c46488ab178207fc100817f04960d3c01e8231002618c42a682af07e5004e2bc8553002619fc1f4808282ff004446980dd0d9a01a2041d3b724662f1a02dc21b002226dc40f82a107564edc12540198de61e7c10d82570d4e0b1c0918083135626944648c030032016a041c631043617a412b82c70a461d143a3868f0f3e39b411f817f00b626dc4de895f0592138c04182cb04960b6c0fa88aa859730e487094048593095c3cf821b0a32434a02dc23f0c6217a43a2874714a60abc28c805b0fd2255c9c8417f92b626e452982af02fd0b1e3a28747002208ac4db823f14a6399c43191790fd1018e3ec80350ff6018a160c8fd149a22ba031c7d9003605c403181870342086c291801111a61c44912909f0496087c034404b85b21c4403d40458096011215dc04b0c990ae602586268557012c24640bb809602ea001c04b00050a8e025926c853f012c1b9429b809632a2148c04b25a506660258198851b012ca6742898096518a143c04b251d09ee025835284f3012c995427380964b92133c04b2611097602590be84ab012c502421d8096087210dc04b0435093e0258aa283db012c57f41af809618a2084c04b0ee5018e01a825f0aa61fec084405b8c62300c40f88fd0e8a1d1c2f48063047e24843f48e69035e07b402d417f903e14649c987e88213012c34781a10436095c29182dd00220e1c4b789b7119a2db473387e7010a1fa444088bd0486093c4038369202e26ac4d2810911562fb4976817f2789093e1c382dd0e8e08fc73685fb134a406c1918bed02fe4ea2121c04b04360684291838704ae08ac11f880706d2405c4d580cb0406372c202423f8e8e0f52115c38705ba17ec068901a842344b48f2814c8383167416c805306ce1f5c1cd90a7038107d616d868f0e321cf40dc88bd04020c620f6c54d0bd2128c2ec41dd8bd2016a0e0c2b90456139a0cfcc47207e1bc434788cd2146267c4318032826f)))) (q (q (ReplayFast.packedGroup 6 0x8ec4db8b3515ca478458d86350e5a0532044c74b0e3a020c34c8089050e3c0c76a828b05221fec76f825505b2337409182dd0bca1f54287911902e61b24771895881131d2c23280830e3a1a6416c879f011227d45998b1916124a2c0c685f50faa143c3818d0b02e60abc4bc895712fe34443c240898ff60222007cc0f059e003a044c74b0e3a0b643ea808905ba00444ac89b70246089404c81a90d921b2c58a8b05103247e204cc6310bd205ca044c74b0e3a1a644ec8adb15be4c8456c8279031a143c2af895902e5020e1aa805b00cf1f54a638b4680b70d54044871d05b21d2c7fb86b70d7e04dc214936f01c2085c261894904de408c3c586a102cd012600183410012006c1de8105005f1ca41cd40278092019c00180090672009c09f8034804f061c0b8800300120ce401781a10036009c10986f3043600d40018339001200bc00d80830b1a00444b7802700aa016a033c0490006002419c8067156a026409f8ab68133340c55940278b3614cc09e912d0232009c23884dd05320422033c00306720124004802f06822a6c05980930a66168c8968119004e1aec238405b90720b641c2878b02aa10d4407889d043e063c12d8ba5013226b45d387368093019c0be806704be016c024809d043617a40d080030326163419a89ab126600d485d80f1035502760018339001206840c982d902ea1c7412f821b0c06163407f81ab0bea02740ff803d04ca08c402a867f02321664090811f002a12bc00e404980b6019c0c381a100060024024807d8252097c10d83171986148c7eb8011075e0ec44db834314a61f8c46e404986721294024405b80ce097c0c381a10436000c004801b02e21a3c03e80bb0c62016c05c82130de60f6c0fe817d0c62086c2f481930342095c2c683351fae0b741c3903313560ebc1d881d3026223243f1853b04060c1205cc729023216741628bcd0b2214a405c405ba76e016c0a740bb8342000c0c9855304be095c10d857900120c5c052821302de1a3c37983db05ba00441c3896f136e2db473387e90f4622e402789ab134a23244558bed0aa20ab421e80cb017a0c14101894e814b04642ce859121c219fa03ecf571a96141419940678006002418b812b0d3201f40b6810f13a23bdc5588ab5151202ec31882a51c0624cc55480a50732019c2a091050baa157409880cd097e0fb42e5866b08261a5c4ab88ff0e2a0772087c16d000601f4095879f06822a5c1278a9b139a18c42f4810f0732003c7018959136e19ac157814082db05b481e4175845a235a0b6c07d00060d0470e41678e961e2c3e141198896113c5e393b6821f000c1a080a50127380c547407d8006002403e8ab50bbe124a03ec0030012330c08c807d012604a409583390bbe012410380fb821e03ec145410f8f3e17a40b38ae316120a347eb86310a82043a0b3c5e902ce00444db8e0323c21d640a6c011136e25648198141a21e05aa024c88305b21c7408c867f0b323d145e3850708aa13ec3e1876d02da0122095c0b3079d041654c8d03153502e6090864a8167006c0498003068206ca049c00300120ce4102407d92920022026c5e9160900762258e72800701f40018093025600743ec821b0342064c0d581eb1fb2092a00ec01d020a0534026401d809a041400e81410fb200d203ec093003a04ac026807d01661c144218b6b1bfa0aca059c7d903d501f600e812b13de0aea031c8c906061972001c04d020a000c36f804d020a007404980b9107203943ec8063034100fe47d9119170a2b6a001c04d003a03940498105025602cc7758839138e1c1403e82d9098629cc3e3861503c61ce429580150b9e00fc11991ad057e105c2ba80c90005018e29181eb00c6092a001c42f000502ce77587050dc602cc28285ce816716cc0f2883922e241bc059852b057a5032059c7051ef602cc8d64093809a0074095810502ea05fc04987d90356064c10d81a114ae1b7c29140938372024c3829249033505fe3828ea682eb1c146508e9f0b3620e438281df0ca61a1c2c991bb0166071ca064081a42a206a00ec01d0fb205f2007cc0f001e441200ec7d90a46086c0d08011127a061c00e812b020a0134040821302fe077c41c865302ea060c2d391ed022e1a1c29882d90cb20ae20bac65303be20e40ba40818a46086c0d0838705ba02540268181037206ac0f585ed126e02040c941b983be20e429981b882eb166c42681750d0d06e632985a30d1500763ec804d020a1c7400e41838356086c52b819282ff00e40f5401d803a00d20bac6150985059e7018ad682b708cc9f6414d907212148ef80c082831c1421b874b0f2a131a040c533010104fe41c871d05b20e1400e41378e3a37b2095c7d90015045641c86ef178e0f9200ec74b0039043e16089a4820b04143ec81ab02fa097c10d85f50342013438e8523112a07fc61d8034820b1f6402681a102fa0b6438e825f0436148c0088959136e04140f58d0b006a1ddc3a587c30a1a434c09141058a4603fe01a80f18e3a1d2c35b80f100b503ee70181ec814b1c7491a408987720d3c38e81951bda1adc9b780e1018e1af40b384290985015e16d873b25ee00440e680dd05420eb44d588d3136e0aa43be86dd02ea029a026c08900261f6402687d9244a092c0098839014a015c0f540e7842200d2044c7d90436) (q (ReplayFast.packedGroup 6 0x14e072825f0442084c28d821b0562092c01c80dd0a461394301403984361ddc51b923f0ff6087c29180b500d1009e00780030442061c3bc80130d32097c0d0821b004e07ac22390491a16084c4db80110a4600ac0d587fb0e4100ae2fa89b2804f003c0c3801304be068410d8093035617d4015819301aa00b429180270496011c85d854103ba24ba013c00f0342035412f821b0bea000c11081870ef2095c16d830d0072119437b8f350362020c31d898b1356009a01cc21b0342097c2fa800301aa0b6c80d838d061a08840c3877900261a6412b80390e8241846b38c91135618ec31c83b3126625c4031810d19ca2e5c265890d09e622c436c40398e1a1c6401c8903137224cc06d85670a86104a016c2dd1e7900ae007825f0436024c0d585f5000608840c387790342095c094802b061a00b4109851b0dee3cd4708863b0e821d0c4df870d0ce222fc4ae89571b22300c032402d86ce003c12f821b012606ac2fa80030442061c3bc821d0026068443f85bf04960374291802d09761d040388c9103c20eac0e4402d801e086c12b81a10006088412f8013030e024c0d5802b10fe092c016877901ba148c2df8723061a0d9c09485f5043a014c4d28c03103a00e41d5870d03920e340f0832300e2052c01a81ff1cf5014e18685f50ef232c402d919d0a761e9401c89b911aa014c4df86690c7228643f140538c76069c09240399cd201fa016c30d0bea1de40168989136e133473f80390e860e3470a8281064500b6232830d0bea1de434c8c471962016c830853b0e32240c029807f137225c47148873128e036c34a802c80ff39fc52987e880a7014c391836700fe39a41da8865137226ec69c88d51b22087c19387ab04c203e4286820d0e4a1262049c00f030e000c11080130662084c37b825f0a361de40d082570436024c0c980890a4608ac0088989136e123c14284cd20b62192049c00f000608840c3877904be068410d81290112148c00880dd136e0bcc40d4089801e05f2041c1870442084c37b825f0a36095c10d89b9136e26ec46a8c471b22020c7368cb1091e1334432401b8036010c11e40279cfe009a041ce6b1c99019e71b88050bda2c12027c8e713c1003e3ec8009001e1f543768fee804f32c402d906102d200e2007c0270fb2002402780030716003a032c285054e1eaa02dccb120c2462c386404f80062ae401387d900120d0454f800f076e0d2a024c5af03cd00be32383b1103d009e001802f0006009c2ee87d8808f0ee416593b70c3a12bc22a801d1e1e1a0201cc70d10ca04e2013c3370006009c017cab516c62ae2013c003059a00bc0138cc3001e1f64001831706960dbc34c80030e3638642fa818d0faa00e44fa8b4916324a2c2878c1d23e643bc1578d1311ee0bec8878d56807317d40018b6313fa4a240a98b1c805f000c1554027801e000c18b8129005e009c38d82cd0faa15ac2e685f50022440449e8959136e26ac7c98e6723e624cc1d78b97128217047cf8b63163900be43f802780060d2a007c2630007000c00792250011003e00180090672003c01782d91072009c09f84850e3a1c3c41c876d0332078c5e3804707cd009e0078049004e061c0278213006a07ac0d0821b03e624f401c8122809f039c00d4049801e000c0048339005e013c02483ce805f00bc0074049801e000c1a0802f1536000c017800906720124027c13f074d01260018341005e340c54c402f90720b6400180090d4603040f28bc7008e14ac38e801b0b66473434680652545003e013800f0342097c0f58447005e064c024871d05b2086c0d1825f043625644db80350e96026409140498342000c0c382570436002400d81710d1e0124379843f205636fc3c1805b188e004402785230fd2180c0e8914e80b724f44b789b70b0e227440f80f9043e0eac64c404982e2154c12b821b03121a3c16e8011070e50ac4ac89b7103e3224433861b120226ac2648dcb119222ac2a5883d04021acc18280d1047d00be0178027001e111c0f581a1000600240248213030e00d421f812904be086c02d81ab0a7e17d41fd87fb1a023ea417d80d70a460ec41d788451aad01260178027001e061c0d084650252111c12f821b0f3e1c6c0d585f5006a1fec2918387029a1e0c14f402f8252009c007844703d6097c0c381a104ae086c0b8868f005e084c379843f07b640ac3c180490006002418b83428093237446f87e3009e26ac4d28c73180613bc2c3402f8036000c0178008801f003c55a84930006009c0078ab50092340c559871d00ce109c7fb83a680cf2ab455892bd1dee27441bb8253073217d43ea82a501b231cc68586cb0b0101262498d0315662ac41aa8465155a4af477b89d100060ce43cf837715563ea42fa87d5054a24cc63989db1a26160c2c083eb01fa032407c86cb13ce19a2007c02700060d04024800f15262a5c54d809300060e9c232863500060d044e6824f0d321e7c3a58d89073206342fa850f055e1fec0a6858c801f003c03387fb0092003c00180090682020c3ea85a501f6048a007c0030012009c024808901e6000c0048049004e022423280830e3a0b6419c879f013a0ee470c81950c06003c4ac89b701322cd204ec0490d32000c1a080270f3e02744fa8b3316322c249458ae304ce063428782af0299027600183410f3e) (ReplayFast.packedGroup 6 0x244297842308e10076000887f02321ca4232885521c20ce4052867f0b32048400a84e30a52007400b80cd0eee140c06789a51452201c2f18383245a13f2067cb351bc600045df8c030af2399c40e83ab075e4c8c9c687e707d2087c485844528890336000801d05b21f0c285825d09a612bc2dd93bb261500763c4801c8183000457188550181032e57180c19a062b8205ec0010e160b5a05dc0010e0a0b5a05cc091000102d693c86ff251902ce0008711011e0d6c2d081d501da044c0da947d0c95027656b86ff15c10086000808f14464384048879100de12a439b81f904de093401040438002166c4e5801900860d6c920856f00aa06dc82e8015046648c204cc7870e220b648c384cf0f863c347ba409380021c441b8404d8bda0132044c5af024d021606280008107468c000407f9072077c31983ee80fb000400f8709273901d6000808f225901a654b8a8b19362a4a010c00106920082032cc4b0001018e629800080b700048fa8be280af0b3c4f0404b800220e41a3806d03c6182454686ef178d012627081790ae900260018008808f29b40004041800216bc260403980020d6c311937f225a178438940338006441c0c59104805f04d4a5390e103721952016c001020220e41a3838500571ce400b878b0f89009e6818f0a803b12c4285401b907200042cd89cb144e006c5e383bf0ca232dc94f91550c22083c958401b800204041a3859b13964e34546806f0bce45543838c768033000410a820b23760692009c00105b209041ad859b274a109460f85310c22179c19681df196e4a8c53b803c80230d34000400f800203b4920860f0c1616ea004c5e90d21000e1758001800200740098c2f00110006007801903d6000c00e8013001208840d0821b02e21cec00d8193132a1724291821306d6004497b828f127a26dc4d5905b00ca048c31e854712d640a44848000803704a4007821b000608840b8873b003207ac00e801300120c5c0d089950b920d0c291821306d62374008828f136e416c01787e28033007400980090562004c004801d00320ce400d401d801e061c00c80030442068410d8027032600ac0f5804b035614fc00e8213208205bc37b8fa90ef20b74008942d127a25bc4db86950d2e11dc82d8000803b003c013819303420064015804b0356000c110801d0d3211940c4818703d614fc7d4877904ae086c16e801110b224f44db85fd18ca2074020886713562404499835f280e3152015c00f02fa003c01381930032068410d852300560e1c0d580d516e6002a013c00f030e009c109802d03d610fc00182210dee04a43bc80190026002418b81a104ae086c02583430356237c472853f00b63ea46c389ab134a191c4b88c03228e0212016c019002612b400440278032007400983b700110076007800304f5006600c801300120074007825f0342009c03181ea804f006400e80130562002200cc00f0436000c11081710e76004c004801d0342009c22389950032148a013c00f0436000c11081710e76007412f801300120684013821306d6146c4ca84f90a4628dc1c38e12804f04ec009401d801e061c12f80030442086c13d8779050600b40d5801d03d6111c0138d0a803b003c12f821b005a06ac2fa800304421de40098009034200e4019801d0a46084c00883870a361bdc79a8989136e06448cf403984be086c2fa807d0c62150469d8192803b003c12f821b005a06ac2fa800304421de40098009067206840198523070e467c1d59323003a12cc01a4033802600246618046805b000c00782210ef2097c10d802d03d641241098427006629ec1e84033801e086c0d081eb02f6342a016c003001e08843bc825f0342086c044852300220cc44c489b70426206c40e86f70729004e007817d0066004c016800f0342086c2918011136e00e40f5863d22320a843bb94d7049500e610d801111a61c2c158824b01ba277c0344033801e002a009c00f04ae086c00182210066004c01681a106d61724125865f02e21bb403a819300ae0622016c003001e08840d08039035600b4024818880cb003c01a404983d6061c12b821b05ba00441c389b7005e416c5ca8041135623241af83010d2a1a5c06783f2805b022400780390356000c11081870ef2004c0d0821b0a46037412584ad0326035401685ed001500e6007801300720122025c00f009307ac025800304f608840c3804904264104301404b800608840c3877904f6068410d85230092004406e821312de26dc37b843f10f200bc82d8b95044d00e600980890057166c007800304f608840c387790342086c2918049002203744db824b10362074256834f0c560eac2c8932308aa10845228572804f07ac10d85f5000608840d0802b08ca058a009c00f04be086c02581ab0bea009c0098699000608840d08257007207ac223806304960b6c11b8479061a143c1d983b501d604946ab838d108100e60138013001e0ac412580390436068412580dd0311014e14a83ab192100e600180390341012e007825f00060884009802701ca084c28d81a104ae086c02981eb088e018c12582db0096342c4dc89b7137a23546398c4712be39b4658866f0a2a069c4df8103020e075c446404b801e06840018013004e014c223821b04be07ac031824b0542012a031c21b132a535c291877702c9))) (q (q (ReplayFast.packedGroup 6 0x1f544d589a5045202746398c03006e28cc5624087800205441ec8a1280db4df427e401580e20b6400887110f86135426b804b00921b943ec8339007a00bc007800d0526015c037827500da02ec0358017002a01ee0ed807b010301ac00b83fd086a0a2203dc00101be43d40a840158e22005432d823321da0afc1d592011a1a1e6427e881f190e019a038c001002202ec017800f009201ac3ec8339001a0a4c02b8017007a1c448fa807104ba04242dd81af042a0b540648133029208cc371809f078a3dfc21a83ab0396070c27e804514d62c02038c00123ea0b643e18535012e4ae413b885103c24e54038405780020b6438880991c3603a40f0862102a233fca80400d800200bc00780110176012403587d9067200f416c8711011e024c02b87c30eee0034775406b837a3c2a006c06b0002005c006841d06b2178c305803f1451003600080ed21ea34b40638383001a201c01fcc87007d01ae000801703b603b48fa85bb1b620eac0e18c8c80af000407680570b7614d40f092b90c41015e00084d709aa0d62024c001002202ec007802f0fb20ce40628053018200e412980570f0e012202bc7d9005e030402980190bea430c51489ab134a24cc02b806a80931c44024807b089a3dd203dc00105b21c4426791f5007a292c84f8483048a1f0c18a80e31c35012600082d90e22133c8fa80bb24c2056c16a83f903f6005403881d912aa0124226919908621eec24f4049893612743dd840e8073000401e82d901761c440478619002e0244000852f08461f0c3bb83d10c160122007c00100221f6419c871101760b64007803910720cbc02a811102b609943e387c918ee1e1c775825d0b5a190201cc7d9005e003c029801101760ce401e82d90e2200e402a807b24c2056c02f81ad0032328400a8733035a10442ca867f08b2483c02281c51a51017e04080010126023c16c80bb0e220244025805f002a1b8408e841d05760352040c0010126023c16c80bb0e22024402f86e10b320aec33f405f8002012c9cb87c3011a02a426b805f0ae9012e3c685250f8500e6017800f002220b400087d90032114c02980bb067200f416c8711007230fc02581c7023a06ec3108bd5028644dc92e82451bb500e601c841080a7367c19f824e807318ac87284530e22005c01c804b0c6e02043bb8fa280973bac6194039a1ca005c04a878d0a5218749cb87c3240e09740648160801f004401787d90672012c00787110072013608b8e49015500e600080c50fb20ce401e80bb00723b541398edf05360be4085403d800208bc7d54039800202ec16c80c50e2201ec01c87d9067200f47758015272e34dc67f823301be3edc1878215079609d4876403d807a11649cb85990eee18ac31b83d101022c1201ec001018a037c0638159038600346d88067070626ac4d2893317da0e4470580a280731c44650400f8166003a017c0110fb20ce4761402b8db60002013c78b1c361f12008c00100220a2c42a8026802300043ec8855002202940158d03218500ae54d833f1599007600091f5274a4e7495c82c3222d004600e80110056000442a82d9005a00bc3ea86ed294e385c3bb803d1a062c1c01c8b16807b2c2458c80398c7a0202017c00110aa0adc2d783bc8057004400087d90672215416c802d00720ef441c801f225a1ddc01585e300a500ae000801f0eee00ac41c803d084a2f1c312802e807b0b6408a802b10720e0c1e48807134a300c40d862b005e19ca01cc0010fb20ce40158855019a0ef2015c00105b2079413881150c0e47d200ec00100221f6419c8855003a00e4025801300320ef42f682d9107214cc00f81b9225a00ac3bb8081192218ac1d5829526fd0066561833f1521004e000804b05b220e42cd89cb0032004c01e92b90136077c4268090809700042d381e50d4609c402581cb078a47d4298913f212100e60088039000221541de4039907200e2025c0010d9e09c2017c00100960b6408a802f094e13f40618dcf227a0f24618402fa77e000200ec0110002215401787d48023000400880010006007406b8855009a1f64a6d86310bd2021c05f82a50c3e0dd408280cb126631cc4b88a6912d604bc096866b220a25644ab8b071612300c0cf4087800202443ec83391d5e007406b88550c6217a43ea861f0dda529c2a3852f019e378c00b8a291cb6480c4d28ae5136e23f404381a8819f00042f482d91c36033c5e387c30eee08946b689bd0706257c863885081af000442a94db000221541de8001003a215402687d90672035c12987290c3e048c31a80d9135626bc4998c7312be2c2c2fa8fac81b707ec01e40d9802e28a48ce831324f1035e00080910c160674066c0010122182c16c8729084615d42b780cd06160c2401e8487045a023406ac4ab07f9033600080910c16108c2ba803b095643841fe84490b8e2f1c5308014809b0134000401d80020074008c855014a0042060cac9067e2a5a052c00110aa013606283bc803b000406087d910aa00741de402980021684048914309b643fa00ec00121c2034442a82d906721ca408c801d014a0134a6d80cd1bc6005c51489a5180623f461a8631010e00a458540cd819e1ce42f580cc81a30004a0285c6819f14a43c487c2819b000439c8e1b1c6e0e844d7895f186a18c41d5866b039e027a052c0010b3a) (ReplayFast.packedGroup 6 0x96466c825f126625c40f583891c5200443734001800e00d40018007001609ec003800d0076011c03a800100e206ac064838307fe15042f68249220d00260018007004609ea002c003000e0882001c007000a000c3828083006a10dc22182fc8007003400380090006004c0d5800b0bda006c1b0801d2059006e0038035000a065c004c007001a006c009844704be00240f58003049606ac00585ed0a8205c43cf80d3005e046c90180ad076644244ac89b702d5006e0068007002606ac00585ed000a006c1978361205a000c00ec933135620341c18839000a1c4401f82d904e2014c02a81df01223bac3e3401b801a001c001800b02e2004c0d5825f003a007c1094003801a00140308007001a003c004803502e21d143a3824b002606ac00585ed0a820014363879f04be18c40178003042624cc87281eb003601cc1b789a50065007e033805d1ec1007600381570009006e003800d0a7e17d41258523085a091c64d4015934607aa009c00702fa004c002871105b2489403f8839230e1f24298801c8027004c003800d000a1c4412f803f007a00e402a815b24c2017c0f880148027001c0068009049601b4291808704be00dc026800b0bd218c451989b7188e02544044009a44a0016003803500ca001c0be8007001a002c00481ab0bda001441c818702e200fc16c801303d618f45cd801b04260e140284013801a001c0d585410bda20e40b88013085a006c3158027003e44b49bf84df0039009e00381ab286e084a00dc007001a003c2a081710d1e10b4455894b0bda148c03c908f0eee1e043c1815d02be007c3f48213047e1bcc6bb4013801a001c16c803f035620e40b8802d070a438432a8cdf04250026003800b001207ac31e8547000a021c0c381710d1e01dc00382d9007e20e4046838500d2009c01a4009800a006c01f8012800b005c3fd80070016097c31881870a4600a40d5854106f2001c007800d04be06ac01782130a8218c42f481710d1e1e7c0428009016e064c49988ab000a29a4882902d05d20b9c20381850fe243843a3891f01a241e427184a2805f001c006800f02e23d8449980088053003400780070a4605c4005825f0bd218c400b81870052092c2168379075a28cc2a7854d137226dc46a8c472406351c826903f047e14ec46f87ef04463ae41958049025e05da014c0070a461e7c01480b909760016003800d001e097c31885e902e21a3c0f5854700123ea463988ab1cbe02bc67082e708821fbc41e892310ce147c79c8004805302e43a7806f007e0b6401490e101a21e24254873703f2036a00bc0070069002e003800a801f001c12b400d8436001e007804f000e1f5401894ba800f0034003805700fa1ce4020875f00d60324032804b1616481c0174007801a00fc0038e19008600bc0188017240e03240224007800e015e027803100b1013e02d800c8097010438e80630d8a1db4027806a800f00c40068043000e1c4404080b900f60b6403f804b011e0c7c41c805704a102561c1804480af378402b40938c860ed440f4001a3020002048c1110001023e1b18000811b0404000408784820002001c00312e5020613f800080ff023c000407da9e2000203dc0b1000101d6885800080e34dc4000406da3d60002035c39d000101a6757800080b73004000405790a20002029c9550001013e0778000809b03b4000404980060d12022c30f0001010e1c9800080830864000403f86b6000201dc349000100de1ae8000801f00c40794007800200341c9909d0002003c00080c500d60004006839306ba47ac0628e19000e00c400b8d51008900c63fd800c800f0004006839305b207dc06291eb06ba09c43ea94a71dd6265401e8229016a1bb470c8031100a26ac4d289af126631cc4af804f006e001c93d8af51b023b5a003c6ff15824ecc0038aee806f00049cb804d01be03d2017c603001900960008043073e46ea00cc001100a201c2f1838300825004012803a802300042d3821903ca016c3aa86c309aa136c20f868505c631dc13680f6801f03143bd400d801e02f4006877b0002004400680c522b50046000800d001e0c4419e400f801a1f64007801100320d2c011c735000100664b0833f054500460088001037e00341314011801a0d2a007c001001a03141a5400d8002003c01780110fb20ce438882d9001a20e400c80530046015408887c70f923bac00e808f09be077c0f490908047000405d806100fa44b400f8075070647d426f87771dd6201c01f807e8033000441c82d90e22031412086a304e247d42988e59286a3bac0e58356801b004405d87d9067200f4007802f009201ac00690c3018207c400a80190bea008c51488050e720262011c7d9135626946398c03028e3a34034833f1581005600080bb012602a400b80150eee0f4405c860b07510056000808f00460242006c02f001e004405d804900d60b643ec8339001a0a4c02b8017002a1ddc7758037075636c41c1930f134a300c3ea80a1013900de64880b50fa9005600880bb009200343ec8339005e003c1498057007a01c400a843309a601ec03880110176012400687d9067200bc007829300ae005426984330102000403880110176012400687d9067200bc007829300ae01ac00b801509be134c16c87111cb200f406f808701f249c43cc806d00ce)) (q (ReplayFast.packedGroup 3 0x17b48b689ab134a300c5f68009049610b41d68013217a39fc5c28a3324de024c27b8169014e22e4705837d071209a2004c005001a001c00081ab0b92373410940038002000c0038523024605c4008824b075a00fc004801304be00ac01280150325004e002800d08fa022a004c00700021c5c125812302e200240f5808907010026003800d010a064c01f800b0012131412f89b7188e0062008c00109f20082005c005001a000400387390e7601f40b84009800a00340458e5321c5000600380350006001c000800b030e0024109827b000a0034007800704961bdc3bc805b007e011c29181ab1eda0eb42f681451372) (ReplayFast.packedGroup 0 0xb8001017a1fec0038005001e003409181710016148c00181ab0a82)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h53 h58 h59 h63 h64 h84 h96 h122 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3158,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z854,Z3933,Z854,Z854⟩,Z1695,Z2351⟩,⟨⟨(R u7 Z296 7),Z3415,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1069 6),Z4009,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1831,Z2479⟩,⟨⟨Z481,Z3633,Z481,Z481⟩,⟨(R Z1292 u58 58),Z4113,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1997 71),Z2664⟩,⟨⟨(R u6 Z641 6),Z3823,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1475 u89 89),(R (R Z2191 u44 44) u59 59),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z3955,Z911,Z911⟩,Z1727,Z2377⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3446,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1116 7),Z4029,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,Z2548⟩,⟨⟨Z519,Z3670,Z519,Z519⟩,⟨Z1336,Z4130,Z1336,Z1336⟩,Z2035,(R u84 Z2688 84)⟩,⟨⟨(R u70 Z679 70),Z3866,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1519 96),Z2253,Z2860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3319,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z978 84),Z3971,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1760,(R u63 Z2396 63)⟩,⟨⟨(R u65 Z396 65),Z3547,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1155 71),Z4065,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z556,Z3721,Z556,Z556⟩,⟨Z1391,Z4149,Z1391,Z1391⟩,(R u57 Z2070 57),Z2767⟩,⟨⟨(R u71 Z723 71),Z3896,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1566 96),Z2269,Z2907⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3353,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z1001 84),Z3993,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1797,Z2437⟩,⟨⟨Z451,Z3583,Z451,Z451⟩,⟨(R u57 Z1226 57),Z4083,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1952,Z2639⟩,⟨⟨Z599,Z3763,Z599,Z599⟩,(R u84 Z1415 84),(R (R Z2140 u44 44) u58 58),Z2792⟩,⟨⟨(R u96 Z777 96),Z3917,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1636 96),(R Z2324 u105 105),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z872 84),Z3939,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1704,Z2359⟩,⟨⟨(R u71 Z302 71),Z3425,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1076 6),Z4016,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1836,Z2485⟩,⟨⟨Z495,Z3644,Z495,Z495⟩,⟨Z1307,Z4117,Z1307,Z1307⟩,(R u71 Z2004 71),Z2676⟩,⟨⟨(R u6 Z648 6),Z3827,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1490,(R Z2196 u59 59),Z2835⟩⟩,⟨⟨⟨Z35,Z3302,Z35,Z35⟩,⟨(R Z921 u20 20),Z3959,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1736,Z2381⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3481,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1126 7),Z4051,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1881,Z2557⟩,⟨⟨Z527,Z3697,Z527,Z527⟩,⟨(R Z1346 u59 59),(R Z4135 u53 53),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2043,(R u84 Z2692 84)⟩,⟨⟨(R u7 Z694 7),Z3875,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1532,Z2257,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3323,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z984 84),Z3975,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1773,Z2404⟩,⟨⟨Z421,Z3566,Z421,Z421⟩,⟨(R (R Z1184 u20 20) u32 32),Z4069,(R (R Z1184 u20 20) u32 32),(R (R Z1184 u20 20) u32 32)⟩,(R u6 Z1923 6),Z2595⟩,⟨⟨Z564,Z3735,Z564,Z564⟩,⟨(R u84 Z1403 84),Z4154,(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R u57 Z2078 57),(R Z2776 u53 53)⟩,⟨⟨(R u71 Z730 71),Z3901,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1616 96),Z2273,Z2911⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3376,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3997,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1802,(R Z2457 u44 44)⟩,⟨⟨Z459,Z3591,Z459,Z459⟩,⟨(R u57 Z1235 57),Z4087,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1967 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z610,Z3780,Z610,Z610⟩,(R u96 (R u84 Z1419 84) 96),Z2154,Z2797⟩,⟨⟨(R u1 Z795 1),Z3921,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1640,Z2332,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 Z3186 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3943,Z878,Z878⟩,Z1715,Z2366⟩,⟨⟨(R u71 Z310 71),Z3433,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1095 70),Z4021,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1841,(R u57 Z2496 57)⟩,⟨⟨Z503,Z3653,Z503,Z503⟩,⟨(R (R Z1319 u89 89) u122 122),Z4121,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2017,(R u84 Z2680 84)⟩,⟨⟨(R u70 Z661 70),Z3833,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1502 u32 32),(R (R Z2217 u105 105) u123 123),Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u96 Z3306 96),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z929 84),Z3963,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1744,(R u63 Z2385 63)⟩,⟨⟨(R u1 Z376 1),Z3495,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1139 71),Z4055,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1892,(R Z2565 u58 58)⟩,⟨⟨Z539,Z3708,Z539,Z539⟩,⟨(R (R Z1371 u89 89) u123 123),Z4140,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2051,Z2729⟩,⟨⟨(R u7 Z701 7),Z3879,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u63 Z1550 63),Z2261,Z2888⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3328,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z989 84),Z3983,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1778,Z2413⟩,⟨⟨Z433,Z3572,Z433,Z433⟩,⟨(R u96 Z1198 96),Z4073,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u70 Z1938 70),(R Z2615 u59 59)⟩,⟨⟨Z576,Z3749,Z576,Z576⟩,⟨(R u96 Z1407 96),(R Z4159 u53 53),(R u96 Z1407 96),(R u96 Z1407 96)⟩,Z2086,Z2783⟩,⟨⟨Z746,Z3907,Z746,Z746⟩,(R u96 Z1623 96),Z2283,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3384,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z4001,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1822,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z468,Z3602,Z468,Z468⟩,⟨Z1272,Z4104,Z1272,Z1272⟩,(R u7 Z1974 7),Z2649⟩,⟨⟨Z619,Z3787,Z619,Z619⟩,Z1431,(R (R Z2166 u105 105) u122 122),Z2803⟩,⟨⟨(R u1 Z806 1),Z3925,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1650 1),Z2339,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3231 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z886 84),Z3949,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1721,Z2371⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3439,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1102 70),Z4025,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1848,Z2541⟩,⟨⟨Z510,Z3660,Z510,Z510⟩,⟨Z1328,Z4126,Z1328,Z1328⟩,Z2025,Z2684⟩,⟨⟨(R u70 Z673 70),Z3840,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1511 96),(R (R Z2222 u105 105) u123 123),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u96 Z3310 96),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,Z3967,Z937,Z937⟩,Z1749,(R u63 Z2390 63)⟩,⟨⟨(R u1 Z383 1),Z3519,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1148 71),Z4059,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1902 u69 69),Z2583⟩,⟨⟨(R Z552 u44 44),Z3715,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1375,Z4144,Z1375,Z1375⟩,Z2061,Z2753⟩,⟨⟨(R u71 Z714 71),Z3883,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1561 96),Z2265,Z2897⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3337,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z996 84),Z3987,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1786,(R Z2432 u127 127)⟩,⟨⟨Z442,Z3578,Z442,Z442⟩,⟨(R u96 (R u84 Z1207 84) 96),Z4079,(R u96 (R u84 Z1207 84) 96),(R u96 (R u84 Z1207 84) 96)⟩,(R u70 Z1947 70),(R Z2620 u59 59)⟩,⟨⟨Z580,Z3759,Z580,Z580⟩,⟨Z1411,Z4165,Z1411,Z1411⟩,Z2126,Z2787⟩,⟨⟨(R u96 Z768 96),Z3911,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1629 96),(R Z2300 u61 61),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3390,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1057,(R Z4005 u53 53),Z1057,Z1057⟩,Z1826,Z2470⟩,⟨⟨Z474,Z3611,Z474,Z474⟩,⟨Z1280,(R Z4108 u53 53),Z1280,Z1280⟩,(R u71 Z1988 71),Z2655⟩,⟨⟨(R Z630 u69 69),Z3793,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1451 u61 61),Z2170,(R u63 Z2811 63)⟩,⟨⟨(R u65 Z824 65),(R Z3929 u53 53),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1673 65),Z2343,(R u125 (R u121 Z3148 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3178,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,Z3934,Z863,Z863⟩,Z1696,Z2353⟩,⟨⟨(R u7 Z297 7),Z3417,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1071 6),Z4010,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1832,Z2482⟩,⟨⟨Z484,Z3635,Z484,Z484⟩,⟨(R Z1293 u58 58),Z4114,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2000 71),(R Z2670 u20 20)⟩,⟨⟨(R u6 Z642 6),Z3824,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1481,(R (R Z2193 u44 44) u59 59),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z3956,Z913,Z913⟩,Z1730,Z2378⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3469,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1118 7),Z4030,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1875 u5 5) u53 53),Z2551⟩,⟨⟨Z521,Z3689,Z521,Z521⟩,⟨Z1339,Z4132,Z1339,Z1339⟩,Z2038,(R u84 Z2689 84)⟩,⟨⟨Z682,Z3868,Z682,Z682⟩,(R u96 Z1520 96),Z2254,Z2862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3320,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z979 84),Z3972,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1763,(R u63 Z2398 63)⟩,⟨⟨(R u65 Z399 65),Z3550,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1156 71),Z4066,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z557,Z3722,Z557,Z557⟩,⟨(R (R Z1400 u20 20) u32 32),Z4150,(R (R Z1400 u20 20) u32 32),(R (R Z1400 u20 20) u32 32)⟩,(R u57 Z2072 57),Z2768⟩,⟨⟨(R u71 Z726 71),Z3897,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1572,Z2270,Z2908⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3372,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z1002 84),Z3994,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1798,Z2439⟩,⟨⟨Z453,Z3585,Z453,Z453⟩,⟨(R u57 Z1229 57),Z4084,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1958,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3775,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u84 Z1416 84),(R (R Z2141 u44 44) u58 58),Z2793⟩,⟨⟨(R u96 Z781 96),Z3918,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1637 96),Z2329,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3182 u61 61) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z873 84),Z3940,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1705,Z2360⟩,⟨⟨(R u71 Z303 71),Z3427,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1077 6),Z4017,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1837,Z2486⟩,⟨⟨Z496,Z3645,Z496,Z496⟩,⟨Z1312,(R Z4118 u53 53),Z1312,Z1312⟩,Z2005,(R u84 Z2677 84)⟩,⟨⟨(R u6 Z650 6),Z3828,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1491,Z2201,Z2836⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u96 Z3303 96),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z925 84),Z3960,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1741,Z2382⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3483,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1127 7),Z4052,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1883,Z2560⟩,⟨⟨Z528,Z3703,Z528,Z528⟩,⟨(R Z1348 u59 59),Z4136,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2045,(R u84 Z2693 84)⟩,⟨⟨(R u7 Z695 7),Z3876,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1534,Z2258,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3324,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z986 84),Z3976,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1774,Z2409⟩,⟨⟨Z424,Z3568,Z424,Z424⟩,⟨(R (R Z1189 u20 20) u32 32),Z4070,(R (R Z1189 u20 20) u32 32),(R (R Z1189 u20 20) u32 32)⟩,(R u6 Z1924 6),Z2600⟩,⟨⟨Z565,Z3737,Z565,Z565⟩,⟨Z1404,Z4155,Z1404,Z1404⟩,(R u57 Z2080 57),Z2780⟩,⟨⟨(R u71 Z732 71),Z3902,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1617 96),Z2274,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3378,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3998,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1805,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z460,Z3593,Z460,Z460⟩,⟨Z1269,Z4088,Z1269,Z1269⟩,(R u7 Z1968 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z612,Z3782,Z612,Z612⟩,(R u96 Z1420 96),Z2158,Z2800⟩,⟨⟨(R u1 Z798 1),Z3922,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1644 1),Z2333,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 Z3187 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3944,Z880,Z880⟩,Z1716,Z2367⟩,⟨⟨(R u71 Z311 71),Z3434,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1097 70),Z4022,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1843,(R u57 Z2497 57)⟩,⟨⟨Z504,Z3654,Z504,Z504⟩,⟨(R (R Z1320 u89 89) u122 122),Z4123,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2019,Z2681⟩,⟨⟨(R u70 Z664 70),Z3835,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1508 96),(R (R Z2219 u105 105) u123 123),Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3307,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z931 84),Z3964,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1745,Z2387⟩,⟨⟨(R u1 Z377 1),Z3501,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1142 71),Z4056,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,(R Z2566 u58 58)⟩,⟨⟨(R Z549 u44 44),Z3710,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4141,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2054,(R u125 Z2735 125)⟩,⟨⟨(R u7 Z703 7),Z3880,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u63 Z1552 63),Z2262,Z2889⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3331,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z990 84),Z3984,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1780,Z2415⟩,⟨⟨Z434,Z3574,Z434,Z434⟩,⟨(R u96 (R u84 Z1200 84) 96),Z4074,(R u96 (R u84 Z1200 84) 96),(R u96 (R u84 Z1200 84) 96)⟩,(R u70 Z1941 70),(R Z2616 u59 59)⟩,⟨⟨Z577,Z3756,Z577,Z577⟩,⟨(R u96 Z1408 96),(R Z4160 u53 53),(R u96 Z1408 96),(R u96 Z1408 96)⟩,Z2117,Z2784⟩,⟨⟨Z752,Z3908,Z752,Z752⟩,(R u96 Z1626 96),Z2289,Z3052⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3385,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1054 u69 69),Z4002,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1823 u44 44),Z2464⟩,⟨⟨Z469,Z3603,Z469,Z469⟩,⟨Z1274,Z4105,Z1274,Z1274⟩,(R u7 Z1976 7),Z2650⟩,⟨⟨Z622,Z3789,Z622,Z622⟩,Z1434,(R (R Z2167 u105 105) u122 122),Z2804⟩,⟨⟨(R u1 Z811 1),Z3926,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1655 1),Z2340,(R u125 (R u121 Z3136 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3950,Z889,Z889⟩,Z1722,Z2372⟩,⟨⟨Z315,Z3441,Z315,Z315⟩,⟨(R u70 Z1103 70),Z4026,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1849,Z2542⟩,⟨⟨Z512,Z3661,Z512,Z512⟩,⟨Z1330,(R Z4127 u53 53),Z1330,Z1330⟩,Z2028,Z2685⟩,⟨⟨(R u70 Z674 70),Z3841,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1512,Z2250,(R Z2857 u127 127)⟩⟩,⟨⟨⟨Z88,(R Z3311 u127 127),Z88,Z88⟩,⟨Z939,Z3968,Z939,Z939⟩,Z1751,(R u63 Z2392 63)⟩,⟨⟨(R u1 Z385 1),Z3521,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1150 71),Z4060,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,Z2586⟩,⟨⟨(R Z553 u44 44),Z3716,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1378,Z4145,Z1378,Z1378⟩,Z2062,Z2764⟩,⟨⟨(R u71 Z717 71),Z3884,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1562 96),Z2266,Z2899⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3339,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z998 84),Z3988,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1789,(R Z2433 u127 127)⟩,⟨⟨Z443,Z3579,Z443,Z443⟩,⟨(R u57 Z1220 57),Z4080,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1949 70),Z2626⟩,⟨⟨Z583,Z3760,Z583,Z583⟩,(R u96 (R u84 Z1412 84) 96),Z2135,Z2788⟩,⟨⟨(R u96 Z771 96),Z3912,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1633 96),(R Z2301 u61 61),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3408,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1063 6),(R Z4006 u53 53),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1827,Z2471⟩,⟨⟨Z477,Z3613,Z477,Z477⟩,⟨Z1281,Z4109,Z1281,Z1281⟩,(R u71 Z1991 71),Z2658⟩,⟨⟨Z633,Z3816,Z633,Z633⟩,(R Z1453 u61 61),Z2181,Z2813⟩,⟨⟨(R u65 Z830 65),(R Z3930 u53 53),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1679 65),Z2345,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z866 u20 20),Z3935,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1699,Z2356⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3422,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z4011,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1833,Z2483⟩,⟨⟨Z490,Z3641,Z490,Z490⟩,⟨(R Z1294 u58 58),Z4115,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2002 71),Z2674⟩,⟨⟨(R u6 Z644 6),Z3825,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1487,(R (R Z2194 u44 44) u59 59),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,Z3957,Z916,Z916⟩,Z1731,Z2379⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3472,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1120 7),Z4048,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1879,Z2553⟩,⟨⟨Z522,Z3690,Z522,Z522⟩,⟨(R Z1344 u59 59),Z4133,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2040,Z2690⟩,⟨⟨Z686,Z3873,Z686,Z686⟩,(R u96 Z1522 96),Z2255,Z2871⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3321,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z980 84),Z3973,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1768,(R u63 Z2399 63)⟩,⟨⟨(R u65 Z405 65),Z3563,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1158,Z4067,Z1158,Z1158⟩,(R u6 Z1920 6),(R Z2593 u122 122)⟩,⟨⟨Z560,Z3724,Z560,Z560⟩,⟨(R (R Z1401 u20 20) u32 32),Z4151,(R (R Z1401 u20 20) u32 32),(R (R Z1401 u20 20) u32 32)⟩,(R u57 Z2074 57),Z2770⟩,⟨⟨(R u71 Z727 71),Z3899,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1586 u127 127),Z2271,Z2909⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3373,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z1003 84),Z3995,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1799,Z2444⟩,⟨⟨Z454,Z3586,Z454,Z454⟩,⟨(R u57 Z1231 57),(R Z4085 u53 53),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1962 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3776,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1417,(R Z2142 u58 58),Z2794⟩,⟨⟨(R u96 Z784 96),Z3919,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1638 96),Z2330,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3183 u58 58) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z875 84),Z3941,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1707,Z2361⟩,⟨⟨(R u71 Z308 71),Z3428,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1084,Z4018,Z1084,Z1084⟩,Z1839,Z2487⟩,⟨⟨Z500,Z3651,Z500,Z500⟩,⟨(R (R Z1317 u89 89) u122 122),Z4119,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2011,Z2678⟩,⟨⟨(R u6 Z651 6),Z3829,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1499,Z2205,Z2838⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3304,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z926 84),Z3961,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1742,Z2383⟩,⟨⟨Z368,Z3488,Z368,Z368⟩,⟨(R u7 Z1129 7),Z4053,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1886,(R Z2562 u58 58)⟩,⟨⟨Z530,Z3706,Z530,Z530⟩,⟨Z1365,Z4137,Z1365,Z1365⟩,Z2048,Z2694⟩,⟨⟨(R u7 Z697 7),Z3877,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u63 Z1547 63),Z2259,(R Z2885 u64 64)⟩⟩,⟨⟨⟨Z141,Z3325,Z141,Z141⟩,⟨(R u84 Z987 84),Z3979,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1775,Z2410⟩,⟨⟨Z425,Z3569,Z425,Z425⟩,⟨(R u96 (R u84 Z1194 84) 96),Z4071,(R u96 (R u84 Z1194 84) 96),(R u96 (R u84 Z1194 84) 96)⟩,(R u6 Z1925 6),Z2601⟩,⟨⟨Z566,Z3739,Z566,Z566⟩,⟨Z1405,Z4156,Z1405,Z1405⟩,(R u57 Z2081 57),Z2781⟩,⟨⟨Z735,Z3903,Z735,Z735⟩,(R u96 Z1619 96),Z2275,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3380,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z3999,Z1043,Z1043⟩,(R Z1820 u44 44),(R Z2459 u64 64)⟩,⟨⟨Z463,Z3595,Z463,Z463⟩,⟨Z1270,Z4102,Z1270,Z1270⟩,(R u7 Z1971 7),Z2647⟩,⟨⟨Z613,Z3784,Z613,Z613⟩,(R u84 Z1421 84),Z2161,Z2801⟩,⟨⟨(R u1 Z802 1),Z3923,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1647 1),Z2335,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 Z3194 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z882 84),Z3947,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1718,Z2368⟩,⟨⟨(R u71 Z312 71),Z3436,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1099 70),Z4023,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1846,(R u57 Z2502 57)⟩,⟨⟨Z506,Z3656,Z506,Z506⟩,⟨(R Z1321 u122 122),Z4124,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2022,(R u84 Z2682 84)⟩,⟨⟨(R u70 Z667 70),Z3837,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1509 96),(R (R Z2220 u105 105) u123 123),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u96 Z3308 96),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z933 84),Z3965,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1746,(R u63 Z2388 63)⟩,⟨⟨(R u1 Z379 1),Z3503,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1144 71),Z4057,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),(R Z2567 u58 58)⟩,⟨⟨(R Z550 u44 44),Z3712,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1373 u123 123),(R Z4142 u53 53),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2059,(R u125 Z2740 125)⟩,⟨⟨(R u7 Z704 7),Z3881,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u63 Z1553 63),Z2263,Z2891⟩⟩,⟨⟨⟨Z189,Z3333,Z189,Z189⟩,⟨(R u84 Z991 84),Z3985,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1783,Z2419⟩,⟨⟨Z437,Z3575,Z437,Z437⟩,⟨(R u84 Z1202 84),Z4075,(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R u70 Z1944 70),(R Z2618 u59 59)⟩,⟨⟨Z578,Z3757,Z578,Z578⟩,⟨(R u84 Z1409 84),Z4162,(R u84 Z1409 84),(R u84 Z1409 84)⟩,Z2122,Z2785⟩,⟨⟨(R Z760 u32 32),Z3909,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1627 96),(R Z2297 u61 61),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3386,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1055 u69 69),Z4003,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1824 u44 44),Z2466⟩,⟨⟨Z472,Z3606,Z472,Z472⟩,⟨Z1275,Z4106,Z1275,Z1275⟩,(R u7 Z1977 7),Z2652⟩,⟨⟨Z625,Z3791,Z625,Z625⟩,Z1440,(R (R Z2168 u105 105) u122 122),Z2805⟩,⟨⟨Z814,Z3927,Z814,Z814⟩,(R u1 Z1656 1),Z2341,(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z3951,Z896,Z896⟩,Z1724,Z2374⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3443,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1105,(R Z4027 u53 53),Z1105,Z1105⟩,Z1850,Z2545⟩,⟨⟨Z513,Z3663,Z513,Z513⟩,⟨Z1333,Z4128,Z1333,Z1333⟩,Z2033,(R u84 Z2686 84)⟩,⟨⟨(R u70 Z676 70),Z3854,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1513,Z2251,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3317,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,(R Z3969 u53 53),Z942,Z942⟩,Z1752,(R u63 Z2394 63)⟩,⟨⟨(R u1 Z386 1),Z3524,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1152 71),Z4061,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1909 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z554,Z3718,Z554,Z554⟩,⟨Z1379,Z4147,Z1379,Z1379⟩,Z2063,Z2765⟩,⟨⟨(R u71 Z720 71),Z3885,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1563 96),Z2267,Z2900⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3341,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u84 Z999 84),Z3991,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1794,(R Z2434 u127 127)⟩,⟨⟨Z448,Z3581,Z448,Z448⟩,⟨(R u57 Z1223 57),Z4081,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1950 70),Z2627⟩,⟨⟨Z590,Z3761,Z590,Z590⟩,(R u96 Z1413 96),(R (R Z2138 u44 44) u58 58),Z2790⟩,⟨⟨Z772,Z3915,Z772,Z772⟩,(R u96 Z1634 96),(R u125 Z2305 125),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3412,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1065 6),Z4007,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1828,Z2473⟩,⟨⟨Z478,Z3620,Z478,Z478⟩,⟨Z1283,Z4110,Z1283,Z1283⟩,(R u71 Z1993 71),Z2659⟩,⟨⟨(R u6 Z635 6),Z3817,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1454 u61 61),Z2185,(R u63 Z2814 63)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3931,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1687 u105 105) u113 113),Z2346,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z868 u20 20),Z3936,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1701,Z2357⟩,⟨⟨(R u71 Z301 71),Z3424,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1074 6),Z4012,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1834,Z2484⟩,⟨⟨Z493,Z3642,Z493,Z493⟩,⟨(R Z1295 u58 58),Z4116,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2003 71),Z2675⟩,⟨⟨(R u6 Z647 6),Z3826,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1488,(R (R Z2195 u44 44) u59 59),Z2833⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3301,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z919 u20 20),Z3958,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1733,Z2380⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3479,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1124 7),Z4049,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1880,Z2554⟩,⟨⟨Z526,Z3696,Z526,Z526⟩,⟨(R Z1345 u59 59),Z4134,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2042,(R u84 Z2691 84)⟩,⟨⟨(R u7 Z691 7),Z3874,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1523 96),Z2256,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3322,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z981 84),Z3974,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1769,(R u63 Z2401 63)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3564,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1163,Z4068,Z1163,Z1163⟩,(R u6 Z1921 6),Z2594⟩,⟨⟨Z562,Z3733,Z562,Z562⟩,⟨(R u96 Z1402 96),(R Z4153 u53 53),(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u57 Z2076 57),Z2771⟩,⟨⟨(R u71 Z729 71),Z3900,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1615 96),Z2272,Z2910⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3375,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z3996,Z1004,Z1004⟩,Z1800,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z457,Z3589,Z457,Z457⟩,⟨(R u57 Z1234 57),Z4086,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1965 7),(R Z2643 u113 113)⟩,⟨⟨Z607,Z3778,Z607,Z607⟩,(R u96 (R u84 Z1418 84) 96),(R (R Z2143 u44 44) u58 58),Z2796⟩,⟨⟨Z787,Z3920,Z787,Z787⟩,(R u96 Z1639 96),Z2331,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3184 u58 58) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z3942,Z876,Z876⟩,Z1710,Z2362⟩,⟨⟨(R u71 Z309 71),Z3432,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1089 70),Z4020,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1840,(R u57 Z2490 57)⟩,⟨⟨Z501,Z3652,Z501,Z501⟩,⟨(R (R Z1318 u89 89) u122 122),Z4120,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2016,Z2679⟩,⟨⟨(R u6 Z653 6),Z3830,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1500,Z2214,Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u96 Z3305 96),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z928 84),Z3962,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1743,Z2384⟩,⟨⟨(R u1 Z373 1),Z3491,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1130 7),Z4054,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1889,(R Z2563 u58 58)⟩,⟨⟨Z533,Z3707,Z533,Z533⟩,⟨(R (R Z1370 u89 89) u123 123),Z4138,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2049,(R u125 Z2728 125)⟩,⟨⟨(R u7 Z700 7),Z3878,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u63 Z1549 63),Z2260,Z2887⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3327,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z988 84),Z3980,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1777,Z2412⟩,⟨⟨Z431,Z3570,Z431,Z431⟩,⟨(R u84 Z1196 84),(R Z4072 u53 53),(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R u70 Z1935 70),Z2610⟩,⟨⟨Z574,Z3746,Z574,Z574⟩,⟨(R u96 (R u84 Z1406 84) 96),(R Z4158 u53 53),(R u96 (R u84 Z1406 84) 96),(R u96 (R u84 Z1406 84) 96)⟩,(R u57 Z2083 57),Z2782⟩,⟨⟨Z739,Z3904,Z739,Z739⟩,(R u96 Z1622 96),Z2276,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3382,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z4000,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1821 u44 44),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z466,Z3596,Z466,Z466⟩,⟨Z1271,Z4103,Z1271,Z1271⟩,(R u7 Z1973 7),Z2648⟩,⟨⟨Z616,Z3786,Z616,Z616⟩,Z1428,(R (R Z2164 u105 105) u122 122),Z2802⟩,⟨⟨(R u1 Z804 1),Z3924,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1649 1),Z2337,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3210 u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z884 84),Z3948,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1720,Z2369⟩,⟨⟨(R u71 Z313 71),Z3437,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1100 70),Z4024,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1847,(R u57 Z2503 57)⟩,⟨⟨Z507,Z3658,Z507,Z507⟩,⟨Z1322,Z4125,Z1322,Z1322⟩,Z2023,(R u84 Z2683 84)⟩,⟨⟨(R u70 Z670 70),Z3839,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1510 96),(R Z2221 u123 123),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u96 Z3309 96),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z935,Z3966,Z935,Z935⟩,Z1748,Z2389⟩,⟨⟨(R u1 Z382 1),Z3517,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1146 71),(R Z4058 u53 53),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1901 u69 69),Z2579⟩,⟨⟨(R Z551 u44 44),Z3713,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4143,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2060,(R Z2749 u113 113)⟩,⟨⟨(R u7 Z706 7),Z3882,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1555 u32 32),Z2264,Z2893⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3335,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z993 84),Z3986,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1784,Z2421⟩,⟨⟨Z440,Z3577,Z440,Z440⟩,⟨(R u96 Z1204 96),Z4078,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u70 Z1946 70),(R Z2619 u59 59)⟩,⟨⟨Z579,Z3758,Z579,Z579⟩,⟨(R u84 Z1410 84),Z4163,(R u84 Z1410 84),(R u84 Z1410 84)⟩,Z2124,Z2786⟩,⟨⟨(R Z763 u32 32),Z3910,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1628 96),(R Z2299 u61 61),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3388,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1056 u69 69),Z4004,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1825 u44 44),Z2468⟩,⟨⟨Z473,Z3610,Z473,Z473⟩,⟨Z1277,Z4107,Z1277,Z1277⟩,(R u7 Z1978 7),Z2653⟩,⟨⟨(R Z627 u69 69),Z3792,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1450 u61 61),(R Z2169 u122 122),Z2806⟩,⟨⟨(R u65 Z821 65),Z3928,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1670 65),Z2342,(R u125 (R u121 Z3138 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3952,Z898,Z898⟩,Z1725,Z2376⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3445,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1110,Z4028,Z1110,Z1110⟩,Z1851,Z2547⟩,⟨⟨Z516,Z3665,Z516,Z516⟩,⟨Z1334,Z4129,Z1334,Z1334⟩,Z2034,Z2687⟩,⟨⟨(R u70 Z677 70),Z3861,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1518 96),Z2252,Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3318,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,(R Z3970 u53 53),Z950,Z950⟩,Z1754,Z2395⟩,⟨⟨Z391,Z3546,Z391,Z391⟩,⟨(R u71 Z1153 71),Z4063,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1912 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z555,Z3719,Z555,Z555⟩,⟨Z1385,(R Z4148 u53 53),Z1385,Z1385⟩,(R u57 Z2067 57),Z2766⟩,⟨⟨(R u71 Z721 71),Z3895,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1565 96),Z2268,Z2906⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3352,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u84 Z1000 84),Z3992,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1795,Z2435⟩,⟨⟨Z450,Z3582,Z450,Z450⟩,⟨(R u57 Z1225 57),Z4082,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1951 70),Z2630⟩,⟨⟨Z596,Z3762,Z596,Z596⟩,(R u96 Z1414 96),(R Z2139 u44 44),Z2791⟩,⟨⟨(R u96 Z775 96),Z3916,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1635 96),(R u125 Z2318 125),Z3095⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3413,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1067 6),Z4008,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1830,Z2476⟩,⟨⟨Z480,Z3632,Z480,Z480⟩,⟨(R Z1291 u58 58),Z4111,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1994 71),Z2661⟩,⟨⟨(R u6 Z638 6),Z3818,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u125 Z1458 125),Z2188,(R u63 Z2815 63)⟩,⟨⟨Z845,Z3932,Z845,Z845⟩,Z1693,Z2348,(R (R u125 Z3155 125) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
