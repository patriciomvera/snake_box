import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2313253 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (node (lf 1387141674136125460) (lf 15704342580) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 132506252353741) (lf 68727060930637)) (node (node (lf 46730922074131) (lf 3195211) (lf 46730922074131) (lf 46730922074131)) (node (lf 139101174472861) (lf 131956428636256) (lf 139101174472861) (lf 139101174472861)) (lf 1117012018828214424) (lf 132507191877809)) (node (node (lf 10404368998033204142098) (lf 3375481) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 5033746499) (lf 123709890928797) (lf 17114816699)) (node (node (lf 123705863938201) (lf 1187892) (lf 123705863938201) (lf 123705863938201)) (lf 128657491869899) (lf 9445746397715736690848) (lf 141304224686305))) (node (node (node (lf 237585) (lf 3309867) (lf 237585) (lf 237585)) (node (lf 66524279136309) (lf 139650191573046) (lf 66524279136309) (lf 66524279136309)) (lf 14631469267) (lf 1957999)) (node (node (lf 30238650343447) (lf 3473751) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691405495) (lf 138555109113976) (lf 106115691405495) (lf 106115691405495)) (lf 138003676373211) (lf 203416228479026)) (node (node (lf 4093878293) (lf 3359103) (lf 4093878293) (lf 4093878293)) (lf 4899528771) (lf 6510338127) (lf 139105067049149)) (node (node (lf 10920940896786848227336) (lf 1884305) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 14027432133) (lf 135255501365446) (lf 3219847))) (node (node (node (lf 385055) (lf 3506487) (lf 385055) (lf 385055)) (node (lf 136351858475160) (lf 1884352) (lf 136351858475160) (lf 136351858475160)) (lf 121510599237781) (lf 132507192058031)) (node (node (lf 18143619768329) (lf 3490145) (lf 18143619768329) (lf 18143619768329)) (lf 7084410014100092207262) (lf 53332555817045) (lf 16712130743)) (node (node (lf 2214846487) (lf 14227767301) (lf 2214846487) (lf 2214846487)) (lf 99135754491495030974873608) (lf 140202833862815) (lf 1720444884026638398)) (node (node (lf 7449468971) (lf 109961363914776) (lf 7449468971) (lf 7449468971)) (lf 7449731143) (lf 16175145161) (lf 3260685))) (node (node (node (lf 1187977) (lf 3391811) (lf 1187977) (lf 1187977)) (node (lf 1126004373065261210) (lf 123159530176596) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 188021991850006) (lf 1974385)) (node (node (lf 101715631349909) (lf 3285391) (lf 101715631349909) (lf 101715631349909)) (lf 106115557171361) (lf 105180088500219139439820828) (lf 141303956185305)) (node (node (lf 14966579355) (lf 1572871) (lf 14966579355) (lf 14966579355)) (lf 8560262142083443769480) (lf 1585320401457250336) (lf 9445881521099197104318)) (node (node (lf 132504104607919) (lf 14630469672) (lf 132504104607919) (lf 132504104607919)) (lf 53331750412361) (lf 13355938164705535279146) (lf 3277077)))) (node (node (node (node (lf 73733) (lf 3178785) (lf 73733) (lf 73733)) (node (lf 11437260579666835947558) (lf 17046683700) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 8855446076609906966672) (lf 13429788193594314162220)) (node (node (lf 46732801155093) (lf 3457359) (lf 46732801155093) (lf 46732801155093)) (node (lf 138551351550108) (lf 15705358442) (lf 138551351550108) (lf 138551351550108)) (lf 52233044189259) (lf 141303419314385)) (node (node (lf 120409073885339) (lf 3473785) (lf 120409073885339) (lf 120409073885339)) (lf 1613893) (lf 139103053717661) (lf 9372081034554964132026)) (node (node (lf 8264866511433774596240) (lf 12483436602) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 6241755211) (lf 16443613417) (lf 141303956250817))) (node (node (node (lf 630813) (lf 3178801) (lf 630813) (lf 630813)) (node (lf 31339638497305) (lf 119859250413626) (lf 31339638497305) (lf 31339638497305)) (lf 1531274456545771588) (lf 69826572574799)) (node (node (lf 3691175955) (lf 3391835) (lf 3691175955) (lf 3691175955)) (lf 106115691372719) (lf 121510733373595) (lf 2056439)) (node (node (lf 10537361557) (lf 3473791) (lf 10537361557) (lf 10537361557)) (lf 13826064583) (lf 69825498701855) (lf 139104127525053)) (node (node (lf 1342130966160048171) (lf 16107315312) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 15906480325) (lf 66528037642313) (lf 3350935))) (node (node (node (lf 1302673) (lf 3359035) (lf 1302673) (lf 1302673)) (node (lf 34638710399003) (lf 16913006716) (lf 34638710399003) (lf 34638710399003)) (lf 9003002018649834406084) (lf 131407411994831)) (node (node (lf 31338296188937) (lf 3228003) (lf 31338296188937) (lf 31338296188937)) (lf 9371806279240076607646) (lf 51133398294605) (lf 1144050661371723958)) (node (node (lf 4228112411) (lf 15704342533) (lf 4228112411) (lf 4228112411)) (lf 114912455614661) (lf 1008928926708908190) (lf 141304358953151)) (node (node (lf 91277957943850287122169894) (lf 15436283928) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14027448519) (lf 1925227) (lf 3211535))) (node (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (node (lf 33539064504365) (lf 136353669906516) (lf 33539064504365) (lf 33539064504365)) (lf 136904298930389) (lf 62129856913489)) (node (node (lf 119309428007049) (lf 3408241) (lf 119309428007049) (lf 119309428007049)) (lf 141300197728417) (lf 105181121531399715324264476) (lf 9445854497302812360920)) (node (node (lf 8191210140627843104918) (lf 15033171975) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 58829174300739) (lf 141302345490653) (lf 141304359002353)) (node (node (lf 3691421747) (lf 16107044904) (lf 3691421747) (lf 3691421747)) (lf 62127843418185) (lf 131407546245323) (lf 3227927)))) (node (node (node (node (lf 188423) (lf 3293473) (lf 188423) (lf 188423)) (node (lf 104465954168982) (lf 116560447045686) (lf 104465954168982) (lf 104465954168982)) (lf 5704933443) (lf 16980484331)) (node (node (lf 83418980840616371454885892) (lf 3375445) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 69823216705591) (lf 17047535742) (lf 69823216705591) (lf 69823216705591)) (lf 52232909840411) (lf 9445818464107210014896)) (node (node (lf 1286173) (lf 3219847) (lf 1286173) (lf 1286173)) (lf 11953832472922519257092) (lf 9298167940976811278492) (lf 208915598770236)) (node (node (lf 26940786663433) (lf 13422960712) (lf 26940786663433) (lf 26940786663433)) (lf 7315529805) (lf 1908933) (lf 9482770506747171700928))) (node (node (node (lf 1679505) (lf 3391797) (lf 1679505) (lf 1679505)) (node (lf 11511308765289750364184) (lf 131953878499386) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 1531274456545656852) (lf 13503521126143666798638)) (node (node (lf 10604445847) (lf 3195229) (lf 10604445847) (lf 10604445847)) (lf 140200686117023) (lf 120410684874907) (lf 16980582645)) (node (node (lf 12684894365) (lf 1187845) (lf 12684894365) (lf 12684894365)) (lf 57729259987013) (lf 69825364451407) (lf 9445872513899808129212)) (node (node (lf 7315267629) (lf 16912621692) (lf 7315267629) (lf 7315267629)) (lf 5436465227) (lf 1621361844068098120) (lf 3514795))) (node (node (node (lf 1695903) (lf 3522875) (lf 1695903) (lf 1695903)) (node (lf 11584834534455804051482) (lf 123158724870216) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 9003002017000365523092) (lf 140203773452495)) (node (node (lf 10330428900450345598984) (lf 3228009) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 141300197744829) (lf 68725718605853) (lf 25233924152)) (node (node (lf 6375858207) (lf 17046683653) (lf 6375858207) (lf 6375858207)) (lf 128107668906183) (lf 1843297) (lf 140204578693311)) (node (node (lf 130854635831471) (lf 138548666662936) (lf 130854635831471) (lf 130854635831471)) (lf 14966972619) (lf 59930565173323) (lf 3326223))) (node (node (node (lf 1812127763) (lf 3342663) (lf 1812127763) (lf 1812127763)) (node (lf 68723570860061) (lf 15436824666) (lf 68723570860061) (lf 68723570860061)) (lf 136903762026649) (lf 13577312605488510795824)) (node (node (lf 7969822186296669536392) (lf 3506545) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9445602264933595545760) (lf 123709890977949) (lf 9445854497302006923448)) (node (node (lf 10625473221738958618640) (lf 16643981319) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12175328513094859710530) (lf 123710025113761) (lf 141304358969569)) (node (node (lf 3691405331) (lf 12214255668) (lf 3691405331) (lf 3691405331)) (lf 101553901283135817486237712) (lf 137454793089226) (lf 3375385)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3457321) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 135252682399894) (lf 128655075131446) (lf 135252682399894) (lf 135252682399894)) (lf 679955) (lf 16175177933)) (node (node (lf 14228357269) (lf 3539285) (lf 14228357269) (lf 14228357269)) (node (lf 69823216672799) (lf 139653681234026) (lf 69823216672799) (lf 69823216672799)) (lf 12765561280206010400794) (lf 9445818463007429755056)) (node (node (lf 6241361947) (lf 3441021) (lf 6241361947) (lf 6241361947)) (lf 14295834821) (lf 6510338139) (lf 141304224768237)) (node (node (lf 10920724719606218145800) (lf 14630920282) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14027432139) (lf 135805726941383) (lf 9482761497348356702400))) (node (node (node (lf 385041) (lf 3522869) (lf 385041) (lf 385041)) (node (lf 136901614297241) (lf 13423345736) (lf 136901614297241) (lf 136901614297241)) (lf 121510330785941) (lf 132507192090831)) (node (node (lf 1253401) (lf 3375457) (lf 1253401) (lf 1253401)) (lf 140200551866543) (lf 9224371956933029609626) (lf 16980549845)) (node (node (lf 14832607389) (lf 12214255621) (lf 14832607389) (lf 14832607389)) (lf 57729259986953) (lf 123710025195727) (lf 69826438225983)) (node (node (lf 3288719399) (lf 10200973336) (lf 3288719399) (lf 3288719399)) (lf 5302214727) (lf 136905372803303) (lf 3227913))) (node (node (node (lf 139273) (lf 3277119) (lf 139273) (lf 139273)) (node (lf 105016045559963) (lf 136352864600136) (lf 105016045559963) (lf 105016045559963)) (lf 6375923735) (lf 8855513644349823500462)) (node (node (lf 119307817394327) (lf 3441003) (lf 119307817394327) (lf 119307817394327)) (lf 106115691323553) (lf 68725987057741) (lf 141303956299993)) (node (node (lf 12819112095) (lf 327687) (lf 12819112095) (lf 12819112095)) (lf 8560262142083443769540) (lf 1585320401457348688) (lf 140203773386943)) (node (node (lf 62125695672361) (lf 12482723880) (lf 62125695672361) (lf 62125695672361)) (lf 16040845519) (lf 61030076801067) (lf 3522835))) (node (node (node (lf 5570256915) (lf 3457353) (lf 5570256915) (lf 5570256915)) (node (lf 11658900734477227884572) (lf 138553095848026) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 136903761928345) (lf 132507192107217)) (node (node (lf 50031738724379) (lf 3473779) (lf 50031738724379) (lf 50031738724379)) (lf 4765294659) (lf 139103053766861) (lf 16980599003)) (node (node (lf 106113677910169) (lf 10201735192) (lf 106113677910169) (lf 106113677910169)) (lf 129207314784459) (lf 9445746397716005191888) (lf 141304358772929)) (node (node (lf 11363464596172608782356) (lf 14227767348) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 123709085573321) (lf 62129722712141) (lf 3490073))))) (node (node (node (node (node (lf 548871) (lf 3277083) (lf 548871) (lf 548871)) (node (lf 1387141674337476628) (lf 16107044916) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 132506252353737) (lf 68727060930605)) (node (node (lf 46732801122323) (lf 3260747) (lf 46732801122323) (lf 46732801122323)) (node (lf 105565801365660) (lf 136354475212896) (lf 105565801365660) (lf 105565801365660)) (lf 1117015867454455960) (lf 141303419347177)) (node (node (lf 10404369013426501156891) (lf 3408249) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 6644359235) (lf 139103322218701) (lf 16846250203)) (node (node (lf 123708011454621) (lf 12214255633) (lf 123708011454621) (lf 123708011454621)) (lf 1679437) (lf 9445746396616225063072) (lf 141304224686273))) (node (node (node (lf 368657) (lf 3440941) (lf 368657) (lf 368657)) (node (lf 31339772715033) (lf 12886425658) (lf 31339772715033) (lf 31339772715033)) (lf 1744981) (lf 69826572574827)) (node (node (lf 2080579607) (lf 3490135) (lf 2080579607) (lf 2080579607)) (node (lf 106115691405487) (lf 139654620758136) (lf 106115691405487) (lf 106115691405487)) (lf 122610379350171) (lf 2023669)) (node (node (lf 6241361941) (lf 3383707) (lf 6241361941) (lf 6241361941)) (lf 5302198343) (lf 8523620447) (lf 141304224653533)) (node (node (lf 58827026571307) (lf 15704342545) (lf 58827026571307) (lf 58827026571307)) (lf 14832771277) (lf 1108016365787996358) (lf 3227907))) (node (node (node (lf 647199) (lf 3522871) (lf 647199) (lf 647199)) (node (lf 136352328261784) (lf 15705047146) (lf 136352328261784) (lf 136352328261784)) (lf 119311307415701) (lf 140203907735759)) (node (node (lf 31338296188951) (lf 3514795) (lf 31338296188951) (lf 31338296188951)) (lf 9371810785588751548590) (lf 53332555817037) (lf 17114783975)) (node (node (lf 4228128799) (lf 14630469637) (lf 4228128799) (lf 4228128799)) (lf 12101532526851584983048) (lf 140202699612367) (lf 1720444884026638398)) (node (node (lf 4228243495) (lf 116558433779736) (lf 4228243495) (lf 4228243495)) (lf 7449862223) (lf 16712016073) (lf 3293453))) (node (node (node (lf 1319057) (lf 3178821) (lf 1319057) (lf 1319057)) (node (lf 137451571470490) (lf 15436775508) (lf 137451571470490) (lf 137451571470490)) (lf 188022797156374) (lf 62129856946281)) (node (node (lf 119307817394325) (lf 3309935) (lf 119307817394325) (lf 119307817394325)) (lf 141300197728441) (lf 105181121531399715726983196) (lf 141303956185273)) (node (node (lf 12819095703) (lf 13422362631) (lf 12819095703) (lf 12819095703)) (lf 8560262142083443753096) (lf 1585320401323032608) (lf 9445881518900173848766)) (node (node (lf 105564995960976) (lf 15033172008) (lf 105564995960976) (lf 105564995960976)) (lf 62127843434569) (lf 13355929156955920744490) (lf 3326229)))) (node (node (node (node (lf 172037) (lf 3211553) (lf 172037) (lf 172037)) (node (lf 11437260579666835947542) (lf 102266795671606) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1728595) (lf 16175177963)) (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 16108011632) (lf 1564735) (lf 1564735)) (lf 52233044189211) (lf 141303419314353)) (node (node (lf 120409073901723) (lf 3506553) (lf 120409073901723) (lf 120409073901723)) (lf 46734143692867) (lf 9298167940976811344076) (lf 2072701)) (node (node (lf 30239724216359) (lf 1572881) (lf 30239724216359) (lf 30239724216359)) (lf 7315497035) (lf 15906709701) (lf 141303956119745))) (node (node (node (lf 630829) (lf 3211569) (lf 630829) (lf 630829)) (node (lf 66524279119913) (lf 123157785346106) (lf 66524279119913) (lf 66524279119913)) (lf 1531274456545771540) (lf 69826572574767)) (node (node (lf 3691241495) (lf 3440987) (lf 3691241495) (lf 3691241495)) (lf 106115691372703) (lf 122610245066955) (lf 2023635)) (node (node (lf 12684861595) (lf 3506559) (lf 12684861595) (lf 12684861595)) (lf 15436726471) (lf 6376087631) (lf 9445872513900345131228)) (node (node (lf 3288703019) (lf 16643981329) (lf 3288703019) (lf 3288703019)) (lf 15906611405) (lf 66528037642281) (lf 3416479))) (node (node (node (lf 1433745) (lf 3391803) (lf 1433745) (lf 1433745)) (node (lf 33539064487963) (lf 17047224446) (lf 33539064487963) (lf 33539064487963)) (lf 8117540287063797563540) (lf 131407411994799)) (node (node (lf 10330320810210796666888) (lf 3260771) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115691421881) (lf 68725718605909) (lf 2039929)) (node (node (lf 6375596059) (lf 16107044869) (lf 6375596059) (lf 6375596059)) (lf 119310502125765) (lf 1144037465621479582) (lf 141304358887647)) (node (node (lf 12819243183) (lf 128653061865496) (lf 12819243183) (lf 12819243183)) (lf 14966989007) (lf 61030211084387) (lf 3244303))) (node (node (node (lf 1812111379) (lf 3162439) (lf 1812111379) (lf 1812111379)) (node (lf 33539064504349) (lf 138552693194836) (lf 33539064504349) (lf 33539064504349)) (lf 123709622493337) (lf 62129722695761)) (node (node (lf 6789122479188201341064) (lf 3441009) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288670369) (lf 123709890978005) (lf 9445854497302812360888)) (node (node (lf 1318945) (lf 1884167) (lf 1318945) (lf 1318945)) (lf 58829979639883) (lf 123710025179345) (lf 141304359002337)) (node (node (lf 3959857203) (lf 16643981352) (lf 3959857203) (lf 3959857203)) (lf 62128917192781) (lf 1126030764565946570) (lf 3277079)))) (node (node (node (node (lf 319495) (lf 3227943) (lf 319495) (lf 319495)) (node (lf 135252682408119) (lf 119858981978166) (lf 135252682408119) (lf 135252682408119)) (lf 5704933395) (lf 15906726093)) (node (node (lf 117108525703317) (lf 3391829) (lf 117108525703317) (lf 117108525703317)) (node (lf 69823216705583) (lf 131957099724906) (lf 69823216705583) (lf 69823216705583)) (lf 12765570287955625001034) (lf 8892402629997261095088)) (node (node (lf 2214830107) (lf 3375485) (lf 2214830107) (lf 2214830107)) (lf 11953868503918561476612) (lf 9298154428528259072156) (lf 208915598639164)) (node (node (lf 57727112241161) (lf 14227767313) (lf 57727112241161) (lf 57727112241161)) (lf 6241755205) (lf 1941701) (lf 9482770506747171569856))) (node (node (node (lf 1679517) (lf 3424565) (lf 1679517) (lf 1679517)) (node (lf 11511308765289750265880) (lf 136351925076026) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 121510599237843) (lf 13503584176538449985582)) (node (node (lf 12215058583) (lf 3277149) (lf 12215058583) (lf 12215058583)) (lf 105015911309487) (lf 9224371956933029675210) (lf 2040053)) (node (node (lf 14832378013) (lf 10200743941) (lf 14832378013) (lf 14832378013)) (lf 40136939708425) (lf 69825364451359) (lf 9335178535360133824700)) (node (node (lf 7315365933) (lf 17046683665) (lf 7315365933) (lf 7315365933)) (lf 5436465223) (lf 16175145191) (lf 3547567))) (node (node (node (lf 1695919) (lf 3195197) (lf 1695919) (lf 1695919)) (node (lf 11584834534455803985946) (lf 15436677192) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 9003002018649834291348) (lf 140203773452463)) (node (node (lf 10330428900450345582600) (lf 3309929) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 106115691389105) (lf 53332555767885) (lf 206716307046456)) (node (node (lf 86441664369572614550798358) (lf 139271) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 119311039013061) (lf 53332690051153) (lf 140204310388959)) (node (node (lf 1450033) (lf 139648178307096) (lf 1450033) (lf 1450033)) (lf 16040714443) (lf 59930565173291) (lf 3358995))) (node (node (node (lf 3422740499) (lf 3375433) (lf 3422740499) (lf 3422740499)) (node (lf 68723570810925) (lf 128657491050586) (lf 68723570810925) (lf 68723570810925)) (lf 136904298930377) (lf 13577312605488242360368)) (node (node (lf 7969822190145161576584) (lf 3359091) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9445602264933595480224) (lf 121510733455565) (lf 9445854496202495295672)) (node (node (lf 10625756950164884652048) (lf 16912449543) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12175328519692063703115) (lf 123709890961617) (lf 141304358969537)) (node (node (lf 3959840787) (lf 12482723892) (lf 3959840787) (lf 3959840787)) (lf 114912858317001) (lf 137454927306954) (lf 3408153)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3162411) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1515577) (lf 131953610063926) (lf 1515577) (lf 1515577)) (lf 6107586627) (lf 139104396091597)) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (node (lf 11732412989545260630046) (lf 136355548954736) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 12765570287405265141786) (lf 811091)) (node (node (lf 2214830101) (lf 3473789) (lf 2214830101) (lf 2214830101)) (lf 14295867589) (lf 53332690034767) (lf 141304224768221)) (node (node (lf 10920940896786848227366) (lf 15033171985) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 13758980293) (lf 1108016365787996358) (lf 3162371))) (node (node (node (lf 647185) (lf 3359031) (lf 647185) (lf 647185)) (node (lf 136902151184537) (lf 14228652116) (lf 136902151184537) (lf 136902151184537)) (lf 117112149942421) (lf 132507192090799)) (node (node (lf 18143619768341) (lf 3408225) (lf 18143619768341) (lf 18143619768341)) (lf 140200551866527) (lf 9224362949183415074970) (lf 2007253)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 44535120437257) (lf 140202833862875) (lf 210015244632158)) (node (node (lf 4228259887) (lf 100065759117336) (lf 4228259887) (lf 4228259887)) (lf 6375989323) (lf 132506789404873) (lf 3178765))) (node (node (node (lf 270353) (lf 3309887) (lf 270353) (lf 270353)) (node (lf 104466222637210) (lf 138551887888456) (lf 104466222637210) (lf 104466222637210)) (lf 188022797254726) (lf 9372026984762365821102)) (node (node (lf 119307280507017) (lf 3457387) (lf 119307280507017) (lf 119307280507017)) (lf 141300197744817) (lf 68725987057693) (lf 136905775456473)) (node (node (lf 14966595743) (lf 425991) (lf 14966595743) (lf 14966595743)) (lf 7969930299079227113608) (lf 12986944728738600452128) (lf 9445881521099734106334)) (node (node (lf 11215841098488869093392) (lf 1572904) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8781650092566125297862) (lf 58830516477995) (lf 3178773))) (node (node (node (lf 82814444134824463330082835) (lf 3490121) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115557187741) (lf 139652607492186) (lf 106115557187741) (lf 106115557187741)) (lf 1117015867454554312) (lf 132507192107185)) (node (node (lf 50031738740763) (lf 3506547) (lf 50031738740763) (lf 50031738740763)) (lf 5033730115) (lf 139103053766813) (lf 16980598971)) (node (node (lf 123705863954585) (lf 327697) (lf 123705863954585) (lf 123705863954585)) (lf 129207314800843) (lf 8302034753247350751392) (lf 141304224751857)) (node (node (lf 1387141674337476658) (lf 14630469684) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 132506252353743) (lf 62129722712109) (lf 3522841))))) (node (node (node (node (node (lf 548883) (lf 3490079) (lf 548883) (lf 548883)) (node (lf 1499191) (lf 16643981364) (lf 1499191) (lf 1499191)) (lf 8265082710607389065360) (lf 13429734148749316948012)) (node (node (lf 29139004497941) (lf 3342667) (lf 29139004497941) (lf 29139004497941)) (node (lf 138551351550138) (lf 138553498501216) (lf 138551351550138) (lf 138551351550138)) (lf 9150593986187708924056) (lf 132507057856689)) (node (node (lf 102815008792731) (lf 3424633) (lf 102815008792731) (lf 102815008792731)) (lf 6644392003) (lf 139103322218653) (lf 16846250171)) (node (node (lf 123708011454617) (lf 12215001142) (lf 123708011454617) (lf 123708011454617)) (lf 5436448843) (lf 7181459523) (lf 141304224555201))) (node (node (node (lf 630801) (lf 3522861) (lf 630801) (lf 630801)) (node (lf 66524279136297) (lf 109963645616186) (lf 66524279136297) (lf 66524279136297)) (lf 51132995624981) (lf 62129856929871)) (node (node (lf 3691192343) (lf 3539287) (lf 3691192343) (lf 3691192343)) (node (lf 106115691405471) (lf 139654889193596) (lf 106115691405471) (lf 106115691405471)) (lf 121510733439179) (lf 2056437)) (node (node (lf 6241624093) (lf 3408255) (lf 6241624093) (lf 6241624093)) (lf 12027628456416746422278) (lf 6510338079) (lf 141304224653501)) (node (node (lf 58827831877675) (lf 15704662122) (lf 58827831877675) (lf 58827831877675)) (lf 15906513101) (lf 135255904018630) (lf 3260675))) (node (node (node (lf 647215) (lf 3211577) (lf 647215) (lf 647215)) (node (lf 1531963) (lf 16107700336) (lf 1531963) (lf 1531963)) (lf 121510330671253) (lf 140203907735727)) (node (node (lf 31337759301641) (lf 3162467) (lf 31337759301641) (lf 31337759301641)) (lf 9371810785588751548574) (lf 68725987057755) (lf 17114783927)) (node (node (lf 6375612447) (lf 15033171973) (lf 6375612447) (lf 6375612447)) (lf 12101532530700077023240) (lf 140202699612319) (lf 141304358953199)) (node (node (lf 7449468967) (lf 119856968712216) (lf 7449468967) (lf 7449468967)) (lf 100949364644900102929465414) (lf 136905372803273) (lf 3326221))) (node (node (node (lf 1450129) (lf 3195205) (lf 1450129) (lf 1450129)) (node (lf 137451705688218) (lf 128657088397396) (lf 137451705688218) (lf 137451705688218)) (lf 1540282755110715414) (lf 62129856946257)) (node (node (lf 101715094446217) (lf 3342703) (lf 101715094446217) (lf 101715094446217)) (lf 106115557105825) (lf 105181121531399715726917660) (lf 141303956054201)) (node (node (lf 14966579351) (lf 14227767303) (lf 14966579351) (lf 14966579351)) (lf 1663051) (lf 123710025212121) (lf 9408965512754617893054)) (node (node (lf 131953275027600) (lf 1884200) (lf 131953275027600) (lf 131953275027600)) (lf 62128917192783) (lf 13355938164155175485482) (lf 3162391)))) (node (node (node (node (lf 565253) (lf 3244321) (lf 565253) (lf 565253)) (node (lf 11437233557518980268054) (lf 12886392886) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 696403) (lf 139104396091627)) (node (node (lf 83417800140907063963435012) (lf 3211601) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638576148527) (lf 16644882552) (lf 34638576148527) (lf 34638576148527)) (lf 51133398278219) (lf 132506789224625)) (node (node (lf 102265185861787) (lf 3539321) (lf 102265185861787) (lf 102265185861787)) (lf 46734412128323) (lf 8265136760400524181660) (lf 68726792364093)) (node (node (lf 1324083581899038726) (lf 1573009) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 5436448837) (lf 1941737) (lf 141303419248833))) (node (node (node (lf 9887797121271134814212) (lf 3309873) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 66524279119897) (lf 15436562490) (lf 66524279119897) (lf 66524279119897)) (lf 1531270608053633044) (lf 69826438324303)) (node (node (lf 84022336846697872777953286) (lf 3490139) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 140200686117047) (lf 122610245066907) (lf 2056403)) (node (node (lf 14832345243) (lf 3539327) (lf 14832345243) (lf 14832345243)) (lf 1646665) (lf 8523604059) (lf 9445872513900345131196)) (node (node (lf 7315234859) (lf 16644186232) (lf 7315234859) (lf 7315234859)) (lf 8707854109071898132676) (lf 62129453998121) (lf 3449251))) (node (node (node (lf 1695889) (lf 3440955) (lf 1695889) (lf 1695889)) (node (lf 34638576115739) (lf 116561655005256) (lf 34638576115739) (lf 34638576115739)) (lf 9003002018649834406036) (lf 140203773485263)) (node (node (lf 10330428900450345598996) (lf 3309923) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106115691421873) (lf 51133398294557) (lf 25233924200)) (node (node (lf 4228112407) (lf 16643981317) (lf 4228112407) (lf 4228112407)) (lf 119311039013063) (lf 1144037465621381278) (lf 141304358887615)) (node (node (lf 16040468655) (lf 131951596797976) (lf 16040468655) (lf 16040468655)) (lf 16040730831) (lf 61030211084363) (lf 3260687))) (node (node (node (lf 3422724115) (lf 3211591) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860085) (lf 139652204838996) (lf 68723570860085) (lf 68723570860085)) (lf 136903762026697) (lf 13577312605488510992464)) (node (node (lf 7969714099905612644488) (lf 3457393) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7121298999747529801888) (lf 123709890977997) (lf 9445854497302812229816)) (node (node (lf 53328528793625) (lf 15704342535) (lf 53328528793625) (lf 53328528793625)) (lf 58829979607107) (lf 141302345490649) (lf 141304359002305)) (node (node (lf 3557187603) (lf 16912449576) (lf 3557187603) (lf 3557187603)) (lf 62128917192777) (lf 137454927315179) (lf 3293463)))) (node (node (node (node (lf 581639) (lf 3408169) (lf 581639) (lf 581639)) (node (lf 1107989974287310998) (lf 123157516910646) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 745555) (lf 139104127639757)) (node (node (lf 10470228117) (lf 3424597) (lf 10470228117) (lf 10470228117)) (node (lf 69823216705567) (lf 136355146301546) (lf 69823216705567) (lf 69823216705567)) (lf 12765570287955625000986) (lf 9445818464107209818288)) (node (node (lf 1946378261) (lf 3391869) (lf 1946378261) (lf 1946378261)) (lf 117111747322053) (lf 9298167940976408625308) (lf 1711436585126035516)) (node (node (lf 31339370061833) (lf 14228267092) (lf 31339370061833) (lf 31339370061833)) (lf 7315497029) (lf 2007237) (lf 9482770506746634698944))) (node (node (node (lf 13691486352) (lf 3473717) (lf 13691486352) (lf 13691486352)) (node (lf 106115288719513) (lf 138550948364346) (lf 106115288719513) (lf 106115288719513)) (lf 119311307530389) (lf 132507192090855)) (node (node (lf 100066162573463) (lf 3342685) (lf 100066162573463) (lf 100066162573463)) (lf 105015911309471) (lf 8191345281055680184474) (lf 16712114389)) (node (node (lf 12684861589) (lf 327685) (lf 12684861589) (lf 12684861589)) (lf 57729796874311) (lf 8523604047) (lf 9445872510601273245884)) (node (node (lf 11068532865974057410602) (lf 17046839422) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 6376005711) (lf 16712016103) (lf 3383707))) (node (node (node (lf 113261375897744) (lf 3277117) (lf 113261375897744) (lf 113261375897744)) (node (lf 11584825526706189451290) (lf 128656283091016) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6376022039) (lf 9372026984762366017742)) (node (node (lf 84122774184073) (lf 3359083) (lf 84122774184073) (lf 84122774184073)) (lf 106115691389089) (lf 68725987057749) (lf 206716307046456)) (node (node (lf 10805829787) (lf 1187847) (lf 10805829787) (lf 10805829787)) (lf 128107132035269) (lf 53332690051105) (lf 140204310388927)) (node (node (lf 26941189365801) (lf 426024) (lf 26941189365801) (lf 26941189365801)) (lf 14966972615) (lf 59930564976683) (lf 3391763))) (node (node (node (lf 5570224147) (lf 3408201) (lf 5570224147) (lf 5570224147)) (node (lf 68723570810909) (lf 131956025983066) (lf 68723570810909) (lf 68723570810909)) (lf 123709622395033) (lf 13577312604388730732592)) (node (node (lf 7969822190145161560200) (lf 3391859) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9445602264933327044768) (lf 139103053766869) (lf 17114833147)) (node (node (lf 106113677910173) (lf 17046683655) (lf 106113677910173) (lf 106113677910173)) (lf 120410416455883) (lf 141302345474265) (lf 141304358904033)) (node (node (lf 31339638579221) (lf 1572916) (lf 31339638579221) (lf 31339638579221)) (lf 123709085573325) (lf 1941613) (lf 3424537)))) (node (node (node (node (lf 10201727113) (lf 3195179) (lf 10201727113) (lf 10201727113)) (node (lf 31339772813353) (lf 136351656640566) (lf 31339772813353) (lf 31339772813353)) (lf 6107586579) (lf 16980484301)) (node (node (lf 30238247673875) (lf 3408215) (lf 30238247673875) (lf 30238247673875)) (node (lf 11732696719070832476190) (lf 138554572243056) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 122610379350227) (lf 811059)) (node (node (lf 4093911069) (lf 3506557) (lf 4093911069) (lf 4093911069)) (lf 116561924391109) (lf 69825498701915) (lf 139105067180253)) (node (node (lf 10920940896786378440712) (lf 15033573472) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 14832738507) (lf 135255904026855) (lf 3187075))) (node (node (node (lf 253959) (lf 3408183) (lf 253959) (lf 253959)) (node (lf 105565532897432) (lf 14631305306) (lf 105565532897432) (lf 105565532897432)) (lf 121510599237829) (lf 140203907735783)) (node (node (lf 13745439023113) (lf 3440993) (lf 13745439023113) (lf 13745439023113)) (lf 140200551833775) (lf 9224371956382669815962) (lf 17114800375)) (node (node (lf 1302559) (lf 1572869) (lf 1302559) (lf 1302559)) (lf 12101532530700077023300) (lf 123710025195679) (lf 210015244632126)) (node (node (lf 7449485359) (lf 102264782405656) (lf 7449485359) (lf 7449485359)) (lf 7449731147) (lf 136904835915977) (lf 3195149))) (node (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (node (lf 137451705696443) (lf 139651399532616) (lf 137451705696443) (lf 137451705696443)) (lf 1540282755110715414) (lf 9372026984762097385646)) (node (node (lf 119309428007063) (lf 3309933) (lf 119309428007063) (lf 119309428007063)) (lf 141300197744801) (lf 68725718556749) (lf 136905775325369)) (node (node (lf 10671579287) (lf 12214255623) (lf 10671579287) (lf 10671579287)) (lf 8560226109437932765320) (lf 1585320401457348640) (lf 9445881521099734106302)) (node (node (lf 11216124826914795126800) (lf 13422362664) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1712209) (lf 13355938164705535475786) (lf 3195157))) (node (node (node (lf 1220629) (lf 3539273) (lf 1220629) (lf 1220629)) (node (lf 139101174472891) (lf 15436873824) (lf 139101174472891) (lf 139101174472891)) (lf 1008925627771322520) (lf 141303419363561)) (node (node (lf 50031738707987) (lf 3539315) (lf 50031738707987) (lf 50031738707987)) (lf 5570601027) (lf 123709890928845) (lf 17114816747)) (node (node (lf 123708011454623) (lf 1187880) (lf 123708011454623) (lf 123708011454623)) (lf 119860593524939) (lf 9445746397716005191840) (lf 141304224751841)) (node (node (lf 11363464596172608782356) (lf 15033172020) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 123709085556937) (lf 68726792478797) (lf 3162395))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3522847) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 34638307581975) (lf 16912449588) (lf 34638307581975) (lf 34638307581975)) (lf 8855378520966094717072) (lf 13429788191944845393964)) (node (node (lf 46731190542357) (lf 3440975) (lf 46731190542357) (lf 46731190542357)) (node (lf 138551150198940) (lf 139653010145376) (lf 138551150198940) (lf 138551150198940)) (lf 1794139) (lf 132507057660081)) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (lf 97322144410151951708749891) (lf 139103053717709) (lf 16846119099)) (node (node (lf 7084274890716363292816) (lf 12482723857) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 5167996997) (lf 194620672467010) (lf 141303956250849))) (node (node (node (lf 368669) (lf 3457327) (lf 368669) (lf 368669)) (node (lf 66524279136281) (lf 116560715481146) (lf 66524279136281) (lf 66524279136281)) (lf 51132995510293) (lf 62129856929839)) (node (node (lf 2080563219) (lf 3359067) (lf 2080563219) (lf 2080563219)) (lf 140200686117051) (lf 121510733439131) (lf 2007251)) (node (node (lf 10805813403) (lf 3441023) (lf 10805813403) (lf 10805813403)) (lf 127007486189767) (lf 69825498701903) (lf 141304224522429)) (node (node (lf 58827831894059) (lf 16107044881) (lf 58827831894059) (lf 58827831894059)) (lf 14832738501) (lf 1908841) (lf 3326211))) (node (node (node (lf 9961593105864873607174) (lf 3227961) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 34638710399019) (lf 16644571256) (lf 34638710399019) (lf 34638710399019)) (lf 134704470204565) (lf 140203773485287)) (node (node (lf 31338296188949) (lf 3195235) (lf 31338296188949) (lf 31338296188949)) (lf 9371810785588483047582) (lf 53332555816989) (lf 16577781943)) (node (node (lf 2080595991) (lf 1884165) (lf 2080595991) (lf 2080595991)) (lf 12101532530700077006856) (lf 1144037465621479630) (lf 141304358953183)) (node (node (lf 7449600047) (lf 123155503644696) (lf 7449600047) (lf 7449600047)) (lf 14027448523) (lf 1117024664621465800) (lf 3162383))) (node (node (node (lf 1712273) (lf 3227973) (lf 1712273) (lf 1712273)) (node (lf 1548349) (lf 131955623329876) (lf 1548349) (lf 1548349)) (lf 123709622493385) (lf 62129856946225)) (node (node (lf 119309428007061) (lf 3375473) (lf 119309428007061) (lf 119309428007061)) (lf 141300197728433) (lf 105181121517887267174711324) (lf 136904835801273)) (node (node (lf 14966841503) (lf 14630469639) (lf 14966841503) (lf 14966841503)) (lf 58829979623499) (lf 123710025212113) (lf 141304359002361)) (node (node (lf 131954281685136) (lf 15704342568) (lf 131954281685136) (lf 131954281685136)) (lf 53331750395977) (lf 138004750246123) (lf 3211543)))) (node (node (node (node (lf 73735) (lf 3277089) (lf 73735) (lf 73735)) (node (lf 11437260579666835849238) (lf 109963377180726) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6107603027) (lf 132507057873101)) (node (node (lf 83418980732527781374738436) (lf 3342673) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576148511) (lf 16913318012) (lf 34638576148511) (lf 34638576148511)) (lf 51133398278171) (lf 9445818464107210014928)) (node (node (lf 119857371906203) (lf 3187075) (lf 119857371906203) (lf 119857371906203)) (lf 46734412161093) (lf 9298167940976811344028) (lf 208915598770268)) (node (node (lf 1324087980348203014) (lf 13422362641) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 6241787981) (lf 2007273) (lf 9482770506747171700960))) (node (node (node (lf 1286289) (lf 3375413) (lf 1286289) (lf 1286289)) (node (lf 66524279021593) (lf 128655343566906) (lf 66524279021593) (lf 66524279021593)) (lf 12544200348022960848916) (lf 69826438324271)) (node (node (lf 100615985504407) (lf 3178845) (lf 100615985504407) (lf 100615985504407)) (lf 140200686117039) (lf 122610245001371) (lf 137455464251602)) (node (node (lf 10805813397) (lf 57349) (lf 10805813397) (lf 10805813397)) (lf 44535120453701) (lf 6376087583) (lf 9445872513900345000124)) (node (node (lf 4094042157) (lf 16912449553) (lf 4094042157) (lf 4094042157)) (lf 1695823) (lf 66527500509225) (lf 3482023))) (node (node (node (lf 1433759) (lf 3506491) (lf 1433759) (lf 1433759)) (node (lf 11584834534455804051498) (lf 119860189937736) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 9002984002601856041108) (lf 140203773485231)) (node (node (lf 10330428896601853558792) (lf 3342691) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115691421857) (lf 68725718605901) (lf 206716307046456)) (node (node (lf 6375596055) (lf 16912449541) (lf 6375596055) (lf 6375596055)) (lf 114912455614601) (lf 1144036915530023070) (lf 140204578824383)) (node (node (lf 16040583343) (lf 136349643374616) (lf 16040583343) (lf 16040583343)) (lf 13893198023) (lf 61030211084331) (lf 3293455))) (node (node (node (lf 5570207763) (lf 3227975) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860077) (lf 123159932829786) (lf 68723570860077) (lf 68723570860077)) (lf 119311307448473) (lf 13577312605488510992432)) (node (node (lf 7969822190145161576596) (lf 3482023) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9445602264933595545776) (lf 139103322218715) (lf 9187586568371679461560)) (node (node (lf 53328528777241) (lf 16107044871) (lf 53328528777241) (lf 53328528777241)) (lf 12175256455500821782594) (lf 141302345490641) (lf 141304358969585)) (node (node (lf 3959873587) (lf 17046683688) (lf 3959873587) (lf 3959873587)) (lf 101553310987325458780586000) (lf 130857723322570) (lf 3326231)))) (node (node (node (node (lf 40134926082057) (lf 3424553) (lf 40134926082057) (lf 40134926082057)) (node (lf 135252279746710) (lf 15436529718) (lf 135252279746710) (lf 135252279746710)) (lf 680003) (lf 16980517101)) (node (node (lf 14228324501) (lf 3490133) (lf 14228324501) (lf 14228324501)) (node (lf 69823216672815) (lf 138554169589866) (lf 69823216672815) (lf 69823216672815)) (lf 12765570287955624935450) (lf 9445818464106941382832)) (node (node (lf 4093878299) (lf 3416479) (lf 4093878299) (lf 4093878299)) (lf 13758963909) (lf 1826911) (lf 1711436585126035516)) (node (node (lf 57728186064937) (lf 14630469649) (lf 57728186064937) (lf 57728186064937)) (lf 7315628109) (lf 134156258181316) (lf 9482770504547611443392))) (node (node (node (lf 253969) (lf 3506485) (lf 253969) (lf 253969)) (node (lf 136902151184567) (lf 139650460008506) (lf 136902151184567) (lf 136902151184567)) (lf 121510330785989) (lf 140203907735787)) (node (node (lf 12215107735) (lf 3318163) (lf 12215107735) (lf 12215107735)) (lf 140200551866551) (lf 9224371956933029675162) (lf 2072821)) (node (node (lf 14832345237) (lf 425989) (lf 14832345237) (lf 14832345237)) (lf 44535120453641) (lf 8523603999) (lf 2089087)) (node (node (lf 1433647) (lf 10200875032) (lf 1433647) (lf 1433647)) (lf 7449747535) (lf 15638257865) (lf 3178761))) (node (node (node (lf 1187857) (lf 3162431) (lf 1187857) (lf 1187857)) (node (lf 11584834533905444192282) (lf 131954818023496) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 5570617367) (lf 9372026984762366017710)) (node (node (lf 101715094462613) (lf 3391851) (lf 101715094462613) (lf 101715094462613)) (lf 141300197744825) (lf 53332555767837) (lf 141303956300009)) (node (node (lf 10805829783) (lf 10200743943) (lf 10805829783) (lf 10805829783)) (lf 128107668971721) (lf 53332555735073) (lf 140204310257855)) (node (node (lf 62125695688745) (lf 12214255656) (lf 62125695688745) (lf 62125695688745)) (lf 16040714439) (lf 61030076801099) (lf 3490067))) (node (node (node (lf 3422773267) (lf 3424585) (lf 3422773267) (lf 3422773267)) (node (lf 11658617006051033448476) (lf 136354072559706) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 136904298930329) (lf 141303419363565)) (node (node (lf 1269787) (lf 3424627) (lf 1269787) (lf 1269787)) (lf 9445602263833815416992) (lf 121510733455517) (lf 16980599019)) (node (node (lf 123705863954589) (lf 10200743953) (lf 123705863954589) (lf 123705863954589)) (lf 129206509478091) (lf 123709890896033) (lf 141304358904001)) (node (node (lf 33538661834773) (lf 13422362676) (lf 33538661834773) (lf 33538661834773)) (lf 132505178595533) (lf 68727060930667) (lf 3473689)))) (node (node (node (node (lf 13422952585) (lf 3260715) (lf 13422952585) (lf 13422952585)) (node (lf 31339772813337) (lf 138550679928886) (lf 31339772813337) (lf 31339772813337)) (lf 14698586323) (lf 1135039063399416012)) (node (node (lf 1677910035) (lf 3424599) (lf 1677910035) (lf 1677910035)) (node (lf 11732696719070564040734) (lf 139654083887216) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 122610379350219) (lf 679987)) (node (node (lf 6241394717) (lf 3539325) (lf 6241394717) (lf 6241394717)) (lf 1630279) (lf 53332690034719) (lf 139105067180221)) (node (node (lf 89464347826477860678582280) (lf 1884177) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15906480331) (lf 130857454854342) (lf 3195139))) (node (node (node (lf 385031) (lf 3424567) (lf 385031) (lf 385031)) (node (lf 136352328261814) (lf 15033958496) (lf 136352328261814) (lf 136352328261814)) (lf 134705007239381) (lf 132507192058063)) (node (node (lf 31337759301653) (lf 3473761) (lf 31337759301653) (lf 31337759301653)) (lf 140200551833759) (lf 1810525) (lf 16712130791)) (node (node (lf 2214846491) (lf 13422362629) (lf 2214846491) (lf 2214846491)) (lf 12101424440460528091144) (lf 140202833862863) (lf 210015244501054)) (node (node (lf 4228243499) (lf 12886147096) (lf 4228243499) (lf 4228243499)) (lf 6375989319) (lf 16712081641) (lf 3244301))) (node (node (node (lf 663569) (lf 3547567) (lf 663569) (lf 663569)) (node (lf 1126004373065261210) (lf 119860995244116) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 188022797254678) (lf 9372022478413690945710)) (node (node (lf 88520954912905) (lf 3342701) (lf 88520954912905) (lf 88520954912905)) (lf 106115557171377) (lf 68725718556701) (lf 141303956283609)) (node (node (lf 12819095707) (lf 12482723847) (lf 12819095707) (lf 12819095707)) (lf 8560262138234951729288) (lf 12986944728738600452128) (lf 9445881521099733975230)) (node (node (lf 11216124826914660876304) (lf 14227767336) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 62127843434573) (lf 13355938164705535475754) (lf 3227925))) (node (node (node (lf 29138736029715) (lf 3162443) (lf 29138736029715) (lf 29138736029715)) (node (lf 139100906021021) (lf 128657893703776) (lf 139100906021021) (lf 139100906021021)) (lf 1117015867454554264) (lf 141303419363505)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 6644342851) (lf 139103322218709) (lf 17114816731)) (node (node (lf 106113677893785) (lf 426001) (lf 106113677893785) (lf 106113677893785)) (lf 128656686547147) (lf 9445746397716005126304) (lf 141304224751809)) (node (node (lf 1387139475112869908) (lf 1884212) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 132505178579145) (lf 68726792478765) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p2313253 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1602615c3270b3530763d88937127a2cb449986d11832240c49c87ab046a20c460e4c299742160a613c281006930960f082c89827304c4184bd18d722f42611c5bb0b39307604d800b03fe2c9c60e4c21924e2e6c366487991de21e260fc22b126d306600581e9170d30462fa859681e303cc078812f01312ffe28c855c97cb0c7c2d24bcb85222f0a49fcb4712051ec64a687b1179624fc360893917fe24da49fcb2d12662f9449f821b182124fe2d3800d001224fa5f2cc1917c9303e3da889b08b52f9610d86b30dd52f2e3d8894d126e2f2c3608bff12712f2e10d809b001a002c0048bcb0b4e24f43c5877f0f1225144a7894b17fe24e45e2893b03d609b410088310f5621d45f24bff843a24d25e5c21b165a24cc49e878b0efe1dcc3c48945129e25444a5852317fe1acc3774ba58e1e2e6659f89128f6325345d28c19165a24cc49b8c0f001a002449e8b99165a24cc04d800b0dd61bc43588bcb129e225c3d8883703fe2c0c60ec1e912762f1449c4b998b4e1acc376893f88f211dc5e5893f128a224c3d5887517312f2e2388bca98231acc3764bc18bea19c25d2c94d1782304449b8b2d1266026c49e877f0ee61e244a789511296148c5ff8c19001a002435986ef0b4e170c49f8ba507da24e41a38bc510ea24ec60dc7ab10622c0a60cc6bf128d305e20f8c158dfe1aba609c91710292f962e18be4974b002c0f48b53174930465968933181f08ec49e4c0d962a116a605c907113d302656e845a980f248c44d4bff88e211e44a0893f170613541f68895176a15625ddc16b01e52cb6596894d177602945ff89390d8e251a602c04705361f34470885897ff029449c8b2d129a026c5ff48539222214a5ffc93d0da2240c3d5883117fe24da601c6170e55300620f86ae97ff2c9c49d8bfd854208625fdc7e5121e20225d5c3b517552de61ee833e8fa300340058b788f53011c3d487d097f309b41284bf787da1582596c0a512721b045964bf5875600d25f9c4150a3212525f8c8990f66080a5f7cb2712752f065e0894497db224c48b88ba974b21d45d24beb8e0e1aba5f4c7030d5d2f9e0f481fe97cb24fc1f6834697c716b40d04be18c3200d25efc60b0d25205e483881697bb24843da8bdb905e07fa5ecc5270e812f5e18c859697ab186c097803497a7186434c4bd18c2e1cb25e7c61b00692aae5558832979b2aac44a4bcb970625025e4c6b508da2f1e2e186ee978b0a8410a4b93856e2e4a5e1c5230e7d2f063c5893c977f0f5c34b4bbd8ca21d6a5ddc22f12692ee639d8b3f11712ede5d387f2976b1eb445e4ad795ae2482596c09b16592ece2df86e8976316e43744baf8a6218b43a14bad8a4e15845d5c3b70e752ea62e186e8974f245c4184ba5801a00242d38b9997320d1c1f6894a97472cfc39e4ba189fa140401a4b9f92161fe646187f896272414589873c973b17143744b9b8f5a24123fec90f0ff92e662dc894696871ae45a14b97863211225cac73f07861cf25c9c70104bd2e4602381010f922e3e48887fe96fb09f45be4b8d8da22d0439f4b8b88b60f0439d4b898c521cea5c3c1ff170b2d6c4184b83801a002c40c4b8188921ab43954b7f863600d25bec6fb04bd2066206842c8f5f1ebc40c4b7b8a0e142401a4b7989aa10c25bbc82f16eb1ed4490873a96e718f43ae4b718a0e1caa5b7c71316db240c5b5c91712292da63c586e896cf08dc1568214961700340058b0a96cb07ac0ff4b63957e20ba5b0c6f9096d2d7e28e873e966f2cdc40c4b5d8c42167241cc41f10712d6e3d58b5992061b4241cc4eb096d1ece3d9883896af185c34c4b5592062d4e48b883103fd2d463d88896969f1dfc3764b4d83fe2d2e44b8b49918620da5a3c91711252d1659f887296870c6427f84489683240459fc92312412cf6482890711d52cee2628712967321e459bc8ef12112cd61458218966724843da89010da1204e47f881296631ac43bf8b2f846e1baa596c93d046e085a595c24f10931ed442445a38c7a168a594c76d0e552c9e0f58b25801607fa591c2370dd92c862e08b1f86320d8a58ec00b03fe24da58dc5b50dd121ee3d8887a9633184437b872c962f11b43744b15913e2c4e483892696231f2c437c8ff10dd2c3e22d8b0d863e1682585c40f08592c262db85a0960f18f434b41f983f22c163698ae795ce20c240fc8e1103d2c0e0f5826d03f52c0635e877108ee1bb257fc6010c0600b2577c39d15dd2bf617d838706de0c4443f890f10c52bde1eb8af695f7194c1eb805495f31afc35748d59246235257bc1cf00a92bd635e876f0eb52bce3a386ae95e318743954aef873e1caa576c4f909f600d2575c6b70d5d2ba632187690eb52b9e48b890295cb271c04489fc95632ac40034ae380fa07fa570c0a504152b7e22f842b15bb2b5c44d4adb8a8a150c02a4ad98d861aba3d0c7a101061e7c0034ad78f6a224256ac27f0c292ae62f68ab90be52b4e30885ec95a31b3c567c903159b1eac41881fa95971f24564c02d158f1e843de4ac58f36001a561c007005a1e6c48787ba9583243c3cd4abf924620ea55ec61d00692aee15c825c95730e7c01a4ab7821200d230ac61500692ad635c873295670a4439e4ab1808e1e7c48887c8955f1f240234aad8e1e2aae3d689189553283411089f4954f04a408680490069) (ReplayFast.packedGroup 6 0x331403480ab05f2022c003879b0f3a20240b8855c89430c7c607449d894212743574d059146340e46188409a03227448b88f499ff116c56e842895bf159456f4cf599ce25e2250c04d009200c401784a10a261bd42a74c7581e625e256fc99518ea26b456f8517097e33d44bc8cf919fb1b4467dc22d130133ce679899518ea26b456f8517097e0134024854d131a33d44bc8c610da233e64818cf78f56224c6754c6180ca018c10d822718c133d6206806700c6018407980ed043601f44be8cc51122224c3da87ab1136240c22d86d3063e169c2d78ce299e701340248031005e15a42a6851519df1db44c64bb5976a241263ac04d009200c40178c750ad215343b3851498eb26540308adf00c631d40798979081a145c25f8031005e33bc37686b11302145428980890a7633144da88910f6a226c4908ce5130a0854678c28b0e7d33be2068517097e1b044c28ce511361ed44488ceb99ce3312665c5b5134130266048cc498eb2b7c28b84bf130226540318061005e31d44bc809901d931d62068089198a22443da889b08be02946654adf813626542068517097e019c0318061130233ac4d6845f15be226c03e80890f6a25e4448890101ea10a410d83090da6169c1b18c7499d70124058806300c200bc675823919db026407a4ceb809202da56fc40d15bd33a6603890099cf02244c04ce5814a117a671c3611321338602480b099bb03cc3da809b19b9337e44880a50f6a337644d845e999f333c0fe449d893a108266dc6fd0bd9336603380650c6e183434a4cd7897e15fa66ac53b0afd334e206842899a32d8c1054ccf980e20ba666c6230e75332e4c68cc9846e2612663c2670e653316206842a998705b42b04cc18d521692220c031005e110265fc6f909de1cba220c4410a1932f637a87690e5932ee37a87690e5532e637a872a996f148c39d4cb5881a13542158bcd0e2932ce380875c99630194031804b00921bac17a86c10d7a0b22657c0a512f132b61f6866c99570fb433a4ca985160a44179827d1311329e20b8ac4994b1be42a74ca39076248c3f84ca183de1a8264fc31f06ba11f264ec6fb04b9326e310859a9933118419980ce8f3f24443cf4acb9596011a64bc0a508c13256052820c992707a41054c8f80ca018c1108c61131931a604281fc9033022440c4b0780ce01943b48b06955b09744c444858d6e12123ddc7bb0059162628b857e890b31a42c4899d134a26c421184d50d6626b44c084851322263455689b5191e324664186d0991f26044d286a500ce019448089030f6a1eac49089150e1e1c4c2fa85f704ce09b44d489890b821a4c310873d19130a2c12e4aad934a26c42c48423133a135424289910d6626b44c086a5155a25e41168c8904ce09b44c482a704b92ab6033806300c210346478aad04ce1c4c48a89190f561eb44818895190a1b4421584290b4e086c03e830901d60d7404d831f113a1182647c2a7055a26244c2826d044232263898c8796da1b42556c06500c60bcc1768777043626a436885f7155a2412242c99d0d662604498806500c6015c1968485190e240448187b50f56248448a870f0e2617d42fb85fd0bfe099c13a826d131a26a401689890f761e743e38c89136a1ddc646c2a705e53226033806519121884645cc5b0d2532264aa806500c6015c39e873b0516054429382ed008e08d414b8984990f260435989ad18d6321636a8c83845625f2640c47912f231fe2068c5f811210aa418c9b50dbf1de44c6458998d231fc2c486df135a20c44c885a918f920c620684231302162436f89ad0ada317c23a8979106231e611686d09063265448187ab112620c44d689b1045a02242158c790e1a080a63fc5890dbe26b4366856d18be26944d88c790bee31f64d48c7b8f1a263263cc6bb132a240c3d589150d4e1a9402680310e1e132c4cc8c7786fe12ca2c4c5890d6626b263acc6b132116262c489810d7626542d38c5f00ce018c2bf851700c21034635899108ea25e411680890da2240448187b50f56226c449845b085a0c7c637c30906b916262c48c698d762652562c79d15893176145826705e5162662f806700c615fc28b89a51362019462e84cb133214ec4da86cd12021ed4490873b0c42188c4d486950b121a5a62ec06700ca31746344c5f936200c401784bf087e265428a85750d6626b462f899108ea25e42068c6f18da2602630cc61130931ce10d8c7184ce0bdc4c64c6d8d9a0224636890a98df26944d8806700ca169c4c08c6f0bea17dc34c89a898df1c3c044891d18db2d442154c5f98be31ae2d7897c98bf317c634c6b3135a319e3878c65922a1eac631c9030d99318615682f498bf2694033806518bb17d42fb89a90d32316e2d989a098b302240fe4c57808e18c43e788b711c531560d28495092603e407e836d06ce2b0a43fc90f10fd314e20f84b696e31ae43c18c53184e186c5b84c538d721cbc3968509179d2f4e2008bd298a30e941d08596989f19042ce4c4d806a2bc62818af09897060c282857c9893141401a4c478eb61d7c1588af6988b0e9c18e4c438c821a5a620c63d134130f661b861d187930fe61b861b187b2bb461dc03518730a043974c3795da1caa61ac2291867005c0694c318a3a29da617c3d3078e1a5a60fc2ad0dea1d7a60ec7b1126a307c60e4c2d88ea)) (q (ReplayFast.packedGroup 6 0x31044d48763134a191c4d047638b5231946a847618ec21aa43b14441816a266420a857512aa015c49884bf088226d467a86d1120624144808917120e248c4498915115223d4493889b0926125439d873f08b6117c0e383c1029a0c0403880470f9224443ff87bd1102359c4ca84ff1362351c38787131352045c57f4d67998a10a408a838701fe0dc412685d70d4135962d9859699eb320c4c04441816a110467a4c6198c2263267ac0b5133210542ba849d00c6018425f86d112062424480891711de248c44988ed1136116c22f809b1aca13fc37a8995198a10a403e8cf508ea03ac4c88b07065e268435b86c30eb61d7c3108c41135219b42fa872d0596263267accf5132935964cc84151202248c44d845f08b6240c48b88a9122a255402b8931097e26c43878713092612541c5811703660c040388ac29ac7310434b4b578b5625f2220c57501bb086c6478980816b26640318061005e00c44ce850d0a22110405a80dd01d6086c5ab4d618dea241448388bd1a1626a43b48c411abf2684361875a96af11c44d6851908de264425f8b571352348e2d48d231a152d5e4d08b57195f1e0c4c64b578b66019c0328b5681bb2674219843f093a12fc4bc80dd135a11b44c884150a3232bc6af8d1d93421dec03380651a39357e4da8519082a26a41f68559117a230448388c3113e24ac6728ccd130a26943608d598dee1aba657c6f50ece1af43af8caf1ab226826aec01712f9356635e87671a0716d43754caf851626346aa82a7130a262467281ef1146340c6574cbd8c2e32f206ec0dd136a25e44ce849d19fa2404491889b082a14646728c71930a1b146384cd999b21b5206ec43d097e037269cc5af0da903764ce851d0d9625e42418415065a34e448388bd124e037269cc06700c2227c482845b063e0d742d38cfb0da903765e1851d0e76071c20a895500ae15742ac816d1756011c3e487c71222243c440888b19fa240c4808917124622a444d849308b60e1418083f1199a0dc205ac09b01ba26d405a851d12aa015c25f80b9082a117c44e889b1146245c49188c3115222e449584950aba15645e1873b022604fc5d581c71923011c3e688e1101e05c205ac0dd136a147404d804912f202d420a845f1136228c49188c3120224ac67e89ad00ca018c5e1828b131a1dfc64847b580ca018c3c189a90b52342c45e88c1120e230c482892b0daa1cfc10d828b05d90376219843f097e1ed406e89889a472ed436a4cd99a722614638cc1f13192c1e2d385a913422c1c4d440dd81ba1b146914c1f8eda307a06ec519082a026c4aa806500c6015c0248931130a02d40f7846f01ba117c4c8889d1136245c491884b115222e468589a90ed233644d28c551ab231c41274d5980ca018c69847b58dea10fc24e80491ab21ed43af86c5016d356e46188c09ab30a9c4c64d518bee1c3a6a5cc010a291ed63da870104b935265b687168f6b1c9c3808031005e0a243bc85150a22107c35786c31341127624e898c8f571054672449f9a8a1c4a24ecd49093e26b46aa89850ee61af46a889a91a9626c424e8517097e356414582a7131207bc3d58d5713011eae35a8913122a1ed43d5883b117632bc376846d08d22644685899c995f086c11d8caf041535666a4849f135a35544c2877300ca018c17a82f30436099c4c081e91a8a35623d6c7ad106607ea6acc2671a9626c425f87129aab1dcc0328063055a324611b82f4893f260424f898d1a9212fc6a589b11922240c3d589151aae2624153806500c615a46aa82f2893f26346a484bf1a9626c44c08c9112061eac48a8d5713120a9c6a889a900ca018c02680490a921bfc24f870f0e2617d42fb8267134a0bcc3a585ea9aaf09b43894d5584ce1c4a6a8cd491aa21ddc4c64d519a96352424e84bf1aa226326a9cc07117135464d8806700ca018c01789811aa61d643ab82a70d2e1a544c482870bea09b417b87151aa226b435a86e71765354e4d8806500c600bc17a82f304ce0a1c3898d51135a1af46208cb29aa3086c6434d4f83d226026a6c9150e1d352e24e804d009213d427f85489583001c56088089a93127402680490a9a13ac2a74d4780ce019469a85a70d9e240448187b50f56248448a873b0e1e18842fa86949a6b019c0328d349a8b247c3d981fa9a8719b46a0c9211246239a69fc59d134134f603380610b4e2c7a69dc06500c6240448187b50f56248448a873f0e260a2c13382ec9a7308844c04d3797321c4a69ac6990d2e17d43108d338e1e2e6439d4d3185160bd44c64d2f85422622696c7050d5d34ae3c4898c9a5315743898d2796d622ea692c6ef046e1e52691c6f50d5d3486179898c9a3f185c34a4d1d8b722d5a68dc06700ca1dec68cc5b90d2d345e12f89889a2b188439d4d138c2217c2588cb11008d34462d48d0b1a1f2ed43664d0d811207fa685c3ed0ab134260f48089130a08e44bc4d07841233ce493883f920e20fa678ccf105e52d6e0448adf88562d6c449479b914e23cc49084930d421cec1b285d70c4217ac4d2449d809a012424e8adf0a991276018802f093a145429d8512893b265456f899d19e61adc24e86bd0d8a1e6c23f479d823615723cdc0b9135a261428b84bf130208843688985130210344aa893100ae240448189050f6a1eac3d6889b112622f422f845b0852) (ReplayFast.packedGroup 6 0x2f7a44ac46d1a7d1e6e24e806700c61e6c4c8847312091e6e24e8513016a1c0c67189b509de26c42758995081a16d402684bf065a3614310879b00ce0194031858108ee25e46738891112a248c483892112321cf4389828b04ce34826c5c70f1b132f342144d87920e22526c2c6bf1a570ca42cd4ce38d7e1dc4640c6470eb5225e2918d0a8a2716d4289457588b20d12289c575134a1afc44b8c811a56144a640c49d00ce018c01780310b021ba435a85148a271afc4d28575112e02d425f8513132a13ac6408773131932064ce89b1135217dc4da8523174a3332289c6bf134a15d444b8031009600bc02684230a2a1dc42894897816a019c03084bf09de13d4358899d132a1ba420687670ef626d44d486230a461cec4938921120e248c44f88b908b6342c18f8ce28aeb16d46408d2b005e00c444b8c810aea145421e84851b07187c2cb4c81912e12140188c810c3e00bc0188d830a2a11cc6bf4d83887a165a69ac473065132064d880b500ce019425f87ff0d2e18f44da8c81133a13ac23b899512f23426206870f1232241c44a8ce6990326c425f85231a69225e68e80b509ea26542da840d09de26744d286bf009601344d488970ece26d432d85230c46166c39d831f1819225e25f86bf016a1be427784f5132a16d424286eb043626046848d8312f211f40448c81112e230c41b80b503fe07ac3578989094e098a6c1c6bf009a11e46c0c3290b41342610d80b509ea265420684bf04ce1ca42cb83090852225c4618837040634240fd47f5920e1fd26bfc31d0b2d35f63b986ec9af716fc3774877920e21da6bcc7071aef0a8412e47ff80ce01942fa87fe9aeb1aec357484390be210a6b9c6f90d5d339e673842a9ae30a2c1794d6f83d234326b6c6210bd912a6254825e9ac31da431e86c31a8d34ee19583609a371b34664cb410e7532a60328063051632a466482f497631afc5d84cef8c42346c4d04ca980ca018c6544c7b81da25e2482c79b0b01144e32d859c819316d42ce40b5893a019c05a8063005e00c406485110b0220c424e8067016a018c0178031019214442c085130f6b26b43cdc78b1319144e05a80c9006200bc24e806700c614442c08c7b016a0324018802f0a2626644d8849d00ce018c2888581082a14b467789910d961cdc25f89a90f221ed43b186cd134a240c4828d3b122e241c17189151152249c3cd8713092a1cfc38282491311353648389050d9e08ac4c04d3f8b862c7a698c6c70b351e6e24e8067016a018c0178031019214442c085131362266425f898d0f1a1e2c4d489ad0f6a1e6c657ccf50d9d1e6e481879b122e17d46a647b58b4e16a458f8990819303243da8caf13511ed60648d690f69345e5ab86cc8f3714b420a8903120a240448b8907124622a4493879a8f6b1ed44c880b5005e00c42868cef963e2bfe2db89a08f6b03246778d3f0cc203243938999097e1ed46b4899c918317b44d2479b8f36125439f80f70516093468b47b5936a26b42a8851d0f6a1e5a064cd3f135a032405a8999093a019c031802f006212fc2c0850d15fe26a46988b1f132216a44604b1f80ce018458f4d318b4e26842db89911183019c0318581133a01946b089b50a3a342c45e88c1120e230c482892b0daa1cfc10d8d309ac3019c0318581133a018420a851901ba1b544808d611246264444d831906b635ae18f845a9a7f332c69f4d478dea1d6a476c8ef11d934fe66c80c91a7d336635f89a096931bdc56940c9816a2d2406489ad19b2351c37b8c409a8f1adc025804d0cb6196436187671635336635b804b009a1c8c308865b0cb21b0c58d40c9969226a431080b5093a019c0318061009600bc02680311a8e17d439186110b02196c32c899d0a1a1b0c0648cd9132216dc1b14cd9960e0fb433688eb120e241466c40c980c6018425f8309063211144c88b0707da19b447588ed120e23bc43b8905117e0d1c36a85630192086c6a9c0f512f1351e5a489a90c4202d44cc849d00ce018c01780311342351c4da8d530a1a16046b4c7851319359e3668d5f927e10a26a9c6b7097e13fc4ce851d0e76248449188b91a1626446a7c5b717ad351e35b86f5131a1db4396826704fa03744c089891a3f07ac638cacf0da131966a9845a98830134018837d0be12d265a4863513412d2630b806700ca2d242d98caf0d312d26025804d1882197a449c897169207f23ffc5b30d311106606873a887f341410540b5887e26b405a846908ee25e44ca8999082a12fc22089b50a5a26040448cc519962244491889b1242339422d8985063e1b044d08d150b35110605a843f135a11dc4bc8031005e11a428989950aea127425f86bd0dea1d7c145898d1aaa26144c0821f014a02240f48cc504162afc448443f933202d42ba849d005e00c425f84410a5a26d421f89950a261ffc638483b8b821a623ffc9990a5a26d437a852f0a56105406e86d11206240448b8923112620ec662842913421b0c3af828b0ffe353c10547ff92aa015c49880a500d225e423a89910616353c3ff820895ff019c0328d1e8fff001c3d1897d11fe062c3e5c7cb008d10fe4cc84410a5a26d405a8575093a12fc21f843308ce13fc4d8806700ca1ffc62086970d2a169c2fa8c668fff26443ff89a90ec6269437e8d5f132226a43b189a50dfa1d5435747ff8ec2))) (q (q (ReplayFast.packedGroup 6 0x391c4e94e539ca6275c11789ba9ca7089c11289b69ca305840874e4f845e005c0d04e4d950e131453d4e4b943a28cc47e8aa28c1f183c2f64e498b76166a723c9bd11fa26ea722ca2f11fa2862626c9c719ca285261fc3d107012df61ea832a924729fc2628a7292232444511491785222832488c8fd1419243e47e8a1b199a2862483c161021923fe02680490a9923f6148873e91f7274c54389ef14ba0fb400b834491f30f6432e854b809e15322a3c54b00a2151a47bc165016123d618a835a91e7018400f48ef935a00d2470c9c5014a284a464c8c911c21c3a09bc44f026e1122467c4f3119d2386388826d13fa13144fd48d18b561b3a467c4f700692326464870e919b1ad423688cb8b7a1bba464ca2b098a28a2463c7851899231637c8c3e916f1b1c10c485d85422df200cc0590031006e02c801a8033003c00c401b801e006a016c85d0059001e42e80068fdf21743f747e390ba1f8a023c8b7008d204645b88108fdb22dc3f6480791c2201a3e0c8e10f811e9e47087a68f4b23843d2488391c2220a402c8ff10091e8e47f87a2918723fc468484791fe211a3f4c8ff0fd11f7e47f87de8f7323fc3dc45879222161a458c911116122064888880903b244440e47dd92221f72412c90f1049215e48788569037243c40d47e5921e1f92443c907110d22a648b88f4860f245c183407b922e01ea453c9171151212e48b884a90c3248c43047c592461f1242fc923114d06d642f81b482a7217c0a947cf90be1f3a428c85f10a11fee42f87fa8fa7230c3e947cd91861f32456c8c31159228e46188a2878b23bc1e241c991de0722350c8fd0d41222647d86a0910f23dc350486191e61a82413c8f90d41161e4638586904b23142c34823919e161a403c8cb0b0d201646485868fb323342c343c591120f123ebc88707890c1e43083068393209c0e441b5904a06d23eac8230369054e40381528fa720140a9407b8faa01ea3e7c7d900f51f363eb807a8f8b1f4c03d40478f9e011a3e0c7cd008d00b63e2802c8f7f1efc01647a78f8200b2003c7a7000d1e963d280068f471e8c0034e438e0a17ca6e5c7051b9539063688a82987f1e0c61f4e3f8e0a0972162c5b70589369e11a8da698971e146254c8f8436323a60cc2211831077602e81dc83bf01740ef417180b605c20b9c05b02e5023e005808e8123002c04841db80ba076a056c01101590636009818c831f004c0c74325802a0c92188c00d06212bf60068afc8627003418943ef80be0fba574c6f515d10066004801887e3017c1f8401b8012006a046c00b011937de3bf8df69b43019c6d049058b66241260fc6c5183d101603384048813019c204440780ce101a0f2c06503c9078e03281e283cf01940f3418780c6061a0c4c063031138f61cd837e9b4736946d14e3b82720a2271cc57f0af206142404e3786f617aa71ac691079a1a626fbc6fb0d6237da46dc8ef11b538c671886d09c672e6c3684833920e20ca46bc91711ad388e09382f08f931b0c65947bd9c4e18b402387c912221ef471185ff0bfa00b2718c915120538be0b0825e9c5b10042bf460f8c1e00d2715c1230e251f1e3e380469c530d141a382f90625389e26d8e2584ea1c4a711c7110e1e09d413984d9005938860e381c50411387e14c8e1d8a521cfa70dc08504ea07f270cc12303f91f0e01688b70f85385e2968e15882a116a709c5f70e2138462628a5e9c1f1a441d286969c1b0fb46a18cb69c1707a4052821f041a34142314e0990f20d12703cb6b113938166668e0397323542700c18305e537fe35b8c3c8f3f1e7c0034dfd898a3542563c1db005a2b1c415486791fe219a6fdc1bb03720822626c6b7189937e64468865922221926fbc27d0e59227e483889f08bd37c631087391be137d618f84629be704a404c4df188c637be18f859e9bdb05ac1764deb8c4237a618f859a9bcf35043374de5898a1c3a6f1c0a51385378658a8ce4922b245c48a87109bbf0ff42bd4ddd8a3a346a6edc26703f5376613387109baf105452f4dd58f1a100c34b4dd396d623a26e8c0351b9f0c5c2cb4dcd813608426e5c26504ba04ac55c4dc98bea17b26e3c459041921ae487886a9b8b1c0c2f64dc383de0a441284dc1956628326dfc41f09ea1cbc6298dbd896604ac5778034858b0c9c2d042c3858a013c1614dbb8da233a42314db9923222f426d8713023a15726dbc2990a6e1cfa6dac6c70b4136ce19483c907ae1a4a6d8c2b515ed31262818c489b5f14842b08dad8766116a168c2e305a2084a6d5c033050536a635e876f0dd1369e15580af0429369637f8707146d368e53d8701145136861d2840491eb23d43504d9f8c8a0ae43ae4d9d8c2e32ea6cdc2bf0ebd366615e80549b2f07ac0f48a0a9a030dfc25c4ca19942340467247c7921e1f1a6caca7708da293a6c9c135179d36463508d0108b5363e3b2875b054e1e626c6c047015a1f3447087ea9b0b07ac0fd4d4b8eda037269fc0bb198934863b386bd1a8d339e0f48ae099c71c0c6004bdf8d821aba289c513134124864c28d551319226e48e8b5119891e6e36082188a27144c2da86b30f36267405a86bf097e24844d884f50c2226542cb840d061210a444889231136167432389b50a462c3a490c5130d661e6c05a87030d7e00bc018870b1a95241603380650c6a) (ReplayFast.packedGroup 6 0x3334487823714893b7e2da86bf16193a8e6728a1a9d433a8c35d89a114823a8454586170b7e2dc42cb86a906361ba4613843d0e693a864d084150d76108c6668623124e2494494892b1066302c45388ed1ab6116c22f831f1dbe3a84529846d06323b82750c94712d6267c2c284150b5a3a8276fc94712d6267c2c284150b4e170c5298ea187da0c8c3368eab0ba203f424d4e098d76382476f86171a3a16fc2cb831b1d422ec421e872b0e6a1bdc6138a429d431aec76e4e09882a1b2c35d8e09124e24a44958c0b11da356c22d845f1d3a005418f87b11d4216b41f683231a16158476e84c70986050476c86210ce6075c0ec8aca9d431aec7508a3914860c642e186110b2d3a8635d8ea108da225418c85c31dc31bcc1af823b00393a8652a89910a11382635d873f0e763a8431086c11dba16d476c86eb0dd20c7c11b823908da116c51c89bf114216b41f680171c113a8e20a81eb0d96108c6c888a910c2222444e88bb124a20bc456845f0e7e1ec47514edf952629144d485089dbb2684520850915113b662da86bf0b3520362118e61101a29e45428a07154227b4552841503d608ac368890312022e9c45388a9167e3af2406c80d141227544fe8a0513f627d44c086bb0a12280476c8a031db716ac3118ddc9db31aec4c0850914023b4430b85970636309c5bd87349da3169c6ee8623140616cc4ff480d9cc220345518ed114f53b5e18c8a5c9da310540f589ef04562a1c368890311522404603845b06060c7c22f890b1ab6242447688a7174e26d44d9897512a21aec2118a4b1d4e2a447658ed1153e3b4c3638a2119ca02ac0548ac51d56202476e4ed3961a2a42755c007158a21c43ed83251d56342a6f4c3030782175c6f4814709353b465b886a90b413b2e5488303082a26cc4ba89510b4e16cc2db8a9f14ba0c8c68583ed098e130c2b081411bd219b433985fb03ae2b2a6f4c5d70c4e3b5a406ce611da61a6c40689eb1bd2249c6058b9b08b61b44366831f1cc6169c6da89e49bd325f435d88fd0e76275c31089db0a12279c66689e51d9627a2406ce611da637a44938b9b1da220347678a769da33b3c541480d924e2e6c767880c9d7f16140d4480d8d36291c75f858510193b360498452901b2a345238ebf135625c44d6894d1256356c4938c0b107e07ac22d845f063e026c76c8ecd1da23b6c35486c716e2287454d821d19ca02ac05482090f46062c40687cb1dbb0f946d78559023e05c276dc31f0b422a32768c92b1ab624a447685a70b6616dc54d8a5907da1584339814103ae3b42766c9ad0c463b3454d86a916e13b661458291116e2872768c9ab12e225344958d5b125223b42d385b30b6e2a6c52c8d0b07da0c8c26384c30cda2abc2fd8ac89d9b1884311859b0b662a6a6f4ced1114e2e9c34d86bb048a23f439d86211d9a08ac76c8999142628f428486d114e624046668c0714e229d422d85b30d8e37a276cc22b164e1cfc14982950e761a6c2118ebd12d2266c4ce8a3f0a1229fc2c285d70c5a3b5e24d8ed58f9603f43d14ebd84562c9c39f869b0da224044858c071ab63af422d4ed383d63b4c4f589e1082a3644454831f1206249436886cd0e76398c2d386211a622792769c1eb0d763b444548415082e10644a18967132e266453b822b0da2240459f873f0e760a541498a3d0a1229cc3168ab09da3091448189251d9a3b3e11586d09d9b1cec31086bb1c96291c75f8ccd15362a34765c6170b661b1c2cb868f0b360c6418d83c908093b2636086ec9d8f075c3394ec5852a3b0e1498aca9d8307ac20a88a9124a1cfc44488ad1146218441788b91d7a364275fc6b9135a142454a4ebd9d46117a75dc8fd199a284c53a86c1046e29c475cc5b90dd53ace3608eb29d3f1afc74f4eb78d821bb411b8239137d3ad636084711d6708e43764eb181fa2b0a757cccd13d139ce114809f1ce63612747c6b508e23a3a756c7df0f7d3a8e0a68e9d002a0a4c39d83c10f821f1c3f0880f1d5612542ae80f91d453aae0f584c709861eec13482011b0a01a4114808e9d53074c0b582f49d4f26d454c850914953a961f683449d430a4448b8ea114313a8e124817104523612750c9850a113a7e2de86e896230054149873b07822c441924e9d80be016c2b045098dee3a1c28485070c2a309c3964e9b9332015274cc22b03d6103426086d1120624044858b471152301c74bcd5b08b63a562ac8e93860610ac2148083065e0e347424427884e0802748c1eb11513a3e11d86ec9cdb39b407f4e8d8f462002745c14100e2044c07f4e8984721baa743c6f70e561cbc14086149d0b0c4456288629d07116c22f83b9065e156445c8b3f0e7e23f4740c2931b1939fe454892497f7050407c80fd02e22fec0564e7d82e239ee3d3880e910705c41b88883101d39e600a83b9064a001c4384e778a3227ea73aca610a32297a739c269158539c640481709cdf103c26085590aba2eac3e0880f02e2044c08d84950856361c4554e6d971e2aba735c88106e139a620a845e9ccf15745d684d3159539964ed822b13e9398e7318225045627c2731c9d50442275a730ce610a4614b45374e61950e146453d4e5f83de082272eca83098a29da72dc3cb07aa0d8272cc94d150625c44d58a9b139e15742ac816f02da395e1f583e51595395605284629c8f)) (q (ReplayFast.packedGroup 6 0x103c368890312022d1c4538b3f08521254249873f0e7603ec1c383bd1d853d0e1498f418c5e1cf2406c61710193cfe31a859a9e7b188c5594f3b90a224b275dcebb1e7316d453e4b198d6e2c6279bc0830f453cd626b84d315913cce1158e9583d63a52798c4c315913c3e2f58f0f0e613cbe17f83108fef21e43fb4f2d969610c2795c887114e175c2494f298982103c0f582290112317c448889910be1ecc24a8f27849207f2792c229169b02245a68c5e9e471bdc68941d5860a2494453892d18aa0d9c1b585d10f3e2b143dd8aaf04d207540da4f218822104c5624f1f89a63b4278ec5bf13993c6e37486ed1e3208ec2da89c895832b040b84f198b6a290278bc41d0f453c5635c85089e1f0d947874f1387da188c3364f11933e25ac5654f0f897e125a786c32f0ab13c2e2c2841b11513c260b885629e0f09ac0fd4f0599921b3a780cb5d0e753bd62618ed187ce156274cc16b05e53a5e62884049d2b09a40fd4e838ab2130c714486390d6218a723ca39046e283a626c5b50b7e3bb41f68a8a901b099c39a44a19cc220342508a6b14f22a145038973135e253c4f68aa5081a13040f58e450e7e23f414a8293143e29246268aa104561b44481890b168e356c21580891cdd31363598c4d165d391620689271256361c6058e97110d1f8e47e8ef5143d128673087e309422a8c543895112ea27bc5368a7b1d322822250c7e31cc2391c25089f913aa27f450289fb081a13047228927124a24ac6058b9b114e356c22f86d1092a1574117822517f5391647e873b13e2188477c89fe894339843f18e471d063a5420a84a113c62a0c1158e4114fa24046038b3f08b623f439d831f1c8a285274aca5f13c229dc206822b0da229c44808c07167e116c47e873b063e284c722c6211a6112860f584a1082a249c4958d8718162e6c4438d5b08b6005472286d10456277c49a8e949c8b0054534894d1d29128620a86b7048a23f439d86211c8a33347688f0109823c1425086170d1e165c1ee83090ab22fb421444a18e76188448784a113d1303e60789009e0b3be47254f0194223be6363859c9da32a3453189e5151608ac26086170d1e1b441ee890b1ab61562722c73b0c42279c7228a951512128611586c70da2166c25089009c8f169c77c89fd140a27ec7688ddd140218847234ef98b4e3c0477c8a830d9a240459f873b0c42391c53e8a7f0b6633345404f018b4e29dc3668901167e1cec3108e4714e229cc2d98ccd14e93be60f585a71df21054493892b1b0e302c5cd88871ab6116c22f86cd002a1ec45348e9589823a5277cc4150b4e1cfc39d8295052618847238f010b663c0c2608ef90b6e188c7824ef989822a6c4d3896f1df21b32782ca9514aa34445494f0394ca33345334f01882a2a34531899f12d61b342608ef9921631b46ad8e6e9c8f1adc37b86110bd61cac3968aef1c8d1f8e35b8e610fc629ec5048ef31d062a640f58a6d081a2a1c260895115221afc37486eb1df2274c23e8089065a33144488c0710be218422d845f0926161404f8e789df308ec5254c0d909a22ac62a824e97bb203c0b847e38d6e398477c8e8317ba28044fc89fd13f610342608c0d124e24944958d871816229c6ad842b0852116c22f8493092a15642ae806905f20d9c07c832f01760c4404687e310d1303647e89f1165e27d25eece830d6e39845ee8415181a29f435f8ebb124e302c5874ebb91fa28545978a3e97bb07ac52f8a7314e21afc375821b1dfa27140448bdd1d7628f277ec23b14793a0e35b86f70c221cac3968597074e391e09c850c981b105435b8e61048a3c0c6068e9f08f23bf444e88a3168e24ac47e8e83165e391c77b8a109dfb1adc7804e83937e3bdc51d4c0d882a251c77e8e8318193c0e1228f01114624ac77e86bf0dd21bac23e823b04722442780c4150d96116c22f831f0f623a0c77fc6bf0b413a0e00a81eb14c613047418efd91fa285c5978a409df338242da8ef914e13bee58a873a9df316d46268a7c9def0224260842a9d07249c4958d87110e356c74a4c4d882a16d42df8a631dda2a2c4cf896b0982342c45e88bb1b0e302c453842b085212542498089010603ec741480d9cc220346268a79154a105435d8ee91dea287c47e8927151e302c35f8ce50dd211c44e84ef5965e2922774c5b5151d31367308c4d150e27bc53d8a091de6292c35d8ea715221aec5978a21043a07ac20a89b312ea254435f86e91d1e11b44e98a5d002e339465080a5114222942c287fb10860344067820b02da01fc1468ee89de716d45484c4d9cc231344fd841513ea1aec7048b2f13e223f44938c0b13fe339435f8e8f137138262da89fe989b39847048a6f082a313451f4ef19dbe1cfa626c6bb14fa16d435f8b2f1d1e285447e8b1518993bbe10d8d849ddb16d42e18a529dd708ec3794e099cc23822597c6c1165d3ba63d1859d0b421f2c310831f06d60f841e24e0983d6382451e89990d7614245398ebb124e20fc53885b50d7e1bac747821b046e284c4708ee78522082a704c4151c12276c35d89e50b6a1afc3758e8f046e26dc4eb8ee59bc223f2771c9250e753b7e4938ea190663612704c6bb1c123a842da86bf0dd21bac238846d1dbe185c68e8597063610f439a8c27047a36d42ce8ee187ae0ca276fc5c9082a3b7c22d88a31256) (ReplayFast.packedGroup 6 0x3f264dd86b31d6d3eee149829505161c2c1228fbb13c625ec4ac89eb13b613546ab8919122624745cd8b3f1ab61b4463c821b1f713eee7dd8a831f8f08ac7e2c6d11f8708ac7e0c26d1f7f240c7decba71b093eee149829505161c2c12284d51aae244c48e8b3f1ab63edc10d822b045225c44d58a471f73148c1dbc55d0e7615640b583b705e21f1c4048287022205c27dbc4d51f6b355c7d5c9191eeb20cc5814dff8a4e3dd2284c7c71f562aba250c4a10a1237fa483c6b90df213d4397841f120e36f27d9ce570ab13ec6500862314053ebe25f8fad84ce1cba7bdc6f91ef537fe50386f9130237fc4fa4fab8f760c343cf4fa9835a09527d3c6a3046a08547d2c09b1d53148c7b34509894214245428ea9147d3a263608e889eef33141c9842c9d531be44ce8dfe99df2a043118a7e8a1312842848cef13da2a947bb89d11d5229227d1c41108261e7a754c08903d608a47d08aa11f4607f441b87f9105e2cfc41a87af17860a2c1488a1f0d6608dc1148b2f0b4e3e9452d8017186a3aa40d04fa58b7a2a3a7d1c229011207ac0ff88370ff220bc59f826717860a2c1488a1f046e0bc40b58dcd01993e86044822903d62d5463c4e81852a3a027bbc9ed1eee08ac550821d143e29243598fa09eef29247bb8fa31b093dde24389ed1eee2a84359882f167e148c3f14fa3890e27b47bb8aa10d6609a4135894f135e25cc0f58523081a3e8c39f89271816221c22f845b1c8a0c0c77484d3165e1eec50f80a915893e8e1488a1f1f433ba45974f77929e26bc3688903174e3a544b980b9037a0a4c14a8901167e242c6ad8f491eed33be2848cef09413df60418ac2986f3e0430a8c3699df33bc7be4f9f8d7e2a425d4c47917513e464498cc49efb26d437c8dff149533be37c8cef1efa3e444be89eb1bfe39927c8cf7d19de08ac7c98a469efb33bc0f584871efa3e447c986d1120624044858ba7167e356c5928f491d2a07fc0448f971f3206f414a82931eef399c2938f8a9ccf3ddc0b88e66837b07ac3688903174e07fc04480831d2a3d245928901167e24243d7884b0e7a1cfc29485271f1606f40e081c50332095c0cd81010b5e20043dc80189f3b016402e81a09f3706f40e2819a9f171b444818b471f153e6637c89551bfd3e5e37c80571bfd3e5617f88a89f271be44d68dfe9f231be44be8dfe9f1b070412b4f7d99de148c7be4f8b8f8e1f2c55787bb1e6a0c343d18f858826020c56f430d88220c342144f7d9eb607ac39f82950526291c4c58961127a1b44481890b174e356c7a48e951cce3ddc68681709eef202440587c71e6a3dd65d585589eb7249c5cd86d1148d33be7ad8f75043608747bb81eb1eb63df435886f91f0a144c677872a9f0b07ac7ad8f7d19de3e127c4c8bb1a153df6291822904361ac437c873b124e20cc6058f7d0e5e099c100807d1efe0184031897901d6026c7b34f7d8a263dfa7bbc6b1141a1b0478c86ea9eeb3ddc7be8cef1ee93df629182450df23e2c3588f8d1efa249c7c44f8f979e18547c34f7d8df220cc7be4f8d8d621be4122872d0e5613ec1414f8b8d6200bc28982830e5d3e2630886171edf290c6668a4499df1ac47b78cef0c2226a431189a49f0f290c3118a449eef148c7bb4f858d6230de37c8c369f0708ec11b89ba9f031be427d8c389eeb1ac437c8f750e553dfe37c8dfe9efb36141338f7b95da1cba7bbc73b124e20cc7bb8f7984ce36127bbc6b10df21cbc7bac51315d93dce23c8e9e9ee33a7473e855c9edf1be461e4f6d8cde19b40eb8e569ed716fc3754f69882216144434f67881a117a7adc6b112fa1be461e89da9e9307ac135808b03f914262508f490a1229ac55286bb1eb53d960ad82f29eb7148c7ad4f6383fa04541284f61802e067a7afcbe9152d3d6e5508a6b13da08ac3688901167e3d3647e8a1f0e76240c5d381eb1e993d665c7881d035209547a8c06b02013d36310841f136207fc03e8f4d152e1c0c2f985ed06f2164c01a84f708a13d363108ccd153a2a3c2d98ef89d5f005c1a34509848a1be428489b514da107c27a86b90e5e1cac6de8dff0c223d3414145098a123d426dfc1710abd142637c86b90a1236fc11589ad187a291a6dfc6b90df213d4395841f048a3abc7ad85171b7e314c2598031009a2a9c7ac84509eb71ae437c84f50e5609147ad8dff1ebb184430b89a5199a26a27adc6b90df213d4397872b083e26341418dbd025604d425d845107a23d663088e3c9d5f1ae437c84f50e5e099c76f45098d721be427a872f083e09144be89eb1b7a14244938e331cca241e1408c2715de241c25d45098d7213d420f897d1b7a145c4ed8509118a3abc4f34f4989423d24552852314d627b47ac86b51eb61f8a7acc6b5043a3d623f1cee90fc53d6e53586b503d6249c41f8a491dd22cbc50f829104162a3c35f8e8f014a27427acc229143e27442388eb69eaf253c4d7855d0ac20e3c7aac02d116a139a7a4cf49136a3d3c5364f499e923d427a9c1c1172136f637c872f1b7a12da7a8c9950df237fc51d4f4983d63d247a7c6b10df213d4397872b083e36fc308861d006a3d360958135097611447a5c3d11c793d2635886f909ea1cbc1338245005e23fc1418c53195203dc5e18f3b9e7609427a3c5c31e8b16fc4fb8d0b14053d0e29985311e161e7c7a18aae9d87)))) (q (q (q (ReplayFast.packedGroup 6 0xa5414581eb04da1c2c12286c11d6e1bac238846d12ee26fc4e085231e3a2464489891d1066302c59f8d5b076e136c8174f1d8a4624cc4bb8293052a09b46ab8e270e22136478e8ac91ff62ee48154ffb8f8623745648aaf0f7a3fea78ec6031e391f6e6e682290436148c51d8993052240041498295051607ac136870b048a405448c8913123a20cc6058b3f1ab61cec1db84db0402402404787db0fca1f1c05683c108c540d65649021155d40562918a3b052228444c9894120020a4c14a826d1aae389c38884d90bea40cc56487e710163f945578171181640544958d5b1b5f15846d783b3083202b423150159326250439d87bd202940ce3018a6720631acc2df8b2ea05312841228fbb1b9a08ac5348229139e148c52389ab12e2086c1498295051607ac136870b204a20cc6058ff71226247459f8d5b076e12fc26d90289fef08ac8128c0b1066148c149829503d609b46ab8e27097e40c445c8b3f1fee1cea818c2290456273c4d5897114d240a6814846f14b240be815902d8fba402c100502b90162abc0b883e10ac140a6115900f204f01f41004ff784da1c442fa89ab12e2253414982951fed409629189ab12e22534149829504da246449387110e7617d47fbc6210f7a3fda6e6cdcd20053b2611b86b51d91408e4b0895d12c608dc7f8c6c117913736148828b1fe2016c02c898b1326260c11b86c11d1e25dc2918e9d117a1fd46e680d09fe33dd47f850218a4e37fc5d5901f89b239f42b0501b8ba606a27f8c84d1232249c6ab8b03105e20dc60387f91fe2406c00a8011001e03442aa8462a0374074291901aa03b002c0048b2d019d406e39d8621180e09b438885f505260a4414a84870f7a40441d783c10c52405435a901b1432286c50b87030b722ec42f5868f08da0de4202501b85161b04231809b043140663e1901791ba181280aca111476299436082370e064052808c293052a1f0455788032021405631083af0c52298c53385b90b361a3c2f586f107320d342024ff185223fc4800c96112ca257480989569fe3121c581882f1232355c26c826d0e22389c493884d05260a4414a8ff10a463f9439d9001202224cc49e893920271b0474750119aae136413687111c4e0a4c14a81eb15921ef40d68255020201e4002858710c1400624389412001400e1369003200b3a8448c500384da355c25f90051d42400a807ca69083e403635d844ca017023c804c06f00d2117a802c1eb04da26ac4c9841f0d76016402f86d1120624245d3887903fa01f422883090632263c2d78346a00707ac8019005001600245968b25200f20dc3fc80cea00b400c493884d1aae136413687111c4e0a4c14a848703d64014008800f12e21b44481890b174e1fe474a8ff901a21f0c12a855510421cec2e781a8a00b2c0c3d9890d124e213413687111aae136425f8e2705260a543688a69200a1cec3de8a95124e1cec31085f51b894016149829503d609b428b8527155e2b240d685ff04aa2a5407b870318a53ff614982951ff9400e0f585231b76400c4a68b85164936ee00a80111b7625c2801cd5709b209b43888e27090e40025cbc6bb172d4006291884d05260a540f58ff11fca2b2474a81ad105e095460381011fff1064038845e9ffb1b444818ba71d2a2b2455785271fc93fee31486049ff307ac74a81fd0f4e01ac40181009fef371454a4fe5924e22f44058fe5155d3fd65c28f329fe3249c45e88030ffa1f0440485271fcb2eac0b885609f77121c0f584a104da3eec543895112ea26cc4f784d51aae2464489891d1b0e302c4248d5b1f6e0874114840d19a633147e5888705fe022c74682510f4620040808525027e1572746ce8d1fc705440a1855c9d1b33140458cd305fe3f2c20681eb053e06fc12a8e8d02010a7e14f885b1022011c7efc1711b5d3f461878a5c9f7707ac250826d1f763f8c4a2899b1fa2010420685371fe21cfa7e8cfe513c6267424381eb04da3f440db8fdf043a08a450a8a3f138e1b042068ff50e7a249c492888716d6212c388824f0bea174c53f87031b8a17c41e98da700a93fd636086210c562a0453e85b90b393f7e4cd894503d609b47f98fdf0e793fce0f5826d0382093c750884c9fa33f944f184871fa13fc64938925110e2dac4258d570e22093c26e84df0ba606b47f7c7c3104206a27e8c969128a266c7f48a3f043a3f427f6c1eb1232244c41988871092094412785d90352009c7f5c101010608027f4c1eb04da3f9c5ca8fdf924e24944198b6b10963d2474a8d5704a213747ef87fd0f753f9e0f5826d0f821f1c4018fe71aae1c4426e84df0f762cae74a81ad165620ba7f3c1eb1232244c41988491fbe09427f2c9e303d609b4541822b1c82240c4808b6b10962cfc388824f0e7a17d42e786211b8a29fa7f1c4d51aae3f864898b3f17853f66293852909aa355c48c88331b0e121c0f5826d1fb625ec4ac8fd89fb7121c7ed4fdf83d63d240fe8fdd810604027edc4d51aae24644198d8703d609b47db822b12e226ac7eccaaf171e3f2c0808fd7811608027e5c413010610aa7ddc4a105223eec7e58a3f1fa33f4450a4fd59fa228fa5c5c53517153f4e1e0845a9fa31acc7e7cf39165d3f3604482009f9713546ab89191b0e1f44489891d1ab624646058d8703d6148c206845f0ab2116c43080111d25) (ReplayFast.packedGroup 6 0x28f43608eb5046e2cbc4e286ed0b4e365400b880715921efc43390449ce33a746ff855d0f8e046c738505184da4144829c4c50aad414668f8a769f7707ac1368fbb209e250c4b3899714be13546ab891310922cfc127873d0e7e2e540e085291fcd413e262851d1f9f355c5cc873e986313546ab891912262e6c59f86d118621cfa7ddc2911ea23edc5088a3b0d662cbc2da8a629ea33edc52f8a69098a41322abd0051aad01e67dd807913de29b42ab8b85843a08ac1148a2115463ad44e945579f7601e4536841f13de26cc4a88a87090e07ac250826d1f9e3bc45c28aa3160620d441788370f6621e455f88490ff2247c128824f1aae1c440d684d90f4e200c825820b14423ad44e9855708da297400b80d1019e05b47a84eb58d6a3ad2825c14700e204025c2cb85209641366438d56a09709b40f581fd00fa3a5453686bb1de226cc4a884bf09b238cc22887bf109a0c643ef82510da229747fc806b1216051c09f808f0ff2005c0684fcf9f7601e454384a104da401453689ef083e347c551826d1aae389c38884d90bea361441a882f106e1ebc43c8c070ff23f3c2ff860315322a7c824cdc50c6a2a427e7c4bf14da1ad44d9897512a22b243df88671f9e274c2ab846d14ba005c8239045038606ec1468a4b033e28842d38b2ea08b41145578323067e116c17e8312a08f05340a180d0867f0f84191833ea08b05447f9c521155d155e25f86b5089a11245cb807d0612297400b8c350aae0d1c2d38f9f0dd13f3e35a89b312ea11c42248309172e29747598a21051e292c11d86f3051a2abc2d3832307c20cf205ec06b00de095445481bf203501e67dd8487094202f44f18a6100f22e4410e822b045228545418fcf147d2e464cd894512d207ac13690131232244c4198849167e07f4128873d0e7e2e5408a806b1fe6052c5c8501383d609b46ab8711072e238c6098119024609440fe8833109901e65308291142a28fc03c822b04522a0c7e7d013138d01e651f8291142a0a54530807915061ad47e7503b83d609b46ab8711072e201c609811f0246386c5db80d2982713843d388b2900f3a540d88c13034101e6643826d133625140f58d570e2238cc4268079024603165c281fc80f30e5c0f5826d09c222bc45a88b30ffa00b474a81ad0bfe20bc12a8101000a01e44038860817b3eec24381eb094209b405e80c513be25ec49a87db0436148c39f8927124a24ac4198c0b16d6212c6ad8d571c4e1c44128824f097e13640d687bf0f4e1f7c401904113d61ad482289b7043e276c4eb8b2f0d821bb423689dd1ffe040409f856107da40ea822c6b5083e410e2388ffaa08308b47b1503f80d60802062c1eb04da03143ed822b0452148c39f8927124a24ac4198c0b1096356c128824f16d6107c0f5826d1aae389c38884bf09b206b481986b5207b3fec2388e9d126640f2819c94d135640f27b1c20100d6023a668c7b1164a334449c4ef183d609b47b14c19983224e23edc26d0a463bc2062c1eb04da25044c980c50fb608741148a111476148c5e18927124a20cc6058b6b1096355c713871104a21364819903d8f4e1f847ff808f04011f6e0f5826d0fb6284481e8f639c4e2464489883310923d8a81ec9931282121c0f5826d0a461cfc4938925106620fc5b5884b0416355c128814709b23fe23edc6c112ca264c4a0848703d609b43ed90391d5a1cfc49389250fea20cc5b5884b1476355c128823709b21acc7fc86eb028e04fc06885c3002e293281cce271556386a756c5270a5207ac1368b2b1232244c4198849167e07f4128824f0e7a01fc7a94b2b8a4e14a40f5826d1aae1c4426c88e315921f0c55788dd16561cf449389251066212c7fc8250965718bc315860491c707ac59547db932625040f5826d0a462f0c49389251066302c5b58e9503fa355c713900909b23ab404740c5932625042438a6904561b440f5826d120624045b58ba710962cfc6ab8e2704a21cfc26c85291ff102f67dd848709420a5414882930fb6277c4eb89db207227ac35a86c1046e2cbc3768e8f08da26dc4ee8523017a031426d8e2702de031e48e8d5b0ab903164ac897b018a011c47187c110062abc291893503d609b481f8919122624744198849167e356c39d8ed1159208040f580c700fe158408083ed04aa06943184ed189b23b42062c5230b4e0c8c1f0903d0e76249c43b8c0b068a031423140bd8a4625644bd81eb04da02f455790411c3620cc6dc504184da401481fc93512f609b46ab871109b240fc56440bd8a46169c19183e1207a1cec493883310ee302c0fe8345017a118a81fc603207540f6314903b93d216e44f250399a3e086c11682910a46276c4ac897b05260a54145870b048a40dc48c8913123a302c5cd8b3f1ab61b3439d83b709b2136c03ac075066b2eb41e0817108c6116c40484190fca02b203ac29305220a543e087a9101e223c0b885610cd20fc419a846308b601d474050378a4625644bd81eb04da389c38890370e76249c49588331816356c8168daf8fce202c55781711b5d40de2fa8959126a25ec31087bd1b8a279a817c7e71fca2abc605902987823736231845b00ea02b268fc26d1a3d1f6e7dd84a11b9a40a43ed82910452086c75b891713763a3c35f8a16a02b12fc7fdd02708993c7641982009d6f1ad414890010526)) (q (ReplayFast.packedGroup 6 0x3b9a704c9f520a623f470489f09a1f01e42508a09018627e44ea8a051a1e249c4928b9b16d63d1c25f8ec313723e9e11786d09d87281420f89d50d9a16bc7614f47940a27543878e118bea2f5c3664d0f80f228142508a0912fe256c49b89fd13aa343c11786d1120624044858b9b16d6301c6ad852311fa1cfc39d8db913e20a5414986211daa13647a38e11155d3d1e504873b0e7e0a2c1e089ff08c63bc604d88b69dab1cfc14982950e261c3c2ac8dff04de0e445654d0f940a030c4fc841f12fe256c4fe89d50e1609144dc8d0f123224745cd8d5b0a4623f439f89f105160a5414989f5046a1b341db85af097e3b0e4fb8eb788de2e5a687c97f12b624dc4fe8d0f09b2136c29188fd0e7e1cec14a82930c4240bc708cac91ba309bc38885f50bfe3ada687ca05018627e44bf895b126e27f44ea87130e1e09bc13885f50a461cfc14a829317ae2b066878ac097af169c2d789f704631aec5eb40c392fe24dc4fe89d5048a135406189fb0a3a103c1188a051106249c492892b16d6229c6ad88c90e26125424981b3071609c4125802d110e221418285d106e20ec42ac488393f627f428e88fd13e238244fa4231881e147426a897f12b624dc6e88231124e24944958b6b114e356c3898495092609c407e80fb0496220c4434dd1881e147426a822f0da22b7c481808716d63b0c13787128463147439f89f505260a5447e89f112fe256c4dc8e6f046a22ec5b58dd0818727f44ea80c31f4e2814118822313e238444958d5b20a63d1a708cfa7140a2754061823113fa384448e8d5b09aa088c4f88fbb13e938464fe8fa7140a3b547dc42319f4e030c4fe84d512fe24dc11889f11c22249c492892b1b0e302c5b58d5b0e261c3c13782710a461034669845f0aba0e540558e7c9c23030c4fe8fa704622f2c4f84231940a13544bf8937040a3bc45e1892516d61c4c387826f04e227d41188e1115922112778c4d50e160914145829505263b54489891d167e356c7784fa78186086c4fe84d512fe24dc4ea8e651cc608bc7d38fb9124e24944958d8718162dac6ad87130e1e09bc1388523081a41127dccbc313f93e9e26a897f12b61c2c122828b052a0a4c6e88913123a2cfc6ad8fb89ba30a4c14a828b137213544bf895b126e1c4c387826704de09c42fa82f102fe374445e8927158137464c08c0b17363e9c36685a70b5e37444fb40c393fa030c5028fcf1fc24142704c6b31c122cba828c9fd018628147e784d512fe256c49b87130e1e09bc138905120a61cfc493892b1b0e20fc6ad855d0ab20e443dd8f4713e207bc10580bb1e4210aa7a3c4d51e8e27d282ac98100a9414e29189fca0a31354389827104de1c3c7e7897f126e148c2068bc3124e24ac6c38c0b1ab64116669845f0aba0e543d3880f1fab05040b84fcf89aa0a444f889f51daa24746ad8fbb8a463d1e3598f47165d3bc64fa823712fe256c7dc4ed593ea0a444f8823705260a5414584d512fe256c49b87130e1e099c13782710bea0bc40b58e1115922abc293855d11722cfc39d86210c5a3ade6e28a009c2318048188a02818727f426a86d1120624044858b4716d62cfc6ad87130e1e37fc137827101862f0a5c2c5b30b392b066ff87c7206a20241c88f08818713544bf895b126e0a541498aaf15920e547d1842880f3128403c80c313de2b045368b8504da39342ab4b2b81761572560ce4d1aae24746ad891310be246453d897512a22a1c0f58fb7081e08a44438e610926125407c80fd01f6220e1828ac10ab9030e03c824509421c2c595888313c625ec4ac89e1098a14748278d5705160a5414882931232244c48e89d713b6361c6058b3f1ab638444ef8eb713d63ad44db855d018639a275bc9db13c6278428e895912f6086c11683b69c23147410d840f18be0eda441cb2b00f2128410e822b0452220c75b8a6f142a2a0c4e38eb51cc2298439f84cb1c213aee5b58d569d6f413c53b8ed51cc236547e74e119732355a441cb2b045208ac10e80790942220c5378a151506271c75a8e6114c2132c6ab8913167e1acc75d4883965608a410e821b00f2128444184230a4638448008ed5098a355c48e8d5b12262cfc2118293052a0a2c38582451d3a3adc1db89169dab284c75a89c49c232cac11584a100f2148c149829503d629dc72e894d12e226ac6ab89191226217c59f873b082a221c2498495077a0c1476a488385260a5414582450e1636546ab89191226247442f8b3f1ab6384428e873b1106264c4b283b71475220e28e8d87052a07ac2078887092612541de85d7060a03e4214855d0ab20e344414e1192ce265c51e8e61076d365626a8e10870b0a4c14a81eb14d229dc72e89711356103c28e8d571232244c48e888710be2cfc6ad8493092a1cec1de85d7060a03e43d487c1110a203c1b88171070a157a595c079094209b459589e320a62782595c07903d612841368b2b14de3654581882f0f66212459f891f04a21cfc2458d569b2b0a4450a8fd514de09145418d950d762c0c3d9891f121a232436785f50b4e16bc5eb8a509b2b29842658d5712322e6c7204b2b80f212846ca8ef1209e250c4b38997160620bc3d98b3f123e2cac39f4d959f76108c122829505220a4c82886cb0d6a2c0c41a882f0f6621e4603891f1192355c7138397098a250c4b389971426) (ReplayFast.packedGroup 6 0x14c4299836902a63b3c73389030992122c4258ac920a22abc7c6873c9ccf103c4f1822b133625144b481eb1d9e3e144818ba7114e3d0c53f86f70c2236142f885ed06ca188424c82490e7912864f1822b14c2266c4b484870df20da40a98ecf0942240c48484bf174e212c4768e670e7a2e547988267147e1e0c540862320b629fa798c1eb03fa0944127808302963d4a733c9e3133625144b48a3f0f062a042d58535110741447e7838f159112864f1822b14c2266c4a2896906d2054c7678f85120628fc3c18a8111061cf45ca862b0a6e1282441c99b128a25a429a850985260a54250cb470a1106f60f58079094206f439f873b052a0a4c44189ed12f625644f089eb13be276c20784c10f0627a4666862920a22204733822d16b5220e39f8293052a1cec44182291e6229ac4a0899312ca29a452f8a3b18f21e0c0a989031216299c5d38d5b0c5231a48288ac91cae130c2ac4f318e7e3ca47d08a7691071cfc39d888314d625044c9896514d2297c51d822b0f06299c2d586290d9e4144481890b174e356c7998fe1098e3cc27f0c96513262504781c73f05260a5439d86290f82203c0f58f251ce209ac0fe48838e7e220c26084d709a6250c4b3899714ee08ac7678b9b1ff9220e39f8293052a1cec0f58883154229dc4b889ab148e1e0c54d8ccd0c524144737c8811ccf103c73788bd1176361c44388a70852124c17f838706e1220e767888318cb242c6ad8e9c837b147429485271286259c4cb89e114f2297c53b8fa102a63b3c1b481bd12160a4c8288d5b0f8228f479a880f0f0605c453a8e570ac512860f580790942148c39f873b052a0a4c73389ed12f624d44ac89eb13be276c26b878313d218a45578f3518ca08b463c8ae71d29319639d89e511fa275c363897b0e7e0a4c14a89590c521f04407862102e2103478186cd0b4e19a42cd8561063e3192781c73f052a240c480890b1152301c7f04e678e7e0a4c14a873b097e399c114905914d626544a0899312ca29a451d86f918f2054c3c1890314ce3c0c5d3862918d22abc564838320bb309c82dc6b70c221cca82cc73b1f422a8452387831536333454a86211e11399e39f8293052a1cec0f58e6714d625044c9896514d228ec115878314ce16ac31486cf0f82240c485880f174e356c7998f2520af09ac70c4f2582e2395c2b04e678e76188426b8e671542291c3c18a9b199a3c927fac73f052a20bc41b8c0710c23f866ad845b0ac20c0c1f68b109ccf1cfc14982950456054c767890312162e9c6ad8b271d3a36ec7334fcf8e72414433683971591382640e81a8894301e412284a10a4623f472589d71422260c7048882894307ac03c84a10a461cfc14a82931c1227b44bd893512b227ac4ef89db045a31e404487831206242c4f48ba71ab63d240fe855904d2395a704c73f05260a541148e0914d625044c9896514d228ec63c81530f06240c4858a67174e356c6348fb29c1308a439f873b03d602247088fa1154225344b88a470f062a6c3148e0920a13eee0448b549e8b04040d4825698d307ac1358c689e4b2a54784c6111b89384602f805b00b2158c06987f5117938267d18f249a1f07ac5a944a1840a01e425089ed12f625f44ac89df0a461cfc39d8295052618844ed878313d233343148d0f13cd2b064f4878313b5128603c85230e7e1cec14a82930c4212845358995132625945348a3b04561e0c5338f030b5618a436787c71736202456044a19c1226ac2508e9c9c131cec310873f05260a541028883154226b44b88a470f062a6c6668629152a343e3e388091582361c6058fcb1d023d9a560c8bd0aba05c408886151b89220e39f8293052a08ac0a983691d9e240c4858ba71ab62c9c733855d0ab225cc4b081710f06202c4b783eb159112865da8ece876f09ac7eb409d8f8e02720dec22b03790da611586d115ce3d220a9c22b1fe9030e3c18a46813b2024784409193a226fc3c189cc80f3128403c8a0913aa27f406189f9012227ec262809d1106249c492892b107e356c7a2409d818627e44ea8245140a0274493892517362dac70888c8813b28144fe89fb0a3a1314385824511fa1cfc4f882950526027448c891d1736356c7d389f50e7e0a2c4bf895b13fa26e411a83b6813b27f44fd851d0e7e0a4c14a8a05098a25fc4ad8937048a232438985f5036609c45eb809d045e1b3c5da8ed4813b28144bf895b126e2b044fe409180f2128450480c313f225fc4ad893713fa27542438d0f1c12249c4928929125624b43fa883f10ee302c5b5884b11ae23b46ad8f4509b2136c291809113e207bc14880cb15921eec3fe881b1f76088c1058e5f01420274825818b04a2095c5628aaf0e1a06a42c2862d06d21772065c26f0e2206b4127409193f21ad44bf895b126e1b0475a89b91f9e1bac37685a708da27dc00b90451fc22b243df87df20a2415c55780a302da054c0658fff0121415e2d385bf14060fb4829c62b1d8d414614a8293155d3f8613787110c063f82822c3e106460d127e7c23713e93d165b5871304ce27d42918fbb0aba05ac7e78f4513e207bc1118ae09e8b1ad43608b2f046e1bb42368f449fc316fc5014fcf85160a44178823713e13eee4fa89b91d1e3ee635f89fe9e8f15742ac8171072239ea704c079141238246874ee797560f041a24ec383de))) (q (q (ReplayFast.packedGroup 6 0x27b47678aa08413107c24384230122249c41f81eb00f213d463289eb129a25c44d5906d139e291c3c18a9b20ce2874148821d0416082475b818b14b216b44938833043a3a544958d5b125223b4055879d20e23c943148b26a0cf01e40488c6520ce2a3283ac3ed1a16047c2b050719eda3d1c837c3971ea91e764958d5b124e20cc0f5826b09421e740fe506d80f2024463289eb0452249c41f81eb151a419c50e906b85222b82833c41f0d721be41f34c6589ea107c4938b9b037a319275fce630da1319663c89b70d9a276c3c189e90b523adc4ee41bd924e03065cd8ece812301e40de8091150a2a0c0608c651d7e3982783c7b30b5e24343674ebf883e145c54286f909ea12dc07b89e30456266c4a2896903d614dc29a81531d9e240c480884b157e3c1c50a8291156638841058257155e02a422a881d0f3e3afc4544f0794fa107c28b8a850df213d425b80f7138e08ac0f5824502a63b3c4818909174e212c4768fcf08de2944783873d04a2099c19a8ab514fe185c3118a809e0f16bc5d38535150a08ac4cd894512d207ac39c9051147e1e0c540833514fe417c7838ac8a0bf0fa42fc866c98cb145c6328e60a0bb2a043c18a3e98cb02e435c841f0df213d425b8fe118ca1132060ca8313c608ac4cd896903d601e447e873f0e76285451f8783150216ac66686290d9e29fc8288a7d1206240460380c1066a29bc20a8ff51151416607c8494a05312541c4849a9feb0a5414987cb0fd241447a98dcc818329f40f5833514de25144b484151e06117a048c1bd048a148c39f828b01222a847258a47151a1b1c06089cf1eaf08d41094f4d83d62e9c4538201011e001407e837109352f8e39f829505261cec31487c1101e05c420a905111021f7466688fd03d62f8c7fa802b04d20804047800501fa40241b8889d1dcf229c24d4ec18dee044430a85ec97c7105414a82930f82203c8288f25159222f445d84c31816229c24a845f01fa3a02060c2451c9601e4523878315362a346668a9513d6108c19a8a7704522a6c4d5894d0e7e0a540f584151e9a3b9c0ec8e951d8220d44178ff50f5e301c22d845f06062c440608be29e9b07ac0b78ff518d13b9e20a80b90e7e25c44d5873b153618a4828894d05260a5472b8ac90986396445e88bb10ee302c44388a708b6124c1818b11070e16b475740918a4606f4211809112e626bc4a789ed1e9a3b9c11589af12e61cfc14982950e7623f43688153120624044858ba7180e356c8338f5702e220243f290290f8d3d3604889ed0a4606f42118f4d20de29e27a6c6bb13da08ac7a68c788123148c39d862100f202444ed878313d233345a489e69b77058425d43e78d8e1aba19ac6c70dee1ae46004091837a148c03c809107ce36ec19a4dbf9cae36fa7fecae308990cd603c81bd0a4602441f383349dcf08ac39f8293052a3b3c481890b17362e9c6ad90671ffa130c2ae8dff19212c9e3e0880e866b1cfc82f822b05260a5447e8ecf120624044858b9b174e301c6ad8b2720ce3a747fe83350f82203c5a9c1710ac20e3c2ae4335866a1cea1f3cb5320be0f9c2a34bad8b5e005c77343e798f2242c6ad8901180e240c5d3822b0e7e1cec0f583e707822eb423180bb03fd0f9e27a841f18f2242c6ad8e9d0456240c5d38c69164e242443c815301721ae48288ac920ba416424185af07ce11241848eaea0bb13d420f822b18f2240c5d386b903d60c6475ecae308a12d4e1158c7912062e9c6348b271216356c48488790f5e054c39d873f0cc216ac66686290f2e2d4c75e906a96a72d4c75ec00f002606725a9cba718d207ac5a9807d1d793c0e04f879f082e22a4181845a9d7b3a748288ac90706107c35c84f50df2417422840918456148c0de842303d601e4048906d1b7641c43688415120622a45d388a71d7936ee1158dbb0b561b3c481890b174e356c5938f331d3a3c0a836c07920da41c4211906ea0e71bdc5755071947a1e0c53a506f98f2240c4538ba703d6105475e88a8a0db08ac63c8903174e31a4593890b1ab6054c39d873f0cc2333431487971b7641ae74e8293052a395c8288559159212fc2618383133229cc61390698dee416a048c22b03d6091420f86f909ea314c0488c7912062e9c8348fcea0bb0c2474e8293052a395c75783191322417452a50698d7202e47f2cfe118cb114418c8482812308ac0488c650da102461158dbb012216ac367890312162e9c6ad8b271e663c0e39d86290e7e0a4c14a8f02812308ac39f8293052a1cec0f58245012236ec3688153120624244858b9b174e21e46ad8b271f9e11bc82c85af20ce3ff47f2906507ce20242ac87c707260f0419e50678e7e0a4c14a81eb04d6128473881fca0cb2b240b883e70ac13c0e78187c10942203c792506383d609a40ec8e95106a20bc47688491f5219ba830c5af1c9d417e4b7878312c13a9600a800f1d4a258a82cca390f06295a82bc4511fc304a404a4fcf8d72107c37c84f50892113462984b300fa04a4086839b03fa0144024826706fe185455a4fa192063e3603e8b52894307ac82b41bd80f206f44b48a851336278c5418a610456128439f873b147e1e0c54085ab199a1b3c31489031202414460381eb081a116c4548f538606161a7a1c0891ccf2d5476744a194c2278c4cd894512d207ac03c84a114de) (ReplayFast.packedGroup 6 0x3ba4377433589ce107c03a86b503d601e43bf877b0df213d419a873d124e24a4495883311da356c522879d137e11c4226844900fa3d7c506821d03fd3d7e23886b50d8208e4377820104ce162c55a479d883e13d47af898b127a121c35a842303d608a46348e950f3a11b451c87a18a460fb4685906f0cd91e7611484f5083e3ff219ac4f50df201e403a877b0efe107c35a81eb0f3a0cd45e18927106626344df8a0d08e20874226807d012607f47c7826715691e7631084f500f201d43bd877f083e02e45228f5f066a08f452086bf119a28e400b83ed1786249c43b8be506890cd619a8a4489cf01d403c828b052a0a44149879d124e24a4495883311da356c3d0821b045240b45248a1f0f121b0454e8fdf09ce148c10d81eb1fee09ac100812302363f6c2af4ff7843640cc11489d108e2253c4d789730d6a07ac7fb902ea06707643398fdb87da3f6a817c22913a211c4524894f135e25cc10d8e570ce6157c0e9816b05da099c1008bc900fa400e47980f49fef107c2438423097e400c226807d1f85139e1488a1f0d82253c4d78973090e108c39c86291fee41445478027005622c446684e71a16296a816c229052a107c35a81eb0efe1dec37c84f5127a245c4c58961137e29147af8471089a01f419a8fc30402099c1358ab50bea3db27e1c1eb04d208023d0c07900ea1e7449488ed124e21dc419829105163f0c3d08a48a04b3a540f58b250942400e8378f6c9fef0a4450f86c1135e25cc14982950c5241443e38a8f1012233452d907520c93f7e54e85ad1fb72f2452d4fc385260a5420f86b503d61dfc3bd84f5122e29147e189bf08e23ff27e1c41f09ea3d7c4b0898b0df23a540f58b250d6a31a472b83351eda17d455a826703fa01f4226845108da0c247578a389ebf16b451c8dbb88da2e5a19ac62306691e7614882450a461e723d0c77f0122287c36082128f3b1e7452489110ef62914666833594860cd4520479d883e1ad43c4877f153a287c66686c11ebd0e166dd84b2812308dc3bf8a1e80eb024403a89eb15061e7411487a114d23f0c53b8385209d3f0e54184d51aae24746ad8913167e212448c883304da07ac7e1873f0e7a09441278b950a5207047ed4fc392e22a0c0f5829505263ede2918fb68f4301d44f580910f3a08a4541826d0a461e8472e8d571232244c48e8833167e3f0a7ecc60b0b2d1e8603a89eb01221e7454182290a46108c13681eb0f42249c492883318162dac4258d571c4e13647ec80cb206609427ecc075012227ac3ce87a1124a2dac54184231fed1e8603a89eb01221e7454182290a4609b43d08d57123224744198fc39ab61cfc149829512e23f7a618c41f172d1e8603a809113d61e7410e82291506136c291873f05260a5439d8423135625c413681eb204a40bc4198c0b20591e7654189eb04da07ac3ce87a114d230c426a8d571226212459f8251049e1cf47ec873e8f3b2a0c4f5879d1cba3ed27a8c79f20a101d6048807513c608ac7e18e4080eb02441368f51045608b44ac807513be13546ab8919122624744198b3f1ab6148c8014fd983823f6203acf51045a08ac4ac809104da148c03a89e1098a355c48c8913123a20cc59f904c80eb108c115893512f60884116826d03d601d4493892510662dac4258d571c4e136481b80cb04a21efc3ef9040a06f108c14a8293206d01d61158523045a2564110826d00ea355c48c891d106641366ad90038e7e0a4c14a8fdf83d63ede738820080eb1cfc14982950e76108c4ac897b09b2136c81b8919123a302c5cd8d5b00ea1b327adcf75124d3d4668f80909d6f135482647a19ea23edc801479d8846400c3ed40c3898a3ed2048c0790122249c5cd80c3150a278c541822b0d9e16ac82e40c3812201e4061879d13d62a8475b821b0452291c3c18523153629a44938d870f422c9e26b808b19891e864e78a69135625c44a6892b1ab624944938c0b106607ac206845b1ece22a4181809b1eb62c9c7ea82690f4208027eacf351cb13d6e19683ed11e611ec5dd85609d6f01e404880c30f3a2a842918a691eb61e0c54d81eb158229a449388331e923a544d5894d1256356c6058eb714b2342c1f68f350ac2202c0b88ecd82823d9a75bc92710663d2474a89ab12e2253473dc1eb065a249c6058925081a116c72288a91e6a0c0c593c80b10da39ec1924ac1924e20cc686479d924e2e6c6058ecf13be1b342d386d11cc62794291840d08b6082618f8db48187148c048820915822a84546807901862c9c4f58a9b0f3a29da755c4c720b11e7649281eb082a22a44d5894d124e302c22f845b01360c0c3ce821b043a287436382168f3b249c605841508b6117c4958d5b10663a543ce8e5909862b24405886d1cf60c941f68fd50ac139ee4958d5b124e302c0218fde9cb315742ac814102e20fac73d4b2780f2291c3c189eb14ee108c5934c65884624ac6ad892710ee005c1f68ef50f7e219c7144b279536249c41982291d2a31a44d58971129a24ac6ad8c0b124a07ac20a845f1152116c04f8303164e01147554b27817226ac4b8894d1256356c72c84c315852b06048892717362b0476789ec958302444938b9b18f22c9c03c8c6515821b344be86b90b4e16a44ee846f0632165c391861d1d9a00d2632c1bd01212c9e76789b6841302444938b9b0412)) (q (ReplayFast.packedGroup 6 0xc7c6e64f358d6a1bbc20f85b517d22a22332c73b0c521cfc149829504da22f448c8e270e221994794ce9d1922158273dc46d119a39ec50b4ecd8d6a23f450d86c1139a11c40cac1950ddd0cfe04882291eb6121c03a80790f12024439d88fd0e7e0cfc50d895d1d990cfe360823717920cfc00a801112de258c23185ad114221e4752433f8e7e1cec19f8ecd8c521b8e3718e6f90662f8e1148b028dc70a4c14a81eb045240e413688bd12323a746ab87110f8e2c0c26c8603106e1eec3fc901c867f08a439f873b1792295c00b81951eea269c4a586b504da213448c8b030e2220d441785f510f20756808859706120cfa0cac5b51515024603a8079012227b43bf89da812301d403c8091032a29ac5248789153a1b8c291892b1ab624a447689251096249c605894f135e25cc5f189d103aa39bc52d83ed0b5a342c78f86730ac2135c0eb81d915923b348154e6f9cde2a3a73dc6c1178f1acc5e34e6f84761afc35988ca83ab253c4d7897303d61884314862b0c462a3c0ea8e6f14b60fb46858f1f0ac2135c648813f04a2095c1348fee9cdf1afc6dfc5bd1a1f166c18f8c65881a116a0eaca8f0c5618a431089af12e60a5414887c7143e20240ea8bbb14b52f8e493887590663192371c5230f122a744a789af12e607ac39f88fd0e76333414a8293143e18843148aaf0f822a3c40781d514b62f8c2068bbb117a302c4438f5308b507563608334832b1dfc3bd8195148a07ac51d8a3d127a262c4b0851d081e13043718927124a221c4538eab092612541b280fd01f607547918a428dc7130428e8961131607ac39f873b199a0a541498f290c5239bc557419590ea1b8c5228a3b0a460652213c21d041506564df892b1ab624a44768927181621dc41989250df21ac40f58fdf1a1e086c10e8a0d0d8239ec6df8a3907da16b468586730cda12fc0ca85f50e660d1c13384269b7f086c6df4e7b8d8226fc4b0898b0c5218ac52088cb14720fb4685856109ae3b3464848cb88f2232a687c961131624f44958d5b125223b4492884b124e302c41986b103d63a547a48d0f1cf628e41f685ad1a161584339866d097e3cd40eb85f520561ccc09f826704a139ee49388331e923a544b0898b127a39ea687c961131624f4314862b1a1e3ff451c83ed205f3b342b04ffd94821afc2de8b5c9fbf26fc0f5829505220a4c48b86c104723ff47ef83ed1b7e28e27efc9bf12c2262c49e8dbf147216b4685867309ae07647ef4ffd92c2262c31487c10f521fac4078871081a37345dd88a91fe30c0c1924fdf9e6a40aa6dfc479178d343e55787c11e6a203c6df46e3948a148c0f588fd0e7e1cec666829505261b8c3148a3b1316258451c87c70f9620243f4840d177622f460588871b9a0c0c4024bbb87da158483a817090eb07ac1148a4510ea249c4198d0d147521d65dd887517853196044822916c921d651d893d1316258451c83ed0b5a2f8c293873920a23f7c2d683ed011208a445e88eb0ce6076479a856302de343c564887518c92f8e2d683ed002e08a439d862920a22f8c7efc83310ee40b4632c30f1d5d2f8e2d683ed117a23ac6858f3503b2201c33a4bbb97861b8e48b85230d821cec3108a41066b16f42ce4091866a1b8c52483350dc629e428e807500f21e2454e809113a211c411d8be3124e24ac6058d5b18ca23cc52d83ed082a117c2b0809b1775319603a83350dc601e453c809113a208ec54788cd8d7e23325f1c075066a1b8c03c8a790122274411d8789153a14744a789af12e6108c47e8a1f0d822a3c466841514b62f8c755907510be22e2048c789153a14744a789af04523f7c493883318d23a540488c6514b5024641f822903d641ac50f80911fe13f7e3c48a9d0a3a253c4d78973084623f439f873b143e024414a82930c4218a43608fdf0f5241445478869119a296c00b83ed1ffa40b441a88791c5140b61148c691d2a2b227fec0171dea22f443b8ec1868a0c7c76c46e380ea01e43718ec108461dfc3bd8927106629144958d5b107e07ac51e893d131626fc28e84711ffa245c506821d04163a54520902d11e628e41f6809b03d607fc6c2807d00d209ac076808f02d61f842af84c30f4d40b635f851d124e302c2de8415161d3ff6238877f0d6a1b0411c8fdb9e321bba760c07900ea1dfc3bd8a450dc6108c51e893d131a262c4b0851d0e7633343108a431d822f8a371c07900ea1dec3bf80b90dc6263400e8a3d0a3a29144c58229124e20cc74a8c6903d62c9444b8a3918cb16b463248978d6a11b42e188969d0705b4565489786321e861b1859706be0e943cec3c908111b8e3bf879d0dc6245a3cec73f0a3a28f2371c6c10ef61dfc2118295052628f449e898b12c2291428e873b0c4218a48288a4110ca139c4668a39002e16b437183ed106a20dc43c8d5b1d051b8e2d680171482188428e8961131624f41148c691d2a2b2472b8ef5117a21dc1a2831f1e32166a273c6c10dc6167219ac0750d6a01e427383351786249c494892b106620fc4768d5b14921e243d089d108e208ec54786bf0f391e8620f848703d608a46348e951fb61e845708a1e8f432a744a789af08461b0411b8fdf112e11b43d08a5a912f3ff425f8bc9112e296a7fec2290d6a3ff27fbc3ed1d5d3f6e54e8623152e2a3c7c7c7031ebf107c35a8af88f3b) (q (ReplayFast.packedGroup 6 0x3ab66ab871109ba137c30185351d8936fe0018a6100ea0a44149829500f2009c542826d13c6266c4a2896903d60f7c6df891912262cfc39d86210c521f2c53e87e9181629847088e6f9ea63b626dfc1eb04da278c5308969128a266c1ef8e11138e0a4450a86c1052a355c38884dd09be180c3df8ec50fd218a439d892718163d6c52883231b990f7e136882f0f662cfc48f873b1aae1c4431484dd09be180c762409180f201d400180270f2a0a4450a82370d822a0454289e30d6a02441ef8d571232246c41988ed1b7e1ce41488a150d82266c4a2896903d608a470d8e95179229442d685351d8a0fa4300866c87bf139c35a8291142a1b0413681eb097e0f7c4e38471089a398403e8e6f0e2239c678e89189cdf17dc6718a7e87bf1ce41488a150d82266c4a2896904522f2452885ad07be14c424584d1099e41448318ac887bf005c2d682290e72108c4cd894512d207ac81d8919123620cc4768e1b1d2a304c44183df072e19b2048c0750d6a01e400180270f2a0a4450a82370d822a144f18091124e20cc5f18dbf938e11c43edcf390ddd02461488a150d821cec53e86211e721672013c77f147d000e03a80790122000c01389df09aa355c48c8913123a302c59f8d5b17860a444eb89db0d821e244f485230e76342c31089dd1b7e2792013c003012201d403c80270fb627a43c489da8fb7413c3ed8bc292a72dac41e47db926a25ec13681eb124e24944198b6b1096355c713871104a2093c06584d90bee1e9c3e1880310421f6c81f81008fb701040d44027800601d403c89db0f12024429189e913b60a444eb82370d821ad413680271aae24746ad8d0b13ba23344f2402793d213144f0841f0fb624945b587110bee009a3edc41f13d23334013cbe913cd000e048807500f2000c01387db0a46254a0e0c1eb1226212412781c1123220cc19f80470f822abc41088031f463fb24a9c26d03d61cfc4938925125620cc5b5884b1ab60cfc6ab8e2704a2032c73784d909aa1efc3ef8f628fb709b40f589530e7e1f6c26a8e111556355a3edc2290fb607ac81c904f12822594756402784da07ac14a8293004e28ec4b084d51aae2464489891d10662cfc6ad8fb71c2308a462c40278f12148c0134daf85fe10a26bdcaab03f91f6e4c984d501123842013c2910fb63e0c6bd891d1ab60a447928d7b123a356c7378913167e1cec48c8c0b10660a4c14a8daf004e3f0c73884d514ce18a482887dd201536be6bd891d1ab639bc4898b3f0e7607ac136891910660cfc6d78fef1fae3fea797cd8710ca3e8c4438f2f085d3fee0f5826d10660cfc1498295204232442ae4fef8522284453389c30d82342c5268f5b88f22f1a6d7c4db1b5d3c964b2895712de257426a8d0b0d821acc4b588cb12c539be4c984d51fdd36be26c84d51d8a18a45334d7b85260a541368d571c4e1c4426c84d51282264c4b28a670c063b143d38629101e1cec4958d5b1e491f6e1148fab03d608a481c826d1aae1c4426c84d51282264c4b28a670c06030e76286291eb61cea001c0910e1601d403c80030f2a148c06144e7883e39820eac4bf1f69030e35a826d03d6030c0ea904f0e7e249c492883316d626fc51e8d5708e2107c80a41d58d6a245c4df86c108e208e46bd40c384521f6c11481d5018628f20eac229090e139c0ea873b12a739bc49341d5922e1b0411486b504da3c64377846d147240140ea46e3882e116a0eac01712c2262c49e826d0e2217d45f18835105e21e442481d489cf2c0c4178b750c42245c2738a408007148c001442783b2180c337433f801608020cac5ad0cd9000e048826d00ea07ac03c824500060cfc0ca86e312a6249c492892b107e2dac4258d5b1aae389c46484d9098a180c4a18997138a1eec3fe8daf04a2412c7fd842714253fee23884c50d6a1b043778f358b6a29c26d7c4d9098a265c4a18ac91016259c14a82931e49254e048800312a600540088967098a355c20a8919181611924a9c1950e7618a439f8293052a23f403a8091000601e419f86e304da254c48c891d1066356c6d78fef0aba3cd46484fef80be016c2af4e7b8e7e0a5447e8b111d0211926d7c953123a356c1498295098a265c73d87c1149e203c5dd4953848a355c71388c909b213143018943132e3b12371cf8304760a4482789c4832b01e403a809100060cfc3c486b5139a29d4238823b209e0a4450d86c103290cfe3c4826d04520cfc76f873f11fa1cec31486e312ce408c2628d0b1a4e355a332cd571a4e15621a0c4c51aad0cfe11480c314e9000e03a80790f12108c048826d083e0cfc3328927124a24ac419887718162dac4258d5b1aae389c38884bf09b23fbc3018daf002a24bc4a98003001e255c3df8471172e219c4b1831307da16b41a04daf84da1c443018d5709b212fc713841f0d6a108c0f58daf207a09426d7c26d0e22180c6ab84bf09b2389c1498291052a107c35a826d03d636bc7fd4e5780be395a6d7c4711d3a36bc4998ac89fdf1ad40f59043139919963c486b511fa3e0c33280150022003c4ab896f12ba11c436086ef12d6169c465896307da0d147efc463180e21ca332c8fd1d9a199279ac1eb02360802766c6bf0d82285a332c8fd1f061e24766873f199a1cec31486651816188414982951e6a11c4370897713921f043f5859b1ea7) (ReplayFast.packedGroup 6 0x219c46e83110c0e32b25ddc3eb072a19b23e9caa513de1adc1b48153045626cc4ba895103d637a43e98a9903fe020c5dd8e731d5b2184214858506121e8c54885970f7e16dc7e84e73881e29ec37c8f790e651f4e11587d29bd32a7c4d9897512a207ac3088a9903fe02240418bbb081a21842c2879f0f46202c3df83eb1b8f158c0a28170889f009c03c829f089d2eee26984250f7e21845b2c5850f4512361158b64889f2a7c54389ef154629b4767890112062d1c5d3890b1ab6113c603836902a608ac4d9897512a207ac7b38e591faa12fc269880b0f7e123454c8ddb20d112364338c071ece10340f588610b0a1e8c04180a7085a2eec188444f845607ac6864075804e2a9403c8075053f1e0c525418f86421b8a03ac027154a01d40c78027154627bc54f80790f2e2a1c14f89d3089e39820c7c075004e2a8c03c8797154a063c013848d136a2dea246c027150e27bc54f89d3089e08ac2d586cf12062e9c799890b1ab6242447688a71202009c53d89ef150e301c54f89b312a207ac20a8eab10c2117c22d8e5909861efc24687d39ef241a2246c30312ea254454c8ecb0f462a4476980a90d8e2882227c22b0b561b3c4808abf121221e44768903174e26d40f5844f09ea107c35c8267184e07f418d807d08a1113e27a86f9083e16ac35c89b5156a17d430e803501261f14228846f0612162c52e83ed067a0d1c33a831f03222a4472f8db51441063e0138aa313de08ac54f85ab0d9e240c5d381eb1bb6009c54389ef153e2a8c2d5822b0d9e242443c8903174e01d4799890b154a07ac0c7844f01f605b405187d2889f240c5d38c69136a2dec4a889b31212240460388ed1206229c5d3897503d641a454c8f0b082a116c430845f1ce637a42fc8f6c831f2a1c4f78aa30b56027455286b9045629ec20f84f51d7901d60138aa313de08ac54f85ab0d9e240c5d381eb00ea07ea04ec30906323fdc52e4075804e2a8c03c8797153e01d44f7822b0b561b3c4818ba71e66242c6ad890911da2a9454381eb048a099c135818f053e39844e981510a2e26cc4ba89510df213d47e78ab508de17d452e8f6d0a420fb40e3809c853f009c55180b913de08ac54f85ab0d9e240c5d38e6109ce145c4f78aa30d7208ac0f582450df213d47e78fe5096d063e1358027031e12fc13389ef045616ac3678903174e3ccc4858d5b1202301c55f890910f223b446b8aa5150e41a454c8ead13a6154c123826b02a2145c2118aa5136625d44a881eb048a29ec8378f55204a3f3c33a83930712071c23785e314ba1a6c1a3833d053e06446e3418f804e139c28b89ef045616ac3678903174e3ccc48488791d5a02e425f8aa514f6063c37c8fe1096d01d601389ef045616ac3678903174e07ac03a81fa831f12fc55286b9084626cc4a88a7b1eaa107c1c9838f08a23abc76b4075804e27bc11585ab0d9e240c5d388a7154a1ae454381eb049201d44e9818f1a2229742378319091a29ec24a840b15c6113a3e2c6b9083e13d4226448d883e13d45cb418f804e01d413389ef045616ac3678903174e3ccc48487af11da24042118aa5136625d44a88a87097e1f140c790691531063e123824904d6235c0f58f1d09861f6c3df848d0f72204c43085d11eda19b4020828f07da063c00c819c9e3b41bc7aa83890bc11f16013807504d6099c4f7822b0b561b3c4818ba71e66242c6ad8901180e242447681c7097e27bc2d58aa5136625d44a88a8720d22a6431287c509862b24557814d1cd11f164e9828b084626d44d9897512a241bc7aa8383071e19d40e9803502fe0bb411a8f29051e288203ac26b13de08ac2d586cf12062e9c799890b1ab624243d7897512a22a1c03a855d0ab205b472b8091838606ec0cd4075950e091c124826b04ce27bc11585ab0d9e240c5d38f3312161fe4480890911da2a944d9895103d601d4261902d1366254426187bf10de12fc603897520d22a6478580910fb6123443085d10f463db403f814d0f891f6e46b88a709361a6c2f24091936625d40e38625155e05348238017064a118a03ac4bf04d608ac2d586cf12062e9c799890910f22a9435c8423136625440f58a7b1eaa107c1c9838f1d5e297418c8f8d08a1009e03c80750006009c3c48a3e804f000c03c8075004e2a1413689e3133625a40f58a8101221f6c5308f1d0e7e2e5439e8f4d12262124128814b1d5a07027a6c62314fe18841368d570e22132c2fa8dc514dd3c76530826d133625140f58927124a20cc5b5884b1aae1c44128824f01962e4626584dd09be1e9c3e188031042080404184250202221c020901a8fb71ad45c8821b045208744e38a1508e21b043ed4dbf8e0604346294b919b7e108c5c88ead890e39826dfc42304da266c4a281eb0e7e249c492883316d6212c6ab87110196094412786010bee046460987bf0f8600b424787df104222140d48045160608a47a6409180f201d400180270f2a2a0454289e30522285411b809114c236fc39c8f1d138e3ab448c891b11da14d44198969128a266c5308f251b0e0a4450a86c104da3d6c5288f830b5a109a7c1ca61081a266c4b4894503d6294410084291ec7022c1878ec49e4b0a5414987c71116137426f8ec5084e180c0ec85ad07de19c2756c26d133625144b48eac9e3b09b44cd894512d207ac70887b3123e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d603c80750cfe04fc3c489f49ba31afc2ce4d75897e36ea09fc075141227f4291813e97af2eb45eb87bb1a7f1364300870e97af136c13887128f2708dc109413f80f20274385879500ea280c33f8a0913fa27543c985ad07da2f5c39f8927124a24a4495887716d6212c4768d5b175a34fc339866d126e25fc3008dd10bee28040eb83ed12b641d4685856115921354262870d205627e44fd813f083e1c0c6e18ecd1ae934fe501873f1256356c4fe87930c46280469f89fe9cdf0fb46858ed10ac2136c7414d3f8d7e342c26a84c513f227ec35a8ce297af01d450489d513fa027433f80790e161e54501879307da16b44bf895b126e2f5c39d8927124a24a4495887716d623b46ad8bad0cda180469f4dd187da16b400b8eaf1a160d1417c84db09aa0c4e18988670f7d34fe14982950b5a41d47628ac9208a005c8154bd780ea28244ea89fd013a19fc03c870b0f2a280c3c9862907da16b44bf895b126e2f5c48d891d11da356c83a8ed11d8a180c0ec867497af0a4c14a895b12fe18a43e587e90f8e27fc3108291126e2eb45eb8877181639bc4ff862107da16b400b8ec097af22f46dc8ed10f752eb61378b7f8c061c423c9c9f70f261cfc49389251b0e20fc5b58bad13e227fc0f78b7f043608ec10580a513712eb63c9873f124e24ac6ad86c1046e2f247ad89f9137213542ae8c0b1b0e34fc7b34b7f8b7a23344fc84d50e1e17d435988fb8b2e0c2466943358d7e0cd23c9c97f12b624dc14a8291052627c436082370f2623ec39d8925125224ac5b588ed1ab6109c5bf84d5179227e25bfc71304e23eca47dc6c10c420cd44ff479393fe23347ad89f9137213543c9873b124e24ac6c38c0b1ab633145958f668f2719a433185591a4e1c3a33fc09d0e1601d450489fd00f21e4c3c785230cfd20a63e3882911f6068233fc67f0e7e249c492892b17362dac6ad8e8d140a25fc49b89fd13aa27fc5bf86770c8218fc5eb905513f204f426a86d10e261c3c117826f04e23d1a5bfca0513fe169c3688ef91cc519fe4fe85230cfd23ee0ee81b104de1c4233fc293052a1984502897f12b624dc4fe89d50cfe16bc36689031202242c5cd8b6b167e356c6dc8ed50e763b44262862113f623ec6e8903491f724dc4bf85af0d9a256c4808b3f0e76242443c8bad11f519fe33f8e8d12022cfc5bf873a9d1b1b3450248fb8d9a240c4858b9b16d6356c6dc8ed509b223ea5bfcb7f13ed39ce2e082309bdb1aec2cb4b7f852227c44ff85bb0d8e2d7247dc293052a1ea476288e504de18c43e9c5ff0e2119fe1458a0513fa27543e986210cee19fc39d8bd7124e249449589f917362dac6ad84d50da21c4c2ae821b04ce37b23e9c29113e227fc36385558b4e167204ec07500f2281c04e877f13e91486056845e813b01d45038a0900f2027429089f5140a27f44fc89d512fe256c49b87831406148c1f685af0d9a242c6ad8901167e24243d78f1f1a161cfc39d84d711f618a476281d91c9d148603a8a0513fa281c04e89f913aa282403c85211cca08941178783140616ac3668901180e2cfc291897f12b61cfc39d8295052618a43e587e91ece373405680051621148603a8a0513fa282403c89f5140e1e0c50185230da2240459f873b199a18845a48a00813b01d450289fd13aa282403c85211cca08bc3c18a030b5602744fb83ed1bd201d44ea85ab0d9a242c6ad8901167e256c4fe8a0916fe23ea04eca0513fa308404e452180ea281450489fd00f215543e989f70a42280c6f4c5231a21155603a8a051412256c4fe89d500f215543e989f70da224044858b3f1ab62dfc4fa878314060fb447d4b7f80ea27f42918a0891f71cfc39d8561052a0a4c314811f1e511f4e50289fd166602722aac4bf0d72108c504897f12b627f436889091202242c43c8b3f0ff202744fb85af002e27d43c18a0307da0d1475782f906120e4c18988650fa6114403e80d30aaa1cfc39d8bad20a11f4e504897f12b627f4273873f208a4142290c78313e9027635c852313ea1e0c5018ccd140227fc3088d4e80eb01e4013807513de3f1c551809d14961e2454f821d14421b0411489d304361acc7ad8a5d0a4229b42388ef30ddd14862d68a8707da09b44d9897512a207ac26a8d570cca246448d8913123a361c60588ed1092356c2b181451cc2121c2068521198a221c0458e8d19220704763471b9a4e157a04ec9ef1f8e2a8c1368a87160620d441788370f6621e442487f91ab6247c6ab8e270e2212fc54384d514da393420f86b3136a02744e984710e3611240498b7e813b09b40f584bf150e13545368e4d083e36ec52e89ef002e02e4525809d0f12155454f80d10b5a116447d409d9c9a2a1c26a8a6d083e17d426c84bf136625445258789153e180c2fb87a70f86203c410809d13a611c45cb8a5d07da15840b88041028606a4127409d8d661f4c23686e114ba165c2d6809c8fa711245cb809d0b5a2972063c0c71aad1c6e25f8e4d083e113203ac02700f22a9414f8074889f1ee43df429f8efe292a03ac027154a01e414f8027154a01d42278a8713de2a8c767890b1ab6240448488ed12062e9c5a38a6d06d2054c0f580790fa612fc391871b1f9627bc54f85ab154a1adc4d9897512a237a42068eac9bd326cc4a88a99081a218421482ff0bda18845dd87bf0f86) (ReplayFast.packedGroup 6 0x15c4aa89911342261455787c70f963ddc40487e9063e3af46e64e8d9e52018c033849d0b052c4611588d112022cfc39d86290e7e0a4c14a8ccd11fa07ac4818ba7164a242c3fc8c070aa23ecc7bf8a5514e625b44d18415155e1f1c45488091d7a3fd2271ca9d037a2a6c1158a570b5e1b3c4808b3f180e1cec31088fd1436091478e845b063e3ddc545413f80ea04fc5248f1f09c63b5c52244e3948e3c7c52288d112022cfc39d8ccd0c423a3209fce83027e2c442718aa10a1314b47c98a7689c701d411588d1120624244808b47174e212c59f84e30a1201d2797cc491d0d1f3620781eb010603f43e64f2980c6019c2c04e4b89fe3e32284c5170a5a1424725481d802a004423045098a5a3b4c2848f9912cd142611588d112062e9c79981eb164a240459f890911da16ac284881d1dbb188c39e4ed39f2e265a40ec52d0a6a14dc11588d112062e9c79981eb164a240459f890911da212c5a385ab0a121cf4315881c9c9708ac4688903174e07ac1228e4a9d5b0e347624e4b9c9626547bf8a5e9c97119c27f8ed318962e5c4cc86ad118d2c460de8a9c837306840ce81b903b906f64d4852d1efe29d209fce83037a2c447568901167e23f439d8a1f0c4204fa588c075048a3e8c58889cf030a392c76e89249c9726b439f873b199a392c1458621152a08d417886f705022ae276ec075162207ac7db8a69081a26ac4b889ad129a0cb42a88ba7114e22a476e8927125224b460588ed1f663e4c54a8a770c463da40da8f7d0ba20d9c1b58f290cde19b40eb83ef1e8e223404584cd1e5d3ca64768f29032e19c41db83ef005a223a7bec49b092603f407c84c9158506d613481d9034a17ec0da43b783d60eda7a3cac90f7621b45578ac5064a029c2324f2983d63a547a48f7d03fd3b7639d8ccd0c423d1a588c32d03d608ac2d588d11206242448087af180e2cfc39d8ccd0c423b745888f289f671bdc58c8281118d2c4639f8295081a22a422d83031f3a2c427d1c0751f4607ac7d9873b124e20cc1148fb71a1a29a27dbc9ad0d72119c27f8a8d1877353c5cb861d0d5a30ea7d9c6210c463d1a7d1c22911a2240c4808b3f0e7633343108edd03d608a45d38d0d1e513b7635c846709fe3d4c76e4f8d8e5e1ab42264f53972e16dc355859c837b2a6c54e8f53037a1cfa7a9cf531f07240c7674f53865a0a544d381eb048a3b3c4808c07167e3c7422d88a906062c4278ec9a9081a1054533890714e93a0e03a8e831e3a1e447a6cf1f1e9a29147a98a470b562344481890912022e9c42588ed167e3a547c68b950e7a26fc3118a430dee25844c581eb0a2e09142968a3d09de3e0c51d8f491e62099c82d4f8d937e25844c581eb174e2c9428b82450a5a142451e8a3b1f0711ac7e74f53948a3c7c52381eb0aa216ac4688903121224044858ba711da21e459f87f9164a262c4b0857514713d3678f8551048a2914523898b12c223447a68901180e2cfc39f88fd0e76244414a82930c4218a452087c10fd63d4c7bbc6c70b493d3646889031202242c49e898b12c228e46038b3f0ff21cfc39d8295052618a482887c1101e3af278ec8f30f0a2a8454e8f039d5a296c48189091202242c5d388ed10f22cfc3fc8f031e9a27440c2851704562e9c74a8a9d0b56296c4a789af12e607ac29b85350a5a29e478e873d0c4618ac54b8aaf1eaa29ac2068f4911522b241f4830f067a0c842c34f558e0611ac20f84eb096615ec1bd8379080d3c762968a7913a2061428b8ba7129e26bc4b981eb05160a4439c8509143e29ac11a846b09d603d42bd807d07ba3c740fe4f4d845616ac4a789af12e615442ba4f4597560efc1a2457598d2005c74a85370a6a3d1439e862b0f822abc407902d02e60fa42ba80d09e8b1ce476283e90cda0e547574f039d5a242c3fc8901167e301c4818a5b153a2a844a789af12e6154439f88fd0e760a5414986210c521f04557880f1d7a287c54786c7135e0a4c4b982950f821fac5f28dcc9d7b2e9c11581eb002e31a40b98f0301a13a0e03a8e831d7a1e445228f1f1daf3b5c3d9890d1e893c7e1158a469daf291476b8f1f0e7a249c5cd8f4591a2291a78fc52d0a6a14dc5228ed70a2e07ac12286210c4618ac78f8ed31e8a23447a3cb4915293d160f58b2512062d1c4258a471316258440e8a3a9daf291c11585ab0d9e240c5d38f330d9e24244768903174e25844c5893d0a2e07ac122852d0a123b5c51e4f299692299278fcb4914e53b5e51d8ed388ce3f3a75ec78515422a747568903121224045a38ba710962cfc271ced7172a1cf4311862b09c6274423a894f135e25cc29b852d14f23af440ecaaf103a2e3c799822b081a3d245648f7703d6020c7a244e3845631a44a789af12e6154429b852d0f522abc45a902d1da60e4c40c84e29daf23b476b89d108ea2e9c79985ab0456253c4d789730a5a29e42848ebc9e3b19cc13381d305d9142629a8ba7168e3d244418fcb0a113b5e5d38f3311da2d1c2d5822b129e26bc4b98c690a6a220c769c52d14f231fc5358ecb88ce30c2760c1ff011229aa75eca6b186313ac6184e839d063af439f4e839d063af64938b9b1d5a1e145238e6511a22912756caa1153a08ac4684e838e7618847418a49148a3334746cb4914853a0e39d862105221e1450f813f951e1b1c03cc5b70b39)) (q (ReplayFast.packedGroup 6 0x302c5b5884b1aae1c445d682510c0217dc08c8ac90f761f9c3fe87eb18263e8e825840d08ca221c18188248fd7302c20a80fb01fa221c056846506062b1205ecfcf045626ac4b8894d04da02f441787b3167e247c39d8ccd1aae1c445d686210c522a542fa8fd51f4502f614a8fcf045608a44e789ab12e226b44a6821d043609b40f580bd14d239ec493892518162dac6ab8bad09be13743d387eb0a43080420680830a4139ee20681eb0e7618a47f2807d010603d4740801f065a3fb448c8c0b110e11941818e7a9fdb355c5d6881b89be137476240bd9f9e08ac11489cf135625c44a6821b04da07ac2118fd114ee3fb44928b6b1096355c3888bad099e13443dd87a710361f8410080bd011d3fb620a873b0c523f9403e80ef0136117c44e8b6b1aae2eb47ea4fe584da07ac1004fd5899e13447624fd1a04e1fda7e7cfb716053f0e489885f09253ede136882f0f662cfc48f890d0e7e1cec6668d570e222eb446886210c522a542fa8601129a25c44d58ec509a23e8e6e28a769e3b03f407c808e9e073f1c54d41bd84562c0a09fc075048a04fc0de89ed12fa27a43be86b11e3a145c7d184730a5a278437c8c3d1e053eb65a888889f47276c28b86b10efa25f40f58f2f036a279c4eb862305221cf4493883f1f46082c10f89b7030a15f429684ef13c13e8e3be86b1036a275c28b852d014a27844db84ef1e9b06142be4f1d93d23c744ed43558d621df427f8453089a160c2be86ab07960e843748355080d3c76358877d12fa3cbc4f38ccd124e302c78e847708d226dc4ef840d19ca279461d89d69e3b1df435881eb036a275c148877d0d6206d44eb897d1e5e279c6668927107e3d34105821b1e393d363be86b1036a275c05289b704763c7637687e38d7e27921b4c40d13bd06f609f807506d206f45248517048a1df435887e308e62664781c4ef0df21cbc6d58283025604c425c857f1da70f1c20347e38efa1ac412285170fc626662968a3c8fc713bc37c857d0e5e04c414141bd8f1606f454e87e316451fde20f84eb08991f8e4a789af12e6154423b846908e627445358a5b10ea022429b8535124e3e3455787c1101e1f8c41b8b510ff231fc61a811f02e51f8e2d6808904523d24816817307d20c3c61a87f71d5d06f60de8f1d08ee1e2c36581eb1e9a08a43f182050522334428b852d13323c0c76989269e9b25e42968f7f13891f8e358878b0a2e14b44cc87e3165e16d47bf8a709e3b1e2c35881b51d1a3c7410e852d0fc53c763c586b1036a3a340f58f1d124e20cc5928ed296371afc58d4ed3907e14dc29a852d1da63b5c3f182910416397c00884550152062c3e58b65110d3c763c586b1036a3a342968f039dae188c55987e39efe284a0dec78b03790da609f807506d2292452287e308ee11a423989bf147621d4493873b199a18845218a410dee184476c85eb1d070f3c1944e478a0a1cba6f0c57d0b060f2c20347e38d621df478c86e9078b1afc5204369827e01d41b483c50f161acc3f1892718162c8c23b846913a229ac2068ee919ca2cbc50f4b238d663ba454786bf0dd10f16358878b03d62c8c6f0892710660f14026804900c6019c2898e8d0afe11dc2348979132a153c70886f91f590f163c58f7f124e24944948e47107e2c8c27186b10f161b2c2a883c5165e06d42d3847708d22a24311892911da3e4c4938c0b10661fd452989471392298c82f82291e050f160f58a890c46285c148821d0416397c6688a53133e25ac53880a901560f12723c83303d61ac43c586bf0b6a1bac10d8b250dd211a423b8b2f11da302c41f8b2309c6154474186231c8e16b482f8f931e3a0a441058e5f002202a405588e1078b062c78583c515613c7641981eb164a302c3fa89bb14223c0e0448c69205a3d9c61a880b014605ca723c21b1c8e41ac4e04e839dae28643d589ca9bc3243c2848c3b8b6a2cba591c6b10f161bdc7d986110a261caa284cccd1511138e3c584731d1a1ac42e186e90d52231c2828c3886d32a74122878b1e3a1ac44d48fb315161afc2da86eb165e08ec4878a1b1bc227320dac6c1164504fe09f89db027e27b403a8785036a0da44f589e913ba16a43c2897d0d9a240459f8ccd1f66279a0dac13f13da01d43c289eb036a0da64be89ed0a5a3dfc4f041b593d201d43c2897d036a277c2068fb313ce333449389e518162e6c2db845b0da20c7c6da8e62836b1e144be86b908ce13fc61d89e4827f01d409f81b51e9a29220dac13f11e63a0c03a84e3036a3c0c55041b580ea06d41b485089f3323b43364f97811230d27c9c05f00ba19ca7c6c2931efb18ac39e4f4793863ca60c2823505e10da628b852d13323dfc11588d112022cfc296851713323b5c311873d1da614d44818ba71e6607ac592890b0ff2242443c88ed0b561544527896720be3b142ba8369138a297c0c2846b09fe15f24ccc06300ce2664277857e9daf3ecc7bf8a729d7b05040b94b11881e3df20dac075162229642d689ab12e226b44a681eb1f663dfc54a8a77199a188c20a8927124a24a449688871096229c78588ed036a417c1e28ed71d8a1eec56280fd1d7a095a76bc1eb04d603e412a8ebd8bb6126a1e2c3e306460dac1e24b11845623444808b3f0e7618a4310873f05260a5447e890b0ff2301c4818b11045607ac5d38b250aa2) (ReplayFast.packedGroup 6 0x9b40f586b31746238c7b18919106614b47e88eb49ec70a4435988e31ff2145c13685511aae1c445d684bf0c0217dc43a84d11d6a3d8c3c58f4c9ec7245c5218f038d82338a704c0c30cce3eac7044eb5947a3ff45094e098522402c7d18ff9052609b40f585511aae1c445d686010bee21d42508119105e212412a85351c12414261dc78b1d1d2e8e4df878b1f91238e51d8ffd142121d660985311d89199e061894b134e199c43a847708d22734533822911c521d64d3894b12de145c136887511c608a452289cd0f1606142be84bf1aae244c29b85350a5a2e8a471cfab04da355c38884dd09be238c3e188dd0c0a07ac75087eb909a249c3f5487594ce21d4114821d148a273450d889f8f163ad243ac5511f56269c4a588298a5a404a333c9a712de030c13681eb0aa20a541498f0308ee11a423989cd14ce295c70880890a6a21d441b87c712321fe44048d57186a137c0b940c384da07ac061847708d211cc4148acf0cce1cfc49389251066302c5b5884b067e355c3888bad04a2180408c87a710062c0c11489c309963fea333c1eb04da2b3c333822912ae24cc4e18ff71381199e14881eb04da2b3c36585510f62199c48c891310662cfc5db8e1112ae227a5dbc6b314762844531878b18752b3e02d897713262edc4c7466784da1c442fb8601175a355c3338f63159d1ec600580090f622c9480389329ec7355c13687110bee2eb43338601052a1e9c7b1880f0022003c4ab81731ece3dd60688b458ff62292567c9c312ca250452687bf1d8a16b400b88670c520f8c39d8b451c5120a613681eb12de269c4e68a6714ae08a47088089081a21d400b8835105e20dc48c89270f5e301c5a8873f0e76116c216829505260f0419888288187030c39f8927159e3dd278dc101000a2092567c21d1e35030e0618acea00325843c5900081870a4478d80c29fd73fac12a4f1b8d663b34114821b1e361bbc3c58f1881870a448058fab0185402e4c581951305030e13687110bee18046ab8bad05223fe47d1866701853ff63c581b49ff324e47f7c19512793e8e4b0819512b93d8e1ef8b028ccf0a4c14a81eb0942046441a882f0f5e212459f82550e7618a43338663035220847f78046959f3c0c39f89271eea08745674f0385222b3e50d8a45032b1e2c35981b4817b04fc1368075017a3c0c567894d12e226ac0ca8f630a5a3e8c11489cf08d629a429b85351fd33f3c4898ba383822e8a7e7c40d04da07ac6ab8711175a137c26e85f70f4e1efc5648803155e3e344938925110e212c1288101000a20127d1cfab159e3f3c7b1c9ab12e225342a887390a5a3e8c11489cf08ea11ac52c8a690b5a14d47f689191236361c47684271e4a334c7b18cc49fcf022c7624fa39f5626ac4b8894d1f463ede29a8fec976f02247088bb718693e8e4d5894d0aa229a4233846b14b2273c2d68017207506560ca8fb70a5a3c0c56789ab12e2145c13681eb14ee14dc29a8fa31226212459f82510e7a03dc31181c1152a29a47eec70310713e8e53b8f1f135625c44a6826d03d6355c3888bad097e18042fb8a951f46137c3d38ac910062abc7c68927124a20cc42582011fba09427dbc1951e062b3c4d58971129a3edc7d5892d8a6614c413681eb1aae2eb424584cf09a209445648851155e24b47c64fb79e062b3c4d58971129a09b40f58a771fce246448988331f6e07f4534807d1cf53f9e7818acf1f9f26ac4b8894d04da15446ab87112026180426f8fb7105e3cee29b826d03d63fa47fc8f3b1f193ede13681eb10922cfc1288f8d172a052c7f341959e062b3c7e78fb7123220cc2968f03159e08a44e78fb7123623b452381850e7226ac4b8894d0a2e29dc29a81951ffa065c3008603200b0edc7624ffd94ee0f742bd84f109da23ba7ebc1eb1fae3b127acc1eb00520e347ac842e832f19b40cb8670832b29a4275857b07ba29a47d18c31152a29642fb81949f6f26ac4b8894d04da3eda7e7cf03159e26ac4b8894d04da2c0c3d9891f1f6f355c3888bad0bee3edc53b85311fa93ede54a84bf148e26ac4b8894d0a2e3e8c29a881a9f471c0c534900f18a630c47f081851ea939ee35d87f6959f09b40f5822b159e23423f5c24f0b9e1cf205ec13f04da07ac03a8e7b017a3e8c7db894d12e226ac7e7873f124e24944198c0b16d6212c6ab8711175a0944300811915921eec3f387fd160608a410e89cf08d629a43f58ffba0963d9a7e7cfb7135625c44a68fcf0452273c23a846b14b229a47fbc40d113e249c4928c0b16d63fd622d83231fd9227e1ef840d05221cec3148fe51fda020c48c8e81113d3ede1158fce9f4709b454d896f1296269c1158ecf02a6240c4808b6b174e2cfc6ab87110e7e1cec25083971d8a1f0c31690169cf73c7c5228fb7148e262c4688901167e1cfc7fa873a817b04fc13681eb00ea02f47818e7b0e7e249c492883318162dac425833f1aae1c445d682510c0217dc08c8b03045626ac3dd86bb0ffa29a42658fa29cf71a8c14582911f9e086c1158229129a26b44b889ab143a273c10a818501361aec53483df1cf6249c6058f669feb18a474a81eb164a09b42d588d1120624245b587af1aae1c4425086010cce3b147f7c00f034102f603a813f1e0609b40f585511f9e08ac114821d129a25c44d589cf030a02f439f8927124a))) (q (q (ReplayFast.packedGroup 6 0x249c39d862111560924133862d077a126c24b840b097e123403e900d14d629943c086f70c1a3c3a181c6170e6906ae53c8c3114b50656133822b03d62d5403e813f14d6265451d8a5f0d6e231209fc13f0d761fdc2268a790d5a1e04397413f89fe13ac53c40c383d601d409f826d017a25ec49a895913d2030c0d58195076e0f7c4f5830308ee1cfc5ca89b70a6e14b40448e711f9d0ede13681eb120624045cd8b6b167e355c5d6873f09ba137c56483b687bf31e44db84750ccd06564ac893512f615444ef846b08d226dc4f58c79032a240c414873e860724d44bd826d03d6249c492883316d6212c6ab8711175a093c5c88250835706ac4ac897b04da07ac181848b12b224d44bd889e876f213449382511f1a2e540a58aae867f022463c8ae703f90c0e0d5893512f609b40f5873f124e24946058b6b1096355c5d682510996137426f87a710063fea0d5c959126a25ec2a889df035627ac35a83031052249439e862313ce279435f833f123220cc581821b0dda1e2c4ed433f8d7e1ad44ac893512f624b419f430392b224d44bd826d03d61cfc49389251066302c5b5884b1aae1c445d682510232180460987a70f7e123c07e87e1110e1e8c581820106063c7405f84628357277c4ac893512f609b40f58551032a1cfc39e85171052188c48189e70356244c424825101ee14b47ee89e08357256449a897b125a1eb44f0419584da07ac493892510662dac4258d570e222eb4128860102321e9c60987e103f608041168f1c818727a44ac893512f609b40f5829113ae276c061819508ee11a44db89df011206ac29a8e711fd906ae044826d03d60f7c10041978c520c8c22040c393d2256449a897b13d6030c0cb81ab13be0edc11689b708ea148433343b783560edc4ef452192062dac7db41ab92b224d44bd81eb08ce11ac4ee89b70b5214d41168c79120624245b58ba711da355c5d68e1b1105065e39c851713b60a44149829513d2256449a897b04da07ac2a88197045a26dc29a852d0f522784438852113be10347f689191b0e302c5cd88870cce0cb40d58fcb19a63a0417f832508c106ae7f689131092246c476891910660a4c14a87a9111e41445c7826d03d6137426f881b07de180c33881ab1fd514860c289e90a421c4448c8b9b0f5b30c4333452193d217dc4f38c311ea9065e0cb83b7990e256449a897b1f6d065e13681eb1a8a277c4ac893512f609b42a88d570e222eb43008875094213443d989e1121a30c436785a913b9030e4f589e912b224d44bd83b7032e277c061822d136e11d44ee8667120624042068b6b180e3fd2061c26d0da2240c4808b6b167e355c3888bad01861cea0cbc46b032e08b44db43b793d60a444eb89e9032e08b41db85211232244c6058b9b167e199c39d862113ca1b1c2db8d0e8a4325644bd893507be0a4414a826d03d6355c5d68fed09ba137c3148ac90e761f9c4938c0b0a410ede4f589e913be0edc48c891317362cfc39d862113ca25f45d08f530ccf27742c3c5a90d990ede4ef89eb13d209b46ab8711175a17d42fb89e7076e1cec4938b9b0d761b342d489e51a9e27721dbc6bb0522275c4ac893512f618a44f28fd50d8e0cfe67189e08383117c0d4cce90da1065e13681eb1a8a256449a897b04da07ac6ab8711175a030c39d87ad124d030e30086290cc63b143678ae7094102f609f81eb00ea154405e86cb0186199c0cb833f08ee11a423981a9126608a43d841a983d609b456781a90452255c4e185350a6e14b47f441a983d609b456783b70a6a06a448c89131066212459f8e1104a21cf44ab814b0a5a07020d4c26d03d6355c0d484cb09ba137c4178e1112ae3cea19fc33f043a3fe4805833f043608a410e882104da07ac7d18ba3091724644898d8710922cfc1288f8d0e7a2e540a5862303822abc245840f110e36bc2c34ba3867e08747d1821b0452208444fc26d03d6355c3888bad125a137426f85f70f4e2b243dd88030a6e14d42068aaf1f1a249c492888710963c6c128482197461acc4108bb6905309b40f58b6b1096355c3888bad125a09443008119182520867668c3b1fb50cfe19f86b310510cfe7d5833f113e06a44178b028353355c26f8bad09ba1f0c410826d0e2217dc0f58849167e093c7c681a8867f227c3598829067d227e36581eb1fde3342414c99f16361e2c4c5433f8aa23eac41441978cce030c13681eb0aa21ce419f847708d211cc567889f0452270c4ab8933138214d47f685ad1232246c489883311da212459f8427032e08043008fe6913f07ac1368acf0d961ec41db8535160620dc3d987f9123e3fb4008800f12ae15d604480ce876f07ac1368acf13862594526852d0b5a005c81d89191236244c3fa883310ee23b459f8574867f030c333889f0aa23ad47048919123623b44898849167e0a447d1900b032e180c30081eb04da20cc19f85352009065e0f5826d10660cfc6c3873905260a540cb8bab20a23c943e3888b1eb2103c7b183ef0b5a109c1db8ac89ec70e342144f59852a0a4c3e581eb04da20cc19f87391e4a41446c3840d1ec60e347ac842f1ed23cda7b1c293052a1f1c44581eb04da0cfc1f785ad084e3f5a7acc02b1eb13ad67d58e098522402c7d18ff91f6d227e1488667018638241148eb5131625dc4c9889f13053ad614882292002) (ReplayFast.packedGroup 6 0x6f450e801f139d06f611581d500ea030406a81dd11e606f222bc18501e906f611582450e160a1414881bd0f66243469c8a0f138208d40c280f5026a0a1a0eec2450e16077414241d5818601d406080d5045207547d58456876f2cfc20a852d076e1cec22d85b30d8e37aa22bcd57097e091438580b9052228741458a8d050a1e3414388b7026223dc2be41d583aa03020a9c1350129035606080c300ea03540a9829105163f1c22b415384da0a4414581eb04520cfc0448e11105e20dc3d98b51123e355c38884dd0bea054c246cb3f148e1e344d58971065a100c2e0868f081a188421688610e760bfc188853510ca414222bca470f1a20a20eecfab00ea030c3c68e8d080609b46ab8711097e17d42c18185003a14820a9c80d14b1035606080c300ea03540a98a47147611ac0ea89be82a70a44145878d02a63f1c41441538452054c114826d0522154423381d5143a296400b8be30f66247c38881dd0bfe201c54a85a7151a1b1c20ec6350b3907763d9891f1aae09b43888397105e2cfc4d58971129a0a44145866103d62a343d680851826206c20a886083ab08a47e240d581820a2c061807503ba3c7c48b8a47147612344df8457083a075418c86bb172e114c35580e501aa0852246ca3b131a02e400e841d08af20d451c41dd8182030c03a84570f1a0a4414586bb03ba199a22bc0c300ea1e3406082910516115c333848d0e42208441488359f8234e2414ca1d1e52273a410c21b04560bc40c289ce8e43283c79489c08ccf3d1c508448d88061e34746841d003a06146144457845212343d9890d08ae1b44534445780ea030c3c68e8d01720074060848d0f66247c6ab84bf04da1c442fa8521121a08a422b86670e41206e1cb87c310ea237439d85cb0c09199e3d9891f1aae243476786670f6624347678229106e1fe480e882f097e301c148828b101a01f403f87f7089a29dc355852d08b60c7c2d083b6901b1ecc4868ecf151a1eb600b87b3121a20dc3fc82291d9e033c7788a1c88af03043d9891f1aae12fc205844d08920c2403e80c10f66247c6ab84bf121a20dc3fc883510f208a403a8721002e08a461a80cf02d6115c5bc85828e431b4452c45218f1a3a3420185c106c2160c34c868f07ae05f40f08054891b08a458180c0876f14b422d801506420c8c4cf8f5083bb08a40a9cfc514d1030614880c300ea03043c38153143e40c4524419588d23b220a9c1eb0d620654133815303ba11dc1db89bf01123844206883716a210b418486170b7e165a1dbc78719520a043588787184e31245e7872b0d521e1c2df86eb03570b7c5e94153832a1ac43c38291035611a45088a3b02a62cba0d5c1ab0d621e1c14888e3076e1e1c74686b1184e2dc420086a90b060b843764195891a26340ca448d8f0e32a40cac6b103290776358878703ba0ede48b86c117650776358878717620a440da8a1682a716e453140c1818607ac03a80c102a6099c1db81dd15410ede133829103d60edc4d68a1d148e309c14085030802186c2468a69135a1e0435b8f7f118e29dc354840f0a42273c23a8da71c72153c1ec868f0ccf16cc54645219c22022441b8b51085a2a341848d64891b186c35c8a8d06070c6c6b241dd84560c0a0d5c4ff0a0613bc05a8c271475054e148828b0cc207ac0d58aa1091a08ac7678153120624244808ba70f5e21e459f8c691d82253c4d7897305260a542338a5b0b5e005c2908323008e20b40ee81a08a430d141a18bab1d5906ae35b81aa891713bc05a8c4883571e0430b873509de02d43d640c1818607ac03a80c1035626b45508a470f02122c1338c270a06100430d85790b06145c17281850d2a273c3108b771c21122e35b89ad032906ae1db81aa803f061411a8287027204d42c180f50806007a1efc4010b050ede0f5822b04ce0c0e5668f82835708ac148828b03d606ac7a1848c83571adc3c08e8d032b185c3d6413f881e1252060c28b018601d406089ad154229a452387810d7213fc5b886ad089a04fc61382810802160c0c28094827f1e0439a83b7179d030606180750182145c09f8a6b132a28ec3c08c4b179e231c0ca8721184e10042bc41958f02265435b8666827f145c11581eb06061aec09f819507be1b3c2d7852d03550f7e11581eb12062e9c0fe807d1cf614b453c419584561e0427f8e8d180615e4356840308021134613807d14723c1c0fe413f84560c0c35d851705220a2c0f581951362123405c801d083a296c2d786cf12062e9c0fe807d0a5a04fa181c29305220a54145826904ce0f7c28b822b0cc21aec0ca89af1362123405c801d083a296c2d780170d9e242448087af10f22cfc7a28047105a077472741958f0213fc0ca8e8d0afa2f5439a40c18456030c0f58075018226bc4c987810d7213fc24585210605122e35c880c8183030c03a80c109151eb63c0866798921cd2290c78109fe3a3460186ad0e3e38cc226892700fa04d439d81fd0c421ecc48686cf0b4e1a3c2008034891b287c52489d10f1a3ca2245cecf04563efa20ec403164106563c08e4a81830a2c13383df083a03040ca441d929e25043c086b909fe0c0a1efc95512e625944b087810d7213fc39787350d5a2f3c22683b7825e0bcc3438582832b3b3c455824904d209ac4818ba7032a0edc8288ec52052107420d879e876f)) (q (ReplayFast.packedGroup 6 0x242c635cc6b195d423658f89911342169c2d989a90b2242344ca86bb1bd211246a9840b08be228c4858caea11b26842d989a912fa169c58f899112aa015c02580491262013420686cd120624244808b4716d623b4603845f2016118481c8ea90a6e354c74d899d097e13bc6b389b1061e0cbc389870f036635145649053155d37a625f80b509d637a44ce4c75843608bc63a4d5380ce018c28b85230af6267258fc9a100ce018c03085b7163e0d841b18995063e0c24206908d113a228c5a3890b085a1b4403e821b19f6354a846c40d00ce018c030845b08c2145c291809b133a15ec25f8429168e240c368908b843603cc67d8978a11305343e550278d861bf481350878e0a17c2842c7a911c93df60dd8f7ca1071c3c389860104e21eea78bc8ad125539460958e5091c70eac471441b88363c5a736cc492101046624d84930292046473650818df61cbc395827f179d41fe2078e4ea0fb100c233857890af09b4139829b10ae1eea1f0ced10ab215741f0811d159541ee158875ea0f31db437a8653055e1d7283bc4030f1a160a5bcc41f16f2314a837c3eb09a640f2836c213042e058c0584acf86c62b3c1af4cd5841602944e448ef8ed623ba371c2f90dc5323e0258049009a102c20f845b0a323a6a477c06700c6335224ec423006200bc477906f009a01240258e9b082a1274647806700c212044bc808920ee0d74184842d168e240c83650778112323c37a85a70da6240c5d3820304ce41c635b872ea0df0134024804b1d36105428b8c8f063e116c451890b20db2d5c3695067827204b41304f999f322422832c52d0e75418e2378094a0bb0e6c1be505b8256043282cc7810e55410e37a9042a09b04bc17950438df60b220c4c1330311410611081e915a112361da848ca07f1b0c2d2503d8a46156265cc76b197140ee20185bb06b940e623083bf08bd40de051845f028a03327e2c45f1f8a0332797c7851e5d40ce05280cca06311cc374502d88e63a7a815c93f085906563c58194a0531c1432585eca04f191c3ae50258ed21d72811c15d016140860ae810ea02f14b466650158cf215fa809c6b90d5d404620a851908b5403e13a80850405403617882ed0d161e3a805c4150a5a117a803c3fb0d1d40163108dc4a00314b439f4ffb8dea1da43af4ff9882a146422f4ff789aa334a7fac6b10efe1baa7f7c47306bd3fb6352875e9fd710342304fe989660f642f54fe78286051439f4fdd81123eda618c7770d4a1a8c6184fdb843208d40584fd7809e02c27e8c235030a0bb27e7c777055a1d727e4c1f1082622a27e3c30b15853f160b585889f83132c3894fb7881e132c2154fa98f0e2ec23e7c0830f9d3e8e26a8d569f0718dc3cc4f63839e0b1a7acc0ab04153d5629a832308b53d4e37d873299331034044882903fa20bc41b8c070ff23262449c089112631fa7a8c6fb0e5d337e2078c7f0a5a337a7a3c89d18162dac45389270e26099c7874ca3819e328c1064f458f1217140604f439af61c4279dc62d0f8d3cc65d583ee829f0a64105814f0e7d3c9603580fe96ff09cc5bf40a1853202841054f1d8da233a42304f1b883e1142787c51d0e7e125414580f704bd215613c87a710a93c1e26e870e9da73cc46094b6396c607f222bc47708ad3b261108eb69d831af43ae4e71881e39c2580c23b16013ad635586ad0eb53ab6055845e84ef1e9c42a82769d03042c1324e7b8a821d7a738c0890ccd393e3678e4b90c22402717c1cd03c9387614a8e1c97b318a45ec4e099bf619ca6f5c76b1a8d36be1c6838f19a5351609281211989065e29a81969a6306142be857f08ea3b4a687c53b0ebd338e28c8d0a99a31e143974ccf84da38c2654c2971c421cf2618c2ad16e530a60b38e2e95d314fc5744b45968a033a601c40d0112333c6724be386be1e741b14bd5854e1dcc3af4bb790c2244a5d1c40d1723339456e8c5e96f30f4425d4b7782be0b025aac61300692c8605487a2959f0f24195492d8e5a1cac471c1390069227e13f8b7b006a0ea43954875881e3bda41ac60b0bd920a62068089112610b2410c12b0511206e0968262901b1aa413248078cda2cf436747ad8d3a07ea1aac4ff0d6a1cac3978355006a0e942bc858305c2056c0c34355826204d41aa47218e020adc12e46f3933a0152378c6a70d4a12dc25e8139073a00d2333c26d099614860fe8b4b085512360a88aae876f082c0e1820c83bb105c190846083ab01fc0f681fc837b1e2481840d58b1a16441d640c18de21a8c379401f8182030c03a80d5003e091438582850f1a0a441458fc7135a28740de89cf08ea11ac0c2823511e629a417a81e1050e04e409a80eb013602bc0ea89131aae132c53b805507f614e471c41d594d210343c68c0708be118428b831f1c722a3434686811a6106f64d5894d04da0a540f58551045206f40448e11105e20dc3d9884916a21fe448f8d570e22132c26e84df0bea123452c8017186a033c0b9880910161ff4564904b1f5106f6114855114d2119c52c8fab002e08a41488a1d135625c44a6826d05260a540f58d570e220e5c5f1882f106e212460387f9037a30d4068808500fe0edc1cb84e1182622bc0d687fd209609520dec11f02e6202440587c7116214d41918e1509c1007e0618075048a030438580d5050a1e34746829103aa) (ReplayFast.packedGroup 6 0x120436886cd017e169c637842c98e703744d887b500ca018c25f8513135a326c493892517362dac3688c730e25326e28984bf12f2012c024804d1a2e240c5a38c9a9a2f108c3da8e8d090226b441889a900ca018c36886cd131a086c2d382f51baa342614586210e7920c64c08979081a03744d88831135a33f44808c0719fe2e2c59f890316d62d1c3da895500ce018c02b893118fe2dfc25f84df09ba2b242bf8aaf0a2e18ac39d48318cc21ed4746897900ce018c28984730afe264428b898d081a0194031804b0092013482a8831130a029467281e9043e229464c884304ce35c45704831809a012c02490550e6e01940318237018634bc17a47b58f6a26343c688311a2e26a267cc62b16af0a5c39e48319202301c59f890911da240c5b586cb01ba26c441884dd09be10344bc84230aa2255402b89310f1a1de44d489b5155a2e2c240832d16ae33e43158cff155e1f1c564888b0c063cc438881af0ce933fe051853708bd33e64808b3f121223b44818b6b01ba26c42a8873b0a6e33e43018711035e19ba67cc901167e2424476895500ae24c40168ac9111e2abc7988f7d0ce531f61e18fd29717301c59f8b8a906331f44188cf91a12264467f85a70d9a170c4d64cff881a25e4033806119fa26b428984731aa60d8c1b08309063e33fa684ccf912f203744d88423065a161c4d686b31996342401885f51afd33e667c89789a3b1c142f54cfb924e24946c38b6b085232963878309182123be5e68fb691831c1c39d8ccd0c42230239ac3b5078619b206ecd69213e019c0318e8d0afe145c39a8ca5135a03744da88ef19f625e423a89911a3a161c30b89a89a3b240459f8f5c91df32944d680dd136a1cd40338063213e15fc28b86170c2226a44d28b33199912763158aae81bb427c37a907113420124025804d213e23bc74d8415194a26b403380630afe145c74680dd08d6119c4bc899119f62c1c4c686d31202301c672845f130a026c15688b681bb1cd430b89a9194a26b484f88ef00ce018c2bf8e8d093a11d44c880dd160e099c0258049009a1b4c4818ba720aa36144c4827d131912764ca849d1301329684f8e8d08d2329447786f50d7a10845754ca58e6a012c0268d1d0c22196c6658dd113411cd639a909f0d6e32e239ad09f00ce018c2bf8049009a1adc652872a8e631cd43528730a1470ca42d250a18112080a84fc4ef016942762d486cea1372cfc39f509999c222da0b6c16d0ab9425e3b5872ea12b13d405a509380ce018418c835ca123334c4ca4e2b974e2dac13a8e2b040542360258049009a1354265899d0a763a6a6c5c5f71b15422e26a8d50991b01940318c8c9cff105473f90009bd331d410d806300c2012420684d515be01f405b80ec98eb018c0308049211d2ab64d08b1f13222ab404d8c7b0b4e16cc4be89a918ea1b54481890b168e228c845818f1aa637a4846508b955a2554498909100d21e8c63d85a7155a026c4be8c750daa2404848908b1bd32ab404d806100c601f4076897918f6169c4d0897d18ea1b544818b470b6626a458f89911aa612fc6f48ceb1329424663d85a7155a026c4d0897d18ea1b544808903168e16cc4d48b1f1322424463d8aad134216cc4d4895512622cfc666908b0f46201420c807310c1422e556809b12fa422c63ac06300c231d2845cb1f1322268463d85b3135232bc59f908b12fa169c556895500ae1b5448487af2126028c00b87cb0c56075c3a081c3033d424e4c2809b00c601844bc80f3046a2632845c9a118f616cc4d4897d0b4e2ab458f899112aa015c49880ab0152089436a8901167e301c849818f195e422c558509398f6169c4d0897d044a1b544818b47155a026c0308063014a25e4076807d0b6626a458f89912123354c846c4bf1bd233144ca508b852e18ac3a04caf967e2e2263dcb1f13422ab404d8caf0da2240459f8c7b1aa61cec310804d19eb0ca42cf4c7b98f626c458f8991155a026c65786d112022cfc4818b6b168e2554033806500ae24c425f870f0e2617d40d98cf50e7e1cec0a68621038e1a4c4d486291bd2180455789951a8a2b2267acaad013632bc3688903097e02d45a3806300c2012c024804d0a4626742758995198a01f40768979193731fc82a4c7b955a026c65786d112022cfc0258049009a31ec3088617134a26a4666852d0a46354c74d84ef133931ee35b8b1f13422ab404d8caf0da2240459f8903174e2d1c0258049009a165c184905518f626541948c9b00fa11140ff820303d6099c7a989889937012c024804d0f8a3a6c05a852d089a1cec3558c9a98f7018c030840d085a01f40448c7a995f018c030908a955b2c7c4c88c6b19ea32bc4ca840d211a2c7c4c8895500ae012c0248931009a240c4808cc9168e2dac59f85350a5a148c6a98e9b133a12fc277842913620c24187870f0e261cf42fa82670366351414585971d8a1a945564cf5995e26548468b1f132233d4635508f816e03ca67ac621081a26840258049009a240c4808b4716d6301c22f900b08c23aa46a98e9b063e267425f84ef085226c4184859b0e1e1a8c6084cafa11a2c7c4c8806700ca32bc25f80b509d613d46f4899d136226a42918cf5120633245b586210e1e17d43494cafa11a26846a98caf19ea24046648b3f1be21cfa67accf50da132be58f89911146)))) (q (q (q (ReplayFast.packedGroup 6 0x25f44d086bf0b6a02d44ce889513223a344bc801707da0d1443b88eb16ba19b2798c5b50d7e1bba63acc750ddd3bae3c48eea9d1b11c435d898d047631d466586ee9bb31af43b98e8e9bab1ac43954dbf80d2023a6bfc46f0899248605a899d0096012402684d5098a24844ca4d63854e1d726aec1e904191ed63b787b49aa742143194c238d8618f46114d1787ca18a44034d09816a26742918c07167e255402b89310d3e07b45e1873b1716117c3d181c7211133f626a870e99ef148c20684d508b6381c3874caf974e080a62ec3970722158a58fc51d0e75248620f8e9a8ec71b6c22446df8c1a1caa05fc62b0ce502d605f8995016a264436f889513591b7e05f8995016a264423386df155a26d236fc6df0ec5220e38086ae83ab099c12e40dd89a2133c56440b58ec626343c689a90ef226d43c589ad0b0e24046038abf167e0cb405f899512aa015c0268aad08d625e449085350a6e02d439e86210c562abc4d0832901ba3ddc4c240dd92aa24c4052822703ba082c0f8879e816b02fc4ca8049009601343b1898d0ef226d4490852d1d3614dc29a878b135a2ab423589790ada1e344d485871202301c59f8903174e16a44aa805705161ce405a898901ba02941138cf903ba2abc383895500960124498804d0f3e097413381d520a903761458901167e24244768763131a1de44da80dd13621e344d4804b009a26144418f7d0cde17d42fb89a521322c7a441c95500ae301205ac0bf132a2424476890316d603744d889b5135202d44aa8057009200bc498824505262eb43e390831106049438885f71b7e269258fc65d1b89248605f89950ec626343bc89b50f1626b4556846b12f21e344d480dd1362161c4808c07167e240c5b5895500ae012c0248931009a1cec39f8caf0c56248474d841519fe33943e3804710b60a6c5d68fd5210524863b18779136a1e344d480dd1362240459f89a1199a269439f890316d602fc4ca841f0e062c7c2fa8dd912412c7e66689a5200a1cea490c28b0ec61de44da80bf132a1aec12e86af13121b1c14889848ec702d405f899501ba26c4033806500c63a342bf846908ce145c4d689910ec614ec4da892113522634635890312022dac59f873b0e7e1884145869505e617d46ec4921931a03744d8806700c602d42bf87630a7626d405f89951d1a11a44d6851708d625e467e8901167e1cfc145890b0ff2240c5b5848708ce26442a8806500ae24c462e82f505e6086c13387110c02180c6098123023e35740694763817e2654746806700c602d42bf804d0092153c235897900963a6c20a851708d226b467e8901180e33944c286c508b60c7c4d0845f013616943ac8218816b02fc4ca84eb016902fe20680bf19ee11dc23a89ad132231ac4818b4712421d8c4da80bf19ee11dc4d680dd1362263423a899118d624045c58c07167e24243d788ed12062dac58f842312aa015c02580491262013468484bf09be345c4d485a91aa6358c3dd90550f8e18ac7be873d0ce6070c6bf8461066e25f4115819e9aff018c030802f013602640754921817e33dc23b89ad08ea26443b189b518d624046038b3f124235c639f8d69829a117a6b1cb7f1301354e4aa805700960124498804d046a261482a8db71a3333e45bf8aca9a2f03744d8898d017e33dc23b89ad08ea26443b189b518d6240459f842300ce0194031878d1c72145c39f828b13420bcc17a87ff04ce086c7184d098ec626d405f8cf708ee26b423a8991131a03744d88d170a6a14dc68c89a90f1a31ac033806500c6240c4808b6b167e1c3c38985f504ce1a5468482f29a5f0a2c39e4d198ec626d405f8477135a11d44c88b1f131a03744d8895500ca015c4988587120624045b58b3f0e1e1c4c0d982671a8a1eec3e38cf91f1a26144c482a11fa1345e06e89b1017e33dc23a89910ec626d423b89ad163e255402b89311a2e26a42c38197120624045b58b3f180e1c3c389873b0e7e117c0d98d450c5605345654d178ec626d405f8477135a11d44c8898d01ba26c43c68c6b18bb0194031890312022dac59f871318ba1cfa67bc98d0ec626d4746878b155a26b258fc0dd1362137467b870f1232361c4c68763136a02fc06e89b1081a33ac4c88475163e3a343c589ac99ef03744d884dd131a02fc03380650bea18041ca89a90f1a3a3434c84770b4e26b42068d6699db137c3894ceb89ba0c3c2144c758d8231d264dc06300c200bc6764c6184721bba490c7630a6e26d23b1c6df017e03744d88e8d08ee11d420689ad1322318449089a90b521d8c36689a512062dac45389a10dfa03744d8804b0092013436186470eb6145c29d8e9b18e7124c38783650bea17aa490cc5b1241318606e89b100ce018c25f908d0afd248603380651ac520c636282ad0ebd1ed603380650c7a346205fc0bf136a1ed44bc8831124226b463086d0924302fc4da87b5081a25e406e89b100ce018c289857f0a2e423467b889d19ca2482418c903168e1ed44bc806700c620c42bf84bf19d520c65a380bf136a25e406e89b1211a33aa05fc7b51d1a108c033806500c620c44d48c730afe145c05f873b0c421a5c2df85c1090102fe03380630f6a31cc2bf8517106226a4746840d12f2249c6c38c0b1736339422f845b130a0c7c05f8c6f837a263205fc40d12f2108c0338061135a) (ReplayFast.packedGroup 6 0xc35f85b50f69000e001898080af1bec3964003935a015c4d88003136a127404e89a912aa161a04ec9b1016a019c032804b009a1e0c34a86990b66027432f898904fa2c624aac901167e26c400189b5093a25544d286f71ad9269605a899d1362000c4da85231991255605a899d0b173c4c4d2449d816a26742fa8e8d1a9a26a44d283ed0b52161c3118f9880071adc05a899d00060c245838d4b12622ca4746858b093a26a431083ed0daa242443c833d063e2684361859a926312fc84a86d1132a240c3ffcb4719a5127605a899d0bea3a344d483ed100d015e4d68553093a015c4d487770ffe268202bc5530bea17dc4d286fd1ada16a405a899d07da000c184855318d6242443c88ed12062e9c301860100ae24c44aa8d110e1a136c26a87c30f4e19cc41687e1155a076c1158eaf03f6080c0f6808e92ab154c2d486030c0202d44ce83ed18d6240c4848b6b11da21e43398e270b5202d44ce83ed00060c2419e83bf12aa015c49887bb155a14943e34aad83ae25f224ec0b5133a26b42a9895500ae24c44da8c6b120624244808b9b16d623b459f8e27155a26a41f686010c0616a4633849d0f7614a43e380bf9efa02fa556c9ad136a31ac4808b3f155a154c2fa806700ca322a620c7050bd92ab605a899d0c4232da001c32d0006268455686bf0f692ab605a899d00062ab42cb8e8d13520fb46a689a50bea268419689ad0b5231044da86231a863c4a620c6c30f692ab64d080b500060cb403380650d6e1acc35d89b1135a11ec2a98c7b0bea26d455685a9135218f43494aad8d6e26c405a899d0d76265426a840d0d6626b4026804b0092415401786a5190a31b4481897916d6326c6ab8de9046a262415b88c185120972001c003199626b2001c0b5133a169c0258049009a26842d9897d1352163455689a51eba26d429190551d9e000c4808989167e1c144608c409ebb191c66d4aad92fa2ab405a899d07da0cb40258049009a41541158ecf120624244808329174e23b459f8f13136a1b0c2d286210cda26342fb89b10dea2c343b689891ef21cb2789c52319992ab605a899d0d960cb40258049009a1a8c35286b70d761b344d8899508f6415448585530bee13542068aad1ab626946858c6d136a191c28b89790eb61d9464d82d7131935362fa86111a99345e3628d169d37118c58a8bc29d1b17d430b8d4d8aa626c2646c6b70e55127605a899d124e319c45e895500ae24c46dc85610e762b247f3849c98cf149c5c44b298dea2ca262dc04d0096012482a8903168e3f2c4808c070aa626c46698c5b1352323463389b4991b22f405a899d12aa24c481e906f0a460fb4641c6e31d09319e2a989b1009a012c0249055117a319c4c64c5b92062d1c66983090d6e185c62d859698cf1bd405a899d12062d1c662808b19a631fc4bc840d1f96240455f8ba70d6e2554032806300ae24c43b68b0d131207ac45482ff1b0a099c134872d05ee0bcc30b8235051626a44be89851cbe082c3cf818b01563fcc72c4b0d8eda09f46464553816a26742a9899518ce1acc4d68c83161934f63598e33135933c667d8cb699b316b47894c6798ce26342a98995016a267426a870f19060134025804920aa154c4ca8cd9130a08744be4cd99232302c10d80b5133a1b046aa89b500ea321e4c48fa51789320e026804b0092415464189ac98cf319c6c38919190d319e2a98995016a267426a8c67191f24643874c878aa6265405a8cfd1339319e643898918ce26b4026804b009241542a98995016a267426a8c0b18fe33144bc807d19e2323c66c86ae991f265405a899d00c601843558c8f120a03ac04d8ea9136a345e15b82129a1310843574cf18aa6265405a899d09aa334c206895512621c044da85230e1e33dc3718913123a34244308d5b1d2640f2647c23b1319321e026804b009241542a98995016a267426a826d1f561c5263bcfab11fd319e2a98995016a2674586c4d515b3321c3874aa784da3d0a490c089043e07f2482c02f0132018c0308049016e03aa47fc26d0e21220e36188828aa71aec05a899d00960124026803112fa154c2d389a1124226b42d785ab132226a469e831921262414237831f12f20dfc7d3890312022dac603870f191e12fc26284511d362a9c2598ad911fd2a9e05a8049009a00c437f87070a9a2a9c25a49218aa626842d386bf112a1ed60268d808aa726843da89ad0d76154c586892118cd2c3636380b5135a25f43578b0d131231dc37f867e98ef02d44ce804b0092013474d84c50e1e353448c4b0d816a26740258049009a1c1c74d84c518cd154e3da89ad12fa261411286cf12062dac38780b5133a154c4da86c30d76012c024804d098a248460a8e9a8aa71ed44d6897d130a089405a899d0d9e240459f890911da240c5b5870b12aa0194031805712621cdc3878e1f0e22136426d8267161a26a43c78d1719f22abc56481d90cea26342a98cf0961b0124025804d016a26742628e9b124212fc4d6897d130a08943678901167e387c4818b6b120a26945868905130a0134018873b1566145c4c4870718ed2c3605a899d12aa015c498862f1fa11ed64d085b50d7e2c343da4c6f8c8e26d23dac9a10d7e16d405a899d1d1a25e47ae89a90f6a26d42918c6f130a3954605892716ba32da7e9c5b51ba13f463de89809ebb)) (q (ReplayFast.packedGroup 6 0x42ae1568212a133190c02a4e7b8eee1ab435590990c8a190c02a82b11cf542a627f8cb8a14f13fc30b8cb8a14b1cbc84fc2811579426635686ab1d6a1d7484ac1670a7e0abc02a50938b4a42462ce85b706514236329875ca113150402a508582be043a840c27b006941c62db8062a0ab09fc01a50438e5e1cac13f8abca0431ab4569501b86ce2b2a80ac7691f8939b63c08e6c9fe70974132812b20413f460ae826498af0a8410948e38e7a2e5462b40038006238a736c0031cd93f1600190809e5f000c797489f8006227a378c0030de12af60018abc9daf000c76b4b5580062d5278ac0031e293ece0018fb2925b000c496435580060d526dec0031b793dee0018f7a9e9f000c7a74c37800630da483c003120d3a1e0018e868c1f000c3074b7b80062dea5f0c00317c136c60018db09eff000c7bf4d938006364a5e7c003179d2dc60018b70987b000c61e48c78006231a623c003188d309e0018c26918b000c4624afb80062bea57bc00315ed00d600180349573000c55c46158006185256ac00315a909de0d982769f571adc3598aa09f4b1acc5024e4b881a392c3684f998b7618fc193859e919f000c4674f518dea1be453d4cc187aa0f646604f2d8e0617aa56dc00315b53c960018b7b0c3d3c463558bf49d4f15f42c083a3080d3a4e366890b1ab6240459f890316d6148c20684d5196e389c2ae8c6d1bfe1cfc7f381c712f12bb600186fb04fe096401a8aed06f212e24cac6772029085e00186c7042e16844ca859c9d1b0af410c4e798b5627926e9cdd30cd92e860018ba09ce313cc25d4e5983662b225fac00306322e5c2cb813717e935f635e8d7c9bd30f3c1be4dcb80060de401a84f1020e12da6cfc6530ec936662fb8a009a9f059c6a74d9589961c3a6aac6a50bd9353e0af8b609a9b1a9408482629a97000c5764d3d8b562752673ce650da1338673286ce999737243874cb1830a160264dc4990926052c7924c918c861d6a645c2b1055e4152369c93f0da53126001868f080231246138730990f361c669401d80060072642c6a302ca059c10a4c7b80ee03fa63ac8a918df24943a14c6b8d46167262dc5370e7e05342324ab780060de455b4c2b93e607bc4f84c03873a0dfa5d4c5190ab12d8e2068b1b976e1c3a586c6a70d4a12f4259812d02192c1e6ca8a61099629ba57fc3c707321022556c3a70a2926d60018dca93630af44d449ad8c9a1d6a4d4c64f0eb926960e78658934307a420680a50112087c570883d10822d1c3fc88a3085612fc7e2499d96c62b824cac16315ed264600182bf1b3126366ca870e93131a6c7494667881e199a19fc22d067d030e39b80c292fb07a44be4657843e339a181c6bb0605195600181290069143e32a80530cad142e28580330a1d261674e8e5890af09d442b40bd8e6e02f2333c1eb0ccd009e39b8026930307ac738497d843e300a4bcc05b192125564a38f10860718641814905860239e2465c6b91d4d123602f848c912b1afc465467f8d662ea22c5c7011b3d154e323903e8a271aec6a7449d8d662c6a242c6bd1f3d0b2e0d6901a816b0c241ac406586be0f241b1406398560156001805480c3287c3588a1c809b29ac7548aa480971b1435740498ff62262017c6c104723d6a001c04d0096012482a80031322263401789ad0d66170c030806312f2087c4c28b2f00ca1dfc4d84065931a00bc4d6804d0096012482a806100c625e410f89851aaa26d436080031322086c44a89950b861acc05a899d09aa12744488d87180e24646ab8c8680c7018410d8003132200bc4d685c30d6611e463a4061809a012c02490550006264401789ad112a26542e186b3131a02d44ce8061046e08ec4c2897903d2022403189b10aa613542fa859706123cb46864063809a012c0249055005e26b44c68061046e26140f4823b12f2000c4c88895132a1acc289877f00ce262403182670596019435e86f50ebe145c6014065816a01d2031c02f135a26343bf86b30a260194031804b00921cbc82182f280cf09f47a840618006264401789ad0b861acc4c6806500c6018403389b10efe32c413e82f680cf0134025804920aa26140f48003132222544ca85c30d66127444c87b31a1a24144bc4061931a00bc4d68003132225f4026804b009241540de8d550d8226d405e8f5b131233845e2402f92fa0134025804920aa08ac4aa802f1362162c2a985f51a7a249c35280b5133a000c4c8806700c201342ca836306ba12142f68621065632dc637458b8b16240c5a3849c8b17013402580491d9e4152017c955009a012c02490550456263435b8981135216ac2c589890cfe1db437a802f212a1cbc36a82671f7d00be026804b009241541158981135219fc01785f50dea1db42d586b7132a1b544818ba713423de439749a1973612fc62d402f8d6e165c0178b288cff1b2c05a867e9303019c0328e8d0f061a622c5c98d161a26d405a899d04fa2554026804b0092415411585ab0d9e240c4808b47167e26842c586b7000626446a690690b2e353c25f8309212125560018aff132124c634f81fe80630ab43628212805f000c4c88319061202d401780311262145247dc2911cbd12762a985f5000626442cb849d063226523dac5a70b2d127605a899d0aa613542fa88fa8007000c4c6409d8c8e17b2001c9a1065a) (ReplayFast.packedGroup 6 0x16442758839089211442358fe0a447169c91191371521488e8bf85c1148247e420083fb24023402910c05506ea00d290fcb8b12a945fe276917ea43b1b6c36b8ea6a437245c52551b391e646ca90ccda700a9485e53083ed149909868408260987b1ac461e5215942a135450851f7a3ee29fa909ca67143625f44e6521183c20bca846c6c3211932565088c951385483e1e583d90d29483635e875ea417280c53391df14362e8c4e652098d7a1dbc2c552078d621cca55bc707156d48168c8873aa4071a8c81251938c8a1ddc8c95201821200d244fc6b9113d379e66686231bcd47fe1ea83d90b4947f65b287caa3f72a743118aa4a3f31e3471c51dfa3be299a8fbc4d514c947d6085853d096947ce5458a63151246a46c551f1a39602c22a5c0530a9547be06189fea3db107c6cb91171c7a47ae0289142a3d31c0c2f851e79a961caa8f2ca7d13fe313433251e38c9e01528f0d1a914c5477e54e84d5150146a68d48a8e9a1f1af437f87711a1d47765b5918482f305e412051db8e2647668b88a22a31f1c3c8c78a42a3af288c8eac0c313e9474e34682f4a3a3084c06b821896732ce475751c78bee19ba487c90f238e28ba664c5171991473e51880c31405366651780c3140123c66cc8a0290f721ec47851cd946a28ac26a8a26a39705948e5512da25a2a8a8e5c15d096947262068a6ca38b14f48e284b4a38f333451851c582aa15fa7f4c7031fd1470e04990d09fd30dec7f451c18a4628aa8dfc70306f614e425951bd99ca27220d8c673036219b28ddca6113fa20644e351b98a761dd48d691b78c6e1d82711c12b1c4546d62fb8ccea36708fc07551b18d560862826c135209946be74e899aa35b38f48ce85430ec146ae0f78a1ca353135453e51a7844208b44dd51a5945a23f450b51a394d6281c40c89d0a343013c32e510b8d86442a8cfc8ff13f946761e98e3ca337041c01a4d978966465c25d4c2b9b2e30aa8ccc2911421465e0b091428c8319040f091469a2b2cfc68a5195946a0a4450f519383c21a528c8ca8b0c462a228c7c5f7148945ae0b3916aa31b281c50f865713a1462e0b18054a31328642fb8a1aa30f1d2435751859466355c5024c3d8efe30f28bfc4f1006945868bf91610e1d460e2068a6aa303289c53680c313f145fe6ab917d94063544500517b83d60cfa8b6c05122d945e605289bca2ef073c3ad517585aa0b5c2c051738dfe1db461e46d38da6334a658c779196145c613689f4a2df399452350e3839e438a8b6c053059145ae028815f1c7a12f23f5ca2d03d609b43f588fea2d31c4c26a8a651c26299a8b3c9ff22cb030c51650f3946e43cc552514b94662a8c8a589ea9f633ec4504431d87360c7205eca35154a27b405e8a06a1e72a6454f90f31411458e80e8932a2c328bc2fb8a30a2bf2a642fb8a9ea2bb01d451b515b80a60b028acca21044228228abca31154e280a8aac56b0ada1a528a9c927173645228a8c2b9057601528a7d1330e7d45360e785eca29702f450251499cc61b3a8a3c78d0d2945160b3815f096b12d435684b8a28704a40864bf983d62fe2815d02b0d9945062068a66a19b1b1415690cca27f1be46138732a27b1034513513b8dfe150c25c51398d9a2a3289bca8f12d629f45468a631d2627fa89acaa50a462a12899c52314f944c654f8523150144be5a08f12a25b148c541512b98421cfa894c7330e5609f43cb512789aa28fa5dec6c3177944961a983a10639448e1c78c129fa3058c7e8512182ba02da88fca8f099629c22d1c6a90b72168a88ec033050d183e382860ea2371e346584e47851a0a3c55748c78f0a391c46343df8f1a0f7a88cc2a905e9445e20f8b791c7a12ea062c45100fa031288ac4f5083e1aec7bd8c8d0c222af4095813516f212ec71e8450a22718e431d8054985b100c616511188ce2fd2885c6472215443e32885a4a21b1de4506510b8dfa1d92758c0f91d61442631e8b84a20f16cc2cd51059fb6345a5fac6bb0b6e2fd2881c90312122dac4768e2716fe3db2880c165116d43fe29f8054a1fb24645cd86d4a1f7278c2d58a80a1f3042c02a50f78386066a87ac2bf00a942963fe80fe9653429459450258dea191481250f384da384a2b4c56d0ad21122878c53f1bd5404e37a9012a1df02bc10846678112288c3338a48a1db0acc15a8054a1d707840e850e985560aa402a4fbb9f761b52873c2a104bd439686e8b84a1c7072c34a50e187b2059c0e78054a1bf192c3248054a1bb18fc3208054a1b7078c34b50d98c7a1ddc3b050d7806a0c6c22450d596d637925cfc22f002e1b545cf80cea1a70f2419450d188d62e8422650cf8ca2194c02a50cd8f321d6a865c2b70e021d926e5c53d1b95432635d8bf497732ee42af50c7881a364238ec3ab0e3a419c01a4f3b8c5e3cea862c2351789430e158875ca183162c84c875ca17f132c24c50bd812600d255bcab7096d42ee20f8c53156f2adc25950b986f200d284bc4ff0d721bd484b50b7937e089c50650b58d8e0af410950b38b56201a129c25704a607cc138826f158542c63bf8f1497671e1c5d94fd58b6a165a770c59d1dc2168206ec90312022dac59f8f8d01ba3f5431490af8a621cea7eac295175a3f543e3908281bb240459f8f8d12062dac5d6873f172a14cc3e38aaf01ba420a856c4d11595))) (q (q (ReplayFast.packedGroup 6 0x31465d80c518061bfc2c68258a50f024c942c28705e14a0e37f8636980703146018cbb8d6e185c65d5281896e15fc93fc155024e04320bcc26700aa0bcc0bc82eea4fb07fc4fa4c03951e169c4f289ff1f7e28b241ac4b7180612f231bc637106949ee8e68c1b13f213544fe527996da476a8a1cc531e36057c8a1527798a6450c78d5275894e01527e7c6c51f9d430615b86c5218149ce8fb8a96a1971b148655271857a1d72937c1830afd49b615c89b493631b144d8526b944645c68b88710a4d3107c37f875b096e1a8c8a184509977352c65d526784ce09f40fe81eb146d49964c28f669a9b185427d86f915aa353439752639fc2445a8bdc9cb14ca45ec51752618d3e343292fc9f3045a26f26bfc41f1afd497604987f6916b00b445a84e499270884649525b89b21c3a92cc4ed07fa15e231dc63b0bd93d960b38f64a4af07ac4304d93821a12e25e8c6f909ea1ae45e886df0e562f3c6c9812b222e3c6a92ac40d142132be6578902a4a7420415182f2a497107c9255251945607ac4fe524f8a462942926c05f00b6158a925c6b908914926150923da10248f2923c70f11fe4732922c639248942ee38190baa48b48a402a52438e06421c12e83792101330e0168ac9111e2abc1f88cc29e5b0a8c79650bb919e42ea920c019034148fe03a8a2a87ff0ffc1d6523d8e0609727cdc88b07e102467cd80910e7933b613a8ceca477137c6a28712a4731e34616c185185948de13e87309eff1e043984c9182aa2b4609381868fd73c6c2378fe0818b1fac4f780c50df22a9455184871b46169c84c47eb951a031437c87070e06169c3f58a8e818b2a445688f7f018a32448eb86b70c2217c41bc8d4b227d3dfe7bf80c51922452a7bfc0c519222b442d38c211efd48d687c89d49eff475c7bf87851b32473c03a92339e2628aa918ca311566286a8f8c0510a7a3402062cad11626185c062918780ea28b2589c61709de1e046464ad196263244568509994123efe115826d1f7e1b3a769c4df09ba1eea589cc9122ce32445898ad1954a28dc50481eb04da2a8c4f78a090456169c5684b1399224264305866116263b4c5505005983620f2769ca05146627ac2e4801f1da620cc8028a05146607ac13689ab129a1cf44928b6b109608048c280cb0e22048c1cb90189da7249c802873c962732442d38487145a01d42a886cd120624045b58ba710962cfc4cf896b128e2a3c4f289ff04da355c47f801f04563a541cb8b130e7e2e542508ed2a2a709b40f5824ea1f308ac11789b8a1d727641128a0aa133169c6488a91151e2a343f5c9ff0d9a240c5cd8b6b145a2794544801f0fd532462c680c48d134204873467d8432084c11a91f08947235c2ee42598b1e09621fbca4d09aa294212cc4a3018a0fdc12c87771481096633e82b9054e09648a881e32276190c1e386948cfb0994084810b05121a2402a85430cf91a2632290ea87ef16441fb825d04c61a243a481090d5e00d425883ac8947163c25144a78a863242251c0c509461ddc71d826304ba129c8c3468b8c861a5233ec6430ec1128e06283f7027238ec01a82a7074609948c984a3021642643b043f784c6097408482b9054e454401a81e30c860fdc34a43f386f2421a062c0c50d6e0fcc6a58c8d22521e1452043f3818a1adc2c885a721f228245518d4b191a1ccc344867d0d16099c13f9041006a28841d6837521da0fca87cc0c50d6e23145238591018a1adc73688c50b4e352c64687330d1219f4345827f006a0eb41ba83f305163384480913321350fce13281d121f1031606283f3210e0de41bd8dc5006a1974084914d04c90fce1f98a908a9708ac4f743f38b4e03148a985c70b220fcc740915304ca097408484a3095e0a2484083ad07960ff42a58054a2d3086c10943f38b4e03148a98e8107e5454e8c8915315190fce2c880c50b8e163c12e826502560a2401a9231151a099c2e3850f07e601540e882e705ca44dc8b45231883e233c2289063089145a68c885a722d227b4503822b226a3c128b4c5a70d9a240c5b5871322d2477c7098a7ea26f45fc1ab43f38b22169c1f98375226e233c06a42e98af20ba42bd513787e60dd41d6917f226d0d5e2bf83570af9454e1458a410e7a0a848a940c5818a2a42916c16704c9031654680c5245218e42d3922ca45f45fc25b522d8d9a37143108b13051648ae7408054a45318ec6e25225a29a0972796c2a500a918e61bd86391e5948466e285f107a618ec6e58054a2ab3f8413240c5818a2a42806c2a32421031606285170b82169c91286bb151a16442d38517244a107c54786cd120624044cf896b128e2a244ff8b6b167e1cec39f81c70516455453e87bd119e04f422484510a9a290424180e707960f4407183ad210240328aac5170d9a240459f873b0c42107c27585390a7a112402a915503c22902912ca8d0d9a240c4808b4716d62cfc603873b0e7e2a245478a5314c627fc0e3862d081a3d9c675814d244a137c4aa87d384e61f4a912ccc50e26022c1398954a44709cc38940c59522489491186bb0b82164454685a7151e107c36689031202242c5b58b3f180e356c4cf896b128e279454489ff226629f4115909b0e760a2c31787bd029a3f8c22f84bf14821a7c2248451018a120c073826701c64032913c8cf18a5489691186bb083e) (ReplayFast.packedGroup 6 0x291a25cc179105244ec25c92d9254e1ac437c877d09de32fc6ea8dbd1b561854355812b02621ba425a857f08e60dec20347298c224b3a25cc82909721dfc51184b910521df43948074a37b27f44dc89f1014a3aa2751d141139a44c47514d93a37a285a25cc82925b21ac437c84ef197e37546c98dab09720a0a96cc7292276459c8ae513b90521ac43bd92d68e5320a43b386f90d624b647bd929d22761ca449652d990521ac43b392d78df24a7430b892ca5ab0e7c2cb4ca78832329a05ac31f01694aae1d38596a4eb1af43b986ea905328b452081790d6620a45978773200b1e2c03a4bcda3c227244cecd57179a31fa414ca4110522a3c802899d24ea459c51b5275a00a26748f78a90a00b26740bc92c10f161acc35e86ff1a1e0d443ad86eb055e0b5410d92ab145a30ac4d289ff079a335c1368a63112627224ceca2d02f24b0493a8a91185640144ff8a17139209b41488089043e2672802c9f9142246644e18657043e401293ac78b0d7a1bfc1a88c0324e920a654786b302f220a496b8a2714564b5451b52d7905201d296ac40d09aa148c969ccfb234920a69698a410d6605e435e86ff0ee648343ad86e90dd6311c15782b1047611f4955823b003a30ac32c89ff079a0d74184882904da28b2414c23b0436298c41489c8a5a730ac52092d3145a251c4b58a6323c229f44ff8a91142e148c7228bcaa5a71e2435e86ff241a300c25383daa5734ae44fa4c618d8211dc6304ad18afe2b4425a52d18e06182c967522f8d521aac91752cf8b2e4b3618e85f09b1336248ed52cba2b61d92964d12723b54b1e33f823ca58b1b0437752c18f1611dc11d80c0a51b0c7c1ee8358a38b45fc2bc4b0d843e26fa086c6a7161a4a34019839d021a12da2abc22913a505e62ab8179258a16fc8e2913b8df21d9c94e86b11ef648346908dd50c222af494689a5025644ea8e2cd4b0aad12e609581311a0212e41e3857e9f0301d45114d93997e13bc37c8f81184e2bbc1d291c51b254a9e358877f186d3eb67d684288aaf05e42ab92c516031bfc35a92c08aaf28b4953817914c64b1435e86ff13fe1acc4f292c70aae343c3b8828b0eb6073c96489a5079a29049548b01142e26844e452c98dfe193402a83511481155e547826d23c2155a963c21d142e4aa452052c593fe4a9c8b2d16515214b0e4678448a5831af460052bf843a08a44dd52bd80ea27ca95dc78b08ee061411d8ea700a2423a95cc0c314954ade5b58714a56b473c54f51a180a2468265dccbb13a14ace20f84eb08d21122958c579255f0f1c1cc8406a55b1c0c019837909da1d546c94dd39ba61c3a950c6bd0ee64834950875aa557193402a52a98ee620c2953c5bf02f14a9611488289d6711dc75951d3914622220b1c7870b8a23cc11d818508ee03cc2c0908f02c6474a951c18508ee03cc847816305e146668cc8a26a543193c32683daa53f107c27a86b91b794a7630e84f9191938de37f875b0ec21a8c71b529b843a281294cc5f90f754a568cd805482f305e454650b9820e42e25b1c4d516c505e6062817925271adc8b98a40a51f495c4fa528d87a60dfa93ec6b7157a0a0c399527b89ea49da8bdc6ff0ed613bc1ab913722f61a9c3558cbf0ebe416c93d89a4a2f70d5c277876b0dfe45ea93dc3d3096945ee2598dbd07a61a8c4d2875ea2b701448ad514983f627d28a1d06916c237ae095803486af13bc3b58deb1d6a1a8c6de432b942227c462f89ba82f32a3c0bc82590b8e3b2c19580c50b4e28b41ab8e6519c2240c5b58c1b11e245c21abc5a70dfe28b43bc907b22922a2c4818b6b22c212fc4ff835704da0614709917b140144de028804f0cb141ee3bc88309c6f13ac8a1432b8b1e0caa1a8c77920f50cae06292930c9e05e412c85c706a21bfc19586ab182b1d5402a432b818a4a4c327817904b2171c1a8832b00aa305471b867d96aa17a4278867c9c6f1bfc2d385f122fe0de4258803502ee44dc3bc874d1cca3384142890302762e9c03e809723a230ac93e43518c9a0dec8bf835098a71bfc3268e368eab45fc6e584b28cfb041c25a432b9d96171a0bcc58f02f209642d3867d18a609640bc832b0cb2013c2c880c50dfe4a32195c25902f2314c06286ff0b4e01441e9832b0cfb1b34481867d151d1d1692b8a068cfb2dac8f091608657164420f9277097a13dc08641798b1e2a3c94c8c53018a193c32682590b4e0cac36287450eaa1b3448181e516d6398c93d817886574a649478c53018a193c326859104b21bfc2d386cd12062dac02a832b252a07942f883790d5e129425880351cc649ec8ed8713056205d4133816905da04ec06b80b286571bfc15f875f0f32369c195847f003a0d6c57f8409074619f294cca8f018a1644629864d0c9e4a3c12c86ff0b4e4a5c36287450eaa1b344818b6b03ca1aec20f8179097e1faa0bcd1db02f21c4a94bc6ff0d76300294ac5f516aa17a43878107097e12d2629ca8f04b2169c62992930d9a240c5b591e1151635445445293818a1bfc2c685eca5230dec2f94c53818a1bfc94786bb083e164446787eb972e1fac629528f84b2171a946c8cf24ed433636290cd0ec94a2e362875f039e43d2944c2af07b70ac402a435187f2014437f83db2276364c1a881270af532ee5358c7f140d096612c8a8c98071914157876084b3)) (q (ReplayFast.packedGroup 6 0x12cc7b182c7039615dc34b508f8b7e129c3c38051009e042c91786e9211e47d432f84f10ae62f84347508fa61e4c1c18e8c4522893ace25784a70e0e1e1c3608eb3211e14e429e805505661abc47b91b0a11f129c25787871d6616fc9a0908f00a60fec86d83d315a345fc568508f894e12bc9a087871d6643b436dc6c10e0e1abc05891b0895f1b2c2578099813227fa257c4a722fe129c52086db0a7a4c5c28b84af211e298c5488a8b0a12249c605840d1b2547a629c8054a11f08ec0c2847711e6423a5f5c23b030a4be2257ca410db62fac98c90810e0e1aac99384af04c52fae2538a412632420436d93170e0e23cc5f591e909561aba8f4d31921024c9c8f48097095a2d540c1813a97d71e2c11d92a28db7129c520878b17d645fc3558707096e12cc084831d25761b6c95852bb8b2e0e7c01a4ca38476061423b80ee97d7129c52088f32646479c9a282a125762fac2058a8f1946298c5458a53151213741878d8aa68b129c520932323ce1c1c9a286af094e23cc95d840b2686042465183830069328e5478a91142e298c54589e513fe294c4e48a89257e07a404480a5002e17dc0cb8f43019e328c13a82730fe2062c4aa8b3f1b6d4d1638393450d5d24860f48920a647129c520917f26460dec98c8f2d24794c8e843932309692ade8bf8ab6a68f464439e48c1821223029a2d343042646c411c9022a6871c1c13251f582161c1c8fa91f1063a4b529a0c10b0e0e0ad413251e78e0e1df42778cbf23ce019c13f9055074a2bbc2bf857923ea11dc0c3533f854e1d7a4b6c94912da268c565533d8756187a99dca07143e07a45038a1f13a24ce610f8d0c9c071ac43bf8e02a66f1a6434781cd03c53f163bd91e71f8a4cd627d8bcea66702240694411882210c4998c02d265f21a4188532d89aa29221b0c36106be0e84204532b951627942d68a52a65318743994d4d9a9a479a993c70723d24c8c25d53258d561baa683cd070e7935ee6bd87129c071c740334c4d83d23912253c6cb25ce31342538a41189a30f436592e71c06298c53e81bd151e13544a3896b133e27fc5488a892266285c0f48e45196e36dc316862f0f7a1f2c48c8d871ed23f2c3d15229847611f2701c6390c1648a402a82a52485313653186cb25ce290470187730d7a0a9c383875f2642145c3598c3d14fa27fc8f08a171746272411d8c4ca64308dc68b4e03a642290461e8a7d15162a445448a8f23c2380c789532382122d52990c6cb25ce4c74520531f84763d6a98ec7072632420498dd20104c54c6630983f28a2b12f40848514a62f1b043c9c2a10f254c36383930c9813103460453158c32373a989c0330c3d4bce2e192f2a6231934948524186f6390a3dbc7b724814c3e35985bf1fb14c362a2930b85761d7a984d151260e0152904cf7b253a4152253c7070d7a48243b784a722a201542a2920ca3cf1c1c8f3530782164b5a982c73f0e764c0e14593018c4226d297fc5c508f21bba97ec707021612dc71d8262a5f711cc2e180c0a5f311dc84752f788e62f1a652c4d5168e2dac6528ff6a5cf2f344ff4c4d987a2a3c35e86ff0a8615143b9927500aa169c97382af15161d74310864f151217dc6268dd2a5eb361c21552f388f20302901c92718163aa2893d1270e1d2f3604c8a8c918b480c46243c38c9e3c2204cc3c3179a28b429d85390a7a290461e8a91151e09b40618a630a2e02644e4897d037a285a978c6b308e6170c8f252eb8c222a628f2c4850dd146a637480c10d8208f204cc78b030a08ec23b8f4511e6423c07a805501320784154904c979b0f0c9758bcd187a29025e6ca63145a145c9789187151e298c8d485170d7a1dcc5e686b323ca08ec37552f1951e29f43328a2c9b13341432b46658d3613548ed8d890cca24640068d871816262422d4da18d2e368434852eb9482298c5168a7d25d630f454749a9855e26a2977ce1113c53d1611d84791e894bb663f89d2a5d710345db52e993a6339451052e78d7a0abc3b786450eb93ebe4be8faf17454b961d28408a5c70304970c21b16050f0e25c8a8c876b0f0c1da8670a5bf022c26b842aa5bb08744f552db811610aa3dec62f0f79420e5d6908286ab1df41aa50bf8aa2009a38ec71d1bed2bc620790be882707b420949b18dfa26c2463c6b70f0a231c5788c269f27191c37e86bd0ee21d6c29d853f0eba059c76c80550be645341cf8de89dab3a7476a4cc39d3a330a1f0ce9d07c13db67c98f6c931300544c452258e0a098a894c6fb2251363e3808d8e803f1cdc00f435588d20d520b1c163258147b635c83e6973f16bc5cf50039eb6400a496c6b7125919f629e867ca1831c048604dcb8e0a4892222c44523d931263818dca975313045d44aa78f1a31223e7c1eb154d104e20987cea4bb11ac92e526d8c9e49b21a8c54106a14b663638212894f1bfc25348c78d6e231a36fc6f70dbd3c961d58f249ce3107c7384d9f8d86367a788c6a31e21227e37d889e9daf1e1476b4c038eee300a1abc53b06ad492e27a924aa5671ad4959529d8df24a72589c6f9162530f637c8c3ca5af1c1413251738d6e45ca967c3d50651445637c91149e631acc79850798d8641e27d9c7851f653dee35b8f7a976f07ac26a8bb71aad371e2068c5f1b8e1562953cf1f13d544ee35b92d68c73182c31c48299c96) (q (ReplayFast.packedGroup 6 0x14ec2a1841f1d2e1a3c30c8be10a861bfc2bb5201a2a2097288ac8cf16024c649009115151a4a5c3629353945a285c5458a8926a327fc54791b5844246d29a7c9ff04da2a3a9a6c6cd269716a45295201a6322c0437f8a8d26960c6c9009116a6972c0498c853b083e4a5c36287570e8e1aec78d84490906039c0718a4105e2099c50b932b208227fa88ac6bb083e1bfc5799114920f1db448353498d72227c39746838d0637129a2d0db1c7a165c98992baa16f42dc3685341821a49da993ce6503f14c963b5929ea6471ddc9514bd18ed22f428cfd19f1455405635c9014a3eb15148fa53198d864a5a987c41f09ea1ae422852cb8ca24b2a57ac63d15e90af615e908ca5fb0af43b252f9897e1132976c46d21914b0e2c892c2a5ab16fc6d452d18d6a3002963c05525631bfc2a18bbca5470abc8464b178d6a170c58b5259a09a02525b3c6bd16cd48b63b986ff0a8a0ac49065229944a28c42d689d8a427192c2f951a98e0e12b48d48e8185763a028d4c4b90b6a46a28fac0550652194c2d251a9895a46a42a184b90d7e47a602a86530b39479e15c908ca35312b438384b91b3e16d48d44d9f8572367a8d4c4b90d7e423c02a50e3977a4542851d2290dd53f5e62780549a6f34dc39d4fc587aa0f642cd4d35a282116a256cd3506921c1c25c91e9095a48b435f805504ca2bdc0e785bd214538ee0e6859c9a6b0d2425c86bf23fd2ade5048a210cae274a1a4c4b90b6a12e47e283488db73f5c53344a9a5da29b21a4c4a90e0e12e435f83490b721e1c36d8c4f00aa042c41a86a712f91b6e3c385b90d7e3cfc55b86a70db50d2625484b923d21a9c1a4878b0b6a1afc4bec5a10db734d43744349897216d44be870709721afc1a4859d17aa09721a4d1e90d4e12e435f897d0b420ca425484730db60bac2cb8289069245fc098857a9ba3295c3118a5492fb12e42da84b9095225f46e884b90d7e438c57b81590d4e360433e8473210e165c252857b069216824becab709511b6e35891e6895312e44be85b90d7e423c254897d0db612e435f85b915ee0a9408591a90e0e098c71d8d01238b00cc14451a992fa12e42dc86bf08393f1635f908e95db08ec44a497d89721afc4be8aec996b0f4c1e78f7695db12e42da84a915da12e435f8af7054a4bf425c86bf15ee0a94876879509721a9c35f86eb258e360257bc5a115ee1672576c4b90b6a12a435884b915da37445eac1cf0cb52bb63838aed1a961ccc13181090c2912a625484b90b721afc84784b90b721c1c35f8c4f24551b6e3588fc4895312e45ea86db097212a47018707196a4cf435985b50b2e0e9c4604cb5897212a48d4861324791b6e65a86daa37b294452b8f1314a932d625c8bd58d7e25f62da908e8db712e48f486bf23ea12a48d8840b0d4e1c1c2da8d8115a216842ce931f17aa042418f862104ba00d413383170db6165c2fa897d14da2a1c5048aa513a6022465a497da38a25f45308a6b196e2e64709497d92fa384c48c89131b0e20cc6058b3f199a484c29191bd245f24844e35213a42a0caa4bed135143e27444be8a06a38b471453251f58972438e98390e2a3d31c1c25c86b315f1471653f8cf7152d46c6358877f00cd46a69839175a0520152871c9b50c9601527ebc62314c933be6778a8697ab16f435f8ef9116e084c32d82391fad1b6e8989213140512a625c85b50d7e423c35984b90b6a1afc25487950dd62f5433f823d0b6a1acc36d8ef9009e4c1c32d44a9897216d435f908f0951436e1e983cf0b35423e2ce83d70b4112a625c85b50d662f5425485b50d66352c3838ad102122af42cb8eb30e6512a63838d4d0c22423c39384a90be1423e30890690b2e3ace18b905497ab12e42da86bf1b012b4625a8d0107364b5225cc4a71d6614ec25c8d0f05761af437f8bd50ee21d6c847847722a20f4c1e68ad0a11f14ec68786bd0dfe1dc43ad9151079a4712759c6b3013134ee84082f0830f408c10a40998d9602642538a41030e34ec15182a50f1611cc97d91e905460a948ba83f900a934ee2538a41030e11cc38385c32582007475985391a760ff44604eb388e61e2c383925911812c8659087be8ae71c1c13144af881a3392175d3130511061e3658099030e12bc3838573054a0a8c25387870b7e01541fd85391c020f4c1758e3517c245fc0c189949c030fec29c869705b245fc2bf4573895e061c2b981e10e0e129c3c385bf17a623022b9c4af030e15cc38384a70f0e16fc968865f07f614e41e982eb17a638d48408e0117c10bae3c3917f0afe12cc17593248ae712bc0c38707094e1e1c2df92c10ae61004460d08104b915ce347861917c245fc84081830212025c09d456b8e7e2e6438845678432408c1324187894e12bc75981870a7214f42b380550a7a16fc3c3823d23521bac2b585731ec6072c34b4567894e061c29e85391d6612bc2df87070f0e11dc37492d10d5601542b98f6303961a5c5e986910ace2f842bbc10906fe12ea2b9ce6d0e0e230440641879d6612bc2538787211e15cc02983fb058e15dc8bf87070afe32440c3813104bd15ce25384af211e3acc2bb85bf1cda1c1c3c3823d00aa46a437586ab245e04245f0859705120c7412e84b30ae6438a2bbc8f30b7e39b4383878708ee1ba4355922f021244846f98be101da165c144831d04ba) (ReplayFast.packedGroup 6 0x145c33281b7151e2edc746c6d1142e30de11089fe976f135420689031202242c5cd8b47180e356c6dc8cc518ca3d9c40e85590aba0ecc8d64665817629f22aac2c10176298a08dcca708bd02ee16088c507861014327926d036e145c37f93230aaa25c44d58a8314d22a6c55084d5023608147bb831f230a246448e8d871816356c6628e8d0ab21574034814101760f946c6411b858229a426a840d12e206dc28b8a1d0cca227445d8f6719ca15642ae80ab07ca25e46dc811b25e9199693691dc8aab155446286ff07864c8c16084050c9e49b428b8941132625945308a6714d6289c58086cd120624044858b9b16d6301c6ad8db9175a2f5c3328f77063e329c22d4665858225944c989410d86193c0db851714222f942318e550156261472b901e880b1bfc3b68405186d0f0e462926d0a2e0f0c71b8a3f1446292420689f50cca2eda707caa90da10f0e1e188c49a6b05046c64b018b56277a462c2c10dfe2c0446284b90ee64a8a462cd35151a34d458082af0a2e46e446286450eee078412c8e0f0d221a5c2fa83dd23d2086c74c86d0a3d30bbc17a908102620a1a74cca8f14fa240c4858b6b1ab61c442b082671d3146e669a911523722a2c5448e790d9a240c5b58a7d21162a3a8dcd1731601327613e8c9ca22b0b0453150b9951e4d344818b6b23c2354269acb0120f21bfc99185171a6a445454a8a9b15062a842fb84d50e1e24746ad8d0b2372194c85c51b98b6e29628d9c5b70b3d445669a85558ca61b0c28b91b90aaa1b3269acb0120f234d416086530dfe4c8c3618a6914ca299c5138a6b00f217dc52685a90d9a240c5b588ff13f134d658090790dfe4c8c36185450a86145c8d99115152a2a6c5418aa10bee1354387891d1ab6342c69a8a58a22b1b0c2a28543222a1b342d391e8a22b46cc32986c30a2e24046039114a3eb169c2d051b99202301c632831f0ca640fa8d9c2c1160241e437f93230a8629a45328a6714d6277c2d586cd12062dac7098267240146b60a080bb12f146763629270a3374a3c511511597ca3192746c40d08b92c065808a409c6f0b0451d4b0196021b0c2a285431a6b16dc8f44b019602290260bca571e1a34d25b0d21714cd2c062a186c323e92b6e52985a915151fae7b38a608eaf2f8473947478d8a3a32202c6a313510b061608319119e0b0437f84050d761faa202c8cf0d762b6c88a8e37080a0b04580864f182e1d1c36287571e36107c224846f16c2054c0978dc50bea09041788a471cc629246a6c9f5199e288a202ce370dfe13d498784051b4249f409a9068880b1ae42028d4c86b70fe41e7857b01be0d6a71bc2c1063238dc16086ff0d76233c3f5c41f0fd52aee37f8abaa22b233c88a8ada9c6f233c71b516b953a280c1368a30a2874d3c5164e378d761bfc20f82c106323c6c5cb846f1fc212ec2a182c11c6e0dfa88ac6bb05820c6437f82b9083e112478d846f22a942e6361859ca0c70e4c1c685588e8b1d1451a50138d86404a7a6c01d06b938de019831516c137265008a031c26281a5b0c41f0892418c78d4af3855e193c3b042c196020b0457945778d8a4bf2160c57725060b023a9c41f096e3f8478d45778dfe4c646e48577083e1d4c35d804a8ea7294c54589ff145a4d3c50b85a9208115de2bb82c1083e1bfc27a86b916c212cc85c87529b9315dc85d82c0920f1f1c5eb4753883e13d493d831b228515de5808af30ea62c0429d93190a8a150c48382590aed36863b68f14920f1d4c98c85450a860b0437f8a53151601542d4926d0c9e1b344838a2d12062dac54789ff1b9223fa617c7c520d21d2609a8034880b1d1c35c8c1685834c645808a8d05821d4c3bc86ff083e101427584b310724c645808c2f04b21d246d0919d25024d04200919a9b431de437f841f09d612cc71b87611c0238f26cbc46b1e991d263bc86ff054e04248dc8748985f0b0437f84050ea641ec9929319185e4d4a648d351151530be3bc86ff083e13ac25982a70ec246b43af83d30d4619642248451039a11ac92c4bd18afe11ac64842c185822c04579d31915190b06467931916020b0412c841f0dfe101425b84b3222a1d4c3bb883122422bcc2228e3d235a1aec617844d05a60b6424188f301d52bce3bb841f0dfe101425b8af302be4d049344af38eee2f4420f86ff096e1d843af86a324fe4d0478d8449020e3f8407392848e931d7c2e3c6a325750b062e3841f0dfe101425b84b326322c041608af31b42365c8ce90cd26a50b062e386ff083e10142598b010e921e6488a8d97233a46b48b590cd0581365e98c8405222a05e458086ff1b2d44562e386ff083e101425984b71b43042408592208e932c0420f86ff080a12dc25993190d721d240bc8d97088a1f14357848307361b148908035024e46ca3a4c405253e171c20f86ff096e12cc0858da10e92404a6d0c25d20aa0dd402a45c7880a1bfc20f84b300a638f402785c70d7649da2e3c6ff083e101425980531c7a2c043a98c03096e4c6408486bb0b8e4aea579c76d253d1d4e98c8a40880b233c20245778ea60152202d11526322c0412c85770a76107c37f86bb1b2e0c6c2a2854300aa14ec2a184050b26191437f8af30d1d365e35d841f1e3611246cb848301264aea3a9c6450eee07846d04577a22a4c645808259252e1d4c3a386a3222a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c8178259219a194402a8a05133a369c4e742599542135454a8a9b2116246448e8d5b12262124605840d12e225342438a1d03de3ab450280e99b0e103496f83ea81b701ec3278a8c80f7331c16080f10a2a02ec37f807b04b21b1415688310eca1ddc32c83d7079a1bcc0bc8a63081a2a3c54491f315160c2485c835906ba11fc07480db04291bce663825900f602ec37f88310eee0ab43628765226e0ab4362910484b301ec12c80f105a344545478ebf12062dac53e84d522861c4a12cc2c1017603c4663807b14c61bfc1538a8f05a21bcc5b282590eee1d7c3b086a30d56190c55691850b2d2ab616086ff1c7a12f4259810915592d965498a1b140608845b246f3854e145405d86ff15021ddc3af87610c8607d437942d1858203c403d8a6305a23a3238bc2730e2d0b46330909083eb042c406407b998e03c428a80bb0dfe40bc80f807b1b1e20c4866865105a207d45408a3114063adc6e3c22b13d107d60788515198e363c05d86ff106240bc866865105a201ec80f8f2700aa04f426a86ff205e121c8b08919122624746c38c0b173621246ad87d1198a2c8436886cd0b5627644ea81f5164e279c1f5cd871f9649347b491b9158a0fac4048dc69e4f145405d86ff10620b4453f85f7145627f4667822b13c50b4616880549b1f01ec80f8cc70c9e363a147c5f703de10343688e4b1c62240c480858504e209bc5b58abf180e354426e847b051e3d626c7c6ff017640bc6c784d522c224645cd8ebe9b1f28ac50a8a7f13fa46d4540464f8dfe02ec663902f0d8603c46c786510dfe0a9c3274b6589aa10343688adf12062404485800b16d6301c6ad908b22fa1c3c590924d143607a47c2808b0bfa17fc7258b650f7d20a6110882880f7407c37f80bb198e40bc0788515090e2a1403d8831219a194402a813d05a228d45038a9d152e25cc4a789af1e4e08ac4f64f2783d61b4472589030b0a2d1c5d3884b22d22c9c26991b90e8b020c0ff42d18d860b447c5407ba03e03c403d8cc688f71efc3dd87a3227202a41db407b943e103437f80bb205e2a7454b8a8512e6253c4d78487140e08840f486d1120624045a38ba710962afc6038b271d5a11ec51a87450b0a45a426991b90152020c03d8f27192546e656287a30f7620040d28269020209528b4c6d112062d1c593890b1ab63e146698ac51012371c6d783ed1d0911ee37f80bb205e1b0c28a82a708f6363a80fc0bb198e0b04078851514c229ac53289f905821bfc8178a670bee407c5138ccf0456277a80fd01f1d9e277a817c6c30c7a1ddc3ad501f92ca264c4a086c3054e43643b289df14ce188432885f70b56015409e9102998f291c52080f1198e1b1428a80bb0dfe3fac88487989fd71b145de90f50ebd3e2e37f810b0576097a663ccc714813a0637f8e8100a9331e66386c322122912763c63d1c1f1b0c5c24cc781e20b0451d8cc70b56290c51f82c11476383c4818b6b211627b2663c6610d9a240c5b58cc724e6463c54b4cc78d9a240c51f8b6b21162922078d17301e22902292c6ff0a4920a60f48e4a8a4b042c15d880d0ec903c628a80bb0dfe1b0c078876d051b1d7c5de83da81e302ec6b08a45148e0a3407880bb0582145437f8a3b147e290c5118e6513b616ac4fa81eb0d6e262c49e89610d861b444148903121216145a38ba711da2c9c7998525027a0afc3b286211eda45a42fa8ac51f0a020c25f8cc7264d14963688903168e2c9c48488ed0b56262c49e89610d8601541d7865120e228e41f685251f16318e3138ec68a4b242c6ad8901180e14948174b21802a00447f5428d817635845228a47155238dc37f80bb0a2a03c436192cb00aa1b444808abf203e28fc506828d1cbe318c3108b210316276a146c6c30dfe0a2c14687650c422c828d6c5fb03b219ba8b4d2991ed944e63e38ac5015240e2590ca4303de1b44480840d10c216144c5893d12c2301c48488ed12062e9c5a3813d13ea276c59385ab1e663e2c7b690390bf22c8280fc0f11445318e36190928ccb22a463140f18176145437f80f121960adc23dc651245503c636185150582199414582bb24121d348388a4719ce240455f80f0847f16a42d589dc81e308fc479847b141a27d432b8c93137e026c0784ec9861e2b2a332c6c30dfe02ec3b286510c9f48ac28ac0530582145425c86530d7a424a2aacd610aa914562a18a8d0a860b0433280bb0dfe1454531864f0c8a300c2bb88c5949228fc26a92791c1d193e37f82c1017619942a1851514c629f45168a8f118a193c2bb8a171d9227fa462ca8b203e24645cd8e79227114562a182c10cca014c05d86ff24da0ae4462864504b21d9435186ab22d246142cb8e3d074e14528c2cbe1021220328b4c053268612cc0848eb59c7a4aea462c543118a19942a1926d1d6a1b34848c90316d6407e53e8a8b151e422c5444eb58a864452756c5251d5919962a192928aab1bfc32282590ed215543ad8eb50cc9231673c8a8a8ccb072c3518691266a36f22aac6450ed21d822a1c6530d86169402990908177150c2a280bb00a910162da85a0878700446c640bb918a02ec16084b90d7a193c06440bb8786231433286c50aaa49b416080bb25ce0abc0db851714fa10145db8e99a2d21b42202c8c50786101405d8a8e8ccb1554462926d058202ec97383c3080a) (ReplayFast.packedGroup 6 0x1ec2a487608c9f16dc2cb45778e560e942c143cd879a0f642c045458b8611b478843538a76165c02981cd06a61a3a29dc5971c6a1a641a9c3531d2d14562078a7a888b301c2d0831f192d0fae51488ff13f50d5e50588ff13e10c4e51987cf14090ba63a5874d02d10b4635c9097197204d455e42c18f0241f2147c6f9088909660a18141041505e611386d0821b418c189407b84b21bfc08686bd00f614ec3b8875b058212e4958928b02f1096637f810d00f614ec3b882c109724ac43cc922d00a905e603d810d1a1e1bfc29d8771058212e43cc91a916ee4ac47c985b50d6645fc568410d821a1bfc98886ff021a05e414786ab00f614ec12c8a4115e63052147c6ff00f614ec12c8a4113522d9212cc6c3190105e608682d10a2a193c086c10d04b205e49588a8c84b30434174805502f215dc1608545021a0ba402a807b0dfe1b0c1a88a4682f3043403d8779148d04361f5825925622a241ab807b0a760fac12c92b102f20a3c08686431c021d82086c28f07d60964958810d06ae01ec37f853b20f61c2c5168c91142d0a3e1f582592562290212cc2e904b2015437f807b14860d443618a8884b30d5c14782e907d609640864bcd937a24844f9425984b2285c61b8b13945a1b444818ba70e1627fc8a18d84851f0ba41f582590dfe0b0403d82e90d862c4c29d83eb021a1d6c31e8357051e2d961a88054851f288c522898b12c224f45068aa9051d2c4e02a83511475096612c805486af0ba41f58356918b17f42ff87be86af231437f807b0a7615dc02a835714812aee36282b70ebd23162bb92c68d07240c5b5917087d71a0c1f5807b0ef21dd452288c512322e6c3668aad8b56276a462c10d00f61dd43bc8a450bee49aa41ac1d70f8d1bce39a8dad0cd91a0e03d8779148515563008f0687d7145403d8779148601ec29d83eb0ca2432c3bc8aa907d6155403d87790eea1b444808c071642291408685550da2240c5a38b831202301c55f8b6b081a194403d853b0d86432c3bc8e131aa2351426e898b141a1a0c05589f5081a2dfc0f48e4b0b0a11ea341cbe51e39155603d87791c6d0fae1748e8086af0a9c3af85550ec104361f5810d06ae2a3a2bbc2bb0216203498645558d560f4c292d17f09650d5e03d853b0dfe1b0c958875f25122922086c07b0a7604349048b1322f504362aa807b09de0d5c29d86ff256214940868cbf20b612d45778d008aab01ec29d86ff0d061d7c2778d4f02be45143538aef23e1149603d853b25621bfc34191510ebd0fae03d876b0ef22922174c6ff00f614ec29285770f320b04174854500f614ec29286ff0f320fac5458c0314810fae37f807b0a7614943cc8a890a4a01ec29d86ff0f321554174870b145a4d4450b42e98dfe01ec29d85250f322a34292807b0a760ae43b086ff0ebe097413386450d8a1aac2aa82c10de6420427684b307320ba471c8475118a0fac5338a1b140620d44e648c594ca286450089cb106b07a419f43eb8bee398c1f546f38aaa0ae437f826504ba04ac38582888aab1bfc03d853b0a4a1e643798555151d15de029928b0aed1e6636186530eb5155603d853b06ae1554329917a8de7149403d853b0dfe0ae46cf875f151e1a0e35586a300f614ec2778dbc8cb323444f24545979a2812292c5430a2b01ec3bc8a4087d738c41338aba84b31b1437f85451b3502ee322919c80f70b0403d84b9017603a635e8647019102ee160807b09721af412c86b30b6a1bfc05d8af5268a145429280e9255219641f582bf081622dc8e584bf267a29142cb8309147629246c58a4281d31494160807b0972096428a8659245a03a451d932d147d03a6160807b0972096437f80bb15ea1acc2da85250a2a19641f5840b245a03a46088309147629245218d8b148903a637f80bb00f60b0425c8af50a2a149432c922d027a16d435991a904b2121c51d8961127a28fc5248a4314462914506912703de329448c89131176212407489f48cb316d435e806315f61012292c07b0a4a0b0425c85b50d7a423a292c2c100f612e42da86bd1b010fae160807b09721af412c86b30b6a4d1405d86ff096612f499e8107255600d212cc2c100f612e405d86ff0ece34849068bbd0c8e09640af86b10b6a3dec94e8ad1000624b212cc2c100f612e405d86ff0ece2ef412c43db8c8e2b4a078c8c5151d036e085883480f70b0437f807b01b603c49738647252201ec06d80bb058203c497386ff0c8e1b0c3ad851507b60fac3cc86590b390fae32383ea81e301ec07882d186f6193437f85f281e30b0407880db00f6145405d82d10a4a1bcc1568683151e47845168a8b155a240c73c86cc955b2dac462cd5713fd1bce05d807b05a21b1407886ff13221bca168c07b01b603c416888c4933b2eb4769908285a302ec28a82d107b70f6c88548c5858203c406d88c514751bce3b28f830ebd1a0e3bb91b68cb3191c34140f180f603c43088c528c9f1b0c323909281e301ec05d851501e2307c5208525a1ea442a078c07b0176036c16080f10c8e05e48b986b70c22165c6158aa906121b444818b47174e28ec66984bf20d2099c8a443eb8dfe2b4a12cc51500a9036e06d807a81e33c2403d40db8a2a036c326930881b702ec28a85252482015203dc2c10a2a02ec37f80f1198e01ec5418a691542135406d92e71466)) (q (ReplayFast.packedGroup 6 0x1c3425f870b1c9a36947cfc70722b9369621d844700fa4b1495d8129026a024c6d289d303d607f45d3890318f22a8c7cf86aea58b1644223844304364aec04989d3045a087c55192c514414aee21d84470886435a6d2ca371b4a489488b4add8d7239b2222cc3d14f6103c3bf86b715ba2a1c46384e31de627bc52e86a90dd62cbc960821b141228844e980170112029454880cf088a1fc256ec55108461dfc35b8add1f3e2a44851c5b52146127256ecc3d14f6146426084230efe1adc7cf85c3263e2cbc56e8a0887af36d477c83d70cb5055e0ac8157043145ce02891729d731afc75c52b196821b3a954c6ad254717b41e985f0a53f17b42f9839f06f94a7622d84610a322382159c7050566099294cc0930272113294bca6d08e208ec7988a90a527113404990d6a5230c6c01a4b4f84762d3a5b0cb6114c13c3e4538b3f1e1d0b1e131825d02be0b1a947c9f5141a2e8c4df528b88422be25c8c9fd1722271a942c51d1a654a0e12f812d00694a0625c8a6314e2337c25f91b1223d49ee0f49338920f14a44834b45968a3d9a3a5cd8714fa1d2c53148ef91de36527e1c4c51f863792937c78d24dd49e602a864b03a149de5d090d6a4e7274c31189caa053437c2f5902906ee0152918d231153d49c628e8a6096c32d842ac526d854a0972935caa31df629da934ca130982285292cc6231535490640481729dcb2a8c4e78a77143a28cc29684151dc948b63818107097548ae84082a505e5488623b8fa895bb38e42548add25d1487653484cb14ed486e2bf857d08061202697c2351a5e0852229c785184e0bc2225c44b0d4e114a884c3271c9142b65508d37154538ce1788e23050d2aa63b98b2e922f1de49514683966623f20f8c6ad03e229143418a39122e288c38286fb0e0e290c51e8aa9122e288c3838a3d0e0a290c3808a4b03e229146e0c913167e405a554ca490bee35446f284bf1b82380248bc1f1148a2aa47198a490dea292c48b90ac9c6707c45228aa91c6642b646889da9c671c2c3418a3903e21ab4481891716d6292c03d86fd147a463c25f8e01098a370651f8b9788ce2e5a341c1f1148a2aa42d48dc114961bd438086fd1492288c52185f70d061b3a6e0c1f1148a16a45548a0d1316258449e909d12062424480891716d623b459f8a230e0a1bec3838a431f0e3dbc5248a3d0bee417c33785310a6633e43878711035e42b248bc91703e229144c58961127a240459f8edd14861bdc3818a4901ba28f2488c11100690f8628e8e1f23c20f820f8c1f1147a1c1c511807b14962aa43548a410b661b444808b3f16ba37020f8c6a903e2442452541f1882a486c4538aa9141a1aa44c58961127a14b448882450e0a290c7198927200236dc8328a4123c2188431687cb03e23c2c88387a3063e02a478e41f183e21e8c1b681189c672aa471949118a5a2aa45998910a4372aa45ac52178b663f5a884d10914812c568008b1520154826525807b14794806262869b16d6229c38791f38ba2124a8f8c011002635744ae51e989fe1cba8f0c73b038e1cfa8eec4cb05160524178849504ce22b448e8fc09ba70fb42628dd2a3971af41a88771135226b602a853f1359314e37d8c53157a141413f872ea393419451051b78f1603028dac6110dee4616646859722f70e9c496515ba2b61d741ec875e87530ea4224517380a60b1a72dc449089a0ea432a43619cb60d828b8c4dd22d317f4387485583fe07ec09081b310a942868318428915f0c2481d44e1915e0e5c85084e0a2b31054296811908b60c041b851498c2a1cca8a2cdff227325e42ae51278982103c5a650838d5a420a88ac6f516e144163fc88a301a2117c0b585171d4d3bee805852d1df5436e1568210a19b1ad42368b9c8dbf13fc36f50b98a8a2f22848c093030203b2841c2a704bd23d61fe88f4a0b71ae427f844c9687119c5a14417882e1614454501f847a1bba568cad10da10e861d083a70afd377e27e8dde9f2729b426a8aa49f1707941764f83803a0d8a0b1c6c1258206140b18beb00a248726a4cd490d992d3e3588b4e96df2dbc3674c37932e01ec4d94af196d62d1c2078fc10e1e10a40d98121072a1eec3d3802d0fc221a446f8af11f1602340fb8f83186e22a27c5c00506212bc65a3840f08520e54453830b0c0a3e0c046806d00d622a42e88af09f072d1c7e58ac49ef700140358af1027e0eec1b84f598a461464793ca2100f6284a788c701267d3c262c892b29e0f05940794ed388d21fda75bc1a7049d34ae86d8d2a9c9b39345524e97a3523202746c40d14c13a062918bc3162a3192725c52d18c938e68e4807b1bad38de131825d02be3d8a71ad21b1445083e72f9179041d375e2068dd69c0329242658a3a988738ec6214dcf8d7e10126dec7cf1445366e37d84ff2691363e50a851d142536066e08a229a1f02947fc4d0189161cba663c6a90b221ad423486e90f16292a65fc6a91dc1324618c846d0d6a114c03e8202973b1e245ce4c81960e29e454284c114d5314e37d848b0e5530de2c28604982b436c1bf4c1182ca15225f2c7a910e210347b3845b1b1a00141924741920624943a08aa322b21b425bbc6b7006a2af46e745498a9201ec2a64af387561432568cce91ecd031603d80c48e9710343a5842a8f3329d47fc8a808e972c1c2608a788dff) (ReplayFast.packedGroup 6 0x44966938fc0a03728ec62f89be8ccf406c53f41e7947626fc4fa8667147907460f381d0a08719348f1501ba0362992586cb0d13e9409637d9042a037272c539887514013bde4e48a7114fa3bdc4ff4fcf94924b2451d4b738d862dca6e6c36b203535e61ea8f7686ab0f2c358846906aa1bb26b1d27114bd351e538840f14c534d620a8a70988b10545094bcda33229b2574c89d1a1d02ee5748b15017643d258ad02521123fea49aca0b179a289a42dc75d02ce351a408c2b105e51fb651b81eb1411145628a8a6c8ef74a044e445618d7e27fc0f48ecc8a7714b453843cb8c2e16fc3bd86b10b2e0fcc35483cb0dd10fce8bd8c8c87970fcc1e586b10b7e185c2cb877b22761aa437d86eb0436078c11b823b05be30ac39884bf087a31145d88dd71392298c5a689fe87e70f2c35885bf0c2e165c3bd846909161cac39886a90dd60b7c89293368797185c2df86b10ef61a642cb8c51125a1aa4374853b08d24492198c7010d7a1dcc6b1429b8b824c5208dc1e1055e0bd2063c33113aa08b41108e651cc6086c58a811b13c20a6c4ec80750d8a0ab44f180c713da307c37a8fce818f105428c84c5018e355c48c89131816217c7fc8bfb09290a6e08d89e10662278c4ea822d04423994731821b12f6256412282a10a32105464e89ed098a0f2c44e88bb124a3fe42ae809b0536085436289ee87972dac453871305cf125413380f704b5046e198807b1cc6399403a89d905421c1c12e8d790662278c03d89ef1cca275403a89d9045a148c58a82210d96099c13d908104fa27b469a811b07961c4448c8913123a2e6c59f8d5b0d9a32dc2b085a70c420f745f0869305ce1a3a1e5c5f507960e6c18186bb018a165a1e5c5f5083e1c1c03d84b3070a15341e5831b0759046e4ea822d04420cc44f1807b13de399403a89d904fa27b484083830a4624d44bd89590536249c4928c0b16d6389c1f987bb0f4e203c0b8814102350fce13387110bea1f4c1f989e68537148c65b8bc323c23f9c14d885b0fda20440238171078236e46058dcc9a6b148c4bd895913be0da426a87131232244c69a891c9af30cc44f1807b13de39944ea807513b208b4291822112f6256425f8d4b13da35e413390810e2613cc48c8913123a277c1b48d359b0e302c59f8b8b1ab63f2c7b391e11a6a15726bcce65066201ec03a89d91af2398a941c3ab00064a0a8eec587176a2fda58ac21b1cc6399458a89d4a1df1db436286f5183e369c229d2bb0eb90cc673183310d8e2792198c9d51cca086c731822d04420cc43c684530425363610986a904b90cc64ea8331162b114c96c89e488a70ab415089ef01862762198c9b706622e844db81850662122c88c89df08a601546c6809b091627b48bf89e1162a0bc413381391f820a1c48c8c0b20163d9c4f785170c86432a58ac28b055a2c544f74d8d936e061419884bf13aa27b46c682f105160ab415089ef13b245fc6ab89e112262cfc8004d8d936e0cc409c826713da26dc0c289d512f625648bf828713c243142078fc10d8a244c4f78b3f1b1a14b48ee900088a726dc198818513aa25ec4ac813d055602bc99182f113da099c09c828722fe43144f086c51b1a27ba198c18522322754229833100aa0aac8774d8d8a5a10542658fc11232244c6c38c0b167e2e2c7e58f6723c23632198c9ed030a24d44bd83fb2632160c2bf89dd08d6145c29c853f06d2277c4f089ef09960cc44558919124e125424987130e1e40048f0838b0292215a198cd8718162e6c2148e4b06621b32229c18522324c8c02a83fb0afe0f6499384530c364c9455353278c2e0b3639882cd241d4c962d989e4a647061415584530a06100430d857f190a1cac3548da6a233078488c50ff8d8a20c41a890fe9f9f3f3c3218c1104294c660c284750b053dfe27f8f7ea2931bdc8a4484f84ae213c24c53118f0a1cc2579c72f15e61cb273bce770a4601ec5045203814a088c6728d051d852efe9018f1290ef21dc5df530d8d7e4c262da8ee0a5fb08ec7fa52f5863e4bd278bcf1709294bd63108ed8a5db059c2a44bb18b7e1afc3278bb106961682975cc450e614b9e2458cb89fd7147466641e38a760d4c0f142bd857a3fac844c53f211135067898d4119b14b2e37a88c6a58f1bd43b392c5a41a1d7489b92bb87b2152294bc6bd0ee21ba286bcd051a1d369617882f7185f072c0f24bbf8dee184458c8dd5027200d2394c6f70b6a1ca243bc6f715de344a427c8ad109d155e19490d3177d111e1ea816500a910ee6938ce2826f111c9768a5d146e07ac2e486b5084647944f7843b0bea4bac3058b55154a2a7c09b826d11fe16b41848919106621dc2ab844d17422a1c3ca83ed252e3abc4e9455780fa024c2ab81fc88771ad42cb831b08762a9437b883909ea30ba21dc4230876274c663d297149510ee51b826d0d6a27bc22381eb045207ec7da8833097e246422687110d6a165c6d28cc7087620e2223ca37083e1ab435581eb0d6627bc2238aa504da20e42fa90d7123220cc0fd821b04521bbc23889d2a1af1c4455248398b2e17c482e83d30bd9111e35686110b2e17c482e83d3204110ee22184470876121c2fa92bb0e0615441cb84bf084626cc4a8831b21ae19540888839182614f43019245153d4aee2a88397084626cc4a88a990bfe304c08892769b4b))) (q (q (ReplayFast.packedGroup 6 0x16345508a33140a29a44e7826d03d602247a18af9845227aa2c6c07b0c22182c0a980bd0bea18440a980b70cfa1acc25587030b1a473451389f3137a1c3c48c8d8718be102c57c4bdf89aa317a49fc0bd12fa24fc03a8a0a92fb28dc53689d313de282411480890f9d24fe03a9181065227cc67e8919106649ea33ec669095601ec308860b016e054c3a9867d247d1d4e03d87530d661fae7b98aed0f291d4e03d914a8cfb19a403d860b02a6452c25586110c1602dc0a985b5182e1acc03d915d017a148c03a9181239a28946528f888cd301ec05b8153257a01ec308860b02a602f405b861102a617d49238919173616342f4cecf13b1163603d80b700e915ce63c89c88957182c0a9807b22c90d3e4a08b83127e1b3205bc0c900f602dc308860b02a617d405e914b00f64ad48a187111c6224640638349973616ac36642b39cca353205bc6110c1603240a9870316aa184c15984ab06f617a42b980b6865326e406189bc816f01ec8bf85f521261aac36380b70b1a02f48a591810b3e398c206831f06520d243688f1d0a2e240c25b8b6b0caa049c1ab80a50cd211d42bd834f01d919a68bc89b90186274a2b9c4ab0bd20dec62486ab212512ae38192130be6192433e8054856745fc3818b55083e46fc255922d056512ae8bf86bb16aa497476587030bd2164c3a992cf0b1a167a1a4c31f0692281c5508a1f14d6088409b4349869212ac7318136895728145518a33095628721a4ca2713f229b45e6834889570a441a4c26d0ad504de2068c0f0da1032606486b30e062d543098655020e3b4c25c86bf0b6a1abc258908f056503268bf81370d56107c25c8349096a17a406443498e0614f429c84ab0567484c02a41378d6645fc3818b55097612dc2f4851706923f4c25c925d1da62d54097807d22fe46fc0a9807b0c26184430585f5012e36ec2348f09080e0ca42c18ed90f1604dc15989f486931acc5ef42b3a34a38d44be89271b7a20fc8c64137826e28220a9cb5502120acc8d486b3264e4974769815324490ace1a48b55021201ec30586690a7a14e402a85730566099c3f58a9f154628245108be520811fae1a48b550212184c2b990810c22145c9968a488cd30d2428b86130bea45bc9938669150629a467e8913167e01ec551873f051648f45234669a64e45bc03d86110c160d2428b8b550bea19a43f5856b153e2a1c7c98d4917cb16ac4f747eb8212489a334cb5502120a2c964860b16aa0d2428b807b22de4c9c99b85f50e222464489891d17362cfc6ad87eb140628244fe84d50d9a19a439d47eb8c162d541a485170c2245bc9939337022217d428b8be50e222464489891d18162cfc6ad87ea97cb01ec76789ee8fd731e439d91e10fd625bc54091df0aba37fc7f389788fd746bc2c386290fd6135436686698cd215623f5cc7912d239043f58221029a2f9299bc10900f64cb45365335a5ae4384721532d8e0617d413282630516099c2b5532786922d540848703264d45be3088b550c2645ba993c8cf16f24bb4132522784ce48928b7c109244a4204524434996aa0424912870300f6184491383490c26420413385f522de29247188a46a64b10345c54d5f881a357c3685323830a11d42bd531580aa1924031528585423272898c5510a324a14898486b98ca334c2ae85590dc605c41d9880910d60c9286dc2ad21dd2ede4808bb7167e478268dc1b31cf91e665458a1b046a295c60b8a9b13d216bc2a886cd1a36240454f8c0700f61e6404d90da9a371b1c11a8a57182e2a6c4f485af262a026c68d5315978a473a68dcc1715361b344808c070a46346c2318621063e3dda987c11d024a1572961c61d0636141c1d64f0783d2127a5f5c57d0b0614fc2034163847606145f58f0702c54a1603d8a74a4c71c145ef4ea9898a4a1260bcc171515353e492873e982f492c6a792c3182e3aa43ca823b24c53aa6987924a982f353c96191311502305c5a388bb1122361c9258a9f017225bc53391411d522a74987c77f14893aa66038ea9167e36e426a8bc323c22e2c2ae814d12f14b0e925878b1489305e522823b182e498e2388f30982f492c522877f153a1e2c5408a671fee492c3bf878b23be299c6a7913115022a7435f931f0d6616d4652889d1176305a89cc52311222d1c6c38b3f171622ec6dc8db723c244e26a7cd4f24971afc2da867f1dc1481e23c85bd0181340e35f86b31a053d3e11d8f309d03059c57b4b4b969631fa6a7c7731489327e25c86b5083e4b0c3774b0da1ba167a4becb0d14191f167ac8a14895b4acc275926281b71c1c06d418985ee0bbc0ac8188851f30f414784b90b6a1afc847807b051e1f142568f808f8b12e42da86bf0d621df44be454d8aa2327c740428f8a9a3d3c3bf8d4f051e1f14370846d0db23b845204d4f9e9e107c37c86b124961b64357454d8df24c543be84f5083e1ac403d932308e2481c98787531fc22de42a68d4f02a6096a903c6f909ea481a991c6f909ea107c3588449240f445c084831b157a415490353159e9e46a2871d0e324194b26133825a8e3b1d9c03382a70e394a065bd902484ff0adc3ae91370e42099413f810ea4e31ac43be8c5290434b5c4108e3e9d93075c7648eaea3c71cbc84f872aa333099c131504f8522413a8bdc3650be145968b289fea27726fc4fa822913b5) (ReplayFast.packedGroup 6 0x4974432889b085a033c17c83330621226e4de808913e5021e26f808715bd18163598a3314161a8c1458605264a240474c46059c6628d44c3895f180a181426f89f319da022c44d4e338d6628cc0a6853715a227cc378c22b13b1181614586b31466288c91391e1037606fc0e385170a5a28a4302821b24be06141788e330de118168f0852d1452145c0db86b3146628d492e86d1121223b44818b6b168e288c9138551141624ec4c389f30c0a28c45bf802d111e18e42fb8a2f1e6e12fc3898c7f04ce3ca44de4f378d4e4ab435284b7237e4a5231cc66f0ce216a41f746058d4e1a8c50586a513e61acc5198a3524ba1b4448188d70846288c913893b130e257c330923f0f7e00b446f8f85097e12cc25b83650c0a1784517863900aa49fc6d3921a8c0b235c5d3870d0c0a179434e85851e6e07f27c2d25d0da2240c5b5840d0e262b7c3878f8503ee181420b87a2a4bb1b444818b6b09ba357c1ca870ea47f27cc4818b6b0d4e1a943e98a2f0c721d5402a5227a44e1acc5195227a44e48f635d8a26a46314a47f3855c82db14a40b6522793b2489c11589f2a44f47f491389f295e32d1c5788fb6a44f28ac211913d0da2240c5b584d51f0a2d1c56f842919fa0e54913522d81363fe2913c4d5168e10a496f8b6b1276261c4af871304e607dc3dd88a905fe2b123a2c1ed0e8926b63b589ad136242243af51fd8d6e28d22f1c5e10bc6189c31291fca4271de498c517f82fa15fa75bc1ef0f461e7c3e58e471d6d45be3718310a0b7416c87fc09324ed41ae3548078a0073f8412d4fdd865e10a2760c7670dea3b0274dca8507da2a7213fc07b04fd37ce1e592c69bc3148c74d4dd383de41aa3aac53d0ea90b0627f82c085a313fc168409980f602626c7ce011479359e5aa92a89a9302248154c49881e13241878d66981f1bf43bc89b121fd2f36049850113530c64225497d8a5e02ac7b348ef8a5a34ca39cca790a322a12370cce30a171314524432993f6030c51441278262049c91241819482184c4d4832903020654285918683030ca430889a90c26182c0c080bd1492142e11b82a1210236320c0c9ff065202dc2fa8181005e142c53889c9011223ba285c329030200bc36089a90c26182c8c08705147608dc34490231789060653188f30b1a0ca430880b713521acc5aa85f50a161b8439c8d951232302c0c0493f982e27320c0c9c9047211dc0c080f30136402a39cc9c508ee3ff451e46e18bea02dc19486c10d66022447789e10452374c36bc7051a11142e640870f1232361c28580891f6e29c2285cc810e1e3204088891d1ab6244c59f89191816453c7308a7d16421cec0e3850b1bfe3f8c4bc458d93522a42194c9a914821b5c6078a910bea02dc3088a4106521b5c547858d0b861acc3c584730dd215145389001124a2dac6ca8a628daf29044d48611016e2d54309860b0bea1b5c5488a8f1bc2060c3c589ff018629c45318a2d1b2a420448c8da51b0e08ec7ee89c88daf184454789a9065202dc2fa8a910dae1cfc4928b6b14fa379453846d7816e3982285c91d1ab6157453e43298a161ce41458a41135202dc308860b0bea363c5e68a8f065225f233ecef714c5142e305867d11e60a2c52089a916aa184c0bf823b0a161b5c37082f1026a115c8c346e18f16461a36bc23b2102369436b86e104b61954801450b948208ec5aa817f0cfa23cc39c828b0c2202dc4d486b30c26182c960850b190239846eb893f0e0a42046248df304c124fe5e6915d25a602f233ec739051629044d486b3016e184430585f50b86363c49f92c122ba19f405e493f8d66290414585c31b1e1ce44d480b70c2217d449f84731a9124fe39c828b148226a405b86110c1624fc6c78bcd090a4654194d1ef065227cc5058a291edb132c66f4d499a9245726c7c61322c924fe2e186b30c22182c2fa8bc70dd20b8c3c580751c7e24fc5154d498cfa2a3a39cca410e72303e2e1854508da0c6498f8d488e7329044d48611016e2d5408886130c1617d49958de122de457454788c91236244c4768b3f234a363c0a88739181e0a4491884271276257c7b68a2aa2df184c520828b22cb420471f4de18f16140423481831bc1447e98580549f1f1bf495049a9935202dc37e86bd1f131acc68441b58ee606d27a1c10525ad374e4fd87cf145135fe2e1846d0632352600e8ace935326a43b98a409353352437e86bd016e184430585f5162e4cac4d4875d0c422a3c5458a5314e2374c53e40ed812611c407649a98d7a1bf452089a905620154326875b07a217ca6a6c18117d526b637e89b1057e26b26a4c6fd23962902624c13b224203aa607c9e30a3a27825d2d11f14c52b2e5528a35143e27b490189d08cfb32047308dd70b1a469467d8bcc8b1b453c6408ba489570a2c17841539f262a1a05bc07b0c22182c0a984ab016e02f2255c4ab1f1e163205bc15300f602dc91f84ab0b1a1aec20f81530cd2233c03d860b016e2d5408885f50cfa02e40498d7f229601d48ae8e631462257c4ec8a252452148c70688d123ba18a4315890112f22cfc7f3467d80f612ac2c686bb083e054c334860b016e2d5408885f522ba452c03a91cf1ca624ec4c3895f13e6276450588d11c62240c480827316d62cfc3878e1f18ce33e426c8aca8cd31c0c1f3458d8c22054c2fa86690cfa)) (q (ReplayFast.packedGroup 6 0x24ec4c3895f09961374514807b146e029c0448083084a1bc41028ac3120624045b58b3f180e18ec38882730fd118ee3788ac31202301c59f8205247a108c8e68a35099628a44f980a701121094041807b146e137468c81c5144a24ec4c3895f0c761fa63df87e90f460c840ee8c5b015918ee2fa8ac312062dac4f986a50c061f4c5188a2f0c7648fa378c10d247a28d42658a2913e601ec51b84dd1a3228cc49d898712be282c61582210da2240c4808ba7167e2afc992814f19522abc564827303f5029e08689f31466029c5058c2b04422e1a053c6f1146a48f42658a2900f628dc26e84d513e634640e28a250d4624ec4c3895f1586240c480890b121a2d1c5b58b3f180e1fe43888a2304e61efc3dd87a70ffa203c3aa89d9186a3c844de842d06161e8c0f688a9100a2ec404d80a71e7634ba5d8cf67082614dc08147559fce05ca378ca3513e61c345618903174e1bc40f682008de328d43868ac312062e9c5a3923d13e634640e28a251276261c4af8755145e231437881fd0d3e10b418587a28de327cc08686f114652b0e5d889d88eab0714512810d1466386451a923d099628a426e8423239a34640e28a251276261c4af8e9f06162b0c2fa86a70d4a180c3aa924514613a7e0868a33247a108c89e902a9a3327cc0868a33038a289468c8e198b5e276268cd23d021a28cc35b8a3516db1b345b68cec96bb08840f4814e8c0b07a411082751c322dba0e2c1c50b6e28b215ed0950eb5071651682bd0c0a043451981c50da11816102810d21d628ca0e2cb5d0c0a28dc15e8a23021a28cc49d898712be240c4808b6b167e36dc35d86b7144e27cc51a9325044233b492e8d191462071474f4b6587de19d20e2ca3508061e34330810d1276261c4af81c5017230b498c853d097e2bc45144b5d8c0a28dc15e8a2b0a46043451986bb0d6e289c4f98a3504422edc3684605857a0cb403d86051451245e3bc891716c9181620a810d146624ec4c3895f0d761adc51389f3146a088436884cb1052240c56f8d5f16d6022404582ff1f821c3c57882730c024cc215ed23d23fa288c3528a0b244e1c2c5ae89d91762240459f82bd146e3e14201878d1d3e18140be873f0a2e16027c2c10d1466489c3528a0b13b22ec448082bd146e4c9459f890911da240c5b58551065a24ec4c3895f146215542d589f3045633b45bf802d0f76223c1f790530f8e14dc568814d0e7d0af63bc82bc9d3f1a8c201878d188643740314bb1821a28cc76789f296bb489c0868a3308ea26f44ec822f0da22e6c493922708ce289c23a913d1416276435b8a35021a28cc4de822f13e602243528adf099628a403d8a37097e1a9c5ae828b0c0a15b425b9023116d2d763518b5d0e790436359810c912b08e444a410d821a2ec43bf8a2297633ea45d88a0b145a16f45978a22821b28b47d485bd1762282c0868f85146d350665288ba821b28d47d48bb1141600bc4de8a2d0b7a3504513810d130e257c84f8a2b227a32942918cfb113a22ec5e191e119fe37fc6024d258b7a1afc6928e9ea13f3ea45d88a0b08e63ff45114fa9945a16d489f4f859552288a7a7c237236d2ec651685b51a82289c5d889bd021a27cc63f88990f6649ea5d8ca2d0d7e2ec451a92fd14452ec65d88a311a82289c0868a2d0d66288c9608aed047628ac512927507da28dc757cca5117640f25d8ca23176228b43c4849c97633504757913d021a11e44de8473144e28b451189f318be361c48c8789079628d43598bb10bea491a757ca2d0b7244fa743c3090d66165a6a0cd411445375635a84691f5135d63be83549ae721cc9864d419ae628b435f85b516d2350400e8ee10b6a11b418c835f06c60c9c79b4b698d6a11a45b44d73945a16d435f90cd1dc1350651684711e9e288a086c10d1a821e2c5114d41945a3e14513810d08d21272086cf85144e04345188d41021a28c47c28a27145a16e435a86bf0dd21e245114d41945a16e4236913e97d343742ce410d94562fa451b810d1f0a289c35a8a2d0d7e136c2638a351452107c6b94be994563e1451386b5097e01ec51484c5146a1bd43b38dd50e5e427c5114b758ece1272439c6b510e504367c28a270d6a28b45118be9146a1dfc086887388da3a7a086ca231f0a289c51686bf17d228d43bf8e8f137a28ac61e8a290a3a1ad425f8e87145e2764330893b130e289491483ed002e21cc757834505f2350478985fb1256356c08648738c4628a428e8b7510e52fa65158f85144e1314514841f17d23e146ba8a2697d33e145138a2b098a28a420f89d90d6a28b435f8a2524fe2fa4517527f8bee350292fc6211fa53e162118f850aa213048e6925f14511ca63588728a4bf30f45114049885a01240674f85945a16d45158f85227f28b4853c6bf1dc13e16516847314461e2c24e4b898a6a2e225d9c6b317653cde9728230962f151458b4e9988d23d1474788f302c52d3e23c8b4e9c671ad423886ee9bf3061411a82f496cb42243618bbd16c926b636289ac913713d435c913f0f2e1caa1f8cb3f1c3d0cce1888df907e1010e207849509263dec07f804306e1083e35c90a681771bd436280ba838b28d451989bd044e45e44c3895f0da22b4448085370a6a2cfc55f8333155e0a5c10781c50e790cce8bc8a33137a089c368890b0ff2240c5a3840d1e3a) (ReplayFast.packedGroup 6 0x348428b86b30d7a10ec3b386e9057229f403d8a8914e23354744847108f227fc50b8a631a8e294c0f484c11a1622f479588ba99ab267c54882b90c4210ec53e80f1151e1af435987670dd629044e4807b14e2086c760828b0d7a0cc45988a171856435c66a40f1933e2a4415c8a7d00f610ec310870b22d629c452083312396043450b80f11232302c8f38d0f1391479e385899f152201ec15c916b087629043108331021a03c448e8d5b0ee608ec8f380c108f2294a8f3c99f1b122a4403d8a71057229f4671916b94fa13145384d8988762a4c4cf8a9f0c42362454e807b14ea0ae454084c5127e291428c8415066204348b591cb1436343c650889d0b964ada8e5c7730d7a0ab455486a50eb93626760828b057201ec5018d89055a29127bac77f04793c664488ef3980e402a6cdc7071801267e92f91908dcf3dd480543558d6211a43be86ed09fe1bec6cd91e906aa112c3739054921b29d43118a72887710ec2da9190887716d452085b508760a3c53884151e32285c77982b914fa2a2431086bd0ece1bd442d8d210a920ebc760828b0a2e1ac438e89ff1856267c44e88a5114e210c32b89c91d1e298c260890c933f0a3c538841515162a24313896b133e251c68789c9169e294c7fc8ead031e02a45584d89927e29d45408a1b1b12343a682cd0515c13c66779843b0c423b041568f18887716d421d450b8a1628f221dd191152201ec52085c31516294c54791910c422a4453882b9066229f408684c5087603c28cec6b508d23c243775143942a2a1c6778ab299bb01d4086479984e61eb207accdd14ea01ec52b8c17153608d410289e911e61e642d78a810d9a0614235890101e603d495a8a03180e026c03e82a11b1a08ac22f82670d3e07e266eca57182e2a6c11a8205082a27a447987990b5e2a04366818508d633744804f57855a1b147ab511f8b5e08bc36751058a32148c9044d018d6e340287ac52b0a5e1f2a7afc7071ebe46a27dec6290a623c12595c6c30b4a086432890f4964714645958ff892a7131491147718d6e39b22b8d089223d159603a853fa35204321e6ca75127e21d450142d5a572043215cc6b30ee20ae435e85650dda08ec78c9296857301ec2b286bd17661dc424e86b30dda4a5c2e1919d259606d415c870105aa14fc086821b1a6a294c4e489e5142e27fc8a18017014a441441b8d8485ab1dc42b286bd17661acc94b85c305720b548ce81b50e02472c376849d1d4e15f41e684bf0ec20a2c2b88a8913fe04341368c2b04362a2c50b85f719aa254c38a45718ee215948ce92cb16450b5615c8701233a159435981b525961af494b85c30ee21bb424e816b021a086c52989c913ca285c4ff9143002e02940688fbd0fe50ae68ce87710d7a159435986ed05aa42242b882b923ce0b8412e51e7a33a0b5484485710662073415c87710d7a0d4403d82f304f6043c13242d5a3961dc435e85650d661bb424e8bb30eb648344d282d5079915c62b286b3233a06d435e91cb25961dc4376821b252e170c24e8bb300f6145c844853f151e2a2c157875d039a15c48f3816b14a627244f28a171a6a005c0528f7519c9479e03d82f30b06099c25f8a53151227244f28a171a6a17dc00b80a5220a247438a4571880e15c488e82f2a3971bf48e5519d8ee2159424e8a40a327284c2658a10a317099c136825d021943c60e7918a99671c04659875b05724222875c6f521e2216c8ce80548dcf03842bb45658dce1592871cc51080d15962b290e3055a2902871ca1721c604342b2828b08d211cc23b8a5314c627244f280a503de005c1118ae110821fe4067808913fd438e2b282a721c629022b2c46908ee1dc4875870121c648342b28701241a145c8c986b3204a2a3a8c9c7371c721c2c03d89ff14c627245d28c7f1122301c6c99321148143ae234847700f6043487586e7239a27fc8c989c8a39b27fc53891b794c626044e446e788e61dc43738d02a2374afc4dc822313e11b9e37386bd1dc143ae8758a8f0dea231c52050eb8e6e11a471c84770d7a43ac37a8a6b13a2446c50f85b50b420c7c64b889d174e4cea88dc6bd042601ec88d50eb8ee243aa8c9c22913c944fe4e2808914bd446e10d823703cd43ae84690892419438e3b8870121c6479c8444fc39232249c70f87bc9637131420a8fc30bae2c6a855c2370d8242aa852c78708d2030284fc4150a5e028c22f509589962bc283bc4bf0af5092e28c84c5120624044858b6b180e356c38981b3114e105422f930f0aba49344548495028201cc3dd824b214938962688e24a00f2e846cb4fc7881e31b2727c4151c9d3ea61fd868a9f0b1dd4380858b21121d6a697c17d0f1a1a04200922a8a8315046974f21966632da74fc6d11c332d04832468b8eee1a2a679ccf3179535c62e684929a331e3486e90071a3134be15890d89a33437402a81e10d21316e23a9076986314dc6b84bb18f1230c475c4b87a1121d82561c7770c7a0a9c3e4490d8926175c45448119232244c5cd8b3f0da21cfc53b851d15051fa635f84b90d7a2a445478ba5232214ec69946f182fa204236fd11b2326422231dc7810dbd085e37b8b70838b085c10940a78d6e27cc0e28a25247a28d40538ac312062dac3898273168e3f2c68c893b130e257c2068cd319d63f1a053d23d13e628d468c81c5144a)))) (q (q (q (ReplayFast.packedGroup 6 0x23c65f286cc91df16dc062475396f61d4a3cac00310351d4e382872b15aa1cba36bc6b7204912c63d387bf10061e8c17d8c9a894b39343898aa481a7047409080d2888b45ac51b428593321cea060c0970d66111406082d505d6007404b85c30d660a7c25282850a9a398464084b114ce3814532454d8f1640b2258c99f1cc2153439d44a581820b54175801d0b860a7c14280c1012e12943c58c8105aa0bac258829e8a9b249c4928d8716d6199c6a883cd150112c67309205124e24946c38b6b0cce45f46a8893f18fe299a252c0c105aa0bac00e829f133e025c2e186b3165e0a1425289f913f623c426588ee894b030c086877b142d0b5604b86b305aa111625c91a9088a043216ac2d5012e1acc35f84450dae0432222c075200a40b216ac5c30d660a7c0c0853f0e0a05de8f7810c812f111400e80c10b860a7c04b82d523520a140bb8a0313f227ec4788a01202e0d2e5cc8d94850b29e454e8a97202e249c6c38c0b1976468c70b8c8106120c7c7f74177948a363c51e8a3b137e290c63f8ad7202d025e2a686c1088a03042e186b30ea612e48d48703016e19a4142864f012e17c418b8db51b8a00d425884a50696192c09d8d2502ee4c523a9c29f1c6e1534359842124c5153622280c10b861acc14f89f5047a030c08691a90a9a1c1429f81810d7e340c97b87948a9b0304222823d003a0a7c2a684731e6229022a6c99f0b8632045248dd71cc23dbc49389251b0e302c5b5891b1d46354453f44e387fa0c5c1b14445888a030417586b30d7e0b548d486d6888b030417585c30d66060425c82d50b2e1c1422240c1853e1acc2e1875309c61bec41c899f093a15341968e6101822e44837894512d229bc53089c713fa419477d84c9124e027c6c38c0b19062062837ca3b098228f2060c753093a1acc2e184e30df620e42a6832d20de479451d8c17098229cc06089faa3cb305c53f91e514c141be24e854d0d66170c3a984e30df620e460b832d20de28ec53f91e5818227f241cc611107141be23c8753093a39842a685c3053e3dbc493892b1b0e302c6ad8a3b1ee7334c1848559251a3192744c92b1ab6249c6058d8719a62e0c83786e31f963a125c8ce611bae00745c88a6f14c2271c4fe906515ae31fa5c8c73b15ae246e39d89271256302c6ad855908b60f7418f835d061210a451d454d89c612743a985c30d660a7c3bf8df71c0609f48d891b5165e2af414584bf0266267c6eb8e610e863694493892b0476361c41f8d5b06561fac2ac83dd0a9a27e432b89c28a9b007466983090a9a0d8a3f5cb9114c1138e66e849d8efa138c24e4753853e30f4744458d8dee184429fc597088b0c5c6e0429f8a7e3dcc2e186b3088a163414f91b48b1b3dcc2e186b30a7e11142c68597062e246c8ea89ef154a054c504875313a608a47da810d23521c146e04753888a47542e186b30b2e0c5c3a98a4b1b821aa498f458d92363dcc29f844523aa29b43598a870bea163430880b70fd62a9428a89d3131a24646c38bdf141147562e18f2b0c2208c229fca0907962a943598f73123627bc52591d5037a3d142368a21257e274c536815303d202245d18f911cc209b429f51d58b8a1e248f251cb89721ca414751bd8e0602dc9668fd4a2d7355c50450f3847a340a48dc91b1ee74c345484efd8d7e3b062398bb29b8317b42f883d306f93136061810c95db43b412e449d948211cc24e487b80a6013c2a742eb85d6108c43d8dc105d621ec2228ec10846170c3598aed258212e4537852318993b0622282eb084621ec51e8e89a35238de8ea810c9b8329e48d480bc85d7170c6e08e89258228ec23c85c3258200bc22285c313ea030c08690c904621ab41758e371fa62902744cf2b14c137062228c1701e21544795875314d6297c53285f71d5121ee22286b310f6154428e87eb151e31362e186b3240a3294492487b888a305c43d8c4d198f132c6e08d50989b170c54292c1149121ee2e18a7f2582290a3a9c6cb097246a43a947e9805e28e2060c0c10efe29042228423051e1ac435f80c31d820432060c6b1018229447b98a7c81833bb4222828f0d621fa428e80c111222cfc66647e9949e3bf497940c19d121114078840f0a3a13043f480c104361cec4938925107e229c8f8849509260d9c1b68bbf19a62e0c0388e848fd31304222851d08f22c2c8de8963189a283a222c44515322a7c55285f7198e21ec54887e90b6a0cb4770487b90f6246c52e4cc7998e21ea48dca4b0f164bc243dca99153e2a942fb887b123623b407890f314ba38cc2d689eea1e728245528a99153e17dc43d89191b0e3cac3f48f2b02a6292c98f84a89e57151458b8897263e1e52719ca9f195a2a1a222c4451e5521ee7198a6d10f6331e2348a4b0f161274548487b9c6629b47958cc7112e29744e98a99153e2a942fb8a87136625440788a0916fe389c38784d9005a21a44f783ed0b5a005c656887b1c51331e7198cc69e572a4453685b51e55435e051809f15613cae52586bf0efe21cc7704b3581362cd2760c6fb1a1138ce7198aa5088b11145254e3395322a7c2fb870b08461c3c2658a7b235243ca6c4c78b1a05351e87482129a4321941884897803a225a3ffcc650ffe227266ac2391c6510ee11d8e3281e3188407886bf08761672078c99f1b122a4431080f1151e) (ReplayFast.packedGroup 6 0x1f7c326492380de1094091839700161e9c3f0864d8c9a023a3a8cfc1011d19361168af88a17129412280c5006219848a54031974e00c42858e651605142e60d80c5254e00c628580c5094a00c43528917151900c60628031094a2a6c285877916d609b4385824518361d4454a86fd181e287410f89cf12460abc94490890c9a336c2f985f50c261c5425f8d309247086c3bc818505e244741438139124642245c3857f0afa193423a8406924726c496e8a1c8ea3086c3bc807b16d61c2c2fb8a8d0e2a245c25f921d0d5a2be44e781851b2e11ac3a892870899145637e87790d86191c15e415380622dac1368e131b8e306a018cba70a2a2dac0a9826d0e2612fc285807b018a2e9c90e8b030eea086c0188a1d043e273c0c28d97023642220a9c92316d609b438988ff072e17d403d82cb03d624f44b08a3d115226640a98cdb1485054e2ff8152933318f4520492380f6105451e491b83062f82478d26f17c1219e3518fec90c725c44a68ab0857b0af43ae481f8a823462334c6c5055a300c3b08643243114561a08b0282a7212c78585d302a5142e03d8b6b04da1c4c0628e5d094b306c1a0c22b018d054e7588254818b12940a98b6b1aae142c1a08a1304da1294062829f05722e9c3858c8108e2271410f8d848a171294062829f05720d045d3870b1d76320426284710a290d06252829f018a2dac136870b05720d042858713190211c489d8c1a8a172dac156877305721b043898e1312463e3c37e84858eba2d9c3268c1086830ae436086b3174e2dac1a085bf0ede4b84375434195020d0453a40c58d662e9c24280c525c21bba062c669094a2dac136870b0b6a0a7c06287130572142c51f46ff85e607947178053009e1bfa334cba70d66129414f92e11af9121624284a5818612940138469174e1e1c2df92e28a37446c4eb821f136d145650a851b138d12965d38b6b04da07ac25284b90d7e1454334881f1f46218c3598a811c2623fc53f85f50e063f542f88201063a4c7c57248638f1206f46818a15047648ba40fc515094a1cdc13684b9174e09146c2821b1a061e248c0466b8d7e1acc2a693088cd314543c584a509722e9c9708d028a2b12945b5870b048a3f3c51d84b90d7e2e9c5b5826d03d61acc28a8a4511fe384c2fa8a431faa1c0c2f88d85063a086c97b45158f0e3ae4910821b18b226fa252cb6b0e1612946c78d56894b2dac28a8ba725c236242528a708a2b1c2c6408d56894b2e9c12284a5147614542df81bd1422413c53092c11386146e10f8b028a2b1cdc8c044a596d609b47e042cb93160b2c4c984a513562e9c28d85151605146e25289ab0596264c5b589a70a36260c5d38b03043a25ea28dc6b504da06544cd8b3b1c26265c78189a28a2b14544d980270f1206544c18e99043e25da28acdd912ee08a44bd44a5974e2c0c115897a85972dac1658d56888b00ec01c8037004a008401186a30d4a0d4468c89548597108c5d384d50996266c4cb8c37059626ac25c86bf1fca02244bb84771766030a165c97b16d6132c61b88ff0d9600e401b802110962e9c13681eb0456007c0fe915317f2020c21281011152200c40f82ca882301ec4b342fd85fa3e521f2c7851e290efe17f849318ca0e1c1dc83458622218c19242a3a1fa1c3a062c07b053e03120a9c07b053d051614f89ef04562a8a08ec3e50a361562071c0e30bea04740a285131521051608e8aa501c6457c54f8a4b154629b40a9832d154a180c30089b312a228241518145154a180c3008a87154629b4504815312a226cc19682a3077e23c4480890b180e356c93242a398f20224116890315be2d1c1a28410828b28245438a6d02a62a9430185f70c0217d44d98951077e1eec3fe887f028a12945a38b6b114e11146ab86690a2a266415192428a2b29b45528a7b0a2a3edc28d8c9b08520bec1b84669854a4c1c73044a59176240c2b1866b0d990efe1a2890311e10d165b58cec828b1e9c0a28bdc823b2a8c5438a5d153e161c484887907da16a40718aa522be0d1418483471216356c3018601136625441df870d1a22158c0a2811d0f4e203c48d8170877f2a7c5528aa314ba161c4818b6b077e054c38943bf954a038c8af8a9f154629742c3890316d612941a285a90636292c5518a0922ba41049248a20868b2a8c52e85a9154a180c30085f5068a1c3472681530d76107c2cb80c50cd228848208a08868b2a1c5518a5d0b0e242c6ad890910f21ebc4818b6b07da16a455289b312a234442b181450e2604743df87a710ce203c0b88ad714da16a44d9895112ea27bc00b9061068a0efc7644ad792a2108c714891b802e27ba071ca9f01c62a9448d8aa2933301541bd90868a97152c50448ef91de08c2071c9991c9a054c35d80e314ba23bc6f680b71b06054c35d8999097e393420f844901c629742378f1b073e2b5c7f08e7095af3e7c7264385870a1524259499f8d9a039e59e867481c7054c4cc8e4d150e1e3c5258a9f154616a455286bb097e107c22486cd121223b465583ed1e36136426d84d503a62a8c54f85a90d9a242443c890316d62a944d989510e2227bc13381af0f7e219c714801713a6039c07182f693332a8c54f8a87061226640a98591063229742d483ed0d9a242447688791c660cf418f86210b3e2a424cccaa515462a7c48dcc8f1736)) (q (ReplayFast.packedGroup 6 0x25a49598ed3061201f4292834310fa1fec067821b23391496292803e8b1f256c00a864b0026382c4ae858f12d206544b0458f802a004423188a110f200fc196867088bb00fc1968011002a01ec15c896712d210542c7845d114221e4338cea50a4b16b44ac403f92d6004400a896f079625cc01f897500f6259c20a858f08ba22744b08ac312b603144af403f8c9625ac4b78dd512d20f2c4b985b90022005429184631bc2227460588bd1da214944ab802116d60f2c4b9896b007e004c01e892f002a256c0628e0b021a215c3898f5f098a259a325c64b12ae25ac35985b512c208ec02d92c112de25a41f68670882310444ba467192d616d435989650d7e3fd493a897312ea1354757464d91761562325c32d12d602e4325821b1e62340c23e878b12c1192e4b2895b081a003c0088089019e1fc4603881c8bdf25642cac22b12b5163e2968519053e0ae44b4458b8d6e46d22b8c6b92151149635a84711dd62582289c6cf19d2207227ec49504921cfa227c5bb0d86310a222ce7713f9109637b860d0f06323458c8c27073a344a1a4cfcb01523c62165ca75079629da103c88506e1006e0108e17113a2d1c5b58fc11b2a15546a28e5880130084004844f00350086010897a83eb1b0c01d40ef8c42265406dc51716661cea02fc617184e3dfa02ec4fd07bd016623586bb20b500ee38087751f0a162c3218570807309f435486a300ce00de941872c804b1aac351846b21fe4342011c51d2409008601b8039004600ec010802500b2255202dc7891d71016602d89ab00b24c3202dc059131e16bc326405980b2016c6e789ab00ba1b0c36389b3130608943688901167e46cc31090dd0e7a2acc832828b130e07d44cb405d80b22c2202dc5b700b63bfc4d5405b934e16dc2d086c713060894212405981b6008c01d80250072008401b80ef12da017402f832700b2269c103805b135616ac1a488eb0d9a19cc48486230f5e26cc36182ca80b7264c4d3805d00b6017c06080f10e6e0ae461b899b098214642ad88bd117e361c4768cd306122f04327420780b2269c077805d00be144c2fa8f25040e26ac0788873119a0cd46dd821b0d5a107c338899711d6239c4bf8833167e324483289b30ece1d348c589ae840f144c2fa8059134e0c9c011803b004a00e4010803701de25b402e805f0b56081c165881711d619d2165cf9d043608944c18d471315081e28985f5134e017435586c3222226cc4cd85231bcd0166193831f01b603bc14d837f00b21aac35486bf0d861b1c4d589b31306089416581371326444410391ae8597145c2968523132e14944cd40598b6e036c02c89ab1dfa0f2c4cd89af0332264c2ce84d5081a188431e8cf11365066643983350cee144a02cc0590332308c4d941998332119c237899b12ee148c74e822f040f2ed4368419997ea107c4cb897f170a08ac073c6211d3d01664c9897f081a0c7c02e805904563b3c48489010f5e2cfc603819908c2026c5c28c230c4226cc39e828b040e08644c140db804600ec0128039004200dc077896d0d461acc35b858f0d7626ac4d7897f132608ac0738ecf134e240c48489010f5e301c7ce85af131e168416589870d4e1a8c18f832718ca145c06d8445132d036e06d8fd6888b31945b584cb1c96146438789b31336262c2fa844481cf017402f85ab0bee039a247c3350c8e4752073c0e711a103be077898a85ab182c31a85ef0b2903be4bf848f01de0b544d3860b0c6a16566aa8fd885ab25fc07786f3135e123c02e805f0e5226ac35986bf1faa17d42ce908f0c42192c2f380550ce223a45b580c50e22261c133926c81df16542c986f3135e123c2f789a70e5226ac35f87dd00f61c0c07785f10ea2107c16a831c8ea334b43a847dd8fba17b42f8864920b91f7637e8705053e1d4606189868e5308ac21245ef8c6a17b46e285ef0d520e6c6f48f3e884b16ac21288d08de7123c35b91b513161dfc3c189ab134e16ac326c97f0456109436740978d6e46d437b86bf07961d9c41c8c01012e1ca2247c5b7131e16d44d585a712fe08ac4d58d39084b24243d78f9c84671cf439d81510a6a08045579065132d0806832896683b73df40ed40efa63a28dc14f8aa313de03bc54f85ab2131040633786f3106903be05b9048819702dc477408f8d76470c5f0406f9672447a018c0eb01de11d4479401f974e07ac13682010016361428582cb10962dac47f8713072e048c037808f0f4e406440187e1003e08b445485d3049e09540a4806b0ea2040200fc2cb0a162dac136871311fe0e5c5d381eb0402002c091808f203201bc01880c510962a8c00f8a1d11520a44065401f818a09b45d38d85003e2be44e7401f8172081401880c515462dac136871311fe0e5c5d381eb0402002c09182cb011e2b24422850b203201bc6c2823316d623fc062884b03d622a400f80cb8ba6454a047cba703d609b41008b6b0e26048c47f8d850062031442581ad019609540a4806b011e132c7e681011002211c2528aa30522123a047cba704da36141a08ba703d609b4100884b16d623fc0d6825500d6032c38981231b0a00c40628aa30522109404787dd108a123e00f8232884b03145d3826d15f23612037cba703d609b41008b6b0e26048c47f8d85018a0b2c425842500de248c0d680cb04aa052424781011002) (ReplayFast.packedGroup 6 0x1f8a3bdcfb912c6105476681e90d7a02642b080211cc20a7c35f8c810ef6251c53e8a6314a6259466f834911d6334c0bb82ff1b6e478401e8c0b1eaa1f8a01ec8bd00791dee01080990ac232047dc8963082a3b3435e8e61053e1afc3c38f450fd6413c3bd810c8a7f060429f4965882a39fc45488870532227445d89251a1e00f24b1c0990d7e29c2103c8a716d632046a8870f0e26125424986030c02045c18083b9005a081a49fcf2b01811f8e3d1874c8ac315841e247298f4a200a2b0c6a30efe0f2c394856110ee03c2394c77f1d9a1af414f828b052200e408645618d7a02640108e611d9a0a7c3a1892718161ca425785608e531dfc35f8a6316f61ca22b0c77f0e5212fc2b047298d521a8c8f14561879624fc35e80990042398414f86bf14fa27fc394895a80431aa41e288c70d7a02641e280211d9a1afc2b089ff13ca115e10e8a71053e298c5d28cdf1392115c4488899180e1ecc805809b15c6328a22bc23b151e298c538878b1f6e01f422b92fb11e51e1e35e80c08d831d8c0f1453b8dba078a010c0210b7e429410d85450d7a02643c384691d9a0a7c36086bf0d5229c429d8a53082a15845208e9913922794052801720161b9c90188a502d60434421805d2102322457043a98d561a8c5d083a90069008635f80211481058e03f87a28043008407884690d7a0264766829f0d821afc2a288f302c6040653889c9014a3bea010c7e30d7a02642348ecd053e1b0435f854511e6058c538853b139234d4052900b2406302c08689272609003e00780210201218e010886292c3008480c495f804239f2258c00f004212c24aec00f004243d24adc00f1d112566010912292af003c0109094925f003c01090d69247003c0108fc2920f003c0108eb68bc7008400785e291ff00840078dcc91df003c0108c0491d7003c89c48e9801e008457843e1801e0f82473c00f0042241a471c021001e354a467c021001e456242ac02110a92316010800f237111ee007802108f522fe010899c916b008446243c380420f0a450c00f194d21f60078e8490af00845634847804222d2422c00f19852106010800f11c5094e010800f04a520e6010800f1c8d20d600780211d61207600780212205205e00780211e750376010800f01b909de01082768fe3003c7494119801e008408c441b801e106a246c00f09191f7e0108bd68fbb003c0108b108f97003c0108e6e8f8f003c01090508f8700840078ec48f83008460947bf801e008481a47bd801e25e23ddc00f1cad1ea60078ed4800f003c00347a5801e1e923cfc00f0f3d1e9e010800f18191e8e00787a28ec7003c5624751801e0084557474d801e00843e546dd8042003c3e346d9801e00843d44671801e00843e04047801e0084023465580421e9a325c0210f8500b6010802c873f00843df435380422b220f1c0210f7505de0078e448253008400787bc8193003c0108c5481331afc35180990d52078c959864b0192445c2348ed302521aac35192768193078c1a986a30d7e192c35591bf01324acc76986bd053e1aa4064831b0e9217b432e8dcb02ed0d4e35f86a301324acc064831b0ce10b268828a3e83c71d3435f86a301321af414f86c10d521aac467839f0ea2164488b831b006a19540848107089a043436c86dd23de0d4c0f182c91c450e7e2c9874d0d7e1a8c04c88cf0d521aac78d844908e23f8425d8b79073e0dfa3a8c6ab0d461d8c2cb474d8d7e1a8c04c86ab016e233c7f486a9070a0de401a86bd19ba42ec08492ed25ad1ca64958d5b0de7342c54546718d521aac9088dc08c9713ac04c45ef8e0a421c1ce8dc08b2b11d47a6458f83e2291a292c4150a5a480a289d1ab1465117625f8d10866b17cc1e8929e82371ddc08d420180a645b47c5419d8316279201ec00f23c236e48a2401580422e0c6a282768027103c2608ade8023061462d400f88ba003c4b4801304022402007c0131202301c007833512d6004400a846717ea102c2304013807a1b444b8400f92c625644ad803d12e2004c00785af0456067459b8d3888bb00f42f7897088231e0c1818c2716f61cc21a1c5a919590cd64ac8961007a25c420889650686255c4ad83350ff2242c368434392d60d0c2d3803d12e216ac4b7895b0822117421d91f088bb259442088a3164110ee3638da717d1104601e859512e10d0e4b2803d12e210342ca8512866b003c0088574807f1b0c584403d807e25a401e8201980e0d0a01fc96b007e258c20882b912ea00f459f8ecb066a18841004411807a301c5908964807b25ac01f89630b7a1afc00780110fe2258401e847316d24b044ac895b1e9e25944ab92bf0ae900f64b0889112d600fc4b18969007a01ec3b9896712b621cc4b2887512ae0e3611d9206807b256c4b489750a4625844b5803f12c616f435f80150822259463288a5108600f47fa8b31043647c201ec02112ca224420692df12ea148c45c8913007a24bc00a897309aa3fdc67b8bdf207a1c4c2ae838d1a3510464b489750a4625ac01f89630b7a1afc00980150d6a21cc866846d08761dfc69289571c1625721a1c011002a118c7fc8523082100fe22e8975007e0cb4008801512b216b41a189690a463f7c75243438c9625ac1a189570d7e30ec4b0434388ba25d432586b512d61afc0078011002a163c296852312ce))) (q (q (ReplayFast.packedGroup 6 0x40048f086211db20c7c725801b113a1d44453898a8fb7103c5a38b6b114e33ac21487131aa20c2c090839f03c61e8c43f8f7a8efb08ec3b98d0314f9127635985c31552016c135c7eb1429092671f810c848f0bac93882eb15ae30f4165841505d612740868ad7048e0ae461e82cb07961ac479780f1053e4c342968a1705221d0c49382b9053e30f4165852d1596302c6c9424785d6043456b82b9187a1ac47978acb0efa0f2c11b8b2f032a16d416580f1053e298c4ff8eed13ca272401086cb03d608a43d8852d048e2b043a14247811214b41458293052a085404d900b168a326444e801704d209ac123824913ce23fc3ed4ad7879604344fa82b9159f030c14f4acb8efa1ac401084770dda08ec15c83cb053e314c71b449d893a0baa49fd1e10ea1223e315818b1a0d1d6e5d586dd1f351ce66798ec287df0fbc016888e85d70bac54746e9917a22e46058b3f1c2e4bd483242eb85d64c32247c0211e122da220ec021261212e2175c021091e3b042478a0705d6460c53586e9143e107489a8a491e8a27445658e971745123e20e80c105d71ba454785c3083a11b40cc88cd0c3208f424782ea8dd310745478a49046e06f446680c08c331acc2e185a300422e7449f45a380421e2c818441d8c32287c20e85a28c331acc7748aa914911216323859c85a70ae424282d28b4701ec77485a30572008435986e908da11e439c8c8114d627445d18a06880b10147c745a3a61a2a3a253cc2b224d10763b98a4881331864955405b888a107414f80991cc246a4086805b0185107602d89af013202dc2d182c90042145c03d87731e222c1c73a810d0eb6354448c8833088a09b40f58e11083a08ec4d1405b8132016c39b85651cc1016e16487890a2e016c14f40998592145c04c8e610ee6129c02dc05b1135129e16480991cc21dcc22280210a2e3c44086826d016e168c4d78e13123220cc777841d85921dcc681889a813301ec03a8099021902de16480210a2e3e3c730870325a2145c1648f8f1cc20084253841d0a2e0b247c78e61094e1c0c35980b70b6a165c2f880c1063926be8988a8092f70a2c12748f58106022c360441d8b721072169c02105a5226e2ab8a7c8eb7155c4f145a394fe155e2918519053e01ec16542d38e021d7c3ad82bb0c8625ea02dd0d900b62bd2031c0210b7a018a02dc6a50b72168c611805b05a6155a303c1b10c0d085e8588da1042e0f9435c89ae8aef36841f290b10d721bdc30885970636226c6e043a98e3e1c9435c84ff026a00d42bb83a5075202542bc815b026a00d490980df050623d46598afb16f92b261ff807d0d5a10e455a8267195e1b3a563c6b917012b1626d853a8f3b05044af461f8c521d42165c61f059628f43c4877301820b2c51e87730f1639843bf861f1902297c537878914ea29e43598a4f14e2342c2da8d408c3f3cd430f479b804234b230fc2cb147a1dfc3c587890ee63cac8538a7086bf165c1b1835f18a2187a1afc59706c60d7c309879c8cff170c236899485970b2c51e466b982222da242c2b7218205943cd440580421bf415c82ad09090b2e538930d059600843598b170cfe170c52f89c5155227ec509851b0cd61bd47d7851714e2311c202466b83d2297c15c802114f232044498ba304da145c788810c859729c43658a770d6616d46818b2f047627ec50989c50cd601d408682cb261a2c5c52f8c811cc22e8a4d9c6f505720f2c1568992859729dc35882cb14de1c746fb89fb053e17d4701828b0542284c4d98a731dba249c494883f11da2b145278cd913c12b1653b8021169e195c4e249b38d6221da37fc053009e1522099c6f50eda1cb43978a8d122e26cc55e813315621d6437f4ab18d86430c2a48aaf87aa40fa4d9c6c3177a4a243af49b1984e41a24d7cb7b22510b562d982d492d700cc4b549ab914e22724d3cc272621104630b8410934b069c0d288fe9347271428c89c6933b145c25a8e6093371dfc747499983161f8a4cbc02d10d1265618c8ace93270084962498f90fe078a46ec0211ae9181e32588dd0c0d216e01082b91be61d9c1e5897b134a216a4c5c149092923de3b682ad106243bc47b88b6930f026c18f87471655260e1db88fe92ff0664770497b8042152402a917724190ffe5bd844a862b141c30d831507fd25e63638ee092ef00842348bb2891f00842478b69149125d65428a8f202218f418f910692e720d412b4971800611424b7c6fd0be125ae18d8969812a11424b3c0c9049d2596049813a92c7069c49748eb81e223aa499c2732081049609287c091d7496454a40998d76107c38380990d5d1dee8d38c708d7f091451986bf0ef628ca3c3c1770e7d1dee35b87070ef6352c994477b8e0e4c6a35fc27d148d1af63bb82ad0ec115862ff85fd03c5131e541912d0a3201ec53b441b8936125c20d84c7073d15160978093048236921e2ce6313d64a6c50e40398eda0a9c01c4021878a158435f8021151d0f8623684711382271c49983e080433ee44b184150d7a02640108e611d9a0a7c35f86a914fa1314827810d0a8a3d1c67245458d7a0a7c01086bf14fa258c4a3877b1f7202647308ecd07c2151452943e1898a1e1c44e8c0b16d622f4493871312a60f823c3c4c5082a063c7aa8ff91d5a1e1c492892b16d6356c71389531dea3dc23c3c0a923c2) (ReplayFast.packedGroup 6 0x10a4195830903d2193c65285f5113a22ec27e8b62830f036402d80630036135494741138042407a06cc02f261a03643b9838c81b31acc01780210846036403d8d0881b3016c00d802f261a16f423c8113182e01ec165870123b2159203bc23b24e9018e03b80d9047200bc031865113224b62031c0d9047201dc681802f032e0ab403b80d9047242d400d84d50ede061c48e8d5b01b200bc3b78c17003601dc02d84d51a160afc15680631471065e03b82e701b1061e074918e81b3006c26a802f00ee108c06c818700f60b2c7e082670e42476a0c3c91d1ab6108c017807701b201ec165801b0e1616d40c3832d0dc211f40898a44830f108c017807701b2006c26a891d1ab6016c03d82cb081e244c42f84930ab20ec448c8d8708520bec1c383330cc20f3206cc021055a08dc3b981b505a611f42de927480ef01dc12686e5005e0364211847d21560cb402d807b0596006c26a8021032e3f048ed8267056e061c5c9424d805e0364211807708fa42ac03d870b0b9a086c24e81e70e020adc1268992832f103c26a89191226361c42f87d1085610a4249849500d60e1c0cb45cd8d660364211807708fa00842e186ea81b301dc017823908f21734333826714720ab43b982f101b22d9a333c5cd0172016c102802f00f60b2c207801b09aa108c3858fc11a5224644898d8718161d2c42f84291ece4024249838705f605040568d210fcd173602d802f00f60b2c00d86670b9a13548928d0a8ccf016c017807b0596006c26a84230e16199c60b8d0b117a22ec6c3874b16d61f444c681b30fb5199e33085cd8d66008411c8c170ede3daa2b2c40f09aa3f0448c8913123a361c42f8d5b0fa210ac2148493092a418c685806b032f0bec43e407780ee065c133802f036a016c03d82cb081e006c26a85cd11760f34448885f0ac91736133807b0596229c2b2c49501ee2e4c8ec43cd80b600bc03d82cb003613545228d0b13ea21d43f489be80ef065c01781b500b601ec165840f003613547e08919122624746c38c0b10be356c24a8a451a160f34430807700b6006c5c18ff70dc6418c43e43cd832e00bc0da807b05963f0448e8d5b0036016c26a8a451a1624646058d87079a13f66328b8313122ea21e6c9f70b863dca0dac021055a08dc3b981b505a7219c3528c8508a5065e0cb802e849b1dbc169402f805e13f40de84230aca24f400d829f09aa103c28e83cd048a173459f885f0e7e1cec8f08e1d092612541de80fd049a1d4443083050f3d173600d84d51226476a1e6c01b053e147420784fd040a135412489f50036135414f89130e1e108c38981b31172224428e840f127a1acc017866109fa008443a901b1c4e08e497f8a3919d623a42ae89251fce257a124cb3f10be1cfc39d91e1092612540a483bd11dd00be27e801b053e108c26a805b0b9a12e41658dd70de60924493892519ba361c5b588a7079a1c4c84584950cfa099c07b802f04be1c143334249803613f402d85cd0de6108c25c8dd7053e135490289ff0efa1c4c7d1826704911df621184b9123224746c38d5b079a342c529802f1ded1bce00d84d5053e108c02d85cd0516453c25c89271b0e0f34060867d9256356c685895b13ed1736211802101824c2227ec42309fa15962b282ca89fb1acc00d84d5081e13f42e685b519f5173600d84d5053e13f44928b6b0e1e147420788a709260e2c38981b3092a045c4958d5b0b9a19f400682fb005a21a437983108cfb13f44938d870036103c26a84288b9b13f44938d87124a103c00d84d5085216fc26a8b6b0e1e17d474344fd80360a7c28e840f090e108c27e85cd0efa29043f9823b0cf91df614f9205260a46922e6c01b053e147401085b51e011716035811501fd13f614f851d081e13544488d8710be246438787130366125408b85f509260e2c1b2873f0e76478427e81490c4217341de810d1a3a25b229fcb8f0ea109ae0448956818b26e44f88ca5113a12ba00dc4230036031413580c0893b01ec2e186b30dfa14fa135c26b0efa28fa135c07b0596103c2118b070036127451f40c580361fac06286b3084612e4583805b0036171451f8e8d0f122cbc13547eb9e8a28fa173c23925b1044e31e8c6b1b51031651f8423018a2c1c1658e8d00b6006c7a28ae50fd63edc50a8891046e2ec4603829f1c96044c80540c588463a3402d801b235204344fe80c5113a28fc7b38c650227026c18f80211e8a271c6728a15046e392410a82ab21b9006e1738a3f022608ec21186b30efa0a7c3f98a8100360b2c8de8a7c8fe71acc01087f285cf28fc089823b00421acc17387f38f123daa173c113147e1df414f842300b629fc54085f700363334165892523522dac8cf411393fa108c4e38a3f14a20b9c4c5829f15820b2c8d4810d04da03143f9883d022606f450a411388460b2c8d49251021a022410f892101423b0c41788491b86278c61a8113209605cc5c7880a958328fc17389c701123edc44c81bd0f6649ec50a498b85ce108c23e819685cf271c0448423147e00844c58ac100f61dcc1658b071f6e224444c885f0f662b2c0869317054e3c4450a851705ce2482565c26d03d64bba560ca8108460a7c00d82cb235231324c5c423081e0b2c03d91a9189a0a7a0cbc6b325a9006e79c86b30996103c528894500b6065c53e8cfb20ca)) (q (ReplayFast.packedGroup 6 0x37f40f48aab03fd0aee3688e311206099c5b5825d1191094e1e28a1f1542281c4f681e91ccd056621a843900fa1aec18c85b700f20b141e286ad046217d47408af7039e05641b1801d057e024c3ab8b550cb60ac415d8a4905660c4a0acc15902be43c403e8621078a17d41ee8c510cf210243a4857d04c60ba461582c319a202f48a59157216627bc12989d883130b142db8af702b201e40e790b90d760c6411886af222243242f3874f08de196c1818be10cee19ec0c484510e920bdc2c74189827206242c742558b6e071636381c484a7030c4ea420f9216356c0f38dff11dd00f65cd81e7007907ce38386bb1e360c6c460419780c22874480819708f2283a0cbc90100c2287423781f3137500fe0308a1d032e11bc23389bb007e24040f9403f942a01ec5098c0720220c7c01f8a1683e73e9c4eb4197832e07cc3108e0f142d07ce24e846b03e6301c27441f3893a065c3ba807b188a11ac4dd82bd1432284c49c909f04aa083c1ab811109d2212442f8a170c7a07d450581f3143e2f3c2b841f381f213441388499092a0db41b585170ec20a2c128825303e6069c3f1420f80f63114274807b14260d9c49c88d510be285c0fa8a0b041e287c26785fd092612642f085dd0a5603f40d385850fc5095603d8c45142613a446a8849142e1b0c31e81f51416069412a8a1f212e146c58a826712f509560d285ff04de177c2f0869d04aa12446b5910686af1274235835709d324044dd8a0f00c2287488f89d686af24e432a88b3032e01ec24e8c450aa2284c15e8a190846212442f8a170d8607d450583571ac22c5438590970a36145c14584e904ce259a1abc197093a018450e8a1703ea282c2358a1f06ae394c0308a1d0d9e240c25289f086af283c0308a1d0b5e275a0cbc49d141e0af450c8061143a286c2d48565143e17dc50b86cd12062dac0cb870106ad16d663e86270ea1065e36185b5221a065a2dac6c30ca2194c02a83511419159624e92cb1419129e8469088893b018424182bd14321f1403d8c45142a12744eb8a0f00f6284c4858d5b1dea240460384a71ff1146e06c8c2a894f283c50686bb1216356c4818ba7017201ec5098061143a24e41258a1f0eda44549408a1b13e2282c83a8bf71e661e72125c903114e2dac2628de523e6092a24eca0f00c2287423cc9d70b5e1b3215ec2bd13ad0cae2628d10857b1bf431b807b1426018450e8a1b0b560af42fa8611143e1b344818b6b1bca285450b851514190af67ae8a16832f0af45064113a2b6216a030ca1700c2065c089854d2619065e506819700f6284c23c89bb142a275c030832b1422006c50f871d13e2446c253432b8ee635ca0cbc479093a287c0cb850b2619065e3e28a1124aa283461e8a1324d2288423c8075032e0caa285c8cd1eea21ca24ec49d0cc2006c5088479112e4c3224ec02114360f2c2dc8a1f003625fc50841138b6a11e4123801b142211a408980618d961ad4030801b142111e623c85b5142d11e624e84710d6a008423c86ee893b11e4508801b143e00847ad8a0f093a1d9c5108a172396006c1238a15143e0f2c50d8a1324d21ba4671449d88f2340c50b44798476283223bc8bd1232249c6dc85590e1e1c4c3d4839104ed05e65508a1f02f22742239d1071519114e36284531061115e44387a681b32dec80a4001800a000406c441d859629dc52f8089168e08b45d3842b003e28a493d8203232628f413382a10e1602e45d288b72046096a1e6cebd173d0ec65d38a5f059629dc044822d126106862d581a0871b08bc7b043879206142c06e89fa80771a8c01d43338eea078433d8b86862b0abc158831500aa060c16c83fb17c21a2a18ac2af056201541fd90890eea15fc5d089e505722a341568a17044a0abc158805507f61dd484485810afe0a9c516807b09162a3c4ff801f239a240c23a8d3914a50b9e0f483b685a7011c41642c18806119c3c084ff0b060b0435c863b030600d461f8314857f2af404983fe849b170418c846708063e0a11cca8f14fa08e46f2424998f208b4481890b1c623c845b58e2b1ab609cc317862d0c46061c422423992322e6c63c420786ce132424941e79216356c4808b3f246106d65a3869b14c610a421582fd061e23d20c3c4d922d105ee8f088ee818b1ad43cd408d9476006e359801a80ef05ec05780f2803702340628077261a27fc00d82b908461c2c50b89e503d2115c520408d811a16d44ff801b057202342da85bf018a2b3c0868187139211dc7fe8a40830f081416584cb081e006c15c829f004202e404489e50452061c11b8bc501363c64215408d803602346308205018a44ec4fa81878596132c207801b05720a7c0c389bf0a5a31fc0cbc2491121061e211870b048a079a062c07708461072046c78b165d01de211801b057200842398bb30181018e04687a50fc100be89389be8037018c062805b005e01ec165840f0036135421180210e16251c03b8a41263e294c68588bd1176302c1038c6480ef0314359802f182e16fc03b8a4081b3265c1884063818a27fc06c8063005e01ec165851b13020434380807b084600847c440d9939203160c3842300421acc0178773214616d406c805b00c601ec165840f0036135406281971122361c42f8919092a3f046ab80f704ce04348418882832f0314211840f09aa) (q (ReplayFast.packedGroup 6 0x145c5c64115856629ec14582cb14ee27ec16190e9142607a47968a29058a099c613840107fa29d452785a903f21b3c481890110962cfc55f8dc3029e3e345ca8c93022a14fc82542c58f0a0b44162823d847a29d2168c503074a1cc211ec617047a2a9a162c661080e29c483588c685870b2c53b83fb07f229d452785a90d9e240459f8edd1dad0ace12982a705620abc514805525961de41658a7713f629e4252890305660af434b85a70d9d0af61658a77025e29d2159c2cb14ee0fec1fc8a75213a293a13fc8c70df60ca2129c25304fe30ba154c6010a7509fe0e589fb059629dc1fd84030d1a1a1c4f08055149e2a9c15285af14f23efc514425384a630ba059c1e9059629dc4a18cf90e7e145c2bf8ba10da2297c481890116d62afc5bf8ced029e02ca129c2530396422428b828b14f61cfc5a0818c84a7278416c82db059629dc4fd857f091612fc53c8ecf12062dac38785f504931a3c11ec5b314e1083652f8197059629dc4a18dd719fe48ec0654201859629dc2d78188839b09640b941999f1a1b7445f4197859629dc4fd8193845627820c6c2cb14ee27840c6822b13f5063616586d114ed0626527803f14e105d60ba868f031218f4538418982ea1a6434781cd07b201540ad81670a2e188453d8d3704ce28f41658a7705e2086c3684175859629dc2d386cc82b30e3c09241578df61dac36289ad196609fc3af8653211104ce2d589e0825f23444f040ed8b5e2782072c7a5101d03864808c07121223b463e87351b5a201a06fca9100f629c206bc0ab0416054456840cb8da224045c580b3a4ba14ea024c03f065a29b471c8a2113a602945048089053e2a8c0f48e5317b62afc6038ab7041a0b9c974903908c205443a6881310de0c9417c818d0092064c8154079a1ba41c201fc5b7007e4324237846d22221aec18c82310bea0cb403c861706062f8430580cb016609046118f9901ae037c354870703123f5c2a3810504b604c40b440df81be1e5422840df9fc21d2413140d780ea45748e080ec8197095436385b7046201e45f0803f219211bc23686bb0632313c1218b851f32015487481750cee19ec826897105e501e62db803f219211bc23686bb063208c403c861d0c222af45bd84510e9204bc80980cb0d8e095435783d704861c6471d82a905e5032e2db803f219211b41188079157a0c6435d8b7b08a20f14308861d08de444406589f50f2e1b5c61580de8197090409787491fc22dec2a2871904c608048ae83c506fe0e144ce8ee51666243a03cc5b7007e4324237801d0d760c6411880791e4a4c4c4b440798b6e00fc864846d22220c6411886bb019601e42ce859f0d520c9c94f40798bce192435792e50b320d7201fc3190b6e08c4355841f00f2188406b8157007e0ffc2258ba11e4a0eac288864701c900fe0ab80e10d561aec2db80790c42168420f82310bea11b4237803f0c3a056450e89cf02660294935415988da119c2db86ab0b4203841e2846f063e107c2058249142a08f40cb4133948e309c099403f88da0f1423784670c420c7c20f86ad02b200fc57d819904ce09245508e5d140a3ed4523926d1465092620f840b0da22404603845b08c202944d14199883e102c0cc86d11c622404542823d980e4a720cccaa11cba3c1c50241598816139c22080e282af038406b86ab063216dc03c8621058a1ab411885f5065a185c31a830317c206646118fd701ca112c233846f09ce01d4076810504c6099413390810516292448a874081db28cc51b89f3146a28bc4de8a2b12760922072c6ad0bea12fc5d08003025a139c03a8263146e34cc51a40e181ae1aac18c85b700f20b1420f86ad046217d412a80e10c2e0c0c0cc8c231fae19dc33c867b02ae039422583631742000c00e807515da08d451982b31469039610d846708de01d412190e9245603b451a40e184aa086c06b86ab0b6e168418f82c5083e1ab411885f501c20074072846d08ce090c874821901623f4402781590c2223dc1eb415981da2a8453c8a850da233a480840ed857639745028fb51465039635d83190b6e0ffc2258ba106bd038612a80d70d560c642db80790c420b14356823119aa11bc11a83ff089612fc5d08f250006191c57680bd09ce038c8ec8d3681af1aac2db8079058a08c421a80e101ae039404991d116aa26445ea40e58b6e08c435586bb063201e421a80e101ae095421c807d0b420c7c16286ad0816007404a8fe106c604d41318f3701ca2374668824281cb086c2fa93130c8e03947a782eb021a1f3c4fa40e58436090c8a590e90432026c78e40e186322f8433c80931f05035e21a86ab063216dc356823101ae0afc30e850b003a3f845f183c502b2099446382d1185627d406fc07d229607fc5738ce681af10d403e85b70d760c6420f86ad0d5608c42fa80d706be00740728f5b012605645aa825281af10d42db8231057a0ae430c90b901be08f407280e101ae03b45aa42bd8d5616dc03c8e2f086a01f4162841f0d5a08c42fa83c502b20af406f861316aa49e43a48093025e3d0c12080bd05da36f44fa40df886a1aac35d83190b6e01e4162841f0462196c9898d8310f6025427180df1bbd0af603e85b70d760c6411885f5090a150c9898d83012a31441b180df04a642246ef4253878a094c15d8a1d153629dc5418a95140a) (ReplayFast.packedGroup 6 0x29d42fb8a73065208cc25f81dd08d615ec1248dc083bb08040998a7901de00c40768a750bee29cc194827f057a07748b242bd832e03b415e41dd94be137c01886211206240459f8c070e7a1cec0a880ed14ea180c2fb8a73046607741cc85f085670b2c53b89fb01da29d40cb83290c02180c2a88943138a0acc133908105820b0c52f8c79067e240c34f841c8587108c35d831b0f82165c2d38b05201d0b060cb82cb14ee0b045b786bb06361ed2160c9c5032e0b2c53b8a5f227e31e456f83b112050ace01880ed14ea17dc53983291c7e09fe796864914e109261cc908684671c1419442018bea03bc0998a7882eb0a2c76e413381da09fa077c0ed14ea0b2c53b80310c4227ec2a88133032e0b2c53b82a30d9e240c484890116d623b459f8b7f0e2209d415940ed806203b433c823314f2080425f88f1006203bc53d8645211103be01880ed046629e410084bf032e0b2c53b817501dd08ce33c867b0f1a186c5e78c270a0a060c17990e10afd08060cb80ed0bea0b2c56c8a7682eb246c076c78d13f60b2c53b80ed149e27841158249097e0b041008a5f1bae05d4616913f15bd05d61198a79006203b45278a710c7a29ec12484bf08061e3431085170e762d040ba42c1849212fc4fd82c312062e9c1688ba105810b461658a7713f603b452789e10456100c0188621247211d436f85171e0a29ea160ca5f059629dc4f0822b138a4984636424981da293c201878d26322714018862113f60b2c53b8a710c7a437453d817d0afe332463c4233859629dc4fd80ed149e278411584030f1a122c398931904ce09f414089c5058228a452f81eb1c222e9c48186cf0b4e2dda106c78d1c5a269a076c2cb14ee03b41068a7914e227ec3b88a290d6e0cb43c682cb14ee16cc208859713c208ac69c8903174e361413392ea841b0834539878d006218841658a7713f615444a1819714e218f42d98d1914f604f40be8f050d9e145c481890112162dac00f8b3f157e1fe43e98a29054a34bc2bf84bf05461c4c4f08ba10bfa099c13a8a5f06a60bc440581731f2e271411a8a13046608f60f48ca8841b00c431a8a70831b1c4c08ac2671c7d00c608a8a75031a29cc3058030831b0634018ca710062045453a824913c208f453c878d13f60b2c53b85b31a321a3c2018401149e00d42d78fbf14520416082825a831b00c408a8a750492278411e8a79032e1e341658a7713f6250c2fa8be10222060c179833314f608341008a5f081a063492e8e31120624041398b6b11ae2cfc603932503c60d4c3878c31102e1d4439d873d037e0b5a106c2cb14ee08f453c8031022a29d43c6824917c2060c179833314f61a1434385f513c2065c4fd86cf1f7e0a8c4818901145212fc5a38b6b167e301c2bf87d30a2e47845388253007e4c6410689c484a732fc12e4249847a29e408a8a7513f6092420090811452007c48182530587065c16586cf14ed094e08a8a750492100c52782cb01da29da124c23d14f2065c08a8a75059629dc4fd82490bea2f8413d8ccf1451092608a8a750f1a092211ec23d022b094c53c811505850b3e165819314ed0b0e514825314f219844fd80c3259629ea129c2cf04a507764a1860103c61f941a98ba7032e27ec2a884bf0f82108c1618cf923c2145c206841d138a1d149918763015a077452742c38ea218a411942b3859629dc0cb89430e761cf4159835305b222340228f7d0c710ace1658a7709ba0e3c52f866d05a229c2129c2cb14ee065c33089fb128629cc2fb82c305662434481890912022dac46b88ed167e2dfc7098d511dba333413a82d7037e0b6426e838f14be19b42d48a4f097e119c12942d982a2078c1a986dd105612341da90b303b50b5e2ef85e10b0a0e241dd898f06dd0b0e53985f7059629dc01889fb0566240c5b584a51c260fac6d181d484a729cc2fb82cb14ee094c33089fb0aa2250c159890d120624244808a7116d623b459f8d51199a145c2bd81850586108c4ac866d05a316a4162c03f149d0b0e4e28a5f081a1072129c661059629dc1ee825314f2065c1618a7b058a094c53c82cf858629ec159803112860e1c4da8a28858b29cc48685f721662782161c2cb14ee094c53c803113f61de41598903094a28a43e48a708567065c1614253a59629ec330827e822b1bec46340b38d8a43aa018c2cb14ee27ec0c989fb059629dc08a8a79006202cc53a83fb1e5a347c51440b380620f741658a77056629ec08a8a79051627ec4a18661057a240c4848901070e21e459f8abf14521cf476e873f172a0a84796862b14260fe40f4814f1926293c3a684590b521154332833d05fa2012018c0310566045453d825314ea02cc15e4031859629dc1598a7b022a29e414589fb12860b5c16e878d14ea0af44818901070e2e9c55f8a290542284c0f48c9301362384571803085870b2c0978a7681670b2c53b8a79051627ec4a18901070e2cfc55f8a29172a0a845098c9311c206140594253859629dc1598a7b022a29e4129828b13f6451c34b85f50b4e0a8c36784bf120624045b58b3f157e0fac39f82a10a2e284c2bf8c93030a238208ac253022a0b0c53a8617228d0b0e08a82b314f60a2c1658a7705860b2c53b82c5120204ba162cb3f1dba1cfc539851709161e14398857f03061852161c7850516309c16785030afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x356215ec27f0ece291a0cbc10d1465064e14f8aa282cf0db41b386c082bb372c2f885ed058e0f4c576412f98ba496a076c1ed0f4500c651e803114de0b2c53b89fb14e2064c53c819701da1b44481890916d6007c4768a29025e29cc0ae8a7b1b461b0c81782a70eca29d431085f706860b144c6415d859600c453b81970da2240459f873702ba39848f0415d806229bc165819314f229dc0cb8a710da2240c5b589fb025e389c4a18a73030e1f4c39b815d14ea0d4c4808b3f02ce04f470f8a13044b1b1c8724167859e149c3a8412f8062064c0b3812f1901059e53880ed13f6064c53c82cb14ee065c3688903003e28a40b3815d14ea18d45b58705199505760188e6103260b2c0188a77032e29c43688a6f14f6242c6ad8901167e05747f381e717ee0b14640415d859600c40c98a7914ee065c3688901167e29ec8f089fb12062dac5bf8a6f1c4e242c6ad894302ba1eec1a984d90ab1059e153910a82bb0b2c0188a77032e1b444808b3f14de29ec633893e81db0b2c0c98a79032e27ec53b82bd02c2059c3688903003e28a496b819314f20b2c53b89fb14e203b453d815d142600c40cb82bd0da2240c00f8a29158629d44f085ab12662e6c09e851714de250c53985f7044a36e440e83530c4e18943a840ed806227ec161803103260af409e8517059629e40cb89fb14de29dc4a180ed14e61b44167c90312022dac59f81290e7503b615e816701d90af60188a710a8e152436191ff14e1064e0c980310a8e29c4361876d0dea0af4145875d257604f45b98a75059629dc4fd8a6f02ba284c11086d11216356c4808c0712062d1c16882b304fe297c25f84af164e0b5a15ec03114e2064c2a386c3057a0ac48ff8548857b27841658a7713f600c45378a710326151c0ae8a1304421b444808abf0cae242c6ad8c07121223b44818b470d861db437a82d112862dcc3ae902714ea188453985ab235a0acc13f8a5f097e2c9c9324193859629dc4fd8193059629dc53886d112022cfc15e828d14f60b441678a75199a29cc37b832904fa35da167ca71051a00c416c8a5f16e21bec16742d9859629dc53886d112022cfc15e86c7051a29ec1688137063e1cec3109106857b29c41468a7b059629dc4fd803114de284c11086d112022cfc16c82bd05162f0a16cc9fb059629dc1108a710da2240459f82d1051a29ec3418a2904fa29d46668a7305b20b4453882cb14ee00c4537803f20d2117452742d985a20b2c53b89fb14e208843688901167e0a3453d8ccd14e6242c6ad803114de0fc46038903168e1a0c514827d14be12bc5939069097e0b5e688886a857b29c41468a7b00620b2c53b89fb04420b443418a290df62dc415e42d194e200c428b828d1cc10b3e03a8a28851b1bd43b690790d860a32161c02714510b061508e3e857b1adc3c1827d0df62bcc833806680731e0c13e86fb054e00e47fd875d18524aea15dc76d0dea1adc3088b19184e2bbc4b742b396f609fe35b86f50eda2ca2137c4d90f7a158a124c27312bd08ce1538e3e844b13642fe82a283bb17fc1378e30831b205c559415382a628f20c4c5b31dc1054e0978a730d561ab40c48a79031a077428b82cb14ee00c40cb86d1120627ec0a98a29054e3c443bb8a750bee0aea0eec18d059629dc018818914f2065c3688901180e240c09786ab081629cc537894308be026c4fd8153145207745fe8a1283bb1b444808c0708be2e6c6dc890b1ab62afc4818ba71d5a339405481e910c2105c3cc879f08f6202c5a9418d859629dc018818914f2065c3688901180e2cfc4818b6b025e102c5398a6f128629ec7908c31025227ea0c4c6ad025e29cc0ee8a7b031a00c45378a75225e06220eeca3d03ba10e4219843707fd07763b686ad0d4e2ca20c4c2cb14ee29d42c38188825f04bc53841c19c7e394496b418d96e228f2097c12f0c8e1bf40c685f3025e191c37e83cf253d06362a9812f80620b2c53b8a7b025e0a2c0cb86d112022cfc730873e82cb1884569412f859629dc0978a1302ca08944f0416594f604bc509816514f20b2c018818d145229dc3688901006229bc59f8bca831b1ae44da87530c6a32743cb4165859629dc0188a6f0b92250c0cb86d102ca240c4808a2916d62cfc4da8e3f260a387c310863504ce149c39e8a750e221c4c14b86010c062b12097c1dd0d8e22dc04d82130436070453c818d145204bc4da41c1859629dc01891ed0816139c0e0418d84360b2c0c68a7683bb0b2c53b86f70e0a29e45148197031b1b44481801f13f505960f78291032e0b2c53b803114de250c34188110da214a42938901167e2afc65488e7108105760ae80310d861bfc0c6821902ca111c8678f76831b05744c887591af105760ae8ec714e905760ae8a29059629dc51e8c1f14f206344fd415d8d861c046cf82b71576432c32880551a2e08640ae8b9305c628f2018c031147904be7e890de807700ec73640ef8d2215bc34940ed82c24b5a018c0ed14ea0b2c53b81dd14f600c407785170c4227ec39d892717360b3c09741dd81de00c4844865314e103be53880ef14f603b453a82cb14ee27ec48b8f511b4629e40c6c01f032e240c0974133846a3632077c1dd026629e4077803101da29d42fb8a73065209fc15e890316d60632100c23525b10776100813314f203bc159818501da) (ReplayFast.packedGroup 6 0xae401787371c721acc554806100b60bac13f84bf24ea086c0198c2b0d961ec404686f50ee601ec01880211f5e272c4e480e9113a2c3a074c033021a2d1c5d388a7082e10ac74a820711e9023601782b90e6e38e43598aa900c2016c175827f097e00cc6159275043601ec018810d004225044e18e751bc627e45318a6519ca0a3444e88a51f8a15245d388a7108604f46348e951306124a02dc033021a006c02d89c313f2023467240c1805e00cc08686b30b86168c03a40978d6a00bc019810d0042025c0608a510572091c0ca878b187611a414f80610dda270461589f70522086c00f883d15c1030601f846d005e030411d8d7e818300845e34097805e008404b8237179200bc04b82370182294c017877f1a050306175802f012e08dc01081bd14ae030403d80310ee60ab42028a550bee435410a889d245903060178097037a00cc086829f018627da04bc557005e00cc086802100c2025c6ec899b053e0bac148873f124a007c4fb802f00424c7a04bc097003a00fc33f409780c200cc08685570d9627744e080a50446025c01884151ff2480c44e819301d2030417540e9856600ba060c033021a007c4fb40978066043403d8739053d023600f889c805f07cc074808d05d6025c074808d05d61d9c01780c0812f1acc078802f948207cc51d802f01d2006c1758767249500be01781f3020211f400d82eb16ea03a2017c6b303e616f401780311476006c1758097051d00be0f98a3b112a27d4019810d03d644ec01781128103020443e415f906a057a0f9c2d1148103a6019810d020201d2051c41501d2221c05188d902a9070603d80308303170c2c6415f8836130c24b41558bbe26942ee414980663372078c76701e1044e0808a3e81e321dc0784101848e006c51d897705720a7c0198e3681e300cc01086f50ece044a05bc6fd0c6d00ce05b89e502be07040aa8789020203c4175805b0036060405b82c5006601841228021043a2a244a38a63219a3a3c52989c9002e02940a4807b053e07cc3fa8c0b019e39540c7807f064620fc050c21d03d2028417387e283e7249c4918cb6829302940188d35098a343c44e88a5114e1fec42184950926033c32b82e7029217141b5853e82bf040405b8a7c82ab040405b815f02aa29f20afc0b71515055608080f105d607040af8033016e0a7c02d9205124a2dac0c08155124e0b140308021058612fc14284c5006207cc03e82c7139208ec2388c9e858f20cc0f4821f03fd0a1608080f105d600cc05b81c102be0a7c02d9205124a2dac0aa86b5124e20fc0c082c500c200841458657050a366c01842c3820203c41758033016e07040af829f00b648144928b6b02aa24ac6ad8d0b1c0a3cac52a4285820203c41758033016e07040af829f00b648144928b6b02aa24ac6ad8181058a01846fe84c507c218646718a5481e3070408082c500c206040f480b70066008435883cb051e46c43bf871d1c0603c401884bf053e39841458743124e24ac6c3883f1816356c20a8657139231d453e8e8f09fa298a0e0c0b7148104060e08033050a1ad423481010e0e12b43fb410185720a7c05b802114820a145b481c100660b1403085bf01e20402142c247003602dc53141c1848e006c05b8a41004230ec5314155803600cc8d48a6502aa297a0c0c0b713fd057e05b80330e021dcc153899282ab299c6fe8a60824f00fc77040b785a202da08acd0f137d02de05b801b05d61ac416540b7816e28ea060d24b21e502de0198a65235200c416280611bae4c344fc81e9016e0f2c77e8f4505d6298473a89c31bc633940749201113902de1628061261a46a40198a650062008453386b3263e03042a689c30e3a298468782eb1c0e37f2019c0b700661acc38282c6816f00cc05b82470036298a05bc0b705d6006c0198127235232045318155053e358c7e986210c9234dc796811482ab191c1984153860a1e8a093c0b705d6006c0198a3a818b28ec2608a3e816f00cc8d487050d620b0a019c033024e1884062840b083e054c71f92d7025603dc0aa80b721620b8c30a829f09ce421c14283651dce249205bc1550066031496b841f1c7e04ac07b81c102a6102c09388211f1e2d54843829f016e18841b2849b114e3b8a0aac033018a4b5c20f8e3f0256043c0aa82e90382008423483550afa1e2c4104127806626d2074c41523a6117a019c6b50e0a008416b86af083e42140198dc101d23cb409386490301049e35a870500421abc07482a7083e0a7c16b90851e5a04b40938153081603dc721833506ca0f1c16e8e610936229c492930481d30b5c35a870500421abc20f9085006637040af82c505b24a7c074917285af1ad4382802105ae1abc91282ed1b82421c2f6914d25520e6c7969151238a0f2c7ea865c85db489435a870500421abc1768f2d04f6359a176d22515aa17d4133828b05da0be4074c0e903010be617580b70ad60a7a176d22515aa0a2409391c505ae0ba438282c5057245cc1be929f266a0b6430582dd234200fc20342e9800617ba171c6b50ece1d4a16ec4690af50b668218f6285af1ad4382802118010b16010879314820b14168c021007e4c22162c6b3058a0bac00d931714750b2e37d82c7a3524a2a162c6fb23520b0e0108d08857b154435b86d7057a064c28e80310d7e00848d4828f09ce)) (q (ReplayFast.packedGroup 6 0x16bc4fb89ff0806113c84490d8855f11e45018d3d01d501e607582af0562322c2368e5306aa01e450189ff0b521b0c328907113ed01e615782b101d627542d789f713fe1b0c03c446d855e422464580eb08da27dc17189d50b5e0d5223cc2e306a911b61fc847519610d561aa8ec713fd0d564f88779140611b4481890100da0d545b58abf140e0a2c15782a7191642246158ae1137227fc0c286c30a2a19442d2917d0792335a236c6cf01d509de4fe89370382111420a846d120624044858b9b00da2dac4538c071ab6281c0408493202236e46f28dfd0e260474180838b04ee0dc443f87de88db03ac138cd3d0d9901860368a0712062dac5d689370382384c6a88271097e132c267808103c60d4c4fc8061121207040368a0701d627dc2d485f71202301c47684151eae27544dc8469a13e0d462da800e80c31b145cb86ad1eae01841a880b10e8d01b64858d5b1206229c5a380eb03821bd4463827f056611a44fe84bf13f2307c20785170852418c2158d1105762804236849300da11ce1b6803a88d311a496589fd0eda1bd435b827f006e11b2238cb190c22309c57785f0806f30ac13e803688db070415989f9081e03ac13f84bf12062d1c2148901180e229c43089ff051a145c68883be88d34b2c3b686f5191627fc146865115610d569658661140e2424476890316d61de407589d50b5611a43b0862113fe442c32986511402372402a91c704ce074c1aa4469a112150c4ff445f81d6399410d82e304230ab40298c110421014e36282ad0eee02dc50080eb126e0704029864308be1d745c3851707aa1bd44fe8a0704961b342d3859b13fd092e20a8903049617f486a445f8c861af2174c0f10a5a1aa414284c119a61ffc448831f167e0ba43108742879f19bc1c8867283bf14641e741db83b6077a046c69f01190ea61d4857088bb148c5db4133854204ca1adc3d106b50ade382902882af0adc0ab4459890e153a22ac4870a21114e2438708888f121c286410f890e043a210c48708410df6243837c8703121c1c04031897600c2220c4b3006110fe25b8030887713cc018443989ee00c221bc4fb0061041e083803082130424018410b821600c221ac4f5006110ce27c8030883f14f4018441d8a7200c220dc4f10061102e2778030881313b4018440789d600c21bdc37b00610dd61ba803086f30de40184405883e00c21f5c6f900610f86383803087a71c0c01843cf898213f21e5c00b0961010e2658042878f07ac462415d8e0a057211ec221047906a610f81a8878b0a5c44743a98752425a1adc47506b50eee4d7920a876b1ae494943b1855a114a1d5cb2d12c50e962dd843a859b1e0c16643998bee379a103c40f040d0e362d7838c845f08bc6194389801623d21c3c03f13290e163638be880df16bc03743598b2a0d621b7cb2d125d0d962b9809686bf1aec93b403b801a21f201cc03b00710806874820082af00ec0ab435d8eee19a21abc6ab1dc10d563bc86f0869f11bc5e6433f8d6e4a0219ec63f22110cd6235909086631adc65e43299832091a193c6b71b3902ce3b580b286270d3c12340bb8ed202ea17cc6b718a50bd687d828483e307c412040c7818e0a3a176c5871a22477448189011216136c26c8b6b167e356c5bf91e11fce1efa175c4b5006105e625e80308037006c0bc42e9803611ca171c01b07890b7600d84c681c7006c07142d98036144a16bc01b10c50b4600d921a8597006c85642c7803647e2162c01b22950b0e00d91288573006c78f42438036090a14fc01b0f210a3e00d89ea850b006c541424780362532120c01b148d08ee00d8796846f006c23f421d80362a520f9c01b048106f600d8a1c832b006c54d418180361e3a0a5c01b1541052600d8a588227006c241410d80361202080c01b1c8103c600d8a6881d7006c50240e98036273a060c01b0d91025e00d8a8c811b124c24c814b18f5020650384c513f901ce734841500e63ffc44488ad092901ee00d807b006210542638aa11cba124a030d08920f5016e15b86c504320adc380807b1fe500ce36c88e4805f27d463c89be8043079417a401b8036016c196930c8037006c03d829f011a12e4247802e8037006c531802f0d96025c0c982b3005e1b2c04b81931bb200840188033021a0bac040806113fe272400f8ae8812f008439b85510291023639b814880430084017878b14f9008653e89ff05720a7c123801b006200bc019810d0042007c44e84150a5a298c74781951b25006e00d824714fa006c17583cb1516016c1f6801b05d6023437a802f0efe1ac41238031004221dc4d9806113fe216c0788df3075e0a2c04b80c1043a2792060c02f0476103c0198c2b00c227fc02d832d11e6130408680c1161610ac2148fcb00fa0c2c07488b90ab605ac075809b087e3d9a074cabf180e279472f8ead1331030602d8033021a224444c8abf180e27943d9820b1cbe063c7568b250152266204bc061005e006c175877f0d623ebc4e4408d8036091c0a4405b812e016c526801b05d600bc3bf86b1048e0084851805b14a50206855802e80b700bc06082b900f600c439b80970066043401086b3263e170c5548e3900c2016c175827f030212fc04680f101d224dc4dc8a01194212bc2c2889d168e229c669842b040e0202078c2b9005e145c146889a81d3) (ReplayFast.packedGroup 6 0x17ec16c824701d6088c41782e301f5088e42492570b0a174c4b940fb852217e42fd85f51e92115407d82670e6212fc10f884d11b2249c3a185330a621b740d38257092217942c28834843f103c7b488870ba6174441a884e81f707f404180fb1ed21d8a07dc84d124e094412780fb01f2173c0d381e30e8614c436e409584821aec03985f5043e0abc0a584ff118e1e144d3873105021ab418d844908a211ac04a421f8bea1aec10f8d65012d087e25281bd00e608742fa831b00be052c2ff85fd096a11ac07482232102065c075801f043e20f46e984bc8447052423580e9087a110c18d81bd048e0a3c01a8223002e04440c1813b06a6202c25e81110b2206f40528551012e346409e810702e61b9a25ac073094a17d425a84c2898f1e340f08ba1006a42240c1857c8987025c2d98ba11a3205f43c6857d0b063d9434090d30b3d12d603984b506361aec20284070e92113225ac5f5096a12f60c984bb812e12e62d9881e896f1e3480344b58636017c0a580eb2102129e0cb801f124a06f429688fc894b01cc23385f500da0c64157814b09fe2b1c3c2824080e7025c03981931d8e01cc0c982af029612941598240894b1bd436181c108fb1084575407381d61294078821d0e6e17d4013819700e60abc0ca814b1f560d521c8c6fb0b2e0fcc1d387271036111a039c027032e129410e8073072105e60bc843f073a30521c8c66101e20a1412382dd081a0e442598891117211f466984a702ee15647f1873b23c21d6c19785cb1b2111f62fa84bf09aa052c23e824089672cfc43085cb0e75015e13e8056894f0a1412382dd0f0d10ce1f086d70e5a10cc82a44a5894e12940a582af048217d4129809685b716cc7eb81050069094e01f83030b66420412982a521ba2c348698db305b61a3a129c5b3007e094a256c5b312f1129612086bb0bea129c13e84a4894f065c39b8074894b2dec7a944978292121e01f8096890b10141f34481886e120222fc24320d901ce0398240872b07a40cb805b03790e461c88397072a40f45f68cd288ab17ec2fc81e2878700b446f860886ab198416e828503260b0c66684bf078501ce22f849706aa03c42428285043a17d416e807308aa052c15780970907080436385b3067a3b8222ac1c103260f8435b827d0e5a1ccc3c184bf032a333407583c38cfa0cb44ad4073890a0d5407882850bea130403986b70df609f442e872d21b603dc3c1819311d6120a039c28506aa03c4260848505ba081405c869f0d3a0874123814b00b617dc0c98957113a22ec49280731ece47846ff8c3107850d5634f8285043a091c2fa86bb08aa0d5422f80eb03d207b40de82dd094a3d4c0a5805b055e17fc2628486894b117c13e9081094e052a1aac45f080a1aec1f080eb03d20d540de4455894a117c25f869f043a091c2fa80eb03d207b40de82dd08aa21740a5805b055e17fc243ce73090e05242b081670ec6124c4d5818e88ab0b7425f869f043a03dc24a88a7124a11541598193202e1bec5b8819488ab04b40a58455094f12cc1574485890a125e0de81e901d5123e2d98096890b123c242814b050a03ac0f581970542129c24b84c509aa03c42588264892f129c24280eb03d6065c02d82a1091e052c157820501d21a7c142821d092e12b462f80f109621a24259c303012d12c620286bb1fc2114422684af8632044a256c1eb095a065a253c48501d607ac0cb805b0542123c0a580e90d3e0a1410e84bf094e03c45ef84ad9b0e24640eac1d50e25129e25f80eb040a03a41428497094b10ec24ec4390069125e0c981ed03d6052c2ff869f048e147424381670926229c45d892502da37fc0bd873e891f1214075821d029617fc074869f050a091c0f581ed032e016c1f08193098a147424381670926229c45688bb124a247439d816d0251121e0a5869f1c4a09d448982cb10be35c2242d28508bf117c0cb44838d3e147478b873a890310cc01a447f8216097a23ec783246d11e61f5872d0e5610cc613446d845203a222fc1eb01d5113e220919700610ece7a58e3d23d610fa1aac3e7012d0ae607582b9051d08fe11f89e90b5e295a126c76b04990abe10e85f7032909de0a5813714d5093636184a70ebd08461d98415064a21c43f780ad1ffe1252040c6470d8640848394079807227d2036c24d069e1d5a031c4cb081e2dac4538c7280c321b4029c0a90f3d00ee2c28b47114e33146698207027e01ac01d40398072018475f80ea8073242c6ad8901180e240c5b58b9b00c227c402989fd126e07042228d0f1ff200e4501806d140e02046f28db90e2606cc4c2403980c227c402989fd038224046038ff90152343c20a84451206229c5a38937016e280403c8a07222a00e44fc89f3185613046628eab1e16018a030c05304ee280c07580610da2117c0298277140603ac1ae923480c307040298277140602dc5008061140e01e64fe8937088a092a030c90b1ab624046038903168e014c13b8a0313fa070488a8c1f13f208442608cc5046a2c8c4dc405381d601e46078a0100a6280c02d89f31eae27542d590f900c21b3a029c0530a8227fa029c2af0ef201e4156805313aa03ac0e08055180619140f084150a2e37e487c86cf1202301c22d831f1eee27fa157c9d501d616bc4fb8c2313fd01e64ea80eb00f20abc17183550ef2))) (q (q (ReplayFast.packedGroup 6 0xdec2f543f587a641a42208379184d09be0de858712022cfc5ec890b1ab6240c5b583ed12720cac7138b7f0e7a14a4315826f0f7d0cae0de893906560bb4793438786f6107422042e18212259216fc901167e1474262803c85a3188c337428185022dda132c1090061056601f86bb090e0d040ac82d100ea1b444808b3f05be09942fa8a91232248148e082c320ca10d216fca9914fe464479042d182b2121c1a0801d007e119c10083870b4e1b3c4808b3f04ca2a648c89065050f101c2028b9684cb2a2c2fb8a8e82b3121c1a0801d007e108c132855108ce08041c385a70d9e242448088ed167e2a2454889471516279454791911c6246b4403906502b20a8a132c3410da2240459f8a91151644cc284420196861ab446341cf843a06540a582dd1c0902c650f805b146901ce05882af029601cc10081cf0df60b120e7c07301620abc0e7814a83a3099408581d100a9088e296836b06460f8c7aa8c0b0fad0806965824081ab32d437d83e70842102c7a9905507ea03520e7c8c704810006000842e83971ab4353905881df072c0e780ee822f3f4410c41058b6601b44bc40b184820256039809501e22e841008095820a01cc3c68095084602c411181170afe0fec87482f1046a0b4208bc5f500e605f408b425b880200d2111c4bf016201cc3c680950bea025c11185b309723464874819302fa0bc411a81ad01d203ac044852d04123022058c0b1012e088e03983fb0f1a17d431f85b30d1d02c61338423020a0254039821d0bea02c434e8585012e088c25f80991f4a3eac2d9828f0d8e17d42ff85fd1a32369c1c480e904523e4204cc1390b66026401a42238d8e16cc3c68d1902fa369c16840b184461034058422381e201cc5d0820181e201cc04a81050f1a41f42568096816302c4075418d8f1a15fc16382e5107502c61338095031a065c147820101d202c40448229097e2fc463f42018402025a0c6c267012a43a408280730f1a09140f59257105e06347e680e9030a08d488c8055050e02bc7118168831b099c3c68c270802140c2bf818501d23844147410f8d6e0a6c1114105891e01cc04a85f5020a025a083c3fb07b21a3a082cd190d8e3a0488040fb820e00d207cc3fb24de00d2058c09501620f8415080fb0acd02c62fa809500e603e405880fb8d8e025a058d081080210f4840840100b61e3407d857f02fa0b840588bc481f74204150878d01f60b7c10940fb88022f4c34a920f0b66197a07cc09505420974039809505421e3407c82f3030605f4087825a81f301cc04a80f903c20a8407d810500a903ee1fd926f1982025a07cc2a10f1a00d4200825b021e05848bf409580e603ec0d680fb048201cc07c83e1118e052c15780950bea063414584430922045e247811689231e3420f847f82fa0b42221c78d030a0f0c2218055083e0bbc2bf84012101110e0c2878d03c2494c200843d8c82025a1e1c3fb083a15fa177c3e108fd0a960f081f305dd06362fa807301f2090407d83e1118e052c15782e3037a03ac0f481c10326063404a80f107861cf4493883f0416026c152927b01d10a960c28097091e3464085841f054910262c28388878707040c9882f167e2afc3a1820b0a2e026c04b85b31a32042c0be82a5854a05a216cc5b3161903ee12080f901f6052c37d88c700e507d6806805481f701cc2fa82af0482123c07d817d022f346404b40fb843a06f404a80f9048a03c420782af099603ec0c982d9048e15843fe848f048201cc2fa80971a3204f408b88a70a5a125424980ff0ba23f2208bc07305b2090410e8247055e06f404a80f101f6064c2b0848f0bea063404b8d19027a205444e8925022e0524207852d0e863d540e9c2970db9045e1208073055e08740de809501f203c420785ff099603ec0c9828f05b2091c24785f5031a025c68c813d116a230c3dc878d0bee0cb420182e30b621a640e981f501d2006491c819f0a2e062c47f8117092507d63c68d1901e2132c0de80b9074207d466f8fa487430a9484081f305e10b6604b8111006a090403982af0bea025407884cb081e03e40de81f51f4a0b8c0f48275043f022c29041f58b663464152817d0f1a359414d83a102c22034770418d855e01cc3c6821d048e17d431080970b663464347813d0802205c01a81110ac1045e453892520c903ee15780f900e607d404b40f980e617d412080fb0976064c07c814b01f6090416c8197012a06f4039821d0bea087c04b85b31a3206342c285cb0ba616cc1488ab301e2091c2fa8927124a361c425801f04ae093c7d281170e1a165c2b083090ec601ac217418d827a091c350888710a2249c1e1829104ae093c08b818d0ac10f0e44389270b9e2aca10fc095081a03c20d6c409083600d207cc70b048201cc07d878d0cc20b640cb809501e206f410e82470bea3eac965847903260a4410f843d01d206140d683c301f106b62fa81b3035a122c127820d1096145c637443d832e06f412080732596064c14885f501f61e343858fab08f2198416c809501e20874123843d01f206cc0d6824f109a03ac4198920887b17d4039824107870e0c111c48b134d087e31080970b662a9a07cc40f0786133407c821f109a22ac12b85d5093103ee0cb81bd048201cc157814b2596064c14888eb012a03c446383eb081e1e1410e81950bf2) (ReplayFast.packedGroup 6 0x74212fc6350bd907462458c8c82bb290406a86170d6e1e046b281f107e5051e2648388822b042c20f843e81cf0c5c1be85f081ab035415c8e6501ab090406a8a4a81b336bc1f740d5a3ae03540a380e7169103568eb815d01aa290c52286d112022cfc80b811501b2143a08ac0d908160be437d86b7268e0a2c12f811520aa0ff418b81d106ea0eb206cc0d907710576171824114962ccc0ae83ff0c221bdc281415d87fe290430886b701aa193c18b905502b90ffe06a8a4b1f0e290c52286d112022cfc80b8d811dba0be4145825f077229021edc07d17cd0f3e76e828b04bd0ee635b81151d66193a1cbc5310772124a189c3cf0625035612080d514950d6e1f483970ce903568eb80d5147229142c38901167e051c1ad906487531724185882286b74c0c3088a451472161c4808b3f0dee35b439e433f821200d2189c3ef0ce50b2629b80ab15a1051e30886b7022a421c1bc9054806700cc31840d581aa292a08ac3eb08161cca06ac0d523ad01c603881470bc503561208a4b047e045406a8a40822b1b344808b3f09e9035652180270d9a240459f8a4517120c4c20586b705f2333476e828b04be3d4c133815114762afc4818245022a08143638ee101aa424c32d81b711dd04565c48ccd1dba05445d382e313ea28340f4823d082e04540fe425f8df62af4392815f8212097a08ac75101061e7a06cc6fb08160be455e87250212097c876841d196a0baa017ca65202e299a013c241004e00fc52040279482009c51c86f507b600bc0138115148a01e473281c1148603645118a3f0da2240c0f58f0b07da16a44858d5b1202301c48488ed114e2e9c49e82c91ff241d477a8bf70282276c74a8c6311fe057a08ac6f50ed2185c19f40d9804e036452281c1005e399451f86d11216356c4808c070592063c7fc907517ee072c08a433f860624b215fc31908de0afa180c6111881009e01789f514960c040138a22860300bc19f823b060229021a7c0ed03f50c0630b83030df641545bd8ab48397070480889871ff104560a0893d022a283405c80a901ca05c208cc005060204620abc379006204d6271810b222504160898fe1089e112205dc109089e11442248093022500be27f81cb005e02ec84b81570ed636ac01a813502620414233831907fd04166d586c517d611ac22f402f805e072c0828a40805f072c27f802f08ce13a435586ad0632112c1d4834f24fa00d41fe92c323a20d6c87643a9875213a65a1802f8482072c01786ad080a292c2778927173613a2277d06509ea188452086110bd63a0c7bb44e9847e33821d4c1cb0d56117a017c4ff0a160ea4525802f12022cfc27a83b5a0ca059637b81648753072c520839b87d647b20e5c4ff03960c9c0e584ff0736119c1d489a8873709040e5876b0d7213fc65c839b08d62af430e8d4c8737072c03c84ff212e099c3b586d718561dea0e5c24103960e6c23582e30d722d0c18c834f157a13f20e5c4e9073611ac27f861703960ed2274c241073611ac17184ff0d7214242e4906904ce13a461585111412297454f85a903f201f4277844c8a2313fc1cd846b0a1213a471a82e300b21014286cb332001142e23583b489d3184483482e3076a415418d823f09d114261cd846b09fe292c1da82e3080a2ccc27a44fd8f6a13a656489f4873713fc1cd878115ba090471a82e30da2240459f8abf156e1cfc28b90010d721014274439b848213f41cd8a4b0c220b8c3688901167e1bdc28182e30da2240459f85078a5a4c12282c3e9100d13f61cd82e30da2240459f84f514950e6e17184ff07d61b444808b3f09fa41a4308839b1496140e6b68d8089fb0b8c368890109fa0e6c71a8b3f1496291476e8a428257101409a812b089e114227ec40507d613fc35c872f156a13f47f0859308a113f6202843f089e15a21cdc40507d613fc35c905507362bbc44f9057006113ce28386b907d610141d984f3089913ee36a8901180e3ef452e83230a56385227cd001153d04565068a3f0da233a408a43b38d7210141d9844c889f00c47a5843e87671ae41f58405089e0ecc22444f79f0e377451f44f58a5a3dba279c379089d13c60d2883488c714d4231405d830a11ac02e44ef95321a9c7978a4a89db05446b4439b880a13b47f08031087e0e6c2b444ed880a1134228856d073611020aac51d1e090326078840f0b9201cc1238827110e31d446d88ab052a177c0aa84cd019113ae03a819689d30fac3978441087e2bbc6f543d1886a0fac20286b91e5a044c2268fe1087e0f4401844e785421b1c7ed821289c7042430744db8c42310447544d1803e0a446a743bd8a3a103c2608d0b117a22ec45c8d87114e2cfc2148493199a1cec25c830f06160ef4735437b86f63cb2218c4d3177610c2246ccf90e76123439e44c3a10e0de48408443006912f61bd908682d3042c0b444bb8c56187a25cccf91c3e187c39d42a98972157c5dc88bb117218ac3148b6b167e2dfc3878e1f055112e671384db0e3512d667c8e1f0e7618a43de43fb8c920fea252c5170881118e1918462893302ac05482d687c70f8c3148d431711123e0a58149032a0a1416e83ed098a4354326441388261e7a243c86f1fe21192221c10924490af679e873b057a065a21ec1e9199a3814493892509be302c7b48b6b1ece2dfc05486c087f7)) (q (ReplayFast.packedGroup 6 0x10d401184b110b905661da802302b205140af851d076a035410280670da2240459f8bc3199a319c0e891e114aa030c4778fe723b9057e1da8067138e33bc4fe822d1d3d03560af80d51436273411386d112062e9c533927b1405057e06a80671502273435b8023140631e44808b3f064e2f0c37d827d0516059421a873302be2af20b2c9cd140631e44808c071a1e286a082c0230aee169c8e78449060218840aa40d5820a394c3688901167e240c5d380d502ca148c666843314c90596033810508a90356082806700ea394c3688903174e035424086b720d20ff4133893481ab1844082806700ea394c3688901167e1adc06a851d02ca1cea06ac067138e27f45308a2b0112103c06a82c2820b394c01183b502b21b445a0810482b300fc0ac89fe820b0ed40d386fb00ce394c35b86d10226240460383f5080a10d4082844c87eb4194677862324e6343c50c43b580ce008c37b86110aee169c3668901167e0ed42f6862111f24194202843507e90ed601185770b4e019c3668901167e16dc08983b5089210d427989b088ab0b8c3688903174e28544e389fd24f62982227d28500450b06011827d0581009e4808b3f120614742608e1f09722e3c01344498d7210d41fe4437a13e23ba219c2e3199a28644e58d6f14010ff6011827d088645220d3c067121e069c3e28bcb23810f5e20a8d92864f286c54082e7979628c212bca1b135e1a0c51841a7a28628aa0a2d0f9018d019e0338a910046019c3c282f922cd019e01188c707d6019c1938a6d081e1e1417c8a371f662a6454f895105ce27bc2d58a090fda05143678903168e2e9c453841711520ae47998131034e297412b88ff07f9095e2db81b707ad04c629782070261069e20785ab0d9e240c4548ba71e662d1c15c8417114e254412b85db034e0ff63ee852b07f9095e2d586cf12062e9c7998b470572242c3fc841711ae212c4a880230f0a1544215808301fa499c072825713a60a2c794442b8ec6059c22a85e287fb1d343a887a306a613247e542e7864e008c3c282f9146e3ecc54c8a9f00ce29b44a888c707d628841718a0903de2f9436741ef83de103c481890112162d1c42588a711ae105c55f8c07057225f41e587630f3e11542da80710a560dac2f081a50fb901c63b184550f3e1e8c0f789070e9a20e413482e7034e095c0b38070879702a43e6438d83860e32193c023118e0fac3c282f91f66019c20a83cb07fa10ac19380c30b562762215c3410d52252c5498a3113d20ffc44e89031c2e102e367831f23e90ffe0f5852d168e2e9c42588a71d22105c15c8f33040e1f741a9883506d6176c3e3825687fb280c4ea85ab064d0f962eb85d90fba09a41274221844214b414881e9120624045a3884b114e105c59f8abf180e0ae4103874312fa08ec23d862d04d2241a1e5ca670db641944938b9b16021b321a6c2050a5a30c480091e1018623ba186c40d13f108ee054900a80cf008c46386ad00b21e14100823b07ca1ae427f80670aa208fc186832712a2232c51b87ed141229744e989ef028a447c72789031202242c2c28ba7180e1fe46348f33213e039403e807f08a21e8c184839f07d201ba072c017045e033c0b9809f01c90c9e6cc86cd0c463862186c23f153e2a4c5188a03139a295c4f4852d082a0d040f58e4f223e16144808b3f180e402c7aa836f0c5e0a4c3a140598046231c356805884b33414672423b80460fac463402380460902059c40f168e10ac2148fcb114e02cc18683ca8167103c5a388a71f9610ac3d181671002326a04ccb47004e3f2c394402394821adc01180b301320cc2059c0b3004639940e086d1120624044858b47180e356c11d840f147e0d14522424d8a3e09642ae4131881207fa059c6b700461bd43b58d010166026604c83268167008c37a824d0ed60be468082670d8602cc8ad8c2b00f2399435b92e7157a000c0988acd12061b3c2d38e810afa15fc871834d0b410d16260811d085214648088ce30dc603141a243ef9c42238a108c4c1085210ac28c90111ff22ea459186e31fba0842059c0b30dea093432889908507240c787890082730de484340d5897e2b7a011c0230481031626990a0804f103c5a3813880470a0c6738903168e009c51d8a41081e008c30b86b701aa009c6b28309018a10a2141c2830476290434d83eb0046185c35b8d65061239943688903168e2e9c21484bf0e66099c3d689f485070a0c11d8a4107d6008c73286d112020fbc206919a87df16cc3638db51df208946d88116850708ec506882913e908ee0138a3a8273229c21585c5027d008e12080230dee035411d8a4b0d6e184458c858b0e56399409c85a71692188451f815502ba0a0a1dcc4b50ab9082619489368047090467380d51496082411d8901167e28fc011815d1f0108261048a2301aa01d2104c0d50476292c37d86b70dae0824219872d20aa0e9c327823f09ed082606a823b0dae2af421b8a4b1cca1b444808b3f147e3e1c58f41d194023fac4fe415d8d6e1b5c21984371579035612080d503a2292c06a815d14821dc430b86b70f02009c6b283f307d6399451d8a43144627d46b283090b6614b41dc889d0412385a1dcc40f168e2e9c4538e91085a3614103826908110df636786d3120612fc5d38f790e610ae620784cd25b5074637b860d0f02) (q (ReplayFast.packedGroup 6 0x1e0c35b861700ae00dc06d86f50842012a09bc0230f061adc30b805713c628ac4fe9251045629f42088d6514c20c241be85af14a20e948dd89c711321ecc686411d8d6e008c3c186f708e1036e54890bf1459015e02b802280c3036c0118c1f0dea1b143b682ad0eba0f64335806081b7008422782c481ab00840aa82c4818b28643418a2e8133148c09b86d1063e240468a859a806f0fac0118783006d02060f4802101e21cdc35b8247032a0a1416e8f13177e249c4928b3f02ee02ac05480a51ed2212c5ed84c109a6135c074807d078e065c09d8354806f11e45e784811871009e79682f28043009c0108061006e2a2a030c02325961db437a82ad0d8a0ec43ae82bb226d00de013807900464b2c01083410da2242c6ad8901180e2afc4818b47056609fc25f86b7038200dc53e8a63057221d450b8519081e10a468880c500c100de011876d0dea30ac153803680c315741268171101621948b74021804e008c13f84bf25960acc03c876d0dea070439b9079051a38e40308205055a0ec409e815b004208d40408237003a0d0436889031202242c5a388a7180e356c108851716c2116c2db831f06c1020617a815880c3009c0408023051a145c15987371c724b2c361907904fe12fc35b80790eda1bd40e082e301aa04f4158803700c2252c4f48a9314ce026444e89030816116a04ccb47174e229c7858cc5040e0e24799809880c3008c01392cb20f20a3406a82b105c6018436840d580aa4aec5574061804e070403c802305664b2c13f84bf0e6e38e4146851701020b8c06a890b1ab604741048d111202301c4818b470eda1adc37a8037068a2844532845b1cd23c2c030832481ab24046038903142a251453f8a6103d23c2c4be81ef0131019e35b80230eda1bd48c2402781aa009c033844f22b9035635b80271412019c54f802314420b8c06d80d507d627bc8ae88d104fa240c5d38be700fa04ec240873282770574011827d157a1c8c0bf81090275035606d80b9004e035454c8a09144207a41718067150e2a7c4a8816513de16ac46889031212240448585191e1623b46038d5b082a3fe40548ead15221e7c01f85b514ba46b482f8bf720ea257a0b2c1e9150e29b420786d1120624044858b471152301c6ad81de81b7009c5108a0900ce2a1c54f89d318f2240c5d380db13de4574548804914ba0fb4037830902ca49ec5364165804609f435b8435080a0f44801845081b7019c0138a871412274c63c8901180e343c51040d58d6e009c03380230dee18448ae815505860354791839d2546111c796906681ab009c54f806705c628244f788d11216356c4808c07157e2424476915d02aa16ac06d80b90b9228840f48a8701aa00fc54840db804e28845048067150e274c63c890312022e9c603927b14da343c06d40d5882a3ab428c895114ba13ec1f6907517ee3bd41f781b112bd009e0b2816f02ca019c01389271736113c03a85e913e5009e0b2802707d603540338023089e01d48e08ccd1b32459c308823507f6069e87492d882cb009c06a806705c6059454086d1120624045d38b3f03a212040d340299bfe15642ae875b00521ef20e8c2e71435069e5018a1b03d20b8c35b802304fa0b0c55e817f02122b8c09d416585c62ccc033807502ca069c8e0890e834f009c240802304fa019c0b282e3004e035435b82c3157a069c0bf8109143228044f3813b03d23e8446841a7879e05720b2c2e3004e019c0aa8257004e055461582e300ce01d44ec89f311a2240c5d38ddb090241a20aac6b709020ff2082c9af01e9036e21a802320d2309c1bc8f22804f019c01180db004e2a045018a67081e13044f491cf1d9e1bec13e8282804f03540338075020a009c0b2802304fa04ca013c10501b6019c03a82e302aa14743688901167e333450c802714c9055617181a7020b04140e8815501ce0b048b341d180ce01d41608a2a820b036c033807505c604140aa80e70da2285c0138a6281cf184437b86b71692193c32480e682ab08fc5a486211bb90416171861101b6019c03a86b7142a27f44f182f5145607a41e288d11f7a0b0c481890107222cfc55f814f0db204142db8a7c820b07a40338a61081e22a45288b47081e184435b82c3097e0ea421440db81aa019c01180db1502280c28e8341020a055407a803f23223a7a0aac341143607a40aa803f1515055650d80671502041454989e90a3a252c52b823f1a723c148958903120218bc31682991e16301c3a6823b0f45036e033815503a2036c1a080c71db628020e8ccef13fa0bd483283412561055601186f70c2215dc2d385ed0c42308483240db81aa02e435b80db007e0afc18c91910f6a055206dc51d047e036c0aa41a780ce33bc74f40db8c5618a46e885a923ba348c8958143023e1ef206ac0db01aa05be22791ce81b7019c06a80db028a01d43688901167e113c9198d9882cb36645158edb13b1057e116857481b7019c06d80d50582051403a91810da227cc51589bd13b2240c484890b0b562d1c5d388ed0ff2057c8b386110d6e193c18492611a91057e4ec85ab13e6022449d85c90e162d2451286211f2e0fb41a1843102de181a0acc9c713fa3f1c53040db876a03540338159086a057c1d9814502ca464406d8435080a0fac35b843f1fc212bc228416581aa0564202839a82bf) (ReplayFast.packedGroup 6 0x6c60098a9c834b004c547418d80262a120c4c013154905de0098a5a82e3004c144416f802627b20b2c013146905763678f050546240c24484a282b70f84202813502b60dec018415b8e0a055c09a826082af0f8421d815682ab301c59f8c31243d02c600981eb0161051e8a3840122c904f621b9000824307a45f3812103f504ee5218a2f0e02245a058c1e9016104761f0811c826f180426782a2826314b43d5411d87f645d208ac6d11206007c511410f80262922083c3e10229036e06d8a3881fb301c59f84150a5a41945c58c3123c200ca073cc07167e105407384ed200103b61e08032804f060c01340e7967e036c40b906480ef1e3411a818508d644641e1807700a9036e6038b3f082a40048328c311eaa071c01940b58026052c078828509aa0b7405a83b881b309ac48140d5808a3df418940c98da224244768903168e2404206932501b2414c02c40c58d9e240459f8cf912062dac388890911da0b2499280590dba06bc4458b64816b004c0a5828509aa0b745d140a383d60e52040c27509be022c6bd407184ea137c10f406b84ea2dbc09181f880c308b43668903174e2d1c5b68ceb18da3524332830b03da03b43b1839f04e61384718405f881a431c05a8fac80b31b444808c07167e30c4065404b8da208244ab8902804f09ec0134023835a1242010c30b01c9004e0118013118e0fac3c282f91f664b2c2a8804b040213fc02c806100be269c01081950bea2af4123828f01d608740c98197029203a408888eb002e1054111852d045207ac051858500d61d0c49389251066302c46b8e952016427c04f83ab085501ae14a829306de1b7492086e680c3004c025805909fe008c46386ad0d6e25aa025c0130916018401080eb01020b8c03580c5157a04440118013118e1c7c965802103261e1417c8197010206f414883eb01e2103c0f58fb311d608741238195009614b40a480c90e86088c2c28927124a24ac419883f1096229c46b83cb1d2a04c403840c58026008c0108fb3118e1e1417c819707d602040de92cb032623ac3988267052214b476f874280d7018401080eb01020654009802303e601ac55e818301a9020601180130f0a0be4010819703d63ecc965819311d602040c2823501aa025c96c828b018903560118013118e1e1438f8da4818b008c009878505f2065c96581931f66087412388c707d61cc44d38267070614b406485850e862494425824f09e20942040c02101e203a4044828f0452008c00988c707d61e1417c819703d63ecc965819311d61aa42968bdb167e301c3a18b35201501ae07880e901120a3c11480230026231c1f5878505f2065c0f58fb3043a01cc12385510e62269c13383831c2220dc4198b510ff2025c0358149002e30d415c80cf028205cc405835303b206943ea406b804616dc14040618026008c4638617021e018404b85b3197d018600980230c2e043c46386a90f0a0be4030818914590186009802300c20b8c30b810f118e1aa40c489ff13ca008c00988c707d63ecc50b92cb151210545318a91128e294c033c2211a71018600980230c2e231c1f586a90f0a01840c282351b4e44642458055041a0b340838517042a169c2d9809b13fe0d043678901180e39a2030c0130916004c0118617021e231c1f592cb0f0a1cc44d38401021a06341ef817d05ca483c22c404f96963432025c0230f0a4c6423a83f91896116402781e51ec900de0f58fba8027008c01b82b3006e004c011804b084a184403082c48097004c0c98037050a0a3c02581bd00e60874033819511d601ac66682bd0a3a10d2035c92911da336424b406781fa008a030c217004500de009803703821bd404b86c308f9015e7638096806f004c078804b037a0a140118193006e10940ca80d5077a05240738096806f004c2758013043a064c075804b037a0b8c04086b700461e0c30b80568027008401187830d6e185c02b8013056610448c34013804600843c186b70c2e015c09b8021023a008c3c186b70c2e015c0258c2b006e0b8c009827f06623b1c20a84bf04ce309c1c183a7145a165c2d385c10d9e240c5d388a913ca2c7479981fd14c606d42048a548027004c0308021023a008c3c186b70c2e015c0258c2b006e0b8c06d8d65061225444f78a6d153228dc260840f1f5a10a42c288911132217c3d98f331e921d140b385190fb9004e030802300421e0c35b861700ae00dc08e804b05c6147485f80c50412004c51340618042047401187830d6e185c02b804b185600dc4f189fd14c229fc5158a7d0b663b1c6b28a8706120fcc3548061113a168418f8e1680c3103c5a38ba71e1610b42148f33028d004e28e86d112022cfc39d862d23c2240c45384c1081e004c09f849303ce01ac1b687e280970184011804b00ce03f6208809680cf018435b80370096105416e80eb00461e0c30b8057032e07ac142811d043a03c4260813b0b663594033830907e6064c1748fad19a61ffc14a82930b0a224442f813f072e03f416b413b812e012e03080230f061adc30b8057009604de03c92bc8097018409b80230f061adc30b805700960acc20880da80970d04030813700461e0c35b861700ae00dc20a804b0d8e16cc6b28067061204ec4f78a370fda29b41be84c1169a16bc4e983a514b904ee1a090bf0132289a025c1370046))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc08a80838aa20b540df821702ca08340e981d1049a055c0bb808303ca05bc04481eb223e16bc4818901121631b45d38417180e1fe42508cff01c9020e0df82d502ca074c0e8815702ee09340f5820d042e15440b78d39120624045a38ba7082e3a4455f8c071e923ccc7aa81d5097e211c18781a7085a08040418ec311f61e7c055818b0ea107566628cd3061e10220d3c235030a1e341e181a682af1e342d98403030e07940ea86c7067a310c0ab805483ab080411089a083a700fc0bb822d03ca074c88f816e83a708b40f2803f0b66240455f8dd312f208020dfcb5905720b542a88b4716d6235c00f82b1170633b4517913d22e21f4c368802d0caa078c02c8901121621a44078041008a18bc59f87f90eaa074c39e873b141606fc28b89d9057a26f440c8f9703a90af636385b324723b8215ccb59045a00fc16a8ba7003e2fbc5128a2f0da2240455f8c07026a30ac505841713b226f48bc823d88c62e7c03f80a0845b101c202878d0b66365c047841f1a3104d601f84ac80ef01dc04b409187c20c5c8408d7680ef2a444ff8a41039e01dc0148135128e069454489e514c6103492e86d1120624244808b4716d6235c3d78b3f180e4c9467687d31862078c01680cb102e21a439e81bf045a294c2d78090845b0cb40c389c91032075657e83110b0a179209ac60b097a3cb409a41cf812e2c4c0d24187835a00420abc17d083e06b42bf407780ee2902094c0250d5d01de04b81a500522c4c03688f3080a1aec1f0807701821aba03bc78d07c204042038405020e01540f0802700ee0a8435d8035063645542284101880e101420e844106ea03e2026ca37003e2822019c903003e28b2014c0330052055c026824081773be40de404d850a064c28e814b098a03ac03a82d5043a025475490d50c5a18bc45d89250e7e2c6c7f181e911dd00a601982410066052c142804d01e213540c980eb02ae198416a809505ba33f42068cf71232244c48e8d8718162cfc6ad8ff718fe30c48f08f0d0051013601982410066055c03a82d50176065a019c04d147e0134525804d021e040433080330da104060268a4b009a043c08086d1009a117451d4101809a043c52581570d760b54202804d0da2240c4808b6b167e3e041f083e7041227d45218187039e2832026c661009a27f40c6894502520754530810103cf0a7c48141d5809a055c543812905aa29fc4a2818d13fa198401f8a510da2240c4808b6b1c4a039e3e980e702f106ce11e8b5d102e42bc36e41798ac2078c0a6c4cf0e1d0366265840f0da2036456f4129809a2a1c4a2818d13fa055c2d9812914c21b44481890116d6007c59f8abf180e33b451582d514fe3a343e98c31019608f48f08a150a2e0b0435384e70d8e0f840858178825301340ab807505aa02ec515404d82520624026851d02ae16cc3688901167e301c39d86211bde4042026c12903fa062410b8157029a0744368890312022cfc603807505aa0834113824d009a4c945e191e118621d3447781e90152105c3d1414d8252055c03a82d501760592094c661057a04a4368890300662d1c536895105722822094c157057e0b5415e86d112062dac0948a6d045a282454c8e3915be1c4c38785fd03ee06cc20488a882531b44094845d13f104a636882c3025208240a681e703a90b0e22e8a6483ab056c7ac82ce829b48540ad91f682531b444808c07167e240c5b583e10d8e0a840ea84d523ee25047908523178618840949107029a37d2160c2a10d8e0f842d981c5116e3b8411a902305361a2215fc2bd00ea457411886d0857b055c368890316d60b5415e80bb1bca17d41294033898a242c6ad87f912022cfc5cd851d05be1cec8f081e71bfe407401982cf08ed02ee01f86bb080a0f841298be1087202ea15ec15705aa01d4368803f0b66457495e893b12f2240c00f8a0b02b628ba0abc097152229f40d2815714c6117436842bb87c235da15cc87512ad0ace133849e8563074400f8a26853f2d1c2658c7f12ad08c6513845d02c904d609a92d682af055c04b41879c4e061c14f415b920624045b58b3f1c4e0aca0abca411522069403a823114fa1b445168901167e055c4ff86d112062dac713890b1ab6240459f89472266294c54491e11da21f4c0f188a102a9055e158840502b6055c24e423194fa27fc35d83190b823f6403a86d1145a240459f890316d608c419482b884631704102820f04610ae67138a89142e0ace3e98187039e078a107c901167e14742628b5f23c2083a158c51d26090a7e3e981e284630f8435d823105362f84084868885272e840c2805d210200d419a912112c90a36150818500ba08d469d4289a0ca36dc25d4283880a101c083828321be3cb44da428387a60e1a140c62905a6076a0e9c81716ae1b720e7ce1f02521cec39e852703a5004e00981ce84ff004c247427d8026114a13bc01304ed01ee009807a8037004c00d4239802608e2135c01312e9038e00980e284c3004c8fd425780263a6a128c0130595093e0098e00849b004c8c1422d80263e4a115c013231908a600983ba844f004c89a42238026477a110c0132329087e00991a2817b004c05e404d8026013210bc013129d0846009829e841b004c54b418180260602100c013143d052e009814a83fb004c50341e5802627420e8c01314d5) (ReplayFast.packedGroup 6 0x14b40f4832d080611d400884bf00be0d242c2803b000e22744388e171fe20c7c1cb835911560c2464340678172198436882090096240c48089f914ca28445b58b3f157e01463e98e25036605e2026c00d0036008c330804d00a238d403b850d0481013606c80670099036607c814a80cf30ac20a86d11206240429680fd16d6009455f84b31b2a04aa028c029004e0b540068023003616cc02881890326282453689ef146e09b4265801f113a240c69c8a5d080648e428b8e15063e0d641848cd311321ecc6c24051817230ac20a866101b201440a5824701d6065c07881bd043a09b414884cb0a5a3a843d34051882a014410b81fd02ca05dc0e8816f0402019c10640d9817230ac20a8661080648e423a80110a2e12fc06c814b048e03ac0cb80f1037a025410e826d003e0a4438a87a7124a115c4898f690e86212442f83e481b330ac20a8051042e07f40b281d102de0884100820d07fe0d2402f883d113a24942c288fb12fa2ebc4cc4051809603644fc400d804e00340288243015f16cc0e2409f89962d6a028c051004e16cc1c280af056a22da028c00d00a101de093819280a327d408781150481009615889f8801b00342568026801b00a4013878d0906089415585b3001a009435288b7038a408c87381ab0d11009615580510d8e0a6c84082da801b00a4013848300361b1c01182d504fa0094088800d009b062403b8a08801b03ec053800d01b6052a006c01d082a1984006821703fa0744106816f03ca14b41ff889d1ece385c04f831f115e039a006c415009a347c00689f9140207742868e9f038e016207dc4210d5d03e606d819681cf105410b81fd02ca0744106816f03ca087c0f592a511222184134885f0b0a059c3ee404d81b227e42658d5e804b008c01480270036120c11280510806007416a838105561b1c5f08035062e0a6c1d6903b014e12fc18f82190136013401280db81d603a44c080f0809b07f40e881e503d6013a012c4151e39006e013802300521984181803f0036013401289111496090410490b7120624045b589f5021e28e407380da809b04d4013401b804e0c0c014878d003605f40128135074200a40118027026a00940a380290046009c00d8025026a1b444818901167e2afc09580f90c42419402640f980a200fc2d98cf4804b00fc2d980251dc1006e014878d004e0c0c01180f9003642041298be10a02060c80680fb00aa1a1c93783d505b1006e0138029004603e42d9810103e6006a0a3c193051e03a40cb85250379006e01380230052051c368801b01d6129c0c941478f1a16cc481890116d62afc0958d190bea2f84388818304ce0bc461282f682570624110822a820300fc4bc40f9804a43742d9859b096e0f5422c40d99a3e1b4449d81e7144d009e013809681770d2c39d402794822a444ff81cf004600a433080d9034a009c368890302560694368890316d6389448587f912022cfc47986610176458c07c817d0f1a182c9828ba10202162205dc78d051a0a4a013c023034a198401380ba8257251c14f8a62804f008c06c81a5039e00a409586610da2240c480890b16d62cfc3fc8e2522c6009c07cca5301ce2a22013c60b0e0a444c98280270bd6145c5d0837701f104ae3c6828d11e60a4a080cd2f1881009e889878d00aa3cb40f0802717c2051a07dc2f705e60a840f940d9834a00a406c802281df188478240d980da198405dc94701b2298a041cf3302dd01de51b89d3130229b2011c02900ee020c05d8023048102ee01481ad00ee020c0a580eb032e007c41e819301f603a401480bb1ba606f407784ac81f7020c0148077017603bc12085b30256055c20f82c7080232fc07d843e81df06b401f841f01de09043c6847e8177020c075819700ee16cc01481010176106c5f08d19048102ee03b90dd0106052c075801f107a064c2d9817101d2374c05d4171810601dc86e814b01d6007c44e85b30052055c09580f1081a2c345c2831f1d061aa4252845a820343740a58197003e20f40c985b31df206f46e980e901df061c120408380ee00a404180ef020204ac0d68106820306b4085841f07c216cc08382eb0d4e1aac14d8c150c16097a077c101025606b4077412b8b660d5a077c10121ba008c1f085b3034e01540b886bb05aa06fc07781090256098a0dfc3e1087e11040848eb4834f0f842d9841d037e10fc181833e820316cc0d381ad0201069e355833d03a504061f081010d460a6c16a8035021209940d3843e83a71aac7eb4171a1ba16cc02a802307c206fc07782651d06167a077c5b317c203bc0b8825c837f0f8421f8441021234ac18e85c6834f10741bf4101867a485a011c10103a6008c3c685b321ba069c0c181be83a716cc0c28187034e06b4085841f020e0b1c17586ab1a5e34aa0d3c78d0b6643740d381bf97c2096c34741a78f1a106c13d83c303e904063c683e10d760c0c2028407045a04041f39081020e3cb415280548107020c093c1891412347c51b408380ee00a404189f513e616cc16a8a01037e26e4368890312022d1c5b58abf1ba627c43638127180e2cfc0fe81dd126e27e4186925d034d06fe0fe8937045a27e418686d103ba49744818901168e2dac59f8c07034f4c9491d8c3101961f0c7a041578d760c0c202840708d642f42264083805201dc041810f0052)) (q (ReplayFast.packedGroup 6 0x2a0450d8e2703d224cc70f8ca90f7e13640978dff0f7901565bf8e27008b319c3a88d3f06a500ee7de81370a7500ce25d80228053069401d89ff162609140148033082a0154548805b142e07a432c89e51206242448085ab1266229c45487af157e301c09b806b00ae01142958066808b251c02b865510b2200c1cf841500da011414e8c93015203fc0a9849a80db27942d5806792aa06740eb819a80af14bc0558e6880ab00cc014852d00aa39e4782405580661054014862b0cb2279448189010b562dac09b8b7f1c4a0552019cb13005200cc00081c101be015450b80c103d2019c32c89e5120216ac49983c5167e2e246db895524ba015c53191910d7610146964067810201ac53182872695015e000860124ba298c2028407172e2b6c2828a5280ab037c58983e1048a00a400082050542015c32c89e5121224042d588ed167e3c145c4873d0a6e23bc0dd81b70cde471c2fa8a89097a17c402a837902161a2202bc621136a4642005c00b17ce24e2027c40f013d012e5bf855519da0d4a01ec537052a1cfa019c1a514fa27fc01e80331ca600a402581c1098a27944e482390b563efc027404b8052394c000804b01c500ce01e80330072015c53e405f80b628aa02eca610996056202bc1450382000426286d1120624044858b6b114e007c60387f91ab6254c7138de522c62a2c029c601009b078c3fe8bf31ff23a2c5ff403d834a29f401e804d0072070417184c5005227942d58fbf0546013e5b78a2d0bee099c1198a88809b00040718a7d13fe0b8c014804b942e27940f488d10b560f14035890112662cfc70f8c6712aa180426c82a2807b29f4019803906820ab436281c1046a1b444808c07245a0852019c03300770d044ff403394fa00040718033230d00d64808b3f0002088c4d7803c806700043688901167e44cc7908027240900a60008a8a804f188400d402386a6215c246867280370a844da4019867e1a22001d0f908da03aa000c00100060b8c10d80ae8007025c00189fe80232d1c5c1829e800f240c00f82311455000e1a0800180023b1c520800100ae000400d80011d8e001c011800100f20704013800314c6285c4e484cb03d2013a001c1c1082a02dc4a383151512298c50b89e5099607a4038800314a634e42d7890320fe007c0da85ff0031000e0c28777080611d400886df00060ccc1794027800e008c0008079016e07040368a89004e251c50b8a53139227940f480a5223e16bc00b8e4f1202242c2c28abf180e1fe41db83d7019e058c4ae4027800e00042358e7b011e01742638fa9030a1aec3bb928905e64a6401a40078002001c00dcec70349001e3308001038202dc03c8027000e105401182090da2006c0068a608037132c5ad804a800f00040e08007034a1b0c01f826b02ee05bc45185af12161b3a003c00100f202dc0e080071586006a003c6610002070405b8079004e001c4f2894714a629f40068d38800f198400081c1016e01e40138007128e29f40068364800f0c642e0800100f207042378e730bea2f8486480930d5a112c001812d04c6001a013ca7f1292131428c84150da2240c5cd8b6b114e43546dc895309260e2c4b04023800201e405b81c1040a016c01384150046052c0518073032e03c400f826d0996227445d88930e2a03a448c891306ba00a46c3888710be145c1428cd3092a39a470a83bf065e2fec2ad402380023b1c000802700f206940e0805b004600a48db8a2c80530d7411a818502364222013c029012e00a401381a480533b1c0004027800201e402d802700da00a401989c914a6447c4f24029855a1ddc235805d098e37e2013c00100f2008e05b805b0382006e3688903174e007c5f78a2b145e003628c824a800f1b44667890321aa28aa000c001149600041208001009a0914006801b0046043c00380b90cc2012c51d4001801a008c00d8415004e00040c48193141229b451084cb005201244e984a914ba02940d48c6d113211843fd833902bd00a600081891412008c00d8415001a28840f48a6d032601c42658951009a091401385b300520b544f78a990076145c91c8a5d1a72240c00c85ff016500ee4f7818903d2064c03884cb12a200ec44e89031cd2385469c80a9063e297420183590612334c448885f120a124a01dc4cb03d2229c45491f3003100060268245001a006c0118001000f001c0a580eb01d203c47b681bc800f105436882090a5a240c48088a7167e301c5c58c31200247848058e17023223bc029875080030134122800d0046006c20a802700520b54003814b048e03ac07881bd012a0a3c10e81e90a5a00040388019107a2274492900b1eaa063c24c8e21052e1d0a00cc4cb16d61c5c0594001829607a429684cb048e02e433081492472000440a883d113a249400c858500761d0c1058baf0c5e126201dc5850a5a052c1458299052e00ec1d7836b08b2124c0b088ad123a4b2438a403b8932121c3a640198296132c123888711562464103871504ea09cc325839f105a234c3dc85b1003206e2000c4cb03d22d1c5b588a711521c54103849304ea09cc204800102cd001e20a85b300ce085c0fe81d1040205bc10681e90a5a001c0bb85af1a7241fc4818909120216145d388a7157e301c103897d04763d540ff84090f3e1d44710818b052e37ec0d181c8800f) (ReplayFast.packedGroup 6 0x10b478e80690159019600091cf0d8e101435783d3042605d46cc405f8002473c06189d911a2240c5b58b7f0b5624ec196803f230201765b680c8806708d404f40238da2240459f8cf9157e2d744818b6b16fe24244768ba7041200043028023006618041f4866d0502267a019c3530065008e67c800114aa37442fb8d5100460e3c40340538b5215442118283231228641518e310c46014682f8124809f41941448663029a0d4a026c6cf006204dc481890116d62cfc603841516fe38948e48c3106a612ea019c82b03b601145ae8cf9006501168c482d11431010602880fc806307a4367806b120624045b58ba7167e2afc5bf800b006100ee0ec9060806b18041f482a3072601ba018ccf916ba00ea010d0472255003604483cd1f2d001e0148001000e07f40c681b1001a0b8c10081e9004207043688519082a240c4848901121622a45a388ed157e301c6ad81df1c2a343c75681d1007e05dc12b85a917ee41d419187bd1c423822010c029001a0b8c0038201000206c40c681fd042e038c11386d11202242c59f8abf180e0fc46ad8c6719f21d34437802102ee2fdc0c79075096a02946728419014205ba010c32d007e074413b8ff110510036003818d03fa00a400681e518f2240460381cb0002001c0c681fd001a079463c8901180e2cfc01482050362038c63382271786478405e807511de04f461880670499003601486c70002001c0d8818d03fa085c05c800d02ee161c481890112162e9c6038d5b0042070428c8ff917ee3bd483a809b0282257c862808302c90086003818d000206c400681770b0e242c6ad8901167e242447685a904ae02e40718c67017e089c83a8bc317ee050c3de400d800e07f41a080290d8e000400381b1031a00fc2db86d103a209344818901121602645a38c071ab606241a281c0800f00a400381c1007200d401882e300421b44104890316d6007c712800d16fe0104026402185c60704000803f0da2240c480890b168e2dac453801f180e356c1148021138e013c5304031806a001c01c80310682070436889031216007c3fc9163001a017c020c6d112062dac5bf81c11c4a242c6ad8901180e007c45384c500a6379201ac0070072070401480b9006a010417182090da2240c5b5801f1c4a00340228b7f009b285451581e903821b444808c0714a216a409b805703c60d4c20a8701157e2424476873713c6013400780e10b6a0fba026c5f50bee027453f400d8002240c5b58e251216356c5408a57135e254c6f28ef5001a2582020c00700720d040148007006a02e401c81c100021b44481801f0082017c022c1c10da2240c5b58e251216356c4808c070d8613144a985191ff230744c24041935e03d40084035800e00e40e08737000200a4196803105c600fc71c86d10412240c480890b168e2dac453801f0022301c6ad8e2516fe008450a8a610aaa20a42658429005a0bfc9974031800e00e40e0800100520d0401f86d1120624044858b4716d6229c00f8c071ab6004402f80219c4a13144a98de50c0201343e889408023004453340078002001c5018271000e11144fe800101c6240459f8cb70e7e18847d8828b136a4af2003c3410002038c01486d112062424480890b17362dac4768b3f1ab6001c49b89fd140611146dc91e108ba27e401f89f70b522fdc7f380450c061c440d78caa800f0004368890b0ff224046038abf167e240c5d38b6b0052038c01a9163000e00845408a15138e2dfc0f48cf916ba2e240988e1b0ce21d44407804b06a61d545308601206600fc35d84050e1e01f408992f880430004368890b0ff2458c4808abf167e240c5b580e3004200fc0188b7f18ce019403b890b1ab6240459f87c5141e47843e5403180021b4448587f922c624046038abf167e286c4e689af03d232a45ae815b1caa03b439d40219202301c55f8b3f12062dac00080e3011e3a8a003c0010da2242c3fc803522c6240c00f8901180e2cfc5b58b470052038c0188a811456271c4f18b89000e294400e806714c23a348dd8ced011230c4010401d980e2cfc00084150699001e014800101c61b4401882f5006a007401f805d000d00c601a80290002038c3688903003e0074102890b0ff2458c6ad8901167e242443c88ed16d6083c003823f00622dfc633807300ca019c020805523c202fc1f6924e80830104294816d0f960fda033c3e10d761212032c9c10a460bb2018c9cd14ae27a44d780170e7e4784822904711dd001e01f85b7000e08dc04883e117c60d8c3d0806515fe0e8c3538441006205842a4403580021b444808abf167e242443c88ed12062e9c5b5802901c602e403c800b006a2a0450a89e305ea2dfc0f48cf916ba18145c486710ea21f84025835314c2180401f870f14a20e4c1c7835b068e06440ff8dbf1ab900d600086d112062e9c005890b1ab6240455f8b3f121223b45b58035007e08fc033807700d900d64808abf167e240c5b58035011f01dc22e8a1080f31b44481801f00521b1c11a807918ae28aa03cc0010052038c368808f0172240c00f8095015224ec03c40a9846a00a404fc6c718ad025605c8001020a00d2047c23504a901e68e082ed144901de67c8b5d00a901ce6338b7f137a276451283ed20a6015429487ca80db28544eb8a0f07da0cac137905302a20152033c001047e))) (q (q (ReplayFast.packedGroup 6 0x1b344818901168e2dac59f8555007a36547e080dd002900360a28001140624dc171821b005200fc35d803313ee27cc2c380dd12022cfc032400b8682002600080070aa200a4005800914122a7c4e9895113de1b442d58fbf120624044858a3716d6301c3fc80111c7229b4025808916da202c81b800d02e62974066804901360a8445b40118002002454f8a090016274c368890316d62dfc4808c0712121ebc5d389ef0b563efc51b89510052001c01f8a5d006a004427d8e25213e0d4c3a881d720c1004621189510aa20a0c033915f14420a8c30287c08013002c0148001000e15440048937140626e44ea86d10b56240c4848b4716d623b400889f7007e16dc18689f924ba48ec0648603084e03143108ef913e10046368890b0ff224243d7890316d616ac01d80170042034c389811f024608ba004c00b0052000400385510012006401f84150da2240c484890112162dac5d3801111da2cfc55f8c0717161fe400e8052803300240058001018608fc3688901003213ec00e804c8033301c59f89cd09f21054296909f02622e2c0bd40098052001c2a8800b0086000401186d112062424480890b168e2dac5d388ed167e2afc60387f922c601145bf800900a608fc0868019009e00bc91d86051421014e5c48b7f22c60cb42db807103d22d7467c87510dba012c40489c313be378c64a86571c3616ac3aa8df101a20644189400980021b444818b6b008a2dfc48587f922c6240459f890911da2e9c01480070aa2002411f810d0032013c715802f92161fe48b18901180e2cfc48487af11da240c5a380211386103492e80591862078c31591e11efa02fc39e800f0a2e471c1ee81c30bea272c0cf811d067605f483b8cd28043240459f8b89002e00d40108353005d013e02e8a4c803326dc4ee89df06d2018434e8d0c80132dac5bf9163065a16dc71580190b5626dc4ef804b24ba202c004875526650066196804f1712006431580d480330f843a8835307060062027c53701de3be2022c0010da2242c3fc916312022cfc4818ba70052001c2a889cd2282299c036808924ba021c50d82a1008a0d4c40587551de20332022c2730405010e02f80428047002c0148001000e00fc11f86d112062424480890b16d62e9c4768b3f157e301c3fc91630086019c141804516fe2e24011804f16ba33e4302875106a61804151838f0cda374401a9272809f014c5074023800208fc01189d6808b00044e689e914ae286c54981e9014a105c11e40438da2242c3fc916312022cfc4818b6b000208fc06191cf13b226f45128b7f1712005c0108035005e0d4c13a80850e26047c117402f92022cfc48487af09761d4439e8f7d07190086368890b0ff214dc010400b800201140058937140628244ea852d11a216ac782890101ba3ec459f930513e5002e022800100162a7c4a889ef082a23442d58fbf120604dc5a38b6b114e2dfc712802d0caa2214401802f14da132c7db8fc11aa2357c64d81f700830bf41b8852b008500be005895100022a7c4f788d112062dac5bf80450b5604dc71283531202301c55f89090f5e3efc51b8029007e13ec0198a2103d2015c037400b808a00a40038551008200bc026832d007e1b44481890116d62e9c59f8b7f1c4a002c038804f00610136000823f006224e4026402f8082000402280290d8e01a4368890312022dac59f8b7f00e604cc6d3826721023f04388802f0bea0ada039c0010da2240c5b58e2512022cfc061893b0a5a47840414069846a001c0c28029000200fc235823f11e603cc367809b1de62402020c045005200044a592b50066286c036803f047e1b3c481890116d62cfc55f8040808b00040228937140628244ea88d10b56240c4848901168e2dac4768b3f171200f44f88cf91b6e1b74034830d13f248ec45f805913e6180c2138e310c423ec4133807280d3001c23586bb080a101c226809306bd00f60008a03171224dc0148235006627cc01e819913f21aec0324045800e06140148001008a2a7c4a889ef11a216ac7df89031212240451b8b6b174e1ebc55f8033144207a403c8a6d00d2012c06b806f8ea237ec0c5819a80d338e40008a9f13de23444808c070b56001c01483af20720384796809b0bea457c08e841f02d1011600080c300d201bc03b823f0d9e240c484890116d62e9c4768b3f157e2dfc005804503d22d7467c860500fa01d4041c001230244f402c407d800208fc3678903174e0114003807988d61aec202840707b61132022c001047e1b3c4818ba700162dac5bf8901180e2cfc48488ed168e030c0148007141e282c4eb805324aa28446758c3100962db402c84bb03c63df400780450bea130a03bc06f00d2001c01480010aa20cb401f86d1120624244808b6b174e23b459f8abf16fe002c03881e916ba33e402f807597121d4402589df0b5601ac1a983830c024204151838f0cda188436d80739882110c5aa407193ae28442d5805c80df01a40038001256a286c1f0806d0d761014094406d83d200044a591410da2299c0388903120220a41648ba7167e2afc3cc8ca9019501a600080c3017200a40038551040a08d401991cf13b2029c49d88d10b56240c4848901168e2dac47687af167e301c5bf805f144a01948c0913d00962db461887e70976016439e8f7d017e070c0cf833b066e) (ReplayFast.packedGroup 6 0x2c36380070002086c62b82c4800b00140038001001600240a589170e02065c28a82af029631dc0754009800a07040008007032a03ac123814b050a131400482af043a028c6f28919122624746c3883310be356c00680f1081e362c7e5801105ba01ec1038472802313142078c5f01020fb46858ceb0ac6147c12481fa801b001c00281c10002052c00482af001600fc13f40098012001c00282850382052c26282a701d6016c0de81e9056638fa004c0050382001c0a58285098a03ac7da8196800b00040038193032a03ac123814b002a0034296800501e2331c10e8705001206f40f4802101020062004c007032600040a58195198e0874382852d05424c040094005802a001c0c9852d051e00340058001032a03ac123814b007e05242d6800920ca249c492883f18162dac5bf8e25000a0abc10e83e31bce05e40eb86dd002200cc0de81e901560a641054011a13e03a2002c007029603ac832892516d63894000819516fe229c4938c0b007e05242968415048a172400881bd03d2221c002801d1a65001620a82470296133c0f187fd104a0014190830508ca126c05580fe80231c1436382a10036045c86f4009801600fc4798007029200540c9852d082a0a3c00680090aa200040ca80eb02961884475862b0c52006c00881bd03d2008c0748017014a339412c86e7113a229414c8b6b10861b7471288090399008e620922516aa448419a40198b92132c20780bb0e7618043018927124a192c44388a7003100860f484cb081e18a431586230c42018c41e8925029e12ec023804b1232244c443885f0033124c18287d8802b001c01180f1051e002c0008193002a0034122821d032a03ac0a580190a6e14d401281bd03d20f140408020804b0f8436382a10066159a00cc007004603c40008193002a003410e819501d6091c0a58ccd124a2dac7098267057600640de4023800e0a3c004800b0002064c00a88eb001a0f8410e8551032a091c0a58423007e1aec20284070292008c28b843f0882042495780251fc24a442284025830a11ac2bd40238b5a33347028399124a24a40ec8b6b11da0144709402183d2091c0a58751171e012c0818919123e3da424c84128033381426e843c802b002c00680192102005425e811d1e5a0bba00ec7050bea45ec24940198c2604e2009c14b0996064c39d8251124a099c45390e701ee04fa006c00700020b12004c001000e0a140c9819501d6091c0a5800d01e2135416282dd0026002465b8027037a07a425c80810096349c05a4009829613540008193032a03ac004832d0cf900565aa827b088500360058007050a00040c9819501d6091c0a5803f02920a3c2d682dd001a32dc7068927124a24ac30086031066302c5b58d5b031e389c685839f0e1a0d3a006c007050a0a3c0a58001032a002c01f8149032649fc10e82dd058a0fb40c080eb048e188400d81bd002200340f98113002a342c15488b902d612ac84d40158d76052c25f84c5080a136c72d922480231c1413d8ab8801b001c07580010296064c2688197032a0fb412380b9001a342c15488bb11722dac59f8e2709690036475814b097e131426d8b5502fe0b82005c007012d002626a895a800f002401c83410052002400389170e0200e428a81c10002002c10b81b1041a059400681d10da207bc1008f5702de07942d58036801b002c00480070052245c3808165007202c428a820d000206c410b81c10aa200fc0bb85a90b0e393c48189091202242c2c28ba7114e235c4768c070ff205bc799800d03ca427c63480e500fe1d8c21581e30bb2417a006c03f0382105448b870102ca145410682170ef20614235800d097e004428b849509260d9c41a40118d86160475383c9221d002e0148009000e245c38085150382002c5ac800116d600942659160801700a40048007122e1c0401c85150382000401f800b082a08fc3678137120624244808b6b174e007c4768c0716fe38948b08bef027627641a981e3097e17dc0068469137900363bc8d970a864222005c0011462007c481823f0d9d002600481fd068200240c48001036207f4003855102de030c46885ab120624044538b3f157e301c5c4800d04022d7467c8751110200440e8824d002a006428690170476002a00ac82911a2240459f8b89157e2d7467c874d10de301c0bb8ff1192e005200cc5ab11a2240c5a381e90032214c00e85ab11a2240c5a38019116224243d78ba7042e0d4c27281d91abe21540d0833b133d00562d588d112062d1c0f4801912022cfc5c48abf16ba33e43a888530dba24243d78217065a005400ec02b04f2410200ccd45011607e200ac7b703b20d4a008c001001206c40c4816f11a2240459f8b8903fa2afc006820116ba33e43a68c070052085c01f8177002214b411d818f0f4500460048029007e05dc00081b1031205bc4688901167e2e240fe8abf001a08045ae8cf90ea224244768903174e16ac05e8217000e0a0c106826120be46b40908352801b000400481b1031205bc4688901167e2e2460389090f5e07f406180bd040a0a84006824d186216ac008862b1efa43dc39e401191de3b7439e9301041900360008009017a06c40c4816f11a2240459f8b89005207f400e80668017312446740098012152c00482e30002002c49b8a03028a031c2d5800d13f2)) (q (ReplayFast.packedGroup 4 0x4b5a005c0031cca00043678903148a2dac5bf8901180e2424476801300d624f40058137005a078c1a988e5002228340f880311496105402b89db001e290c2fb8350801f00143678901180e2afc48488ed0b9202742fa800f01c2388431940118002000c5228e650d9e240c5b58b7f002601ac49e800b026e0d4c00f8a231202301c59f801100b61a6c5259065186212ea005c0031cca001400086cf1206007c5118a4516d62dfc4808abf167e004c035893d0382019c20283e10422292c5068cf916ba015451f8407020e2e2400587511f0e0d4c08e860116aa38c40849198802700040018a45155a000c0f48a0d03d6288c0f6869f0d3a24f40008a451cca1b3c4818b4716d6229c5bf801114761554676839f0caa1e8c4018013049e3f0404681f705f610ba009c003127a000473286cf12062dac34e81eb144607a45068011147633b45228b7f0aaa00b444281ed073e1e8c0258901180e2cfc48488ed0d3e070452587f1171230c402c84bb1efa03548e3830b06420dcc183401180061b3c4808b3f000a016c0338a4b0a0e00040018a451f0e290c2fb815c801b000c120400b8002000c39d90650a2e1014203828707c2110421f92af17a215e2004c003021d001e00189f4800b2904001c007000a0b8c004828f1eae000a004c00505c6) (q (ReplayFast.packedGroup 2 0x3994000806b148a1b3c4818b6b16fe002c51d85550caa200c0168885003e229c5a38005049e103c6a88cc51abe010464d40058006399400086cf1206007c5118b6b148a24f40058a3b00962dfc4808c07167e2424476801300d600140e08a4b081a30c402c84bb1efa1cf48e3866f0516290c2fa811d0216) (ReplayFast.packedGroup 0 0xd000e00240018001148a2ab4001893d0026))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313253 : (runProg 6 (evenMask 217) (s2313253,get4 s2313253 0) p2313253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h32 h43 h44 h51 h58 h59 h61 h64 h81 h82 h107 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313253 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1294 u18 18) u58 58),(R Z4058 u90 90),(R (R Z1294 u18 18) u58 58),(R (R Z1294 u18 18) u58 58)⟩,Z2051,Z2767⟩,⟨⟨Z425,Z3663,Z425,Z425⟩,⟨Z1523,Z4143,Z1523,Z1523⟩,(R Z2273 u107 107),Z2895⟩,⟨⟨(R Z602 u5 5),Z3858,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u1 Z1653 1),Z2368,(R u121 Z3144 121)⟩,⟨⟨Z778,(R Z3984 u90 90),Z778,Z778⟩,(R (R Z1904 u69 69) u97 97),Z2486,Z3304⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3524,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1379,Z4076,Z1379,Z1379⟩,(R (R (R Z2112 u73 73) u97 97) u107 107),Z2806⟩,⟨⟨Z480,Z3721,Z480,Z480⟩,⟨Z1561,Z4165,Z1561,Z1561⟩,Z2305,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z650 6),Z3880,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u43 Z1748 43),(R u43 Z2387 43),Z3194⟩,⟨⟨(R Z977 u18 18),(R Z4004 u51 51),(R Z977 u18 18),(R Z977 u18 18)⟩,(R u70 Z1944 70),(R (R Z2644 u83 83) u113 113),Z3320⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3578,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1425 u84 84) u90 90),(R (R Z4096 u32 32) u51 51),(R (R Z1425 u84 84) u90 90),(R (R Z1425 u84 84) u90 90)⟩,Z2156,Z2839⟩,⟨⟨Z532,Z3762,Z532,Z532⟩,Z1581,Z2330,(R u121 Z3029 121)⟩,⟨⟨(R u7 Z691 7),Z3917,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1822,Z2418,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z1126 7),Z4020,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1977 7),(R u114 Z2685 114),Z3376⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3623,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1478 u85 85),Z4115,(R Z1478 u85 85),(R Z1478 u85 85)⟩,(R (R (R u43 Z2194 43) u44 44) u59 59),Z2859⟩,⟨⟨Z565,Z3823,Z565,Z565⟩,Z1625,Z2351,Z3095⟩,⟨⟨(R u71 Z727 71),(R Z3953 u32 32),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1850,(R (R Z2460 u44 44) u64 64),Z3261⟩,⟨⟨Z1198,(R Z4039 u84 84),Z1198,Z1198⟩,Z2016,(R Z2724 u61 61),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3469,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1344 u59 59),(R Z4062 u90 90),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2061,(R Z2779 u50 50)⟩,⟨⟨Z437,Z3684,Z437,Z437⟩,⟨(R (R Z1533 u86 86) u90 90),(R Z4153 u51 51),(R (R Z1533 u86 86) u90 90),(R (R Z1533 u86 86) u90 90)⟩,Z2278,Z2902⟩,⟨⟨Z616,Z3862,Z616,Z616⟩,Z1693,Z2374,Z3155⟩,⟨⟨Z787,Z3988,Z787,Z787⟩,(R u6 Z1914 6),(R u114 Z2578 114),Z3308⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3545,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1389,Z4081,Z1389,Z1389⟩,(R (R Z2138 u44 44) u58 58),Z2814⟩,⟨⟨(R u43 Z490 43),Z3735,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1565,Z2311,(R u121 Z2935 121)⟩,⟨⟨(R u70 Z664 70),Z3884,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R (R Z1794 u67 67) u97 97) u107 107),Z2392,Z3204⟩,⟨⟨(R (R Z1027 u5 5) u17 17),Z4008,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,(R u70 Z1950 70),Z2664,Z3328⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3589,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1431,(R Z4100 u32 32),Z1431,Z1431⟩,Z2164,Z2844⟩,⟨⟨Z544,Z3769,Z544,Z544⟩,Z1586,Z2334,(R Z3050 u107 107)⟩,⟨⟨(R u7 Z700 7),Z3929,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1826,(R Z2430 u107 107),Z3244⟩,⟨⟨Z1132,(R Z4026 u51 51),Z1132,Z1132⟩,(R u71 Z1991 71),Z2700,Z3384⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3641,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1486,Z4120,Z1486,Z1486⟩,Z2261,Z2865⟩,⟨⟨Z573,Z3827,Z573,Z573⟩,Z1629,Z2355,Z3099⟩,⟨⟨Z735,Z3963,Z735,Z735⟩,Z1864,Z2464,Z3292⟩,⟨⟨(R u57 Z1220 57),(R Z4044 u84 84),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2023,Z2729,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3473,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1369 u83 83) u89 89),Z4066,(R (R Z1369 u83 83) u89 89),(R (R Z1369 u83 83) u89 89)⟩,(R u57 Z2072 57),(R u114 Z2784 114)⟩,⟨⟨Z446,Z3707,Z446,Z446⟩,⟨Z1547,(R Z4157 u51 51),Z1547,Z1547⟩,Z2291,Z2907⟩,⟨⟨Z633,Z3868,Z633,Z633⟩,(R Z1716 u50 50),Z2379,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z957,Z3992,Z957,Z957⟩,(R u6 Z1921 6),(R u114 (R u82 Z2583 82) 114),Z3312⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3564,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1398 u32 32),Z4086,(R Z1398 u32 32),(R Z1398 u32 32)⟩,(R (R Z2143 u44 44) u58 58),(R Z2829 u51 51)⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),Z3743,(R (R (R Z522 u67 67) u73 73) u107 107),(R (R (R Z522 u67 67) u73 73) u107 107)⟩,Z1570,Z2320,(R u121 Z2973 121)⟩,⟨⟨(R u70 Z673 70),Z3900,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1802,Z2396,Z3208⟩,⟨⟨(R u6 Z1073 6),Z4012,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u7 Z1962 7),(R (R Z2668 u50 50) u51 51),Z3337⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3596,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1451 u61 61),Z4105,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2168,Z2849⟩,⟨⟨(R Z552 u44 44),Z3795,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1617,Z2339,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3937,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1833,Z2435,Z3253⟩,⟨⟨(R (R Z1158 u83 83) u85 85),Z4030,(R (R Z1158 u83 83) u85 85),(R (R Z1158 u83 83) u85 85)⟩,(R u71 Z1999 71),Z2706,Z3390⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3651,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1491,(R Z4134 u51 51),Z1491,Z1491⟩,Z2265,(R Z2883 u64 64)⟩,⟨⟨Z577,Z3831,Z577,Z577⟩,Z1636,Z2359,Z3103⟩,⟨⟨(R Z760 u32 32),Z3973,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1875 u5 5),Z2470,Z3296⟩,⟨⟨(R u57 Z1232 57),(R Z4048 u90 90),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2034,(R (R Z2751 u85 85) u113 113),Z3432⟩⟩⟩,⟨⟨⟨⟨Z163,Z3512,Z163,Z163⟩,⟨(R (R Z1374 u83 83) u89 89),Z4072,(R (R Z1374 u83 83) u89 89),(R (R Z1374 u83 83) u89 89)⟩,(R u57 (R u43 Z2080 43) 57),(R u114 Z2791 114)⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z3715,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,⟨Z1553,Z4161,Z1553,Z1553⟩,(R Z2301 u61 61),Z2911⟩,⟨⟨(R u6 Z642 6),Z3876,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u114 Z1733 114),(R u43 Z2383 43),Z3186⟩,⟨⟨(R Z972 u18 18),Z3998,(R Z972 u18 18),(R Z972 u18 18)⟩,(R u70 Z1935 70),Z2637,Z3316⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3570,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1411,(R Z4090 u32 32),Z1411,Z1411⟩,Z2150,Z2835⟩,⟨⟨Z527,Z3758,Z527,Z527⟩,Z1575,Z2326,(R u121 Z2978 121)⟩,⟨⟨(R u70 Z679 70),Z3909,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1809,Z2410,Z3231⟩,⟨⟨(R u7 Z1116 7),(R Z4016 u90 90),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u7 Z1971 7),Z2678,Z3353⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3610,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1457,Z4110,Z1457,Z1457⟩,(R u43 Z2188 43),Z2855⟩,⟨⟨Z560,Z3805,Z560,Z560⟩,Z1621,Z2343,Z3084⟩,⟨⟨(R u71 Z720 71),(R Z3945 u84 84),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1846,(R (R Z2456 u44 44) u64 64),Z3257⟩,⟨⟨Z1176,(R Z4034 u84 84),Z1176,Z1176⟩,(R u71 Z2004 71),Z2713,Z3410⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3656,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1505 u32 32),Z4138,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2269,Z2888⟩,⟨⟨Z590,Z3839,Z590,Z590⟩,(R u1 Z1644 1),Z2363,(R u121 Z3137 121)⟩,⟨⟨Z771,Z3980,Z771,Z771⟩,Z1886,Z2482,Z3300⟩,⟨⟨(R Z1290 u18 18),(R Z4052 u90 90),(R Z1290 u18 18),(R Z1290 u18 18)⟩,Z2042,Z2756,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3446,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1295 u18 18) u58 58),(R Z4059 u90 90),(R (R Z1295 u18 18) u58 58),(R (R Z1295 u18 18) u58 58)⟩,Z2054,Z2768⟩,⟨⟨Z431,Z3666,Z431,Z431⟩,⟨(R (R Z1528 u86 86) u90 90),Z4144,(R (R Z1528 u86 86) u90 90),(R (R Z1528 u86 86) u90 90)⟩,(R Z2274 u107 107),Z2896⟩,⟨⟨(R Z604 u5 5),Z3859,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u1 Z1656 1),Z2369,(R u121 Z3148 121)⟩,⟨⟨Z781,Z3985,Z781,Z781⟩,Z1905,Z2487,Z3305⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3530,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1383,(R Z4077 u32 32),Z1383,Z1383⟩,Z2117,Z2808⟩,⟨⟨(R u43 Z481 43),Z3722,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1562,Z4166,Z1562,Z1562⟩,Z2306,(R u121 Z2930 121)⟩,⟨⟨(R u6 Z651 6),Z3881,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u43 Z1751 43),(R u43 Z2388 43),Z3198⟩,⟨⟨Z1008,Z4005,Z1008,Z1008⟩,(R u70 Z1946 70),(R Z2645 u83 83),Z3321⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3579,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z1427 u84 84) u90 90),(R Z4097 u32 32),(R (R Z1427 u84 84) u90 90),(R (R Z1427 u84 84) u90 90)⟩,Z2158,Z2840⟩,⟨⟨Z533,Z3763,Z533,Z533⟩,Z1582,Z2331,(R u121 Z3036 121)⟩,⟨⟨(R u7 Z694 7),Z3921,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1823 u44 44),Z2422,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u7 Z1127 7),Z4021,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1978 7),(R u114 Z2687 114),Z3378⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3632,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1479 u85 85) u89 89),(R Z4117 u51 51),(R (R Z1479 u85 85) u89 89),(R (R Z1479 u85 85) u89 89)⟩,(R (R (R u43 Z2195 43) u44 44) u59 59),Z2860⟩,⟨⟨Z566,Z3824,Z566,Z566⟩,Z1626,Z2352,Z3096⟩,⟨⟨(R u71 Z729 71),Z3955,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1851,(R (R Z2461 u44 44) u64 64),Z3262⟩,⟨⟨(R (R Z1210 u84 84) u86 86),(R Z4040 u84 84),(R (R Z1210 u84 84) u86 86),(R (R Z1210 u84 84) u86 86)⟩,Z2017,(R Z2725 u61 61),Z3420⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3470,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1345 u59 59),Z4063,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2064,(R u114 Z2780 114)⟩,⟨⟨Z440,Z3689,Z440,Z440⟩,⟨Z1534,(R Z4154 u51 51),Z1534,Z1534⟩,Z2280,Z2903⟩,⟨⟨Z622,Z3863,Z622,Z622⟩,Z1695,Z2376,Z3158⟩,⟨⟨Z903,(R Z3989 u32 32),Z903,Z903⟩,(R u6 Z1915 6),(R u114 Z2579 114),Z3309⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3546,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1390,Z4082,Z1390,Z1390⟩,(R (R Z2140 u44 44) u58 58),Z2815⟩,⟨⟨(R u43 Z493 43),Z3737,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1566,Z2313,(R u121 Z2937 121)⟩,⟨⟨(R u70 Z667 70),Z3885,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R (R Z1798 u67 67) u97 97) u107 107),(R u43 Z2393 43),Z3205⟩,⟨⟨(R u6 Z1060 6),Z4009,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u70 Z1951 70),Z2665,Z3331⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3591,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1434,(R Z4101 u32 32),Z1434,Z1434⟩,Z2165,Z2845⟩,⟨⟨(R Z549 u44 44),Z3771,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1614,Z2335,Z3052⟩,⟨⟨(R u7 Z701 7),Z3931,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1827,(R Z2431 u107 107),Z3245⟩,⟨⟨(R u71 Z1144 71),Z4027,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u71 Z1993 71),Z2701,Z3385⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3642,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1487,Z4121,Z1487,Z1487⟩,Z2262,Z2871⟩,⟨⟨Z574,Z3828,Z574,Z574⟩,Z1630,Z2356,Z3100⟩,⟨⟨Z739,(R Z3967 u51 51),Z739,Z739⟩,Z1866,Z2466,Z3293⟩,⟨⟨(R u57 Z1223 57),(R Z4045 u84 84),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2025,(R Z2747 u113 113),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3501,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1370 u83 83) u89 89),Z4068,(R (R Z1370 u83 83) u89 89),(R (R Z1370 u83 83) u89 89)⟩,(R u57 Z2074 57),(R u114 Z2785 114)⟩,⟨⟨Z460,Z3708,Z460,Z460⟩,⟨Z1549,Z4158,Z1549,Z1549⟩,(R Z2297 u61 61),Z2908⟩,⟨⟨(R u6 Z635 6),Z3873,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1718 u50 50),Z2380,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z961,Z3993,Z961,Z961⟩,(R u6 Z1923 6),(R u114 (R u82 Z2586 82) 114),Z3313⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3566,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1400 u32 32),Z4087,(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2144,(R Z2832 u51 51)⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u107 107),Z3746,(R (R (R Z524 u67 67) u73 73) u107 107),(R (R (R Z524 u67 67) u73 73) u107 107)⟩,Z1571,Z2323,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R u70 Z674 70),Z3903,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1803,Z2398,Z3209⟩,⟨⟨(R u6 Z1077 6),Z4013,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u7 Z1965 7),(R u114 Z2674 114),Z3339⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3599,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1452 u61 61),(R Z4107 u51 51),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2169,Z2850⟩,⟨⟨(R Z553 u44 44),Z3799,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1618,Z2340,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z709,Z3939,Z709,Z709⟩,Z1836,Z2437,Z3254⟩,⟨⟨Z1163,Z4031,Z1163,Z1163⟩,(R u71 Z2000 71),Z2707,Z3401⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3652,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1499,Z4135,Z1499,Z1499⟩,Z2266,(R Z2884 u64 64)⟩,⟨⟨Z578,Z3833,Z578,Z578⟩,Z1637,Z2360,Z3104⟩,⟨⟨(R Z763 u32 32),Z3975,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1876 u5 5),Z2472,Z3297⟩,⟨⟨(R u57 Z1235 57),(R Z4049 u90 90),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2038,(R (R Z2752 u85 85) u113 113),Z3433⟩⟩⟩,⟨⟨⟨⟨Z164,Z3517,Z164,Z164⟩,⟨Z1375,Z4073,Z1375,Z1375⟩,(R u57 Z2081 57),Z2793⟩,⟨⟨Z474,Z3716,Z474,Z474⟩,⟨(R Z1555 u32 32),Z4162,(R Z1555 u32 32),(R Z1555 u32 32)⟩,(R Z2302 u61 61),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z644 6),Z3877,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u114 Z1736 114),Z2384,Z3187⟩,⟨⟨(R Z973 u18 18),Z3999,(R Z973 u18 18),(R Z973 u18 18)⟩,(R u70 Z1938 70),(R Z2641 u113 113),Z3317⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3572,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1420,(R Z4091 u32 32),Z1420,Z1420⟩,Z2152,Z2836⟩,⟨⟨Z528,Z3759,Z528,Z528⟩,Z1576,Z2327,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,Z1812,Z2411,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z1118 7),Z4017,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1973 7),Z2679,Z3372⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3611,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1475 u85 85) u89 89),Z4111,(R (R Z1475 u85 85) u89 89),(R (R Z1475 u85 85) u89 89)⟩,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2856⟩,⟨⟨Z562,Z3806,Z562,Z562⟩,Z1622,Z2345,Z3086⟩,⟨⟨(R u71 Z721 71),(R Z3947 u90 90),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1847,(R Z2457 u44 44),Z3258⟩,⟨⟨(R Z1184 u32 32),(R (R Z4035 u32 32) u84 84),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z2005,Z2719,Z3412⟩⟩,⟨⟨⟨Z391,Z3658,Z391,Z391⟩,⟨Z1510,Z4139,Z1510,Z1510⟩,(R Z2270 u107 107),Z2889⟩,⟨⟨Z596,Z3840,Z596,Z596⟩,(R u1 Z1647 1),Z2365,(R u121 Z3138 121)⟩,⟨⟨Z772,(R Z3981 u84 84),Z772,Z772⟩,Z1892,Z2483,Z3301⟩,⟨⟨(R (R Z1291 u18 18) u58 58),(R Z4054 u90 90),(R (R Z1291 u18 18) u58 58),(R (R Z1291 u18 18) u58 58)⟩,Z2045,Z2757,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3465,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1322,(R Z4060 u90 90),Z1322,Z1322⟩,Z2059,(R Z2776 u50 50)⟩,⟨⟨Z433,Z3670,Z433,Z433⟩,⟨(R (R Z1529 u86 86) u90 90),Z4145,(R (R Z1529 u86 86) u90 90),(R (R Z1529 u86 86) u90 90)⟩,Z2275,Z2898⟩,⟨⟨Z609,Z3860,Z609,Z609⟩,(R u1 Z1659 1),Z2371,(R u121 Z3149 121)⟩,⟨⟨Z784,Z3986,Z784,Z784⟩,(R u6 Z1909 6),(R u57 Z2505 57),Z3306⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3534,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1384,Z4078,Z1384,Z1384⟩,Z2124,Z2809⟩,⟨⟨(R u43 Z484 43),Z3724,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨Z1563,Z4167,Z1563,Z1563⟩,Z2307,(R u121 Z2931 121)⟩,⟨⟨(R u6 Z653 6),Z3882,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1769 u51 51),(R u43 Z2389 43),Z3199⟩,⟨⟨Z1013,Z4006,Z1013,Z1013⟩,(R u70 Z1947 70),(R (R Z2646 u83 83) u113 113),Z3323⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3582,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1428,(R Z4098 u32 32),Z1428,Z1428⟩,Z2161,Z2841⟩,⟨⟨Z535,Z3765,Z535,Z535⟩,Z1583,Z2332,(R u121 Z3038 121)⟩,⟨⟨(R u7 Z695 7),Z3923,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1824 u44 44),Z2424,Z3242⟩,⟨⟨(R u7 Z1129 7),Z4023,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1979,Z2690,Z3380⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3633,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1480 u85 85) u89 89),Z4118,(R (R Z1480 u85 85) u89 89),(R (R Z1480 u85 85) u89 89)⟩,(R (R u43 Z2196 43) u59 59),Z2862⟩,⟨⟨Z567,Z3825,Z567,Z567⟩,Z1627,Z2353,Z3097⟩,⟨⟨(R u71 Z730 71),Z3957,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1852,Z2462,Z3263⟩,⟨⟨(R (R Z1212 u84 84) u86 86),(R (R Z4042 u51 51) u84 84),(R (R Z1212 u84 84) u86 86),(R (R Z1212 u84 84) u86 86)⟩,Z2019,(R Z2726 u61 61),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3471,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1346 u59 59),(R Z4064 u32 32),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 (R u43 Z2067 43) 57),Z2781⟩,⟨⟨Z442,Z3690,Z442,Z442⟩,⟨Z1545,(R Z4155 u51 51),Z1545,Z1545⟩,Z2281,Z2904⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3864,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1698,Z2377,Z3178⟩,⟨⟨(R (R Z921 u17 17) u51 51),(R Z3990 u32 32),(R (R Z921 u17 17) u51 51),(R (R Z921 u17 17) u51 51)⟩,(R u6 Z1918 6),(R u114 (R u82 Z2580 82) 114),Z3310⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3550,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1391,(R Z4084 u51 51),Z1391,Z1391⟩,(R (R Z2141 u44 44) u58 58),Z2820⟩,⟨⟨Z495,Z3739,Z495,Z495⟩,Z1567,Z2315,(R u121 Z2940 121)⟩,⟨⟨(R u70 Z668 70),Z3886,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1799,(R u43 Z2394 43),Z3206⟩,⟨⟨(R u6 Z1067 6),Z4010,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1952,Z2666,Z3333⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3593,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1440,Z4102,Z1440,Z1440⟩,Z2166,Z2846⟩,⟨⟨(R Z550 u44 44),Z3773,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1615,Z2336,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3933,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1830,(R Z2433 u107 107),Z3246⟩,⟨⟨(R u71 Z1146 71),Z4028,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z1994 71),Z2703,Z3386⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3644,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1488,Z4122,Z1488,Z1488⟩,Z2263,(R Z2880 u64 64)⟩,⟨⟨Z575,Z3829,Z575,Z575⟩,Z1634,Z2357,Z3101⟩,⟨⟨Z746,Z3969,Z746,Z746⟩,Z1869,Z2467,Z3294⟩,⟨⟨(R u57 Z1226 57),(R Z4046 u84 84),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2028,(R (R Z2748 u85 85) u113 113),Z3428⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3509,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1371 u89 89),Z4069,(R Z1371 u89 89),(R Z1371 u89 89)⟩,(R u57 (R u43 Z2076 43) 57),Z2787⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z3710,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,⟨Z1550,Z4159,Z1550,Z1550⟩,(R Z2299 u61 61),Z2909⟩,⟨⟨(R u6 Z638 6),Z3874,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1730,Z2381,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z968,Z3994,Z968,Z968⟩,(R u6 Z1924 6),(R u114 (R u82 Z2587 82) 114),Z3314⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),Z3568,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,⟨Z1407,Z4088,Z1407,Z1407⟩,Z2147,Z2833⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3749,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1572,Z2324,(R u121 Z2975 121)⟩,⟨⟨(R u70 Z676 70),(R Z3905 u84 84),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1805,(R u43 Z2399 43),Z3210⟩,⟨⟨(R Z1079 u18 18),Z4014,(R Z1079 u18 18),(R Z1079 u18 18)⟩,(R u7 Z1967 7),(R u114 Z2675 114),Z3341⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3602,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R Z1453 u61 61),Z4108,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u43 Z2183 43),Z2853⟩,⟨⟨Z555,Z3801,Z555,Z555⟩,Z1619,Z2341,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3940,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1837,Z2439,Z3255⟩,⟨⟨Z1164,(R (R Z4032 u84 84) u90 90),Z1164,Z1164⟩,(R u71 Z2002 71),Z2710,Z3403⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3653,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1500,Z4136,Z1500,Z1500⟩,Z2267,(R Z2885 u64 64)⟩,⟨⟨Z579,Z3835,Z579,Z579⟩,Z1638,Z2361,(R u121 Z3132 121)⟩,⟨⟨Z768,Z3977,Z768,Z768⟩,Z1880,Z2473,Z3298⟩,⟨⟨Z1272,(R (R Z4050 u32 32) u90 90),Z1272,Z1272⟩,Z2039,Z2753,Z3434⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z3519,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨Z1377,Z4074,Z1377,Z1377⟩,(R u57 Z2083 57),(R u114 Z2796 114)⟩,⟨⟨Z477,Z3718,Z477,Z477⟩,⟨(R Z1558 u32 32),Z4163,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2303,(R u57 Z2927 57)⟩,⟨⟨(R u6 Z647 6),Z3878,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1741 u66 66) u97 97),Z2385,Z3192⟩,⟨⟨(R Z975 u18 18),Z4000,(R Z975 u18 18),(R Z975 u18 18)⟩,(R u70 Z1940 70),(R (R Z2642 u83 83) u113 113),Z3318⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3574,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R (R Z1422 u84 84) u90 90),(R Z4093 u32 32),(R (R Z1422 u84 84) u90 90),(R (R Z1422 u84 84) u90 90)⟩,Z2154,Z2837⟩,⟨⟨Z529,Z3760,Z529,Z529⟩,Z1578,Z2328,(R u121 Z3026 121)⟩,⟨⟨Z686,(R Z3913 u32 32),Z686,Z686⟩,(R Z1820 u44 44),Z2412,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z1120 7),Z4018,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1974 7),Z2681,Z3373⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3613,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1476 u85 85) u89 89),Z4112,(R (R Z1476 u85 85) u89 89),(R (R Z1476 u85 85) u89 89)⟩,(R (R u43 Z2192 43) u44 44),Z2857⟩,⟨⟨Z563,Z3816,Z563,Z563⟩,Z1623,Z2346,Z3088⟩,⟨⟨(R u71 Z723 71),Z3949,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1848,(R (R Z2458 u44 44) u64 64),Z3259⟩,⟨⟨(R Z1187 u32 32),(R Z4036 u84 84),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z2011,(R Z2721 u61 61),Z3413⟩⟩,⟨⟨⟨Z421,Z3660,Z421,Z421⟩,⟨Z1511,(R Z4141 u51 51),Z1511,Z1511⟩,(R Z2271 u107 107),Z2890⟩,⟨⟨Z599,Z3841,Z599,Z599⟩,(R u1 Z1649 1),Z2366,(R u121 Z3142 121)⟩,⟨⟨Z775,(R Z3982 u84 84),Z775,Z775⟩,(R (R Z1900 u69 69) u97 97),Z2484,Z3302⟩,⟨⟨(R Z1292 u58 58),(R Z4055 u90 90),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2048,Z2761,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3467,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1339,(R Z4061 u90 90),Z1339,Z1339⟩,Z2060,(R Z2778 u50 50)⟩,⟨⟨Z434,Z3683,Z434,Z434⟩,⟨(R (R Z1532 u86 86) u90 90),Z4146,(R (R Z1532 u86 86) u90 90),(R (R Z1532 u86 86) u90 90)⟩,Z2276,Z2901⟩,⟨⟨Z610,Z3861,Z610,Z610⟩,Z1661,Z2372,(R u121 Z3150 121)⟩,⟨⟨Z786,Z3987,Z786,Z786⟩,(R u6 Z1912 6),(R (R (R Z2511 u17 17) u50 50) u51 51),Z3307⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3540,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1385,Z4079,Z1385,Z1385⟩,Z2135,Z2810⟩,⟨⟨(R u43 Z487 43),Z3733,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1564,Z2309,(R u121 Z2933 121)⟩,⟨⟨(R u70 Z661 70),Z3883,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1778,Z2390,Z3200⟩,⟨⟨Z1019,Z4007,Z1019,Z1019⟩,(R u70 Z1949 70),Z2647,Z3327⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3583,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1430,(R Z4099 u32 32),Z1430,Z1430⟩,Z2163,Z2843⟩,⟨⟨Z539,Z3767,Z539,Z539⟩,Z1585,Z2333,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z697 7),(R Z3927 u51 51),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1825 u44 44),(R Z2429 u107 107),Z3243⟩,⟨⟨(R u7 Z1130 7),Z4024,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u71 Z1988 71),(R Z2698 u84 84),Z3382⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3635,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1481,Z4119,Z1481,Z1481⟩,Z2260,Z2863⟩,⟨⟨Z569,Z3826,Z569,Z569⟩,Z1628,Z2354,Z3098⟩,⟨⟨(R u71 Z732 71),Z3961,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1860,Z2463,Z3291⟩,⟨⟨(R (R Z1215 u84 84) u86 86),(R Z4043 u84 84),(R (R Z1215 u84 84) u86 86),(R (R Z1215 u84 84) u86 86)⟩,Z2022,Z2728,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3472,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1347 u59 59),Z4065,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u57 Z2070 57),Z2782⟩,⟨⟨Z443,Z3696,Z443,Z443⟩,⟨Z1546,(R Z4156 u51 51),Z1546,Z1546⟩,Z2283,Z2906⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3866,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1704,Z2378,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z924 u17 17) u51 51),Z3991,(R (R Z924 u17 17) u51 51),(R (R Z924 u17 17) u51 51)⟩,(R u6 Z1920 6),(R u114 (R u82 Z2582 82) 114),Z3311⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3563,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1395,Z4085,Z1395,Z1395⟩,(R Z2142 u58 58),Z2821⟩,⟨⟨Z506,Z3742,Z506,Z506⟩,Z1569,Z2317,(R u121 (R (R Z2945 u89 89) u113 113) 121)⟩,⟨⟨(R u70 Z670 70),Z3895,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1800,(R u43 Z2395 43),Z3207⟩,⟨⟨(R u6 Z1071 6),Z4011,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1958,Z2667,Z3335⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3595,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1450 u61 61),Z4104,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2167,Z2847⟩,⟨⟨(R Z551 u44 44),Z3774,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1616,Z2337,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3935,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1832,(R Z2434 u107 107),Z3252⟩,⟨⟨(R u71 Z1156 71),Z4029,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1997 71),Z2704,Z3388⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3645,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1490,Z4132,Z1490,Z1490⟩,Z2264,(R Z2881 u64 64)⟩,⟨⟨Z576,Z3830,Z576,Z576⟩,Z1635,Z2358,Z3102⟩,⟨⟨Z752,Z3971,Z752,Z752⟩,(R Z1874 u5 5),Z2469,Z3295⟩,⟨⟨(R u57 Z1229 57),(R Z4047 u84 84),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2033,(R (R Z2749 u85 85) u113 113),Z3430⟩⟩⟩,⟨⟨⟨⟨Z161,Z3510,Z161,Z161⟩,⟨(R (R Z1372 u83 83) u89 89),(R Z4071 u51 51),(R (R Z1372 u83 83) u89 89),(R (R Z1372 u83 83) u89 89)⟩,(R u57 (R u43 Z2078 43) 57),(R u114 Z2790 114)⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z3713,(R (R (R Z471 u66 66) u73 73) u90 90),(R (R (R Z471 u66 66) u73 73) u90 90)⟩,⟨Z1552,Z4160,Z1552,Z1552⟩,(R Z2300 u61 61),Z2910⟩,⟨⟨(R u6 Z641 6),Z3875,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u114 Z1731 114),Z2382,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z969,Z3997,Z969,Z969⟩,(R u6 Z1925 6),(R u114 (R Z2588 u113 113) 114),Z3315⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3569,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1408,Z4089,Z1408,Z1408⟩,Z2148,Z2834⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u107 107),Z3756,(R (R (R Z526 u67 67) u73 73) u107 107),(R (R (R Z526 u67 67) u73 73) u107 107)⟩,Z1573,Z2325,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u70 Z677 70),(R Z3907 u90 90),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1806,(R u43 Z2401 43),Z3211⟩,⟨⟨Z1110,(R Z4015 u84 84),Z1110,Z1110⟩,(R u7 Z1968 7),(R u114 Z2676 114),Z3351⟩⟩,⟨⟨⟨Z315,Z3606,Z315,Z315⟩,⟨(R Z1454 u61 61),Z4109,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u43 Z2185 43),Z2854⟩,⟨⟨Z556,Z3803,Z556,Z556⟩,Z1620,Z2342,Z3083⟩,⟨⟨(R u71 Z717 71),Z3943,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1842,Z2450,Z3256⟩,⟨⟨Z1170,(R Z4033 u84 84),Z1170,Z1170⟩,(R u71 Z2003 71),Z2712,Z3408⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3654,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1502 u32 32),Z4137,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2268,Z2887⟩,⟨⟨Z580,Z3837,Z580,Z580⟩,Z1639,Z2362,(R u121 Z3136 121)⟩,⟨⟨Z769,Z3979,Z769,Z769⟩,Z1881,Z2476,Z3299⟩,⟨⟨Z1275,(R Z4051 u90 90),Z1275,Z1275⟩,Z2040,Z2755,Z3436⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z3522,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z1378,Z4075,Z1378,Z1378⟩,(R u121 Z2096 121),(R Z2803 u86 86)⟩,⟨⟨(R u43 Z478 43),Z3719,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R Z1559 u32 32),Z4164,(R Z1559 u32 32),(R Z1559 u32 32)⟩,Z2304,(R u57 Z2928 57)⟩,⟨⟨(R u6 Z648 6),Z3879,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1746,Z2386,Z3193⟩,⟨⟨Z976,(R Z4003 u51 51),Z976,Z976⟩,(R u70 Z1941 70),(R (R Z2643 u83 83) u113 113),Z3319⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3575,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R (R Z1423 u84 84) u90 90),(R Z4094 u32 32),(R (R Z1423 u84 84) u90 90),(R (R Z1423 u84 84) u90 90)⟩,Z2155,Z2838⟩,⟨⟨Z530,Z3761,Z530,Z530⟩,Z1579,Z2329,(R u121 Z3027 121)⟩,⟨⟨(R u7 Z688 7),Z3915,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1821 u44 44),Z2416,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z1124 7),(R Z4019 u32 32),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1976 7),(R u114 Z2684 114),Z3375⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3620,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1477 u89 89),Z4114,(R Z1477 u89 89),(R Z1477 u89 89)⟩,(R (R (R u43 Z2193 43) u44 44) u59 59),Z2858⟩,⟨⟨Z564,Z3817,Z564,Z564⟩,Z1624,Z2348,Z3090⟩,⟨⟨(R u71 Z726 71),Z3951,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1849,(R Z2459 u64 64),Z3260⟩,⟨⟨(R Z1189 u32 32),(R Z4037 u84 84),(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z2014,(R Z2722 u61 61),Z3415⟩⟩,⟨⟨⟨Z424,Z3661,Z424,Z424⟩,⟨Z1517,Z4142,Z1517,Z1517⟩,(R Z2272 u107 107),Z2894⟩,⟨⟨(R Z601 u5 5),Z3854,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u1 Z1650 1),Z2367,(R u121 Z3143 121)⟩,⟨⟨Z777,(R Z3983 u90 90),Z777,Z777⟩,(R (R Z1901 u69 69) u97 97),Z2485,Z3303⟩,⟨⟨(R (R Z1293 u18 18) u58 58),(R (R Z4057 u51 51) u90 90),(R (R Z1293 u18 18) u58 58),(R (R Z1293 u18 18) u58 58)⟩,Z2049,Z2762,Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313253 ok2313253)
