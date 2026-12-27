import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2477709 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 14362386518) (lf 286727) (lf 286727)) (lf 89464347826477860678582280) (lf 1044949476249731208) (lf 8523735119)) (node (node (lf 1302663) (lf 15301640209) (lf 1302663) (lf 1302663)) (lf 401449) (lf 6241820693) (lf 1720444884026638398)) (node (node (lf 101715094462601) (lf 117660227125306) (lf 101715094462601) (lf 101715094462601)) (lf 101717107974297) (lf 14967038111) (lf 3195179)) (node (lf 2885984291) (lf 96114251522628260181950494) (lf 7047258153) (lf 3359079))) (node (node (node (lf 73733) (lf 10200743943) (lf 73733) (lf 73733)) (lf 102816082649251) (lf 7315529805) (lf 1144045712428351662)) (node (node (lf 1543675923) (lf 109961363914776) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608782356) (lf 5839167513) (lf 3449251)) (node (node (lf 120407060603027) (lf 139651399532616) (lf 120407060603027) (lf 120407060603027)) (lf 11584834534455804051482) (lf 7181459523) (lf 3359035)) (node (lf 55528894275619) (lf 13356277955) (lf 136904835670185) (lf 3482023))) (node (node (node (lf 1122313) (lf 14630469639) (lf 1122313) (lf 1122313)) (lf 11611234469) (lf 7449747535) (lf 2039929)) (node (node (lf 46732801187861) (lf 119858042454056) (lf 46732801187861) (lf 46732801187861)) (lf 11437260579666835849238) (lf 12765561280206010400794) (lf 3326223)) (node (node (lf 12684894365) (lf 125358956118106) (lf 12684894365) (lf 12684894365)) (lf 4094074925) (lf 1062977070777794724) (lf 3211591)) (node (lf 6641602578041397330052) (lf 918844288368394372) (lf 1071986469458493610) (lf 3375485))) (node (node (node (lf 1679505) (lf 11274616849) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 5436448841) (lf 68726792364093)) (node (node (lf 118207768879251) (lf 136351522422836) (lf 118207768879251) (lf 118207768879251)) (lf 8120639543) (lf 1826911) (lf 3457315)) (node (node (lf 12819112095) (lf 138554169589866) (lf 12819112095) (lf 12819112095)) (lf 4228341815) (lf 130857454854310) (lf 3359063)) (node (lf 127004935774371) (lf 127008023044291) (lf 68726792429613) (lf 1187973)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301910628) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289445) (lf 12175256455500821782594) (lf 61030076833839)) (node (node (lf 1695903) (lf 15704342545) (lf 1695903) (lf 1695903)) (lf 3959857203) (lf 5839151127) (lf 2089209)) (node (node (lf 828750302635262088) (lf 128655343566906) (lf 828750302635262088) (lf 828750302635262088)) (lf 136901614297241) (lf 1827037) (lf 3457325)) (node (lf 3422871587) (lf 140200551833759) (lf 7047028777) (lf 3539303))) (node (node (node (lf 1122437) (lf 12080021511) (lf 1122437) (lf 1122437)) (lf 1053944578930204834) (lf 100344827939109294114947140) (lf 7449944113)) (node (node (lf 5570256915) (lf 125354526933016) (lf 5570256915) (lf 5570256915)) (lf 103916265447589) (lf 8120868937) (lf 3211529)) (node (node (lf 1946378261) (lf 15435874388) (lf 1946378261) (lf 1946378261)) (lf 12550758555) (lf 57731139264549) (lf 3162431)) (node (lf 55528894341157) (lf 1613893) (lf 1925227) (lf 3424627))) (node (node (node (lf 6198790635083801870468) (lf 15435874311) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218149) (lf 6375989319) (lf 2089213)) (node (node (lf 99516339626131) (lf 136350717116456) (lf 99516339626131) (lf 99516339626131)) (lf 104465954168998) (lf 51133398294605) (lf 3211543)) (node (node (lf 8117414157133615939732) (lf 138553095848026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389107741) (lf 57731273482279) (lf 3195211)) (node (lf 30239321546787) (lf 56630151028807) (lf 7315742797) (lf 3473789))) (node (node (node (lf 1679517) (lf 12214255633) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 5839167571) (lf 1711436585126035516)) (node (node (lf 118208171532435) (lf 109963377180726) (lf 118208171532435) (lf 118208171532435)) (lf 3825639465) (lf 69825364451407) (lf 3309861)) (node (node (lf 14966579351) (lf 139654889193596) (lf 14966579351) (lf 14966579351)) (lf 4228309039) (lf 1908841) (lf 3391835)) (node (lf 100617059360931) (lf 8486466157489704943750) (lf 130307900350637) (lf 11275378728)))) (node (node (node (node (lf 1204359) (lf 15704563818) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 981897982156300482) (lf 69826438291503)) (node (node (lf 270353) (lf 16912449553) (lf 270353) (lf 270353)) (lf 3691405347) (lf 122609976533143) (lf 3187075)) (node (node (lf 50029725442067) (lf 13422461000) (lf 50029725442067) (lf 50029725442067)) (lf 136901614182553) (lf 122060556337312) (lf 3473717)) (node (lf 87650737709102135901454371) (lf 1441185969646010400) (lf 128108608659657) (lf 3441003))) (node (node (node (lf 73735) (lf 12482723847) (lf 73735) (lf 73735)) (lf 7315234859) (lf 15906513101) (lf 13577299093589848621104)) (node (node (lf 10403111059) (lf 138548666662936) (lf 10403111059) (lf 10403111059)) (lf 101167217803412) (lf 1794139) (lf 3260685)) (node (node (lf 6241394717) (lf 17046683732) (lf 6241394717) (lf 6241394717)) (lf 4094124077) (lf 13134568226422340206628) (lf 3440961)) (node (lf 99517145063587) (lf 46734412161093) (lf 58830516477995) (lf 3375481))) (node (node (node (lf 368657) (lf 16643981319) (lf 368657) (lf 368657)) (lf 3288719399) (lf 13893198023) (lf 2089195)) (node (node (lf 1237015) (lf 102266661453876) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 68725718605853) (lf 3244315)) (node (node (lf 4228128799) (lf 136354743648356) (lf 4228128799) (lf 4228128799)) (lf 139100906021045) (lf 13208364209916567371814) (lf 3457357)) (node (lf 56628540153895) (lf 98530627489893313900199942) (lf 59930565189677) (lf 3383707))) (node (node (node (lf 385041) (lf 13422362641) (lf 385041) (lf 385041)) (lf 16040583343) (lf 6107619411) (lf 16980484285)) (node (node (lf 7896026205551489900678) (lf 125356540198966) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279119913) (lf 12913148743045081579550) (lf 3227943)) (node (lf 2214846489) (lf 8523341855) (lf 57731273498665) (lf 3318163)) (node (lf 6715398561535624495238) (lf 5436416069) (lf 1957999) (lf 12214902838)))) (node (node (node (node (lf 1597587) (lf 16912523388) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 6241755211) (lf 140203773452463)) (node (node (lf 1319057) (lf 92369177608216) (lf 1319057) (lf 1319057)) (lf 1482805) (lf 122060220711062) (lf 3293443)) (node (node (lf 50031738707987) (lf 126457259802696) (lf 50031738707987) (lf 50031738707987)) (lf 34638710399019) (lf 6778806307) (lf 3424567)) (node (lf 93469629776035) (lf 4765294659) (lf 128108608430249) (lf 3375473))) (node (node (node (lf 1122439) (lf 688135) (lf 1122439) (lf 1122439)) (lf 4094009381) (lf 1695823) (lf 811091)) (node (node (lf 46730922074131) (lf 102265856147496) (lf 46730922074131) (lf 46730922074131)) (lf 34638307680295) (lf 52232909840411) (lf 3211535)) (node (node (lf 85837127663781805736280084) (lf 128657222615126) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504349) (lf 130307766132901) (lf 3391811)) (node (lf 99517413531813) (lf 97926090784102505085681668) (lf 13355929156955920744490) (lf 3473785))) (node (node (node (lf 630829) (lf 17046683655) (lf 630829) (lf 630829)) (lf 4228243499) (lf 16040845519) (lf 1925307)) (node (node (lf 47832446984211) (lf 119858847760436) (lf 47832446984211) (lf 47832446984211)) (lf 31339772813337) (lf 14832853197) (lf 3211553)) (node (node (lf 6375596059) (lf 136354877866086) (lf 6375596059) (lf 6375596059)) (lf 1135011022429913244) (lf 131407277777063) (lf 3342673)) (node (lf 88859811084653856798556166) (lf 118211393167559) (lf 7315693613) (lf 3539327))) (node (node (node (lf 9961593105864873607174) (lf 14362001425) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719401) (lf 6107586579) (lf 210015244632126)) (node (node (lf 18143619768329) (lf 138550679928886) (lf 18143619768329) (lf 18143619768329)) (lf 8120639513) (lf 17114587355) (lf 3424553)) (node (lf 10805829785) (lf 69823216705583) (lf 66527500754985) (lf 3391845)) (node (lf 26940786663461) (lf 1044949476249747652) (lf 7449960495) (lf 13422862408))))) (node (node (node (node (node (lf 286739) (lf 14630469637) (lf 286739) (lf 286739)) (lf 89464347826477860678565896) (lf 58829979623499) (lf 8523735087)) (node (node (lf 1433735) (lf 15302008932) (lf 1433735) (lf 1433735)) (lf 97318457409680) (lf 5704818709) (lf 2089183)) (node (node (lf 720660063086346376) (lf 119859250413626) (lf 720660063086346376) (lf 720660063086346376)) (lf 136901614297269) (lf 140202699579599) (lf 3244331)) (node (lf 3422855203) (lf 105015911309487) (lf 66527500738601) (lf 3408231))) (node (node (node (lf 172037) (lf 10201653272) (lf 172037) (lf 172037)) (lf 129204361715875) (lf 6241755205) (lf 7449976937)) (node (node (lf 1812111379) (lf 10201235480) (lf 1812111379) (lf 1812111379)) (lf 11363446580124630417428) (lf 8120885321) (lf 3482023)) (node (node (lf 981871590655615122) (lf 14362001492) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455803985946) (lf 7181459491) (lf 3391803)) (node (lf 29140078370853) (lf 13624713411) (lf 1117020816129425576) (lf 3539313))) (node (node (node (lf 40134926082057) (lf 14630838362) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 5302214727) (lf 206716307046456)) (node (node (lf 83417800140907063963435012) (lf 125355600674856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11437260579116744491030) (lf 12765570287405265141786) (lf 3424531)) (node (node (lf 12684861589) (lf 126458467762266) (lf 12684861589) (lf 12684861589)) (lf 4094074909) (lf 127558718357668) (lf 3293511)) (node (lf 8412490009117514285188) (lf 1026932878448541828) (lf 1941613) (lf 3391869))) (node (node (node (lf 1417349) (lf 11275477032) (lf 1417349) (lf 1417349)) (lf 11879702695) (lf 12396576851988690042896) (lf 208915598770268)) (node (node (lf 100615985504407) (lf 138550545711156) (lf 100615985504407) (lf 100615985504407)) (lf 31339772715033) (lf 52232909938767) (lf 3178789)) (node (node (lf 10671579287) (lf 139653681234026) (lf 10671579287) (lf 10671579287)) (lf 4228341807) (lf 1071984270166769830) (lf 3424599)) (node (lf 100617059377319) (lf 127008023109831) (lf 110016824868412175078228012) (lf 10200743941)))) (node (node (node (node (lf 1204357) (lf 15435874309) (lf 1204357) (lf 1204357)) (lf 128105521160357) (lf 12175328513094859710530) (lf 69826438324303)) (node (node (lf 1695919) (lf 15704662122) (lf 1695919) (lf 1695919)) (lf 3557187619) (lf 6376054855) (lf 2072825)) (node (node (lf 1269787) (lf 136351925076026) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 1827025) (lf 3375413)) (node (lf 6644097059) (lf 1144019321196232862) (lf 66527500509225) (lf 3178857))) (node (node (node (lf 1220741) (lf 12080701492) (lf 1220741) (lf 1220741)) (lf 1417261) (lf 13758980293) (lf 7315726385)) (node (node (lf 82814444134824463330082835) (lf 126454038577176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101716973625493) (lf 5704851481) (lf 3178765)) (node (node (lf 6241361947) (lf 15704342612) (lf 6241361947) (lf 6241361947)) (lf 855787295844155546) (lf 59930162520101) (lf 3350935)) (node (lf 88253503491431971867082756) (lf 46734412128323) (lf 59930565173291) (lf 3473779))) (node (node (node (lf 7379382255801213173892) (lf 15436144742) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906349229) (lf 7449862223) (lf 2072811)) (node (node (lf 99516339658901) (lf 138549740404776) (lf 99516339658901) (lf 99516339658901)) (lf 104465954168982) (lf 68725718605909) (lf 3227927)) (node (node (lf 1302559) (lf 139652607492186) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 61029808365607) (lf 3244363)) (node (lf 56627600613411) (lf 56630687899719) (lf 7315742765) (lf 3506557))) (node (node (node (lf 1679533) (lf 12215001142) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 6107603027) (lf 1711436585126035516)) (node (node (lf 118209782145171) (lf 12214501430) (lf 118209782145171) (lf 118209782145171)) (lf 3825639449) (lf 69825364451359) (lf 3326245)) (node (lf 14966841503) (lf 4228309023) (lf 7047274597) (lf 3490139)) (node (lf 127005338427555) (lf 1646665) (lf 139104127590605) (lf 12080021509)))) (node (node (node (node (lf 1335431) (lf 16643981317) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 1053955576194228418) (lf 131407411994831)) (node (node (lf 401425) (lf 16912621692) (lf 401425) (lf 401425)) (lf 3691405331) (lf 14899929286) (lf 3195139)) (node (node (lf 50031738724379) (lf 117661166649416) (lf 50031738724379) (lf 50031738724379)) (lf 833265998702641304) (lf 6913040483) (lf 3522869)) (node (lf 11208532131) (lf 1441185969645944864) (lf 128108608659625) (lf 3457387))) (node (node (node (lf 188423) (lf 12483354682) (lf 188423) (lf 188423)) (lf 3288703013) (lf 14832738501) (lf 1657385143260282928)) (node (node (lf 84672462880915) (lf 139648178307096) (lf 84672462880915) (lf 84672462880915)) (lf 103366241058964) (lf 52233044189259) (lf 3293453)) (node (node (lf 4093878293) (lf 119861129461846) (lf 4093878293) (lf 4093878293)) (lf 4094124061) (lf 13134550210374361710628) (lf 3473729)) (node (lf 125905424130211) (lf 55530505183301) (lf 13355938164705535475786) (lf 3408249))) (node (node (node (lf 630801) (lf 16644104312) (lf 630801) (lf 630801)) (lf 4228259887) (lf 16040714443) (lf 2089179)) (node (node (lf 30238247673875) (lf 109963242962996) (lf 30238247673875) (lf 30238247673875)) (lf 1515577) (lf 68725718556749) (lf 3277083)) (node (node (lf 6375612447) (lf 138553766936676) (lf 6375612447) (lf 6375612447)) (lf 139100905971885) (lf 13208337187768711561254) (lf 3178833)) (node (lf 56628540137507) (lf 98531217785703672605851654) (lf 68726792478765) (lf 3408255))) (node (node (node (lf 647185) (lf 13422960712) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 5839151171) (lf 2089087)) (node (node (lf 7896026205551422750854) (lf 126456051843126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279119897) (lf 12913288357382309134366) (lf 3309863)) (node (lf 2214830105) (lf 34638576148527) (lf 8121032807) (lf 3342687)) (node (lf 8486285992611741450374) (lf 5436416009) (lf 7449960551) (lf 12482723845)))) (node (node (node (node (lf 1597603) (lf 17046683653) (lf 1597603) (lf 1597603)) (lf 58827831861283) (lf 7315497035) (lf 1144045712696983758)) (node (node (lf 1450129) (lf 98966247473176) (lf 1450129) (lf 1450129)) (lf 31339638579237) (lf 122060220711062) (lf 3326211)) (node (node (lf 10404224882845128286226) (lf 128656283091016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064487979) (lf 7181492323) (lf 3473719)) (node (lf 1351717) (lf 5033730115) (lf 136904835899593) (lf 3408241))) (node (node (node (lf 1237127) (lf 1106004) (lf 1237127) (lf 1237127)) (lf 7315234853) (lf 5436465227) (lf 811059)) (node (node (lf 46731190509587) (lf 109962437656616) (lf 46731190509587) (lf 46731190509587)) (lf 11437260579666835947558) (lf 50033349713947) (lf 3244303)) (node (node (lf 10537361557) (lf 136353804124246) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 128108474179749) (lf 3457347)) (node (lf 125905692598437) (lf 97926681079912863791333380) (lf 13355938164155175485482) (lf 3539321))) (node (node (node (lf 9887797121271134814212) (lf 17046757502) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468971) (lf 1712209) (lf 1794235)) (node (node (lf 47832447049751) (lf 125356405981236) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136309) (lf 16980353243) (lf 3244321)) (node (node (lf 6375596055) (lf 138553901154406) (lf 6375596055) (lf 6375596055)) (lf 1135011022429847708) (lf 128108608413863) (lf 3375445)) (node (lf 88859811120685952352403462) (lf 127007486189767) (lf 8389501005) (lf 57349))) (node (node (node (lf 1302673) (lf 14362484822) (lf 1302673) (lf 1302673)) (lf 401455) (lf 51132995624981) (lf 210015244501054)) (node (node (lf 2214797335) (lf 139650191573046) (lf 2214797335) (lf 2214797335)) (lf 66524279021593) (lf 14967070879) (lf 3457321)) (node (lf 10805813401) (lf 69823216705567) (lf 57731273269289) (lf 3424613)) (node (lf 89462576903014139050622984) (lf 936859236700815496) (lf 8523735143) (lf 688133))))) (node (node (node (node (node (lf 548883) (lf 14630821978) (lf 548883) (lf 548883)) (lf 101716168335525) (lf 58829979639883) (lf 69826438324327)) (node (node (lf 1695879) (lf 15435874321) (lf 1695879) (lf 1695879)) (lf 97318323159184) (lf 12544200348022960848916) (lf 17114587327)) (node (node (lf 828746454143238280) (lf 125356808634426) (lf 828746454143238280) (lf 828746454143238280)) (lf 101717107875993) (lf 140202699579551) (lf 3260715)) (node (lf 6644080675) (lf 105015911309471) (lf 8121032777) (lf 3424615))) (node (node (node (lf 303109) (lf 11274616839) (lf 303109) (lf 303109)) (lf 837765199746654370) (lf 7315497029) (lf 7449976913)) (node (node (lf 3422724115) (lf 117657945423896) (lf 3422724115) (lf 3422724115)) (lf 11363464594523139899412) (lf 5839069209) (lf 3547567)) (node (node (lf 1286173) (lf 14630469716) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 1876069) (lf 3440955)) (node (lf 55528357437477) (lf 13624729795) (lf 1049465172316979368) (lf 3359091))) (node (node (node (lf 79791760533807327459983364) (lf 15301640199) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 6375989323) (lf 16712016057)) (node (node (lf 83418980732527781374738436) (lf 126455112319016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 105015777091735) (lf 999920078253801626) (lf 3227925)) (node (node (lf 14832345237) (lf 128657491050586) (lf 14832345237) (lf 14832345237)) (lf 8389107765) (lf 129757741613220) (lf 3342663)) (node (lf 8412526040113556504708) (lf 1630279) (lf 7315742821) (lf 3416479))) (node (node (node (lf 1679493) (lf 12080021521) (lf 1679493) (lf 1679493)) (lf 12819243183) (lf 14027432137) (lf 208915598770236)) (node (node (lf 118208171548823) (lf 139650057355316) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136297) (lf 69825364451415) (lf 3195173)) (node (node (lf 14966579355) (lf 138555109113976) (lf 14966579355) (lf 14966579355)) (lf 4228341791) (lf 127558852591782) (lf 3473751)) (node (lf 127005338443943) (lf 7896134315035445444742) (lf 139104127639781) (lf 10201636888)))) (node (node (node (node (lf 1335429) (lf 15436128358) (lf 1335429) (lf 1335429)) (lf 6789194545579406164104) (lf 12175328519692063703115) (lf 69826438324271)) (node (node (lf 927837191354318982) (lf 16643981329) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187603) (lf 6376054807) (lf 17047716088)) (node (node (lf 32437673631771) (lf 138550948364346) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280873) (lf 14966988961) (lf 3391797)) (node (lf 3422904355) (lf 4228358193) (lf 108807751456828358694338600) (lf 3359083))) (node (node (node (lf 1351813) (lf 12214255623) (lf 1351813) (lf 1351813)) (lf 3288703019) (lf 15906480331) (lf 1657385143260479568)) (node (node (lf 10134659219) (lf 128653061865496) (lf 10134659219) (lf 10134659219)) (lf 103366442524836) (lf 8120868889) (lf 3195149)) (node (node (lf 2214830101) (lf 16643981396) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 57731139018789) (lf 3375425)) (node (lf 88255274378863047984037892) (lf 55530505150531) (lf 61030076801099) (lf 3539315))) (node (node (node (lf 7379454313395251101828) (lf 15704342535) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433647) (lf 14027448523) (lf 2072795)) (node (node (lf 702645114753925252) (lf 139649252048936) (lf 702645114753925252) (lf 702645114753925252)) (lf 101167352037526) (lf 51133398294557) (lf 3162395)) (node (node (lf 2214846491) (lf 126459138850916) (lf 2214846491) (lf 2214846491)) (lf 68723570810909) (lf 56631493189671) (lf 3293515)) (node (lf 30239724216359) (lf 56630687883331) (lf 68726792478821) (lf 3539325))) (node (node (node (lf 918828892453732484) (lf 12482723857) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 5704933443) (lf 2072797)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 8120639541) (lf 69825364418639) (lf 3162407)) (node (lf 1318945) (lf 8523341879) (lf 66527500755045) (lf 3277149)) (node (lf 127005875298467) (lf 44535120453701) (lf 139104127590573) (lf 12080685108)))) (node (node (node (node (lf 1597575) (lf 16644087928) (lf 1597575) (lf 1597575)) (lf 1400875) (lf 5436448843) (lf 131407411994799)) (node (node (lf 663569) (lf 17046683665) (lf 663569) (lf 663569)) (lf 3959840803) (lf 14899929238) (lf 3219847)) (node (node (lf 50029859659795) (lf 119860189937736) (lf 50029859659795) (lf 50029859659795)) (lf 1116994424628641944) (lf 7181475939) (lf 3359031)) (node (lf 11476967587) (lf 1441185969377509408) (lf 136904835915977) (lf 3342701))) (node (node (node (lf 319495) (lf 13422362631) (lf 319495) (lf 319495)) (lf 4094042157) (lf 15906480325) (lf 1657385142991847472)) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 52233044189211) (lf 3326221)) (node (node (lf 6241361941) (lf 125358687682646) (lf 6241361941) (lf 6241361941)) (lf 8389107771) (lf 13134568224772871192612) (lf 3522881)) (node (lf 125905692565667) (lf 55531042054213) (lf 13355938164705535475754) (lf 3424633))) (node (node (node (lf 368645) (lf 16912449543) (lf 368645) (lf 368645)) (lf 7449485359) (lf 14966972615) (lf 2089147)) (node (node (lf 30238650343447) (lf 12080283700) (lf 30238650343447) (lf 30238650343447)) (lf 3825655861) (lf 68725718556701) (lf 3522845)) (node (node (lf 2080595991) (lf 139653278580836) (lf 2080595991) (lf 2080595991)) (lf 139100905971869) (lf 13208364209916567142438) (lf 3211601)) (node (lf 56628540203047) (lf 118210990497987) (lf 8389501029) (lf 3441023))) (node (node (node (lf 385055) (lf 688145) (lf 385055) (lf 385055)) (lf 3288719405) (lf 5839151123) (lf 69826438225983)) (node (node (lf 1253401) (lf 128655075131446) (lf 1253401) (lf 1253401)) (lf 3825541145) (lf 14967070935) (lf 3375401)) (node (lf 10625473221738958618640) (lf 34638576148511) (lf 7047274569) (lf 3514795)) (node (lf 8486322024707295297670) (lf 114912455614661) (lf 8523735147) (lf 12483338298)))) (node (node (node (node (lf 873787397950718084) (lf 17046741118) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994520702001000833058) (lf 5436448837) (lf 1144045712696983726)) (node (node (lf 1712273) (lf 100065759117336) (lf 1712273) (lf 1712273)) (lf 29140480991253) (lf 5839167561) (lf 3350935)) (node (node (lf 10404368998033204142098) (lf 136352864600136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576115755) (lf 6913024067) (lf 3522871)) (node (lf 29139809902627) (lf 5033746499) (lf 136904835899561) (lf 3441009))) (node (node (node (lf 1368199) (lf 14362001415) (lf 1368199) (lf 1368199)) (lf 7315365933) (lf 5436465223) (lf 679987)) (node (node (lf 46732801122323) (lf 11274977320) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579666835947542) (lf 12765570287955625001034) (lf 3260687)) (node (node (lf 12684861595) (lf 138552827412566) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 129757943210180) (lf 3195205)) (node (lf 125906229469349) (lf 125907571876035) (lf 16040960235) (lf 3187075))) (node (node (node (lf 1286289) (lf 10200743953) (lf 1286289) (lf 1286289)) (lf 4228243495) (lf 5436465229) (lf 1144052859522465978)) (node (node (lf 84023517438318590189256710) (lf 126455917625396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3825655849) (lf 14832853149) (lf 3277089)) (node (node (lf 6375858207) (lf 139653412798566) (lf 6375858207) (lf 6375858207)) (lf 1135011022027194524) (lf 131407143297191) (lf 3391829)) (node (lf 96218610196643) (lf 127008023060679) (lf 8389500973) (lf 1089543))) (node (node (node (lf 1433745) (lf 14630469649) (lf 1433745) (lf 1433745)) (lf 3288703017) (lf 46734814781461) (lf 1720444884026638398)) (node (node (lf 2214797333) (lf 109963645616186) (lf 2214797333) (lf 2214797333)) (lf 94300641405253634983526424) (lf 14967038159) (lf 3522857)) (node (lf 1335331) (lf 69823216672815) (lf 8121032805) (lf 3457381)) (node (lf 89464347826477860678582308) (lf 1044945627757707400) (lf 7449927759) (lf 1089620))))) (node (node (node (node (node (lf 548899) (lf 15301640197) (lf 548899) (lf 548899)) (lf 128104447402149) (lf 58829979607107) (lf 61030076833871)) (node (node (lf 1433759) (lf 15436226662) (lf 1433759) (lf 1433759)) (lf 3691421747) (lf 1761367) (lf 2089213)) (node (node (lf 828750302635278472) (lf 126456320278586) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614297257) (lf 9371950412022486253726) (lf 3309867)) (node (lf 2886000675) (lf 140200551833775) (lf 8121032745) (lf 3457383))) (node (node (node (lf 565253) (lf 11275395112) (lf 565253) (lf 565253)) (lf 1053937981860438178) (lf 7315628109) (lf 7449976881)) (node (node (lf 1812127763) (lf 119856968712216) (lf 1812127763) (lf 1812127763)) (lf 11363464596172608667668) (lf 8120885273) (lf 3383707)) (node (node (lf 2214830107) (lf 15301640276) (lf 2214830107) (lf 2214830107)) (lf 11584834533905444192282) (lf 59930430972003) (lf 3522875)) (node (lf 55528894308389) (lf 111063963566275) (lf 1117020816129196200) (lf 3391859))) (node (node (node (lf 110512261243017) (lf 15301927012) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 7449731147) (lf 16712007864)) (node (node (lf 99516071190675) (lf 128654135607336) (lf 99516071190675) (lf 99516071190675)) (lf 105015642742935) (lf 1810525) (lf 3277077)) (node (node (lf 14832607389) (lf 136354072559706) (lf 14832607389) (lf 14832607389)) (lf 8389107757) (lf 1892455) (lf 3162443)) (node (lf 1368103) (lf 56629748359235) (lf 8389501035) (lf 3441021))) (node (node (node (lf 1417373) (lf 12080783412) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 941365585509941392) (lf 208915598639164)) (node (node (lf 118209782161559) (lf 102266795671606) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136281) (lf 52232909938719) (lf 3227941)) (node (node (lf 12819095703) (lf 139654620758136) (lf 12819095703) (lf 12819095703)) (lf 8523341883) (lf 130857387475110) (lf 3359067)) (node (lf 127005875314855) (lf 8486430125394151096454) (lf 130307900350669) (lf 11274616837)))) (node (node (node (node (lf 1597573) (lf 15704342533) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 129206375243971) (lf 69826438291535)) (node (node (lf 139273) (lf 16644186232) (lf 139273) (lf 139273)) (lf 3959873587) (lf 12617996332616565440534) (lf 3162371)) (node (node (lf 50029859676187) (lf 139650460008506) (lf 50029859676187) (lf 50029859676187)) (lf 136901614280857) (lf 1826977) (lf 3424565)) (node (lf 6644129827) (lf 1441185969646010416) (lf 136904835916005) (lf 3391851))) (node (node (node (lf 1613957) (lf 12214919222) (lf 1613957) (lf 1613957)) (lf 3020251173) (lf 14027432133) (lf 1657385143260479536)) (node (node (lf 10403094675) (lf 136349643374616) (lf 10403094675) (lf 10403094675)) (lf 103366442524820) (lf 8120770585) (lf 3244301)) (node (node (lf 4093911069) (lf 16912449620) (lf 4093911069) (lf 4093911069)) (lf 4094124085) (lf 13134568226422340206660) (lf 3408193)) (node (lf 88255274414894044026257412) (lf 55531042021443) (lf 61030076801067) (lf 3252619))) (node (node (node (lf 237585) (lf 15704580202) (lf 237585) (lf 237585)) (lf 3288719403) (lf 16040730831) (lf 2072763)) (node (node (lf 810733704834072708) (lf 100067638165556) (lf 810733704834072708) (lf 810733704834072708)) (lf 855785096552431766) (lf 68725718605901) (lf 3195163)) (node (node (lf 2214846487) (lf 128658162139236) (lf 2214846487) (lf 2214846487)) (lf 103916399665325) (lf 13208364209916567371846) (lf 3342667)) (node (lf 56628003282983) (lf 56630687948871) (lf 59930565189709) (lf 3359103))) (node (node (node (lf 253969) (lf 12483436602) (lf 253969) (lf 253969)) (lf 16040452263) (lf 5704933395) (lf 2072765)) (node (node (lf 6715326495144419672198) (lf 119858981978166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339638497305) (lf 69825364418591) (lf 3211559)) (node (lf 2214846493) (lf 8523341871) (lf 57731273498697) (lf 3277151)) (node (lf 127005875364007) (lf 5436416071) (lf 1135037413930401964) (lf 12214255621)))) (node (node (node (node (lf 1335443) (lf 16912449541) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 5167996997) (lf 140203773452495)) (node (node (lf 1187977) (lf 17046839422) (lf 1187977) (lf 1187977)) (lf 3959840787) (lf 14430027926) (lf 3227907)) (node (node (lf 50031738740763) (lf 125357748158536) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 6778806339) (lf 3408183)) (node (lf 11476983971) (lf 1441184869865881632) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 581639) (lf 13422878792) (lf 581639) (lf 581639)) (lf 7315267629) (lf 15906611405) (lf 1657384043480219696)) (node (node (lf 29138736029715) (lf 100066832859176) (lf 29138736029715) (lf 29138736029715)) (lf 1499191) (lf 51133398278171) (lf 3162383)) (node (node (lf 6241624093) (lf 126458199326806) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 13134568226422339960868) (lf 3547567)) (node (lf 125906229436579) (lf 55531042086981) (lf 13355938164705535279146) (lf 3449251))) (node (node (node (lf 368669) (lf 16912539772) (lf 368669) (lf 368669)) (lf 3154468903) (lf 16040714439) (lf 1925339)) (node (node (lf 47832447000599) (lf 117659824472116) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813353) (lf 12839352759550854397980) (lf 3178785)) (node (node (lf 4228112411) (lf 128658296356966) (lf 4228112411) (lf 4228112411)) (lf 1135011022429913260) (lf 13208364209366475784230) (lf 3244369)) (node (lf 88858040197222780681601030) (lf 127007083520195) (lf 7315693645) (lf 3473791))) (node (node (node (lf 647199) (lf 1187924) (lf 647199) (lf 647199)) (lf 3288719401) (lf 6107586627) (lf 210015244632158)) (node (node (lf 18143619768341) (lf 136351656640566) (lf 18143619768341) (lf 18143619768341)) (lf 8120639529) (lf 14967070927) (lf 3408169)) (node (lf 10805829789) (lf 69823216705591) (lf 7047274537) (lf 3375461)) (node (lf 1384489) (lf 110514274869385) (lf 7449960527) (lf 13422362629)))) (node (node (node (node (lf 1089541) (lf 1187975) (lf 1089541) (lf 1089541)) (lf 10994736874783114616866) (lf 6241787981) (lf 1144045712696787118)) (node (node (lf 1204243) (lf 102264782405656) (lf 1204243) (lf 1204243)) (lf 11363464596172608782372) (lf 8120885333) (lf 3416479)) (node (node (lf 87421711769747) (lf 138551887888456) (lf 87421711769747) (lf 87421711769747)) (lf 11584834534455804051498) (lf 6913024035) (lf 3178809)) (node (lf 55528088969251) (lf 97322144410151951708749891) (lf 128108474212521) (lf 3457393))) (node (node (node (lf 1630343) (lf 14362402902) (lf 1630343) (lf 1630343)) (lf 90673421238059478307651620) (lf 6376005711) (lf 203416228479026)) (node (node (lf 46732801155093) (lf 117659019165736) (lf 46732801155093) (lf 46732801155093)) (lf 11437233557518980268054) (lf 12765570287955625000986) (lf 3293455)) (node (node (lf 10805813397) (lf 139652339056726) (lf 10805813397) (lf 10805813397)) (lf 68723570860061) (lf 129757943210148) (lf 3342661)) (node (lf 125906229502117) (lf 125907840344261) (lf 15906726059) (lf 3219847))) (node (node (node (lf 1417361) (lf 10201735192) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 5436465225) (lf 2072701)) (node (node (lf 100615582834835) (lf 128654940913716) (lf 100615582834835) (lf 100615582834835)) (lf 3825655833) (lf 1135028616763637916) (lf 3293473)) (node (node (lf 10805829783) (lf 136355146301546) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 130857454854342) (lf 3424597)) (node (lf 100616656707747) (lf 118211393151171) (lf 68726792429645) (lf 1089553))) (node (node (node (lf 1695889) (lf 14630920282) (lf 1695889) (lf 1695889)) (lf 401453) (lf 6241820741) (lf 1720444884026638398)) (node (node (lf 101715631349911) (lf 12482936890) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974313) (lf 17114587351) (lf 3162411)) (node (lf 2617548835) (lf 69823216672799) (lf 7047258185) (lf 3539301)) (node (lf 89464347790445215167578120) (lf 1044949476249747592) (lf 7449927727) (lf 14362001413))))))
set_option maxRecDepth 524288 in
private def p2477709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184571886b1126131c344889706da2bd433c87c38fa61f143e18acf13f2222c57bc65910dd2bd62fa865711152bc61438a5b05aa1f82571c87b0362223c0308509098e21dc24a8ab51522217c449805f00ba2b8c4338303055e196c1ad4ae3868a02fc1758a5b0f8e1edc38782a105122b7e32d886e836306c443d481f8a36181454f47e18f8e1c6415e471d8e6e1c723dac85f01ce21aa173c5130baa29720d8c5090362125407382e6836314240d8888709260f7456f887283632bd4579889315e2018428484c7092606c4329889685cf217c2568876836321ac2fd81b1041b1ed43db87d5149106c62fd83c50136025c3f0881f0c860b4c17282e705b621dc431885f10ce12a4070887307aa00740d8820d0426071c2cf855511061e0c2ea87c515c52bd6284849495e7136c0304af18b0a2a9c4394aef93ba19da570cae10cf52bb654b86768cdb07842b0406180ba018433684de95d727e4574c9f10c852b9e1af82c895cb163c2b04ae38f86198a570c9dd0c852a9e04e80970ad215cc55383fe95bf12a443b4add8fae18d43cfc7a10f3d2b6e431830b10cd2b661b3867895af171456ac5150a612b4e31d82ba8d771aec03c4ad195320af2567c5c70cc51a8635080b50e1e0a824d8c9b10b692b3643d8acb893e21da564c49f10f52b1e2e1853e958b0cec333497f92ea17544bf4ac393861f02560c7cd0e260a7a55fc7cf157b1f443cc4abb9482199a55cca410ced2ade4bf8642956b026404b8ab381ce0c240834ab18be6146c2a74aaf850e0a7a556c0d1092d2a4e04c809705a60b8417c8a9310d52aae0d389be955307e43174aa787ba221a552c09d012e2a8e1ee859507fd2a8605f82a2953f07442a8469f83a218fc2a8869f0f4d2a761b68a3d15370aec54cc7d50e331edc38c4a978faa2a563db87849527217c0738106952301743f080e701d60332547c099012e0b4c17c810710bd2a360e88a8b85020802544c3a9078a0fea543c2810c5d2a162fa867695070c1c1664a81935614c253fc1ed0acd29f60f685648e6b0e44352c6a50e6929ee302854e94f30a3c15e497d92fa1dea53bc303055929d61e5855294e718142a84a7181ae29be1b082bc94db173433245cf8a2a173c1db852e94d70db41604a698a2a17142be852e8d271efc34946b98d7201e2533c23904660e5a532c2870579298e197839094c30bb452fc289065e0a7a355c6ab00b525fe4bf87b494bb0ed4297499b851a1a46348899a94b70d143334a59817e0a823a3c217043612fc25e81130232101c20189988cfb0d9c33e43598f7a1d1a1abc35900ce0d5a52bc1e7042110c6218842f0a7929564a8857f12d60f7448e443388660f02529ca531176160448b4a538b1215fc4614a518a862022527c3db0abd077e0ef82cc949b13f4525c3d9093129261b68678948f071c2b04a459482198a521c2d30c8d29064ed87c0947f041c2878494947b0db433d47638f6e1d8a3b0c7d10ec128ee18786469473270c3bb477d9472202a351c77d0cf21a8c3eb4a3993aa201a51bc1c70aa928d61e5854e942b10fc50a477387ba0ffa360c7730d3b01e434e86c094670cec1904a3187420f9a517c60f0ced28b614382a294570c0c32346fd8d4a1bf237cc7b70df128a6513866693ab009c01289d4944f25f43874a258bf6288e289854e9443144c2fd856b0aa1287e0f38560943b1de437b4a1b87ba157a50cc26d0119285e386872e942b110433b470d8f8a1c32504ca090ced284e27a84948ef31f143bc4a1192f217ec4ef4a0f87ba12622abc6050aad1c5638a87d10e5928364bc8a0b8d421ed2504c9dd12f11b363de86cc940f16844f04a058cf6112c33c46cf8f7e1b3a501c281040528062ea856b137d27fe30086768df71bec1c786a30e6527f60de859f0a7d27ee18182ca93f30cd433349f78d461bea4fac5ed00d927ce33389f18f6627be3e287c293db276c38549eb8a0212524f4c9910e151a7e34f878293cf138424a49d393a61bea4f2c5f10ac11c4e352871293c71ecc3e2870d05451d763e2875c93c30c343234711934a1c424efc67913bb1ec44edc7d10f9d27664e187b093af1ed43db879c93ab144c29949d38f421ee2378c7af0de11c8618f86a78d4e1c824e8c02500460a8a4e7c3dd0ac927361e2854e935326a438649cb86060b324e4c3dd0b2a15924e3c6d30e0b1e5c38249c585120cec14f49c38fa21e024e0c3b50a6526fe2898530937b0a1c3e787d50d4e1a84385872d0e320a841c880f7057926ee127821c9373150c29f8435078126be22b89ae936f186422b808c936b14542e285b4936714542e685b293631f043c6c7d10f1926be138808c935b1e043e886f493571de44d4c7c50f65269e38d87878f421e1a4d2c6a30ef9268e06b82bc9343074415d46958d2a02f43498008932f00240d489968d731ae4356c05b0d2a1ab24cfc5f30aa1267634880bd13371a3c00449998012265e02d868f0f7a1aaa4cac2bb13271ec44c8c7d10e29263e2be8530931b0ddc33c498b8baa26261a28664930f0f74249498583a607544c1c00900f21a4c3df86b893031ae403c497f8cc625f635087c692f7039c24b49798ae6190a4bbc1e70ac925d62be864292e7011c10749718ae623724b7c2f7116d25b62b9892892d725ac4a8856b12b125ae2be85731299) (ReplayFast.packedGroup 6 0x64c4dc4b8d8d4a1f625c5c28105d20e3a5c4c58f0b3624625c3c37705792e1628d86050e6e1f4c33b4b8388ae0f925c0c58f0abd2dfe1bd83790d712df608c899890ff21fc00a8011002602323d6c2810f591cfe1dd80090e7d2dee144873696f31c243c687470b691b2e36586ba96ef20fc5bac7370fa50f4e01b844307a600243a246cf8d9e26025b9c2f705da22d25b8cb7105ca0bc44674b71916a0b6c45b4b6f851e0aea5b6c5030a0a00525b5c361066a0e3a5b4c26b04de06625b3c1eb0acd2d9601f803b092d29ce44f883f113928963e7889890b7146c5394847908e215e1b3867a909f213c4b185cd12a9214e2f985b2909f258c421895490972bf42e6852e908f28f447348438a2a14ba41fc3770cf520ee48388f3051e0ddc18f4837805a00ac15848338b02161c4a8404d812e0132417c82b116e0b7c44c482b85ea0b7444e48278b8e17544a747bf91e21efc467482381d60b2a40ccac50cc6175446d4805867617543df8a270cc91fd601f803d0acd1ebe0ca87ae8fa3161c32147c591360c2446747bf834e2712123c8f1061222a20e1c2b1055e091c0e147bd8b2a191a3dbc36105ba0e3a3d7c24103811eb6147836105ba074415d8715071d1eae0d289be8e2315c438847a98ad6289200ec80100391e9e3fe87a88f4b1fc43d347a190321e923cbc8150f411dd640e87968ee320443ba476b8ff21dc23b4c7ed0ed51d9e3f287688ea320343b3474d90121d423a4c7e90e991cae3fa8748811b20143954039805200e2026c029009901260148048809700a40254045811e00c40224015802a0232009c01301190046008808c803b20fc00e47a9907600723d3c82f00391e9642b801c8f43214c00e479790b600723bac84f00391dc641b801c8ed720ac00e4769904600723b3c84b00391d46423801c8e9b209c00e474990660072395c8430039020e041801c8103020400e403f807e007201ec03d003900e601c801c810b021400e403b8076007202dc72b00b5002639580088dd71cac37540798ee201e234cc7710d311d0e3b8874c8e771dc43a146df8ee21b7a358c7970d611a6e3cb869a8d2f1ebc34b46e78f5e1b9a365c7af0d951b163d786c48e731efc3a447018f7e1c02372c7bf0dc91ca63de87288dff1ef437f46ed8f7a1bb2361c7b70d8502ae3db80aa8e6f1f143d346b58f8a1ad2393c7c50ed11c8e3e287228d7f1f4435f47098fa21d9a09cc73702711b8639b87268dab1dd43b544298f4210a21cfc7a1073d08fe3d0823e83231e840c8463f8f5a18fa361c7a90c7d1afe3d2863e8d7b1eac31f44298ea210a21cfc73b073d1ad639c839e847f1c2411f41918dc2064209cc6d5027102ae36180aa80f31afc03c46b18d7a01e202dc6b500b51abe357805a8d371ac402d40098d36002234cc69900111a5e34b8008937b0b644de4a398a2628e24c2c03513090b9e2ba82e68d1f00943474b138a262c4a2abc51b0aad2c5e01f8b1696830c445a04aab8ae22aaa4dbc03f136d037601980dc82eb02440ba40c5804603120d7c025035d06ae01281aa835b00940d641d9806a07620ebc03503ad076e01a81da87a300dc1e843d3806e0f4a1ddc02707750ee601383b888c70254231404580420112061c023018528c62cd864688cf00fc5184433805e10ca1f4c03f07d10f9601f83e487cf00fc1f3404d80720132142c09d08cd033601580cc819f00ac067409b81360a12024c0390091012e01c804a937708b44dd49af807e26ba077c03b01dd03c601d80f083e300f40f840f3807603ca1e0c02f07810a0e04d828283eb00f40fa41f3807a07ca1e1c02f0785071601681c4838700b40e141c1805a0702057c02b015d104e21584128d1f144c28e851f001206b434787bd0dc52d8e1f1856696c32afc33c43ed87da18b25a8cb5112212d7e2ce86468f271e843c94b5d89c214425adc29f0e1f1edc3874b5989ca24923c7c7c50f1d0fe61ee83f88a830efc2a04b5788e2248a35bc6b700f12d561a6866696a7098412f82ba8d67016c3b886b296a3128c4914b4f9416190a5a6c5c30a892d2e2e3866496930f142494b31966218b25a3ca8514822b3a349c69300111cf63df873c968b171449540af815e04ec0674b43957e18ba5a0c047020d2cfe06b88a2844f196411341d383a6147c2a84b3d8c0a19da59dc3bd0a792ce62e3892a966f0f542494abd894e228a3c0cabd0f012cd62388924966718bc598c665165f27bc3cd4b2d877e14f2595c5c30c6d2ca60f382c88f0b1edc3c28550964f16045434b25851e0ddc1904b2383da0b42590c37f163f13bc33d4b1d8aaa2c6e3c287b70faa19e258cc28106ce0e3a58bc385135d2c564d4829e962715b432189d90aa52c4615882ad02860332587c94b161b19544814b0b866a24224dcc9b9005e150a584c2dd160f0a3c582c36105751e9e3d3863e960706cc29f4a19807a2862580c289050e239a388c1a70e222aaa57fc16709352bf6289851512ad1ade3de86b68e231c4414f44138746104a51cc54f147214ba57dc289053d2be614389a295bf173433147cf850218da3bdc56b0a5d01863bd865700c11d7e3db875e8ef7222c57988930b8e018426386630d121f0444b87d10bea1f3c33c836715bd136e3db877a8363018426d81b095eb0db45784ae385020e520d8c1b1111e)) (q (ReplayFast.packedGroup 6 0x8e40bf8423026e1acc374898903550ece2fd856b0a2617541d986770faa1f5c26d879f07da14ba1d9c5fb18ce17ec2b585d507660fbc31643b3806e17ec2b585130baa1e743cd879909b627bc4ed89bf0a5e275433186650cf208e41d9813704a631963568c6498cf15ac61f879d09b60b9c43a42538bf615ac2ea825d04a628843c0862e82c7058c0774c658892317e0ae8980816f02dc14682a0933f146c4cf4c598b06190a614c013002a00ea5b8c4e9145d1c9627486768dcb139449a433988d612fa094c12900020d9c41287e710c20cec14488bd0dca2324392867b187a19e450285f50bf6231c4628b710f8e1f0438786a7063e0c840ac86b100f22604369870718c62714152833905a602f408e846b0d862f7460988c296e320943f3886118b2195c460472586761f4c4f78ac50cca132c2e388c10cae231a372c8bd104a218419d828918521c943e387c10e1e282c35389db063e0c8461e8a0502b226043728b7318bd1c9627088250fce218419d8289158a308c26984d50d5a1c943878c5316e20bcc44c8ba510091c9639287d5064230f45028159130126a64d482a0985322f43f3886106760a2433d87d50fa61c3c50589ef0e462b14611831f0996134c26a88c10d661ba462f8b7105e6226424f8c2898c70604117821e98bf25d414f8181045e06b262ac8bf093e22f2616c57d118530ae2568898985322fc5f2c4f517492e6e0c281ac900b127c45f400182522e6c614836705d20002390c12b09ad00064028c2d0e4230ac000870b18a9000656284d51846134c3598707067619942e384cb05121a9c4ed8be5063e30f4000821e98ab1c8462a8ac48e4330ac402872098570a244e8870d0e5e30aa402c8050676220462f88850b1e30ac398872f0e1e27bc4e2866518c3066c5634c5f8aee17ec5b08c3e8e431c84616cc2d0f991c86390883918b131762ea863698b714743614c5989d613a419d8289158a308c25a84cf09a20c8435686e113021f6461e4be586760a2435389db064230f4502815917c91a565e085230d29315e2ea862c98ab0a2419d8c5389020a82628c947099624b2627c7c10e1212f2626c8511897127c41c4c498dc21f320cec5870fa2274c10041298252067434588ca988f09ec1c74a5985d629620cec129051230a4345885511220d9c19782e903392b5e24e891e8d83160456b44f18d8213c256bc1a715ad1b7e33b8a850bf6255a094cb9b119623245b98367025219e42fa864b118d04a619782890faa1f4c3ec870f14161c8c3528a61054225d418f8321072206041178129029a03f40d681750dbe1ba2622c75308c5309628084fd176d06760ce8c2498870c6433c4c41934a1af261fc095012618d261ec3790c0619e24fac5eb13e930ee5e481a7110130e626d8530986f0c9c2d884c2986b1794016802f0a8930ce28d87369863118c02d875897cf130c25e8119022613244cc433985120ce45f3499d933a1aaa617c3b70bae2ec25cdc28905d230a46178851111a0d9c5cd4c2f8fa21eec616c6a518570d9c6124c2985d20d9c6128c27971a19ea5cdcb9b065e0676398872f0e5a1c3c39189db066e2bec190819d063d30961978b9897370cbc5cd4c23867a30862ee8664955328842ea8aa9137d307e28f81cb0aa12ffe10f831e8dbb148434b45ab8dba05d20c7c18f0b55096e38782a0833b281433c819d02b2096c4c085f517fd30764f78716944f289c5624c1b944e0a8260ac5dd0baa30543564c1993de279a60bc27d0bba18ba60ac8070b1e202a609c58f0c8d30462ca8a1a981f0d9c5c5c32f1715303637f821e9817257c28a8950981311842e4862c8dbb1ac436e4c0783de159a602c7230e5d264e2bc81d10c86264c5b74c038b22286a600c4270d592ffe380821e97fb1ee43c3855497f70cf43328231063d2fe61bd837913011eae2f087aa970f0a3c5c34bf790ce004400a80130ed12fd6520867a8edb144c2b885328e430a2419d8ac50cca109c39084d7025604d419082a10e1e1c9226bc4d70d361db25f9c0130e912fc600987968e430a243904bef92fa19925f6c60512b116ae2d5821e97d7039c0824be995f60cdc0ce899897cb0a2419d86b10d6e1b4c5f28ac50cca134c26a86ab0e430cdc11887210e152f9614487c70f821c3c3538be506412f9e06082a497cb0a245dd82a1017a04725f1c7870d792f862fd88dc97bf17d446f4ad181a22b425eec5190a2e1a4a5edc46d08de1a4a5ecc3a90a852f5e5c083e113712f560cb822493cf1c5c3e982bd0cf603444f34bd388d224fa5e8c36111f52f3e0738bcd87ba125a5e5c1ed07c62eda5e4c08f0126080a365c2bd16a61b2c06e4bc7876a14da4e3c11d138e087a5e2c5f5129d2f0e0e3885a978311b429086c2977f285c1504bbd88d21b0a5ddc28906722ee606082a0976f0054008803c976b010c10045bb8b6a106c2dd4bb38bd215125d8c1a70a6d2ebe28e851f13052eb637087d8866f0a2419b447d854618e423e8532975717ec4c64ba988da11bc348447988f21a5a5d3c88510921ae25d2c0e709292e8e23b87369743073c0e5898295df2bbc3214b9f87522e762a1853d049207025cdcb8b11912e66140838e972f039c1654337866e2e560d1829e83b7080c100817f03b52e4e23c8477022e260a5c8c3a90336150a5c7c1f10036) (ReplayFast.packedGroup 6 0x1e7c40849c985a60bc46544811902217cc3174837801a002c007808d106e0c143fc4837801a002c0078cab192e167c3b547f184ba1fc2400c18902fe0a7a3f8c251071d1cae149846f0e6d03ee0508998811b002c006800f011a1fb43f880fb051e1cac52887a1005600b415882b3065a2004640866490031fc4400881d06da20dc04687ed0f8e1f3450586a513920e3c40a8281061a1fa2400c0fb0016003400787f1051e2002629c5d50cc92946015802d06a20aca07dc7f101f60db4528881c81f703ec41bc08d0fda0b4c41b40fb811a1fb4015800f001a002c01680fb0e321c7439887bb1392314c40a47f9994a1d9a07dc00f001a002c07d873114161fe43cb89c9811a1fb4015800f001a002c01682b1196e1f9418587490c86160c65d88088ff31fc415d81c7057a02343f6802b001e0034005802d05620c3418787490ece074406b880d003a27243fc84ab0ff9333e265866681f71fc415e808d0fda00ac01682b3065a03ea629c2b105660c341968b990e912e561a08b9496430d0414f8233071d2bc637381ac95a311242a7408d95a220740468a518fe2003c006800b06c2200632a872a811b1fc414382d5001600340078a510f420d1440087e51642007404680d1057a2bc438b870d18a61ff2046c345005600a4007800d0016040c509816d0ffa02341c884cb19971cbc4f78a5a95a3002c006800f14a21e841a288010fca2c843f8828705aa1f7c3ee802b00520db456882bd01a2040c0b683910e621cb438789db054219e4502837f01421b2a568c3450fbe1f7400f87170e3227bc38687310faa262452d829f19b20e4433d8679140a08ec213813104aa054c35c4a5190021f943f8828705aa00ac0148687103a0db452884e10a1e28f4568810294a31fc4343881d06da002c007800d1642007414382d50d161e5c52886430f62264415e80d10929305637881d89643335c6658cdb001e003400588010fca335c2438ccf06221d243fe87f1050e0b541b68cdd0f42338433c8c1516420aea60ac7170e3227bc39889890c4e3362590c00f001a002c40087e5090e333c18887490fe2074440681c70fbe1f741b68ce1140a2c844c086790be20d1414382d5005600a4668810302da0e44398872f0e1e27bc5dc89890ac2176c60a4ce1868a0db414382d50faa1f6438787190d4a0a7c15d8cdf83f233625fac4cb09ca2fd452d4cdd8d16335a66dc00f001a002c40087e519ae121c66783110e921fc414382d506d209dc0e682bb0e321cc464c8cd9868a0e3a66bc7fd001e0034005849f0f2d335614382d506d6036c15e4bb986862ee2531c2d506c2298a669c5f50cf133463f8828705aa003c006800b01a20af41b0836d0e56195440e4ccf805600a400581050212057c0794ccd8b2e191a664c67b140a13c2400c00f001a002c4008cb70f2d2006345800b001a003c3d083450fe2332440080d7050e0b543fe80bf05421c2c4c882bd06da332e344881c99931ff405f87f1050e0b5466382a10e1a1a2440e836d13cd331e007800d00160d1464c4cc5850e0b5405f8cc385421c3c3e38a5a998317543354cbf9836199265ec5f51369182e30586b6997700bc01685690a850dfe1bf82bd02b619ea1a5c34b184132e6005800f001a1e9a65bc4ad0ff932d6269866299670af44f4c9e9054132c61cd840894a315a4017802d0afa2942657c49f0f4d32b635f87b0995712a43fe4ca9906e1fb234fc5f30a361a7a07dc0fb072104be1ca812f071d2d4e13d8b530c5d329e19a8664994b12b43d34ca38a1e040a640c02f005a320207dc16d01a200ac01480fb02061f92650c36d0575327e3fe84a90ff132762c181a715032a043214c9b97d6007264cc68b0f41325e0318029005a083c10982630505325614081fc992715a4007800d00161a2440e82530baa262440687c70b2e31c43a44c91868a0a04647c5fb16652fae015802917d532360b6851099170a043db4c8987962ac2643c1a70b020a046338731071d32162d0864699070edc1d789989903170c2ea8545101131fe35f87c095ab06a456a4c7d8bd2179c0364c7b879a0f3c4c1435386a60d5403643e987420fa263cc3350f59275e31689d70c8531de12b8187043931d60de853e98e70a042c3863498e30d1417481a718cd1f861b682870fc22622635c5810baa0a043e987d713de1e7c635863698df160428a85f50a5e2c9c3bc879a98db0d240b9839698d71754332834706920cd43318c69083e01dc21d843d088210fc26b86ab164e11c4366879d0f361d8c39384c30236029c2474c698cca198c1a48347083e30c2633c4db0e1e14c4632c63b053d310633e8abf164d265e1da846b188214ba3a0c1bd0bd2179c15682b1028601b22f0c51905161b0a1f6c1a1132d0ee633c81c715cd0ece1a585e10cc90e3628c828b0e6d094e2ea85130ad617ec1f6867904a6153c3c18a9513de1e74332838d0c5d094e2fd83ed0cee15ac28985d507661124129879d0f36136c4f7852f0cc60e641dc874109160f421dcc4230e7a11fc1dc4aa986060b224eac03718c9094e2fd83ed0cee11241d980370cf2094c0ae856b0a26175461f862d0d6e1d4c4ea852f134a1f24331841f08c52756224841d08c50fb62fd856b0a2617543ea87d30fae136c54a89ef0f3e26fc29789d514422aa43318665187e))) (q (q (ReplayFast.packedGroup 6 0x8d40fe4873838e2792437c335194e2044645486b802e033a433c36114f11f0e00b819307d91dce14382be8d5314640bf85308cdf2aec33c40458d5201121aec5130aa1089e2e6851514da14c4196819b055906c617b8c58813b1764355409986da144c2b881d11636154204bc5f516c22c9a03fc1d10f09017602e887680fb04c41c8407b868a0a1c15040618692017e26a866680bb2d7444b8061111e19bc44987c3013a026404b807d00f6017c02e807f159621ec0d888670a2221fc27084cb08d621cc3b98a3d0cf621ac1af836701ce0c04437810306ba02bc067832b002e089a3b9c66f11261f0c5ae889700c2223c04c809d159606c4288807b00fa01fc433887f099611ac439887b15261f543e98a0b13de1dcc3218a5b110e15e456d487389c22b2c43d809d0132025c0848107016a2a44248886b095228f443987d507f61d7c431c3a9090901865ae88970f86027404c807b00fe0184288886306da0d9c435886f156a196c283486381321f0c337889316ba225c030809d0a221384431830f0cf61f4c445887b15ee221c24e8c0510e628c4441488b93de0264030809d0a2219bc449807d00f601fc27a8ac910fe30a4445486380fa01ec03f8bf719360c24188886b10c6338451e4c9b8132025c02e8109020e02b40674c998612191a57bc30f0f7a12744394ac98132018404e85110cde224c03e807b00fe13d443f84cb13f22bda3b9cac9013a025c54984a90c8621cc2b4877286a709ec1a94c978bba09fc3174b5d8d12223c24f809d013221ec0d8885f89fe14423e1c7c30942217a4bbc2df017e0d1414389e912ed2bce05f82a6954b1624501c04305ea280a3e1c85f0cde224c04e809900fa01ec03f887b03622bcc44785110d12138427a889710fe132c2558873154a221c2fd87c30ced2bce256885e959b10fc225862c8cdf027404c8af30d161a1c4478b5d0cdd2a9e2fa8ad892ef0db44d144298b2625da1d8c3b108512a3e14083968cdf225c33783670c9e21ba433c09d01322a9c28847b58b0e2a1a337c8970f6a220c33d87d514162a3c16982f705da218c43381bd0cde0ab2553c4f515992a3e5668a8f10e62a9c3214a8f8b0a190a3dac7b50c96222a3dac57d150a1f54505864315960b8454782f90f6a21ea649c2b1015a0fb263ec237071d317e2e685309853132c5674be38baa2f8c2974c258996198a602c68b0d12224c129889688f315fc23c4beb8f3627bc5674be3934a1f243314bcb851e2f8a5bac47116ea1dc2079c109020e02b40794bb78de6075a5b2c33511cd2c562e285b29623239c487881f12112c163ec8a5d8d4a0e3a513c2cd00ca0b2a4fac361051e1edc4d5cc05063d092e15882ad0286092a40ac2b1055a14fc2a18143086a092e125806c901b165c4f048098cc6199c2ed833f0d5511e62e28a5c88ef11dc23c47fd83ca15823d2c86b0026004400a87a484ab19e4502815304aa26023fcc90d160a23e23fac027004a14da3f6c975135629a23b3c85f0026005400887668fd30a1c16a82ba8fcb17cc46f435384fe1ae2005c00b06a51f7e0058c248fbb002c61447a1801627d23bfc00b18f91d0600587408e27002c5e5466b80162eda041c00b0105020600580808077002c01d40858016021201ec00b007914360058b64807f002c01f447f80161fd21f6c00b162101b6005806c8483139433b408d88561042017c241044900b616d8287162a190a015c43f18bd00a627783710cfd007e1a2866a801f0edc1d783ec801b03b4165400b811a003c006800b003e1fb4014830306021fe43cb40299952007e007800d0016007c16982ed102a1ff4389876b05d211fc3f4401f811a00bc0158029001e00340058cb9003e1e5c25484ad093e1dac3f2801d01ce040c016880d07ba126428683fa805b00b4404800f001a002c00f8797197212b43f2808d093e00745f583050e92160c0d386430f661de43ef84830ed9007e65c808d001e0034005801f0fd20c1c389876b08ff168464b401f803e11fa389c08d001e003400584ab093a326c3f2447f805a2024007800d0016191c3458c930f41007e0168809034e32e4046800f001a002c18487670956128405f876b003a32dc3a885710e261db423f801f0e1e1f1c6638cc119311c4e3bf87130fb9271651389c4997713945424cb78b2a00bc01483dd07f9007e0168809195626fc153801f054532ae1a081a9054d1f7e0168809034e1de43868aab0eda0a9c151823d003f0d0c00f4711865e0a2438847dd998e0a9a00fc02d10121f7c00f8425075e1f743554ca581da0b42640c4ed145d294630286788fbb1f7400f828d05161a4240ec3710d711dc6272867a8ed3147428f869682a705440a9867a84cb0994141406584da07ca016c02d0ee21a2c40a40638f0218d2016c00d0016003c3b8881500ca1da43d0802d103a294464085690b3a163c3a48c910ea100b6017802d00c6151264fc5f3186b0a041a28b3280cb0234015802d06060ac2031c06300ca19442f74a51805e00b42a149c9871e20de332881193de1cba3b8c771101a00b401785430b22327a3b8c02f005a2d34007800d001620dc3a48cbb1392190c3dc879f0f6627bc14088110c5e17cc3b88c350cca1e82408c00f001a002c41b87490502272465d802b005a0cb41598769068a1f443d087b9186a) (ReplayFast.packedGroup 6 0x23ec16d88e487bf03ac1ef803e9b2f0e841f24b95868a2e526cac1d1133d364e49c84a11159364617682d511ed270e4b1884f127e25744908777138608c26c7c2e111d5363624f84a91225362e49f849f12cd362614784690d3d361e41386649b0b25f46534d838c9a194c3464d81893e24f26bfc91b095224aa427c84f12d135f61a288da827f239c47a88b7066a04fa6bdc82712a617144b04d79894222ba6bbc335169535d6466896912aa25744878963050217cc19a8b6094eb24fc4ae8a75124128ce1448a32827f0a042f985c71665033e0828107027e033a6b9c51b0aa135c6495851b125135be480846911fd2fb65f6895e9adb253c302894c9ad70c341564afd95fa253c28d894c9ad3094c46d4d67927a24bc6b2c4a1116110be21783c093b3256c2658942821304245af804c86eb15b41ae89d90c850dce1b983751301358e0e786090aa11dd6009877495d315f41768ae91315358614b86969abf23b424f88ea9abb0a5c35f4d5b8b8e16ca69dc1e11a7535662af85670b2607c26abc5931aab06cc4dc4d5381ca1f726a8c5930ac12df60898b7c9a9f0bdc5cc4d4d8a0a140c3354d4b82a216aa652c5c718692d9e0f782d1194a12445b34d49867621ec6a3cc490641351619d8b4a9a87078c1674d41860a3502689c6171a2535061c480e3059d34e61f0803e994b32941688d0104ae34e401d4d3f895a12a44504ca58712329269ec345072134ee2c985649a730f842b34775802200543ba4d378c2a184c3ee4d358dce1aba699c50501da157424d4a5d94ba1f32698c2ff165134be1408b329a5b0f841f18011007d007600a80110026007266bc5c719ad34ae0f78713093507a63ee80eb03d22cdc01d4d298422083c122828299d70bfc4d140cd99d605140664ceb819a01a409f8cea9a4f0d6c0348141028e33ae14285108c1b15840f7847e84af185c30c87dc84ab05fc12b822f04a9182e306860a9803079c16647f1899613022a5c3450fe20e3c14f8b2103f209560ec8ceb035903ee1b6854b0a3a03ea11bc3450e621f1c3ea8cd90722262452d823704aa04c46004a17871e285c14f4d258b42348e18386469a430be4170889c81f70d1416a82870cf21f543e987d90e1e1c644f786a505760af452d898916420a844008135084e03ea68fc1b30a852bb63028aed10b5347608c8bdc970715845c1856486371f543e9878f0d860c6c2da418786c2061a111c2230025346e3d98642995b146c6564d198a36343a63ec4030d7108f611e8c7c9a2f0b7414881c919411a8e2fa86a29a2b190c125c9dd15b1017602e824a902b017440a400b80ba002a3efc05d0fbd1e8602e87a08eff01743bf474180ba1d02389c05d0e25004e02e801280230174008401580ba005258bc05d162d26de02e89b680930174024404b80ba012a4d7c05d135d01b602e806c932b15e40e889950c85344e1ed85629a230bb44bc4d0f85120bb4656ccad12f1317e28a8c5e97e30c145cb40b785d602da5b6c05d002a2fc23cbc05d0f2e141428180108f2f0174282850300262db43cb4d0d80ba06f463a8543086a092a685c49f127d342631d82be830f0b840c386429a0f20446534bf380ba00545f94bd780ba0b342b28bd70ac13416597862c950309bc0f844118afa2a02112c26904490e9622883a50821340e2cb8560939f16644e74d0181d60b4267fc1b316d133f625488d299f7309446a4cf98b8e237a67bc5910ac133d61ec849299e7238417088ce99e3011c0794cef89522352676c335199d33ae37686e299cb33944694ce991ae127c46a4ce7868e09fc1c74ce58946235a606c49f11ad061e3dd86a50f6226443d9872313de0cd414789f9194e308c5b78321063e109c09585c70d561fc40c38c0c87f7011c1fd40e981d20202671c2d316dd337639b89e699b70ddc14782c299af1e7c3174cd19572198a663c663148228f2660c3b517c532e656c8a41194d28e61da8a38831b063410f4cb78d122392654cca7193b290442b4c9b90ae234251cc56f147132261478c7a990f234414788ce94df0b545374c7b98fe198a637c905034e22e23dfc7bf116d30be16a82e9116d30a62ea8904980b02fc44747dd80ba00443ee4be78a262f9a3bdc5130ef51f963f288dc97cf15ac2a749e981ca12524d1c1e305910ff64f489a287870ff41ff842f07852f5e0b389ae97ab0ea41fe4ba784de19aa57cc0ed092919ae02e866a8d3f15dc34f400183ee000256dc5c518dd2b562c78ada909716a4425461d85b22be22e8c5d115a9186e30d808b0c392e862358be6972b0ba46434b618baa2cca007c025001d2d7601b8c7a82530a640944b15806a2e823f0c2d50fc12bde1788c9c95b7300c5eb4acb90162e9a564c317108d2ad628a8b148e230ba43884a7b85d22e52527c581185d0f4e1ce83d28f57146c53d44798ae21eaa118c5751911065628a847880570254015418f8462063a0b1c26717a900be0ca802e816302c40b1475180ba004c00880150ea111fe527805d00220054009847e955f23240f389589433017450c466b802619aa549c30914612a461bb8b6e87db005c0db83ec94f30b5455749e580860bd4101489781ce0c04166489387da324c00b8a26911f0cec65f488b817e0b641504887866a322a441c30b056121ee19d866490ef0db43f442398472)) (q (ReplayFast.packedGroup 6 0x41a770c5d5194d3b7e3d989ef1dbb198c33383351851354e6a9849487f70fec6f74edb85a60b3276cc92f094224f209ec13d06b53b5e47f8e6b16de23aa1aec013002a1d32070c991058100ee070803a84a31e1c3cf85ff06ba0944317400f817a003a76ac14f02e93b4e28989bf001e14ba768c2f90c853b3e45584ad12513b3654b87a89d972b6452488e69d930bb446e41b9837201b2763c4ad11553b1616d8a649d870bb444d4e1b9c362432760c89f13f222c275fc253125d3af6129893c9abb2ea46ae86909d77000c14a8181063e0c941b2811c9d730a2435f447d8ef21c3423e87369d6f12a443a43b38ba225f41d94eb591be0cec4844eb393f216ea40ec36f10390e161c2838309b93ac6048809307292fce0088bf29d5f10f42a74ead90ea3aae24f88789d53073c308835c9d4f109c2974ea5895a22c203ec7bb0d4a1ecc4f7834900fa199a2a9c037006a154a751c6111d430dbc33c405f869a017a40ec0611039177e1db85df0a5d32c62228cb096db230c54f88f0877318143e387c1152a276c1dc8d7286371f4c18d8b6c9d3f03ac1ea803e99af2b641408cd70fad3a7669f88a3095e244274dc2f705f2226274ccad911fd3a5e56c88d0930b0a3c6cd8a6f02aa029c4c24e958f261f5a749c9631b3e17cc6974e9189aa134c355431993de1e3c18c8b4a9a5f0cd46974741837a1d042a240df81be00ea2f3c879107a13c229cc49f11fd017629c85e700b93a3e2fd88f29d1b14742a74e8b959a11243ce8a950f553a161708e848b7716ec47e4e89895a226a4cac28f13293a1e19d8289063d2dfe44c84ad117916ee25488fe867f05cc35c4319867a0cfc18c85bb16fd3a1647484a911d53a0e33d86770bf63942740cdd90cf1392e72589669cff0e141c18012948b291433c4e7d878a2ac273dcab112c12db64f78b4a89bb00445b644d989b2137273cc889109a203c11b89609cef12b44524e75868a2382739c36717a139c645f8937127223b40e88d729cdf24e4736c49d125532be0098cae9cd722f40e888ea9cd3296c46f4499807e00ec24c49a792ba23344b188fb121e36544d38b089ccf25f462f4c7198e21f1a732c4590c3d398e731891309562292731c49d09422282730c917124e12ac4544e5f8676238272eca851cb1396e25488e892df0b844b74e59947a23d272bc931095a22ca72ac36d11e92d0e54285f5168526c62e389b11695264e4c988ca8dbb1b7435d4e538bea25a2728c36d11e5393e1a28b4a951f2a3c463484b909625f45364e4d92be06c44634e4b86da23da724c929093e24da723c9271c8b127c49a4e4392d239064ae88cd12c6367c71fc5f31a5d38f6254891e9c77256c4a988cb11f202662fd80989c73094c4824e379c5225a271ac12911b538ce0f782c88e23233438888e485c704a446e88b51136233c0e885fb05c60ddc54d898c9c6317ec2aa4e2f82520cd446e88b50f5a233a716c8b9120e243c46889090bf63292715c8f512ae1eb44634e29921e25744668c7911f5389e4be852e90df17544374e2586c223ca388c5d50e21388e1408b609c431a246c14c9d993a27e270fc90b1c3b27e45208ad89c3717ec56c4e198cce0cd452d88d09b13362447f4b0983a22c2270bc335068a234270ac6670cc6171c5854e1385ee3152106c20d1b7538464ed8a489bc72b646c4c49f120129d66c48a971bc51af6487896312ba233447d8bd3051e074428d8a750d79383e1b388fc9c1b04c41cb4e0b8b8e18ba704c93109522482703c9090252237a5e8cbd1121d29d63c38a749c0b243c4b48d9f194d2f4e5e989309c070bb44724e0185fe0ab26ffc28113e937f618f8157023937be6f78dc39b862af44914dfb864a0c8412c821e9bf3242c464895918f223da6fbcd35035537d61b088ea9be70a044614df1851e23da4d4c9a90c8537be49d8d79125902b6056803a83bb07740cc4ded84a623c26f5c36d11cd37a619d8324990f2a5c56c4b019602321a6f3c37711d53796486837711f1213e4aa896312d2213c4be8ade9bc724344ad896111f218144c64de186ce24126efc367120d37761b3890c9bb70d9c4844993834e238a172c90d12ca232c47c82e506c2264a6ecc5fb0bea255a6ebc1670fb937562e388f49ba7296c6e64c49866a31245624dd192162b14470499585ca265226ec4dd00d9373e49784691279373656788de9b9717c42b34dc99276127448e4dc7893a24020a2c145028e0aca6e2c8ff126204a446a4dc3895a127c4524c4998920c7a4c9c90d11f2256c4b28993119537064958dbf893e24e26dec92f127a127c4b24dbb85c2190a6dcc95112ce259412989589b6f2a5c5284db59002152a6a2c90b12be25946a288e09b4711a46d14d8992c223e44ad881f11951a7e34f8d8911ad1a7e5808129121235bc47389070d3e22e26c4c8d1119e237c46a88b51b122372657ccaf00392d466c68b509b4b36944984bdf97be2392215c42b07460f021efc49507be124a6a4c90b12be238414485c71a9136ce4858db192ce04a44704daf96e6190a6d6c90d12d204a44714dab920204a446b4da9925e2b5e56b893c9b4f246c24e89389b4b248424e893e9b47171c49c4d0b9a1624c26d0cc930599367e2e389629b3b2444252c4a51145129e48084a7113d366e144832f064131be63788d09b33) (ReplayFast.packedGroup 6 0x128444d4e29993238a4736c71d126138a6691812881af195c06b4a798a7e066c53c469f8d3e0d9c0948c8d113a1f8c410885d05aa08dc38c86c301f61fa234fce29191a22ca06bcb010d12035c3f9886d120e20c46b7890f11a2239c484836d05aa39b206bc6890d3e3c4c06b893f1de625dc49c40d7819a323406b47e591ca1f944bb88de9e2725744ab8dd912ed3c46494893112563bc44bbc5c719711a7e34f8e3681af25dc06b880b1092221446e895d1df222aa787c92312021ffc43c883d11ae24fc77c88a492ef25dc77488eb0fde21a441688e711f6233c780c89d1df30d9c77c4ee985aa0b7c44d497796023ba447f890f11a2239c4bb889e9dd30cd406b8f010fde21a441688fb119e3ba444e4f0186c211a47808a710e2e1c346198a5911bd3c0644d88b30fc6208442e88ad1cdb3c0411b40d78ff621d441c893111aa23ac6fa88a301ae39b2786c6fd0f453c2e28d8c7e9dcf1c64361851b1dcd3c160db89b89e03146c3614efd861e28c277dc30314613a4e1888a308e231c44749868909260f144a9895b121a3bde4b48b11190e1ea2749c711125e24f4234895b12a6144c48680cd0d1225a470d87d316f6238c74986468e231a2477e87111e022532388cefb1dee125406880cd0d121c4412985d51c5223ec65389e1051e1f1c71088e49cdb0a3c16a8e6c9def3bdc4a689050d123c064aa8b0b1972195c4134ef79dee3bf648386891e053bde77b8efb8baa0cd433287c113b61a244ae8ad90cae376277cc335051236a2538c28f05be29c277bc0cd1dee1a24388c647060e0c0c3884ef79dee3af4344893e9def144c75f80cd0d123bdc4f08f009def11a45808eeb8d861f1c7704ebf9252249c75f868912613ba61b38da88e432fec39083209d270c0c1868e3a9ce33afc4934e6f8d8608da736c2371c431c645374da985d602fc12dc25b046d360e16a89e69aeb11a46b6c8571a4f2dec3e94c8d8622191a640c8cd170e22da0e2c01b038903366c1868b019931e619789bc9097236c0948954819b3884066895b12ba241c6c185690cae255c6ec85c71096167463c484b9b060334483895b0cae255c4948569129a32042d08919076a0cd44254c81819a241c4ae895b0cae255c6ec85c70ad231e669788c49887127449b4c0988b63232066cd830d1203325e5cb391e09270e3ee8011019d03366c189c30b3a03346d680cd1b06270c2ce85690cae38b419a8e430d7a381c09485c71a5e22d251cc49d11f926161b08984938738846c18bcb0b4215a432b8d7b1386124c1e28c0912a624bc48f8b11147130267818ca70f82276c6c28ef912a9270e6d48f031af6270c6ec8253129e245c6218934979703343884bc3922e127449a47119b5a3c0c5e1871112a9270e4e189549787094c71a4b118bf625a2585c5fb12a929d6498874b927e1c7625088b28d7b37642f98962819b3884066431998f223fa066cd830e3a16742b48657063225a40668a748bcf12ac45843198632195c6c1871d0b3a15a406689a71bb2124c1e285e70b8e2ac43c38a950fae1e7456c8eea8bcf2c2c48440cd9b060c6438e859d0b360c0c5d28efb07da06fc51380eb174a0c0c1ef8d27019a0aba1dcc3b9159d0c666c1871d0b3636a432b8d830e3a16742cd856909620c6435e85e71226246c28d8bca8bcf37642f3890911722c442e38a950f3a3ba22f3cdd90e962f0c49c8e71152e179a5e1cc4316151d2e2e38b0a86330c644878e9311990c666ec874b0fee20d4438891111fa244c48d84690a36171c18d867919020d7c18c8aa90f062f0a3a5cdd91ada35d448087ff107a248c45f89390a36179c3ea87d30fae0c6c54a878f0f3e11bc23687ab183e214c604869707921d2c20445e78cee19e461e8e8b06f6179a6bacd75093a23fa6bace6d1887146c11887830f0e27bc3c787d71696310c2da4d6d8b8e39ba5f3c5fb1971042618780cb02f6042238ecd831ada194c6ba896912a624bc2fd871d0b42247c32b8d7b1ded1c766ba89530a2635b432989690bf624346c185691196195c24a8d7b092603441e28be70f061e243bc871d0a62066c77d8efd11f13bee1818efa9aeb194c7818d7512aa17ec32989550cae35ec65c41c3815a070a6bacd831e0635d42d08d849e130ed44904d6d9b0635b4497893d0d12254c6c18969093a247c2d088cb0cae35ec4b08ddd012d35b632b8d7b1c423c0c78489551ada32e2784c6571b0615a46ba85a104a6270e4988921076a270a6bac6570ad2094c6ba4f07893a245a6c2c5d504a624c46c289209a0b34143314f059a5e22f2781ce39121d3c061298e3686bb00441ae4d859b0a0b9a63cc8bd18f223aa158c19b016a0ac2252c49d09493bfe0c9803c9dfb074466d42278ef227bc1134efb974a224a77cc94f1bc2294277bcb4914713bd63e386649bcf379c47f4bcb9176246c48888fd11d211a45e5881e9de724fc30289389adb35b44aa4ef1925618144984eef866a2a1c5978668801f03040074cb381b202f46594d47851e0cd465383611a8d2ef65de893a9ddb09ec2ff8b609dd7241c48485f31dd32a1c45c4ee792ae23d458488c69d4f0b8447a49c7871e0e44127814d138d108e2118ea69c570a246194b0b961638aa772c6d902e932be00a8011195d214e28d88529dc7201c4408905030e23c20b0c16102ce)))) (q (q (q (ReplayFast.packedGroup 6 0x206449e88ed19522c242e188bf0b3a31d240cc65708d2215c3e989ef103223e46ea8ca6863324bc34f831897ff033427c8bff060628c46d24bff8d3e38da1e7c3cf17fe1a2c4ad4bff929a033427c895d09c2175465443cf94f21a2c06684f9079e24fc5bbcebd12690f3e1e7865715f90f3e5bb8469019a13e42708bff10ae1f543eb86c30f3e127414b829519e2205c42a8953123e2c4477b856b079e0f34503869311961d541408b271a8718d42eb846299e3215c3e989ef066a195c6c34bff819a13e44b48955066a36142b58a070cae390a5e1cded11f12dde34580cd09f22b5e738893094f3033427c84f709f613843f5886511ba23545fb88e5049a0d9c53c863b0a36147c34588e317c20cd464e8ca90cfa177426984d50fa61aac39186ff17fd29e606684f911ca235c2708a7911aa11a440c88cf093a234c5498ef294f3033427c88e511ba236c129868b11c520661478b768e43167c6864263837a1c44109820f04c607d234fc30d16bd18fe0e38aa887d30c146a141218c7e138427c8a790c76048448385130a3a147c345890d121e23fc43687f3106217ec33b87d50fa61c3c4f783451312018452d834b084e1b82090c68b0c7613e427b84fb09c212c43908121101622143a8895d12b609346ef8c9d195219ec26984d50fa627bc3918bfb1d0e0d5e3598707031d048625884e109f21c8431d8513024236940948bc30b3a2b5c42b87d313de1f54387833b158a329c2e1853f0336120415241218a2612c427084f90e420a641ab863b0c7213dc27d869f10ae04a43ea87d30b421c3c4f787230a1e1424285881902420cbc52c88b115260c4467841218676329c2e1853d0a7e0efc1f483bd033606ec0d983ff054a01b401c80b50242052240cc51f0a3a144c31d829912a637844408845100e206419d805f17f6134c370469f927e25a44aa859b1cda1284549869e81f703ec6504a798c7e13e42708a79125224dc4838d7512b929e631f84f909c229e44808d6f121e23fc3458e389d5317ec7544e399472243414c8e390bf6166c33b87d50d862c0409fcc99027d29e63458a789d5315d451a4a798c7e13e4270828909621c8453c8879127e1ffc41e893d193a0d9c19784d309aa215c3ea87d30e1e1b0c4f7872308de11b423d8bfb063e0a9435781810d2d35b652c88b294f311a41448ea906761afc39b87c10e161f4c24e8ca70b863c3c6b685d514b225544598a930b3629e447d4f0f90ae2482390c28910ea1fec498892f065e32741b38ca910ae109c3e989ef0e461c82776ca41107d1dae008801500261daa773c2eb11393aee2f9892a9d5324f46ba89688c7f03344ac863f1d52146c325895e9d5318fc066890b127624b423489590d0e259c5bd85fb1d3f1f4c56c463f819a256431f851b0cae257a370c6ab0d5e1a4437380bd05420a9417481ac8c7f03344858965065e0a2449d892d08d2223440984b10d7e18fc3e0870b0dc219944fc8061084e120415082a505d208ec34d86af0da61b9c75d85d5035939ce1b28d9a9c5b17640d489be9b530d146d4431b8b8e0c6a404cc231011335e2fa8cd683d303b40f440978b8a025a1fec28707f92d9e1c38b669b2b15dc6ca47f188d61fc2634c09518d103ee01a80fa98930a246244e218ad63bb2128c56b04a12d9e30c8b6680030a640004de98ae23aa26abc01b1aad358e28d8d62911f0a244474a6f850e29ba35ec5470d79368e1448de88e2707bc3894cb1862e39ca1d1c417196102361d1808c9903024404983968c1317f44c041d58c1207546b94bad814637ea4f6c9ed14b1033634580cc934f0d9c56c8bad1b3520ee4ae89a70aee2332338c2551075150633885410015301649188a314e223aa59fc4951d3e124a3f2c901027f128444f40d7967e248a066c0cd01ae124c34483c50c8e125416980d10fca0c0c18686571c6e37646028ad90faa1c645c38c8111f223cc2bb813e980b241c47388b906da07442bb8b1c8fcb035c066864705a61a246d18ba5060e195c6d68c050fca241c45c85771c591f9609487e4980b239448782891809368e06b849501a2033432386890cae2c041698e21062238dc6d68e071b46171c46887e111cd3886710890d12b6238c4b48ddd116223e463c8e1a9c432c046028da311a2239c48485c70fc1368e6ec8ad90fca32e43ea8e211ba9301649888e5121e22cc6cf8c04996715d42bb88ba98ef23e458488ca97cf06f47004711836e20521fec0bf05b20ff206bc0cd01ae24344ad87110d1225a45888ad90faa1c645f38a2b11f12f9e58489e111951c4606b895b127a24bc48680cd11c60a241978711193222c452c870b13b61a2470d89688e232434471832f051224bc234895b10aa23e4344836105aa32cc4b48e1b00021f543ec870f0d861a9457d8b210d1d035e06680d714561a24388890711fe24046b7890f11ce195c5f34ad38aee074416e8ad3153d2f9e1b685fb0cf21f4c4f780610f1e1f5454a883110da1fcc70a890909a6171c5a58c330a3616d41a3829305221acc35587070d2231dc1e685568e23033438880d70d12195c7888f131c522f4c6d18be69c533c4c7148dd915b232e43ea85c31baa0a3c63a8ee69c5323ec4b18e05051e3c2a06bc0cd0d12035c64c8f0f1c52227c25088fe9c531a2406680d719323c3c71488d51de7) (ReplayFast.packedGroup 6 0xc4445980bf12961a2c4b4834509963c527d4c8e511f60a1c45989310cb6243c1978a590e1626447d48a6e9f931a244874ccb868a0a04665838e99bf0d141b68a5b046e1f3438787190d4a0a7c66f8ca09f8f1c6411b414f82a2053c15e4fad850204bc7d646eb88c606ac37587589e1324c478489549f8b3e744964fc3994e34bc3e388c7118622ec26d81949f830b7c4574fbf837e14fa7dec27f047618ba7ddc59318e9049e0a681270b553ee63cd86369f6f116c3e74fb5851229627d9c7c90f3e1f1c26d8569150e23242c9859912a2065448e4fb1913e222c4684cb58bb632d27d7cc690f9d3eb60ba83949f570a040e685ab0729291e52382ba9f5303445094fa78ff621d447f88eb12da061a748c33511a12f2e5e5892e858703441614e719ce223aa404cc231d2220220cbc19703e135ce4b085731ae507d60c981f49f4b04741924541837a1504700473b8e761ba26a0c27f0b9618ba4d5c32f05120d8c10c89ab171526de21481e71f4635044db4fa383ce35427c0c0e31f0109f62e5827d0c5d3e8612a831e9f3f127c41e4f7f8b0a161c45d4c2d906630b44644f7d9efe3df448e4f9d923a0ed44a8456d925223ac493856d1b753dfe2be8f7e9f370cc43564f998b1e114a7cbcca711fd158e2cc85629a27079c6894f9590ca30ec4304f938baa232a7c8c9530eda232a7c7c9531446256a679cd9119e5347e2cf8d1e9f1b06dc2a249e393c6190a7c5c9610a2a254a7c4c3d7074d3e1e46f8b4b11c53e162e18c749f07308c4088ce69f030c04165442d8ae610b26c2c30b1a1911461c383e8885b161448c441388a2104c29e8d8508593dfe2c289169efb15fc4a84f7b8afa254a7bcca8711953dde4748c8b11753dd60f28d508ac707942b14f7385d2226260dc3451e29007e1a2801f050e0b5460d494f9afa253a7b8c58117c51ff615e87151a790f9630a87fc87830f9422941c193722e740e0806b07813dbe0f3830717ae2ca27b6c93d14e222c26d3c5f51b4d3dae45c8909121a32944684f6991fa162445c4f67861e1ef27b2cdf3071d3d8e38c8a6495772aec33b4f6186da23e222ac45508b2157a7afc9550afe24827aec6670baa35f27adc93112c625540ca892084d7099c13585609eb3136c29a829d0d853d564b48f5511f13d5e5e289549eab0db47984f5399c219e27a8cb9911993d3e2298a19135e15827a6c2710c3d3d2e2fa85c50a2a3a562d98e950cf100f601e803f0ac93d261f184929e8f236c14388f09e8b24c44908f43895622ca7a0c5650abe09bc30f4f3f8bea24aa79ec36d15352e9e1838b2888a715945d3855e88a3114c228855e9e73158422b85649dcf3ba47734a839e721f745414f3b8fa627bc4c44f39860e268a79bc7c71315033e0238311019d04861298918819b048427a865b01993cd678f88b08b6b146c2da4f338aee2a1a524c95b12d2232c47c896114922a5c6ca4f3192d2254c465809712c135966b2893c9e5f256c4b488f911c6232c5888b3d050e3cb60e88a9a9e273c4c4764d939b2624aa795c57718693bce77988d69e530744793c5fb15353c9633d8a410cc93c8e49785e7123d035e06b87e09e430ff4458431980362e72090c6410cb6048418c4a83860e2a0c50c82ca885b092429e842d00d92dde5bb893691170a1c4454f1f9156094c4544e119c221f0278ec0ff0a213c6e2ba8db69e33054c1c842498a86092429e4a499bb2292278bc8fb178623ca78ac28705aa330a789c8eb09422272788c31116bd253e6bd894e9ad323744728d6911c53bc677889289e1f203c42688890d713bee403884511021ae221bc4370bdd2a8647188f9050e238c47c88b105b30b645504e3f81ce0c2471f8b9698ef31dc4864ebd81da1f72754c8a3125e23541a289bc9d1b0db415e42638b3a0c341314e7194ca2352737c9cb143227ea659ccb3118a162448c49a38706268a6dbcdb70f5539b62e28b26967b0b5416e88b494cb0b54532467f8cfe394433f8b3d1ca9390e55d8e8283bf039c0ef4e3f94320b3254dca9b0cf135ae0de8d6a929f25344618953129e15dc71f4e3985261a5a6bacd7512b938a649389311256025c45e467f9bb219fa6f6c30d0b4234a256bcad7125133c62f98cf09b0b01a403385ee9aeb25a44b188fb119a367c35e8cf18aee36543c08a8697ff0da413d8394961323e4549891e94f3248454988fa90330f3474644fb860e2d7a07dc28705aa03ec1ab44f98d4a0e5227bc27b0c5d0f3e2d08c8c86af0a1c1b682d51cdd0c6606684f909f60c64480890711a223fc4878357093a23f477d84e1120217ec33b87d5093a23f42cd871911ce128444f830f0a1e03cc1e780470c7622e40e882dd19410f3e54a8d0d117215dc54f4357819a13e434589071e06243218cc0cd09f229e41e7868b0632256c32b8f12863303342708bff1032146c42b87d313de0c641818a3106ae33c424e8d7486af195c6b84319903203342708bff09f2215c3e9872313de18ec27b84fb19620c6458488790ffe24f400e89f9194e0cd40308bfb049a134c1ab831e961313e428d8639093a195c48d89610b3638a240ccbff019a138442b87d50fa62a544f78819060628c45848cf1093a24f419a8b4b1aeb195c49c4cf1923e0cd45a5865712352c264918ea91221206606684e117fe215c3ea87190632)) (q (ReplayFast.packedGroup 6 0xbc2e043199e7215945c18d970631005e00d80171dfe156429f42a385d2069c2b885130ef21c34555853319560a8c21283af0c7a3f6a627cc4f0cc52f0e2cc8d2296c715ac2fe8eaf0c59096e39887c719ce018412d4af38cf219bc3e984cb13de314c4a049c191b2239446788d711aa13942658cc6875b1a4c1d686ac9337184c5b1438b868a2bca0fec2810b0207f2044c08901160e2a0fcc56b1c5a17640fc429d999a11ac2bf83b503ee1494344868b12d23f4440b889110aa22c44ad85fb0a262f0c3ea84db152a1b0c29785331f1e060c2ec85d7078e0a74266809d133637da14ec3b50a4a0a744e08d68978719dc33c84e106da2e945e149c189b61d7c2998485033602d44414121923e048448b404b990a012a14ec4db0ebe1b0c4e0829d09093ece2fd82409c67234c70fc49d11ad0b6614382d88cd730f45028cd306420c7c0ac822f0cd626020b3c303144e021c0b381f315510e9632b83a50b812e8e28e8ba29a0f259470f8966844700440f582230c2a09ca5b4c1eb16d21582620c3e11ffd0c5624b8d070925070e280849502be14420b4c8b30bea22b2077ce9d1bde3fcc24b849309c205a47fd84f509fa13fc0e1801101de3fe47ee8c070ad217c430a8f4d1c660b4c18a8951125a259c4a388c912be17146208fb3121630943278964862b190c3d889db062a12b433b8930862b2bbc45941c39d3a40042cc8def1fe6125c0758019002e124c24b81691ff60c540e150019fe637bc7ffc99d09253ff64598f2511613fee2c88ff988aa114a7fbc5931a193fd66f78ff3092e124c0b48d370ace07943ef4ff39bde0f7474ece9d115e24b4255891c9fe3198c4b44fef8fea201a77ac61500213bb6265893282c3058450c4e6f8ac23ce430f4aff82d62bfa6f6c66309ca3bb260ecfe5183a329a689c4cb126132be49884cb12952fde3ef849a97e713944a4441f883e1f3a5a2c4c90d552c564a0858111812c164a985811195270e4d7849f0afa24d24d7c57d124d21fe480828f11d91f761808b968f4f17c42b281c715351e9628080108eeb11ac63d476b870e0e2468980108ecf167c6c247519f4600f40f38429135e059c16645058a0a140c008474d806600d43b9882c8e9319dc130867a8cd71c0434981191bf5143647d824111d9137647d8b6517a22c1476544998c4e0e5a042c3890021020e18182ae8103021404180810021112647a819511e10d765a2892684b732d435640cf945e183c224855480ff18ec145828d0d2e2c5435d86110aa100fe2f98f3280730bb411b401d83a219e454d87d50c7601fa00ac4991461004e1b682d5050e096a008c35d0026005400880390fba19ac3d384dd003a1274250876b0ece00fc08389c302da39bc6f68f670f4a03343448bf3050221fc3ba82dd09ca0db451e8b8d072900fe0098011002a0d743d384dd003a12743b584a10ece033c1698309061e0c443d28bf717e60a1c140803f0b3616543a68751034e074428981fd08fa1bda01fc35d0026005400887a709ba0074250876706121e941878bf7050e0c445f982d3007200fc24e876b078633fc066875110fe074428586890ee9142e2728a9c89bb005400880130a191266322850b07fd0d760098011002a143465784dc819f3bd43a880cf0ae61372067cef50ea215a40098015002200fc01c87dd0ad615d42bb835d0ed61d241ff8d2504c61e9c06787670942007428584989deb00443358013002a00fc2b4856488e711cc290873683eb07d41094147828e137a75ec3dd0786006c2af8565130e09bc3ef444f889e0ffa3fcc7f9121a0a3c47c4d07892205a4229499d88aa114c0b4849683930ba414081a706da28f41438a9d0faa285c0e484db0e1e1b0c1a08343149e0a8c28b899c95470f745518c11089e3d02680cd0716d533fe5c08a819502159201ec42907c2079c2c98f391f46340401e8b2319fe3af2303c4050c0e16ca4f9c9f30c852ec643e86531129001600280a30fe20ce4222840a92fb198c4be8bb098cf319c77a4b958baa2e527e9c7c113b6211a7cdc219063d37ae1998f9a9963196c4a540a7814e1b2a5e9cbd30ca62cd25b2cb6511f12cd659a8fd312452f465e88cb11bd53fb64a089490b9a25127f5c4cb14893fa6265884e9fcf0db44774b359fa62cd219fc33f12793f966588b6e8cd30cd43344a6b9d961f5438c8a6a94c70a1c5314fe3868a32fa7f0ca3d06da3d8c3ea4bbf91ca23ec03d896894c70cbc5df8a6285cf24c417384a912cd02762eb809c85cf0fac26d868b1ebe25a449884ab11660fac784895505ce17544ae8bb11f5223327efc1bf00d93f760f389ce97b3069c2c085d518cd0e66387875f05d624c44458a59017e23ec31e8289054e243c0cd865b1296349446681a712aa166c345896909962f64242423387320f420fcc9bf0c5e1aa411981f91bed3f6e3868737071a0a9c146869106861aaa7ecc5230e6d096e1a2825a97ab0f145ea4fd78b2e3dba596ca87157e2b6219fc8ed1a8e240213bc38f072209dc19f47a180da1e845964fd592b2267c4af4fd388d611a44994fd196ee24fa7e7cb2903ce2f5a7e6c5910a790296052813313313f2e235894a9f530c446664f1587fa333406643fd860e3c5432d8bd1061a239447d8931062222cc487832f07fa3ea449f4f15861a2394498830711f6) (ReplayFast.packedGroup 6 0x5ee341817b03d21a2474e43df91760bd464a41e987be1d2c0f482ca8e970e2450c43df82f60fb41ef45e99146229c66788b08bcb365c46041f59c2a0cd448184cb11fd05ee3ee80e7112e0e1c6a6849481e712b447f40d792d22c447b0867880bb195c3bf85e90bca170c02e86e515821a2406b88e3129224bc49e896909ca127448f84fb11f23f846b380d102f62d0206bc59d01ae0c4464c817b138203cc0238da5198a17ec4c487c113b619e41b6850d1fcd03ce0798087050607d469440d789f6270406b874b198a17ec4c487c113b619e41b68f1281af24c406b88ea937b26f433c4baf89ca23ba5a6c9db1f652b06372859d0d1213ec2f2864707fa323402e865917a22b044868e1b11c623e463c88b09583017437284fb0b3a323432c8b010d12191c1fe82d30cae170c5608025169a2f4470b8f250cca13843e387cd13de125438787190d4a279c0688d611ce21d347588f009583170c32b805d0dca167434484fb0c8e0ff45a68c8d0cb22c045604b4da02a2eba598c8d90252240a372c5e50d1201743728b2d8cb236b2372c6e50cae01742e18b2d11b223745f088b511aa30943e4879f1e652cb63728c770cae17942e18b2d1526166c5a68b311f7e250c46290191156309405f82ef0f8e1d7c38784850752150c0cd838a9663166c54986570efe04942f285c30252310c51882d3166215dc460901b1132132c3e380bf068a1d7c38782a717221212598c5fb152626241a28c350f8e1f045998b3110c21f9c41288c111321d7c4ed84cb017e12145b88679083a0dc41a94c4388d619644814b4d8dca170c49488bd0bf63caa596c6e50b8632cc5968929192222f2596ccb3009a1b9463b877f0b862cb45a681291922196445c4b4d923222ac0bd8ab318852cb62e186e5196612ac48c8c9111751b9663b85e50cae1a2402e877f024a170c4728e910dca24c44a58969099623944b486630f9a1a943e4879f12ba23342bb889510b22cb41a28c3505d20a0466584410bfe2d346a583969d23195c4a585e50b86337e54988b312d224c42658663068a33461cc87c6985f23047948942975f23645f08feb11a90df61be86631a0a33443e4846100561e7c60b86ac85af32cc5d78f2f185e23944a588cd11f624c416b8e90985f3cbc66f88ef119e22dc4758c2f1d21337e59e900d17c217ec1438849110a202c462901919bd403659e8a452032403400e4baf975e3d867b08968975f40545d790131ca1405680a88cea02717ec1b68f2b116d2ebe42c881b112a2574472894b119a23ec3728931099615dc1438c1b06d630d41b48c7b017a17f45d74c778bca017434485c30cae196471b8a991c2e2f446e2866518ee27643e085fb2025408647988c51916241a02ec68900b93dde7bb88fca03f06dc0cc405d8cb2017280ec4e506da23b280dc8cb117a30944604cc592b623cc49489d908b2331a596c5770f9d01762f286570b861a7c596805d0c8d2cb6169830317a238dc54c8c772032331426588c10aee2cb2662ce6b19892cb646089030bf62cb280cc9d9125131de3318a450f9a1a942fd890711e6221c4624a9992b631dc54c8e1aa02f15dc4604f27838e159a6f3c5770aea2324390891c9ab3127c43a4cc591fe24c46f388eb12520a3c79341dd83660772309ccc5113511fe008861308fd34ee69d8d589f8f3f1c3f44e7f8612039c3ee8a27149a39fa514ca29053d2d6e11b834516b534e600d83e119fd2c8e2ca83dd0f4e286a411c309174a25ec69c8823164534e64bd83e3174a05ac71f4d2b9e9e3ce422a82c71a552c8e69c849116453d7e0b58f4e9ccf165418a4bef97de14da536c96312aa25a47af8e6714d93ba6774889d05d6233a80ac36d11c90c5618a8a1aa027276c7654ee7894224fa560c989068a3b9c5605011874210ca78ac6531e29403e1f0855e9e7b17ec79e401d8a8e22d44728be106da0072806c287056e151c617836d1e5e2a6c1a28e6b03a219bc26588c09e6f25a449082e71e6e2552805c36d0f821f344ed86a5147a281433c8395025e13ac30185aa92fb16241da897ca0131a244ae5007850e40161748cde97b30ba44c5834517b21f1a4bec5d512f9400e2ce8d549c37386c4ad4e918996332a711ce91116a388c46d50018956048279acf3511652d3605f8cb314b61f1c3af870f090a0e2c25583a90336246449088bb0bf604845a68c349fbf235425588d2991f17741a38c8e9fb70d1452c8289095623f27b9cfcb1ee6226a7e5c2eb05ea22d2662c129113d265e289899684c70d14662404b8b3a3234131830d009531f62028c7c9f7f250c23589289f63250423589269e0b230423588bc9bcf379c4984eff913a12ac4744eaf86ce240a059c0b3010135864738fb111fd2666487828911c91b967e5893088b324dc2728942864f1b944a043158b2a0f744c3845906290c961928323064e0cc41998295052e2662192c36506c61aec4c08deb064a0a546b04743888a0874383874300f213ac1d14c3998721e726fbc9ef0e4e199c25f832d02160caa6cbc4cb1179348e09488b89957246c7078cd295032a042af4c538b223d02618c43b18611316058841309b213125c1c01b1e0917b60658301055d03260648080885f17b47df43f587ea10ba37dc30f182515667ef82ac884b162417a8281066a0d9c37d8a02805f))) (q (q (ReplayFast.packedGroup 6 0x314433187c10e121a9c49681b3128e24ec238856903ba204c428888d0a8e031c0fb80dd024a23dc290852301be138c273813d11c23614077413d8a461484353833b045e04640e640df88e2204c428888d094212fc25e88af022e04642028d851cbe0732063c09f12ce19244b2865112be194c628892d128e24ec0ee88c9018e238419d84a10512171c33187cd0d4a1f0438487c70e1e11c44098851111a0ba41408ac1135629ec5dc839706ca31f43f884bd09c6049a063c8c901de06cc04f89670c9219442b484130b12247416c896512be171c3298c510cc61f3435281dd062e221c47b83010e22205406380df037e0abc09e80b285b30ef47c440c7818e03ba117c7090d4e368c2d884c0839b0a3c34b86930d760dcc7cd41b3813e259c32489650ca2257c2e386530ad207744a8896b106630b42b58515024b251c49d847118a2037464488f681bb2abc7e78565060a3fca04fc56903ba24b404f89511efa25ac61680dd1276049447b8a1f1f9e17c418282ff115e238456c832f051227b2092c469051e0ddc09289470cae19344af89650bea145418d8678824b2dd43b885150a4e1f4c4af89ef0c9630944b240dd87ba286c7ee89cf0be223dc0e3898d0faa1c645568cda813f24b4339856903ba027c46485770b12256448e80dd0366192c326842f12be251c3d085f508d6049411788f7051e0ddc4c687d50fa61c643618bc10e461c9c291861f039a24ec1ee8a810aca1c440e38ce2839b17d44c687d90d4a1f4c39387d50e32204c428888d09ca322c16e8b070662073463e8ba0845f247421787a106aa17b407741e187ba3ffa0d9c5690ce6027c464857712b2162448e80dd03ba25940f08657128e314411788f7036624ec165c4e5193908be4b28673062e341c2f88623180637b449d41e192ca07744af85f512ed06ce1ee8565143609bc53e847f0b7a03b457f853f0a7a126c16582ab077a059405940dd9b62077204fc92d0ce615a40ee8317013e25642fd8575123a0374325865712ca314468340dd92b217ec0ee895f0a3603743908c7505fe170c47b8ad919720a3c3ea89650d861934235894681bb25644af851b0bf6077418b881310a22234470828901ba25946a285c706761f1c3e487c113621b0c3c989db04362f6c42986df1d0211145fc40dd851219344a3846b0d861f5456c409f83ee149449686730ad2077418b881310a2151c04f85650abe10a40e381e50be223dc4c6828f06ee1f543e98a9b0e3227bc1698cdb1a1a034406e895f1cca35145e0849b0c9a24ec4a38b7501b2148c348878b093a163206ec64b0cae25946288dd0813f24b42b481dd062e027c325865707ca0df44b2894718a2037447b8377036634344708dd106761f1c3e0870f13b6222c3b8883f115e24ec27089e91a5906ce18b856906fa037447b864b12ca195c62889470ce6214444682d3036622bc6c28dd11a0e18a480541b386fa03d47fa40dd9f9e0c147fa409f8a8e07dc292892d0ad20774409885112be17d406e83eb07ba163449d878b08d2027c47b8fcf060a35e204fc6ed07ae0f6c0fb828f06ee26343ea871917821b0c29186910b7e027c1698d1f036607841fb820e81bb257c2fa854703ee24b4339856903ba0c5c40988510c0e372424383e1045e26e404f88f7033606f41478377131a23843ea87d30e1e1c645e089ef0e461c9c16c8d450c9a251c2358b7b0a461a4c36486ef0c3e037466d81c703b20934737461f89d6045c61b45bf8a8e19cc5238a9b0c3e09340ec422f923a1624464857512b23df42b48a1f045e00f422b8f4c86fb06cc0f0853f0b7e0662117c9590ad2162455785648443214c259866283bb242c32d89470cb2257c32a89670c9e25946288acf0f921f043c989db197624ec1178221150a334c270835f1c96193c4b2865912be171c32a89670bea0df448e898712b2125424985b50aee03b41ec83d5042a232400881dd01d50df62ba858912b200f44644221921619644af865b0caa259c327896518a22b3c3e089db150a242c32a89670cb61384327896518a219644af8acf0bea171c6828743123a1f044ed8cd307e2193c4b2865b18a219644af8acf0f8e2a5432a8967125a251c235875f0bea171c682891d07de1eac4ac87c113b632ec49d881310a222342428e9d0926125407389e907c60f8447b8011007608846ab81eb203e232447080c106f91d0e485865912be196c4a3865512ce193c4b28c51159e1f044ed8cbb12761f1c54a874309c2261c2498e7d12b11d0e485865912be196c32a89670c9e25946288b46845f242c32c895f0cb6251c32a89670c9e25946288acf0f82276c65d893b0e121f243c9879f0f8e136c49685c70bea204c428888d12a232f40ca8515136624742018407188614c4297862f030208bc4dd824f0e0e1d0c359869902220ce2621c6550c9e36e41ee86590ad23d0422a898684ef0b747d541f985ea09da02cc05903f12f2e16a8fc694d70adc53547fd850e1ff2341ccb30d052d8e2898b62814b008c052494f8cbe253a5a0c5731bcd2b061748cca94c70b545314a03856e3f9248cc577193d1d2e00d90028c0f006c6aa438b85d60e2a091c51b0c0d047e2b58e2c8103047c04040eb81d60202063c0c70101027e04f8080803300640914683918a22ac501891883d324a447f8ebb1795) (ReplayFast.packedGroup 6 0x234a23ec50115f111161b88f18886b13445aa4413869219e433787d902621cd21fbc2c70acd0f9627e87a4877b0a447ec43bb892e124c0728ff88763174c2e68efa875b23ac61288ee875724ac6128944873f28bc3078ad086fb2f5c164437385b60a1c1bf403986da00e219ec4eb06e219ea13ac2f9113d03ce44f801f01e6242a10bc345199d04fe00f82e11215007e345890d027e0cf461486630f8e1c3c13a801f11ce085c1b9889f0b2a23fc6928a2b11a231bc1c5437386121ef219ec68b121a085c00f88e71526227c13a859511fe04fc5188a2b05a6234470b8e19017e1f1c661875f0e1e18f4192c48506372e441c54277860e1d4210bc8ff11fa0cf400f88e711fe09d44118dc6803f085c15b868917a2243c13a801f0b2e22e414082dd11fe165447e858f120a0ed42b4813f10da20c476e8be318521f1c3e487c10f9a18ec66387190f3e276c352837f159a328409784ab04ed007e13a831b062a007c192431b91fe1f9400fc37d042e0a1c14c82b711fe04fc13a85470fe621b44188373120a30a470b82d513162f6400f8a290f8e1f244f780bd001e068438c879f073e35bc7ac852917ba1a245a986ef03b20c6a1cfc2d5050e0adc344890f17a2279a1b9cf11117204fc3f9886d1062401c7e442af86d605c41ca413f91fe09d409f82af1ece1a2c44f890d0996240c16c84a112010abe47e8275027e0abc48286fb067b12ac44f42af91fa0ed413a813f101a22e4344868b121e243456d84cb1212195c481413f84ea04fc2c789050b2e22e44688bd9042d04fe46882750fe621b4418813f055e2404344868b1882243c48684cb1206284c068833d11ce2f4416a8f63046d0cf613a80eb01da07b47b785611ed217c469b8f6a855f28e409fc2750d162434265890305b2240409f82ae85bf13b44ff42d987ba13d424942af8996240c329890f11a209d43f9886d1062239c5e88b0105aa2f2c5ad8da9038e066c44f85610be219e467088b9062225ca13ac8ff019a240c1b98275113e0abc19e859b120e1a2448785fb05b228ac4738bd11d960b7c3ea8719152a0e7c4f088b8873f15dc4d0863b153d0b66157833d0d12243c48385fb04ea227c47f87f310da234405f82eb14621a2c16c890d060e385c52d88b9157619bc66187c70f9a15dc1408c3506de18ec54a86a518da323c2ed89d50a9d09d613a88b9067a0abc54988e70b36241c344890f047e0df651d88d0867b033448188ff067a0dce2658216867b033448188ff06e60df419e832d199e085a19ec33d06e60c0c47e88ff055e29dc6b581b7144e12ac44f80e71b8d0df67e487c113b61f1c37c833d060623f40668903055e241c2fd8fb30cf224041af89fb0fba13ec649889f11720dde0cd8aa486e70cf447f80cd1206241c468868b121a385c52d87c70f821f3438789db0d4a3f6c44f827511720134344828105d2243c1cb8fb302da2acc480433d864a09d445c828111ce0b7448381d111fa15ec07a80cd120623fc3f9886d10621a24345890f17a224342fd8f3d2016323c58e82930522018465a86ab078e1a4216cc89f120e2344345868905b2385c4864325913e23f425588fe847f17ec11f431b921e239c3f9886d10622f445e542d991ce243c5e885fb13790abe48386891e06085a13ac907042e1a247888f02847f0ba4143836d1e5908be638898882270684089838c845715fc2ec81a5178d086e44b8ba503c61f7a10cca070092165475e42178d1624320eec50101ca283a0e6c5d9068206a4632898e83230dc458f413d8c063a82092c4e10922372c33b41138c7218f423e40df8de6076206ecbdd0a6214bc0d083ac818f15f4478409f818e027c4b3864912ca19444af85c70ca6251c0ee881310a222344968c5108d6198c3e487c10f261c2406e874701be25642f985b481bf257c496846b0e1212f42028403080e12fc08c8117111a214440987470f2625942e3856901be1a5c5be86bb04560cf413a85f9047e26d40cd89510a8614fc21a85ee81bf22344288813125a11ac38487470ad20a542918b790be2157c2b08a1b201e29540e389b90336064206ec09f12ce19244b2865112be171c3298c510cc61f0438486a70f921e4c49680c7128e07744098851111a037406f81130a46086c2dc84b90279044e270879312ce194c4a3846b0c922594328895f0b8e15a44098851111a04943f88119022606cc10b8219039a112c21f85b303c2148448e83b116f907364c086930d5a124c29083ab078a0e7a0d9c5b70b7217e42fb86dc824b121c4b3865112be194c4a3881310a222342038403080a12e40928324827b101c20184050649049620282190d621dbc27940df81ba027c4b3864912ca194449680c70ad2077418b815902ba35240f0891d1efa162425588c91b0a22ba06ec09f12ce19244b2865112be171c3298c510cc61f243c987c70e321d7c496894703ba0c5c4098851111a25644b585f30aea15ac2bb812310a616d446484b9042e086c10c80dd02ba056c6a48b4105a60bfc43388f681bb100c203846b130231f439e869301760eec24240c7813e259c32489650ca2257c2e38653128e07744098851111a24ec2388c510cc61f1c3e487c10f26031c4ac85f30a36048c42985b50d862de4203821b04320a5c2738982818f027c4b3864912ca19444af85c70ca6)) (q (ReplayFast.packedGroup 6 0x23144798335042a37fa121ca991d961f543e987d9152a27bc35284310aaa39ac19a823f8cde333c2f2888711dd08be04d868b014e3c4437d8109019a013410d801f0d1205845e88e37153228ec2b481df00ba08bc18782ac845f0cb41ad81bf1766090c21585c10be219bc2f290190f5a17320b0c30f01ce27ec44b808902c1086e37d8f11147615a4345830f0d12086c0738a3e8437033432c8a4903bf35d46ec80ff0bca406414081df099635c44758e6b12560db457685c709663a520efc8ef128a382c3c0881e81ff03fc45b88f311ea37545f5803e81ff0db46ec8e81148a1f542e38719152a255c56988c6814f026c51d85690d161a24053865b01fe165c41186591eaa077c4988f091fd2252a0efc0ff1046026c51d85970d12029c07a81df043623ac1b686591c51086e32d821b0bca132c7f38097044719644a2421b8baa196c33187c709b6086c47486590891086e33187c113b60db46698659118e2514444884d05020b7480541df8cb603d444088451be6230c478892712820b74265900b0436198a07fc0a70cb6026c51d85690d160c3c07a86890b4a2b5c0818f17038604841b680ff03be25344a08b0b0996291410dc659104d077e1b6865b04a6175480c8a450cb237620e1c96912aa2574784894b0a2603ee2658be2814f026c51d85690d160c3c344801f014e16940668ad702063c5c14780fb12d22554490895d129617544cb40fb803e1a24053809b0d160c3c51d85a502063c5c1478ad7019a15a407a812106ce03fc19a80fb15e617ec4a68849101622144a1843120320ed42ea85190a2e1f047218bef13b61a9c335410383be086a07fc68b090e254c14e894881f70d9c19a8af30bf6253480c8cc0814f007c04d868b14761a242cb8823014e25a44aa88fb10de2332053c09b14760c3c344882317a2165c026868b003e15a407a8487014e03ec47888e9116e2d94434882d11f223ac1408ee10baa0ed45b087c70f821f34300860309b61a9c352852f072618ec093832081f70b7446188bb0fce218441288cb117a3e4c7708d47076a32a465c87c702b2180430184db130213c468e852e814f208c2cb801f0d161a240538df312a623c45b580fb0e61029e0538281119622dc77087c701f71c6407d40a797a203d424380a7066a2d941998855112203ec38c87310faa0e545028c3d02a616aa07dcb8701a228fa053c38f0e621cbc396871913de1c8c4ed8ee110aa224447c828f170e2c941bf80a71319026e345809a814f2814053409b8136007434481030b2e35a479b801d0d12026c08185971ad203fc1118f17050e0b541b689e7003a026c08185970d1203fc1118f1706da35a416a80fb092a034453287190faa334c32c8e7881f71a2478b82d50e1a0a1c4e889ef06da138474187d50fb22a7438c81c30d4a00d44c58eb101f62532111c47d174a13f454140fb94b603ec009847b15ad070e54a871912a6256c3d483c5092e25ec0688f171ec2299207fc01d0d12026c08185971ad2007c07f896912a6205c448891f12b6386c77b87d50fa60f141e483c70e322a54391897b1442261478b40ff803a1a2404d81030b2e35a470b80ff1e2e11f45d284fd1c7d03fe00f82b717a2070c16a80ff0baa253458580cd15e6249a0e1c95512423b8417387c68207026c00e85a510461a24081801f17a236b40e1895511ca2e5446641c38252149a081c689013600742d288230ad2070c111822f167a0db432c8d7b01fe040c46d422f91e222dc46785d5045d088e344801d0136169441181c312aa23940dacbd91199040e0da88b481370074344868b0c8e323464c809b0206070e7b081438cb23cc2081c68901ea007434586471932323404d80af0206294c16981c3028613ca0e1c8e5119a0d140d3865914d9050e0a188b5202a19640dac09711bd050e05780ff850e03fa081c2d312aa091c46d89531e8e03fe1b68c19131102be32c8d7a81370b4c00f8b0117a236b470b809b194e1754425409b8f8e1f344f7870f0d4a1efc4f38f50803b183c3238f11193200746208fff07c60a1407f868b009a1a240e089b90f5e06d40c9809b15ca08fc0e18f4f04461974124850f0922040c43580af02860caa124cf1d092908fe4dc81b50a1210cc24a89e90a7a16fc111843681ff13d450980ff0a2213642198248803b191c169868b0d1232cc00e80cd047e0b5a307cf11009a1a2c3228a3f01ce1826344858f019a0b5c303823f8cb229246ba8cf91baa171c463823f12ad181e00f8e371c5e36b200ec01f1c6e04a446e801d119d17be2e389188ba717fc30445cd91de132c47545bf84e2375a218c94319da24a2142c431050916de17a8b988b67171c01f43c192b6197c4ab9019159d07ae18c85b30116021c0f583c11f320e845ce45b3971e0c622d8c8a7017e24921e9c3d3091d163632d88d5184a2362293c8db0baa149c653456b91b20b6467e45278f8e282c46d88b50b02149c6d788e08a4f1f3435288b50a4e221c46745278f9a1a9418b86731ad222d44118e171ee62c620c6c01f0ce636b471a85d5194e007c71a812911ae22d42c0886510521f043e689db0d4e1a9461e8e171c460d9c14081910c020e3c1c986b713023f2c0938cd70dae1c04190832302ea015c0c64501957e0902279c0f506220c3c45b822f0f8912e648b88bb045e) (q (ReplayFast.packedGroup 6 0xd1477e88de82030f745518f4102021154525401d8d1612cc47284330f921e7c3e38a9512c601044b485c7003a24fc1cc82e70462257426f83fd1825137e26f88cc8733248400e893f096623944b484330f9a1a943e387190e1e258c1a2839911661424466810905020ba453c8a93072e2efc1438cd5025a138c772450988661f1c25988e512d20d14279c399079e22ca26fc589150d00764b189690b8e12cc47284330f8e136c26f894b003a2484279850912aa3c4466f821b1ae9142636083cf119913ce4b488e511660d141cc401d926223941f582e7003a3d0a26fc93111ca1c3c066865b05b2007c4cc892106760b9c00e8d6c896710cc3e4879f12c6010425988cd09be39b44aa44df8082258c21987c90f3e12cc46684df12421a2c2c489690b8e2a1a26fc59b0966233421987c7152a258c26f895d1b2a28ac47d44df926212cc77e80491166166c5518ee689b3399c77344b38d3e0c3421987c709b6258c4aa8c85124206544984433926212cc4b185c70cbe10ca020c0990d12258c260865f0b8e24c4020843389be3fc2020c689013210cc15789630bf217dc26084d909e62394020880d119901063e686a50d12026449882af0be2044421989630bf217dc26084d909e6239449f82dd110e007c32d894b099615840e3804112aa1bec38e404185021f243cf87c70df2171c344849d0a2a16047b889210c6e2a2c1d4845b00821002279c689127e171c44a88591c9e0d1414382d50f8e32fc38c8cd51302138e40d885917a624c434a86c289b31a2404c88fb0982258c15784330222136451588e489bf38142658cb089b31a2447d865f1c9e0d143e384d907d62f0c0848a79073222ca26cc6891b49130604c868909671a2c4b4440f8ed634c2177c54303262e72157c1110c8e1a2408884330be2286c04c8f450d160c3c18885f10866304404c868911ca00740844169910e2044334411b8d6231f4369811b0981026679f80990bea1a2c4b08dd90ce605a446382af05de304c5ec8f5685df17d4345896102d2026415782991c0e196c20784cb118e0c2472a8ac0855f19cc0888a3b17bd05a604c81111919035607489ea813317d46ec82ef01322034463409982220bbc51585f50ce605a417a8f3f0d162584444880f109a180430188f51caa10c438c82af0e5e1cb44f789db00c232d472c809909223c3a04cc4eb01aa25145c38098855f37642fa82ef11ea180c300868b12c219cc0b48f3f1caa0bd414085f1055e221c6368ce7003e3c3c32d85db09a6103c66384ab09ca246c49c8c03043110c617a82810e62096c157898085df3cfc2fa867302d21a2c4b086010c062f7c17784cb128a196c00f8eb5051202fc1758a59111e1c34397843085df3cfc339816917be02fc2fa868b12c22224407884d1bb204442f884b303ee0bbc734834500262f643e38cc311ea2f143af863d15ca12140f68b9e89673cfc33981690bea1a2c4b08dd9118e02fc444880f109a004c7eb88f481f31f3437c87190d4a2a2c16080f9072912461a38c2088930dc40b88d3c8863189c2ed85dd093231b40b88f0e881f17d44a243ab923612ac45641118d160444329840f0bea0444329843112c63cfc1d588ad0136369a1d5c4ab12350446219858f0b2e10c42b486890222394c219858f0d123d5c2b484310b2e04446bd85f5119a252c1d58689089224821d5c6891a262b7a088c6891eae35ec4b088c7128a258c300860307561a244b1891b0f8e1f243e084db0f3e276c38487cf08c212442978537034a0444268833d1e1d044628b86391112203c426833d1e1e1a744c0874f17ba102c08884c089230fc448d44498a2a1f1c3e484db0f3e14bc1f887ce886f1af44ae44338866376480444338d121af2218c5951bb210c43448962886316546ec85f3201110ae4ad85f312c1103e35e895d0b1e3d5c2ca840f124225a44b18931032a132c4d2894b0f92196c702440f8d7a25742c785950ad23c2442743c79622256a1d3c58f1a710dfe1d7853286b717d455a43338b32295a16bc33d0d6e182c392429d98fa130425e811b09d21b3a142c575159e2b0c5584249818a000c5d6424789c6139c35d42439f662a5c510422f8c0213a4577421b87ba261c2c8899c836b2f340728ffb0925026632d801e80d70c4c035889b0f7a3f7a035c31300d6026451888d28133226c25588d480d7237446788b511b6026465b4067868a019c0da8b4a80cf151c1a28299125625144638889109a01ac66782e917b22b0414085770f8e1f243e087cd13e6253c37c879f13b61a944af8a8f02da054410d86bd1c823ccc31a813d157613945b88ddb0bb6116c27089390d6e1d4c288846307d6019a10dc92b00d6231c17483450aee27cc344895e836b1f1c5058d110f921e4c3e085c70a3617bc42987e710c220944608f051192101420381b50d1223320dac9db027a1afc19e828d0516260a035c5e5099617bc4a240678d16026c03383130c12191a033c5090926131c345809b00ce10dc80885450a7a066c322858f0d060ee44568aa5118d019e345806b00ce196c26f416184a62f64462410992d206d44aa40a7997a258204dc09b147615a4345830f0d12029c78886fb02120134066821b003e05845e88e371532077c02e8a3f045e06dc0df853b007601b420783a7078a090c2f885fb0b82) (ReplayFast.packedGroup 6 0x744ad8e3b06062cfc08d801f1cfe1f0c554835f0285046e4a98b491ded04367e8832708b21394129894881e3094c2ea89d90cc5021e62787c10e12019e25f85d50cc61f044ed87c70ebe19dc33d87490c02055c4c08739007e105c1d7840a807f3dc424280a317b900be58082e2802b1a2c2cd801d0202012400b8f73005e058c01f83150dca2cb429f86590f5e005400f8e17074a17c41e0403f8d1600bc00b81011ee601242cd83eb003a026404380cd007e019c40b88551122232c4a4892f116225844ad828108d602fc2bb810d02362a540788e7b1ac6133426483c50d560ffc16b845b15b9046e46585770502224442a879d0faa087c7bc40f18ebe2a542428bd51cf5019e7b9811b028203c403389288283019c4a1411b80ce255a078c4cb159e1f3435287c10e12276c3e4879f0f8e1c3c2e3846b068a019c64088c51156202c42482811582303c1c580b7089231b4319836f0346285408d403f91c622d446a88d919f2237c46e8c25165e00fa017c101002e3dcc345859b003a03c404c81410cb6359c01788d511ae236467c88df197603265208c24805f03241a28145125624942e3802f197505160a287c113b6128412088a6828b0d147278ccf1289032659a8923126622941a28ccf0f8e1c3c18d80c88283007404c832281e3195c00b868b003a196400f8dad1b8a36ac09488d909960b2a064c75f017e12847768484805f1f4c4f786651db217a200bc10100921a2c2cd801d145620bc00b8099005e033432d8087003e2f4456c87d50fa61f6438c89ef0d4a03247b688f881930cd45a5838f0502231a017c01d002e166c3458a2b02020124017808701920e642598a488193292445e89290aee077a043c59b154500be34581011ace166c515801d002e02641f5802f011a020433c87d30fae27bc3cf8087118224cc401894509da171c1408c690c65021e27284cb159e24e2040d01d1fcd00be00b801d0d1604042cd8a2b1cba1f4c4f7802f00da179426387d90d4a1f5c3cf8049013220bc14085c716963ccc1d68633065a07d480c836d08b60e541ff816d07b614442838f5f02ca021c19581971cdd01b64a284cb125500be5678d92802f166c3458a2b005e0404417801d0cb201b40db853f16d21dfc23f814502ee005c2cd81b70a7e195c2e185430036007c1fa85110b7a13845728ac9038e1f543e9871913de1fe450183ac80db166c3458a2b0cb22f4400f81010092058c0178a31105e007432b8cff07ae0f741ed814101920acc07881bf021601b404080110c2a09ac57283a5038e170c19f8147129223e4147850a828f20bc60e8baf1951032615580c90efe14fa078c04902c60acc0df806d016603c40af8087029207c42638cf70be23b2c3e989ef13f2359a0a0c01d065a0aa40a385430a7e0fd42e1877f028214442708f251db23ff20b1c465077e1002046cb59124500be32c81010d161b942cd853f0a7a06fc0db802f077e01240b1808d0b820e9422683fe811b115c227402f819a00740468659003e00bc0b185c10be209bc1388aa9105e2a645e88ecb0faa1f4c3ec83351c3a1c644f786a5203208fc76b4163803e033400e821502c60894554882f15320cd413e88c50bca17ec70e427d850227d474784dc802b0054249402f8c4200ba080cefd04fa1ef41698a930d16040400e834115ca071c32c801f1b5a04a419a88b5119e0a043db8715160d0d0613e868b02021ef416985f10cb20074191c01f1b5a0cd41e0401799fe15945c085bd002d09f6345810115261964303421f8c6a2dc409e82d708423112086c27d0682068c3ce870f054d04262bb87d50fae2a543cf8d6304fa1ae200ec01d1b4a007404d8f45003b04244ae84330d16216440d8895119a0fac4aa8969003a16a432c82810baa15c4289801f066a329c6978e210f8e1f243e085fd09b61e7c3538a0108f214bc31b819f083a118c3a987550dfe1adc356821f06ca0434191443382121a2c4b4801d019a24c44a584cb0866196471b44338b3628ac54988e511660d146688a5a821310cc345810911ca3d9c10c8a7488672334140801d0b2a1a2c4b48c1305a610cc4728a2b11f613642e18d010cb2007a26cc9311dfa22cc2ca853f036e33fc1ee8ee6886710cc54988b309b224c2219c5950d1625a41a28c1305a6233414088fb08660a1c00f8bd11a02318450b44338cb200721e0c36715b204a43ec88b50d4a2e6214ec4cb09ca2aea126c5010c69040614e824d08660a74126801d00822a4c0808dd509c623ba080c01d053a09340208a930b363a4c2598f67182604041e085c709be138e32d8cb9003d137e2e382e7138112ce06681df202e250a219c949019a196c7b383cf1b590a76497829d00390f0647a8e5511be3d4c46342e786da393c5208678853b010454988eb1256171c1b68cb90cf2007c3e989ef13123bf42c6424d803a0b9c77e824d0b8e132c56787c113b632ec14e8a93079e03fa14ec01d008212c4549859b18260f3c08089c10a1a22fc43c87ff107a401a126cefd003a0b9c235804109622a4c2cd83eb1612205c42a889111c60a1c7b082d50cf22a6c3ea87d30fb2071c387871917821b0c4f7872718661a945908bb914ca148c1e08b231cde24f41e7824d19aa03640948691168a0a721ccca49099603fa173c041152625842658e550cde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e0ee80a903ee1a2452181450b021624440801710e105163258891028a320419a8156831f0bc42c387d1033a1ee40e3879f031e15820cec093011e0bc40ce41dd90ca07dc3288659112a04a443641c38b0e06de32189d3179105160548093011e1cc439986f90f3e08044398c3e815302a40a281a38d1622320a2c2f7028902a6448805100a601bc0388073009e02a477d8569012602542ea86370f3627bc65381578cb221b20a2c05100a601bc0388073009e02a477d85690126024404a8145111a055c34588910baa1a2400186370f3a1e6c3d186f913de1a945e48665072a066c196836d14ee21a20abc1f7028a2234028805300de01c4039804f01523bec2b48f950df21e740ab81978d1622420c7c5f1187d055e049809518b905160ab87b913ee05120b1c0ed1a6d055e028805300de01c4039804f0152316477d41458ad2024c0478201038e02a40fb8f950c82356443c899b10ea03bc254887107ba077477a8566826b1644095ceb710e102a62c888710b1e3adc44640759082090441e405f80020bc468d401d9262362c001c003003a1a2c4b4805f068a24c478a894b199e13cc3e3405f803a000c50388e48007000c00e859d07fa191a001c68b00063cdc4724003803a20344aa892112ba15bc06689310d16070a000c9ef028a050c0018813036e24b440486ff0d9a017c4b381630676199c43d87230e1a0a2400080a9054a11ec05e80750e6e063c190400382c627bc0db887b0baa0d2c19d8b4b0cce1c8c09a800312620004054812b1b46068c0c08af10e0502a601289ef10f6175419d8667084e0d2c5a581450e460a2434d86b3028e1b4c37487070e6e06b40d180a902ad000e09a802513de21ec2ea833b0cce109c1a58b4b028a1c8c386828900be202435986cd0dfe1ba40d1807505420bc40d6800302af06046fe407593de017c19d866710f61c8c144847b017a1cdc08e815700e904d64f7833b036e199c43d842706962d2c0a287230e1a0a2414c8afb054a0b4c1798023026a2dcc34d86b30d5e1b4c3638707049211ec05e873700ea0d7c0c788591b322ca43b4895c831f0de41bd818f1f4901d67438a3300ea063a0b1c9ef0676050c0db866710f6109c1a58b4b028a1c8c38682890962333c2688c5112621fec41c869b0d661abc36387070002058c57d82a505e609220b1c9ef0676199c268887b084e0514391828902c6065a0dbc9ef0676194c3338b4b00db194403641a386760a241908da304b2318a0cbc1470e6d05de49384cb1281059642888131305058e25b84770302368a0a3c23b1a6a051a0a1c143018a27bc19d86891296333c4984143818a050a07cc4551ebd01d603a811c818b27bc52d872306ce28cc0958989084e3a1c1448bfb028a1c3419d80f90046028c35986af0d561ba438386c50d9a262c0b18afb05d60314676847b023a01d40c7873682c706040d68a5b02560d9c7278b8b18c61cb403a860313b6047425a867c81f30a8415282e9004a0604359898b01f105160a2887482bf1a2444a4149969e1cc20a2c9ef158a1c34265887d176205144468149017e21740af88811e2204a20afc9ef1dc10526066807300e201bc0298091009e014419d828905420a941698c131df6069c4308fd714c621a20a2c4cb10fa1c3419d8289095a21740a2846908f621e41508be505b621a20a2c14505120cec26584ad10ba21f43868149017a0a8416d886917ca3aaa0a4c2890e6e27bc43d807100de013c39181490da21c0c08e818f1b450526144873700a21c343738a61028f14ac5cd414593de132c5d8887b00e201bc02787230e1a0cec14482f106ce0a847438a33017a11ec08e87370da61c140c74065912e01945cb41438ca63c5400e41418a32046e14a86be81f31ba40d640f18a2a1acc35787070d2e0e6c55a85b90bf20872057c0e705a207bc23e8010810f3f4c76e403f803a021c04c8657003a021c3008603013217c401f80151ece08642ca8a2b07d603c46b280f10ac2071c41780f902361f4c3eb89ef0f3e02bc2ea8c252036200c58a8fae81f324d43ff8879107a22fc452893311da1754140858106da309407c84308237046c25088a68237139432c884681e324bc43a87fb117a248c492892711d631ac1b68770810f00fc00a8f670432165451583eb003a359c043808101e221d43fd88bd124631ac49340818cee020433c40f18fa61f5c4f7879f015e1754593901a815f22a42508934810f00746b3882f0cb6007c5e88ecb0fa61f644f786a51dc20cd47b2403f802a0fac00e80cd15ae00fc04386770faa1f4c3eb8a9513de1c9c3cf80f1102e215444888cb12a625244ad8b051f1e0a0454380af0c6a175c2ec843d08c61d4c3aa86b70d5a1334087833881e3018465a80f1110225044a688c3100e37cc7d884cb0aee323c31a8c310979021e56b85f5078e17ec7df89d9118a250c4058885109225342ea808701e102be6f4861106de2c6a01fc4e1002a2b5c00e80cd07d6043408d80af13b223144a1880b110a21244a6858109d613a42ea80f10f8e1f243e0875f0f3e1c2454387cf0c061adc4c0875308c60edc20a87f11f7e00fa057c01515ae007406685fb04a6250446184cb0aee02bc78b836d05ba074433c8f3d0faa18ec54a8b6c815f387400f8303167e39fc3e18aa906be02bc522411b802a) (ReplayFast.packedGroup 6 0x1a2404980a98ae6214203ac03701522104238803309ca123c3b187d5090e17ec03a4093815221042388035006600dc62588510126123c3b287870aaa1a242fd885882571a1c42a40a9989a151c066409389ca02463448002811f094c040c68b10a901ce1488e3880e318146db839d1d2901be5f9893c80c71274474405f80a6262c0bb40539eba198a028c0810cb63b2a027c543074226e200bc05f111a065c00b886100be2234027830d10ca0c1c4348287062221741698345028a1cc43878a5910e9013e02f888d00de01c40288073009e014c0318acb002e2184344868b112a22445af82531df5018e00b886100be22342cb806313c22192031c01710c2017c44680631fae21a2031c063012621e4047889101220db416a8d3d0e5e1cb406289db10da1dc40a4409390ea018c02f888d002e21847eb88690b2e2784432808f112219cc0488093099621f4509865b01a22f4404ac2d50ff9024e02f888d002e21842cb89e110ca3f5c434808f11223ea4131885c811f017c0d14063912a017c344888c80bf0144029806f00e201cc027805f1df615f4054805100a601bc0388073009e017c77d86430f761a943dc879f0126025431b85d511221a1c09a889480bf02a4039807100de014c0278051011e2b2c2b9805f111225e43dc879f187e17ec328889480bf01bc038805100e6013c029808f159615cc02f81c7012602542f98063133d023e095808f10ba3ab40abc3dd0369017e02f812a826b04d443480a9012602441b6839480bf005c430805f110a273c75640ad8afa17144eb405f8152005c4308093012a15cc02f889112f21ee43dd879f0d4a18dc0a285c30baa055c432405f8ae604d4434805f06da02b20abc9fd1101017e09a88690152017c6dd41359d5a04d4054801710c2039c23e8ba509c213fc27e889500220fa41af8c271d6104ee17f810281530b4c00b886105f20b84176885d10d221940818eac802f02a444682f7002d04d642e808f895a21d202fc091012613e43dd401780be01bc038805100e6013c0298017159602a444685790bf630fc506879c80bf2254037807100a201cc0278053002e2b2c054888d0af202b4448808f10ca017c32a886c811f0a64054888d015a2244037807100a201cc0278053002e2b2c2bc8093011e024404a82f712f206dc3dc87bb0f3e27dc35287cf040232041ca85d50396074419a81af07021ca437140ad8d0e2252054c197015221e4037807100a201cc0278053002e2b2c2bb806f00e20144039804f00a62b2c04980950d1222542fd824d019a21f2054c0a910ca01bc038805100e6013c0298017159615dc049808f015a1be409a8689112a17ec1298c3f11021e6451889db013619e442e835f06da0bd4434863f040104d6054886500de01c40288073009e014c00b8acb0aee024c04782d3060608040e88868815b01bc038805100e6013c0298017159615dc04980950f3a18d42fd815e815302a443880ad10ea026c09a40ad815221c442e84ab10e902a605488810b3601bc038805100e6013c0298017159615dc056819b02761e8c3528a3105a605161a28c808277024c04a8ac70c6d02b605488810b3601bc038805100e6013c0298017159615dc0498095033a1bdc37c80010f3a21b431a8659008102a6037807100a201cc0278053002e2b2c2bb8093012a069c2ea80a91401006653b8083155227ec0c981f302ce02b4133832b0cb604ec00c4135893a21e2054c7791f71005e09a8017111a02a40cd805100a601bc0388073009e3bec2c18156802f005c028805300de01c4039804f026a3bec054819b028a1604028807300a601c4027806f1e1e024c04a8bc90df21e7402085c50c610516028807300a601c4027806f002e3c3c09a8efb0a2a02a40cd8093012a290c2b480410b8a30e431841358152066c00b813510e2063c446858f008216240a2819d94862f220c7c13510e2162c054819b02af0bdc0db4135815204d40cd81f702ae032c44641578b22161c049808f0aca157c0e385f103fe05167868c3e826b07dc1ee887910ea032c24f888c81971a2400a40a981962234054886505e2063c2b4805100e6014c038804f00de005c787813500e601c40378053009e014477d8c3b143a1b02065c19701522194028807300a601c4027806f002e3c3c06581448293196c43e4145868a0ba441b8c80819701cc038806f00a6013c2e183b10b1e14fa054c0a9111a032c42e8017028a1e8c35282f519023ac41968a7710d20db40af414580a201cc0298071009e01bc7878041012602543198c3f0b8617142b4853f1101032e00b80a9111a0144039805300e2013c0378f0f0126025418787bd10e221d402085890c6a1e7426d81951102163c40a40a985ee1904028807300a601c4027806f002e3c3c049808f028a3adc43880a91122032c77d85830a2a31643d987b90f7627dc352820101de071c75b88711ab221e40498091112e21d443482d910fa11ac39b82b90729032e0778591019610bc3d040a99d6e21c46ac8879002e21d416c887d099602a42c8815681530144039805300e2013c03780a91df505162c382b3065a052464040a9904e160c55b40178152005c44682f7028a22040abc093012a161c0e187d103361ee429f879f1655051600b888d0c96224404980950362160c3dc879f18b9)) (q (ReplayFast.packedGroup 6 0x15540e38ae70d1625241fe88c1050210c44a18417152a0ffc20a8a93122a026c4998177191e0f2c2aa81cf038e18ec31c8819183e03d440186790fae1f643cf86a50c6a2a1c66c838f072a04bc210845f11b20cb409381971396020c0fa80d1016a02aa218c3ff07fa230434589490b1e1bec64c88d911de3f9c7a944178d160ff4460828112921e743e387d50c6a2a1c60b84210d1625244018679142a09bc4924415928617ec460857711de3f9c0e88c2f00e701cc33c43ff87fa229c3398925002a12ac48a43fd9e2224941fe89150956229a1fec68b1292200c1e7869f11b20ff447785b100250ff61838a3087eb12a448a43e983e21bc40eb433f867e076a1ebc42511a50f0645a858911a502161c380848763077462243ad88ce14f21d2cc9b11c90e7628d85fb1d1619dc3ea87d3152a1e3c2a7844310a50e6632b835380820d4a1c0c2ff093e12b449c810311590dee09b821e86f3209c331435792ce25541ba895c86a717d44af435181ce11443cb43418bfe13da19fc6f103e10c9e4d08192805f00bc00f43238faa035a18dc1f5032d05960ee819680e71f5431d8784806300c40394017802e05920a3c017028d03c600b803101e100e601880170071042601880170211091e0188017048d0c56018801719910bce01880170ba506ce00b80310365037600b803101b90b8e01880171795016600b805885b7005c6f5409d802e027212dc01704b50a8e0188017054502960188017014901fe00b803100fd0b5e01880171905004e0188017002507e6018801703f1072600b80310391049e0188017024d0b2e01880170dc10b06018873e8573005c0188356856700c400b8352855f00c400b8ef8854b00c46ae400f802e00c4007427d802e00c47694277802e00c4278426f8062005c40e42678062005c5be4237802e00c411b4187802e061a131c03108ed00ae018802a849b005c5ae424980622f6a11fc031175108f60188bdc844b005c0188be8843f005c26b42198062005c365421580621a62004c03100110806018869283ff00c400b8b9283f700c434b41f580621a420f9c031002e26020f8c031002e1aea0eec01700621ada0e5c031002e1a720e1c031002e1ac203cc031002e01e20dbc0170d3506d600b86b280b7005c02d41a3802e1aba0cec0170d59065e00b86aa832700c4347418f918a094c46141778af628d20b3c8b502bf050c74f4149802e00c43ff88d7117e24f480388ec828b005c01888d3123e1fdc45d900711d104d600b803111b623c47a38807118640144a9412b8cf60db445b40759be2242a033c99b1de900de2c388be806b00d43e888be806b127c3218587117900ce00b8031099611ac2ea8c4f0cc61f044ed8709150a019a018c03310a220e401a88390066214401b8075109200c44128839006621440498f9e806300cc4288587006100d62568820806300cc42882f700662144321803500621ee44fb8a8a81530f7460185910c2e15946998452812b13fc4c340938b3202061ee83ba806f12a441a4033810220f4344885900ea21240498835012a1d844c88035006600dc41c8469091e1284272882110823d9c32d8829106221dc4168fd702510256054882d012620d404086890d16216442a809510520386503803e812b005c1b6883d0e161cb43e080330fb63f8452d8989050e0b541a2809509ca04c411e84270542120426b40a98f8201d44248093106a1654344868b14563f5c42a8829002a26242ea88448127020441e849d10710206040884500ea2124344868b10b221542ea80a9104a16040498595013620d441c84ab104102a603a884900663f5c406882d0fc220a2049c081108a00d4018803317b220a451d8a2b105620b4545836d01c21bd2040c0751092163c0498081062a09dc1818835104a20a4345847d1ffe215469587130b12158416885f11a6e30d42e3884c810302040548841105a024c169812b10521d3438b89ef02bd04ae0a28093061a209403a884905020b4c01a803100660db4160871b0e3227dc3ea81fb0cf2066c2f88ad4815320b404982d3006a00cc32988590152196c53540a98cae0aba049c07518262122047c4fd174901d604788510ae6023c4288075105a0b840b34075826a209403a883d011e024c41480a910aa04ac343814910b104d60bb8845012620a40548855011e21440de8e0106a220c434388590bf6321c09a412b825621420bbc075107a024c414808f10a200d401b8b1302570b4c17c82f71042040c41240a9812620a4047885100ea20f40958839011e21440bb86530152210426589f3066a19544184177811e197c3464167811e214401a80330c861ee43d88787132234242a940a9811e02a2095c2d305f20bdc1708821104a040c4164093811e21442b9809310b2194c420808f10a20bb432187b313de20e410b812a82bf085c41c4135806a00dc2b98e308127023c42882ed011e214401a80370ae617ec5fe8978811f1a2442c8093011e2112049c145026a024c414882505d2052601a8031006e17ec2bb8555135a2a2a09ac135028b1a2442c41358126209403a883d006a00c401b85fb0aee15543c487870dfa1f5c545867905ea0b741af88210fba20b2049c0930d3e20a2049c68b10aa1a2442c85471072033442084cb0d1621540198af509f620b203ac07510b2) (ReplayFast.packedGroup 6 0xc27a8493009e0104094861303360f5c0b3406b80a60334070865b003e1a2400181eb013604a403541eb8b1e07aa102c58f1aa22e04102804e81c3196c70b801f0cae1a24001804101c21f4c27d8eca81c3197c4f781431f0d014e32f86890006014c00a8d25079e038419280f10cb60b6400f837d00a21f543e987190286235c44d8a71119d0df632b8098864b197c34480e109960c9470c8acf0cb239a2192c6890006197c02980151a4a038426583cf031e0df41e1836d0d12014c00a83cf0006197c69280e1031e166c265837d0f8e1c3c3af846b113a02fc19243c38f82276c3e3870f0cf619e427085fb130e23cc455834511150df680a837d0f82276c33d867909c2261c5f0437d9c3219646e643158eb61d7c4ed825b140a04f419e81f2831f3bcc0c788a5113a0db45fa418f899602fc60d84a111d9014e3448053003e000c1be812900a60df40c782d901e2197c34480e11c2e333c3e089db0f8e1c3c18a801f05121a24001898701263f5c2708a5914e50df60c782d901e2197c34480e100a6385c0018ccf13de007c2938d691f523f5c1b38ee916020abe4f388ce831f197c34480e100a6007c0018e17031e35a446d88d70b2a175477083670c8e32e465487c705a617c4272871904f203c445a85610766071c54888ce831f197c34480e100a6007c0b083cf02861f4c39786890006063c78f88a91fae17541b38ee9113a30f46a38a05024e34f20c7c68900060abc25087fe82c3063400140538cbe1a240b080e10cb603c4265818f00a61f1c3e0870f13b60f0c1e7837d01e10f0e344865f1ad2236c7eb85d513810df6344865f068a0df47e888a51fae222c476437d8d12000c27284a1147a3c7c7eb889c831f1a2432f816101c204d634480030cb603c4265813509ca19640e2413591ae24d45ec88be8257132c23580530f8e1d7c12187c113b6197c0a4813509ca00cc09541618cbe0c3432d80f109961a240b0818f1ad2296c1a287c70e1e0c52191c28706da360a18acd25079e3c5c4458f34831f16840f041619cce197c186865b01e2132c1f58689000635a452d87c113b61f243cf818f05020584560894d16160dc41b785771e662dc40ee86350bb63112186c68901c10a8e05a88628487009c011848483fb2d9c28241c9914a2a4c48941c580822ae41bc411f987a0c52055c68b00dd02461448ad9134e1f543e986c30f1e11ac25d835b125501be191811f1a4a0c8c037811f140e238c497868905b2024423580ab12a625a447c8f61050e0b540e28b2312b50716289830c823f01bc1918e6706461a2401f88e30156254c4c98b05119624bc03782d9012211ac1f58969102e256c1e381c50ef20e347c8811f149e0ebc17882a2838b144c3c1879b0fa60e7c6f4867709d6077459382810ea6350a037c06f0cb61a244b4893d064602ac0e281c9007e36b20e4c65b0d1225a46f288f90646007c4978a07079e238c1978f20838b196c1d9803f031901be344896900de024449e8323125e02ac4a9881708121f543e984db152a128445881c912b6090c3d481c7078a0714465803f1326238c3b68483054507162d08a07008e0c4410781cf038a0f0a0e4c68912d201bc49e84090faa24bc25088b10df20ffc1918f6711c6165434489691b9e24bc0558953102e232c4c981c905d223e40fe8309038e0df2204c689012225a442b8241121a196426043ff86460f3c6b343fd867a1d240f943b39fae0332191c91f125e127449e809b1e450c36361832280b7118c02d8758860f2e944bd84e1078a3b3433b40d782d62862055c0d7127a02ac48f849d125d035e49780ab123e026c2f340ab8d120ecc2cd864705a614944b48817125e00540fb8e93060e0c3447c8f6111c60a1c16c80ab07fa11ac26684c901ae1cb43858b211542068c37381ad030a337216cc2d901990ff62cd83b30c8e1a2400a8307061a238c4b4892f1d2622c405f80ab08d6035c3ad870b090a2e4455040d792d23d844ed80d70cf2256c2f88a1a87671a2400a8e931acd0dee17a817486371c040f942218b8e1e443e3822085e302f4060831a81bf085406f424592aa1fb44b1421185e2160c0d389e2839f083c122821082ef127c49940f18d1202460788003039e2cc404888a70d1605da048c0f1039e000c00f88c101222504757868b05ea252419a82798baa0a044e440f18cb203c20bbc925039e00fc04d8177122903c613c88d9012225044a285150d163fb44a483170006073c460880300822c541408adb164e2d843ce879b068e0d2426d89ef0f1e089c62f86630606067c21188ef06f61cac0784279928a02444a0868b12920c5c00181cf1182200c58a85f50d820ecc3bb89a50ef21e343e4879b136a0d6c5678b4b1c16315c20c834d04f210ec0cb86ff06b208740038408879718040f941cf8d16073c4a183cb101a23621e5c1cf1286165c646809112822524344898b0f9a1a943e089db0f8e1c3c1a281cf1286000c49288a705d6222c22488ef174e128409e835f0629073e3448003129202441298940812302ac0484177893a24ca055c3ff07fa23040bb8431128615dc05582d31462245404d8933093a24920bbc68b07fe252440185f10bf6250c2c786fb0ac2326446c81c711de3f9c17140ab87fe0ff420b8a950862250c20a8a930612245404d89330796))) (q (q (ReplayFast.packedGroup 6 0x132c2358243090a2f8c05c80fd047a0e54015803280d7132c00c83790cb23b7202ec3b5099611ac017865f0d12000c2ea857f095630945f187e31e6a1f1c3e487c1101a136c3af879f13b622642428a25027a0cf41158b2708c211040ee81f3032e02ec11e4051803200bc02980510606017449a891300d617542bf83b501e22cd461284cb0f8e136c3af8bc70562121202ec0510032014c344800300ba020c078865b093a383a041c6890006014c32f84e5093a1fdc48b812100663f5c45d405d8032014c02e8f0680d7014400c80530d12000c32d83b300c7007c32b8a5300d5017634480030baa018c078865b003e195c02e406381921dc202ec6890006026465c4051803200bc029868902be03d418786470ad20174066865b199a007c5e8808300c61a2432d801f17a2020c017829900a6000c32080871186221c39689db07320142043c5d5051e11a419a8ee1195232e46a387c70f821f3427684ef0c06049c26d86a702821a940ee831f110e0e4c7bb86e3045a06ac5e34083926a23b445f833505ba09e202ec02f061e191c2b4868900a6197c00180f1166a132c02e8fd1126a23b448987ff199a0db42ea83b5117e30945228cc717c60b743e386030c0213ac31d85190a2e0c5438c81f103f6121405082bc80bb03c42658689000613940e28659010d00660178053003203842c7865f0d3e2e0c67f804f037e066c37d882f0d12000c0418647074e017415582a901c603c423584cb0162196400f8bd101aa0a3c4f389ef19d902c632f865d0162125405984e11ebe042c19484bf1bee1b543e987cb159e3962058c0b101d234b47a7826b0655038e2c78657142613d4262408380a60064070802f0df6398a00cc02f0d12000c07186fb019a03c4265801909ca327400f80830fa6196436f40838996014c4f78acf093a196448d40198d12000c029802f01c61bec04d80cd01e2132c59a869f196603d449b81c9117e17ec1408e1d003e03fc3ae89ef199e0cb40418019016a0d7c242867907e22b7207fc6890006014c06680f1099624dc2fd8e1d003e22fc1408cb30f36382c32c893881c700bc1818c13019a03c4265805301c627bc5678ced003e19641d540e3805e0c0c029869f1126066c659868900061bdc3c187d30d0617ec33c8ad906be007c55481c701c6216c32c88ac81c700bc18188930336014c65983df019a03c4265802f0606224c0cd805319661a240018aa50772196446340e18d12033407884cb005e1a7c00180ff0cb2007c67683351c3a1f342fd86a520410356474889d084a22da02fc17901c6041a02ec4fd1e9100be01780530d12000c02e8a5300be196c00f865700d7209c04c8fc280bf00bc029805d14a6017c48b85d50971017e07884cb00ba017c01780531cc212ac44d897d1131019e32f806680bb014c02f805d005e1a24001865f1fae019e8008f1e80bf017401780530cbe1a24001809b00be3f5c090849d16ed017e029809b005e1a24001865f026a063202ec05d005e014c32f86890006019c04d806b0cb603c402f812b0f820c444ed8ccd021a3a0a035c053005e0174033809b0cbe1a24001801f02c2050c18887d3199a211c066810c80cf1a240018ee900d6033432d801f16022f440a187170fa6035415d898d00ce04a206ac8f1113a175405f8fe280d7014c344800301e2017c0c789ef06463bfa02ec05311a601740b340678be2071c681405d80a6234c04d8e1e805f014c344800300d603c426580e10222026c7748067005e02646e987c113b619fc74084e11ca2395480a849303d60f1414288a0805f019c07080530222026c0178ee90b3a01ac07884cb0d12000c02e86590a7e007c70c8b0117a2066c4e289ef055d019e088868901c200bc5af80530e96167404d806b01e2000c6208fff040a17c42ae814501aa019a0a2cee90996374c70888cf03d62272017c0530222026c070802f0626304a017c05302221a24001865f00d6038404d802f0cb232cc0ef41118222038403580f10996014c32f86890006191c0c78311028a0522088c0e100d603c426580530d12000c32f859d0222051624e8144822303c4265865f0d12052400140e180a60444719868903da163c088859d0ad201ac0788053000607040708309042e1f044ed82c912263ecc5c442c9842e1f243cf87c7152a132c24e88bf126e2b0414085fb06be18d416483ef146d070607a815e822307b42ce806b01e2014c04d8f730382085c3e686a50f921e7c3e3870f068a16742b484cb00a61a2400182d90cb2044464b82ef15820a0461a836f06e2382c31a83970bb6246c456845f02e63c3a177c1eb11310b6602986890006007c7ed8c0f11310706029809b038107b603580f10996014c34480030c8e13ec16981ed116a0f0414082d90cb2007c70c8e1706ce297216cc6890006026446f8dcd165e382a0f6c6890c8e0b4c27d8c9900a6000c094801f0cb202640f58899114222b42c48ca483d7132c23580bf068a085c661866f15761f1c3e4863b051a0a2c1b7837109d21d7c3c981f30486121410084ab0736356c48d41c191a6059e255889a82bf014c73140e1914a1294450406b80a61a2400180cd0cb6163c00f80e100d632640b3831903da0bbc0e083a1170217c40af88d3094a235a0b3c0cd0b1e01ac64c805301c2196c00f86570d12) (ReplayFast.packedGroup 6 0x2ce200ac01501720db401980410cb23a02019c7d313de006400a80b906da19cc02080330cb2198c3328137068e196c77889250ff624ac4918d711d2a133c2038b750062068a019c033008202cc34480ab0cbe2b5a019c65b0042010432c80150172012c01986890156000c00c892b125235c445e8ef11966014454f403380820054019404b8082005406580338d16012c019806e819728c4065801506261a2c18640cb9e221a24080809a808302cc05586890006005405c836d0196196449580410cf2171c17387d711aa1e7c4068a871179032e00a80b90196235432c892b0c82010417380ba8197032c40688bc819707dc2c485811222032c49340bb8d1203f2019c0190065005632c8689023e02ec0378019117a000c0908125002a399c56b403380662352092c019122224ac79f809b0b8e162414088a3150e30d4599879d11aa0cb437c830306ee0ab2090c65b023e02ec03780190006023449588bd0242235401f82811222171c2c48b428243196c01080bb00de000c00c89231256171c79d8cba823f02ec27d806f00321a247eb8ad6821b008c01282a68207007c48540fd8006259a078c1a715ee084414f8133013903a6126828d0269002e00585ed03720ab2071c301001617b42ac40e18fba021407385031495028e14681fa811715442aa851d07a100ee59b803a8043008446c80a31206195407889470116048449280e111de2e9408140e192960adc09580e312850086078894701d2230417b87d10f6627bc07e894901c200844818acf044503f607488c10d0e193c48180f1128e0bdc3e887bb0d4a1ec44ed82810242121c4a58eaf023e054c1ca40e981fa04ac4a180e901e2251c0928903028604344774143824203c44a3808b174a1a1c453894b05f23abc508410d9b761ec44ed8bab0219049632780fd8256250c07480f1128e252407e86430f6627bc09289411dc2094c587412581e2251c4928125122a167c6c28102825704840788947124a022c4c383f481d3048404580f1128e15cc2c280e91285049607889470952249208ec361065e0a1c3d987b10e1a1c8c4c88bb914de2c1c1508801064202f40aa811d0e6e1b4423681fa81c703c44a388ef05c23f9c508408b81e2251c071808b09c20f9427f894b02561ec44ed88570cf619dc48181251fcd04ae07e80f1128e190c3e889790256050a092c659128a18144a181ef024a0b42045c4e101e2251c1af816b0292022c13686851296141c0a1814d11de0b840788ae1128d0536078894704da0e0c48180a310ae23643ea889714163b44453414987ca04820a2c34505c60a1c6da414381e2251c2c385850ae6230448a89cf128504d623a8736825b097413b412b928607944604127852a0a9207ec925024e03c44a382f9114e03f40bb412791b203c41768946824303c4071894682230dac0f9410b982a07c2051c31702161ecc000894901463abc086c6871295028e19780f1128e0bb408587bb0d4a0e4414487b30e1a0a840968b8b071e2c84530872310060c7c6cd8181029a028c12789c7023a1b4436986e7036e070c0d6845d0bee02b2085c0f1128e0bb468886430fa2250c2c288c1122a249424f84ad1266024c45341078c6a18bc11d84210339040e25688a681ff147c0fd40fd81e2251c16982f705c2230408188ee81d3261c48a40e382ee2492070c33501e2251c2c382f7004227ca06ac9410ca62552064c93b1cee248a05dc65f015502e647580b3803202aa050c92d08d630ca04cc4d3033901b63dd86a50f6226441b5814f072101ae31382f300570e3c0a8839680430bdc2c387d105021ee43d887bb0f3e27dc4ed86a5004202c4050802b071e339c1ca8661066a067454387cf0db21d5422084630132054c657806b0caa23fa035c4cb161900ae17b82810fa21eec35280a10b0e1ee43cf80b113ee00840368c1718e62a1c0ce86610db20e5c0a8817501661d54015843f04ba01ac23140b385ee0a043e887bb0d4a1ee43cf8587014201b45438661072e054405889f70042305c0ce86d902ea03d40b68c7315de32bc6e1845b098e217a050c3491c1901b6130858705ee1f443dc879f01620a044fb80210f761a943d989ef014201dc0a8837106d60e5c6578661068e1f3c7d781970dda0fcc17b87d10f7227dc140858703b617cc03640b18bb6107a010c021004a080a050c26105ee1f443d989ef014207742488196814318042fb806d195d026617b87d10f7227dc3d989ef0502161c0ba809904be01aa04cc625088219940ee8347032d021e0ba83968107177411c866480d70bec5da406789a2133c7d985fb0faa1f4c3eb8a9513de1c8c393879f1032307c611819704ce1bfc1ac81f509860a5c5c28dfb0816198421d862c80c700cc055405d8806132425e40518f0e2a543eb82210dbd00ce00c892900660142029c36d05c500ce0198019117a1a2414c85ef1b8a1964495403380321a24001859d0bf600cc00c82990cbe0db433c8c8d1d51014600c865f1d7d00ce27d88ea805f09fc6474019805e014c3448003003200cc07880cd0cb62034031403380a6014404d801900d61f1c3e487cd0ebe1e7c3528e6100a600bc344800308d6132c033880d14a6090c02e88a11176175414082f5164e1f3c63686030c0200cc1db84630ea61d540ee819d06e2339a019c2f50502)) (q (ReplayFast.packedGroup 6 0x32c07580ab14a21f543878a9501f215d442d897b04b2071c05981091f6a02e2084c1bd05fe368207cc0fd015629443ec86a501963c6c1e4811f02420a04058812b055e02cc17a8395025e05c408440eb8ace0fdc53f8c0717ed013608180fd06a604042e485cb050a034c08f85c307d6300c0558a510faa1f5c3ec8a950f3e1a94026816b0f56071c075812102560a0444b8635016610f423182f50eaa04bc0ce40eb8b3e2c0c24b8b3b01d501362bb862b024225ec12c80b3071e0bac169872101710106343815502060d7c07e85c3078a01041ee83d5015636dc52885690aee18ac3ea87d902422a543528b0304b2155c075838f038e3b6a020c3c50d0e0554081835f01fa032c78d80ab1f460f8409082810b12010407680e7058e0b14075801101660fb413482f501720664197819b057d01061af868701fa0f140658f1b01563e8c02680f90ab605b444b80b90082328c24a40f981f22e9415d42bf871e1cc437c870f13ca2bec059889701710af606282a78196127405d405d88d60d9c34087d30e4e017415342ad894202ca08dc11b0549049e3e387c1024e1b0a069c0d304da0ab215dc4ab01650ac624e80ca81a701d408180bb01ee040408f836101a602e40da832f050a09b429280cd0b96172434380fd06a6334c54d87d50e1e2f045dd88010595034e14280f702060d8403a80bb0202170c13680cd0b96172434380fd19a61f543e987d90e322f0435280d31f7602ac050c0a1049d034e07b810306c201d408f812101120a0468b8e8d0f6e04bc1ca82db032e1b640fa80d31da90abe180871100c9079e0f38e6e84b30cb41978be7017100ce12c8032855b193c066403b80761252155c65502050aa62e585c9032d0a9e39382a7080e12f2153c7270e6e0ce414a82668543021430b81fd07c60fdc24d42858202171404d42799272171449a426d8b8e0402130c827194d095e12b8261038602e446a849f095a235c049889a84d7164c1698fcf0369095e343825711c6194467c4257916a02e45b987d113e200543438cfb11c503960e28ce481a3034407282bf04ae3c9a0e1c26b0d0e238c05c81cf002a235426581c315d509ae32a88d084cb2e940da426191a633bc05c425f88d631fc667408992de03dc16e81208083193c08182890c9203f405a8089065e2e9406b812105d20a84386804084bb18bc210863484a70f9467a801080ab015c02a422b9eea08aa010c4f50041093e3268020849b196c01040598cae008202ac05500b108960868224820f009408342438c760c9a06ec7f501b907a60ed81e8800b132c00241cd85da073211ecd73019908ee2b680ba84733b8c04d405d88d60172116c02305e10196180806484573e8c69d4027804e0b5a111c0270581002e180800a84431664207421185fe1c8203dc2d500f5051e0128146838b0c140e24037806e0312102cd5f01ed031e06380f6840726bc05d41f99d9202aa0f7cf7b019907b6753810083d716ec08141e39afe04020efce0301f9076e4b680ba839f25c405c41c9842a2eda0e2c0e7180106e602381c481af2fc406b81b8838b16640f38333039e099459441c3836a2dcc17c889b19d207065d283e503c606e20dfc8e305da03320dcc0e7060a0b320dbc5730aa1000e0018bec8193000c06440a1800602820dac00319e506be0018c2c834f000c1ab418f80060d4203ac00300e9005e0018016831b000c605409f8006027a0bcc0031a0d05de0018f7c82db000c74e40ef800603ba0b5c0031fa9059e0018fc482c3000c7ce415f80060fea0aac0030709054e0018bbc82a3000c725414f800639d20a6c0031b2105260018db88287000c6a2413780060b9209ac0031c9904ce0018df88257000c6d94125800620ca090c0031191047e00188128203000c4af40f7800623da066c00312c9032e001891c818b000c49d40bb800624b205cc00311c102ce00188ae8163000c2d340ab8006256204dc00312a1023600185a280df000c4b5406788e231ea031c52918c901460018d211f8223da025c0031bdd00fe13f84630c6d007e0018dbc8033000c34640158ca60082001c0ab003200fc00188d5101a02ac00c865f0d121a7c56b4003807e02ac00c87fb00c6000c7d488a2800702ac00a801f0d12000c062872f0e2e0cd41b382eb0722012c7eb80b880970bac5c380f7002500fe00a801f0d12000c0558019117a00fc46a80c500831cbc607403f8156006445e8015003e0cd4344800306ce1fec32f8299007e0c34488809b11460bd4021827905023e0c2c48425071e1cc439787330df227bc3cf8a8b13f22d2c058817f125606bc32b86e9004213440da403f8156006445e87fb002a007c3448003124600fc16e82f50172228c64c856919ae24ac02080cd125200840468b350095010605580190d12005400f833500060d9c37d8657124e02342ea8f24807f02ac00c8923117a1a2432f80410172014401f8d9c80a302ac00c89230d12005400f833500060d9c64c856904f20a0466b8927071e24ac37d86570e5a24a45a68020808302ac00c8689002a007c19a800306ce010413c87ad124e1bec4944041851e0adc491833506ce1fec60288a30e2e1c644f787230e621f5465389f917f628140c88040809717ec0338e1c8083109c0fc40338636087200ac641017602ac00a86590032) (ReplayFast.packedGroup 6 0x192c069864f0016015407e835301360634081808101720244127408181a6193c005805501fa040c0c6809b06a602ec080801b07d60a6404f836715b23d2c04b87d50fa61f5c26d878f0f3e173c0d3853080ab02044b1893112aa243c2e285150afa04d402a899911ca077c19782450822003c4d44055853205fc4aa8963090e0fac122805512ea02b41d487b908b61e7c1fc8e6d0b32233209ac96307d617c421b85f70252233412c89550afa258c28a85c5103609144ba8411075e0edc3dc87b10f3e067c0af87ce82530f740d84081810204d44938de1120a236c1768129095a28444548093129904d62be813482bf118c1528752826b057c0e481ed11be04d448441ed83920fac2e281ed0faa282c6d7897504ca024c13541ed8b8a04f474b8cd305da0dc40f641c98be237642fa83dd1c0e06c62b1816b87ca261a09ac2ed1a29020609a89271eae241456c87d5141612b4454816b0ad20204037416b841a190c47882f70276230a09ac57d07d6057c0b589091bb604d43d889db10ae3a04270898682d70a642fa85c502d61f543e987d709b6282c3c7879f0b9e0afc0d8835b034f26d43168d4108760604375416b8b8a17d409e8ad91d96334c1af83710fba09d40f6415f9e7e3a643ea8a0b12ea0b0417c88a28017193c069800b003a057c05d8353031a031405c810315b211a4693415f9386391c6e083eb0b8a069c038c2ed19d1002e00e864f01a608cc57e806f1bb2002c08f801b020202ec04d80ab02060d9c56c809700e21f543eb8a9502a609440b5828f052a0a5c0e4400b9c8e3764037800b1212092c09a400b80de376457e83eb0b8a069c17b82f90016098c3ea87d709b62a543cf8a69093e18b41d488bf126e116c4e6815e84c737646f1400b8b8a37640378e9911fe24a415888bd11461f541b380470016136c6db846515121dea119c64f01a608cc08080bb06a6026c0c680c5020611a41b38ad9012e1f5409086c3056601d2119c233057a09e2119c64f01a6270c6e08e470bea0fac0d3820d05ee0be462a8233093e23b413488a484670ac413488a2834f17d43218aef0fda275c3d987b1087e1074231878f13b61d4c1ad826306b20e8a0bfc25905f20b84459813b11f501564ae843712c6255428a85c501fa15f43218411048a069c3d987b902fe1de43cf878700aa39b42a78b6303561cec11942659bb209943ea8a0b0c8609ac0fc8307036909966ec86790dbe04f41b884e103da099413541ed93ae1fb450a83b7076100ce0898032826b24ac3218135070207b215fc515131d0af624f835c855b11a4361828701ee09a415642b384d2012a04ec75301390ac679f8203041a23aa069c64b01a5042e4ed8991140a04f419e810b10ed09c61708b0680b7016c31a4161974a05b204ec09d08c60acc31b410985c2396a069c1e301a6382407e40d38562193c0b085f5057a032c0818ad906ce1f543e987d70e1e1c6454a879f021215d42c480ab0242079c06941098206006c543812101a6079c055816b156202840e383c5051225ec08480b883cf164c7d1803d04e2079a069c10300ea03dc05080ab01a6066c0de80b9036a297a069c59301a6013c7a042bd857a15a47bf842d0b0a23f465587d50e1e31044dc819b037a298446942bd8bea0af4655820d0faa23a4505864302da0bdc17682c2857b17d410684a91d3223ac3ea8a0b0c8605b417b82ed057e22f20b0c64f02ee0af400d80fd020602ec0b0809b06ce1a8c42142bd857a38245a8816d02ee190c2fa82c10952083417b82ed11d20b0e45d813b11a50b0632189270362083417688bd11d60afe09d88d4857b1ecc3bc8f5b0f62276c3d98779195617d46698de1032a3a6215dca9507de2ac2158cb51057900ce5428cd30bea2b340ae803285172404476832f14c20d845b78c8b1f41028e14580a2822f045c73942af86c6311a154c26901650a160c2819300120804140879505e618bc12e85e284e70d0c04e426b85f23b0a134c305037100ce01989b482e706bc110806e82e30e3c1c8817102e5098e1318939154e2402131c7711976376a12cc2f7119908a610a86f282e705cc159411186d20442105c4cb0ee908261318c5b03f5081e26580ba837f180c1e541bb87ca354a033c0670189066606d80d9002d03b630c8f7481a70f8c79c8455038e0b0c24d40b18b260f8c1dd40af8bb60672047c5770ae6048202ec65512190136066895b037e282200dc0bb020209b4066801b018a023c05586870c9e093c08180fd09ca17cc28d84690b96047c1b3805d013e0132047c01b018a170c069828504da033415886870b223f3407e853f077e0d4c327819b0d0e040c07e8ad90faa1c3c02580e3017204ac1358a5e809b2e146db84cd052e0a541e681f50551010624e80c48037034c00d804109fa124a020c3d9011e05b200dc28504da033406985c30d0e0104026819904b202bc30d83e708ce02c400d85450416082410381bb0c9e0b3c11480ed04e6004212cc0af075906661e2868702020f7405580fd013e36dc1b380f8809b09b40668687050a0664629826d019a1a1c30d826d03320334343864f01fa040c1b3804c8333034c06584ab12f602ca057c0af02d9055656c80f98c9e040a075c2591f690106069826d019a1a1c07e835302021724142835f02aa3d340818041009a)))) (q (q (q (ReplayFast.packedGroup 6 0x136c3af804d027a1114019404d8492013426a80c101d6121414683af0401013604c819d01ba0edc05e8484806707cc0df8a1518ad00a6003801f0136033405c89ef1315007e003801f11aa249c574892e803f001c00f880712a6236c6be82ed005201bc4a689f30c86134c26584d50f661ee43d88a0b002a03544f7879f0f0e276c11b803916163a8c017826f033a0e7c50a80cf0dde147c63981d6805300a40d78585095a127c0684029800e254c32187b313de000406b86591209007e00f806f0052005412b82ed0c861ecc4f78217000e0054235895b0a26343c02e4029800e35a4574800700de35a417686430f661de43be87b113b61ee43c38113078e25a44ad8ad9009a0dd433c80330a263a8c1cf836d06e200a413b805501d207dc03f401f80f2095c57480070952007c04a891e80f304145748007020a0bb42a3881703de25a432187b30f621de4386811313b626440e6813d023a23e47b0828710ee0dcc5028bb903ba01e40cb86f3149e076208ec00705da07bc321811d12c2038c0568e3c823b1ec44ed8aa70065041608282d3036a09ac5b981b9038a3632082c00711c625fc265849f0ad6235a068c0d1126903fe0038d8081f30a2415540eb869a13540608cc281cf001c71e40e3800e007a03fc0070a26205c465899306fe01fa06fc03911d503660038ea4804300844c340d7800e254c413898881a704fc47340338f661de42e285d1006503464548093122d02862358b56813b0f740688496812f2e8c07f873680e333c4055406985fe06f40bd88971b4100ae17f8ff6804f0ebc01381f504fe0cc4015809c800f1a1c0034065851e0abc64583210232037a019c7b113b61ee43cf87b30f1e00ca005c3af004e07ec13384cd048e0ce2003c0d3001601a400380fd00ca192c10d80ab012e02e407c8367051201c204bc01b0bf604ac090808f150e1e644ed815480e3040466980a10fa50196325800700ca02ac0a880fd0202334c3e980a10c9e01d2032c0690016086c06940078c96034c00580690436001c32780651b8a2dcc038896312ba23344878437133223946888d190ae60a0419789a90f661ee4236846f01821c343cf825d044901c65b98dd91c0e025c2b9897915de035c3dc4065800e01a4038864f01a6002c10d80651d36395c6ec80d9012d019607180650bd60efc7c640d98ae625e45088aef0f72376c06bc4e10f0e2d2455840979bbe231474082f713ba1f42003c0710c9e01a400580d30256192c04b81e7000e24c44b1895d133232b4256846b1166022e0108ba4800f025c1f580070115025e13580e7174a293406b40078ae637642438a1112f22bbc6ed815d0f721ec4270851b0f0e276c5d281b7073e001c096408b9bb2377c48388dd03f22b64045832f05121f540738305008e1a8408240718c96193c5e8806900161494069821b00e207dc04b8b01036a036440d893111f6258c4ae890f11ca146c656897908d6047206cc1b51602376433c87d50fa61c3c50587230c86073c50888f3120e2a6c530832f0ce101c65e8883b0112376433c87d5141625e4038409781a6002c034821b0c9e2f443b38051049e022c49888fb12c62574487846b051e32b2045cdd90cf21f54505864303b612b450888aa80e3231472889df0fa1001e1358e5703ee0adc2438dd91d9e25e42b98a110f7208bc1b8836f0f0e072c3a2808b07d2001c0c583d10a9d01a6069800b012e193c06c864b00e203f405d80c5003604041a9810308d22b643ea87d30fae1c3c3cf806901d602e471580aa80d304ac09082f5150e02cc2b4806880e301c4709812b8b3e1502034c42f01c601a43d040d9812e002c06980d90c9e192c07e810306ce02ec0628469003604041a98cd30fa61f5c3cf812b0156146c7998b7b024202e43b3804a825703f408183670202334c3ea870f01761644075842f0f420d542f6804a81d7040c05c812b01d60aa2097c463137618ca06cc0d91a15036e134803481b3192c04b864f01a6036449c89010bea0d9c56c8a110faa24dc505803504d2032206cc0970c9e034c24f8f3f11fe3a641b387d51422282c49482b30069025e00580d3012e06d402887670111025e00580d3025e03f405d80c502a203dc327810300ea025c3258100812f11a408f8cd3012e1f543e987d901721c645e083bd0d4a219c53880db01b202cc0fa87670dae3eb4090409799a61f6435284690fa60ef43ea87190e1e0a1c66a8a6510ee187423986c3177203640fa82150a361b5c379809702ea2b8c0ec412f8c96002c069864f1a162f4409a8a11029a04bc765414d8a4a1f543e987d90e1e1c6450587230d4a00d424f804b10fe0a2c3b388d6826b24ac79f88ff11d6334c508820d0faa04d42c38719117a1d9c60241358ff624ac49188d511d60a1c1b6820d153619e42c387d50fa61f6438c84730d4a187476280d909120ef406f81fb0db6025a097cf3f0bea36fa074c33d16e204f41f440ad815a03a430a83e481e30f742b340e9815a058c50740ad87ba301c0b5409784f62ffc0978ed481230bac0a682e9012202ca02dc25d00b500a601482410cee04f416f80970f06122c511409783e61ce40f8851308d21de41c6873701d2028c1d786b50a5e106c206409184d20482040c18903ad01564ba87b30e1a1de40ee80f107d21aa413988008017) (ReplayFast.packedGroup 6 0xa42a3836100ca09c2012c01513de393c10b86511255007e009801d05da007c012872f0fa608141b686790c523362012c01f00260074176800f0a4a00a42a389ef0e1a296c4c4834b0bb6188c01284cb00a50096012820506da01ec2098481043d004e0078029002600dc01985851efe248448880ed095a02c44504033806e004c00e834505da190c3d989ef131200cc01c8014806700cc32c8d9e80270074176800f0a4a00a42a38037003e161448888e90fee0a1c1b68012803f0074176800f0a4a00a42a3864301161ecc3dd89ef0e1a1a944c48025003e01646ea40378052086c00740339036248447d890f0b0a061a00ec0970066007432a8d0a803b025c00e834505da00a406f804b16a21ecc06d4033803a025c1a282ed011615a42c380a9016e00d401b87e7006502de00780291f4605642f880c9053a2af2054c01d012e022c2c380b70051025e00e834505da003c01480bd01ae161c04b803d1efe02a4466409785da0d1400e80bd01ae16142c3800f0052025c05481fd02c1035e32189f30f66132c06f8655126102f600e800f005219cc04585870b0a025c01e8f7f117a2f3c615403d9f4610a458b803c81170d14176864313e61ecc3d887bb09a227bc38689db0d4a0d2c0868445027a057a036c67300310076036801d0116161c40280d6803b0074045856900da00a405e800e81af022c0368587003a15a40078029117a02f60ac804a803b022c0368015005200742c380b79a46012c1348b50811701b412682ed027e190a036c029001e01b40454097812e02dc69188cc816f00a40e28fdd1a7d025e0148dc51fba2442036c06d00423dfa045c2ed0c861ecc000824d011603ca036c015005201640f3402d802a0062014c019002a070c01481b5005a033408f814f015603dc143800f0176149410b84cb04be03ac3e387c90f9a306c514851d0a3e1c643cf86a5017a02fc10481f504021b6c371806d012e15dc2a481930ee63b5453340978a3e02dc0d68243012e30d205bcce7192e025e2fe811080db176c2ee822c805b006401481b5001e025c04c8015015e11ac0e18d110a4a03441438cad0f662e8c39b802d065e195402a402d8a3e34443dc879f050e15cc06b802d00da26a405e8201050a0bcc7de4097803204c404b8655120d028e3288018812f00a40da8019038604c44798287068a005449484cb1452097c0c282170f9a1a943e387190e1e003c2928e250a9609c2026c5f30b8e16d40ea81d3043900a600c865100320054014804d018a11c405581c3020203e432a8f0b0215021e2898eea809b00a400c81c309fe01341758ba50165013600c8029055600a406680190386005405d82170f9a1a943e086a70f8e1c3c26580ab029e047c1448bbb02c6045c12f8a59017a147c059820903821b6c04381208053006401480990ae6070c6888015015e11ac32887b90f0e026400c81c3027204ac092854d009900a60148e49003200540e1867317a60d1417685731a2201044f987b30f721eec26584d113de1c3439387870d4a248c3fd834b1312393c0ce8197034601ac36c83591032028c39b829f012e051c05b8115010f0a040434029803204c40148ece826300640e18345002a34443d980398caa037a014c4ff1749004e01c8013095a1c3c38c80bd003e2994014872c80d7126403581310339058e144833b198502c605881ba82bf08bc020816482bb177431782350cc900960118025145a1fba08ac47100ee139c08a840b098504fe3d980011202127c09f415b8fa225e446240df93de333c09f40538142235449187fb11d6037c14384e500a60ae41b6870f147a062c5c6854a82b3287c2148305162e2ca20aac0dd0ee201e209fc13f11a9054e03f84a9015d052625780c0828b036405740df8ff6037a07fc0ff015d050e2518078827f02bc00088fe814f056425e4007800e029a09cc007085504de00381e8826b001c0bc412d800e2d92095c0071cf50496003823c823b001c7c54113800e3b02087c0070291042e0038142820b001c09b40e9800e379206ec0071bb9035e00388168033001c00c40d5800e2582068c00711f1033600380cc819f001c47140c1800e22c2057c007125d0266003895a8123001c4b4407f800e247a03cc0071279018e003895280bb001c4654055800e2432026c0070f623ae402e40418bb6133c55b403389ca1ecc3d889ef13b610d41a5866505be02bc1fe402993b60db451e8679140a056c2468218803f0db40a2400f800e007c04d80b900520524037800f036a001c06680bb002a132c04d80ab0a26175433187c709b62804555829b0242054c17580b3031e2e92007c007019a02ec00a84cb0156144c2ea80b917c6198c1d787c70f921f3426d8a950f3e28040d0800f029e0d0465f828d16c609f400b816f021e04e2014c029036a007c05d80b905d202441758121019602cc0e280408053001c00f80cd013602e42ea80bb0052005426586630f8211ac328818d01f21afa014c007003e00a40928177035e02ec05c809b019a00cc3e387c10e1e053c0268021018a018c156404d800e1c3c3af80fd0a8e033423585e1009a02cc13480f702a2042a026c4cb08d602fc1c5852d090900ce003898b019900a6003801f01fa026c06685d5017602e408f80290e5e1e6c3e9814f1316319c3e381a10352)) (q (ReplayFast.packedGroup 6 0x334003c0070caa0062002c00500510006034800080ab05cc00040538ece0002022c221000101061088000807f1f74000403d9f02000201dc741000100e64418000806f33ac000400f801e0bf201ac2b5000100a600780c2804b0d3c0004023837a0002010c2ff0001004e1858000800f0004003801900463a6c028801300d2012a009c001001e009400380231d3607dc00c8015004215f42ea803302da03bc3e387c90f820fac17c801309b62a543cf87e3113e228c28985df14021dec5b1846b075e05040938038804b008c00382f90181008e00c8007004600040128767006a00a40848006806b00040128767003201a45a840299b1e001a012c019000e0094011c96f004612a4709801d05ee22ea012c007004a3a140038025005207dc00c801507d600dc11c85d500661f1c3e487c109b62a54505879f1fde00d404984ff047600ec235817d01a600f417088f2807b003c2ea8a010a261dec5b185df075e046c01cc6e30ea600fc0d54025800204ec5a880010276038c0008019044201bc09d80151b1200943e387c90f82136c54a87930efa391c000813b1b120cd400c82211c92005405082b703ee050404385d51c420a5c3288dc1133e214c0408407045100966768024806f0b84063403585c20812014c2e101a1008e17b88bc80430be4454401385f222aa003c02301c6008c0a98001002600a401181530046038c011806312ea1ec44c880550026001c01080d1051e0274015c0ef00010086010807f0286000403f82a10fba0522010c09501c5001e01181530046024402a8013000e164401080d101d20a3c07f83dd0f4e300a010c0010042004c0038023012200ac02e87d10f62276c10d81548043008c0098007015e02442a3803501d200dc010814c806f334c02c80d4806b0004009800700460244015805900ba03543e887b113b6037466940078046024402a801300c625d43d889db132200d400380d101d2263454887710be2071c0788078800f00d4011806312ea1ec44ed87b30122015400980af08d6001c05680e2800f1e3c03180d5023a001c669831d0e6d00d601180130042038a011c0350046004c00c801500721ecc4f780330ca200da019c0330cc500e600086430ad23dfc0b68b51077606f402740378b8e078a01ac023005a05dc32187b313de3b74265802503d5008e00c80150ca200dc01180350f6627bc70a84cb125635dc47f40238002004c011876701dd00de0008013004600a60ab80ee8047004c00c8015004606bc101803709963b7c01c40238052028c4138019002a008c55b812d09961fec01e40298002028c00c801302e6088432187b300820c0401440418002028c413801902e6190c3d989ef194e00640098095094d00f60c388fe8073190c10189751c8900de2cc81e0805327bc4138ca7005100ce2658f968053000448488b9120a160c11340138026051400980e30026054c00080190026026402a8015003a034414780af12f2041423587b30ece1cdc28980628027004c0b6801316a2004c2168019002a190c3d989ef0052132c75940298002006427f8013085a190c3dd86a50f721e7c3d989ef1f4e00cc09d88bc8027004c0258001003200540098029006e01a42cf8fa7099600e43e38a0b12f23b1a01cc0011f0a198a01bc01909fe00545bf815b0f661ee43dd89ef0f3e1a9401984cb095a044a019c019002a161c02089290ff623fc653833505022bac611806b072e131c6048c728027000401480190ece004c01a87b313de00546c48ced0ca204da009c00100521d9c07a83eb0032005400e815b0f6627bc0198ced002624a2019c15b0f7227dc3d989ef120e1fcc47f88e7117215cc0308cb5151a0744041819d008900a600c801500de190c3d989ef1dba132c47f80259dc2249a011c64313e2361a00fc9fd000100760708000802722f44758df51329003e14c80018052004c05c800100320ba409081b505d602cc4db800e8003004c03680fd0caa003c2928013003a03dc014806d01fa005405c80cd0a8e040c00083610e2e1cbc5c580bb0996271462482550fd10076009806d01fa195404f800f002601b407e8015019a053c05c811f0052040c14480010e5e1e6c15780bb08d6333c26580eb0f8e1f040b189c50e1e1a9c05f8117016626dc0908281066e0e5c0ba86d70db20774083819d088e112c2ed8c4e802700a4009801d036a2dcc135826901c9007600988d5181a004c014801d0b0a234c46a8587116a024c744401d8c861ec44ed87bb0d4a004c00e88b500461ee43cf8659003d008e009825711ca033c1d28e971c2e19d46a7401f8026095c0678cf917be1ed200ec01304ae239432187b113b604f43dc879f0f6627bc505800f019e1fac00e88d703220b7c0f9801f202a096c46a401f8026095c47282df019e1fac0148fa30be219e40ae88d5196a09ba00ec0290026095c007859311ca190c3d889db027a1eec35280cf0fd6121c00e90150cf201f46738a050cf617c47ba822b0cda34b40a5815f04ed0076009825711ca00a47d1803d0be23a5a009c01301c6004c05780e7002602bc014800f02ae0362009c013003e342c32a82ed068a004c00f801d1a16005401287170e5e08141438029001e19446e085c7197e008c5a587c10d4e2f4c3e386c30a42148c019870f0a4a151c29c828a8067) (ReplayFast.packedGroup 5 0x32c2ba80bb001a03dc07e81510bf619e43ea87d30ebe2a544f7872703a601840cb81a306b208fc362801f099612ac0028484803f001c014805904d9003e003802900ba02ec0048525001a03dc05583eb003e09b4080800f0a36048402980b300a2000c00a846b0996082c331829305221f1c3e487cd0ebe1e4c352812310a6101c2018201044604442428ce7014a05c2001c029000e02ac08085f304da02ec00680fd02a2000c52281030996093200fc01f000e00a400686590265008600380ab001a03dc09081d10112023c07e81510bf601cc79e401f8012007c2e18651003b00a400380ab01fa17ec65c86590205003e0148007020209b4006807101ed002602e80070052003407b80ab0136043c03785d50a26005400783170176132c1058be30cc60a4c14883af076e1f1c3e487c1042a002454a879f0f26094438487070e9e2d8c00b801b081617cc6a0804c803700a4265846b014e1fc2007c00700520174087801501361754037800d01ee02ac08180751dc20cd41b08d47010e1f1c3e487c11c42136c54a879f0d4e26fc5b1831f030207fa006c0190caa00a40038019002a0034065800f0156040c05d8ced0f8e1f2454a879f0146040411885b3018a0004090400d800e00a400d80150176132c01086630f921e7c00780ab003a04042d9812100a6003402540218052001c136801d8ca2006e0148007001e02ac07e85fb0176006c65c8103003a0484799879b0f3227bc4ed808f0052017400380ab0bf619e465a8c25005e09bc1ce80590201007602980630095006e0038029017602ac07e85fb07d6003c13685dd008204840478659000e00a402e828101fa040c09a833506ce2b6426a80650fae1f6436c879f0d4a016c1c7839300ee0dea007c0070156026c087806f0a2600540078011800e00a404d80bb02ce03ea007c02900ba001c087801500220314238800f024202ac04d85130baa01bc32a81031dc20cd400d80870f8e1f243e08e21052e0a5426d879f0e1211e43e7841d001602ea008c0070052003c090808d021e0054055809b0a261754037801d009202ec265866317c61f241d4879f1f6e1002007c007021e00340258029000e01740878015001a03142388037004207dc1f580ab0136144c2ea806f056e03d432a8047020600cc05d805f066a006c04387c90f821f340088e21075e0edc14b82950f3e1c2408d86a50872002c38f8057001e009a006c0370042094c1c4800c806f0e1c01b4069800e00a40c6810300ea31fc13040658052017426984d50339018e010847d1346094a00dc0291c4e329a001c007005203f400d800319710176003811e8053))) (q (q (ReplayFast.packedGroup 4 0x1c0c3ab812e801f006432a802d001200a400380190006028c00780c508e2002c0818d2f02420114034401182ee004200ac019012a000a005c0a3001a00640048029000e00b402e8005031a026c2f885f70bf202ec23584cb06f21f1c3e084db0ebe1d8c38481950196002c2b481af00aa03dc00e80c500ce01d4148829300260ebc0cc8031002a005a009c0a3005200340038009005a000c05d809b032a032c265846b031a14d4242819b005602d40098047006a083c109802503ca0a0a00ec003025206ba005c00d001200a40518019000e00b404d80bb031a132c5f183790f8e136c62f85cf032a032c3e087090bf2082c00780c50caa002a00ac24707a6006a005c0190006017401680070306040c03a8297008a002c0d28120801f00b4014800d0146006400180070176132c1bc87c709b6026c0ca8095019500360518007020100260518029000e09b2002c547000700a4003800d0006007400486550265000e0038029000a02ac00780cb0aea02ec08080030be6005426586631a0a0aec3e34009800e00a40048023000a02ec00e801508d6132c33187c70ebe007c0098039054600ea00fc00f02d9007600e80058052001c00680050266195401040058052001c1368651000e017401480090b86008c2a283a90bb617742e380ab001e) (ReplayFast.packedGroup 3 0x81a007c007013e006432a802d001a00240148007001e0054062800b0176132c56787c70e32040c00880f71a5e29c40908053016500460048029005a001c007800b0176132c0208eef0241003e00c86550006001c014800900ba0034016800b0be2300c05d84cb159e1f0438487c90f26040c007807500ce148c2d685af00361fc408c81b2801f0064001800b0b2217c42af83db0c1a021401e802a8017001c01680a300160634008400b8032028c0148007001a0174004802d0016063404d83eb001e15a40d7805501ee02ec265820b06f201d414782910f8e1f2426d875f0f3e1e4c00989b5156a0ebc1db84050062)) (q (ReplayFast.packedGroup 2 0x32c0058acf0f921e7c00080bb150e048425580ed016202ca000c00d00520024003800300222b3c007800b0be217dc2fc800101ee05a409085930046403c4dc4001800600640148007000a1f3435287c70df2003c065800b056e00041508121007e0cd414080b30b6e010c17a8365067d0046014802d000e) (q (ReplayFast.packedGroup 1 0x2001c003000e003c065800b0ad2162409080230176013c24e8fff0189000600381030002031400782a68003002400680290032000c0038011001e) (ReplayFast.packedGroup 0 0xc80030caa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477709 : (runProg 6 (evenMask 217) (s2477709,get4 s2477709 0) p2477709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h61 h106 h112 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477709 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3920,(R u1 Z10 1),(R u1 Z10 1)⟩,Z976,(R Z1851 u108 108),(R u56 Z2814 56)⟩,⟨⟨(R u71 Z308 71),Z4001,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u56 (R u32 Z1181 32) 56),(R u44 Z2130 44),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z561,Z4080,Z561,Z561⟩,Z1404,(R u112 Z2415 112),Z3519⟩,⟨(R u1 Z798 1),Z1560,(R u56 Z2660 56),Z3784⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3943,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1041,(R u6 Z1921 6),(R Z2857 u120 120)⟩,⟨⟨(R u1 Z370 1),Z4020,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1292 u58 58),(R u44 Z2227 44),Z3333⟩,⟨⟨Z613,Z4112,Z613,Z613⟩,(R Z1451 u61 61),(R u57 Z2505 57),Z3589⟩,⟨Z854,(R u65 Z1670 65),Z2693,Z3830⟩⟩,⟨⟨⟨Z141,Z3961,Z141,Z141⟩,(R u70 Z1089 70),(R u7 Z1968 7),Z3052⟩,⟨⟨Z440,Z4039,Z440,Z440⟩,(R Z1347 u59 59),(R Z2301 u61 61),Z3390⟩,⟨⟨(R u70 Z673 70),Z4133,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1492 32),(R Z2590 u113 113),Z3644⟩,⟨Z892,(R Z1741 u106 106),(R Z2749 u113 113),Z3873⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3981,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),(R u56 Z2023 56),Z3178⟩,⟨⟨Z504,Z4060,Z504,Z504⟩,(R u32 Z1382 32),Z2382,Z3483⟩,⟨⟨(R u71 Z720 71),Z4160,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1535 32),(R (R Z2642 u113 113) u123 123),Z3716⟩,⟨Z928,Z1786,Z2771,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3926,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z990,(R Z1874 u5 5),Z2819⟩,⟨⟨(R u71 Z312 71),Z4005,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1223 57),(R u44 Z2174 44),(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨(R Z579 u108 108),Z4085,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1411,(R u128 (R u112 Z2464 112) 128),Z3531⟩,⟨(R u1 Z806 1),Z1579,(R u56 Z2666 56),Z3792⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3947,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1055 u69 69),Z1926,(R u56 Z2866 56)⟩,⟨⟨(R u1 Z386 1),Z4025,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1306,(R u44 Z2237 44),Z3352⟩,⟨⟨(R u6 Z638 6),(R Z4117 u106 106),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u125 Z1474 125),Z2545,Z3606⟩,⟨Z863,Z1693,Z2700,Z3837⟩⟩,⟨⟨⟨Z188,Z3967,Z188,Z188⟩,(R u70 Z1102 70),(R u7 Z1976 7),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z453,Z4045,Z453,Z453⟩,(R (R Z1370 u89 89) u123 123),Z2334,Z3424⟩,⟨⟨Z682,Z4138,Z682,Z682⟩,(R u32 Z1497 32),Z2598,Z3663⟩,⟨Z900,Z1752,(R u56 Z2756 56),Z3877⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3985,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),(R u57 Z2067 57),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z513,Z4065,Z513,Z513⟩,(R u32 Z1386 32),Z2396,Z3495⟩,⟨⟨(R u71 Z730 71),Z4167,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1539 32),Z2647,Z3735⟩,⟨Z935,Z1798,Z2786,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1002,(R Z1900 u69 69),Z2824⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4011,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1231 57),Z2214,Z3318⟩,⟨⟨Z587,(R Z4102 u106 106),Z587,Z587⟩,Z1421,(R u112 (R Z2483 u108 108) 112),Z3568⟩,⟨Z814,(R (R u32 Z1610 32) u64 64),Z2676,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3951,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1067 6),(R u70 Z1947 70),(R u56 Z2882 56)⟩,⟨⟨(R u65 Z405 65),Z4030,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1319 u89 89) u122 122),Z2276,Z3376⟩,⟨⟨(R u6 Z648 6),(R Z4122 u106 106),(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1483 32),(R Z2563 u58 58),Z3616⟩,⟨Z873,Z1704,Z2719,Z3858⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3973,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1116 7),(R u71 Z1997 71),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z474,Z4049,Z474,Z474⟩,(R (R Z1374 u89 89) u123 123),Z2339,Z3445⟩,⟨⟨(R u7 Z694 7),Z4150,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1514,(R Z2616 u59 59),Z3675⟩,⟨Z907,Z1768,Z2760,Z3881⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3991,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1156 71),(R u57 Z2076 57),(R u128 Z3199 128)⟩,⟨⟨Z525,Z4070,Z525,Z525⟩,Z1390,(R Z2404 u48 48),Z3501⟩,⟨(R u32 Z745 32),(R u32 Z1544 32),Z2651,Z3756⟩,⟨Z945,(R u44 Z1810 44),Z2806,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R u6 Z1914 6),Z2850⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4015,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1269,(R (R Z2221 u108 108) u123 123),Z3325⟩,⟨⟨Z599,Z4107,Z599,Z599⟩,Z1430,(R u57 Z2497 57),Z3575⟩,⟨(R (R Z840 u89 89) u113 113),(R u1 Z1644 1),Z2683,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3957 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1074 6),Z1958,(R u57 Z2926 57)⟩,⟨⟨Z425,Z4034,Z425,Z425⟩,Z1333,Z2291,Z3384⟩,⟨⟨Z656,Z4127,Z656,Z656⟩,Z1487,Z2580,Z3623⟩,⟨Z882,Z1715,(R Z2725 u61 61),Z3862⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3977,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1124 7),(R u71 Z2004 71),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z490,Z4054,Z490,Z490⟩,Z1378,(R u112 Z2357 112),Z3470⟩,⟨⟨(R u7 Z701 7),Z4155,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1530 u96 96),Z2627,Z3696⟩,⟨Z921,Z1777,(R u56 Z2766 56),Z3886⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3995,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u56 Z1170 56),(R u57 Z2083 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z532,Z4075,Z532,Z532⟩,(R u32 Z1394 32),(R u112 Z2411 112),Z3510⟩,⟨(R u112 Z772 112),Z1549,Z2656,Z3776⟩,⟨Z952,(R Z1846 u108 108),(R u56 Z2810 56),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3921,(R u1 Z15 1),(R u1 Z15 1)⟩,Z977,Z1860,(R u56 Z2815 56)⟩,⟨⟨(R u71 Z309 71),Z4002,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1213 u96 96) u120 120),(R u44 Z2132 44),(R u128 (R u125 Z3240 125) 128)⟩,⟨⟨(R Z575 u108 108),Z4081,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1405,Z2425,Z3521⟩,⟨(R u1 Z800 1),Z1571,Z2662,Z3786⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3944,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1043,(R u6 Z1923 6),(R u56 Z2860 56)⟩,⟨⟨(R u1 Z373 1),(R Z4021 u106 106),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1293 u58 58),(R u44 Z2231 44),Z3335⟩,⟨⟨(R Z628 u69 69),(R Z4113 u106 106),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1452 u61 61),(R u57 Z2506 57),Z3591⟩,⟨Z856,(R u65 Z1673 65),(R Z2695 u120 120),Z3832⟩⟩,⟨⟨⟨Z161,Z3962,Z161,Z161⟩,(R u70 Z1091 70),(R u7 Z1971 7),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z442,Z4041,Z442,Z442⟩,(R Z1348 u59 59),(R Z2302 u61 61),Z3405⟩,⟨⟨(R u70 Z676 70),Z4134,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1493 32),(R (R Z2591 u113 113) u122 122),Z3649⟩,⟨Z894,(R Z1744 u106 106),Z2753,Z3874⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3982,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1142 71),(R Z2033 u48 48),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z506,Z4061,Z506,Z506⟩,Z1383,Z2393,Z3488⟩,⟨⟨(R u71 Z723 71),Z4161,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1536 32),(R Z2643 u113 113),Z3719⟩,⟨Z929,Z1789,Z2778,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,(R Z1875 u5 5),Z2820⟩,⟨⟨(R u71 Z313 71),Z4006,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1225 57),(R u44 Z2175 44),(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨Z580,Z4087,Z580,Z580⟩,Z1415,(R u128 (R u112 Z2469 112) 128),Z3563⟩,⟨(R u1 Z808 1),(R Z1584 u96 96),Z2667,Z3793⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3948,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1057,(R u70 Z1938 70),(R u56 Z2872 56)⟩,⟨⟨Z391,Z4026,Z391,Z391⟩,Z1309,(R u44 Z2238 44),Z3372⟩,⟨⟨(R u6 Z642 6),(R Z4118 u106 106),(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1475 u89 89),Z2548,Z3613⟩,⟨Z866,Z1698,Z2707,Z3839⟩⟩,⟨⟨⟨Z189,Z3968,Z189,Z189⟩,(R u70 Z1103 70),(R u7 Z1978 7),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z459,Z4046,Z459,Z459⟩,(R (R Z1371 u89 89) u123 123),Z2335,Z3425⟩,⟨⟨Z686,Z4139,Z686,Z686⟩,Z1499,Z2607,Z3665⟩,⟨Z902,Z1754,(R u56 Z2757 56),Z3878⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3986,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),(R u57 Z2070 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z516,(R Z4066 u106 106),Z516,Z516⟩,(R u32 Z1387 32),Z2398,Z3496⟩,⟨(R u71 Z732 71),(R u32 Z1540 32),(R u56 Z2648 56),Z3739⟩,⟨Z937,Z1799,Z2796,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1003,(R Z1901 u69 69),Z2844⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4012,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1232 57),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3319⟩,⟨⟨Z590,Z4103,Z590,Z590⟩,(R Z1422 u96 96),(R u57 Z2490 57),Z3570⟩,⟨(R u65 Z821 65),(R (R u32 Z1611 32) u64 64),Z2677,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3952,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1069 6),(R u70 Z1949 70),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4031,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1320 u89 89) u122 122),Z2278,Z3378⟩,⟨⟨(R u6 Z650 6),Z4123,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1484 32),(R Z2565 u58 58),Z3617⟩,⟨Z875,Z1705,(R Z2721 u61 61),Z3859⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3974,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1118 7),(R u71 Z2000 71),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z477,Z4051,Z477,Z477⟩,Z1375,Z2346,Z3446⟩,⟨⟨(R u7 Z695 7),Z4151,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1525,(R Z2618 u59 59),Z3689⟩,⟨Z913,Z1769,Z2762,Z3882⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3992,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1158,(R u57 Z2078 57),Z3211⟩,⟨⟨Z526,Z4071,Z526,Z526⟩,Z1391,(R Z2407 u48 48),Z3505⟩,⟨(R u32 Z751 32),Z1545,(R u56 Z2652 56),Z3757⟩,⟨Z947,(R u44 Z1817 44),(R u56 Z2807 56),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3937,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1022,(R u6 Z1915 6),(R Z2853 u120 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4016,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1271,(R (R Z2222 u105 105) u123 123),Z3327⟩,⟨⟨(R Z601 u5 5),Z4108,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1433,(R u57 Z2499 57),Z3577⟩,⟨Z845,(R u1 Z1647 1),Z2687,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3958 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1076 6),(R u7 Z1962 7),(R u57 Z2927 57)⟩,⟨⟨Z428,Z4036,Z428,Z428⟩,(R Z1344 u59 59),Z2294,Z3385⟩,⟨⟨(R u70 Z664 70),Z4129,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,Z2583,Z3627⟩,⟨Z884,Z1716,(R Z2726 u61 61),Z3864⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3978,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1126 7),Z2011,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z493,Z4056,Z493,Z493⟩,Z1379,(R u112 Z2358 112),Z3471⟩,⟨⟨(R u7 Z704 7),Z4156,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1531 u96 96),Z2630,Z3707⟩,⟨Z924,Z1778,(R u56 Z2767 56),Z3895⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3996,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u56 (R u32 Z1172 32) 56),Z2124,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u44 Z534 44),Z4076,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1395,(R u112 Z2412 112),Z3512⟩,⟨(R u112 Z778 112),Z1550,Z2657,Z3778⟩,⟨Z972,(R Z1847 u108 108),(R u56 Z2811 56),(R Z3917 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3922,(R u1 Z16 1),(R u1 Z16 1)⟩,Z979,Z1866,Z2817⟩,⟨⟨(R u71 Z310 71),Z4003,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1215 u96 96) u120 120),(R Z2142 u58 58),(R u128 Z3247 128)⟩,⟨⟨(R Z577 u108 108),Z4083,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1409,Z2427,Z3522⟩,⟨(R u1 Z802 1),Z1572,(R u56 Z2664 56),Z3787⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3945,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1051 u69 69),(R u6 Z1924 6),(R u56 Z2862 56)⟩,⟨⟨(R u1 Z376 1),Z4022,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1294 u58 58),(R u44 Z2232 44),Z3339⟩,⟨⟨Z633,(R Z4114 u106 106),Z633,Z633⟩,(R Z1453 u61 61),Z2541,Z3593⟩,⟨Z858,(R u65 Z1679 65),(R Z2696 u120 120),Z3833⟩⟩,⟨⟨⟨Z163,Z3965,Z163,Z163⟩,(R u70 Z1095 70),(R u7 Z1973 7),(R u128 Z3096 128)⟩,⟨⟨Z443,Z4042,Z443,Z443⟩,Z1354,(R Z2324 u105 105),Z3415⟩,⟨⟨(R u70 Z677 70),Z4135,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1494 32),(R (R Z2592 u113 113) u122 122),Z3651⟩,⟨Z896,Z1746,(R u56 Z2754 56),Z3875⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3983,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1144 71),(R u112 Z2048 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z507,Z4062,Z507,Z507⟩,Z1384,Z2394,Z3489⟩,⟨⟨(R u71 Z727 71),Z4165,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1537 32),(R (R Z2644 u113 113) u123 123),Z3721⟩,⟨Z931,Z1794,Z2784,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3928,(R u65 Z22 65),(R u65 Z22 65)⟩,Z998,(R Z1876 u5 5),Z2821⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4009,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1226 57),(R u44 Z2177 44),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩,⟨⟨Z583,Z4088,Z583,Z583⟩,Z1416,(R u112 Z2470 112),Z3564⟩,⟨(R u1 Z809 1),(R u32 Z1589 32),Z2671,Z3801⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3949,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1060 6),(R u70 Z1941 70),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4027,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1317 u89 89) u122 122),(R u44 Z2239 44),Z3373⟩,⟨⟨(R u6 Z644 6),(R Z4120 u106 106),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,Z2557,Z3614⟩,⟨Z868,Z1699,Z2712,Z3841⟩⟩,⟨⟨⟨Z190,Z3969,Z190,Z190⟩,Z1110,(R u71 Z1988 71),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R Z469 u106 106),Z4047,(R Z469 u106 106),(R Z469 u106 106)⟩,(R (R Z1372 u89 89) u123 123),Z2336,Z3441⟩,⟨⟨(R u7 Z688 7),Z4147,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1500,Z2610,Z3668⟩,⟨Z903,Z1760,Z2758,Z3879⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3987,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),(R u57 Z2072 57),(R u128 (R u125 Z3187 125) 128)⟩,⟨⟨Z519,Z4067,Z519,Z519⟩,(R u32 Z1388 32),Z2399,Z3498⟩,⟨Z739,(R u32 Z1541 32),Z2649,Z3746⟩,⟨Z939,Z1800,Z2797,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3934,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1004,(R u6 Z1909 6),Z2845⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4013,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1234 57),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3320⟩,⟨⟨Z593,Z4104,Z593,Z593⟩,(R Z1426 u96 96),(R u57 Z2493 57),Z3572⟩,⟨(R u65 Z824 65),(R (R u32 Z1612 32) u64 64),Z2681,Z3817⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1071 6),(R u70 Z1950 70),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z421,Z4032,Z421,Z421⟩,(R Z1321 u122 122),Z2280,Z3380⟩,⟨⟨(R u6 Z651 6),Z4125,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1485 32),(R Z2566 u58 58),Z3619⟩,⟨Z878,Z1707,(R Z2722 u61 61),Z3860⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3975,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1120 7),(R u71 Z2002 71),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z480,(R Z4052 u106 106),Z480,Z480⟩,(R u32 Z1376 32),Z2348,Z3458⟩,⟨⟨(R u7 Z697 7),Z4152,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1526,(R Z2619 u59 59),Z3690⟩,⟨Z916,Z1774,(R u56 Z2764 56),Z3883⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3993 u106 106),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u56 Z1167 56),(R u57 Z2080 57),Z3231⟩,⟨⟨Z527,Z4072,Z527,Z527⟩,(R u32 Z1392 32),(R u112 Z2409 112),Z3508⟩,⟨(R Z761 u48 48),Z1546,(R u56 Z2653 56),Z3763⟩,⟨Z950,Z1826,(R u56 Z2808 56),Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3938,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1025 u5 5),(R u6 Z1918 6),(R Z2854 u120 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4017,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1277,(R u44 Z2225 44),Z3328⟩,⟨⟨(R Z602 u5 5),Z4110,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1439,(R u57 Z2502 57),Z3579⟩,⟨Z847,(R u1 Z1653 1),Z2688,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3959,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1077 6),(R u7 Z1965 7),(R u57 Z2928 57)⟩,⟨⟨Z431,(R Z4037 u106 106),Z431,Z431⟩,(R Z1345 u59 59),(R Z2297 u61 61),Z3386⟩,⟨⟨(R u70 Z667 70),Z4130,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,(R (R Z2588 u113 113) u122 122),Z3633⟩,⟨Z886,Z1722,(R u125 Z2728 125),Z3866⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3979,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1127 7),(R u56 Z2014 56),(R u125 Z3155 125)⟩,⟨⟨Z496,Z4057,Z496,Z496⟩,(R u32 Z1380 32),(R u112 Z2359 112),Z3472⟩,⟨⟨(R u7 Z706 7),Z4157,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1533 u96 96),Z2639,Z3708⟩,⟨Z925,Z1780,(R u56 Z2768 56),Z3897⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3997,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u56 Z1176 56),Z2126,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u44 Z540 44),Z4078,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1399,(R u112 Z2413 112),Z3515⟩,⟨Z792,Z1552,(R u56 Z2658 56),Z3780⟩,⟨Z973,(R Z1849 u108 108),(R u56 Z2812 56),(R Z3918 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3925,(R u1 Z17 1),(R u1 Z17 1)⟩,Z981,Z1869,Z2818⟩,⟨⟨(R u71 Z311 71),Z4004,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1220 57),Z2170,(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R Z578 u108 108),Z4084,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1410,Z2434,Z3524⟩,⟨(R u1 Z804 1),Z1578,(R u56 Z2665 56),Z3789⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3946,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1053 u69 69),(R u6 Z1925 6),(R u56 Z2863 56)⟩,⟨⟨(R u1 Z379 1),Z4023,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1295 u58 58),(R u44 Z2233 44),Z3341⟩,⟨⟨(R u6 Z635 6),(R Z4116 u106 106),(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1454 u61 61),Z2542,Z3596⟩,⟨Z860,(R (R Z1687 u105 105) u113 113),(R Z2698 u120 120),Z3835⟩⟩,⟨⟨⟨Z187,Z3966,Z187,Z187⟩,(R u70 Z1100 70),(R u7 Z1974 7),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z450,Z4043,Z450,Z450⟩,Z1365,Z2329,Z3417⟩,⟨⟨(R u70 Z679 70),Z4137,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1496 32),Z2594,Z3661⟩,⟨Z898,Z1749,(R u56 Z2755 56),Z3876⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3984,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R Z2060 u120 120),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z510,Z4063,Z510,Z510⟩,Z1385,Z2395,Z3491⟩,⟨⟨(R u71 Z729 71),Z4166,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1538 32),(R (R Z2646 u113 113) u123 123),Z3733⟩,⟨Z933,Z1795,Z2785,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3929,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1001,Z1884,Z2823⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4010,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1229 57),(R Z2196 u59 59),Z3317⟩,⟨⟨Z584,Z4089,Z584,Z584⟩,Z1417,(R u128 (R u112 Z2471 112) 128),Z3566⟩,⟨(R u1 Z811 1),(R (R u32 Z1609 32) u64 64),Z2675,Z3803⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3950,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1063 6),(R u70 Z1944 70),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u65 Z399 65),Z4029,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1318 u89 89) u122 122),(R u44 Z2243 44),Z3375⟩,⟨⟨(R u6 Z647 6),(R Z4121 u106 106),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1482 32),(R Z2562 u58 58),Z3615⟩,⟨Z870,Z1701,Z2713,Z3854⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3970,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1113 7),(R u71 Z1994 71),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R Z472 u106 106),Z4048,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1373 u123 123),Z2337,Z3443⟩,⟨⟨(R u7 Z691 7),Z4148,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1512,(R Z2615 u59 59),Z3670⟩,⟨Z905,Z1763,Z2759,Z3880⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3988,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1155 71),(R u57 Z2074 57),(R u128 (R u125 Z3188 125) 128)⟩,⟨⟨Z521,Z4068,Z521,Z521⟩,Z1389,Z2401,Z3500⟩,⟨(R u32 Z742 32),(R u32 Z1543 32),Z2650,Z3754⟩,⟨Z942,(R u44 Z1804 44),(R Z2803 u120 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1013,(R u6 Z1912 6),Z2849⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4014,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1235 57),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3321⟩,⟨⟨Z596,Z4106,Z596,Z596⟩,Z1428,(R u57 Z2496 57),Z3574⟩,⟨(R u65 Z830 65),(R (R u32 Z1613 32) u64 64),Z2682,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3956,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1073 6),(R u70 Z1951 70),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z424,Z4033,Z424,Z424⟩,Z1322,Z2283,Z3382⟩,⟨⟨(R u6 Z653 6),Z4126,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,(R Z2567 u58 58),Z3620⟩,⟨Z880,Z1710,(R Z2724 u61 61),Z3861⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3976,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1122 7),(R u71 Z2003 71),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z484,Z4053,Z484,Z484⟩,Z1377,(R Z2351 u48 48),Z3469⟩,⟨⟨(R u7 Z700 7),Z4153,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1529 u96 96),(R Z2620 u59 59),Z3691⟩,⟨Z919,Z1775,(R u56 Z2765 56),Z3884⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3994 u106 106),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u32 Z1168 32),(R u57 Z2081 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z528,Z4074,Z528,Z528⟩,(R u32 Z1393 32),(R u112 Z2410 112),Z3509⟩,⟨(R u112 Z769 112),Z1547,(R u56 Z2654 56),Z3775⟩,⟨Z951,Z1829,(R u56 Z2809 56),Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,Z3942,Z35,Z35⟩,(R Z1027 u5 5),(R u6 Z1920 6),(R Z2856 u120 120)⟩,⟨⟨Z368,Z4018,Z368,Z368⟩,(R Z1291 u58 58),(R u44 Z2226 44),Z3331⟩,⟨⟨Z607,Z4111,Z607,Z607⟩,(R Z1450 u61 61),(R u57 Z2503 57),Z3581⟩,⟨Z849,Z1661,Z2689,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3960,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1079,(R u7 Z1967 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z437,Z4038,Z437,Z437⟩,(R Z1346 u59 59),(R Z2299 u61 61),Z3388⟩,⟨⟨(R u70 Z670 70),Z4131,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1491,(R (R Z2589 u113 113) u122 122),Z3641⟩,⟨Z889,Z1731,(R u125 Z2735 125),Z3868⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3980,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),(R u56 Z2017 56),Z3158⟩,⟨⟨Z503,Z4058,Z503,Z503⟩,(R u32 Z1381 32),(R Z2380 u106 106),Z3473⟩,⟨⟨(R u71 Z717 71),Z4159,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,(R (R Z2641 u113 113) u123 123),Z3710⟩,⟨Z926,Z1783,Z2770,Z3901⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3998,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u56 (R u32 Z1178 32) 56),(R u44 Z2128 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z559,(R Z4079 u106 106),Z559,Z559⟩,Z1403,(R u112 Z2414 112),Z3517⟩,⟨(R u1 Z795 1),Z1553,(R u56 Z2659 56),Z3783⟩,⟨Z974,(R Z1850 u108 108),(R u56 Z2813 56),Z3919⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477709 ok2477709)
