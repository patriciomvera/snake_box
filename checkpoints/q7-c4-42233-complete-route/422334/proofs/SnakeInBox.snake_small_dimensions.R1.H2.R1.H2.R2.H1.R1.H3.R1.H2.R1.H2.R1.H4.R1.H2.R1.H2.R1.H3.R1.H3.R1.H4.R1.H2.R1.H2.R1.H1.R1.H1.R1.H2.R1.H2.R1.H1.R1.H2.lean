import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1796740 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 516143) (lf 3219847) (lf 141841429446674)) (node (lf 1269787) (lf 981897982156300482) (lf 3285391) (lf 1269787)) (node (lf 1035927981128999074) (lf 14564384969) (lf 128656283091016) (lf 1035927981128999074)) (node (lf 101167217803412) (lf 128658297077922) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 647215) (lf 13624713411) (lf 3277083) (lf 647215)) (node (lf 14832345243) (lf 16040714443) (lf 3441021) (lf 14832345243)) (node (lf 102815948431523) (lf 12765561280206010400794) (lf 102815948431523) (lf 102815948431523)) (node (lf 3825655833) (lf 1630363545496281130) (lf 3825655833) (lf 3825655833))) (node (node (lf 46732801155093) (lf 1630279) (lf 3391803) (lf 46732801155093)) (node (lf 1318945) (lf 51132995624981) (lf 98967321215016) (lf 1318945)) (node (lf 15906218149) (lf 14832853205) (lf 15906218149) (lf 15906218149)) (node (lf 11584834534455804051498) (lf 909359) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 118209782161559) (lf 128107668906181) (lf 3359063) (lf 118209782161559)) (node (lf 99517413531813) (lf 122060287959238) (lf 128654940913716) (lf 99517413531813)) (node (lf 11879694508) (lf 122610245099727) (lf 11879694508) (lf 11879694508)) (node (lf 33539064504349) (lf 1908953) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 13020446866) (lf 105015911309487) (lf 3383707) (lf 13020446866)) (node (lf 120409073885339) (lf 14832738507) (lf 3457393) (lf 120409073885339)) (node (lf 128104447402149) (lf 1777877) (lf 126458065109076) (lf 128104447402149)) (node (lf 11437260579666835947558) (lf 15638257863) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 1695919) (lf 1663171) (lf 3211559) (lf 1695919)) (node (lf 4228128799) (lf 8781650092566125297862) (lf 3383707) (lf 4228128799)) (node (lf 129205167022243) (lf 122060556427466) (lf 129205167022243) (lf 129205167022243)) (node (lf 101717107974313) (lf 1071986469458493610) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 117108257235091) (lf 118211393167559) (lf 3375425) (lf 117108257235091)) (node (lf 2885984291) (lf 120960776315076) (lf 117659019165736) (lf 2885984291)) (node (lf 7449485359) (lf 121510733455517) (lf 7449485359) (lf 7449485359)) (node (lf 105016045559963) (lf 131407344877742) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 118209782210711) (lf 8560262142083443769480) (lf 3490135) (lf 118209782210711)) (node (lf 1368103) (lf 122060220711062) (lf 119858981978166) (lf 1368103)) (node (lf 3959857203) (lf 1827033) (lf 3959857203) (lf 3959857203)) (node (lf 499757) (lf 208914994790492) (lf 499757) (lf 499757)))) (node (node (node (lf 13423149193) (lf 105015844126878) (lf 3260685) (lf 13423149193)) (node (lf 837756402579759250) (lf 15906611405) (lf 3424627) (lf 837756402579759250)) (node (lf 8560081976655523119240) (lf 1777865) (lf 1785946) (lf 8560081976655523119240)) (node (lf 104465954168998) (lf 7047274569) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 10134659219) (lf 112713432342723) (lf 3375413) (lf 10134659219)) (node (lf 10805829783) (lf 14027432137) (lf 3539327) (lf 10805829783)) (node (lf 7315234859) (lf 122060489179290) (lf 7315234859) (lf 7315234859)) (node (lf 12416639145) (lf 892973) (lf 12416639145) (lf 12416639145))) (node (node (lf 117110136348821) (lf 963883583378350274) (lf 3547567) (lf 117110136348821)) (node (lf 1351843) (lf 990910679573102740) (lf 100067638165556) (lf 1351843)) (node (lf 12819226795) (lf 6376087639) (lf 12819226795) (lf 12819226795)) (node (lf 104466222637210) (lf 1657385142991847472) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 963870386419851410) (lf 58829979607107) (lf 3318163) (lf 963870386419851410)) (node (lf 10847144912193109418018) (lf 48934106505241) (lf 116560715481146) (lf 10847144912193109418018)) (node (lf 1482805) (lf 1810641) (lf 1482805) (lf 1482805)) (node (lf 103916332548268) (lf 25636487262) (lf 103916332548268) (lf 103916332548268)))) (node (node (node (lf 1679533) (lf 1441185969377509408) (lf 3211535) (lf 1679533)) (node (lf 6241394717) (lf 7449862223) (lf 3219847) (lf 6241394717)) (node (lf 10994520702001000833058) (lf 52233044189211) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1515577) (lf 15638257833) (lf 1515577) (lf 1515577))) (node (node (lf 1220629) (lf 112163609419970) (lf 3408183) (lf 1220629)) (node (lf 14966579355) (lf 5704933443) (lf 109961363914776) (lf 14966579355)) (node (lf 12684992683) (lf 6241869853) (lf 12684992683) (lf 12684992683)) (node (lf 12416622745) (lf 7449960551) (lf 12416622745) (lf 12416622745))) (node (node (lf 1237015) (lf 99135754527523827993837576) (lf 3342673) (lf 1237015)) (node (lf 29140078370853) (lf 12617969311018801217558) (lf 117659824472116) (lf 29140078370853)) (node (lf 8781505959783715651750) (lf 14967070927) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1548349) (lf 203417436438578) (lf 1548349) (lf 1548349))) (node (node (lf 101715094462601) (lf 129207314784459) (lf 3424615) (lf 101715094462601)) (node (lf 127005875314855) (lf 14564384981) (lf 117661166649416) (lf 127005875314855)) (node (lf 103916265447573) (lf 1892547) (lf 103916265447573) (lf 103916265447573)) (node (lf 1564735) (lf 210014103650366) (lf 1564735) (lf 1564735))))) (node (node (node (node (lf 1335443) (lf 516127) (lf 3227907) (lf 1335443)) (node (lf 10404224882845128286226) (lf 1053955576194228418) (lf 3375473) (lf 10404224882845128286226)) (node (lf 26940786663461) (lf 119311441666201) (lf 117661971955796) (lf 26940786663461)) (node (lf 103366241058964) (lf 1612349146718330950) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 148439304618014) (lf 1614019) (lf 3178785) (lf 148439304618014)) (node (lf 14832378013) (lf 14966972615) (lf 3473789) (lf 14832378013)) (node (lf 129205167038635) (lf 122610379350171) (lf 129205167038635) (lf 129205167038635)) (node (lf 3825639465) (lf 16040943819) (lf 3825639465) (lf 3825639465))) (node (node (lf 46732801187861) (lf 56630687899719) (lf 3440955) (lf 46732801187861)) (node (lf 1297054836638056472) (lf 102762974726248130400632900) (lf 100066832859176) (lf 1297054836638056472)) (node (lf 15906349229) (lf 14832853197) (lf 15906349229) (lf 15906349229)) (node (lf 11584834534455804051482) (lf 7449960551) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 100615985488019) (lf 128106595131529) (lf 3408215) (lf 100615985488019)) (node (lf 94569275629730) (lf 122060287959190) (lf 102266795671606) (lf 94569275629730)) (node (lf 11879694504) (lf 122610245099679) (lf 11879694504) (lf 11879694504)) (node (lf 4094124085) (lf 1908921) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 40134926082057) (lf 105015911309471) (lf 3178765) (lf 40134926082057)) (node (lf 120407194820755) (lf 14027432133) (lf 3482023) (lf 120407194820755)) (node (lf 128104447402121) (lf 14564368537) (lf 128657088397396) (lf 128104447402121)) (node (lf 11437260579666835947542) (lf 15638257831) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 13825851550) (lf 1613893) (lf 3424553) (lf 13825851550)) (node (lf 6375612447) (lf 1712209) (lf 3408255) (lf 6375612447)) (node (lf 837765199746654370) (lf 122060556427418) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 101717107974297) (lf 1941613) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 117108525670547) (lf 127008023060679) (lf 3408193) (lf 117108525670547)) (node (lf 3422904355) (lf 120960776315028) (lf 119858042454056) (lf 3422904355)) (node (lf 11879702699) (lf 14832804045) (lf 11879702699) (lf 11879702699)) (node (lf 103916399583387) (lf 131407344681134) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 819742003801809042) (lf 8560262142083443753096) (lf 3359067) (lf 819742003801809042)) (node (lf 56628540153895) (lf 1777753) (lf 1490998) (lf 56628540153895)) (node (lf 3959873587) (lf 1827025) (lf 3959873587) (lf 3959873587)) (node (lf 499741) (lf 208914994790460) (lf 499741) (lf 499741)))) (node (node (node (lf 147339658756124) (lf 105015575691422) (lf 3293453) (lf 147339658756124)) (node (lf 981871590655615122) (lf 8707854109071898132676) (lf 3252619) (lf 981871590655615122)) (node (lf 8560118005452542083208) (lf 1777817) (lf 1884262) (lf 8560118005452542083208)) (node (lf 104465954168982) (lf 7047274537) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 10403094675) (lf 117111478853827) (lf 3391797) (lf 10403094675)) (node (lf 12819112095) (lf 114912791199944) (lf 92369177608216) (lf 12819112095)) (node (lf 7315267629) (lf 1810525) (lf 7315267629) (lf 7315267629)) (node (lf 12416639129) (lf 15906717900) (lf 12416639129) (lf 12416639129))) (node (node (lf 810733705035423890) (lf 1035941177416278210) (lf 3375433) (lf 810733705035423890)) (node (lf 1368227) (lf 1761367) (lf 102266661453876) (lf 1368227)) (node (lf 16040452267) (lf 6376087631) (lf 16040452267) (lf 16040452267)) (node (lf 855787295844155546) (lf 958547) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 1253401) (lf 12175256455500821782594) (lf 3514795) (lf 1253401)) (node (lf 100616656707747) (lf 48933972287513) (lf 117660227125306) (lf 100616656707747)) (node (lf 93091568025198314593337380) (lf 1810593) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103916332548252) (lf 25636487230) (lf 103916332548252) (lf 103916332548252)))) (node (node (node (lf 13691617436) (lf 1597507) (lf 3260687) (lf 13691617436)) (node (lf 6241361941) (lf 14027448519) (lf 3375485) (lf 6241361941)) (node (lf 10994736874783114616866) (lf 51133398212635) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 3825655861) (lf 15638012073) (lf 3825655861) (lf 3825655861))) (node (node (lf 46730922074131) (lf 116561655931074) (lf 3424567) (lf 46730922074131)) (node (lf 12819095703) (lf 5704933395) (lf 117657945423896) (lf 12819095703)) (node (lf 11879686309) (lf 6241820749) (lf 11879686309) (lf 11879686309)) (node (lf 12416524441) (lf 909419) (lf 12416524441) (lf 12416524441))) (node (node (lf 47832447000599) (lf 128106595147973) (lf 3375445) (lf 47832447000599)) (node (lf 1315075283132653602) (lf 12617996333166656798742) (lf 119858847760436) (lf 1315075283132653602)) (node (lf 401453) (lf 14967070879) (lf 401453) (lf 401453)) (node (lf 4094124085) (lf 958549) (lf 4094124085) (lf 4094124085))) (node (node (lf 7969822186296669536392) (lf 120410416439491) (lf 3457383) (lf 7969822186296669536392)) (node (lf 100617059360931) (lf 119311441764505) (lf 119860189937736) (lf 100617059360931)) (node (lf 103915996881045) (lf 1892515) (lf 103915996881045) (lf 103915996881045)) (node (lf 4228341815) (lf 3162371) (lf 4228341815) (lf 4228341815))))) (node (node (node (node (lf 1597587) (lf 4228341815) (lf 3449251) (lf 1597587)) (node (lf 10404368998033204142098) (lf 7315628109) (lf 3408241) (lf 10404368998033204142098)) (node (lf 89464347826477860678582280) (lf 14564384921) (lf 119860995244116) (lf 89464347826477860678582280)) (node (lf 846777897163456660) (lf 1612349146718330918) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 1433759) (lf 13624729795) (lf 3227941) (lf 1433759)) (node (lf 12684861589) (lf 16040714439) (lf 3539325) (lf 12684861589)) (node (lf 102816082649251) (lf 121510733373595) (lf 102816082649251) (lf 102816082649251)) (node (lf 3825639449) (lf 16040943787) (lf 3825639449) (lf 3825639449))) (node (node (lf 10182981046451145187346) (lf 113812943986883) (lf 3522875) (lf 10182981046451145187346)) (node (lf 88521290514584) (lf 102762974726248130400632852) (lf 109962437656616) (lf 88521290514584)) (node (lf 8707709976289488486564) (lf 14832853149) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 11584834534455803985946) (lf 7449927759) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 118208171532435) (lf 7969930299079227113608) (lf 3424599) (lf 118208171532435)) (node (lf 98967322140834) (lf 118761685827734) (lf 109963377180726) (lf 98967322140834)) (node (lf 11879678120) (lf 1004422578034032798) (lf 11879678120) (lf 11879678120)) (node (lf 4094124077) (lf 1777849) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 11275534473) (lf 105015844192430) (lf 3195149) (lf 11275534473)) (node (lf 120409073901723) (lf 14832738501) (lf 3359091) (lf 120409073901723)) (node (lf 128104447385737) (lf 14564368585) (lf 1753174) (lf 128104447385737)) (node (lf 105015777091751) (lf 1071984270166769830) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 1204243) (lf 46734143692867) (lf 3195179) (lf 1204243)) (node (lf 6375596059) (lf 1513254010252525640) (lf 3441023) (lf 6375596059)) (node (lf 1053937981860438178) (lf 999920078253801626) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12416639157) (lf 893035) (lf 12416639157) (lf 12416639157))) (node (node (lf 117110136283283) (lf 118211393151171) (lf 3440961) (lf 117110136283283)) (node (lf 11208532131) (lf 118761551593620) (lf 1376296) (lf 11208532131)) (node (lf 12819243183) (lf 14832803997) (lf 12819243183) (lf 12819243183)) (node (lf 105015911211163) (lf 1657385143260479536) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 963857191877664914) (lf 1663051) (lf 3391835) (lf 963857191877664914)) (node (lf 56628003266595) (lf 48934106603593) (lf 126456051843126) (lf 56628003266595)) (node (lf 3691405347) (lf 1826977) (lf 3691405347) (lf 3691405347)) (node (lf 103916399665325) (lf 208914994659388) (lf 103916399665325) (lf 103916399665325)))) (node (node (node (lf 1417373) (lf 1441185969646010416) (lf 3326221) (lf 1417373)) (node (lf 6241361947) (lf 5436465227) (lf 3449251) (lf 6241361947)) (node (lf 8560118009301034123400) (lf 14564270233) (lf 1917034) (lf 8560118009301034123400)) (node (lf 101167352037526) (lf 7047028777) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10403111059) (lf 117111747289283) (lf 3424565) (lf 10403111059)) (node (lf 10671579287) (lf 5839167571) (lf 98966247473176) (lf 10671579287)) (node (lf 11879686315) (lf 6241869909) (lf 11879686315) (lf 11879686315)) (node (lf 101716973658265) (lf 15906717868) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 954848893111279762) (lf 1035945575865442498) (lf 3293515) (lf 954848893111279762)) (node (lf 1400995) (lf 12617996333166656897094) (lf 109963242962996) (lf 1400995)) (node (lf 12819226791) (lf 6376087583) (lf 12819226791) (lf 12819226791)) (node (lf 103366643761306) (lf 958515) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 18143619768341) (lf 120410416455883) (lf 3359079) (lf 18143619768341)) (node (lf 100617059377319) (lf 14564384981) (lf 1523770) (lf 100617059377319)) (node (lf 93091568025198314593337364) (lf 999920078052524192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103916332482716) (lf 25636356158) (lf 103916332482716) (lf 103916332482716)))) (node (node (node (lf 385055) (lf 5033730115) (lf 3227925) (lf 385055)) (node (lf 6241624093) (lf 13893198023) (lf 3391869) (lf 6241624093)) (node (lf 102816082665643) (lf 12765570287955625001034) (lf 102816082665643) (lf 102816082665643)) (node (lf 31339772813337) (lf 128108541313192) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 46732801122323) (lf 116561924366530) (lf 3506487) (lf 46732801122323)) (node (lf 14966579351) (lf 6107619411) (lf 1245208) (lf 14966579351)) (node (lf 12685025453) (lf 6241820701) (lf 12685025453) (lf 12685025453)) (node (lf 833265998702641304) (lf 909415) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 100615582834835) (lf 128107668906183) (lf 3391829) (lf 100615582834835)) (node (lf 99517145063587) (lf 12617996332616565440534) (lf 1474612) (lf 99517145063587)) (node (lf 401449) (lf 14967038159) (lf 401449) (lf 401449)) (node (lf 499771) (lf 958517) (lf 499771) (lf 499771))) (node (node (lf 7969822190145161576584) (lf 129207314800843) (lf 3391851) (lf 7969822190145161576584)) (node (lf 127005875364007) (lf 1777879) (lf 1638472) (lf 127005875364007)) (node (lf 103366442524836) (lf 1925315) (lf 103366442524836) (lf 103366442524836)) (node (lf 516155) (lf 3187075) (lf 516155) (lf 516155))))) (node (node (node (node (lf 1597603) (lf 4228341807) (lf 3547567) (lf 1597603)) (node (lf 102814874558611) (lf 13758980293) (lf 3441009) (lf 102814874558611)) (node (lf 89464347826477860678565896) (lf 14564368585) (lf 1736788) (lf 89464347826477860678565896)) (node (lf 1499191) (lf 13208364209916567142438) (lf 1499191) (lf 1499191))) (node (node (lf 1695903) (lf 1630403) (lf 3309861) (lf 1695903)) (node (lf 14832607389) (lf 16040845519) (lf 3359103) (lf 14832607389)) (node (lf 129205167055019) (lf 122610245001371) (lf 129205167055019) (lf 129205167055019)) (node (lf 3825541145) (lf 15772246187) (lf 3825541145) (lf 3825541145))) (node (node (lf 99516071190675) (lf 118210990497987) (lf 3350935) (lf 99516071190675)) (node (lf 2617548835) (lf 121510330671253) (lf 116559507521576) (lf 2617548835)) (node (lf 1433647) (lf 121510733455565) (lf 1433647) (lf 1433647)) (node (lf 105016045559979) (lf 131407344877774) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 118209782145171) (lf 8560262138234951729288) (lf 3473751) (lf 118209782145171)) (node (lf 98967590576290) (lf 999917878962077846) (lf 117659958689846) (lf 98967590576290)) (node (lf 3691421747) (lf 1827037) (lf 3691421747) (lf 3691421747)) (node (lf 499765) (lf 15571026104) (lf 499765) (lf 499765)))) (node (node (node (lf 13423018121) (lf 105015844192414) (lf 3244301) (lf 13423018121)) (node (lf 120409073868947) (lf 15906480325) (lf 3391859) (lf 120409073868947)) (node (lf 6789194545579406164104) (lf 14564368537) (lf 126458199326806) (lf 6789194545579406164104)) (node (lf 105015777091735) (lf 1908841) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 1812111379) (lf 46734412161093) (lf 3309867) (lf 1812111379)) (node (lf 10805829787) (lf 14027448521) (lf 3473791) (lf 10805829787)) (node (lf 3020251173) (lf 120960977551514) (lf 3020251173) (lf 3020251173)) (node (lf 101717107875993) (lf 893005) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 117110136316053) (lf 127008023109831) (lf 3522881) (lf 117110136316053)) (node (lf 11476967587) (lf 120960574849172) (lf 126455112319016) (lf 11476967587)) (node (lf 11745452199) (lf 1826911) (lf 11745452199) (lf 11745452199)) (node (lf 104466222637226) (lf 1657385143260282928) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 963870386419859607) (lf 58829979623499) (lf 3277149) (lf 963870386419859607)) (node (lf 56628540137507) (lf 48934106603545) (lf 128655075131446) (lf 56628540137507)) (node (lf 3691405331) (lf 1810649) (lf 3691405331) (lf 3691405331)) (node (lf 103916399665309) (lf 208914457788476) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 1679517) (lf 1441185969646010400) (lf 3162383) (lf 1679517)) (node (lf 4093911069) (lf 5302214727) (lf 3187075) (lf 4093911069)) (node (lf 1400875) (lf 1794139) (lf 128658296356966) (lf 1400875)) (node (lf 104465886920854) (lf 15638257865) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 84672462880915) (lf 117111747322053) (lf 3359031) (lf 84672462880915)) (node (lf 12819095707) (lf 6107603027) (lf 100065759117336) (lf 12819095707)) (node (lf 11611234469) (lf 6241869901) (lf 11611234469) (lf 11611234469)) (node (lf 12416622761) (lf 15906472108) (lf 12416622761) (lf 12416622761))) (node (node (lf 954862087519273109) (lf 1646665) (lf 3178833) (lf 954862087519273109)) (node (lf 29139809902627) (lf 12617996333166656897046) (lf 116560312827956) (lf 29139809902627)) (node (lf 16040583343) (lf 14967070935) (lf 16040583343) (lf 16040583343)) (node (lf 104466155389082) (lf 679987) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 88520954929301) (lf 120410282221763) (lf 3408231) (lf 88520954929301)) (node (lf 127005338443943) (lf 119311441764553) (lf 126456320278586) (lf 127005338443943)) (node (lf 93091568025196665124454420) (lf 1925351) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103915929829532) (lf 210014103650366) (lf 103915929829532) (lf 103915929829532)))) (node (node (node (lf 647199) (lf 13356277955) (lf 3162395) (lf 647199)) (node (lf 10537361557) (lf 14966972619) (lf 3416479) (lf 10537361557)) (node (lf 129204361732267) (lf 12765570287955625000986) (lf 129204361732267) (lf 129204361732267)) (node (lf 3825655849) (lf 1630363545496281162) (lf 3825655849) (lf 3825655849))) (node (node (lf 46731190542357) (lf 116561924391109) (lf 3359035) (lf 46731190542357)) (node (lf 14966841503) (lf 1744981) (lf 126454038577176) (lf 14966841503)) (node (lf 12684992677) (lf 12839352759550854397980) (lf 12684992677) (lf 12684992677)) (node (lf 1531963) (lf 7449927727) (lf 1531963) (lf 1531963))) (node (node (lf 118207768879251) (lf 128107132035269) (lf 3424597) (lf 118207768879251)) (node (lf 99517413499043) (lf 122609976533143) (lf 126455917625396) (lf 99517413499043)) (node (lf 97318524526761) (lf 14967038111) (lf 97318524526761) (lf 97318524526761)) (node (lf 33539064504365) (lf 7852433461) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 7969822190145161560200) (lf 129207314768067) (lf 3457387) (lf 7969822190145161560200)) (node (lf 1035923583082487970) (lf 14564384921) (lf 126457259802696) (lf 1035923583082487970)) (node (lf 103366442524820) (lf 1925283) (lf 103366442524820) (lf 103366442524820)) (node (lf 516151) (lf 3195139) (lf 516151) (lf 516151))))))
set_option maxRecDepth 524288 in
private def p1796740 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7c06b809b004211242e240218b360cd4011401f803e00841a9803c8137078c0b484150136035e250849b086a102429f853701b207040e1820707e6035c05683ba8137079404d441586a60a642b3809a83cb0d541a981e302d2166c0f28319066e0ce40e18401082a106425882068047078c0b484090a7e070c1038299015a008a2e2c1fd0b89177610f82388bb70d0416545d98346176222bc3f10b060ef428b42ad88ae0ab222cc35f06ba00aa103c20707820fca009c2ad002611622ecc1fd0b8a170c1fa42b384f20aca2e2c1db0b89175e01580fb001107960f283b107d5108e11082870471030e21180c2885b10d40ba43bb88320eec216451d8a3a05d22eac49d0a8911861c783e688a7118422945d3877a144a223c315088d17060ed85c08ba3087c12d82388b9f173c1944259801609622e7c0b9065d03ee07d81908b9b027c019805288df0a14200442d885a046a098c1e507d604c40e0444382d615ea218c56707e9108e20b8422813705a40f1859b07d60a14218833f012a026c0e18175086a110a19fc33f080611ba212c425081d10c60b48430887f00e42d8404387b2128201ec16903c6008c14c84ad095610d424e8441008603642cd81c3067600f420f840a804705a40f18023082e10842e6859b07d60cec19e840b08630364098843f086117360b484a1093610d4204803d0385171e18285c6807b05a40218175007a02122a2c4390956062c1fa80590a890c0e181824b05c9093e127802a83bf0eec28a40d983be03642d541e1856a0b5a021c16903c2010c0ba4425884a036a2e5c29f0b5d17261a780590a69171e03082e28b8b057410a410780c2064a078c107020a031c078457d81d615f22e1c4070961169e12185a68b8305740d18214829705740a5449f893e16fe22884aa823f047c1d441fb83f6077410a406f817a01ba254c4a90b7b07f41fa45bb87720e7a254c56509c5127e10283f4893303440be44958926130c0d084b28927069c0cf84b689230eb428a448f81220cba238c00308e1123600b8090890313ac0d984bc88e30134236c18102fe04fc071446b861a111e1cb83e6886f07ec0cf8214829705ac0fd819f01d6062421b8214826b052c09a4013888e004a22ac47108a9008e240802288071204201400189260002212c49308491076249841c885b126421643d9892a0f62228c49f091d111624f846c8883127c22044118952104220dc4a908d51056228844487b312441ec4411891a0f62011c41b0045004e20a8012881f103c00944038822004a000c403000110160ce84048b370f742cd453787ba14da2d7c2870b5d04d609a8160891700640fb447f891611fa21ac495086911f624f847c882f105c0114413802611c420942d586a20af416a45b9875a0faa1ffc3ff000110f609b81ce81df03bc1c243b587860fc21d9c3cd07d6127424242d9876600641da420f87aa0f4c02d843d05b10836107802504190b6602d82f105b10e0e1c183f2870f0e1c23cc479092a12b41f945b7830205f405280548b6b067c0b581fb0311123e24783d88b6705a40b384e28b630be4165449781760ba220bc497082d16be11082828b5b13741ef85068b5705a40b9445f892a117a1c1c383095d147e1d3833088f70bdc28f438388f60e0a2d4c3a703ad169e16a838308cf11ec23345a583ce0f741f64489891612222d1c1fd07e5158e1de82430ac60fc221ec43d031516861d683e88b3f112c10b444f800a023c227459d83b20fb22cdc1e307d911d623a849a894f129c25484828b33013c03f45978ace0fb22cac56707e1164e0268182874b0e940eb459184960e5c18082688b1f03ac1c2458d831212b421dc495087511ce2568469892a11e221ec46908e610f22c5c003000a0e022c4c15d02090ff61ef83fc8b0f016c16b458582ba0f322c1c3bb07e116060d88194889f0a0c1984407880e113a2bfc3c3070515f61e183848af707ec0c543ff89320ffa2bcc167031515de07483848817102c00943fd856a010416243fb87fa0fea2bac24305a909be138826f0a4d0fde0fe83f683e70884143823c83e307cc00a81f0822b03e408a457385fa14322b8c28d047915be27e8395099915b61b6807c8ad707fc1f9456987d2159e29f849a8acb07fc1fa45638a7a0b52232c49508c9118625484608ac30574083455f84860e0a2aec1e30385156e10f8252878b0f141f84559835a0f9a2abc08f03ad10ae24a842a8a3b147421a455582aa00aa219c49f0865154e1ab82e28aa30ef41f94437886e12a4224441f892e107a2a7c39b0a81153605f821285330fd414c83f28a9706b40c9454983ba0fb22a3c36104fa0cc224ec49f0939149629284308a8b0d3c171454386820caa22ec49f08b915060db83e68a7f12a4253443f83821026204843e8a77092c29d453d88ca1254256453b85ee0b9229cc1ad032914de0b481e302e511d625484748a6b0be4171440582ce129c2568409080a10c4224843b02ea085c03a818a854b0a94299c157005514861ee85208a630234015447b891611ea297c039058914b6047832a881b016c0c544018026100420643fb87f60002295c37d0a530dfc00445278002004c1fd84970815149625484368a4708141f9452183ce0faa28fc24b05c1106620c80228a3b1014250451b80c20b9228cc09f0035) (ReplayFast.packedGroup 6 0x244130c0170c2904ae211812b04710516194832b084619d432140e582c6123434a8151029a1a4c111842304f2002413082cb009a0e6c07281448d2b07cc33c869300560ca4153861902570064095469382ae047c095468f8a5a1a3c194468380560a7c30b41f185d20b841828206828b013402581f1028a006a279c4f30cc61362246c48d02c61a0c190468f84420022018c03100110bd617a868e806300c42f9469180620022347c2e305c200ac033824d00111a3602680088d17019c004448d891a195c108868b06d20b2c33a83208d1700a42d78328806b00d403642db89fa13ac28a85130a1a0b6c25e41b5836a05fa344c32f0d0f023c004448d891a1a160f98163065e1a0e047868184460022246c48d03e619e41084675806619d2246c1f3065e0ca43398025091a098c130834f02aa07e4106839b06ae0fd4255849d0cf61a040ec81ad0a7219740bf806d00ee00d4036867500fd19ee24883ea891b08ec11f80050919123e12f828b047d07d600b801903e9096e12d821f0475058e1bf848f02c60c840e485af06520d3c0fc867b0d03124433383f50cff12ac24e83eb0cfb079c26e467b87c61262247c1630cae123c01542db80b60b6a247c37f004a123c00380030642024433a80170c8608e2247c48f02c6001c0fc838f03e608ec1bf867d017e00ac10483970cf519f61bf81f9071e0cb4046802b04120dec33dc39b0afb1334289851509d61904239857c891f001c11e81f30cf2005c001848e8cf302fc05b832c8ceb027c048464384c20b2a2aec1690ab9135626f84d909c2190c26a416382c600a401382108b37145428685130b3613f213ac5150786144a0b1c67506f610540e48089039a09d41a7836106fe19e41cd823702c6006a335c1b70cd519e622b84ad08d2145428685130c8613f233bc1b702f909d620a81c901120734003832904ea08e400d839b02c703440148163028919d6003823d03e608ec145825b072e0d641bf83c7055119ce1ed8506864310542d7832e85f7013c17d42f785ee0c822f3c36906ce0b22299c209041600aa237c2a7017e14ca173c06705d1085e0ae83b2835306a432241338616197c16540a984920b9a04cc1e7089a128425685e7042e14842d28133015202642374671836606c4006466f85f20b82336c39b061a06c41f3466b81ba05f227dc24306a213ea334c121039d199e1ee84dc8693022400d434786920d1c00d42fb85f60b32051c04f01460b2a147c28f05220b3a037c2df00dd19961de83910705198e1ee801e814f04fc05381f4830b050c0a0818481430284323466185c601ae018806a8cbf0d2c1a6801a8cbb000c29c81ad006211b2233c1ff07f104ae1d4837f02a204aa16dc24305e2190c23382da8cb700140364647816a191a32bc0bf0cad196619a83e88caf02dc195432184920b82056c1e902b60852041c321063a02b40414655817600da329c59507d119462d1864f8ace189a08dc2fd05c1032e065811a8c9b189c325c5670b791926269816b09a115ee0cd857a8087010c1f444c38336068c2614647806a0242322c0f50321029605281f684d3099c134828b0479189603482e28793068431243c7878e00a41e446438722166a320c3c307e50b161ed82c4844b0a741124207806a081a14dc267053609aa2fcc0350bf105ce1ee81728c7f01840d581948c7b000c02945b78b6e187c00185f28bc3078c2f0419d808206740ba463b83ba10da31cc04f036a0602067c0cf01c518de07981908c6b000c06685b68c67001402946318b2e0fca317c0cd01c5089611282528c5b0af41a8857483d70f6c0f5833d07d908be1ed833b045e0b0a315c1b307cd18a61d8815b079914960d083db0082079c0b385250c4915861ca800b034e1582313c1dd07d518960ff840c8c4709fc19446218a7e0fd230fc181006216da30ec22704a5186e04781d48c33088c11e4617811e0cba30ac2230471184e11186008c230af42df80f880e301fc03e803100e1183e02782ca8be706542f981928c1b05f40f7c1ed03de006a305c3990a8118260db81b900190ff617783fc8b4f0bc42d3460785f20b220a4c37900be044a054c3f3053202a40a484188c0b01340288092882b10541954603814e02840e94601851e08e22ffc35107e117f614382808bf705fc0c181b701c517e605a806c8bef0d442c145f5857a0d4416b40f986a20fd2055c39901f102a605480ab07e905860a681608be7055407f45f187ba05740f383b28a4f08b429345ef85de161a2f6c3db066a0fb2162c2b7066a0b122f5c12703ad112e22585e9893a16920c4c157042505ce0f381ff02ce066c25684b1020710d421d840702e6062408185e688630cd41a884310b49179e0f382148bcb02c403845e387320f9a2f0c3dd0a3a0faa041c02f0105177e19d83e88a4b14940ba40978432025c10a45d9877a0eca2e2c3e106e910de0ae84368b37090c2bf453787360f9a20ac29f065d10260dc83c5809e05fa1ddc039059504e60e8813903ad0d4e0ee814a867f06b429c81910062082c03642a3835a0642103c0b500d507961bc811386f6002207cc0f90362044a097c3530789036617282a30ab5035e1a8850c81370adc18f403d8062014a00fc01f0999008e064812f0235007e2ec81fd0346007a010c095067d007e04d81e302d2)) (q (ReplayFast.packedGroup 6 0x19e1cd838f00ce13f41c1850c80cf188c194822506fe0b9c004406380ca135a021c06306661244032866709ae0e6c354850709ea11d40b486810085018e031806506660ef433384d3093614fc291406380ce0ccc0328667036209ec1a2837d06fe002403e8057011609f419283a3074e00dc031802b01ea057c0ac81f909a6126c29f8550811702841988193032a022c07a821080fb06c402e8313032a0dcc085807c80cf0f8c0b2839d06220dc41be837f0be6002402e80a1001a09f4132806704a901960a1806508da06dc1cd814b08461a140188329046a0edc1638184829706dc1be814b0a5105961a984f4828701940b2838f09e60e742be8031046e08cc1db81430282164c294457d873a0c34166804d0a550596032816508db0b641f0c0310419097607f82a2841b0d0418482c882cb06b41bf86ab06fa0e6c3428009029716d4026857d068d01960a584f5077a19cc0b28065092219420b2c39b07c21a9a080c69108d901961ce830105c2091c124825d0d560dfc050806502021a441d183a7041a05640b2813b027a060a0a5c6730296124427a82750ca1052e286838f02960e6c27e838384860ef43498382829713d426681dd02961aac27546ad84f20d0c194407b809e06e4187807a819b033400446ab835a0dfc35285f306fa1a42320c49b0a7e145434986408d530bf4353c55305c2089405043c38786142a34ec3410651028619480a106611a0615a850c80cb097433a8065005519d61be80088cc702cc05d807c828b0514331466985120cc2331c32b0cea0b3a32ac5130a0e02d4286451f811e147c30d46498b9a0c82323c1230c35179609f813d021d16ee0a881d08a8f0c84167430789e2195401541c5811e13c42a381d706c6049c01540cb838a032c0e1429386860a4a126c279052504de183824c819f04dc06745b980ce091c00445b5809a0b3a2d7c35b065511fe23f84ae842f077410b42e980ba002212ec2e904ba0b8a2d4c1e302d207022b8c3f507e20ef412d41f7811207da298c1d702b214c22b4c56907e513c6047852d027209ee1a184f0849b0d04164412184f600aa08ec331011e048408e8009049a058e015808d066100c62b881630061160e0f7864a8afb03840c04571868200c22a5c4ab093a05ca146c28d0c2900c6111803089df0a9c1e5448f8a2a08f426e443d879a13e417984ba879b0bb417784b8865b13f428382f3097902462c180908617159427540b5856a15d2048c56509dd00c601880b5065a02440ec830b06521a3c136837b0cce12442dd867a869313ac2c784cc861700c4048832d016a07641a4837b069e199c13a83f10b5e12aa048c32d006202441e6868f0cd20c2a1e6c34901aa073a1a4c5cb0d110cb6018832d0a5a14a2196c03106fe1a240488031064f0c9c2d4430b86520cac143834885b707fc277425b83fe13b211ec1e70b71049609481d6816b00c40488125016a0a34163834701cb07bc21e80e483e713ac0ff857c816b049418485db009a044c09283090bb601340288091061600c40f984230d0a0f341a780b50a9600241bf82da83e708dc0f7801b0cd20022092c571006202440f9838f047a08ec247825b0ce600641cd83970c2e0cb4004837f078e0aa40158125039e07640b282750a260564074838508ee16be24e867a865b02341ad832c89e71a4c2be44d78cce13ca05ac0b500d900c626b86810612176c018839709bd13ce27a801f09b900c626b83090bb61a0401884df88461792018c4d70612176c34085af073613cc26b83090bb61a0404886490d3a161c1a7802b006212a4256843b09be13d2018c3e301f600c2279c4d70612176c02686810a5216ba26bc5b504760e6c11e801703e615c433980910c8e16cc26b83cd09e60ca415a834f07b212b4254464787c6064c323832e8b6b08ec1cd823d003207cc2b881f50d4e034407145af8bca0c842d780270ce9137e33184df098216d426846a78bca060a1a9c4cd06a613aa352c1ad0d470604068846c8d430dfc346464b830605f40dc80548a93192c2a445678a92159c2d145b581d616d2269c3ed03ba1694269469f83ba079c26945c38b86168a1e6c35706510c2e185860e817b0eb41e640b5817a02d419646958d2a0d8c195469d86b61a54195458784fa0d6419444bf8a1e161c25f44e589ca15d4276469b82ba1332291c4f50a4613aa324c649059500d601580f50322065c0d780348d3303840be44e383fe138a34bc69105c91a5604585288bcb0ca42f2832e8c930cac01985288b6716cc32445e5817219d203dc07f08e2179403d469383fa13d2342c42304720a341944681868215c223ac4d508ea1682154c359055116ee251847f0a2a16ec28944f1868a006a26bc4f1003e135a2d0c5a109c118660d58180891b00dc00441738a9213d2048c091068205ca06fc0df001111be31d84cc82e702440b1c28d0c3104ae13a83f281cb07bc0c1409188de195c048868501ca1a0c24681630d26108c09540e58d0a0d3c048848d02c607e40ab815104121a04072808f04f2108c0ea81ef07360fd427584dd02e61332342c091091a058c321c6230a5a0022237c685012104ae23780e587520734197409181ca123434a8657028a0244002802b082a0a9c33a8643025502460b1848d0d2a195c048869384660022048c423065e) (q (ReplayFast.packedGroup 6 0xc440d683e70322064c03881ef03da0d0c158862f0c3e060402e80770b8a0d6401585d7023208c413b82d90525048606880350622153a068c0d10241052e07582e6828f04ac255849d0b4a1682068c0d103f2082c10485ad00560d6413e8125892209d433f83f281a30344090c5ad0a0e143415a84eb015e1372080c2af048a048415440d18b5a00d418882db01a200940808119024a162c036412582320c4416d85ad032e053c07fc0ff039d0466093837d03ae023c2944101836606440c980fb029e017400481cf06fa03fe0ec827e81a30c4416d80d1076600ac1ac84f100da03fc0cb40d186220b6c0d980ff032102d6157837481670ad42f7408984f60a0c0e5832e80e307440e78089011e033c325405780ae0fd2023c1410b0500d601a80218042040201ac03506b60d641a7804706660c8c13d802b0ce601c419281d9075901c62998138808f00d41ac835b069e06fc18b812500e209d401586730a0e1244275850d028e096c02380d10ca60ad425684ab03b20cec228846508fa0eb40b680b50112023c1cf83a103d2192c08c842f08aa02cc00480dd04c902ce10d8273052e09a2038c035069e049433985070166143415a84eb0ae212b423285ef097a06e4189835b06fa08ec1b5836d07ce01c41ce810d0cee18340ec824d07560342059c4eb0a0e19cc2b8850d095a0ad40594125806a0d6c1ac834f024a00ac299849108ae011c25681a908d20dc2092c03506b20df4299832703c102d62858517016a1402068c57100af12ac24e83ea808f058c22b403782ce067201ac673006a13ac01b849100ae19ec1f481d9066607fc159852d06560ca4044864b01a2052a01bc4eb0ce60dfc33a808f09e214b40fc83330a3e09540ec83b9007200dc02c83ed094210ec12f84dc806b09f413a84910ce6011c01a81f904120acc1f981ad0956127433d83e903b20ccc24c832902420e0201ac27d0b160f1c02380350012035406981d7032e04940c84035892219cc113822906620ca419983e9094211a401a8371826e166a01ac03506e20aa213ec37d06fe002404784f1066209f429942b384ea0fcc0b1c4ad095611a424e852109a904960d985f8808f0ecc046867309d6011c248805707d20ccc19540b387b2059c26e4057893614fc13a856a808f009c0128163008e02cc1a1834504f60dfc09180090c3608440f78056816702341954047824a058c1d984eb004e009418980b3066609ec1bf81230012186c108804703b200e41dc40b38166009c33c82b306e90ee633984dd0577059c0cd82ba824b058c04684f1024a00220b1c025004e058a1d9c08d041604e413d85ae84ff124413f436388d2163a175c3c30a1107c60f8800882f301840d982eb020d01be1bf8009011e09541b1806f005600dc0bc83ad8b7607520f8c229044e07c211fc23f07510c1e023800882f70c1c0d685b70d4a033c02a817a8747017c17241f183e20cc21cdc37f04aa00221c2c1b902150e0e0ff818a86a70e6c03342db836214da09bc137099e0e5427f426984ea144c27584fd03fe0e4416d426784ce088c134433d8412191216dc5130a2a11e42bf425f833615e212dc25f04b6097c1da82da85c30b841128328864b165c2b843078b8e06cc08383610a650bae2aa819485cf16341f942bb8a3a0fb215cc45f07f909fe28984cd0a2a0e4c0ae83b9076509e60b7800082f705ec0ea42658a2613341c981f284bf09d41fc4255811e147c198823f84f207ba031c3db00c504b609c812c84430df413c81e186fe1a220edc31500cb0e6c032416384fe058a057c16703fe066c057415582ce13aa080c4f509ba143428382b50ce6010c1ac835b069e08842de84ab093a12b423281ad0056077433d81db06fa055429c837f00b2002408081e100ba0bac2a783cc844319cc275816b093d076e0d4819301f60df408040ff81a603fa031c45d093a11442ce8062838314f405a402189ea010c1a781710b5a05a418b80210a9207f40ed833b067a16f425684ab086a0f6424e844105760ae41608131038205dc20780c9000100860b885ad02d2076c2a481fd0c9a16f414284ab093a1104010419d87be0672050c1ff0141022e1ee808a8423023c183406387aa018a072c01901c906161ed865882cb05a42f040b585da02d20afc6830a5903f607e824e82b308842fe40ed8802102c20c83fb077e03b41c2414b84520e020a2c4bf09d9050e18082e30b720b8209bc39107261312065c3130c55022e0fe808a8087010c27a86730a26141c0ee83bd0d26159c32885a306660cf419d8491075a0ec425586230b0e104c220869500560cac21781470102032a050c16b03360282021c5070a261434021831109fa0e441c14043856a144c27a867300860ef434983f3095a050c275813707cd050e0b583d8811707740b4808a826f06c40d684d6816302c40624021826200840e1410b860a0f9a057c3d90131028604c843b0af5022e0d2804100fb10b404c40558066027c02a4067860a01960dd83e680c70f5c297817e8087144c0318043068204dc12f85c50a8602bc0a2406380860d0410681450846173a021c06500c60e6c03e834300850196032866700ce124427a86410c4d019e031839b00ce1ab4021c23f008501f6032866700fa16cc283850d077a0ad42df852280fb0cac194822503e1) (ReplayFast.packedGroup 6 0x70a12dc35d05ed09561af8624835706ac1e2425185fe146a126c35504060fd20fac1e70bd901ee044807a80ff06b423580e701461024008813f00fe07d400d424b8726163a0a5c3bd0295092618783e68297068c0b381ff0295091e31f85c701ea1162122c3010a9e00342c8824b06d6046a11ec37906f61a420a2c3890c3903660c380d8827b0b4c0a241038346040a08ec3dd023904160b5810481270f6c09e408787ba08f2004c087001101260248008806700cc004402d805a0022002c0050125000e001809280db000c036423f85e2064211dc4ed099e10dc27b4145828a139416b857500b612e2109c19501a617ca0e0c351038203e2083c07f003501ee008821300f5028e027861880c30c540308107014614ca118c1f90c4105260a48302842706e4182860f06e616620f2c1e507120e8a108c5a500fa0ccc21f410b8366042a103c34705920b2c19082370a3104560f082d907c204520fbc3b503ee15fa08ac1e1040e06ec0db8114840f078418483e6840b040427e41f7869e0904337413b83c20c2409d40ab873206c4055413b83c2039c3058115831a08341a0864881cf0c3c0dd85e2815702ac08a813b01cd078624880430ce6077c32884f482170c1428d8389021501e61cb8078818706c42f1408f8642023c0f24047877a011a04bc1ff0936129429f84070aca0a641f98219012e0d541e080c28133068c04c41cb83c20c7a074c0e9099907161d881e90bb104860e28121096907160d281a70981055e28882b70a0d0416102840c81af035c28840e98ade0e7427e84bd034e002c2a9851106ee0574248851503be02f42f88487090a120c26e842b093a14fc082818501d2141c29c8535069e0c2a009c295002504a61bb81de824f157c23985fe823f18c4071c3350a2102fe01381ca80df01bc1bb80be80df00a409383ad039e08240ab82070252060c0bf837f00de038c108837d05f2006408f8043050101be014837f05ca038c108837d00de0064140811e82530eb4019852a817f02fc0be817f019e073c0ea80b7046200aa05fc1ad044e033c094818306fa0024348803303a2084c01580bf038a07da109c027042508c6019809f00aa024c17c83610d561982114c2090bd5089e0ea81cf016e084a112c3bd0bfd012e0258008844306b42f980250176097210dc3db056e0bcc16282c3045e00fc01d8526842f01441a682ca8423050407141f7817e125a083c1ab020d07c607c853d0be9078620d849a839700a410941c585c60c0430e41bf835a05fa0cec6630425064e1f983630959064615e83510ac501f61ee81ff0336059c03e418d8612176a0c5c54b0951044e05d82a2809b0134089417b83fa138a0b1c3f307e2035c0ff84e882bf07741f7415586be0bf417141538152156c013806a814b04e405281d081b3112429f844d087612a42e4838280a7005c00c80530006039a054c2f901b214d2051c35d015101f60f3807c80ff01440dc830f014601fa081c1e702ba112c10a409983ce0f740ff85a50132040c252414f842e13320a3c04309e904f61d785de825b01340f2412588e20792090c1a3096504760f382ba8233199c33e827e82030c342a740ff8846184c1d440d58c2600c2066c36907cd02260dc844680ef1a6c10a40438042010c1bd837700ee023405f80d480f3092c180826705ca0f9c03c800c80ef008403b838b07320ddc1bc804306b203340f2808f00560eb4047802b0cba0824068855702720222066c04306b200840f2808f00560eb4021802106ee0d3c0ec86730922033203bc02106ee0dec1bc804306ae0d6407f82510202155403b838c82030404015838d0012053c2ab410189de054c2ab800881ff0084021836b06ce0d641bb837b06f20c441f380090056023c30b83ad0b960a0c135860901a1035601280d4819b03341f540df8cfa0fb206ac12d03ad033624d853f0121010e0108377008603340f2404380420ddc1bd8379004e00a4004808f09e214b419881f904260a8414e80d507320e2c32e804281ab0e340c6836f07cd010e33981df00860fca066c08f019a14b2068c01709150336334844e80ef055c1e54071873e11fc1f9405f82aa1372023c1ff05cd001e003868e806b00d4015404389561274247403583620cf2010c02106ae010c17e811b006a089c023854f02f60e6c132404786ae010c08d82fd05c208941a1834504f60cc40f7808f01be192a01ac02106ae010c2d682fd05c6046c28384dd006a09241238047078e162c00480d501a6017c0fc812480bf14c40e781d7027a07da023c05906fe09f4004869109d60714047805f0422066c0b381f9075a062c0ec8439086600de01b84bc806b00841ab85ad05fa0b841998035008e07e40a3404780420d5c021811b0b5a0bf41708333006a01c41128331011e09ec08e804701fd01c62d684eb03fe051a023c1b10c6e089c004403580420d5c021811b044a0cc4047837f04fa07c2010c02101a2048401a807104ca033403b81ef076e00543238046819b0dfc1be8009011e09541ac835b005606240a8823f075901c601a812101a201c40f7826500ef0d0c110405d8726161201ac12101a200d418883b30ce601740fc82090a660d6415786ab078e124408081ad025612ac24e867b07d20764199817d02fe057c1ba80cd067e01dc29c405d806a)))) (q (q (ReplayFast.packedGroup 6 0x1e415f809f0086144419a825700bb13742d2849b0a7e128c24484cd02ba040c28983bd040608041c9805d025e105c1e883af0559027e18880138a9e004a036c37700d7077c2ca80a880d300841bb81e0808f11ec1b58590804b00c40384005835e0ba40ca400382fe05f406781d5004a015404f8003000a0c1a007c37b001d001e27584cd07aa001c023403588760412018c667019a144c018806b019209b433983d3097a13f401a83bd0a1a049c2d38511069e1a72028c487090611a429f81f6806319cc059806b019a199c2758101006206b433986a50426014434682210cb5014603680d3022500c63338673061a15640d681010d561a9428a81df05b21244109805100d208cc11b80310702006c288849903da057a034c0690cce19cc186855909220b640ef8515035a181c1f0836704b614440a1802b02be082407d40b38cce038c03580cd0ce6144c2668101097a13f400b81a10a1a07fc05940e380d6061c24980cd07aa011e28980eb008d01ae3338673009e038c187806500d60b2a071c6730cce06e402786a281c306e4124823704c6041a06ec3bd04b90336066866681b71a3416540cd819a19cc1cc812507c6033633380cd07ce156430581b90ce6001c1228016800f12f400384cc819b0c2433940ab87ca0b32007c0ab0cda003a064c38f0ce6199c06483090a8103260648667099a03340dc84bd0ade0e4c2898245000f143427583d5079210ec22684ad0c760c2c27a834f000e035a066c38f0ce60f9c186856e8193199c339838f06121562059c243041d02c61ca84f8815312441f4405b83fe016c29281f109b502660ff83bd0132064c264409981320ef4075838709f6119c25684690495026626584c50382131a04bc07d09b1025626484cb099e12cc11f84c481270a9c1b2405f89ba13ac02f80990999009e0b68278804b00940138097044d022604484ab093a00740a3808d805e037a044c1630086148a043c20509b90216027863901c204ca022c233059100be071850680470a7c1d4401d893a169422081fd0aba025429082850b520f740b481310866078c044802f0826103c2058427085e107420f801d0b56069402282c108a1007606480db0b4a02540fe80870b82008c224801d078214fc042831907ed02261ee817502ee068c0648424810708cc31982cc8003100c2078421000208740414061868202342d74013802604a40098089048a0e5c054806102c6141c256846501ae12f427580b30a19018624a804309ea05ec29184b1080e077403b401384ae008428380610ba60fc425584af093a1114244867303d6024c2888513099a1a6c0ab8335072607141e88013063901861a7802101ae144c2838021077a144426683350726018427581ff07e612b4234834880c319cc2b384f5004206b40a180610c6a0a8c0fc811f0ad20764037849081530c442ac403d8bda00f416240978a66073a014c029004a0d92039c2f90b6201ae14682cc80cf14ec23d823d00a70d9c2d8404d86fa0dfc321868704520cbc20a802b0cae0c9a01ec03903b206fa00cc5cd0149001e021818d068208342a1837b000e00ca00bc01105fa00d400b836706960d3429a866f007a17741664017806a199c008800f05fa181c2d885cd009a087c11c80170032014c068863d0d2214d40548155069e093c033839901860ddc07b84910222058409a81d309ea193c04840678c0e013410f85b1002200d411c80170c7a1a440548155049e180421184dd024214d40aa85b10072019c0de83890199019e07e819704120a940a884f5075212440b2404d802200d42d8860705fa0984319863d0d2d00d617e82170022003c01a811b05ca0d741af83670bce00ac2d8806b035a1564026823d0739013607a81a9029a043c07080dd003608d4345403585fa004412080350ab20f9c2a08199009a019c1a58073012e07bc037409785fa070a039c4eb09ea05ec0b584fd03ba0364332823a80cf181c0a985b0809b0de4033804d0b61019e17e8379069608e402682cc806b0bf4008800f07c600d42f382cd0592197c033825500e604b41ce40738d32179407a80f305e9019e17e8661004e051201ac2fd0022174410f834b051600d41ae82df04a60e64074403585fa085c29a80b10b89004617e8035070a004430782fb06ce0d2c2e8866e8023019c0858035070a0e6400880430ce601cc34d84cd09d6141c288819f066a025c1f4814b86ee1242033c011008600d43398385073a141c12384eb03fe144c28883bd066a047c2b481d9092219ac0da837d060d004627a80110a0e00840fe867303ba174c08f4011806a0e140dc810b0732004403384eb033e1332033c10b073213d417e869b09d607ec226843b0886016412f403582961374033803509d6059c17e819b03fe15140a58067006a137433384eb093a079201ac2fd04aa171c1ae803483cb1694057821100fa0b04283406780ce052c1cc84dd05fa199c34f81e509d609442e3835d0289079627a8169030e05ec0cd8545093a144c10883bd0042047c283414b80ce0e7417e81e480cf0bf403983e70196019c0a581990902137402f81ff0baa14820a5c49106ee137427584cd0296144a12fc56d05c5086e19a821a84bb161425385fe838715042ac826482bf13d434981dd0ca201c42d183d509561274220815f0636) (ReplayFast.packedGroup 6 0xa040ac8289059d00b60b3861080470ddc011801880570c241ba402386fa00541bf86a1091a02ec01181890056048c0e385fa805707541d4828f03dd008e1d381d503de0a2414382ce803f0ddc00cc00509b90056001801f002a0d040264015803e000c01181ad036600ac00c801502720d1c2a34015803e000c00a8023036606b4015801900e617e40cb80d30d0e088c055402b804606b400f81b300060184104802b005a17340c6402d8682105200ac01f0046000c0d681b3061a081c00a802d0c7a0632016c023035a06cc001830d003e081c00a80830ce201841c08687072e04e4104818f0056123420a82c70535008e00f800300460c3423683e68047000c00f8309041a03541f3400f81ce003a010c3d300620c7200fc51100060c2400f80c30296133401081ad08d6118400b850d02520972010c0c3099a05740a585110006137429084a30936122429f83770a2a077c01080bd0ce21182010c4cd02ba14540ef80bd0bee15bc023850c803f000c00283090a2213742898559077a0e3c00f84cd004203742c2850d00a21aac28a40218d56124200fc4dd0a2619b40438085002e12f411f850c802717fc255849d0a421372005c0450015004602280da80170b2416582370096006a002c5130026002c0018309000a007c00884ea803f000c005801307ba007c27a837d000a1434184817106fe00b401b834f004600bc27e839d00420b2c12180cb0a22029425e81f905e20fd429e82d4806f000c184801307ba007c27a800b000a0df41bf802d0a1a00dc2a1813709fa0e7428880d70486032c01784bd012a0b24178822b05aa114c12c402d8a1a1a1c06b802c806f05c42a1822901ae00bc165804900960294105802b018a02d2011c37f06fa079c18483dd02e20d3c0168229005e0b2c164804d0096029411b81f90416006c02b802b0126048c1d58022805f0ccc32f85a5027208c424d402d81021a1c019851105960af419981cb0b4900161ee801f09ea0c240b8801704b60dfc0028255028600ac0bc82290b9a014a002c4eb0986059c0ff80050a8a0ccc2f4401383ce000c18483dd00260b6c0ed84eb097a07fc20285508027000c184800b09fa005c286801309d606c41f3838f0042144406b82250a220af412184ad08ca11a416e805900aa1602010c341041a063402684de8027005c184801180220d0400240118a1a0f7428882bd015d002e00184910a42126c29f8011022a04ac22b81ff0016035a008c1710231002e275866d002d00161dd807c8007141c000c013057e00dc0008313037200441f3800b06fe0df41bb830700420e740c0800302120012005c49103be004c0008011057e0f6c32884f5008600bc06b806a8003004c000800b0a220afc02184f506ee04540ef80408017004c15f832d00020ddc0ef8491030a126c29f85ff094a101c2518489094210ac22f8335056e0dec1bc802d006e004c1ed82c309fa12f42b9822d0c16002a000c03700260afc01084bd09fa14441798001007a118c01d838f0ade150417e80d70ca900ee00984fd097a0bcc15f80210a22000401e84ab08ee0cd415b83db00ba128422f82c5045e0b0c01f803b0a2608b402d812f049a03b202ec2bf0042144401e8477006e06b419a83db0bda02a40ec837f06fa05fc34885130a7201561de857680030afc0108511066a00dc00983db000217b4054805503b206dc0b9856f00de0172000c4eb057e00842888335056e004c27e84bd05e60f6c250849b08be0f6420d82c5045e0b0c0b5816f02da00fc28980010722016e0ad81c480ab004c27e84bd05e60afc0108511056e00dc19a8063095613ac1ed85ed015207641bf837d02fe00e402a8691058a116c208816b09ea07440fc80f90a1a0bf402d4041892215bc1ed814e801713f41ed856f099a1a6c0d3800b0ac21624063821b07fe071431480ad08520f040ff80f0800714342888335062600dc0dc83e707b60d440c5800309560102001c335057e127422285ed01360764040800302fa0eb40e8810d033900f601b845d093a00f202ec2b7057e10f402e850f0132139a02ec351027a14f42b8405b85ca0b8c1ae861c8083035c1854037802600dc15f80690a2212f427e84dd066a010417982c508be12842d24037806e004c15f83130022016c03480c30a2213f428682ed0322144a02dc013006e0044065839d00da135a01bc4dd00ba004c15f83db006e0c4c008805b00861444046805f093606ec29f85e301ae15c202dc01300ba137401b801106260afc27a84d7003a06ec25585e30952008406b4037857e00dc1bb8020806f0afc1ed8511011a016c01b405d89ba017400982bf07b600440ef808880bb0afc02e803700c9017615f805d066a01960f0851080bb13741ed80df00b7127417e80b309d500de18b803709b212d426882ef00b500de01b84bb096e07fc2184037866a01040fa811d09420ae42734013857e0c4400984dd057e0c44009803709ea135c032808b097900de15f8311006e004c0218511066a0f6c02e80df0942117c26e80650a22143419a83fd0979017615f83110026010c288833504ae017401b806d857e010c288833507b614341a8806c80bf0cd402f4037857e027c0218511066a0c4403c84dd0b4a079c2508435006d02ce0b381ff0336151201bc2db06a600dc2754079857e)) (q (ReplayFast.packedGroup 5 0x12b4255843b003a103425a4005800e001400b800109ea002c288850d03ba07f407c84b1080e01da005c001000a0c24004c5db0682137c1064007800a1334000830903320f9c1ce819f034e13ac26b807f097900161848001000a001c266819f034e13ac25e80a30356013c053813f01c20b42003c00708d6000427a81dd03fa13340ae8513042a0ef42e14007800200140d684eb037213d400480070a19002600084f5000a06b4275816b01b211ba003c4cd0c7612f401a844c800b135c000c00b002a13ac0ff80110956127425684690002001c0028009001a004c00d86730086141428585090a060fa41f5861101de01c419c81e902de09ba00dc009002a13ac0ff801109561274290800d095a11a4002800703e61374080859a8027001c00482748023001c004812a801b003400a84eb03fe001c004851504ea0092006c4ab093a000400a84eb03fe001c002800907d20fac04e81e9001a010c17585050a16140c038833704e21844013840e801b12ac24e852109ba0c241c783e7036e001c0064005800e0014006c009002a0992002c003000e005c12b8005010d002e0048490800f002424880150006002c003800d002e11ac0a481bc801b0034288800903be001c009850c801b000c0048341011e0832003c00300120c2424880070a2204b42ed4007802a13ac004800b0006077c0068091095612bc2448445004207fc003831706660044258840700f6125400d40118012005404884b1080e005427581ff0016000c03d84950022076403b40218042194a008c0150006005c014854d0612074405c86050595001e0048003002a0034005807b092a0c24122800700d60ccc1bd801080371a6c1e7821905560304015400d862e000c00a800b00f60d4400684af0912006c12280d6803700240ef800b003613240588584801b0054001800903be002c03d800d02c6011c00b400b8006002c184860a8017000c005801f80ce006e00b800280170054004800303be002c0b184ab08fa1274288830901ce13ac333849101520fac19981d9059600e42e680a5012e07540fc8117005a0e84270400b82760026000850700120dfc005837d00660ddc00d865f01ca006200dc37f003e002e00580090749002e004837f0036048c1be802303a200bc18480db0592002c0688614805f006c091865e8047006c091865f06fe007e1be803306120b2a00dc00906fe006c1be803303ad006e011801b05220a241d4401b8012008c30180090036039400f4009802a02fc004402385960b3c18680fe8013005401181cd06fa0dfc3438033001202dc0c48377039200bc1d4828f003605040c18018805f) (q (ReplayFast.packedGroup 2 0x5ec0cc801f00021a7c27a84d90976025c00e80a100ea167a004c101002e1432003c0050612000400381010012000427a8309000a001c305810109fa144400582f1010a12f2005c1fd01f212b423284fd0c5a144a003c0050612000427a8019001e178c07384eb02f616cc0cc800706ee0452003c51101f2) (ReplayFast.packedGroup 0 0x18005000e002418480010032003c2f180e709d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1796740 : (runProg 5 (evenMask 217) (s1796740,get4 s1796740 0) p1796740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h50 h59 h60 h61 h63 h89 h105 h112 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have u49 := (R u113 Z2488 113)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have u96 := (R u128 (R u124 (R u112 Z3309 112) 124) 128)
  have u32 := (R (R (R Z4095 u50 50) u96 96) u114 114)
  have u56 := (R (R (R Z4149 u50 50) u114 114) u120 120)
  have u62 := (R (R (R Z4151 u50 50) u114 114) u126 126)
  have good : Claims4 f s1796740 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u63 (R u32 Z1543 32) 63),Z3320,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z580,(R Z1900 u69 69),Z3823,Z580⟩,⟨(R Z948 u67 67),(R u124 Z2257 124),Z4108,(R Z948 u67 67)⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R u113 Z2537 113) u114 114),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u7 Z297 7),(R u65 Z1673 65),Z3446,(R u7 Z297 7)⟩,⟨(R u70 Z668 70),(R u71 Z2000 71),Z3876,(R u70 Z668 70)⟩,⟨Z1035,(R Z2301 u61 61),Z1035,Z1035⟩,⟨(R u32 Z1381 32),(R (R Z2722 u49 49) u61 61),(R u32 Z1381 32),(R u32 Z1381 32)⟩⟩,⟨⟨Z437,Z1746,Z3591,Z437⟩,⟨Z739,Z2124,Z4032,Z739⟩,⟨(R u70 Z1102 70),(R u112 Z2356 112),(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R Z1450 u61 61),(R u63 (R u56 Z2815 56) 63),(R Z1450 u61 61),(R Z1450 u61 61)⟩⟩,⟨⟨Z510,Z1839,Z3716,Z510⟩,⟨Z882,(R (R Z2217 u105 105) u123 123),Z4058,Z882⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),Z2419,(R (R (R Z1213 u72 72) u96 96) u120 120),(R (R (R Z1213 u72 72) u96 96) u120 120)⟩,⟨Z1487,(R u128 (R u124 Z3095 124) 128),Z1487,Z1487⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1571,Z3341,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z616,(R u70 Z1940 70),Z3829,Z616⟩,⟨Z981,(R u124 (R u112 Z2261 112) 124),Z4117,Z981⟩,⟨(R Z1344 u59 59),(R u113 Z2623 113),(R Z1344 u59 59),(R Z1344 u59 59)⟩⟩,⟨⟨(R u71 Z313 71),(R u113 (R u65 Z1685 65) 113),Z3500,(R u71 Z313 71)⟩,⟨(R u7 Z694 7),Z2005,Z3881,(R u7 Z694 7)⟩,⟨Z1048,(R (R Z2323 u105 105) u125 125),Z1048,Z1048⟩,⟨Z1403,(R Z2750 u125 125),Z1403,Z1403⟩⟩,⟨⟨Z451,Z1777,Z3614,Z451⟩,⟨(R u1 Z798 1),(R (R Z2164 u105 105) u122 122),Z4038,(R u1 Z798 1)⟩,⟨(R u7 Z1120 7),Z2362,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨Z1457,(R (R Z2854 u120 120) u127 127),Z1457,Z1457⟩⟩,⟨⟨Z519,Z1850,Z3722,Z519⟩,⟨Z898,(R (R Z2222 u105 105) u123 123),Z4068,Z898⟩,⟨(R u57 Z1223 57),(R u128 (R u112 Z2467 112) 128),(R u57 Z1223 57),(R u57 Z1223 57)⟩,⟨(R u62 (R u32 Z1496 32) 62),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R u62 (R u32 Z1496 32) 62),(R u62 (R u32 Z1496 32) 62)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1584 u96 96) u127 127),Z3376,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z627 u69 69),(R u70 Z1951 70),Z3837,(R Z627 u69 69)⟩,⟨Z1000,(R u124 (R u112 Z2266 112) 124),(R (R Z4133 u50 50) u114 114),Z1000⟩,⟨(R (R Z1370 u89 89) u123 123),(R u56 Z2653 56),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z396 65),Z1720,Z3563,(R u65 Z396 65)⟩,⟨(R u71 Z717 71),(R u112 Z2048 112),Z3886,(R u71 Z717 71)⟩,⟨(R u6 Z1067 6),(R (R Z2328 u105 105) u125 125),(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨(R u124 Z1410 124),(R u62 (R u56 Z2768 56) 62),(R u124 Z1410 124),(R u124 Z1410 124)⟩⟩,⟨⟨Z466,(R Z1794 u67 67),Z3620,Z466⟩,⟨(R u113 (R u65 Z828 65) 113),(R Z2169 u122 122),Z4048,(R u113 (R u65 Z828 65) 113)⟩,⟨(R u71 Z1150 71),(R u63 Z2394 63),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R u56 Z2884 56) u64 64),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨(R Z526 u67 67),Z1869,Z3756,(R Z526 u67 67)⟩,⟨(R Z924 u3 3),Z2232,Z4079,(R Z924 u3 3)⟩,⟨Z1269,(R u128 (R u112 Z2475 112) 128),Z1269,Z1269⟩,⟨(R (R Z1529 u96 96) u126 126),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z1529 u96 96) u126 126),(R (R Z1529 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R u32 Z1612 32) u64 64),Z3384,(R u70 Z279 70)⟩,⟨(R u6 Z648 6),(R u7 Z1978 7),Z3868,(R u6 Z648 6)⟩,⟨(R Z1025 u5 5),Z2280,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1375,(R u124 Z2682 124),Z1375,Z1375⟩⟩,⟨⟨Z421,(R (R Z1742 u66 66) u114 114),Z3574,Z421⟩,⟨(R u71 Z727 71),(R u57 Z2072 57),Z4020,(R u71 Z727 71)⟩,⟨(R u70 Z1091 70),(R u62 Z2339 62),(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨(R u124 Z1417 124),(R u56 Z2807 56),(R u124 Z1417 124),(R u124 Z1417 124)⟩⟩,⟨⟨Z474,Z1823,Z3696,Z474⟩,⟨Z856,(R Z2194 u59 59),Z4053,Z856⟩,⟨Z1158,(R u112 Z2410 112),Z1158,Z1158⟩,⟨Z1481,(R (R (R u57 (R Z2929 u49 49) 57) u59 59) u61 61),Z1481,Z1481⟩⟩,⟨⟨Z561,Z1886,Z3787,Z561⟩,⟨Z933,(R u124 Z2252 124),Z4103,Z933⟩,⟨Z1307,(R u121 (R u113 Z2528 113) 121),Z1307,Z1307⟩,⟨Z1534,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z1534,Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 (R u32 Z1544 32) 63),Z3321,(R u65 Z31 65)⟩,⟨(R Z601 u5 5),(R Z1901 u69 69),Z3826,(R Z601 u5 5)⟩,⟨Z952,Z2258,Z4113,Z952⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z2615 u49 49) u59 59),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u113 (R u65 Z1676 65) 113),Z3469,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z674 70),(R u71 Z2002 71),Z3877,(R u70 Z674 70)⟩,⟨Z1039,Z2306,Z1039,Z1039⟩,⟨(R u32 Z1386 32),(R u113 Z2738 113),(R u32 Z1386 32),(R u32 Z1386 32)⟩⟩,⟨⟨Z440,Z1754,Z3593,Z440⟩,⟨(R (R Z761 u8 8) u48 48),Z2138,Z4033,(R (R Z761 u8 8) u48 48)⟩,⟨(R u70 Z1103 70),(R u112 Z2357 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R Z1451 u61 61),(R u63 Z2817 63),(R Z1451 u61 61),(R Z1451 u61 61)⟩⟩,⟨⟨Z512,Z1841,Z3718,Z512⟩,⟨(R (R Z894 u66 66) u114 114),(R (R Z2219 u105 105) u123 123),Z4063,(R (R Z894 u66 66) u114 114)⟩,⟨(R (R (R Z1214 u72 72) u96 96) u120 120),Z2421,(R (R (R Z1214 u72 72) u96 96) u120 120),(R (R (R Z1214 u72 72) u96 96) u120 120)⟩,⟨(R u62 Z1488 62),(R u128 (R u124 Z3096 124) 128),(R u62 Z1488 62),(R u62 Z1488 62)⟩⟩⟩,⟨⟨⟨Z161,Z1572,Z3372,Z161⟩,⟨Z619,(R u70 Z1944 70),Z3830,Z619⟩,⟨Z987,(R u112 Z2262 112),Z4118,Z987⟩,⟨(R Z1345 u59 59),(R u113 Z2624 113),(R Z1345 u59 59),(R Z1345 u59 59)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1693,Z3510,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z695 7),Z2011,Z3882,(R u7 Z695 7)⟩,⟨(R Z1051 u69 69),(R (R Z2325 u105 105) u125 125),(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1404,Z2753,Z1404,Z1404⟩⟩,⟨⟨Z454,Z1780,Z3615,Z454⟩,⟨(R u1 Z809 1),(R (R Z2166 u105 105) u122 122),Z4039,(R u1 Z809 1)⟩,⟨(R u71 Z1139 71),(R u112 Z2366 112),(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨Z1462,(R (R Z2856 u120 120) u127 127),Z1462,Z1462⟩⟩,⟨⟨(R Z521 u67 67),Z1851,Z3733,(R Z521 u67 67)⟩,⟨Z907,Z2223,(R (R Z4070 u50 50) u114 114),Z907⟩,⟨(R u57 Z1229 57),(R u128 (R u112 Z2469 112) 128),(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨(R u62 (R u32 Z1497 32) 62),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R u62 (R u32 Z1497 32) 62),(R u62 (R u32 Z1497 32) 62)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1585 u96 96) u127 127),Z3378,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z628 u69 69),Z1952,Z3854,(R Z628 u69 69)⟩,⟨Z1001,(R u124 (R u112 Z2268 112) 124),(R (R Z4147 u50 50) u114 114),Z1001⟩,⟨(R (R Z1371 u89 89) u123 123),(R u56 Z2654 56),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z399 65),Z1721,Z3564,(R u65 Z399 65)⟩,⟨(R u71 Z720 71),(R (R Z2060 u72 72) u120 120),Z4015,(R u71 Z720 71)⟩,⟨(R u6 Z1073 6),Z2329,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨(R u124 Z1411 124),(R (R (R Z2800 u114 114) u120 120) u126 126),(R u124 Z1411 124),(R u124 Z1411 124)⟩⟩,⟨⟨(R Z468 u66 66),(R Z1795 u67 67),Z3652,(R Z468 u66 66)⟩,⟨(R u113 (R u65 Z834 65) 113),Z2170,Z4049,(R u113 (R u65 Z834 65) 113)⟩,⟨(R u71 Z1152 71),(R u63 Z2396 63),(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R Z1478 u125 125),(R u57 Z2917 57),(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨Z527,(R Z1874 u5 5),Z3763,Z527⟩,⟨Z926,Z2238,Z4080,Z926⟩,⟨Z1291,(R u128 (R u112 Z2477 112) 128),Z1291,Z1291⟩,⟨(R (R Z1530 u96 96) u126 126),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R Z1530 u96 96) u126 126),(R (R Z1530 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1640,Z3386,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z651 6),(R u71 Z1991 71),Z3873,(R u6 Z651 6)⟩,⟨(R Z1027 u5 5),Z2285,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R u32 Z1376 32),(R u124 Z2693 124),(R u32 Z1376 32),(R u32 Z1376 32)⟩⟩,⟨⟨Z425,(R (R Z1743 u66 66) u114 114),Z3575,Z425⟩,⟨(R u71 Z729 71),(R u57 Z2074 57),Z4022,(R u71 Z729 71)⟩,⟨(R u70 Z1095 70),(R u62 Z2346 62),(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨(R u124 Z1421 124),(R u63 (R u56 Z2808 56) 63),(R u124 Z1421 124),(R u124 Z1421 124)⟩⟩,⟨⟨Z484,Z1828,Z3707,Z484⟩,⟨(R (R Z868 u2 2) u50 50),(R Z2195 u59 59),Z4054,(R (R Z868 u2 2) u50 50)⟩,⟨(R u56 (R u32 Z1178 32) 56),(R u112 Z2412 112),(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,⟨(R u32 Z1482 32),(R u62 (R u57 Z2952 57) 62),(R u32 Z1482 32),(R u32 Z1482 32)⟩⟩,⟨⟨Z577,Z1889,Z3789,Z577⟩,⟨Z935,Z2253,Z4104,Z935⟩,⟨Z1312,(R u121 (R u113 Z2529 113) 121),Z1312,Z1312⟩,⟨(R u32 Z1535 32),Z3317,(R u32 Z1535 32),(R u32 Z1535 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u63 Z1547 63),Z3333,(R u65 Z32 65)⟩,⟨(R Z602 u5 5),(R u6 Z1925 6),Z3827,(R Z602 u5 5)⟩,⟨Z976,(R u124 Z2259 124),Z4114,Z976⟩,⟨(R Z1321 u122 122),(R (R Z2616 u49 49) u59 59),(R Z1321 u122 122),(R Z1321 u122 122)⟩⟩,⟨⟨(R u71 Z311 71),(R u65 Z1679 65),Z3491,(R u71 Z311 71)⟩,⟨(R u70 Z676 70),(R u71 Z2003 71),Z3879,(R u70 Z676 70)⟩,⟨Z1041,Z2311,Z1041,Z1041⟩,⟨(R u32 Z1387 32),(R u113 Z2739 113),(R u32 Z1387 32),(R u32 Z1387 32)⟩⟩,⟨⟨(R Z443 u2 2),Z1773,Z3596,(R Z443 u2 2)⟩,⟨(R (R Z786 u72 72) u96 96),Z2140,Z4036,(R (R Z786 u72 72) u96 96)⟩,⟨Z1105,(R u112 Z2359 112),Z1105,Z1105⟩,⟨(R Z1452 u61 61),(R u63 Z2823 63),(R Z1452 u61 61),(R Z1452 u61 61)⟩⟩,⟨⟨Z513,Z1847,Z3719,Z513⟩,⟨(R (R Z895 u66 66) u114 114),(R (R Z2220 u105 105) u123 123),Z4065,(R (R Z895 u66 66) u114 114)⟩,⟨(R (R (R Z1215 u72 72) u96 96) u120 120),(R Z2434 u127 127),(R (R (R Z1215 u72 72) u96 96) u120 120),(R (R (R Z1215 u72 72) u96 96) u120 120)⟩,⟨(R u62 Z1490 62),(R u128 (R u124 Z3097 124) 128),(R u62 Z1490 62),(R u62 Z1490 62)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1582 u96 96) u127 127),Z3373,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z622,(R u70 Z1949 70),Z3833,Z622⟩,⟨Z993,(R u124 Z2263 124),(R (R Z4125 u50 50) u114 114),Z993⟩,⟨Z1353,(R Z2645 u123 123),Z1353,Z1353⟩⟩,⟨⟨Z368,Z1695,Z3519,Z368⟩,⟨(R u7 Z701 7),(R (R Z2033 u8 8) u48 48),Z3883,(R u7 Z701 7)⟩,⟨(R Z1053 u69 69),(R Z2326 u125 125),(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u124 Z1405 124),(R u62 (R u56 Z2755 56) 62),(R u124 Z1405 124),(R u124 Z1405 124)⟩⟩,⟨⟨Z457,Z1783,Z3616,Z457⟩,⟨(R u65 Z821 65),(R (R Z2167 u105 105) u122 122),(R (R Z4041 u50 50) u114 114),(R u65 Z821 65)⟩,⟨(R u71 Z1144 71),(R u112 Z2368 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨Z1468,(R (R u56 Z2881 56) u64 64),Z1468,Z1468⟩⟩,⟨⟨(R Z522 u67 67),Z1852,Z3735,(R Z522 u67 67)⟩,⟨Z911,Z2225,Z4071,Z911⟩,⟨(R u57 Z1231 57),(R u128 (R u112 Z2471 112) 128),(R u57 Z1231 57),(R u57 Z1231 57)⟩,⟨Z1512,(R (R u62 (R Z3181 u61 61) 62) u64 64),Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R u32 Z1609 32) u64 64),Z3380,(R u70 Z277 70)⟩,⟨(R u6 Z642 6),(R u7 Z1962 7),Z3861,(R u6 Z642 6)⟩,⟨Z1002,(R u124 Z2269 124),(R (R Z4148 u50 50) u114 114),Z1002⟩,⟨(R (R Z1372 u89 89) u123 123),(R u56 Z2666 56),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z405 65),Z1724,Z3566,(R u65 Z405 65)⟩,⟨(R u71 Z723 71),(R u57 Z2067 57),Z4016,(R u71 Z723 71)⟩,⟨(R u70 Z1086 70),(R u62 Z2335 62),(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1415,(R (R (R Z2801 u114 114) u120 120) u126 126),Z1415,Z1415⟩⟩,⟨⟨(R Z469 u66 66),(R Z1798 u67 67),Z3668,(R Z469 u66 66)⟩,⟨(R u113 (R u65 Z837 65) 113),(R Z2191 u59 59),Z4051,(R u113 (R u65 Z837 65) 113)⟩,⟨(R u71 Z1153 71),(R u63 Z2398 63),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R (R Z1479 u89 89) u125 125),(R u57 Z2918 57),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨Z528,Z1880,Z3784,Z528⟩,⟨Z929,(R u112 Z2250 112),(R (R Z4083 u50 50) u114 114),Z929⟩,⟨Z1292,(R u112 Z2483 112),Z1292,Z1292⟩,⟨(R (R Z1531 u96 96) u126 126),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R Z1531 u96 96) u126 126),(R (R Z1531 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u1 Z1647 1),Z3415,(R u7 Z295 7)⟩,⟨(R u6 Z653 6),(R u71 Z1997 71),Z3874,(R u6 Z653 6)⟩,⟨Z1032,(R Z2297 u61 61),Z1032,Z1032⟩,⟨Z1378,(R (R Z2696 u114 114) u120 120),Z1378,Z1378⟩⟩,⟨⟨Z431,(R (R Z1744 u66 66) u114 114),Z3578,Z431⟩,⟨(R u71 Z730 71),(R u57 Z2076 57),(R (R Z4025 u50 50) u114 114),(R u71 Z730 71)⟩,⟨(R u70 Z1097 70),(R u62 Z2348 62),(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨(R Z1422 u96 96),(R u63 (R u56 Z2811 56) 63),(R Z1422 u96 96),(R Z1422 u96 96)⟩⟩,⟨⟨Z503,Z1833,Z3708,Z503⟩,⟨Z873,(R Z2196 u59 59),(R (R Z4056 u50 50) u114 114),Z873⟩,⟨(R u56 (R u32 Z1181 32) 56),(R u112 Z2413 112),(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,⟨(R u62 (R u32 Z1485 32) 62),(R u62 (R u57 Z2953 57) 62),(R u62 (R u32 Z1485 32) 62),(R u62 (R u32 Z1485 32) 62)⟩⟩,⟨⟨Z578,Z1892,Z3803,Z578⟩,⟨Z942,(R u124 (R u112 Z2255 112) 124),(R (R Z4106 u50 50) u114 114),Z942⟩,⟨(R (R Z1317 u89 89) u122 122),(R u121 (R u113 Z2531 113) 121),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,⟨(R u63 (R u32 Z1538 32) 63),Z3318,(R u63 (R u32 Z1538 32) 63),(R u63 (R u32 Z1538 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u63 Z1549 63),Z3339,(R u65 Z33 65)⟩,⟨Z612,(R u70 Z1938 70),Z3828,Z612⟩,⟨Z977,(R u112 Z2260 112),(R (R Z4116 u50 50) u114 114),Z977⟩,⟨Z1322,(R Z2619 u59 59),Z1322,Z1322⟩⟩,⟨⟨(R u71 Z312 71),(R u113 (R u65 Z1682 65) 113),Z3495,(R u71 Z312 71)⟩,⟨(R u70 Z679 70),(R u71 Z2004 71),Z3880,(R u70 Z679 70)⟩,⟨Z1045,Z2317,Z1045,Z1045⟩,⟨(R u32 Z1392 32),(R u113 Z2745 113),(R u32 Z1392 32),(R u32 Z1392 32)⟩⟩,⟨⟨Z450,Z1774,Z3613,Z450⟩,⟨(R u1 Z795 1),Z2161,Z4037,(R u1 Z795 1)⟩,⟨Z1110,Z2360,Z1110,Z1110⟩,⟨Z1456,(R (R Z2853 u120 120) u127 127),Z1456,Z1456⟩⟩,⟨⟨Z516,Z1849,Z3721,Z516⟩,⟨(R (R Z896 u66 66) u114 114),(R Z2221 u123 123),Z4067,(R (R Z896 u66 66) u114 114)⟩,⟨(R u57 Z1220 57),(R u128 (R u112 Z2464 112) 128),(R u57 Z1220 57),(R u57 Z1220 57)⟩,⟨(R u62 (R u32 Z1494 32) 62),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u62 (R u32 Z1494 32) 62),(R u62 (R u32 Z1494 32) 62)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1583 u96 96) u127 127),Z3375,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z625,(R u70 Z1950 70),Z3835,Z625⟩,⟨Z998,(R u124 Z2265 124),Z4126,Z998⟩,⟨Z1354,Z2647,Z1354,Z1354⟩⟩,⟨⟨(R u1 Z373 1),Z1704,Z3524,(R u1 Z373 1)⟩,⟨(R u71 Z714 71),(R u112 Z2042 112),Z3884,(R u71 Z714 71)⟩,⟨(R u6 Z1063 6),(R (R Z2327 u105 105) u125 125),(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1409,(R u62 (R u56 Z2767 56) 62),Z1409,Z1409⟩⟩,⟨⟨Z463,Z1789,Z3619,Z463⟩,⟨(R u65 Z824 65),(R (R Z2168 u105 105) u122 122),Z4042,(R u65 Z824 65)⟩,⟨(R u71 Z1148 71),Z2382,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R (R Z1476 u89 89) u125 125),(R (R u56 Z2883 56) u64 64),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨(R Z525 u67 67),Z1860,Z3746,(R Z525 u67 67)⟩,⟨Z913,Z2227,Z4072,Z913⟩,⟨(R u57 Z1232 57),(R u128 (R u112 Z2473 112) 128),(R u57 Z1232 57),(R u57 Z1232 57)⟩,⟨Z1513,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R u32 Z1610 32) u64 64),Z3382,(R u70 Z278 70)⟩,⟨(R u6 Z647 6),(R u7 Z1971 7),Z3866,(R u6 Z647 6)⟩,⟨Z1004,Z2276,Z4153,Z1004⟩,⟨(R (R Z1374 u89 89) u123 123),(R u124 Z2681 124),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1730,Z3572,(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z726 71),(R u57 Z2070 57),Z4017,(R u71 Z726 71)⟩,⟨(R u70 Z1089 70),(R u62 Z2337 62),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R u124 Z1416 124),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u124 Z1416 124),(R u124 Z1416 124)⟩⟩,⟨⟨(R Z473 u66 66),Z1799,Z3689,(R Z473 u66 66)⟩,⟨Z847,(R Z2193 u59 59),Z4052,Z847⟩,⟨(R u71 Z1156 71),(R u112 Z2409 112),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R (R Z1480 u89 89) u125 125),(R u57 Z2928 57),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨Z554,Z1883,Z3786,Z554⟩,⟨Z931,Z2251,Z4084,Z931⟩,⟨Z1294,(R u121 (R u113 Z2525 113) 121),Z1294,Z1294⟩,⟨(R (R Z1533 u96 96) u126 126),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z1533 u96 96) u126 126),(R (R Z1533 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u65 Z1670 65),Z3441,(R u7 Z296 7)⟩,⟨(R u70 Z664 70),(R u71 Z1999 71),Z3875,(R u70 Z664 70)⟩,⟨Z1034,(R Z2299 u61 61),Z1034,Z1034⟩,⟨(R u32 Z1380 32),(R (R Z2721 u49 49) u61 61),(R u32 Z1380 32),(R u32 Z1380 32)⟩⟩,⟨⟨Z434,(R (R Z1745 u66 66) u114 114),Z3589,Z434⟩,⟨(R u71 Z732 71),Z2117,Z4026,(R u71 Z732 71)⟩,⟨(R u70 Z1100 70),(R Z2351 u48 48),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1428,(R u56 Z2813 56),Z1428,Z1428⟩⟩,⟨⟨Z504,Z1837,Z3710,Z504⟩,⟨Z876,Z2214,Z4057,Z876⟩,⟨Z1190,(R u112 Z2415 112),Z1190,Z1190⟩,⟨Z1486,(R u57 Z2956 57),Z1486,Z1486⟩⟩,⟨⟨Z579,Z1895,Z3806,Z579⟩,⟨(R Z947 u67 67),(R u112 Z2256 112),Z4107,(R Z947 u67 67)⟩,⟨(R (R Z1318 u89 89) u122 122),(R u121 (R u113 Z2532 113) 121),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,⟨(R u63 (R u32 Z1541 32) 63),Z3319,(R u63 (R u32 Z1541 32) 63),(R u63 (R u32 Z1541 32) 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1796740 ok1796740)
