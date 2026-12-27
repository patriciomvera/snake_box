import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2312359 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3260685) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 125908377215173) (lf 69825364451359)) (node (node (lf 10256632915856673923090) (lf 3277149) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 132503030849709) (lf 129206509461699) (lf 130307497435301)) (node (node (lf 14832378013) (lf 126456051843126) (lf 14832378013) (lf 14832378013)) (lf 279256166205636634) (lf 1080987069898653896) (lf 68726792478797)) (node (node (lf 55528357437477) (lf 139653681234026) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309487) (lf 414381199000682522) (lf 141303419314353))) (node (node (node (lf 630813) (lf 3162395) (lf 630813) (lf 630813)) (lf 7315267629) (lf 12027736546106405347394) (lf 1843297)) (node (node (lf 119307280507029) (lf 1245208) (lf 119307280507029) (lf 119307280507029)) (lf 3959840787) (lf 13758980293) (lf 57731273498665)) (node (node (lf 3468267126628559306774) (lf 116561118134336) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 68723839311931) (lf 121510599237829) (lf 130307900350669)) (node (lf 56628540137507) (lf 35738356162593) (lf 51133398294605) (lf 141304224653501))) (node (node (node (lf 1543675923) (lf 3195179) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 3837319124235667931144) (lf 141302345474257)) (node (node (lf 50031738724379) (lf 102265856147496) (lf 50031738724379) (lf 50031738724379)) (lf 104465954168982) (lf 7449731147) (lf 128108608659657)) (node (node (lf 35736342732825) (lf 138551887888456) (lf 35736342732825) (lf 35736342732825)) (lf 864795044787617948) (lf 51682952658966) (lf 9298240007367613317292)) (node (lf 1035927981128999074) (lf 9445602264933327044768) (lf 139103322218715) (lf 17181958334))) (node (node (node (lf 1243008891927830546) (lf 3195205) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 12819226795) (lf 8560262138234951729288) (lf 1892515)) (node (node (lf 2214830107) (lf 1736788) (lf 2214830107) (lf 2214830107)) (lf 101717107875993) (lf 62128917192777) (lf 60480388161578)) (node (node (lf 1008911880453079192) (lf 126458870415456) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 34638576148511) (lf 6510288921) (lf 110620845065368920025317422)) (node (lf 128104984289417) (lf 55530236715075) (lf 9298154428528259072156) (lf 1157564759124213952)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 1026937276696404162) (lf 123710025195727)) (node (node (lf 86871620378770) (lf 3342687) (lf 86871620378770) (lf 86871620378770)) (lf 106114751766697) (lf 1053955576194228418) (lf 61029808136231)) (node (node (lf 8117414157133615939732) (lf 139650191573046) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 5704933395) (lf 62129722662957)) (node (lf 125905692565667) (lf 140200551866527) (lf 121510733373595) (lf 1153054011597390000))) (node (node (node (lf 1679517) (lf 3211553) (lf 1679517) (lf 1679517)) (lf 3984766962290204688420) (lf 113263121064130) (lf 53332555735073)) (node (node (lf 88520954912905) (lf 109961363914776) (lf 88520954912905) (lf 88520954912905)) (lf 34638441930775) (lf 14832771277) (lf 7047274537)) (node (node (lf 10671579287) (lf 126456722931776) (lf 10671579287) (lf 10671579287)) (lf 68723839311901) (lf 120960776315076) (lf 139104396091621)) (node (lf 10847144912193109418018) (lf 292768064398032928) (lf 68725718605853) (lf 140754468700348))) (node (node (node (lf 3422740499) (lf 3178801) (lf 3422740499) (lf 3422740499)) (lf 7449485359) (lf 114912455614601) (lf 9445746397716005191888)) (node (node (lf 102815008792731) (lf 119858042454056) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 14027448523) (lf 128108608430249)) (node (node (lf 10625612834976808796184) (lf 125358553464916) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1135012671898615964) (lf 729173) (lf 69826572574823)) (node (lf 22542605918217) (lf 5033730115) (lf 121510733455517) (lf 141304359002353))) (node (node (node (lf 117108525703317) (lf 3162439) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622121) (lf 58829979623499) (lf 1876069)) (node (node (lf 2214830101) (lf 1884262) (lf 2214830101) (lf 2214830101)) (lf 101717040758936) (lf 114912858317001) (lf 15906726091)) (node (node (lf 2885984291) (lf 139653010145376) (lf 2885984291) (lf 2885984291)) (lf 69823216672815) (lf 119311307448473) (lf 62129856946225)) (node (lf 8560118005452542083208) (lf 55530505183301) (lf 53332690034767) (lf 3187075)))) (node (node (node (node (lf 40134926082057) (lf 3326223) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064422562) (lf 4899528771) (lf 140202833862815)) (node (node (lf 18143619768341) (lf 3211631) (lf 18143619768341) (lf 18143619768341)) (lf 864788446912544936) (lf 7315497035) (lf 495453140528185382)) (node (node (lf 4228128799) (lf 123157785346106) (lf 4228128799) (lf 4228128799)) (lf 104466222637226) (lf 6107586627) (lf 68726792429613)) (node (lf 125355869642914) (lf 9371810785588751548590) (lf 999920078253801626) (lf 671794))) (node (node (node (lf 647199) (lf 3227941) (lf 647199) (lf 647199)) (lf 15906218155) (lf 44535120453701) (lf 436900846807679008)) (node (node (lf 119309428007061) (lf 125354526933016) (lf 119309428007061) (lf 119309428007061)) (lf 279253966913945638) (lf 15906611405) (lf 62129454227497)) (node (node (lf 14966579351) (lf 139650862661696) (lf 14966579351) (lf 14966579351)) (lf 11658900734477227884572) (lf 120960574849172) (lf 139104396091565)) (node (lf 100617059377319) (lf 141300197744817) (lf 68725987057741) (lf 69826438225983))) (node (node (node (lf 10134659219) (lf 3178813) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 114912455598217) (lf 9445746397715736690848)) (node (node (lf 102815008776339) (lf 128654135607336) (lf 102815008776339) (lf 102815008776339)) (lf 3825655849) (lf 14966972619) (lf 132506789159081)) (node (node (lf 123708011454623) (lf 138552693194836) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244511) (lf 6510288921) (lf 69826572574767)) (node (lf 3837174995301750325256) (lf 13356277955) (lf 139103322218709) (lf 141304358904001))) (node (node (node (lf 1677910035) (lf 3162443) (lf 1677910035) (lf 1677910035)) (lf 62126769446957) (lf 12175328513094859710530) (lf 57181383196708)) (node (node (lf 6241361941) (lf 2080894) (lf 6241361941) (lf 6241361941)) (lf 34638710399019) (lf 132506252353743) (lf 129758144315562)) (node (node (lf 11208532131) (lf 138553766936676) (lf 11208532131) (lf 11208532131)) (lf 106115691405487) (lf 119311240331416) (lf 508967238281003056)) (node (lf 58827831877675) (lf 11953940561512800755778) (lf 8523620447) (lf 3260675)))) (node (node (node (node (lf 11275534473) (lf 3277077) (lf 11275534473) (lf 11275534473)) (lf 4094009387) (lf 6912811079) (lf 1008928926708908190)) (node (node (lf 3246879176145877778452) (lf 3342703) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3959873587) (lf 6241755205) (lf 1908841)) (node (node (lf 6375596059) (lf 131953878499386) (lf 6375596059) (lf 6375596059)) (lf 104466155389082) (lf 414379549934633028) (lf 139104396091627)) (node (lf 30239724216359) (lf 9371806279240076607646) (lf 53332555817045) (lf 8389492796))) (node (node (node (lf 1695903) (lf 3211559) (lf 1695903) (lf 1695903)) (lf 12684992677) (lf 48933703852101) (lf 141302345490649)) (node (node (lf 7969822186296669536392) (lf 138548666662936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279253416822489110) (lf 6376005711) (lf 7584161865)) (node (node (lf 35736342749213) (lf 125357748158536) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021037) (lf 6375923735) (lf 9298240007368016167084)) (node (lf 127005875298467) (lf 7121298999747529801888) (lf 105180088500219139439820828) (lf 69826371108926))) (node (node (node (lf 1220629) (lf 3277119) (lf 1220629) (lf 1220629)) (lf 11879702699) (lf 128107668971721) (lf 1876163)) (node (node (lf 837756402579759250) (lf 1490998) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543129) (lf 53331750412361) (lf 1080992019110232232)) (node (node (lf 123708011454617) (lf 126458467762266) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956087) (lf 6510288981) (lf 69826438324303)) (node (lf 97318121824393) (lf 1630403) (lf 139103053717709) (lf 141304224555201))) (node (node (node (lf 30238650327059) (lf 3342667) (lf 30238650327059) (lf 30238650327059)) (lf 11216124835161333678124) (lf 120410282221763) (lf 15638241477)) (node (node (lf 12684861595) (lf 116560447045686) (lf 12684861595) (lf 12684861595)) (lf 34638576115739) (lf 132506252353737) (lf 62129722712109)) (node (node (lf 1368227) (lf 138553901154406) (lf 1368227) (lf 1368227)) (lf 106115691372703) (lf 51133398278219) (lf 132507057856721)) (node (lf 10994736874783114616866) (lf 117111747289283) (lf 6376087631) (lf 3211529))))) (node (node (node (node (node (lf 548899) (lf 3293453) (lf 548899) (lf 548899)) (lf 129205167038635) (lf 125908377247941) (lf 8523604047)) (node (node (lf 87421443301523) (lf 3342685) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783081) (lf 129207314800843) (lf 1062977070777794724)) (node (node (lf 12684861589) (lf 128655075131446) (lf 12684861589) (lf 12684861589)) (lf 279256166205571098) (lf 696403) (lf 68726792478765)) (node (node (lf 1315075283132653602) (lf 138554572243056) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 105015911309471) (lf 423388398255423514) (lf 1153054011597586640))) (node (node (node (lf 630829) (lf 3195163) (lf 630829) (lf 630829)) (lf 4094009381) (lf 113812943986883) (lf 53332690051153)) (node (node (lf 101715631349911) (lf 100065759117336) (lf 101715631349911) (lf 101715631349911)) (lf 11289668611578869858322) (lf 14832738507) (lf 7584161895)) (node (node (lf 10805829787) (lf 119859653066816) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 121510599237781) (lf 130307900350637)) (node (lf 56628540203047) (lf 35738221944865) (lf 68725718605909) (lf 141304224522429))) (node (node (node (lf 1812111379) (lf 3260715) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 3837319128084159971336) (lf 123709890896033)) (node (node (lf 50031738740763) (lf 105564391079976) (lf 50031738740763) (lf 50031738740763)) (lf 101167352037526) (lf 6375989319) (lf 128108608659625)) (node (node (lf 53328528777241) (lf 139651399532616) (lf 53328528777241) (lf 53328528777241)) (lf 1135012671898730668) (lf 1777753) (lf 62129856929895)) (node (lf 1035927981531652258) (lf 9445602263833815416992) (lf 123709890977949) (lf 140754602934462))) (node (node (node (lf 86321931657363) (lf 3227973) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 8560262142083443769480) (lf 1925315)) (node (node (lf 1946378261) (lf 1785946) (lf 1946378261) (lf 1946378261)) (lf 106115288604825) (lf 12396644407632502292552) (lf 495455339819909162)) (node (node (lf 1008911880453062808) (lf 128657893703776) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 69823216705591) (lf 5973286937) (lf 110621361578709332567638062)) (node (lf 6789194545579406164104) (lf 46734412128323) (lf 9298167940976408625308) (lf 1157564758318907584)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 1026937276964839618) (lf 140202833862875)) (node (node (lf 100066162573463) (lf 3178861) (lf 100066162573463) (lf 100066162573463)) (lf 132503030833321) (lf 1679437) (lf 60480119693382)) (node (node (lf 1302559) (lf 105565599039546) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 745555) (lf 68727060930637)) (node (lf 125905692598437) (lf 140200551833775) (lf 122610245001371) (lf 1153054011328954544))) (node (node (node (lf 1679533) (lf 3277089) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 126457260597442) (lf 436900847076180048)) (node (node (lf 101715631349909) (lf 116558433779736) (lf 101715631349909) (lf 101715631349909)) (lf 34638307680295) (lf 15906513101) (lf 57731273269289)) (node (node (lf 12819095707) (lf 128655746220096) (lf 12819095707) (lf 12819095707)) (lf 11658630518499585654812) (lf 990910679573102740) (lf 132507057823949)) (node (lf 96218610196643) (lf 292766964886405152) (lf 53332555767885) (lf 1153060608667254972))) (node (node (node (lf 5570224147) (lf 3211569) (lf 5570224147) (lf 5570224147)) (lf 3154468903) (lf 128107668906183) (lf 8302034753247350751392)) (node (node (lf 102814874558611) (lf 123156577386536) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558569) (lf 14027448519) (lf 132506789388489)) (node (node (lf 10625756950164884652056) (lf 126458065109076) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1564735) (lf 5973385241) (lf 62129856897103)) (node (lf 31338833174537) (lf 5570601027) (lf 139103053766861) (lf 141304359002337))) (node (node (node (lf 85772108734610) (lf 3211591) (lf 85772108734610) (lf 85772108734610)) (lf 62126769446959) (lf 58829979639883) (lf 59930162274341)) (node (node (lf 4093911069) (lf 1917034) (lf 4093911069) (lf 4093911069)) (lf 105565532782744) (lf 123709085573325) (lf 15906726059)) (node (node (lf 3422855203) (lf 126459138850916) (lf 3422855203) (lf 3422855203)) (lf 69823216672799) (lf 123709622395033) (lf 62129856716849)) (node (lf 8560118009301034123400) (lf 55531042054213) (lf 69825498701915) (lf 3195139)))) (node (node (node (node (lf 145138219417609) (lf 3178773) (lf 145138219417609) (lf 145138219417609)) (lf 1417261) (lf 56629748359235) (lf 140202699612367)) (node (node (lf 18143619768329) (lf 3244399) (lf 18143619768329) (lf 18143619768329)) (lf 1080961229026328744) (lf 5436448837) (lf 15638257831)) (node (node (lf 6375612447) (lf 125356808634426) (lf 6375612447) (lf 6375612447)) (lf 104466222637210) (lf 6107586579) (lf 110016382146554406048989228)) (node (lf 1368103) (lf 9371810785588751548574) (lf 120960977551514) (lf 2072701))) (node (node (node (lf 647215) (lf 3309861) (lf 647215) (lf 647215)) (lf 11879686309) (lf 48933166964805) (lf 436899747296051232)) (node (node (lf 6789122479188201341064) (lf 126454038577176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253966913945622) (lf 8707854109071898132676) (lf 7047258185)) (node (node (lf 14966841503) (lf 116561655005256) (lf 14966841503) (lf 14966841503)) (lf 106115557187757) (lf 6376022087) (lf 139104127590605)) (node (lf 127005338443943) (lf 141300197744801) (lf 68725987057693) (lf 8523726942))) (node (node (node (lf 10403094675) (lf 3195197) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 128107668906181) (lf 9445746396616225063072)) (node (node (lf 120407194820755) (lf 131952670539816) (lf 120407194820755) (lf 120407194820755)) (lf 3825655833) (lf 14966972615) (lf 1080992019110461640)) (node (node (lf 106113677893785) (lf 139652204838996) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956091) (lf 729161) (lf 69826438324327)) (node (lf 3837174995301750308872) (lf 13624713411) (lf 123709890928797) (lf 141304358772929))) (node (node (node (lf 30238650343447) (lf 3195211) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446953) (lf 12175328519692063703115) (lf 59380406452260)) (node (node (lf 6241624093) (lf 102266795671606) (lf 6241624093) (lf 6241624093)) (lf 33539064487979) (lf 123709085556937) (lf 1941613)) (node (node (lf 11476967587) (lf 139653278580836) (lf 11476967587) (lf 11476967587)) (lf 106115691405471) (lf 123159866572952) (lf 508967238012370992)) (node (lf 58827831894059) (lf 11953940565911115702338) (lf 6510338079) (lf 3326211)))) (node (node (node (node (lf 13423018121) (lf 3326229) (lf 13423018121) (lf 13423018121)) (lf 7315234859) (lf 56630151012419) (lf 1144037465621479582)) (node (node (lf 3246879176145877762056) (lf 3252619) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3691405347) (lf 7315497029) (lf 62129454243941)) (node (node (lf 4228112407) (lf 138550948364346) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 414379549934632980) (lf 132507057873101)) (node (lf 56628003282983) (lf 1581121) (lf 53332555817037) (lf 8389361724))) (node (node (node (lf 1695919) (lf 3227943) (lf 1695919) (lf 1695919)) (lf 15906218149) (lf 44535120437257) (lf 123710025179297)) (node (node (lf 7969822190145161576584) (lf 139648178307096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091735) (lf 7449747535) (lf 7584161833)) (node (node (lf 35736342749209) (lf 126457259802696) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021021) (lf 51682952757318) (lf 8855504637150434525356)) (node (lf 127005875364007) (lf 9445602264933595545776) (lf 105181121531399715726917660) (lf 69826371108926))) (node (node (node (lf 46730922074131) (lf 3309887) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 8560262142083443769540) (lf 1876131)) (node (node (lf 981871590655615122) (lf 1523770) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825541145) (lf 62128917192783) (lf 1925227)) (node (node (lf 864779649745649816) (lf 131956025983066) (lf 864779649745649816) (lf 864779649745649816)) (lf 69823350956079) (lf 5973385289) (lf 69826438324271)) (node (lf 128105521160359) (lf 1663171) (lf 139103053717661) (lf 141303419248833))) (node (node (node (lf 2080563219) (lf 3178833) (lf 2080563219) (lf 2080563219)) (lf 11216124835161333661736) (lf 129206375243971) (lf 15638241445)) (node (node (lf 14832345243) (lf 119858981978166) (lf 14832345243) (lf 14832345243)) (lf 32439015923739) (lf 1008921229322191048) (lf 68726792478821)) (node (node (lf 1400995) (lf 139653412798566) (lf 1400995) (lf 1400995)) (lf 140200686117047) (lf 423388948615282762) (lf 141303419347121)) (node (lf 102816082665643) (lf 125908377182403) (lf 8523604059) (lf 3178765))))) (node (node (node (node (node (lf 141841429446674) (lf 3326221) (lf 141841429446674) (lf 141841429446674)) (lf 102816082649251) (lf 954875284611965122) (lf 8523603999)) (node (node (lf 100615582834835) (lf 3162463) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 129207314768067) (lf 1892455)) (node (node (lf 14832345237) (lf 131953610063926) (lf 14832345237) (lf 14832345237)) (lf 270248416591036442) (lf 6107603027) (lf 68727060930661)) (node (node (lf 95119098552483) (lf 139654083887216) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866551) (lf 122610379350219) (lf 1153054011597586608))) (node (node (node (lf 147339658756124) (lf 3277083) (lf 147339658756124) (lf 147339658756124)) (lf 7315234853) (lf 127007083520195) (lf 53332690051105)) (node (node (lf 101715094462601) (lf 102264782405656) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 15906480331) (lf 62129454243913)) (node (node (lf 12819112095) (lf 123158187999296) (lf 12819112095) (lf 12819112095)) (lf 68723570860061) (lf 119311307415701) (lf 139104127639757)) (node (lf 10846928735012546469922) (lf 292768064666533936) (lf 51133398294557) (lf 140754468831452))) (node (node (node (lf 3422724115) (lf 3309867) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 3837319128084159954952) (lf 141302345441489)) (node (node (lf 10404224882845128286226) (lf 109962437656616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552431766) (lf 7449731143) (lf 132506789404873)) (node (node (lf 53330676293661) (lf 119860995244116) (lf 53330676293661) (lf 53330676293661)) (lf 1135012671898730652) (lf 6510288981) (lf 69826572574827)) (node (lf 1384489) (lf 1597507) (lf 121510733455565) (lf 140754602934462))) (node (node (node (lf 117108257235091) (lf 3293509) (lf 117108257235091) (lf 117108257235091)) (lf 855780697969082534) (lf 8560262142083443753096) (lf 1925283)) (node (node (lf 4093878299) (lf 1835104) (lf 4093878299) (lf 4093878299)) (lf 105565532897448) (lf 12396716465226540220488) (lf 59380809154602)) (node (node (lf 1335331) (lf 131956428636256) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 123709622493385) (lf 1974385)) (node (lf 8560118009301034123428) (lf 55531042021443) (lf 1826911) (lf 1157563658807279808)))) (node (node (node (node (lf 13020446866) (lf 3260687) (lf 13020446866) (lf 13020446866)) (lf 1053937981860438178) (lf 1026937276964864197) (lf 123710025195679)) (node (node (lf 100066162565266) (lf 3195245) (lf 100066162565266) (lf 100066162565266)) (lf 132504104607917) (lf 5167996997) (lf 60480119693350)) (node (node (lf 2214846491) (lf 109963645616186) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 680003) (lf 68727060930605)) (node (lf 94569275629730) (lf 140200551833759) (lf 122060556427466) (lf 9445818463007429755056))) (node (node (node (lf 13691617436) (lf 3178789) (lf 13691617436) (lf 13691617436)) (lf 11611234469) (lf 126457663250626) (lf 436900847076180000)) (node (node (lf 119307817394325) (lf 119856968712216) (lf 119307817394325) (lf 119307817394325)) (lf 34638307680279) (lf 14832738501) (lf 7584161893)) (node (node (lf 14966579355) (lf 131954281152576) (lf 14966579355) (lf 14966579355)) (lf 11658900736126696767532) (lf 120960776315028) (lf 132507057823917)) (node (lf 100616656707747) (lf 106115691421873) (lf 68725987057749) (lf 139104060407996))) (node (node (node (lf 3422773267) (lf 3309873) (lf 3422773267) (lf 3422773267)) (lf 4228243499) (lf 119311039013061) (lf 9445746397716005191840)) (node (node (lf 120407060603027) (lf 125355600674856) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558553) (lf 14966989007) (lf 132506789388457)) (node (node (lf 106113677910169) (lf 128657088397396) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244535) (lf 6510288969) (lf 62129856897071)) (node (lf 3837174995301750325284) (lf 5033746499) (lf 139103053766813) (lf 141304359002305))) (node (node (node (lf 116558702747794) (lf 3227975) (lf 116558702747794) (lf 116558702747794)) (lf 35737416605737) (lf 58829979607107) (lf 59380608049220)) (node (node (lf 6241394717) (lf 1966192) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 123709085573321) (lf 130307900137643)) (node (node (lf 2886000675) (lf 128658162139236) (lf 2886000675) (lf 2886000675)) (lf 96111964126363120197550110) (lf 123159866671304) (lf 62129722499121)) (node (lf 8560118009301034107016) (lf 55531042086981) (lf 53332690034719) (lf 3219847)))) (node (node (node (node (lf 145140366901257) (lf 3195157) (lf 145140366901257) (lf 145140366901257)) (lf 3288703019) (lf 5302198343) (lf 140202699612319)) (node (node (lf 31337759301641) (lf 3285391) (lf 31337759301641) (lf 31337759301641)) (lf 1080969475564880044) (lf 6241787981) (lf 15503777959)) (node (node (lf 2080595991) (lf 126456320278586) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 1744981) (lf 110016824881924623630434348)) (node (lf 30239321546787) (lf 9371810785588751483038) (lf 122060489179290) (lf 68726792364093))) (node (node (node (lf 148439304618014) (lf 3326245) (lf 148439304618014) (lf 148439304618014)) (lf 12685025453) (lf 48933703852103) (lf 141302345490653)) (node (node (lf 7969714099905612644488) (lf 128653061865496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 252231819058266134) (lf 1695823) (lf 7047258153)) (node (node (lf 8191210140627843104918) (lf 119860189937736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187741) (lf 6376022039) (lf 139104127590573)) (node (lf 127005875314855) (lf 141300197728441) (lf 68725718556749) (lf 8523726910))) (node (node (node (lf 10403111059) (lf 3277117) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 119310502109321) (lf 1892581)) (node (node (lf 120409073901723) (lf 138549740404776) (lf 120409073901723) (lf 120409073901723)) (lf 35737953443865) (lf 999913480378728646) (lf 1080992019110461608)) (node (node (lf 123705863938201) (lf 123159932829786) (lf 123705863938201) (lf 123705863938201)) (lf 35738356211759) (lf 729113) (lf 61030076833871)) (node (lf 101716168335525) (lf 1614019) (lf 139103322218701) (lf 141304224686305))) (node (node (node (lf 2080579607) (lf 3244363) (lf 2080579607) (lf 2080579607)) (lf 11215908654132681343016) (lf 120410416455883) (lf 486445941139210276)) (node (node (lf 10805813403) (lf 105565330604086) (lf 10805813403) (lf 10805813403)) (lf 33539064487963) (lf 132505178579145) (lf 62129722712165)) (node (node (lf 1351843) (lf 128658296356966) (lf 1351843) (lf 1351843)) (lf 140200686117051) (lf 1794139) (lf 508966138500743216)) (node (lf 58827831861283) (lf 117111478853827) (lf 69825498701903) (lf 3350935)))) (node (node (node (node (lf 13423149193) (lf 3227927) (lf 13423149193) (lf 13423149193)) (lf 3288703013) (lf 6912794691) (lf 1144037465621381278)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (lf 3691405331) (lf 7315628109) (lf 7047274597)) (node (node (lf 6375596055) (lf 139650460008506) (lf 6375596055) (lf 6375596055)) (lf 35738222026797) (lf 396363501956268052) (lf 132507057873069)) (node (lf 56628540153895) (lf 35738356260913) (lf 68725987057755) (lf 68726725247036))) (node (node (node (lf 13825851550) (lf 3309863) (lf 13825851550) (lf 13825851550)) (lf 15906349229) (lf 48933703852041) (lf 123710025113761)) (node (node (lf 7969822190145161560200) (lf 1376296) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642742935) (lf 5302214727) (lf 7047028777)) (node (node (lf 53328528793625) (lf 128656283091016) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472877) (lf 51682952757270) (lf 9298240007368015970476)) (node (lf 819750800968704162) (lf 9445602264933595545760) (lf 123709890978005) (lf 141304358756543))) (node (node (node (lf 46731190509587) (lf 3350935) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 7969930299079227113608) (lf 1925351)) (node (node (lf 981886983818403986) (lf 1572928) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288719529) (lf 53331750395977) (lf 61030211084363)) (node (node (lf 1008894837821505688) (lf 139652607492186) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 69823350956063) (lf 5973385241) (lf 69826438291535)) (node (lf 128105521160357) (lf 1613893) (lf 8265136760400524181660) (lf 1157564759124345056))) (node (node (node (lf 3691175955) (lf 3211601) (lf 3691175955) (lf 3691175955)) (lf 97318524526761) (lf 129207314784459) (lf 15906676933)) (node (node (lf 10805813397) (lf 123157516910646) (lf 10805813397) (lf 10805813397)) (lf 2287666513556575436826) (lf 1080978823360118984) (lf 59930565189709)) (node (node (lf 1351717) (lf 131957099724906) (lf 1351717) (lf 1351717)) (lf 140200686117039) (lf 423388948615282714) (lf 132507057660081)) (node (lf 129204361732267) (lf 117111747322053) (lf 6376087583) (lf 3195149))))) (node (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 1026932878649893058) (lf 105785658228184424664121374)) (node (node (lf 100615985504407) (lf 3318163) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607919) (lf 981897982156300482) (lf 57731273252903)) (node (node (lf 14832607389) (lf 138550679928886) (lf 14832607389) (lf 14832607389)) (lf 279255615845777434) (lf 5704933443) (lf 62129722662989)) (node (node (lf 125905424130211) (lf 139654889193596) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 122610379350171) (lf 1085497268139327664))) (node (node (node (lf 1417373) (lf 3178785) (lf 1417373) (lf 1417373)) (lf 7315365933) (lf 127007486189767) (lf 53332689952801)) (node (node (lf 119309428007063) (lf 105563317338136) (lf 119309428007063) (lf 119309428007063)) (lf 34638441930791) (lf 14027432133) (lf 7047274569)) (node (node (lf 14966595743) (lf 125357211287616) (lf 14966595743) (lf 14966595743)) (lf 68723839311917) (lf 121510330671253) (lf 139104127639725)) (node (lf 10847144907794660253730) (lf 292768064666533920) (lf 68725718605901) (lf 140754468831420))) (node (node (node (lf 1812127763) (lf 3326251) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 128106595147973) (lf 141302345441441)) (node (node (lf 10404368998033204142098) (lf 116559507521576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465886920854) (lf 7449862223) (lf 132506789404841)) (node (node (lf 53330676293657) (lf 123159530176596) (lf 53330676293657) (lf 53330676293657)) (lf 1135011022429847708) (lf 5973385289) (lf 62129856929839)) (node (lf 26940786663461) (lf 4765294659) (lf 139103053766869) (lf 17114579134))) (node (node (node (lf 117108525670547) (lf 3342661) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 1663051) (lf 1053968771944300706)) (node (node (lf 6241361947) (lf 1867876) (lf 6241361947) (lf 6241361947)) (lf 105565532897432) (lf 12396716473473078771788) (lf 60480320782378)) (node (node (lf 2617548835) (lf 138553498501216) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 123709622493337) (lf 62129856946257)) (node (lf 8560081976655523119240) (lf 46734412161093) (lf 6510338139) (lf 3162371)))) (node (node (node (node (lf 1122313) (lf 3293455) (lf 1122313) (lf 1122313)) (lf 1053944578930204834) (lf 1630279) (lf 140202833862863)) (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (lf 132504104607913) (lf 6241755211) (lf 57181517430822)) (node (node (lf 2214846487) (lf 116560715481146) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 679955) (lf 68726792429645)) (node (lf 125355601207458) (lf 7084410014100092207262) (lf 122060556427418) (lf 679987))) (node (node (node (lf 385055) (lf 3195173) (lf 385055) (lf 385055)) (lf 12684992683) (lf 1646665) (lf 436900847076114464)) (node (node (lf 119307280490633) (lf 123155503644696) (lf 119307280490633) (lf 119307280490633)) (lf 30239992635415) (lf 15906480325) (lf 62129454227529)) (node (node (lf 12819095703) (lf 138551351017536) (lf 12819095703) (lf 12819095703)) (lf 11658900736126696767516) (lf 118761551593620) (lf 139104396091597)) (node (lf 127004935774371) (lf 141300197744829) (lf 53332555767837) (lf 2089087))) (node (node (node (lf 3025491222364862709779) (lf 3195187) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449468971) (lf 128107132035269) (lf 9445746397716005126304)) (node (node (lf 120409073885339) (lf 126455112319016) (lf 120409073885339) (lf 120409073885339)) (lf 4362543159) (lf 13893198023) (lf 128108474212521)) (node (node (lf 123705863954585) (lf 131955623329876) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244527) (lf 794713) (lf 69826572574799)) (node (lf 3837174991453258285064) (lf 369335856072785987) (lf 123709890928845) (lf 141304358904033))) (node (node (node (lf 1237015) (lf 3342663) (lf 1237015) (lf 1237015)) (lf 62125695672361) (lf 12175256455500821782594) (lf 59380608049188)) (node (node (lf 4093878293) (lf 2064508) (lf 4093878293) (lf 4093878293)) (lf 34638710399027) (lf 132505178595529) (lf 15772246187)) (node (node (lf 3422871587) (lf 131956697071716) (lf 3422871587) (lf 3422871587)) (lf 106115691405495) (lf 123159866671256) (lf 508967238281003088)) (node (lf 1400875) (lf 11953868503918762827842) (lf 6510338127) (lf 3227907)))) (node (node (node (node (lf 110512261243017) (lf 3227925) (lf 110512261243017) (lf 110512261243017)) (lf 3020251173) (lf 56630151028807) (lf 1144037465621479630)) (node (node (lf 18143619751945) (lf 3309935) (lf 18143619751945) (lf 18143619751945)) (lf 1080969475564880040) (lf 7315529805) (lf 127558852591782)) (node (node (lf 4228112411) (lf 128655343566906) (lf 4228112411) (lf 4228112411)) (lf 103366643761306) (lf 51132995625029) (lf 132507057873125)) (node (lf 56627600613411) (lf 9371810785588483047582) (lf 1810525) (lf 8389492828))) (node (node (node (lf 1433759) (lf 3162407) (lf 1433759) (lf 1433759)) (lf 15906250925) (lf 44535120453641) (lf 123710025179345)) (node (node (lf 7969822190145161576596) (lf 131951596797976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 279253966913847318) (lf 5436465223) (lf 57731139051561)) (node (node (lf 1318945) (lf 123158724870216) (lf 1318945) (lf 1318945)) (lf 139101174472891) (lf 5570617367) (lf 9298240007368016167116)) (node (lf 100617059360931) (lf 141300197728433) (lf 68725718556701) (lf 8523595838))) (node (node (node (lf 84672462880915) (lf 3309885) (lf 84672462880915) (lf 84672462880915)) (lf 4058562945784431853606) (lf 128106595131529) (lf 1925349)) (node (node (lf 120409073868947) (lf 139649252048936) (lf 120409073868947) (lf 120409073868947)) (lf 4362543145) (lf 1712209) (lf 1049465172316979368)) (node (node (lf 123708011454621) (lf 125358956118106) (lf 123708011454621) (lf 123708011454621)) (lf 35738356211743) (lf 53332287332425) (lf 61030076833839)) (node (lf 128104447402149) (lf 13624729795) (lf 139103322218653) (lf 141304224686273))) (node (node (node (lf 3691192343) (lf 3293515) (lf 3691192343) (lf 3691192343)) (lf 11216124826914795126824) (lf 129206509478091) (lf 15906709733)) (node (node (lf 10537361557) (lf 109963377180726) (lf 10537361557) (lf 10537361557)) (lf 34638576115755) (lf 132506252353741) (lf 68727060930667)) (node (node (lf 11476983971) (lf 131956831289446) (lf 11476983971) (lf 11476983971)) (lf 106115691372719) (lf 52233044189259) (lf 141303419347177)) (node (lf 10994520702001000833058) (lf 125907571876035) (lf 69825498701855) (lf 3178761)))) (node (node (node (node (lf 368669) (lf 3277079) (lf 368669) (lf 368669)) (lf 4094042157) (lf 6912860231) (lf 1144036915530023070)) (node (node (lf 101715094462613) (lf 3219847) (lf 101715094462613) (lf 101715094462613)) (lf 3959840803) (lf 14027432139) (lf 57731273498697)) (node (node (lf 6375858207) (lf 109964048269376) (lf 6375858207) (lf 6375858207)) (lf 35738222026781) (lf 414379549934518292) (lf 139104127639781)) (node (lf 56628003266595) (lf 35738356260897) (lf 53332555816989) (lf 141304224653533))) (node (node (node (lf 1204243) (lf 3162411) (lf 1204243) (lf 1204243)) (lf 8707709976289488486564) (lf 3837319128084159971396) (lf 141302345490593)) (node (node (lf 1269787) (lf 100066832859176) (lf 1269787) (lf 1269787)) (lf 104465954168998) (lf 6375989323) (lf 132506789404901)) (node (node (lf 53330676293663) (lf 131954818023496) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472861) (lf 48384015122454) (lf 9298226494919463764140)) (node (lf 1035923583082487970) (lf 9445602264933595480224) (lf 123709890977997) (lf 17181958366))) (node (node (node (lf 46731190542357) (lf 3178821) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 8560226109437932765320) (lf 1892547)) (node (node (lf 1286173) (lf 1638472) (lf 1286173) (lf 1286173)) (lf 106115288719513) (lf 62128917192781) (lf 60480388161610)) (node (node (lf 1008911880453079196) (lf 125359358771296) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 34638576148527) (lf 6510288969) (lf 69826438291503)) (node (lf 128104447385737) (lf 46734143692867) (lf 9298167940976811278492) (lf 1157564759124345024))) (node (node (node (lf 3691241495) (lf 3342673) (lf 3691241495) (lf 3691241495)) (lf 106114751783085) (lf 120410416439491) (lf 130307766132933)) (node (node (lf 12684894365) (lf 125356540198966) (lf 12684894365) (lf 12684894365)) (lf 279256166205636650) (lf 1080987069898670284) (lf 59930565189677)) (node (node (lf 55528088969251) (lf 138554169589866) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117023) (lf 423388948615217178) (lf 141303419314385)) (node (lf 102815948431523) (lf 125907840344261) (lf 69825364451407) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p2312359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x142c29d4b85820a192a068c0d100192e0e37b8798970316744a24b7f8bd62afa3f5c7eb00092196443886496fb16745394b7b84ea1fb601287ed1095218e44d886296f31d245434b7790fa218644f886096eb273c29e4b7382e606425b8c05301ee01b25b7c17706212db60d0868c96d717ac5784b6989ca26b64d6803496cf08241884b658b3a2b8a5acc3dd081e2d625b1c12301ea05725b0c1370c6128e651c800c96bf001c0444b5d83de27725adc48300792d6626b845c96af0c6c3cc4b558e0a1e625a9c59d0f2d2d46285894494671f6c27c878a8e731cb451947378e6e00ac39c4b4f806a201c4244869913a21a25a6c7490d192d2e0da82be96931ac45624b4785320d8c1804b4586a623d25a1c029004e1cea5a0c58d047a0e4e07c89d700590e461c9803707212cfe20c8540967b01dc2a04b3b8b661e6c075862c96730dac59bc6050f6d2cd62ed85d9005917562ea85d700592cce25b853a96630ed41d782be965f00a40158340965b15145604b2b8d3a1a3a594c917064224aa593c4ab09f52c961a682b096470e1c3e04807913a201a590c3d309112c7e0818a2a963b1f1c3df83750fc92c6e01a8081101a225440f4b1984e61dd258bc6ef0b292c563a98ad6956b002402a8ab496271bbc18c4b118ed60ea2587c3b9161b0d2c3da4b0b8a16179c2a7853a961317ac56f4b078e922bfa582c54d16071064580c4e1087d2bfe2f587b295fb0d4c3da4afb8d961e3257cc2b3139e0ac2405c80b00692bde20c853e95eb1ca45594af38a1614f2578c7530f652bbe1b187b695db1f345294aeb8a16179c29e4ae98012035c55a4ae78e0a19b2572c5970f352b8e382879695c31d0c3454adf89c2157c3154add873e18b2568c56115a12b6e379866c93cf279c01a4ad98e921eca56bc19d0d192b5600380090ccd2b4e2818a7895a3051c3164acf84e60742566c5491597140c29e4ac980de14f2563c0770a792b16139877095870fac28c4ac18a06146255fc7450f652af62e3858c95771bd43374ab98d66277a3fdc02508de21c43fd4ab785322a0255ac4890b292ace3e487a69563140c28d4aaf8f921e92556c7530d152aae270876e955313843ba4aa78ea61a321f4c3e90cd92a9628687e6954717942c64aa180ee2a6254fc5970f592a7637d8798953706743474a99869a0aca54bc6fd07da19b254ac6f50d5a19b23f5c89f0fd52a4e0a383aa908f0514404c80900691fd6423846f0fea21e2548c223043a0eaa547c6e70dc212442374a8d8ea62922545c1470c612a2620c868e950f17c43d94a858dea29ea541c7fb00492a06281879094ff0c6c3cd4a7d8b5a1e5a53dc6b314e11fa61a583108fcf1fa43f34a79883214ea53bc6fb0f2d29d6379879694e71bdc3cb4a7187d619b244bc0350ec2203c443889694df11b423489b290e32274438434587a612842054343868a009c1a149fb8fae29b44fa872f13f529b63d487a70bb628aa516c4f7145929ae16e8a69836a07aa4fac33f13e9299e16e82be94c7298c532c5d50e661e92531c9ff0f4a1e9c2eb89f4890f275c2434a61896200b42eb873e94bf12b42054a5b94ae1ccc39a8a5a94bb295c398872f14b726ec0168a59867e1ea252bc7a50f4e0cf44dd48c5918a24ec35b88ce918b1a7c35088c4937717344dd4a5589de1e2a529c37b0f8529462b58650943704042588a1a949f0a3c1dd4a4d850a1e2a525c363142129261ac87b4948f17c4522c3590f6d216601a836d101a225442c4853913e214a521c5fb14830d4c3db4a3f8d4626aa50ec4b91439221644e8884947b0a0c1dc4811806a1fd44084a3b89c218c251cc0d70b2928de06b8318946b0cdc3d44a338e5600b2518c75d0f6528be397878c945b1cac3c64a2b8e5e286a514c7490d15289e1b782c0944b1d7c3da4a2384c600f2510c40f0d15287e2fa8631143b12ec3d94a1b8e6200b250cc3fd0a51285e14c82b0904322744104a158bca1eda509c7b7098e1ed2411c89f104528462f887b6941f0cdc1894a0d8a7613143d94a0b8e9e1eca504c5fb0f6d281e14783c0940b13c43c44a03880600b2500c3210f3527fe39a802c93fb17943d949fb8bb21e924fcc5eb0f6d27de2de858e93eb0cf401649f38e921ed24f8c59d0f3527be20b868a9077226c41d49ed8f9a1e924f5c41f0a76131c34549e9881e14ea4f3c80b10db226c43649e58ea61ed24f1c7d50f49278628585f9083e14ea421c825112a210a4efc3eb0ce1275e25189d693bb1bd437049db8df61b7a4ecc74312c1275e25287a493ab07ec18a49d38f921efa4e8c6f50cd9273e03f807d134127363a1876e9397041c18949c9862604cc2c749c781ae163a4e2c40f09a9270e03b82b29383067415849bf8c2a26f6309803c9377172c01649b9867626a2404c8090ffb00943f6c7ed0ff926de3a1868c8fcf1f9c00249b58cca00324d9c005004a1f9c44e87fa93631ab433749ad935a201a4d7c871135b227443d49ab88321a2a4d4c7270e4a00b24d3c483134b184c2c649a386c61ed24d0c1a10346267e00280350fd6227c404499d901200d24cdc2990f21266647486a311d9265e16b88be932b252c351894e9327150c4c58529080226462a78553126d263e46c82cf11b926364c6896b0d4625ba4c6c69d0d5a25da4c5c5490a9e251a4c4c0f70059) (ReplayFast.packedGroup 6 0x330e20883ce998303042be4cbf825a164a65ec149105720044154cbb8c6212543164ca78d7a00446534cb981ee014c0354cb7833a285a65ac71f0f5932ce191879904360bfa658c36706ca267226cc4d9082a110a653ca1d098a110a61ac711110d306614c8c1885f30be447888e5186a15842f887b716760d9c1b28ca90b6232c4653899c996323c43d98a310eb232be4748cad8cba23aa655c067021132a63db836506ce1e6c3cb862b18b60c8c24b880898ff0bfc18182a1018d30d64728c350b6216cc2f887b706ce0d941a98a0f18fe329e3fe8c9b86461e643888703193530d6472879b0f2e280419183250be21edc1b38365141e30d2652c6b50d5230844734ca394222392650c49f09f5327e1908c9d828e0e9a61acc5b100e324441384971869326e60f88e6970316b45c04c9992961d244a74115822a011c06348818d4219c22dcc5b90fe62202616c5b11859325e2a0853b0096020264ac0410a1e14f2648c7fd19222672649c28d0f1932462fa8c5b143a323e2d88c8d97fa18c2645c4010d05322650e862e990f10042944c858a1e011c29e4c8387f614a2640c825018d31fe414899d143a05243184c7d90422a0a506c603141931ce3018a3098b717d462d42f985da0be447888ef18e623842e38b410bca2fc4624c5c70f4a1ea46248b4098f723b43a488e898f323ac3a288ec98ef1ea43d38735137531ce47288bd18e6284263ac559100e26746228c690a3614641f683e5150601743f54c7391de0d9c1b2835311ba296c47386b518e50f8e4fa87aa80b71564403899d188a016c634851a80b7017c02d8a8307c61faa639ca5b11ce15d452b8a5d18161bcc47688eb0e8a2a5454b86df157e0f9425f846f18e320dc4ce4c6f898a14ea636c75312c531ae4b2874512c531a628385090fd5319e403899d10161fbc5418c4507c531960bb820a98c724c41a6890898c317c45654c5f87d6147262ec24904a607321f1c50707c6146262dca1d0c5531663a489289087031c42181f898af25bc3a2896c98ab04fc1d34c5380220742628c82f1339313e38384df0edd312619f89f513ae12bc2c98c490a612d063d487a51682163a605cc030b9617346054c4d93521e9a625c4d1164131260298bd2988f25843a48964988b16bc2d587fc9887141c28487e6988316ac61646b78d6e277a61fc5130fdd30f6520892698771c54012888e98730d9c3db4433886610c43154c378a221e4261ac1490c6530ce0cd8197133d30c65788960985f166c616c4dd0c5530ae09b83be98531ca43c14c2784e60e920d4c1d303a2059c0d4486990d2217a612c97d09c224f2611c8711505308632a88e8983f195c475481b87e2018440d88668a8f307c4a38547126d307e2a2854d1265307626c880898370d8c4e04c1986c60aca17ccbeb11e223944718a0f0a162bfc3c8829f054214ec29e87b7098a046c1b282f91016160c1e687ee982f0d9c1b28808982b142c3c84c138fe22062608c8dd06a62842607c8170ffd303660185db0bb2302e4d489f50f4d30263db88f097eb2fd40624c0787ca1082602c6ff110d300e3d287a918030cfc4d44bff903a202a5fec14917f71fcc41544bd897a1084002886e97f316ac1f6851897ef179c4714bf5904626725f9c8dd05ae22f25f8c7b706a623725f7c8bd05a223625f6caef11b12fae5f585f10bf625525f5c9690bce25725f4c1fd0de12f9e26684d308c52f9626f84db10112f8e48b892b069a0c02226c44d08a61e1a5f0c9030df623fa5efc13101152f76269842c979b2d145e64bdb86a60d8c47a4b458f6e2bbc5a24bd197a22f664c086fb12e52f5e5778905157e240a5eac7430dbd2f4e09680d897a319b44b94bcf8df619b25e6c90b148a23ca5e4cbc912fa1bec4b74a9b91ae25ec54d89088c3700dc30e46178c3600e430b4bcb826202224ecc9d912c52f2637b870512d92f1e2a78555115d298e3cb8a298e0a239a507c54f11c9227e3c8868f113b14dc15a489b890a11f42c284070a5122560a382d50755223614c834d05962702443c1810cdd21de3ec8a6290e7151c569485d8d3628a2427c36f141d009642e8024800b2174002483590ba20d240dc85d103500d644380349083221c43b4801912a20023f9c8950fe51fc644a87f08fdf226c3f74831913620c240ec89b1039205e44d88168547227c151483f913e223241bc89f10e520be44f8840902b227c417480f913e2052406c89d107d201644e88368547213c1514035901e00d2400c80d0069009640280248fff1ffc01247f390020092002c7f300091fc63f880048fdf1fbc0024b3f8aa62cfa538c69f14e129763eb8a5c978b1d0c51f4b4d8d362d325b9c22d16e52c862508b20978715545634bc18536060c3374bbf820e178c5dec02b06912ed63eb8bb49777005c05d4bb98e8a1ed25dbc4830b192ed619b8a1b94360f0a5d9c64f0c9205642b84bb188322e1a5d7c7190f4d2eb60a983c297570d2c5084ba9802e118a5d3c48309a92e961b487b4974717c455f4ba1802e02f25cfc18b03d92e762fd87b28197032c0064b9b83de1b825ccc12d06252e5e27b864e94371e9c50d87a8972b1c6c38e802c9727080c1884807900e00d25c8c23104192e3e2218445078e0fca5c6c25504a60ac25c5c36b171317dc3db4803804a221c4014b878bf6)) (q (ReplayFast.packedGroup 6 0xfa638783e89c771f3471cc37d0f8138de32c8e358cb60032312c79b0c4a0e9a719c7b51426376c124899c9c6324bc48d8b25120d38be27c87db0ca538b66e4829b0fdd35866b0858e89bf137c2d58e0e9c5705142d7862c9c531d0c4754e27917a23a446c88dd111a236a712c271101133561e38cd49a9b140c6a64e23820601aa710c4af080d387e29485310ad201aa70ec5690169327616c8c9c9c3703e406c4e198ba2278a70bc7050cdd3856116820a9c27156428d415d82020572695c4b91a553846302835d0f71383e2f8862a9c1b1f2c3d24e0b93d61074703c473079d380e7028e0318ba381a704c53f098614f2701c66f110e380a703cc33133a073411087fc98bb066c62e868c98071f646014e058302380e0bf89b29c030b741b78b4a9bff0b741624dfd8f921f026fdc711064e1e626fcc7cb0f8137de2fd8abe9beb10646f9c50b0bce14ea6f8c08f05d504860618351024137be1368181039937ae2858dea9bdb135c22f4deb8bf614f26f4c4f10f05004e3fb80129bcf15ac22e4de584d62f926f1c35d101137862d68ac09bbf140c29f4ddd8c261f1a6edc11102261eda6ecc25d0529375e1c287c69bab0b7c0ac83b89ba704a40444dd183260b1a6e7c7d11b9b0dec3e04dcb84a209141d24dc9853a14243c84dc78c6612e42724dc58b5a1e6a6e1c76d0755370603b82b69b7f162c3784dbd8b461e6a6ddc5050b46146a6dcc4e10ee536de1c383109b6b08741d24db3840e0c626d8c207070e0c626d7c20d062d105630184150a7536b61ac89c29b57179c5e14da98e0a1e726d3c759100d369624c87969b47010c0624da184be08326cfc5eb0f6e15f41a58d9d817e0c4a6cdc7f310a9293e3eb8a4e9b3316d43cb4d97898236561e4846e9b27142c5e14d9180fe14f26c7c5ad15c536363f988550655362e19b831097130d9c5c44d898e9e180c3dc4d878a922ac26c2c3a901d60e926c1c7cb0f7d36062498495158135fe6be83a701da03a45584d7d81e603bc5584d7b8bce18aa6bcc74f0bea1eca505c603141535de03b80989aeb06c41bb82c4971b0da45c687b49ae70d641584d7189ca35be0a186329adb183c4e94d6b826e02ca621cc43105a060a6b4c41915c1359e281854b158d332e2308ccb08c9359634780751865358e1f683e51365358626885929abf04ac1c7463b82c6056c31d81250f853576093815e9ab71c44193879c9ab31c8c390802c9aaf00a4013873e9aab1064355868e9aa7107420f899e9aa30ce419d8b35005a12bc3d24d4f819e164a6a6c5e50a750f461e8842c9a9715442f78b3c9a9308c418b4d47862608bc18c4d458246192a6a1c24b02da07da6a0c2730d761dca692cd250cd933ae2718ceb10f934fe3cc879706520c9c24a8c9a9a7b049c0ad4d3b870a0c4269cc48d07dd34d638887989a671a6c3a4868b0e921ecc2618d350f6a34cc08f869b0e0a1dbc403887b0cda130c24985f109c534de3fe8d2c9a6b1d2434d87050ede10c43364d3384a22d32698c65f1a5f19840064d2d898634ae08f899c9a530acc12882b488231434208853e940714b429781071405349e367801708c117fe2ff8a309a4b0f742944d238bfe1eca690c4f70ca5347e0ac82df01793476282857c9a3701440354d19851a1e2268bc7d50f51345611a82929a271c143b74d118b6e16d460b4d0f8b4e16a460b4d0d8a923332685c1590c99342611e83409a0f111c1e884069a0b16f42964d0387ae133c2144d018bae1ea267fc64d0ca6133427e4cfd8f662afc3a4897499e721ec2714c039806175c6794cfb86ca33de3a887b493ff1ccc4ff4cf587ce10fa679cc03189a329e19e85d4994b17443d44c9b89c6325e012887e9823154c64b48498aca16f4643481d87e61af454185b10e161e5a35ec5b30ac30c943cd43f386460be63868798839f30443c988f111ca0be43f087dd0be21edc47285f1039d09e61918798839f0d941b387650736239445e81cf0abe2cec61682791936324213cc6bd0abe2cec65485ad185a1ecc0088ca7196209e460b8861064610643cc853b08821c4428683f2839f22f465287b311be0d941b3839b11ca073c16d88a1141e2cec65485970b6216b464888e1064615a43cc8c870e22239a13ccb3b195216c467a41cf86c60d941b38765073623942b08cf30eba201c40587f71092207400a8cf703a2073c10e827899ef1a245078c9699e70d8c1b283670eca0e6c4748cf3100e202c3fb8849107600540d48279003e008c67a45618ac22cec65485b119ee1d4c3ae88eb182e0c8c3cc871119f3195c4734cf78ac22cec65485b10eca23a46798cf586ca0d9c4088c1711320c8c3b087030f3133ce3ac8cac994b329445e42d585aa32be0a383a89823239447882f9182223bc3eb88ed0be232ba678c1970d1933be2948ced87a612842034ceb910e1ff2657c7b3157e1d246574ce98cba23a2673c709110d33962c78ce3997214c2670c419087d337e31581130c653376281895299b7137c24d876e99b3104466a4cd78b8e14b2415c82b029527a628189e899ab143429d4cd384de1c343b84cd1997a18c2667c0b9017603f40af4ccd8a0614ea665c4cb09fd33265e98592998f133c2444cbf997e16320fcc80d03f133062cf8cc097f718b4315810f0292137c5fd4cc58a9a138456f80ed0c61) (ReplayFast.packedGroup 6 0x1f125cdcb9b06213f0637b87709f7f0c7c5f2429583d607a411982949f7b00b420185289ddf3bbc3cd4fbb8cbe0032265c4cb08513ee62b38f650a593ede3f287be9f6b02e405980f502be191c3df4fb3850a1e1a7d8c6f102f6082a6d3c75b1b4d33d66c08cf49f5f0b7c5134fad836a0b0a56ec54f0be216b43cd8add14213eae3c08777047d3ea62c7858d019e11f40164b9386722e4a739c5d11ce53e9e7d388a7059e228a7d3c2d905a623d274dc8b505b224aa69ec6531a7a192216ac27305a9343e67d8e9b1a1e348e3a78d229a1f0d9c1f98d0f100e392274dccfb07e61edc5098601100e267474d8e489edf0d347b74fa58ba238327d1c34b13f13e861a989f89f3f06e40d686d89f3b1dfc3264f9b866a0ccc0164f9986763e5e19c802c9f2b1ea43d2833b13fd3e4e23488089f230ce459a4e3f8f9238fa7c7c3851da61f1c16382e11795390e3ea8e429f1b0dbc15f4e658bf6399273ac7b51426225a6dac2271ce935ce1118db4832b0b2c14d81951ae503762b485290a5a3e241fa800d00d2037406c8bd3007216343328b209f170c3c7ab4f8980ca3b1a7c3cf87119a1aa44b54f878d3a1ad44674f85844e36327c1c5070a1226827c0c3110626080c7bfc0cf00593df63628f7b884e1a5a7bcc69d0cd93dde38c86f09eeb17242e2802c95ef154c57b4f73847206427b8c98506b224b27b7c2cf01cd3db62d68a769ed719640064f69805a26ec23c858c973304cc5cc4f678a5a14c42b284069ecb173c2e9802c9ec7153453c4f618b8a164a7accf590de13d7e1a68f5d859e2be27adc6f10f823d663328f5784c2082a240c00b09020832722caff0b3214143a48e44960304a45804f55976e238a7a9c0fd02b53d4637b88ea9e9f03340064f4d82663ce27a5c32311b53d262f888e49e8f28244714f4591e23d0e1a58a1497572eac4784f418d3a23a279fc2f50af93cf63a988ea9c2f1b4470b4f3b85a6236279cc12b0b1d3cde3ed8e4e9e6b16645964f3380c2146a609cc1300c13cc674388ee9e5f1e44796c50311c13cae1c68f29871600f2793c19d0342060a792c32704e20e920fccd3f1631039e190829914023a1c1f98a1706020bfc24e80e70dee2a0c6e5816d03f13c8e00b856e9e4316b45004da38b0215ec08c8da29e3f019c02b4f1d8da21e3278dc1ef047d3c661bf8ee29e2f0a341e14f15825e015a789c58f11c53c462648ca09e1f01dc450408381060032786c15100793c2e69988ec8c7b18f40ab8b950f11299e0d88a669e1301340624f07827e2f92782c1af03d13c0e2698a229e0316344714eff950620340fb4efd8f6e1ecc2bd82550982225a34fc4190d3e1a2a77dc8db0532236277cc4a3091135ee2a28d7a9def04bc1c74ef58b2a163407d80d89de7009c2f14c9f92321c144894b0180aa0362514c8dd11b2228446d82cd069a327a357c797145223b22abc6af07d6155c5804ef191da38a671488e89ddf2e044a385a312a9127e264849f09fd3bb61a285950b1a03ec25685e29dd706c415f4ee982060d22773c38b0f813b962308463094e102a771c37d0079395e00b81ec9c2f005c0f54dad859a36b270ac69b1c2d2b5e3548ad69883155c62044d98a9a1362443c6a1110d12f61e684bc986b1a8461a4d7585ba35d269cc3c91a71319612f8c648cfb19f472b417382e63852770c461099611926e9c0551ba53b7e03280569dbb10743454edb880214c276cc363142d3b5e2d68b2c908f04fc4234ed58be6201a769c385057d3b46003806a9d9f002406c4ecd8bea28c26bbc1471aed3b2e111821f03993b262a78aea9b37366c1984a2194421172763c5690a593b165ab83c29d8706b415f4247874e0eac12382769d831f4475fc3750f813af634e866e9d771bd43b74eb986f6299a75bc6f50ee12aee3568aba9d6b1d7c3da82510d1934d61918d3490cb21944264eb38442089c1d54eb1893a125c3194eaf843e09da756c5f71d570d743db4c618a8a3182754c59d14ed3a9e3848a829d4b1f843c44ea383da07ac0b881909d431c643d24e9f82ce19ba74ec0ed074d3a6e2d485a70ff93a663db8e97823614f274ac3290b6e1e6a1f3c5b507ce1462712c26b1c493a4e1c282c09d2315245604e8f80b202ca5d2c7511749222640888890c0d3a3619382f89d1701d4302853c9d130b745a54c6f898e31ba512c35b14493a1e19087989d0b0c9c1d24e838972131c3b74e81890a163273fc00900d539f617582c09b87370c3184e7b827a18b273cc0550b1d39de1ec842c9ceb08841d24e738f961ea2738c2c703b60b02737c0d7062d39b638787969cd71bec3374e6985ba0b02733c0650ae5325e64b84e49ccb154c53c4e638b461e5a730c5ad14e5397e1ea840a9cbb1a945554e5b81ae164a72cc3d5080d395e1ea8e209bbf15246ef4e55817a02ec028808c9ca7139431843d188c60f442324e51806a20f40d24e4f851e1e12726c6f50dbd22763c7889c9587156c5614e4b8be21ecc29d84c5084133de1238cf69c931e5c3cd870b064a2a0a6b2c68b0a7615043ae850d0a1e359261fc4b1020e00b2288c511187d391e14f87909c8b17ac2ac8aff0a320fb41f58d1d0f6e316c315811704aa2da2721ce3f0bae17545158e4186721e9a5fac5830af6045c0738bf49c7f1ea43d2833b145538f627c85650c91))) (q (q (ReplayFast.packedGroup 6 0x164c06c80291cb1422e4d3803ca0e733b48458406a01f16342c78ced208a40ea073c00b072a42347a683dd21120f54676847d001a114c227852d208a163c2f2900f1f120974130834b0d320e2c1be87bd0f4a1e24839817d1f4e19c44898971124e23fc073896ea11b0d1472f908b80563d62844cbe91eb1421e81e8feca10b0034841c03d09a2396a1d6c9c7075a1632840c981128626145e2897a9e8b25fc4bc8f45128141fe4bf890712f22c5446a507d91b6236455b88e0a0f7154c2a4893298f331e447850799422244283bc9150e92246283ac96512c2258c47e902d119541ce0338343047e00b2838d02f17862292837c8f120db3cf43da5051816a0aec05e43b380760e3a1cac679072a002c7f680d7075a163418587ad1e9a0d2c1ee9051076535560ce8d54a0cb1f843c486d2a0a30e1c83243ad87a600321cac3ad1e9a41443d68fed0f4a41141d78cd708a633b42c687bd0c720e54835c03b0c39415636481ce9e7b3cf44745051a0aa0eb41a583dd0766414231bc6370c721e22044c055011141a64bf875312f13a968318ea4a0ab3fb409590550c261ef43059063007a09743c4905ea0cf245c4898a951231418e22784a709f541561d690519fda04ac822858d09420f4c82a4ecf8f021b443e8818f068608fa1d6c3ad068a41447675061831e08fa827c593207b035c0064ecf9d9e419a816c19d136d3b3e1d68345205a0d2c1ee803b070e164c2c6830b0bca3b3c3d59063209d3b3e1ee83b38bca40f21d6c345205a0ecc1ee8ecf20ce41a41ca858d0bca41843eb905d075a1eaa834c345205a4192833c345205a0d2c1ee869920ce40ac2c65067868a41964d2803ca0bb1f5c3c44ecf806e0d142c9905d0b1a3b3c2f2825d00760ecc1a583dd209e1e24831c7d50c393b3e01b837d0f7a1eac59780f91d9e102a82ec3450b1a417482f50618696413a822c0532089417e1ee8ffea0bb09741d983dd0f121a641a587bd205527464b8897f13a2260a5e4cbc90f31416e8248bd0a0b324f42ad894c8767113c253840c8017196c332800b1fda0c2c3d683b3164216342f28f4d007a0e1c1a583dd2079002e1d98f4d007a196c005505784e6249a829c157005933265e4905312e1002e33280371992002c0038fed01b241140149055a076101a664c65b1991412e1c383890079332666483b307ba0d14825858ca0a725fc37a8982a09704cc01e8387209641463d6830b0b25413e3db904d92e6260454a8984a0971a641a586652055332600580070cf2102c1a2802919921632824c7b70f6a1f7c3a48cfca08f1f6c3c450418a92254a816c133025616421d9c3b3205a41042298039000e3584822852ca087410c0e7891d122624546998918a08b03dc06c50418cb64102821c1cf1235410601c83b30016001c203802901b2358281fc97b1512250a81ec699204d40ee229852ca00b4014474502d8cb640b281cc503129d40de4c1897f11aa241c4bc90358e862b5a819c37b1f6d40c64fa87aca05f140c4874de19bc22522816c3b300720d14003800b081600a406c8592a0571794813c7b717a10ece32d83b2a03725b44b589391e8b106455643b39e8a358418587ad204e199434c83dd0766406c7a18bd0a04f0ecc7a28d610616406c00586990b1a11d424184070d8a1eb41ee8bd10696409a814cbd1204f40944bf89e512f140963da901f20472f3c4754bd197a2261a810c7b5203f25b43a9896aa037358406780390016184c4d284750992101c22984570da2406c80ec7cf0c91406e1c2837502be14b41728e5519713d1632d8f44a02b1ed44784f45868a26947a29014a03319c44b9500f86963022801c2911d4940064c385f112cd33f62f889608fbf26142f889648aa325dc20c893e8767196c801800b1ac2406423a858b0992101c22985510c92192c1d987de8aa3400c2a88d61061640640058475080e114c24187ad06960f7434c86612002403c5e48cfd17a23494808500f930a25942f8900ea033358418587ad20060f74332858d2032400267eccfd17a140662f2834b0d321edc5e8455187ba0d142a850178f5a1e9419b87e2a02b0d142c65013930625fc55d8970a02317c44af45518cca16342c9860906161eb42a890009bc316b44af45518aa23782807c7b7130937864a4894d152a253a2a8cbc9131615446f0895f152a258a2a8ca7d12c9152e2a588ab0aa2251a2a5c5450a9622ba806cf990f59400e32d9002a017260c4a08979178a25fa804c92d123e24a45e2892aa00f23a4476900591d62f1446f50038c2616341ee84831ffd40064c1897f152a25c27ffc8ed11d62a5447347df8b1e0c2c3d687de9ffb0cec0164ffb892a16e27fcc12f02520c62046c12900aa02327fbc69d0d1934061af8361133921de3ec8d0110ed3fd60cd8ff38eae1a32690c7db1a413fc61bb83c09fdf0a3c36381ea9fdb358459085929fd7171c63b87a50e3e27fc07c81031fd335842c98b210a61294627c8a509fcf03a465e4f079e0e0ea27f2c7051d0d309e16b8c269fc70d1422f4fe1810a0baa7efc38d0c221f1a7eec0d500793f6e41080c49fb306c41634fd7871a00f27eac1b10589028629880a10a513f4e31c86350a513f463648f7a9f9f183c6c14fcd871a021c1624fcb85ba3eb27e4c36f06253f1e12e87889f8b20c43ff4fc38fa2) (ReplayFast.packedGroup 6 0x1f143c486152179432646c82b3069a237285bc58f00a626d2767c00b041e1f1c30a87c1218a43242298665219a3b3c1a286f10b2607bc05f90b6a19b00a4205852d2197019c00650c98016083c3e386150f82373c86284530da2269c3328a9b218e3b3e1fe852d005a41142c986ef1d9d431e1a2803d0de2164c12f8b01058d2a6e014840b0a5a01a403382eb15354316005820f19da101c3788593005200ac0f78c65017e2c047ad82c70fa242da85cc97914f2250285bcefb11b60c141839099125e0d344835093965e1eb254dc2bf001a06dc01e420f841e42b44f190b72125141e4b9891d12f6235c48489530532067416887910ce2141c54d868d056205fc3f584c51a0142860969044a127083c856840708121eb44fd8b2ea04f16348528344841f428434c90b92126083c22786c507ba18343048bd10bca409c3ed8789217b0a1c01e5027a18a409a107d0a12172424c854800b07ba101c014802b041e42f2454c553115142f62f286992179083e3048b210c1a431c36b859317a600f400382850362083a863c593160200f4861c1bb058d424e85c90a1212617941ee8699080e2f44245903b0d8e430a862c7b3215e42ec3a98bcf12f1430e4c887b70f66407c338866d044a41a45e7891712ea258c6398b3b182d42f65e89027217a430648d8363120d42f65f08363217942e685090b9216a1b4481d87db215242fe229844f0c9114d629a8790a17b42f44894be197c223fa85ecbcf122d2f865f0866ca17342e4854858d0b1e42d459084a109920d1422986d1007200ec71e864b01ea0d0c01680d9000e063c1088faa841f083c13250bb92260d4c49350b9a16a42de36890a1207542d66768407095a1632859ccfd142227944b150b192360d4c49750af922e0d4c49550a1a1422abc856c5c714bd42ae1438788a15316f452f50a78b2e427282ac91b11aa241c49782d1069a4152852c58d201e00e459050a191de1a641ee90a2a13b40ac3cd8a77165128a651488e4a05340a43a4874512e940a64bb875312f94096130825d047d36be1c08dae80170f54005417389aa00f2005c6790016428485384ad02e627441ee8699080e1b242e385bd06964124573c973130a2b9c4c349d18d9a1b4420341738cf2002c85085970b8e05cc1ee89d082e719e400590a10b8e429c7ba8173095a0d2c1ee8699080e1b148148333051a23bc8129061840619948305025a04a23c2814c00b095a101c362844f214e42847ba85c70a4e16f40b983dd0d321f847e39029072e04bc06a8133213a1994831502986960e0c8529028a14f19e400590a102e63dd42e383dd07120e1c8534ba78c262e9a4e8c6990daa19744e850a78d3223bc85190a584062d6e5ad86f0a147408c47350a1801619e452f509593760ce463b506783fe003282dc59707ba3a4447048ab915641462a488e0915722ac5608a011241410e1bf803ca03303ec5ad859493830b444e04395801212141ca4e5f8b8600b2531d00b137b23b453988ea8a4300e429041738cf205ca455c90f205e14621e9c8c7205a23e21ccc7cd14b50aee2aa8549115505ce1ea83d30016298c2c290890266397c7ba86650b8e149c2de8587095a101c22b844f203226f41cc800d0cba1bc402b817304560aec15e81e3208526f609989bca0331b4481d81330f7a184c68c8f2b071d298e1e9800b095a341c1ee905108ae113c84a85bd0a4e0fd482d90a3203216f42e385970696298c364903a94c7298c48d8967120e292c4c34a63a092298c4c25019a0321994833501986961a645d386652142288c12e9089001a19742c486d500ae0aec0f1817d20924062851c5bd06961b4483cc1cf20f223c284fc3790079419e0979066a0b7002c1e99051212a113c2568d0720b6427c1bf837d21432e9c01e509f8b8e16f47db509b91de236c84f90998642237282dc00b07a6414422784ad1a0e0f5420585270b8e3dd45d3866521423cac82d838f1dee419e095906380ae003282dc26104ba1e243328ecea0ab246c4838979196e2352815c9131402249a1e9c69907ba0d2c1e9800b2132171c815800b21320f4c2e385bd06960f7434c90632136416c82a9066a137426483183d3001616f4849c6d12075418e0059051895a33b48498406a077073c46d452180760e621e9c00b2132171c2de859707ba1a641e9861320c6184c3de8133007a097481d43d38016148400483d30729148684c909d00163dd42e385210a4e17242de84ad07ba101c22b844f2136165c34c905113a242863e88d18a0a3165c1a5838f02be414481986c50cce1efc0bd81750f0208fc18d909f8f36259c4978c9d1171427601c812b1642165284dc00b2132171c2e485bd007600dc1be8b210b2a03643df8ad50d8a1f9284cc00b1cbf12b472f5097851a417284aca5f068a424e0048395872a1652848ce9112a142166648796a0771e244e8ccc90f2e27421cac0fb02560362005c6790015039e84290948017424c7a680e72076425c841839500164244676908ea12f40ec2f280e706960e1c6045095938e003281dc00b072a039c4e3903aa127039c1ca8345211f1bc4187859281cf19e4073508d826600f2839cf39176f2edc01e503b9d020032073c0e7072a42347a6908f001200f46b09045207641ca847c00b072a42347a6908f21230fd4006508f99da)) (q (ReplayFast.packedGroup 6 0x23fc493835920413d167a28986a21b16b44a6501da03e1eca692ceb5101132fe305901c8c3700ec30d4bd38b1a164c65f8bd30c3a001c6928ad4a21706ec15f5109a1a23fb4590910780724112882c88d11b1440e573894aa203260c2d6896495cf2b9c4bc50ff9d22248287ec9371356258287dc79b21f3426446d50f7810e00f287ac1cf11da23ac5d1891098b3290462c87b2a1e730cc34750f191b643be57e88dc91af25ec46b89431aaa2422876c8f111d623a43a990eb9356237a04fc2bf013e0b1a454c555115143a64868353123d439e07683aaa1cb1ecc3db90af0ea6436286ac5e517af2f5c86a8916a1c7015400650e18f323d467a888eca1bf073c4884c6398c6247286ec91b122216b448750dba15e2a9c86cc91506a624a286bd02919c2268c6b3cd67122d435655f8918a19f1834863c5070b1d42b64d188d8a15301a4296507180d23ee213fc1fd04fe08fa60dc29905a2306a835d0d50f65415e2f889109f8b0d4c46d4c5998b224b2787c4830c12163202dc67900b5359e4868915178a24626a2c58f0b26184c59042218ee608843b74b039306259c4bc8b031281338647b890512022f144814b7991ee23f42708b7898130b940594b7991ee3384480444787760efc1718b6288133f140c1420fa15223e2078c51d01e2146206ecefb0f21027682b88cc80b7111c856809d00b600e465f8b2108fa33b43d689f508a6113c3d280dd0fc618346a2858e81bb111c856805b197e0d14676845319ae18542c780dd1971016e22390ad013a002c107805b16f210243d2900f180618e42f28d0520d61b543328ecf1ce2359c60488f117b641da6b3c7b311e12d1673886651d9d1026107805b16f2111c856809d0016102c20483450cba00a422984570b1a164c86886d51602179430487a51806414c31f80b51dda2d144a989091ace22ea776d07111e5016e1078447215a027400583dd0d3241ac36986d508a6115c02d87ad07fa335c807831b2062411408185e50682358411a822f0cca3b3c7388efb001a3e2401e8bc704ca064c7d38eed1e1e0ad2767c0510019016e85683dd08160d14014858d0b26434458085e51d9e02fc309803d04821bc486387ad13da07bc18d815f016a262c77690710532016c17e90a9869a2482776cfa7120a23f448088ff11ea228c7bc8eb3828e370a02dcfa7060a0c0c3c78299053e23f448088ff11ea228c7bc89eb06a2051c759805a95cf16b44b04447888e42a4573860d216a163c229844f1a892b9e04e820f088e2de4854800b07ba1a6477685e50c1241ac36986d5007a114c332800d219e0ff429690d100ce1bbc016827d04ca06c457350cf8bca0f741a2859320062b9a835c65d041d3bb622390a90b1a403c1a24b79a152182c85a858d0b1e114c22783450c96048c8074447841e027400583dd0d3241ac32e8eed0bca111c5bc81311ce22b9a5bcc09d041e197436984531dda111c767861d09062de429390d096f32de429685970d5d2b9e8678ae721ab43543a4890515de246286ac91515de2402867c7b315cd3b3e52f840b068a00a40158593197e2f4c0038ece9a4b1bc401d820a888f0274107906b0cba1b4c34c800b1dda111c2278ba7219e185469290d3a18a3dd2692c699013a083c835865d0da6114c223844f174e3bb400590cf0d3223b447388ef0e0a3492867c61507ba297c1a28593017e1bc40f790531df623bc3578de10cda327c3ca830496f3260c4bc896716f2261a866ce1d01720b8c0af4eed813a3bb485bc597214b1abc477507981a60032776c20f0cba027436984531dda42dc296506b841e027432e86d4a0a700f4801c1b1057e0b1c1708088953742643cc49d1a0521eca31bd0a51fda4284296420fa0be0276107809d215a2abc54d89d10da200ac2508409216a434465f8cd71d4218e431b4a9b841e433c3628453001602748568aaf1d4229743ea8a9b19ae434485b84830cca187401b8131037e0b1c4788fe1839e41e4683c90b06b223ca54dd0ad08160d14015858d197e18de8358fb0813b341c54d809d1a0e083c31b8cbf08fa33b44e8845320763a960a88e2e8c6f0274683820f1d4a2744368828f005200ac2508409216a164c8688bd30a5a001c31b8ecf8de241ac1054ea5841e433c2278453013a341c75283fd201e14b486884830c3a1f6c7178d1920a53a962058345005616343788665041600ec14390470c390276683809d153712b485489d120750276683820f013a274436880290056128420490b50b2643445e980070de2082c296803b050a18dc752450781a626d20e0c2c7057e3f84006409d813a083c867844f08a6341c0e08a9b0a59070601b840b068a00ac2c6860d2005027610790cf0d8a341c04e845300161a6428383fd0a5a434424186650dde433401e81c1005a0a04132450787ba102c1a280290b1a164c5e985e5007e2f34283409d9a0e083c867845300163b3c296809d153742dc306903a813b083c86784531a0e002c767852d21a2120c1fe844f201e18741a186650dde2a6c0c7802d1f56194c69e809d01560b02865d0cb005943462c690a10b25433e32e86d69d9f102c1a280290056164c58086f118ca0b1a683c20f1d9e12b46838407089e2e9c52f8f75219e002c3e350cf8c2a43162c28be900793b3e107800b134e43142278ecf0fa2) (ReplayFast.packedGroup 6 0xd2c2f28e690de61e7c2c684670dbe25f44b18c250edd39a63678e690f5a0cfc19e8f6921b63e7c73c800ca1b737fc580858e9cd3296c2e589bb0f46062c144823f0cb639a471b821100762ad286bcc770112278c8ad90d90d9e43a48148699135531de4f180891a221a6436c8c770de6435c81488ed0ee243bc4608273121531de2178c7721af296c3ec90f498ef40a45f98c7711da1ecc18d915b21de047c86d90d904a22304485868b04e6350426187710756125c403862719e531de3d68c770b821f8a856c9e3011242b436790d6a15b40a48568ad68113344404489ff0b9a033c4f1871f20521ecc2f2858e93c734444f1872901121b3432b81cf122a245c8a9891093c71ca42e089e29a23344447851658b6e16d45415161810a003256bc91511822b5c4794d11a2c245948b586cf11b6073c42488e111de23b48b485490a060d941b38a0d07e6201c6888e48a2d745948b491650d3245ac8b6cc7b0f6545ae3d890eb11d145a663d87b49cf339e47344441902221fc22051658cae45928b3c2db1141110622084430926139a33fc67f0cf1459634c86cb21d9458e47588e911b22c5445e51618cee02227e4cf9b1f91457e7cd85930dda0c5a8aec79711dd456e81487b4a2b33dd42c75095a12a25028aac41914f21a3c28191389b431b2c3669155070a368447451558f8e184c30a91110cb238dc06b8d4706260d2401481072293122472d5133819e0d22888c7d11619425649985ad126d420e84189c69b43236446f8d5511792a3654689a4961b2c8c01e49fd8c261efa2c5c3130b0e1f1a044c6570111113e84a87a4811323c42c59029011227f480b89bb0672113a4fec58b0112170481489fd1c6d113e586844f1c6d27f64fe89c697330dcc1b8803c8b1723c433d865b0cb202247218a5d0d9a002c89985e522222e643d287ad0efe0cec19c802d0966162c5e88da11bab0e0c6ea4da1863236840e04b999376161c19c8d47173244fe812803ca22300e401d800d2106035c88851338cb6196400680d7138e44464dd8d47069642ce85987b69fbb0c641328fdc8113195c04488f0a1e7163c2c680cf08f200b2837c59708ce1632044c08920de38dc87990fd81ae271c6a383130b2a3dd45d981070946178a879c5e513a12e6e18d8b9aa0df40a458650679eea387a82dd0010f6541665d984598c9e1164326503f8a062bda044c6570111397e7d48bb38b7e397a044c08911e1028e1b8913e8113022436586cd00161a642f280a3207e2ecc474503f8a862644779c5bd0a512ece3d987b714621d4c49e88d119b2106459f8bb314f1028e47480a30f6537561c0803c811323c404486cb0d9a1a644c888e9222224f44688963142217c420c8c73167e29e466c8bb38236143c87940898112002c2de89f70a5214c42b38cb8951b11fc00648d788fe00f2227c0d706250f560158ef281130224365869911e241bc47490fd0f62028e3a990588113113c36586cd01462ecc27b858f019e022401640a79a3200b2051c44f0d961b34837834b014e1a6446b903f0326028a053c69920da0f54051819311d22a9c82c87b10d19028e15f82c705d6029c0518f9c87ab41b45e891150f622a32174c239069102261ea828d0fb63e6c17483bf1baa05446a38311011207fc1169133058d113e36586991e8a16fc2e1802d0b2e1e6c18d83d51a8e035c32c906706210f561a5906e80b700f406a85948017002c1ea805a8017113c005905b1eea455433c91490b2a035c1ea8d2e8cf319e482dd05b089d428e8519090a26744cc0df515797b6318a604c01d181122ae4559090a2ab16246a35139918e067447c42e98fb60a347cd83bf0776056417451319d22252a88bc42b02e519e633c800b22921f1a5e8d139209d19e61ea844f0b8e19e42de800b07ba1a6402d915517a244c488b9010a2ab3dd4332903d1a8d454e2f88af0a2a33e6c18a514f92222804492513384be44ca4eac33913a9453653b88eaa29743ec477514987aa113c005805b095a451c33c840aa28f161c6a38f74a28b07fc18c514391fa16b447c510da21a258a8a0c31104b20eea89fc287077d3e767ce864a889f0f54227513d950644ee3f382a11501076e14183b903b609927cbc7ad07f23e5a89cc7b30f6e1d4c88a513792a2140c85c5135979e4162899c25b047d3dc63db904f157e3dc2897c1b104c944b64b59127927244864398948a0b324f44a6897520b22b4a88fc1fb223208fa843c4cd0f11413e4958a451205113e227805b0016421c332904f1627162c589511d8c2a035c6d89082a10f113c02d8453938e26d2227c44f0bca448488f912b11e1113e88e9121223e016c843867900160f7434c90b50b1a163c8938453089e0d1406a80cf03fe0c4419c8235066623c43c487e10c96056c897912ca263445c80e512f8a5a05e404f512da22e408288fd11d0cf21a64557911ea1571f44855512b9e7a1eca894c7b10d21449e2c6858f09423dfa892c90306b224aa891c6cf200d421e843805aa243197402d8679223a1b146768e5b1a5d447e1ee88eb11ce19b437d88eea23b19e482f511b91e2239479e8a86a233075c1325117a04623ba7b8cf7112092ece3ed8bb2951b23ac4d58a8ca22b24a41ac8900951b24ec48f8a8d11ed444e880894ea2231d4c87eca8721f9443e1048318a043)))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c46e87b706ba2674403887b11de369461a885b11c93e7600580891de61b5a467c0890dae02941b691630bca233c7ce8cfca2c71c6c23e84f507fa17142594f9d81121b5c052836d0bca233c7ce871d1eea3ea481d4f9d81121b5c052836d0bca233c7ce916a85570aac3c850619b4a37ec75a91629f3b022436b80a506da1794467917120763e6c2f28f9d1f520a348304f9d9f363e728b8c8dd0d3244ac04486d7014a0db42f288cf200230d46d2916311c93e767ba820322e21bc2467c5650b7a27dc71e8f9d1d021ddc3ed80f50246002c0ad86650a560e86032800c86db23a44678089014a1b5c1b68719001645bc1d09172a2f33e6438c87aca2e71edc52e834b0fee42ea1d0c719001645bc21787650d3241bc1d088c71196156446587b314621d7c7fe85970b5616bc7b481cf04262304016833b0f590e86837871900161a641d04c75896e1a2a1d0d16f074231d452e8920a2e3162418b4c759482243c3db834b0fed0e868b7842f07421ecc3af8c7487431ecc3af83a0a2df1c6423e84f50b9612ca63aca310e321d9463a85591ffa165c46e83e38fae0f8a7fec62d0c56376c403887b09ca0fb424b866c98eb297449243a18f6e0d2c5188719085e29041ae88e5074231d46dfc47d09ea12ca63ac8db0fef3e045c98ffc8743156440387f705ae165c4dd862d15a2084c1d0801518ea05fc0e9436d8112239c4678dbf11aa231c1b688c70f661d743af8dfb1ae21eda6dfcdbf11c1416635e8c169b7f36fc467836d8f661d743af836c8ac3305c2db85609b7f36fc46780890dae10bc3b28699225645bc4a889471bf6369451887b706ba2674403887b10b536fe05280890dae13e473488cf0d3244ac82c8dbf14621edc8bc89511242369461a87db014e037c60b87fd121e2674067836b1f9223e2053cb95014d36fe520912b22de25444878da5186a31cc3db834b06ba26743fe80df172a00b41018dbf1a8d45be8b9916ea0b3022405286d709f239a4467917122f64164490517b8d3245e68958a3106db0db43db51718d32290489584f91cd245c44a8890f1b4a30d451887b706960d744ce87fd01be00b43328d4722ef035c8bac663001945c68b89173986a23ba8b8c69922df44ac51887b711de35c66d28e78919f02946b888cea1af0d2c86b90d8a2d717c4465513186960d4c48790d7972641fa6b8d06f1e91301e24e8e90919f42b404480a50dae35c4467897919fa179486b892905ae301a86bc4f920b239a638d800b21dd301e310842f0d3237ec4a58e950c0618142a485031cd21ff46f3882910d609a41ad83a90f6a052c12981d1012e024c28e8c071bbd39a64a583ed0b6a44c26b8d0ad0112029436b842f0eca1a6486b88c711aa39a446585f50bee15642d68da514fa3ad4388899d100e458c8b587fd10f635c2734c8c709f2179456d90ef22de1a6475a8da51bf639a28b7d059118545ae2fa85f70ab216b44038c910f3621ec075916989ca18ca8b1c5f50bee26743fe85b306521e6a86bd0d7215944ae0cd875f0d1942464a883ed212243d624e866c9cd342fc734505989f21f6c82c871d1a314166016815720b143be38d847d0b7e12ca86dc3291d3a1e6a6d2c70f1b4a3de286bc8ef0d32238461a90bf1426344475a8de6a17f344475a87b10d16130c6f350ad8112239a851d07f04060ce43318e6f136941fe4dd8fa8a0df1704836c7d51d41408623e84b29d0b09b47424f9f89361e5a736c5b11cd93da601287fd10fe26742728ddb0c613bce2b28ef295b71a641ee8adb0cf1216e3fe84e50b660514317436d959a152454085030236012429d82ad006a354c42d829f06d932a62ac8a7d0b5a2cec6548f850f3539e674a8de29cd3284c6f3c6050a9226743fe8d378b6e35f43cd4d1187da1c3c3364cf18fe6215454187b30f6e1d646d38c1706ba0caa63bc4bf1b292e6e7358bcf14ee2a745568eb513ca088c24c80f31a6d29463ed815914a1029647580a511d10a8e09180f502b50296052869905460e6c4fd88e1117a1d4c5568ff5162a33c43d984c313ca047c696803518d2216c3c8836d0542354a151c753014a022436b86990f66179415185c71682163c3bb800b0feb14a4298856919710a8e55389e504a21d4c3d98aad098615d447388bd11ba23846968b1519e20d4c54b882f106e31a43c882a3000211bc36f86e70dfe350a052c8ef014a022436b86990fea2e6c4754c25804a335443383ee97b716f471e4b9b91d21454217875311ce408c7358a77153a276c24c822301e634e401288668feb23ac474875322c6239c37d902314ee2a74470831b0dc2145c0f7879105e6236c1b78310814b23bc47580a50d32022436b88e90ea62ab43d9840f0bca1fd48088a5b94ee41bc4ed47f593ee13e42b285bd1c7a3e743bb812301ea002c0ad845d015214aa052c08911d623a43a987b320da0d2c052903b20222a7437d8b9a814b022434c88eb11d215d43fa906d06961b5c27c8a5b154e2ab40c9840f057e0b1c17580a51bcd296e04486d70d320f7433c90a322561ddc2cb85e5217d1fd6836902117a22f6c892911520fe408c75a8e6b0f621bec5538aad14ee2a741e384990446059c4ed86e109861fd40fb408991e2195c04449e3921e2bf44904089a15a278c0448d1118ee435c52d87d90d9e40a434c915b13a2) (ReplayFast.packedGroup 6 0x39405288e70bca1de436887150c851de638c800b0b8e163c2c687ad1d0214c423e89890a0e0ce482246438c8641bc67e4643a0de1a6436886428e3717c449b46438c8643aa38ad06f1321190e46f86db0f261d94263875f11ca17dc4708ab914f608944008811133a311440c888f012d142655c8a7b044a311404b44459242190c47c409787d629ec28c851f0e2a142401084dd1d62111404b80608cf323dc321c9f505ba293a26cc7190cc641fc19c828b03bb080c1008e6f0019039634c8089014a1b4407281dd1e8a406c26c893b12ea0fa42298a77153a03cc67844d989b2106479e868a8bc703b412344d995e224f2229c7110cde111e111879883bb022447381dd0ac2039405286d10d321ecc3db8255088e26442298979122a25845208b890d7a34d461688091922131426c8a1f01261502229c7b706961a642f184532161178e51887b71b4a239420988da88a7430420c8b3f0d1e01bc0c98dfe888f077407280a50f6e0d2c206845317da236a206cbf111b5077620681dd01ca029456d86630f6e0d2c332800d01ae43f46a383130c363dd4841844702623c7c1a444478da20a3c22385290ae60b8c7cd83b9015a14c22b8c11b167d111e38d847d1ec212cc378830d0efe111a206c56103ba039404480a511de1b442de85710a52150c2b388e90f661edc12a840d0c421d9434c8a31069607144508419167e1a3c59e806f0236064c46c8035088237fc4268095012623747c08dfb0636091a2b8c67919da353c5ca4561814a1b4446f445385ba0a3c368840d0fb60f041dd815702a2056401680a7003608e427881e3036200f20eec0e50112029436888e903ba449c47488ef11be23845188da514f61edc388856111b50776368912711de1b443b2869908a6151c75a8a3103ba23843db8a311b4a2ae453d82251ae232a447241dd83ba24ca229c6d10d32103475a8a310f6e237c470834b157229ec11286f31ae223741478f9b0fb6411c18883bf09e2081c78644139a6a4162206c4f71cd1077684a8ffd126d039604480a50da2071434c857501ca07744b5901f127225b44b88aa7155a279412884c31a5a104c08f880b105e20dc41d8a8f02da06941b18d430e0608643cc41dd81ca029436881c50d3215d40ee897912fe2504834827f954e2ab44f28251098634b4209811f101620bc41b883b151e05b40d283631a861bfc10b866e83bb039434c88eb173623a2072c08911ce077438d8b950e3a1de43bb86f308a6179404480a50da2071434c80e51eea1ba42c640e581be1794206827f01ca190c3cc8797064642542b8896114e2251a2b8c5f50bee16b42d88d25129509fe5d9857083bb022447381dd0016114c2f280a50da2071434c8de704fe03964a8894112f22ae42ad85e3044a0fac48d86db0eca15d46b089670bea17dc0728bf901e230ea072c78f0a12310c0b381690d1a1ec43af830705fe20040728c809ac325444a08ab9044a1b6c3b28d611e9a00b424e80df1875379e3318f7522b2163423e802d1aeb03344da427f814a1b4434c88e911be09fc4704643921a243c86e891514e21e6c3878547121a243c488891507d6418428f80ef1f0915c6324864f02aa15c21c8ca0121fe1f841f5892084ff0fac6d28eb50c0619c47bc82251bcd077604488e708a6179404481dd04fe40042f2845303ba002c1c8858f0c86014c29846438b1e3a04013850701b10e4604485e508a6077413f82130d32165c3cd87970e1e23942fa85f711b60c9469288e884ff00ac2de89f71d02433c8228f6683bb114c2f281dd0112029436883d51d020a2c013802b0cca00342c7858d1602034c2418bb709f641946ba907c83bb23bc3218453014a0a2c01382130bca1b4434c8fe121de163c78780bf1602034c01e81fd03ba35d477d8791205e09fc18d8b470602240485f88f884ff09fc0be86710a2e23820eec343047e075c0ee826505860e42877c5e51d0226d27f0ce81051643ec3cd831b040200342c78f0f01a600f413f817d11be2ae44704201830a080411f464388a60294477859721f60a2c321828b0b2e43ec3ed879b06360f0c16e907c8c87190c8234f9d85c605641e14f4d928225441f58e909e2b245450089288fc32434500891e88a7179404480a50da2114c379871d06da1f8453fc5e312e11f8637987970b2e3ea22f1c979128229c44a84453814a1b442f184530cca17941b6828b040600ac331800d01ae39bc2ca833309061f8451cc4fb0f11114e2f286630b7a114a2f1c5e514fe3d347d485e50cc63e7410482071e2a178c23e8a389e2b041406785950906003487e8f1500793e767ce85e308fa1bc27cec0cf020e0c5a7a6c3d51cf33a042294a7f8bca029472f85e50516198c22982030cc6165c4778a7f047e39bc0c2800c9ac313dc87748cf86b639e242dc75d083e1a2a052c089014a239a1b6cf751f51029604486d7014a0db48b1885b0b8e27ec38c8ea100161eb429485310faa15a465c810305d6388c2c78d61005a001c028861d0c360ce47a681bf058a3f8242dc0890dae02941b691630eca233c7ce871d0eee1de45ca8f7522d623a404486d7039e3dd446d885b019e457a8b5c6f30aca194c07e852b07ba3de44744f9d91d2022436b80a506da233c7ce81cf0eca216c3db834b11b6458c7cd8f8090b722f421787b30eba)) (q (ReplayFast.packedGroup 6 0x26d43d7803f019a269c2c9858f0c2a1ef401e86ef04821b6c132819322964374474868d0d1e13143b1841d11221fac14f8f2e95b71994044858b1a22198c5f9800d15b603ec0828c651bba1f1c2f286150b0a00f4378825f00ae07040378efb159a43244874c658b2e198c0068f5700ae04bc5ad838b111d2b6e2cb8d110b16198c016847d1eb21bc463281c1111f43ec82a458b9a221b5c00580890b161f248b789bb111d162e68880890b1631040678d330c262b6c0448d330c2a184c3de8319040e00f22c5c08917662efc2c58d4f93fa2b6e82587c08b1702246a7847d0cca1bc456d858a9a9f022401680cf1a661ef47c04d3381121f1c82584830b2934460448cb71a221f244fe87bf0f8218546998585155d34ce844803c9a23022465b8665031e0d0c68889fd0f7e1f0430a913e9a23022468883d5196e0d0c332818f1f5607f44df8d25a0e61f1a688c60b19bf1f3c3df4cb781122c4e10186f10906412c58987c68fc3250484a87e099370e244fe803c96bb2f4c01648ab86fe18543e2479da0aa262c3ce90dd228629c414c8cb28f3b41544c588ab20561e74335871116b9317630a8f3894e3140c6f08ae714e243725aec5031e2a40ac8a78b5d13d634445008d7f0fee31744604c41801600b423e9021211e1dfc3e04c3b8fc225025e9c47d1eb52d7647a890b196e230a56dc7bd1f161652551c84b102a060a510c0691d8d220e3a6868d048a1dc222bc74d0ece337c4ce40979a9e45d2044c8f10112025c47341dd88fa434204bc8e90d32025c44181dd16ba115c551485d95e2253222bc089012e1b54369888303ba1bcc0e289a901be1a644768c7b08ae23943378771189e2d3410e8ada88af10bc34c862110ba23842b28ef308ae288242ec66f1ef21dc43b7885d07da087425b8c9a96bb1bcc2ba85c71376170439388e9205223b447288eb11c219b454b8e4d0ee221744e889e51af2365467b88371a59077604b81dd16ba2a8e81488ed154623aa5aec09703ba022444186d50b9626ec2e08d25205207145ae8c4111d92d768148f9911da23ac55d87a702fa1f8c1448b5c83bb23a400588830112025c36981dd1a6600a4015847d1876405c5e94d338112025c3698883001607748188d32988321746208b4c9a6734cc61d8d618fc61e92699c7ad1f3223b43a490f083bb220c04480970daa07142e589bb0b8234cc4fa88ed0e922d3442e81dd188331043d941dd8cc60772699c5c10fc634cc4768749169a21742068c418986239446d85f7134614cc62041dd851207726a7c2031cdd34ce2e58f990f4d349667e89d09547393455f846715452d765ae823e99e32e8c4754ca9835a078a640c239046a078a621c47d1f312b6e74f840894431d2434c876f09ae1a643a48adb144130f64d487ac987713cc8104c2d8a7e10744d082b49107220c4784b458f323a543c883270ffe05ac4188182901f1e643cb82230b6e36344078a829107025c0448883168a25bc4b5874917db40443d94b459106025c04486d3085e1a645a28bed1a6623a25f6cc2d12f12d164c1897712ca1f7c2a78da51676114c42d8eb51ed1220e85688e9012e30ec5f6809701121b4c4418adb1de5220e04b8b451876260c3a480890daa071442e8b4d0986140c302841d187a31022ddc025110616ea620c7b50f2209440b78e50987b37244d04c3b812e3c2a616c74920b52fc64bb896b12f2252c5738ae297db2b644c14b9b914a229c50088b8968b253c699895095732c7c3d24aad8f1232843784a718f220a7c1508d110b6e2a0c438880f0fce2f3c7054a1f8eae3bfa41fc2230b6e3632407c3e50a2e1e44150829f0fcd1fde54187fd100e21f409f91688ef30bfc1828351018d025e04b88f08cf305a477f464384c20c4a31ec2870c79186e2e38a6d1d421e945158b1f01f23fa22b0c50311f111160f786e684ff2e545f440a5901a350a04bc097014a1b440448699203623a434c80a5038a158422285750ea609fc5784445812e23aa072caf111d5025e32180e5014a1b440448445012e25ac49c861b122644844fd8c3c8c370f8c8bc847d0a13396c26cc66522e90f8e4dd85870ef1025e3688699012e0f8c3fb84d887c71a6436880970e32002c1f189fb0f5a1e94298877f0206198c810802d06721edc5e6834b16890f8e3688a710d32025c38c800b155a287c38c8509121e29041f189208a131c6436d861b0a12120c7d886f1045e1eb2284c5470f661d7c51887b70f261d9433c84fb02162674407883f11ca1424874828f20b92ab63688699012e41b2538c699012e1fde38c800b0f6e0d2c3fb8a1f88fa12cc3bf87a4911f3e643d540979376171c2c387790f6e297404b90d88ef30ce41018316888b190c07280a50da202243bc912d088a428c26cc9151482297449444458d321b443bc906f09b21edc1a58e791d021c6436d858f0b1a11f424185070cf2243c8988aef088919e627d85470f6e0d2c3d9875f14621e4c3b2888f14822bbc658880f107e23942848679123d223e2a3890d007a29ec55c8285044a417444744d98e32165c4dd85c10a8e13644b0862b0f6e135c84b90d689b3136404bc5c10a8e26ec10985970db61e4c3b287b30f6e28c43af8a5d21d2223c5208cb1124a2484407883f012d223e488890f121631047158de28e2b051c03046438112) (ReplayFast.packedGroup 6 0xdd43e2456d8fa21efa052c089014a1f443df86130c2a00f4225808888b315244a843e98932088c0798d8d0b72145c5a240a785360a7405340e9870a1f02053c07f1aa50296044863b014e1a6453b83e9014a1b44473860b13161794475877701d2165c71f40e991d22fcc4708a970a062b2c6c38e9113d632541f288e50c5a03a40878e031179029634c8089014a29dc1f4860b1316184c2f2863b014e1b5c33c856d1c7d0fa604480a50c76029c1f485bb14b6116453fc5971935296e31d85bb14ee029c3bf45bb97a602221f4ca77011218ec05386990aea296c31088eb0b760fa46eb8d708b77170471f43e991be34941f4895114fe42442ad83eb0a061bfc07885ba87d30fa45e78a9d1cd60fac0798c25844616e252dc0890c76296c5e9ce3f13761cc419c8ab294b71a6453b80a711d6296c5e94a778112029431d8a770c2a184c5864a77814a186c05388eb11de296e31d88e70d3229dc5e7849914b51e0653b8bcf153a1bec7358499063603cc1118311150607bc43886e11b2e1b92052c0890f921f3c05380a50eff23ac3bbc8ef1b7e239a33ccc9b212a32dc0ef913507d62382052c0890cf21ef430a86130bca1f243bb87810efe1f3c31d80a70d321454052842f11ce23ac63288ef20462a7424c80f3141e2a747358223184a408a052c0890d321b5c4c88de311d623a4052893911fe26ac20c8cd9167e1d544e7868e814b1a64477800b05da3174052859708ce12cc2c98de71efd37fe4d0868e9bcf1b5c54e831b223e00f26f1d0531a8e0c4c18c803d1eea0d2412f859300523e3c004848894b729dc2cb8a9d0d3239ac11180f30df60bb452d858d08ce1b940b4824f1dfd19e604480a70c761f2434c86789b7f23847b688e48cf323ac17688e718ca23bc2cb858d08ce408c4748a9d0df639ac52d849901e61b9411187570cf12f4e5e989669ae325ac49c894911fe1064281903f1a9f1a3c15787909a6744344bf40a598ba23a446f88ef11ba23941f48a9d0df616cc20c83270dca2a0c052868e9a4b29dc7a64d11925e259c4838d771171326e4758c6591ce317653b88ee8c77022463283e30112317464d86d10c76184c30a88db11d222f446e803d111a37f41c588d8993702246328c5d0c36262c36b863b0bca184c2b688df193632de4b58ad31291326e46f8aaf0de629ec470456d93761cc42b6463b811231943df445989f2182c22c8cbf0ad618ec07a858e98cb02243e48c5d91de029c620c0b514e329c44734bd392f225442ac850313d625c454b894114fe42e420c89ab07d61bfc2f9868f04a603c44044b5d9256258c45a8d7712052d6e4778b01a13a43746f08a9b14e31bec4754a058b2e224684e88ee814f029c3bb8b95140a02244558a710c262242556c31b0f3223ba538c8ab0f8a0df480c908a940b02240538777140a2e540678db1137e1efa514c48513692816053871913bf1bcc073479d9dce00f2073c8ef016b2a6c46d40a781ce1e7404480e70fa222ac05a80a7134e00f4225c7d11c71029e04487d1140a22ac2de85c91eea029c51484ef218a22ac77187c481cf02d4225861b01ce022405a844b13be29c430a860b0c2628140058aad0da200f4332818f0686198c0068b5b16022d725adc343204a1f02556c6d709f61e24142803c93bf02243df844b816a002c04487c90efe039c1a1844b0dae277c30986150f7a19945388663204200f40068aad005a2c4e0338530955b1e0455681fd2231277e07380b500162c4c4ef4b178b2e43ea589c59701ce02243e4914a889702243e480e706861f3c05a800b0da2112c30986150cca063c5388663007a458c0068aad005a2c0606680670a5604242b48160955b07f47d54a718c2a184c869444b816a039c005844b13bf3a042c785070b174114298444b81121f1c05a8f7501121f2407383430da219940c78fab03fa165c3bf8395001a112c01e838d111d112e0058ba70906112c2ca80530a5d039e05a8089196e3dd47d4911d09b102d6044858b0da2039c05a87d1051e1e2450289df14531efc30984fa940b00a40158b5c93bf1f443058a051e321f122b6c9bb0b960a2c51c40b5811202d4073858b0da215b43df86130c2a00f41428789155a13ec0fe8bd28adb022405a83e38c161efa05ac0e70b161b4404486990aea1f243e785470fc202d43e385e503be43ec86e8de121321e64388839194e223820efc97915a6254205ac66501121ef434c858b0da2039c3e487cf0f020e44740877f001640843f0834318ba349400682610716163c5b880cd160200b40af823f0ada05f40ef80b5145225c44ef895087230d2c2cb83d50cca0e540068f591eae11f42c4802d020a015c037812f16b60e2c4c78efb056623fc483839111e5039e0448ec10112039c3e48b130f8a0f8c5574b138f922c4a073c08901ce353a589c3871935039e3e78b1301ce319462080cf162e0c62632cbbf06222c5e10389bf0f8d039e3e7838707121ef4332866301ce2efc00680d7162e39ba2c5c0890b161f4445589fd11212b6e31588e491233b8c3e0479d9d8202222c5c0891a22162c4dd8aae8b171a642c58bf30dae10bc04487650aea22444fe87bf0f821854305834b007a0e2c82a90fb21ba450c4749099142e1e7489c48918d32022436b858b15b634440058dbf005a198c3b287cf0f02))) (q (q (ReplayFast.packedGroup 6 0x1ee26cbc7571ad3068c3464c7d881e37b2632c4a50e752a962878aa495430ecc3e342cd85320b345504c0b881e135c22d478d896212a43c646ab8d5623325a4c8e70dea23aa5a0c8e7117a2d2446e4ad7929a31844b14a5789621d024b6c96d1746257a452cf3d11e120d649e8753128519de2df84750b190e462e38b4085a33a0483c858e852f20d40c140d987220b4414b8089014a360c06c83990f8e0d2c33b489f8052122233bc6770f5a0c6c47688bd184e23721c8c08905a202941c88d832246036233dc963028e22d22a3c915123224346b48916852f022405282d10722360c06c9123052e0e6434c8ad70a8e24b449488c311ea40b4495429793761cd41cc80ad0f7e0a5c3d1867b113d1b4e2e3858a8c77244c55d891882eb244448588f31aee229206cc0a507221b4c168808902ea409c2c787f520fa2b0456a8e1b01b22d0c3d6417585a202240ba879f0f7d0ece01c83b282eb0b4404481750f9a295a0bac2d10b8e02240ba80ad20f905d616885c7011205d401e8ac1131e262c2cb85c70c7626ea560c38d0f8d05d616885cd156a05d231dc8db1df618ea55ac039001211fc06c859482eb1a64052839105a202243df87a31376199c0bd8175047e099c4758a6391ce3bc475b88ec872302941c886570da9151e2a388e88723195c16880891b060e4246acc7d0229210e1d283a704860434421463b91aa18ea1c8c2d101120e44529c7cd18151b6624c90f487230b441c886d920f923564698a81041d234e540890e8db3022416880a50da60e443e3838d13161b644d38f2a8db30d2c2cb89bb0b9a0e54332815f11b618ec46e82c905b2238400688a11b0e005c0428e8e8c77237410988e711ca23842818ac11afe2a045fc83e50c750e462e3858f14723a0428342d1814a022434c82d10c42234c53186d9085e0e444c18979123623544bf90370e86294c49782d704e635043b88ae11fea125c37c84b709c621ec43e88070ffa0d446c2439187220b440528a630db2212446980890d322ad46328a5320f9319684c90e0956b2b5c48a89191182245c52987430dee2b144854a538fa6294a531c3910d9e234c05290068cff20a40a5467982aa192a02ac055156a1654251858e87a7165c53142d18722029404489c505a2234c1e986cf206d0f4e05282d111a6402a168c089014a27141c886990cfe319436788d315ae0f4c1688a730cf10b46168897687a741d488991031a6616b41e94ad795ae245448c8743122d319633f80a511a626f4889909522062f1469948d38cae0e42280c50108562e9a33fc089014a3edc33f8d9685a3241416888d28cff0e4433f80390b16165c05286571379271681987c6913f195c44f823e87230e443df808887230e4447743e985323d7a1c8c089138a1f4c052839112ee25ac4948fe512290e4604489c50fa631941c880a50daa07141f44c9f824a04bc05d43e98f8e18841f4896f1226249c7b788ff101f3f7c79443e98aea368464f803d07160fa46b887051c2a3de47438499101e24821f4c3e91b41327e6d085971e710fa648c8c9f1c2a1e641f48f789b431e5c3cd8c9f0e0a0c844964d9781123c643e34d71a072266c4824d2586fe1f1a67ac7f50b1d319604489c513ee319465bc12b0f8d31962de8a38938b02240528391138a1f1a594c289077128e6807858a938b3c643f2439181120294369839109da1f4c51c8cc90d3227148538b290b1927164c1897912e225fc3a18e4d15c2119c4e24b2988ce2b6c3cc89290642245256dc79916521b7c3a189191d0e24b21c8cadb014a28e404486990f8e262c664857520662d143cb879921ba0c8c1c84b459236254455b890695b7029451c873700161b4c04487c700722b6c3f283b1075e23a452d8cc90e6e165c7ba8797130625c44bf8abb0e8605f478d86e095b716f44fb8565208a14aa51cc0a5011242dc4d3444f86fa1f12056c38b0f8d02960528089015a113c51c4a7780d215ca227c729089d28e605280ad0cae368404447e1871243f4006444f8f92113a0efc72d0e72033c8ac40ad814a1b2c04481df0c26182c05687290f922abc51c8ab2815b02240ef860b014a1b2c4c886150c261794366867f0d322d1405691370fc2264456d8dcf212a455488140ad91de182c4c886150c26179453b8ee315b6165c29885290ae602c4056806907820ef4146834695b71e5c56d803d0de6135c8554a778c16184c7138f2b14ed2d1604481df0c16029436585e50fa223bc5a287e095a7252c5738f148fc31f844c890fb22062b4c4704b45814a022436687d11c4e02240ef860b014a1b2c34c867f0fa21ef453bd0fb0b2e14c42948573014202c4162819311d22a2446f41df8112274c0ef4a399376172c11a8a3883bf02240ef87c68a8f441445e426d823a2222114c4a30b29077e04487bf0696029436586cd01121a643e787d114ee151c3f08657168a25e4497891b12fe254446a896720aa0b5c7fa838d071600f425a81df083235fc2f98cf5133a1ff413681f11b6a35cc18e8228968b29dc04487cf168a238462ec5ad11c929de53b88ee968b022458bc7d121f529de04480a50cfe296c3e88b1694b7163c298812b2089162e2c5858e913f196c108426184c23ddc2c28ea08eef0dd47e14679929a245c55b89028c770a7c89e42d185a2067414c889e8b77) (ReplayFast.packedGroup 6 0x196c29885290ae601947b548d18c16096c03580a50c36264430a86130bca15d429885290ae6028403480b1015e25fc74988d9127a13ec01688d11a123e1a468c93d09f6342482588d09a130a2c0f6823b0f0d24f60158bbd18923ed482586ab11a33ff43c08975127a35544684c49807a0814825831092ff25e44a0897f12e200f434e8419167e0e1c3458b2b0eaa064c66c82c5139e241a60ec9291ede25e2556c7a50f522d0c68444078f9a31221d8cd510f51096e035900684232ab432141db81a63be2035c65d0caa076c03582110b7a096a1d7c6b91271084620385c71eea165c0ed806b0f7e08443e8889084231f1c3df86370fca0ebc1d887370cc2084411f817d137a404a12dc58d19da096a0eac2890772075411f4a7f8b2e171c4de88ee918b24bc16689068c6f1f1c3df837d0fc910a63e58390880f076c2c68ced00d6096e52d87c683b71954462861b0c16185430985e500d600f40ed85971eea084c31b41db918a185430981db007a182c330865f08521a5c12d907f080e3884253878683b7231430d860b0c2618542f2806b03b6165c7ba8213007a18de4c882410896137661d909d12ce24bc316862b1bce051426e8c1c83b7197c0ed8e210015076e330865f001a182c03581db0c6d186e3e4861a918b182c2f2865514fe165c2e388c494ff198482f9088918b33243cb86bf9306259c56f894083b7399c29841bd8f82076c3f2406b8cba06f403586bf118a40943e389d3071229fc6974d45a29a239a697c58d138e4182462c6130c2a231401e8abd870e451a462c6150c261984035865f007a38fc591800d0fa2035c72d8643177a1222035c655118a06f4035800b19da2af439b406b918a34bc2de89f7138e033c29885290ace01aa697c8c50cbe34bc2e38b1c9a5f23144e38d2e918b06f481386150c2600f4330860b070e1f04462865f001a035c6a28b0d9cce14a2462cf750b8a171c2c381fb22a21f920dec1bd0caa33b4330865f1cb2003406b8f60837b2c348128dd720da1f1c1c4803d0cbe06f44e3908a837b00f47ba8661001a035c2ca84c9099e1a5c0de828b0f0e08f4462506d961a41b481285bd211e27da836cb0d204a41b42e3858f211f271c06a803d21171984546506d963a2c3630986150c1619848368b0d007a1ef4810907ea0eb13ec3c350219eea17142c381fb050213ec8108314a0db41b483a86612113182c83fc5310a5241cc2b9507586ea3dd42e2858722a207ec4df506da0da41d463b50798b8e14c283ac60b0ae641b42e386610a6241ce0328fbaa0df258c56f893ca0db184c30a860b0fca2c32834c1b30d2d41961c590c2a0c3235c697505d8a5e01948ba4eeb8c2618543de8eeb0079416e309848322ee165282cc1fd04fa099282ac0650a5d4126868852c8a47161c29190398cc6418a81bcced0cfa1bc2819c8b111fe0b34489502d916624541668900913f14c4868806b07b6227a813c67d0015388e71183149a8b35142984ab58b2a163407d8ab4a04b0e1c3e35021987e1e1a5dfcbbd177e452280fc25f146d406e01b8f5aa03308ac1065011a07214ea7adcf5b0631400e801894e98af315c4b9422981ae08a44e34bbd80522ef2574c1ff062d08a61148ae8a01f1d1472650038e8a2532635cc6b12d120d641a893a9fbb3f741888319046a44ca800cf71062123161188e6e8d57231435589389ffb24e44b588ff1aaa2332355c6ab12d50a46148822b046a0c427f4c23b03213db64e3820503f63db2785c8e911e223bc78588e6896312c439e4fe1850a06c40f54ad395a625e2321c643062d3ed60c88f289f6321fc2724fab92be259449b8a8512c53be62ca8ef90b1d3ea61a589e49f1f0e0477542cb859622f27c5c7ad09663e627c0cb4911d93dfe47f89030dea24123dcc7b9222a1ee457891249ee308f41a44f6da1e600327b4c29d0fdd1ee681487b89b7300a4013873c8d4b1a946dc405b8fc2377402d803c9ebf33542104f5b9a8e08326e1c6f30b2e18a43d6831b1b853d5e1aa8d529e9b050c31645578832155a7a2c26b0ee13ce601e838900b536c6825805b17b300f43f0c4d901ae36c202dc0d5221e00dc30a87e1090a016a187c30f0de1261e34d89ab0d16313c20e83ee92a7254c4b4898717b229f2797c07d0fce2072794c1ed03d2096c0e14f1f8b0a26ec3cf8be89e37273c4db4f199c9a2a5c2374f1585c23f52130c2611bf92c9e3c58b270f093c3e25584fe9e1b0a240c58e029dff0ffc0164ba98ad613e45d44a2f89ea28ba724c3f31c913b8e35389aa9d63005c7584a658f5e412243bc7d910ee29944fa4ec7a08a3ed2725c54f1c9518de31b85289d6f1ebc7b84eb18ad243323fac5c70fe9220e34d888286e30dc48a04e8f806e400a73cc5bd0b1939a635c8aa88c7f1a7475a44df8a8a137a31ec63f0c791a86350912a9caf149c8844d7b8b3235ea510c5c9144109fe013827e9beb44744e34395872a3a022a6c54d1be9386e1769156889f1f442274d838c16360a63bc5c70a5112362468c769c2b134c2144481807612026cac48d1b2930fe11e8c3e9c171ff4541899d033e1f9a701c2e31cad336e66d83f09bdb08741128a910c4e1dd262ac35118a9379e2f98de3827e18b20cfc74d033e1a326dfc74d1b961a32239c74b13390f3e1e7853b0bde11ca6d0c35b0ebe)) (q (ReplayFast.packedGroup 6 0x101e20390928a0f417c309804b00d614a42b4889e84231b5400c845e815f00a41fe8e1e80d71854309803d042202bc2838ad50096184c30a8f9b189200341fa806b19920e1c70f80cf0b26454423381ef0dca23aa283c0af0a0e012a35fcb8311dd1a9603285690a55141e1fe802b00522b54833450191da23bc5c188ea842301ac1c387e50f8102be035865f1992198400680d7042101ae0578387009627b43d68f9906720cec1fe906700d614a483c80071f1228dc2a180591d9e097c16384fb9f4e239445088dd1aee2362264c6c903c902be39b8b43015d0a8e3a189b70ee2087479340af870e1854309804b00d602bc2448f991cb625fa057c3fd094a1fd42c9406b80120fd483387f513a9012e025806b19be0a8c32b80ae8547012c03580af0b7a269c2c6847d09fa27dc15181230c96159c74090b519c90a8e025806b0b7a132428380ae80d7012c03587c685173a04863406b815e0a8c03580a50992195c27d80390096274c1a5839506fe0494095838d025e163c14585970cca007400682e52136019405944fb89f602bc15184c90a02269c2cb8b1713f9140615184c900d6029401e80af009614043e345079d0242d42c54501872a097485a8a5b0b9217145ca9074851716548ac8ca10e3a0a2c3c344fb80960a8c4e988ee8993012c057836d86da1f8423a84fb1e7111d6332905a882f138411086a51fee313c34582451506105c40342a38da611d4151804b0992349401e4475809602bc03589a709062ad42e2850085471b4c23a87e50992012c057806b138a1f1477d834b071e04ac2c78597187643ec28382a30d7d141e4bb8915183a240223ac04b015e171c2c78e810a0e11d2369c0af00960db458e84fb8b8e1c9c19c87ac89bb201c40e44c98992012c1be87c68993012c05787e1006e11d47db42a393220a8c49789671606241c2f786571eba0f844b844758b8e1b4c74086572169012e264860b00d61854309804b014a34ba221c7cd1819012e27d82a30c2a184c01e88df0bca182c4c884c9073613ec057825b080e0904221806b06fa012c46b85970cae1aba025c3dd08322cfc025806f09ba11d2221c9671282260c4d58419167e3314270874b088618c4087809319791aae6628cd089f701ac47444c989f60f7405786130c16132403580a50c36264430a85e504b623a4477803d11be1a9c3558419167e012c03788f50d1e0e2c6e846ab816a239437986a7083210fc26b90fb0f0e3ecc3ca862904ce2fcc1d544fb815e184c30584c900d6029435585c91eea17142c28b9509f61e76378822b0f0d1aae3318665001a2c3429844c98c161aac3f286150c261794057825b1272132446b85970d7e453c56f88ec89931aac305899100d602bc30986150fca096c44d89390bca0f743ce84c891af182c46b85730a5124e649f8941123e243401e8f6f1dce23da46bc0af0cc61ddc298489b92ee245401e8c1d1dce2402355c0af0b8e1aac7f587a50f5226a407c81030b2633b483c46ab815e096c3de860b0bca01ac35588d70ae6195c44d48d7815e01ac2f2860b0f7a096c355848511ae195c67648d7a0f21dde03289b48d57264446f85c721a241e41ee88e909921a9c20c8b3f00de13766e8868e89931a9c23a804b8d4e106459f8cd914f210fc345804b00fe12ec6ff447596f2241212dc7e1137d02be057825b09ba1f4c3df43d38ace342a151c6a30d4e24fa12dc4dd015e337c26e80af0852096c2de858d08ce01ac80588e91ea22b6a12dc4dd015e0a8c12d43ad86ae2682174c1a115490a8e4fb80d50b7a16343e782a309ee13c424488d7070e1f12151c7cf13ee16f465f864f0ace0a8a0c2c289173d02be05785c7030a01ac26e80d91eea165c174914b0fa20a344778a750f090ba605785c700d60f4a0c2c06b09ba06143bb9006830b02bc0c285c71eea165c26e806b04b6029464d81df07f6196c114c00d01ae08a42ca84c90f0e08ac11a8e6e830b02bc2e38f750b92165c12d806b014a137464d81df0d061964174822d1cde38d2057c25b015e1f4426e87be815f02bc0c284dd0b1a33b459084c90942096c30d806b014a163c3e3834b0cb62a3433e80cd0f0e00b4133828b17e623bc46d88dd21320e920c2c25b0c3602bc49e8c40815f13742c680af19da196c1d640af89ba271c71b825b0c3613742c68e930b1e035406789c705da01ac05284671bae00f423a8a8d005a059410986ab0516061405741e78d3a1a9c49c40af8a6214a465c8179015e079a355c6ab1ffa23bc64d86d911d223ac54e86fb13b61b940798a1e9f6b16cc40443918f9a0e42749c4dd0b1a00ec5908037204a162a468c13f1c49137612d806b014a182c30986151a5e096c03580a50c16184c46885c509f63dd410985c90b2e186c4c885e5137e09041408e930f0e1ce426e4e938c16184c1c3902091a3096c03580a50c16185430988d11a5f34bc01e48d184b601ac05288d10c36182c749893d1fda100c30a8613007a182c30984fb13be1e1c140802d019a38da7b5c0651c6d3a4e468825b0c36310662088ee9ccf1bec05a4d2f8fa20a1c59348d184b61854309911111a2312c7f68e5b1a5e0fec71a4d2f819e0f7412d806b014a186c30586150c2634bc27d802d137e0a043c386f311d23de44734d2f87f22ef44bfcc490019234630588d1127b) (q (ReplayFast.packedGroup 6 0x196c3418659046600340de81db89de1e1a0dec1db007906ae0da8f7a831306ac035415d80d602bc30d85971122002c0ae806b0096050c0ef8cf50d063dd40c4865904510576035815d015d06361068d3a82bb165c073c61b19350156035861b0016012c0a1803b006e113c05785970b923dd40ae80ad01ce002402a8ef9208a06f40c687390caa1a0c0c5888e837b057c2b482e681cf057405785c5006e00ec00580e71de906ae30d8890831b2e6c84e81bc82bb002c81240af801633d4025400b80d6184c30a803d0896002c035861b0c26185401e8abd015e165c02584011121002e03586130c2a00f4225800a82871b14052400b80d6184c30a800b007a012c05783fd1fda033401682810286186c625904913be1132057c04b001602bc0ae8bc700d61b2c3098615007a179430d818d0b2e17247ba8abd0e720a043c3878509ae1f4487d83ca831b01ac02586cb0012001c0a1853100ce434439c84890d0600ac27a8fb3031902be03586130c2a00f422580af0c26185401e8abd00d6186c50240af80d6184c30a803d0896184c0058615007a050c0574175871609f2057c04b00161a945e386130c2a00f4035861b0a62016402890d108ce02bc8328ad482870024035861b0096035c72d83870626122427a84a521562ef2057c67b1f4e2d7468881750df62a7474386e511ea229c179814280171854309803d009602bc1fa840100d6186c006800b0b2e3dd42c381ab089622420d5c3872289002e035844b015e3fb405f804b07ea0034035840107ba186c0058bcb035634c413282d1871606dc16342659df623bc474909d0cf61a747bc8bcf17c21e545f141ab80d6012c20086130c3615d41c382051fba1984132400b815e3fb402583f5001a312c2b4800b209102de05b8e1d002e0b92005c04b0ad201ac30a86130c360e1c62480cf040a3dc41a48d5d1fba002c14081b703561e1c17284511ca902be30a8613007a38dc035844b00d602bc30d82d114090e4617080171fc10b9e75882e5016d0b4655e80ae84fb1f1473e42658356239c7c388ef0f0223aa057c6130096387c057853101ee164c073c3db0911034e142912e813b14a42a184fa80d70274305804b13ee159403580531a0901ae035809d0c1616f47408428813b0b44132804b01ce100404e806b01a642dc5db40d381ce012c200809d04fa034c85b858e85a3099404e863684cb027413e80070096039c20083dd00d6171c2c7839105a237d47c48a3900a62edc32e8cd708aa02b4173425b802e0f4204ec0e700961004035809d0cba239c1ee88e91ef223b438288ee813b01ac309827d0c2a00f43f085e501ce012c2e384431f12197404e8401178e171c1ee898f04b61bcc3d6831b0a0d027613e86130c2a00f41c5806b01ce197402584010b8e3e245e384430bca0f7413282eb0582374c2c986e90f5a0c6c47484ff12de257c45888cd013a225449344ff97e6148a132c04b01ce1004035827d0c26185401e865d0b8e3e245e38ee70716110c2f283dd20a63bac0d8859305921bbc37482650f5a099c18d84ff0a46257c4588a93124d148e7bc850791da23944508eb311b913fe4b088b3152624a2173c2e704b61bcc3d68f731e52389a214c9b500d509f603580e700960fd44da425b8cf63de4108d02d125106f6462891a82bb15a482a40e780d6195c07385970b8e42920adc03909063bd2073c04b19ea01ac32b850702b6184c13e85c509fe16147ba825b0c2a01ac025815d137e07f45f486f3187e197473b821108522f7c291845b037a0df407345238cca148a283c06b009615a4332905c885306c47738eb90fc909f630a8613007a01ac32b806b0852096c29890d10a0e127c23e848500b2012c29485690bca263410889b500ce014401681fd0f8a09f447447c587163f6213ec27d0a52150c27d837d04ca064c34787c510933cec45047c59142236444e8bc288531974035425b8c2a184c5ec806a82b71854309806b0096171c63b90790a8615a412d90d10cba195c283849f00b2110c10884fb08861ba43d687a502060d043de803d03624162035c04b00d616f4305856513ee2124214858d0e6e1f14590800b007213b426786490c96118c3e980f502b602a468247c580d63bcc025467ba066249a035c04b00d6100482f406b80d6012c53f8cf4827b0b8c5dd40999eda36da035c0991eea084c2e385970c2a184c2f2806b178e00f412089bd1306259c09e88b880d701ac0258407880215a47b5852e813301ac02584010a62321c2b48cb90b26119c04c865511d623a44768bd50dee23ba0a1c2f113850266035804b080214c464385691972164c30980990286196424441438e66101a04cc6150c2600f4025806b1fd61ef42008143073214c402c8c870ad2264c12f87c512563a6c45a867b01322d7403782c68f8b012c0358feb0f7a10040a181ef0a62321c2b48cb90b2619542338ef10dcd050e51b87c4827b18ac3168143027a2f923fac38b058d1f1629485310ad232e4711406b80d6171c2cb8cc922b901ae30a861300d600f2283c3d717b9126624c84930c550f2e315896680d701ac283905f0096002400386130a6243440288489091612942038667199210bc073837d2186145477d83ca8da723b435688e687973ffc3c883cb07de218c47789bd179223942d98f4b0ffd) (ReplayFast.packedGroup 6 0x196025800b131601541cd82410bca022c032827d12ca444c4c189771332140c59d8ab113d609fe566825d0c5909f61cd827d12c625d46998ab1159a33343168091083e043c7f3427d91de3984472415d9ae22462032c05502ba01940c7415d8f9a3b9a032c7cd06fa0cdc03287a881170e6c0058575128e25344a7894b132a1d0c345841f083a019c1cc89510dee2cec5398b830dbe3f042d8821f0ff5019e3a189490dea2aec54a8771136e261c10e81c710ca09d2025c26500ce002c4c5804b0a06015422585e500162b34666806f081e022c0ae8697037603720aec5031c761a643608cc911de2f243cb8d7d220234cc86e815d1bc1012e13280551c76112c00585e50095019e132800b00aa38ec225898b06fa1794666840f0cc2012c0338fbb203e1a5a033c2ed07361a643608cc911de23ac53e896512ce257c5398b8315762a5c41f404b9316012c4be8d3320dd012e025827d0b5a3b5c539806684fb260c4a08a850caa25c2025c6550095099600588e084bb043c0488cbc847f16b47158de7042102de1908b3b1d0e1c0c3808a83016e1e4429d82a1053e08fa05bc8210f1e143c55281f50ef101560058055016e08a447041898b5a43ea02ac00b0bca01544c58189016e1f2447088e911ba333420e841f11b60fa477388d884230c9c40440b78016179402a87651316238405b842f0482333456688e5042216b476b862b0c5a126425b84e5021e26b2108c055042223ba11fc41d0fcd077e359896a816f002c05b88e103be08a64778c5d2295077e02a8189014a184c3e48b2704ba37f205bc61300aa02dc0ef8e36816f002c02a8211031217941c380b7193642544398ae684230e1c0328e3e816f262c4a3894d1242252c49986a7167e1064037868b0d1e3d8c66c8755032605f405b41898caa06220fec94d12922a744a841df8012002c1c380d71bfa2efc3214189801601540c4818f071637f45ad418f801641f20c4c3871bfa1dfa0c0c41d0e86140c3c882a1053e1f9c6a9881310be01d40308cdb0a3905f6287878f059e0eb457c4175922a23cc4f58f1a82c3251c4a68921129e252c4a486f515762a543a189b7130e2b143b88e9f10ce09c414b415d95762a5454b879107ca0a8414c8e0520ca22fa092c241122618ec37a8a85152a2a5c48683e5011623047028b19030201ec5f240e792221e4414c906511f9015602a899900aa002c47085e513163334566806f1de223a476e868d083e064c4e787f511b1034e0378929136e107c20e8193139e0b1c47a40b7858e23e2057c8e111d623947788b4911ba23a44738a630d1a313c76e868b1c56107c56682711c4a3a7c541809d80f61f9a035c503152a0f9454b896113b227ac78c8ebb135e138a02ac055001617944708503159a1e4403790651df5015632a83870016262c2f280550d3219847dd8a3704be1a5c20790110d5a33344a4405591da002c4c583870f821f9402a806b11d5022e364906880d7002c2f288e1070e01ac3308fbb146e097c4f4869680d71b240358b4911ba2c6445e406b870e01946988a371cb607bc23386e50ece1b9a033c93f08664042032c9bb0b0e275202bca8511bd015600590070caa01464708f8111be29ec473404b9f56251a005c04b00d6002c30587cf17b5002e035800b0096050c02b85c91eea2e5402887d10139014602b806b00161994331859700aa0144025861b06da019c00687c7069604941c68ef7213615a403280b680cf002c025806b0286015402b8f750b922e5401e84ef09061e7202bc00b134e0154028828b00790156028804b00d6002c30d80370fc2113c05680550b923dd45ca815f0cc609fc0fe82810cca195c2c4800d0f8e0d2c1a1823f031e015c2b480651dbe2e8403782c91df60acc46c405781162f1c02b805909f50156025806700d601442c7800b1d021f8401b904522c614b46ba805480cf002c3f080370b160146309861500ce014204ec28d0f09019e01e844b00d501565ca802d05021132028c00b00d626fc0288f750b0a09fa028c615009601ac005806707ea02bc0b0861b00aa0d0c04e805102ba26d2028c04b00d6002c03383f5015e186c02a834308020f748b18b95005a199422681fd001a14b411f865d00a205f40ba867b04221a7433840af9f1226d204ed16305021994016800d144205840ae40678c2a184c035800b00ce3dd42c2827f0079019e30a8613007a019c0738ee7013a14c2033c6150c2600f43de806b0c3601541a1804b0016458c05780e700ce2e54016866503fa08fc32b818f0a62034c04ec059013905760668caa80cf002c02a853121a2019c51440e7809615a429440af85021994331802d1626003202ac6150c262f64005c00b009601ac0a1861b00aa10041fe80af089e1f44073858d1eea0a3452a88ab0079039e3e88b2109de29543c1828d0e7d02be02a80e70b2e02bc02584010311039e02a80af1cae01ac30d804b08020f7400581430b1a2c8407387c7069623bc0ae88e9035723ac473869d179d057620081ab0a5a2fcc44880b50de61e542268267074a2372073c00b00aa16345908aa1015f0154057804b0b2e1004073806a815f002c025805508020f74035861b0b1a271c590908b11ce23bc474869d2045015600580550ada01aa02ac0550016012c0358143015e17247ba815d0e72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1efc37a8d31138e035c3d18595062e119c0f786e481a7034c4b786b3127d09f64a8890f129a248447c832105320b3c86d87990e021c0c18088d5056509061a2849f02fa3c8c22d4189922223f41a6892481a71ab41d740b791be2a1447340a581a6002c052898b009615d41b080b704fa113c0568ad30482062413f42f994020be213fc911156e23f2120c5030482259c48d8907125e0a64167834d059a2c94159837d1afe068403e8d53199a17bc403880104fe20945418429822a0b9213ec04b014a18da05bc94712962544487827d089e02b4490820f11f20c841678625016e0a2a13ec94b0482253c05688f9103a3dbc03285ef1da9017602e869d1226257c47f892706420b3c1a6862480bb140c1f485ad20560d0c76b83e507da0fac2d68ab10a0617cc2f78a011ab623cc3fb881110160b3c02e88791c5a09f461643e99222266c47e43db859e18921e5cd7d1506089c1d6c2230cdd0e2e3cd87971afa1c047c2416186da0582157c53f055e1a3a1bec5f31b21034e00580a500961f1c812837d0716195432e80d281cf0b3c4cb40d396022d12052c26501a6012c4e980a501cd09f62f985030a7201f4347827d1341039e025850311ba2bb406e40d38096039c4e980a504ca140c005898b04821f841c383ad12522494496892b07961a8c3a18bc50cd227ac5708edd01a60f3e1b68acc8797263417443ad870e1f343e142e991d223ac3a189b711ce05d655d86f502ce1dc40e3821d154609d2052c0a50cae23b4005898b01ce09941b080a511ca19a412088e902ea23ac0c0c5030d461d0c5e28ae113d63b741b6853d1c5606020bac00b1316039c13285030d4619a402582410a8e245c217874313d63b741b6853d015a05d2052c26501ce002c1b085031316090402587af0aea26340568261014a25dc48c8905059e0a64592826302c214ea052c2410016262c073826506c2012c05680a484c717bc1a683e90002098a140c503122623cc5fc88d31b920a6c7168d5304fb0f941e7426d84fa2672130c50312c22444130853b1bbe27ac13640a591d2239405285ef0be60e6c4c78efb133a234c47382e911b10296281853b05020292174c34d05d10db62f98811133a219c66d8e910c460884622406b8a0623a44d589eb00d623b42f9839b131e00d441988d9206a2db44738abb1bda060a035c96500d6257a1b0c38705fb012c3e342e79dba0fa20bec49f1fc5058620e841f02fa2dd2092c94b12921a740b040e780961f1c8128e3b0716099428183430016012c3e3902504ca274c4c580e705ce0492174c50317f209f2173c5ef0be61954281838b069638ec12085751a6200fc131890511e623fc4ce8bf9131e09f66bf827c84c717bc2f98503059e35fc400899d100e2094063826305320b94166827f15050b9618e83a5042a0bf213fc801103216ac799427d9c4a1ff418e83a484c7246448986ad17f21ff46f687090cdd0496073826500961f1c1c5826313a64094005865513162364666840f0cba1a5c34c815d199a103c5668e2b156e049448b40e784ca140c02587c707160d2c81288fd12220a6416782b300de039a025c04b137d01562a2850315a2146c59d8ed70f363254315806109260c9c607404b80aa0994005839b131609042f288e504ba012c02a8a5311dd09762d68b3b15623334566862b0c5a12dc12e406585322cec1f9881d00ca107c403807f06c214f417482b8847f29f447740658a822cf403f8bfb17ca323a02ac00b131609042f2805500ca099411f8929125e24942d68ccd1676107c13f8ab0847f002c2f2824100961f844c5805500ca184c30a823f0aea0b9c152826515a609f43b28ccd083e1074566806f05ca1aa41d687c511950b9603782d105ca0db21d6cf2111dd0db61c586db04821ebc16381930d1a2a043b1829f0fde224a13ec91121ba2b44666841f15622b346f3827c85cf1b6c145850306861d94120836d15a6333420f841d05cd0db6488891512364374666841f08323b5c6f3862b102212647d8428b9242254448788f90642083c167829921b632cc17f8301142e05b46428842847f262c12087e51dce226c1458ccd0a06107c20e823f0687242c17cc99b11e908fe11f82e787d20a5e4839143140108fe4888919123643747158ed71bce18ac24c8be5047e0be2145c94f132a022c487406580960194132800b00aa262c14b88dd00960a2c7738f1f0bca33341c58acd00de0b4447288e9083e0b941a182e711d90d0e1648fd517e50b9e71582a504820b9c4ce8b1b15a2051c2d58c451c4a0c741d542e780de04fc1a88c5500ea18c41d4831b11421db43b58cb51e2a2d02172c03f22e90a5e02587e111b50a2e00585e500961f8412080a505162adc47a428b9a9a002c2f2824100961f8405288e90503107c20e83e911b109f664a8b1a84c3258447e841f083a0fa2052d02f122a23cc29d853d00fa01fc6a9829b1501022e49088f9041e0b3c14c8a170566068403e807f1aa61a2c29d874b0a1a0fa2032c7c904c1015632e804b8096002c4c5805506fa09042f2806514ba1f4414380a51b9e1e143c586f309ae022c13e40a787760f047cd823d01fe0d1a045c50307362b3466682810116258447e80a70f210a06281897912ce241c20f862b0c622b1c03f85af197909f64a3895101171e64318831b1855) (ReplayFast.packedGroup 6 0x35c203dc00b00b600fc5a2406b9236244c6c7891880cb0e6c052800b128e254448788f9007a252c4a4829902161a743c886bd00d61a3c29b8533057222ac1af87d100ca253a035c50f0a1a068c0d089a1154a354c2f78d4b104e1a2c0a484bb0c6101764c58ad30116140c03583430116017403d82cf052d01ee281829703020df414c834d164a35fc15981a30342267403e88230852319a035c8fd12be1a74035405d9222246c86e88f3007a244c085869d1d220fb46ad818100f60d544ce88070ffa0f2c7158da900b9022e4a389510516243c47c8921041e0c841ed407b8a06244448d90dd11e6244c167851b01163b5a01fc0330cae012c019805b018e274c005898b01ae26344708a5311b6237402580a513a6239447689d314a6120c3e388e901b20ecc01c88e70aae237c01f82c905b22fcc4508017052a0af47638594807f140c5fc87c7069612d46bf807b0e12056c4d3803f0b2e2cb46f383e51c1501ee2818bf911063de41b6826d07ca01ec34640c7831e016c019804b05fa0e5413280d7085a195c02d804b01b2140c0198a53014a0e3c6af859502160d2c4e9800b1316263406388f511fa240448288f311fe06042ab8bf911ee09040be80e7117e003c136827303360742063c00b131600cc02589d3131a016c06c8a53014a357c2ca834b0f5e15d403580c7125a24a4493890b0aae0a6448f89c10482230a063c5750f5e002c4c5805b0066012c52989d3131a01ac052838f1abe03642ca810b06961b6c1678d7f02e2031c474406b80d625820b8c98d0a06262c48889151232244c0c0855717f23894486824102fa2304007819d03a1035e32e8032818f0b3c0c080c7142e0b9c0d1868904c63332063c34d06aa26744058837050101ae48889250312098414c82cf03460ac202ac299056601f43f88055104a031c172405b8066012c02d84830b2a035c26c405b80b60e24052803c80b701ac02d803280d700cc02580a508961f1c3df803d090626942ca879f061d019e7018171038500ce03382650066012c2b688e50b5a26f202ac7ff15061fbc219807d1a5100ce019826500aa08a2033c03311dd0156151800b006615d40338b450486140c02a8d3305f2245a02ac98b04862d1402a88f5156e242a02ac05522862804479405580aa01aa121c90f041e09f20bac0d507120c4a033c8d90016262c019826505da019c492892f125616b41c540678aea23bc47288eb00ab0b3c2d685030a360df476b879b1d2a1e5c193870100aa1ffc01287fd0bde205c43c899d1b2a0d54033408b9afe140c5fc8d5b07ca1fcc3ff88191c5a0acc4e1807d00c1019e0338dc90dce01841218cae80cf0b3c5408249053a1c541d440579a7e1dba019c00b009600cc57682e900ae29740ae4057801602944c58057009600cc57683990f9a1d94455898d05d200f425a839b0aea0d1447587650e8626dc1e7806701163dfc47f888302e9019e47c8d9700cd0f3e13f8946868b252c4b0834512290ba63e685ba806700cc02589d311d9063e02580a506c102de6c28f068067015c02582e900660a94005898b014a15d447486a306c212d422682650a0602dc495890b0e862f1476e879105420a7c3f780050fce21d44338f19151e336c0f890ff01e216ac54140b780ae00cc17488e9009602941b08265079e23aa03dc50317f217cc62a8de7016e2b341e5818f00f63a7c3f343cf8aea0a9425a85030d461d0c4db8edd11b61e44150829f079d113635189471222258c4ec89250a061e44150829f136e3b741e7c7eb000a20e443c8a8f03e60bcc17b8c2703490ebe1e3851c86db09b409f8b11016d0d164ba850312d61e4454a8a8505420a7c1f287eb000a1fbc435887908423c6466687470be6202a174c0330547012c6eb418f8c46370a019c033031d01ae55b8910806700cc5e988ec8067015c005898b006625344b1890312ea01ac0c0c41f075d01ae005894d12ea1a8c4b18e2916da3b746b4850306fa26746e487ea8067015c005898b0aea01ac01981810d46245455b89008303140c13f88e90e863b744f5808b11ea23cc3c882a1053e1fbc43a8f19151e07cc0c0408b8e86140c4f58edd136e2f141be81a3139e2674566881506da1bd41518aba80671d944a3894b121e248447c89950e860b9c01985ef011502be13886f90ee101ae02b800b131601ac33482650a062394057892911ea1a8c5e287431dba26dc4f581a3139e0f3a057c0570eca26640574161874618ca057c0570096002c4c5806b04ca239433480a5089a12d405788e911b22f145708edd136e068c0b041258ee21dbc6c08e24815f015c714406b8016262c3b28057131a0494035892905d20d1447a406b801615d422788e70eca1bd43b8826b00d602ba227c74311d1113601e844b87121f1a092c76502490d163a18d6880af012c02b87cd0f7d015e02589d311da015c46e40b78be62b34087863080af19541a280a5009602dc3e3838d11d6002c4708bf3007a239c2258056816f0d1402580a5016e0d86560803c816f002c1a2804b0f8e0d2c470898b11ca23ac05b844b11ce22f41b08273027e0ea2225c1b51fa110ce40387e700fa38221d7c5ef19990d161a2818e86c32aec6b986ad152e140c6bf83610ffa1d1c637899c86c31bd475d8de50ee10d1632a804b13a623b402588e711d6)) (q (ReplayFast.packedGroup 6 0xa1c7f8442d82b215ac32944298f2205bc34743f3869e0d4418e8fbe87db1f643d543e997ee17c41f1c00b11e10f6e2ea8e0c850b1cd42ea41918c1e184401e412f89961e2a042c1b50d8e2d2c7d6812f1a62198434b8085050a132c00d8d09032207a2142c1b50d8e1a5c7be803d050a3f8426484491fd21e1a1eac69b0e9631d43b743cf85ba289a1e5c3811b650ece03481070a59073613986b10399038634d870901c10ebe6d78312872f0d2c5a5412b862e0c440958396873321cc46f43958bee13721c7cb7102910e2e104831686ff1d7c1b287b486f710941fa845a86e7155445b436d9eca3ef21b0c37306210d7e363828f03c90d362578530868b3e6c1b983be868705642b5813c8643236445e819d16550c3e35a899d10221ff444c870f1b4a1d843cb82fd892a2c6217cc565190d090e2b5801704850ba62b3820e85cf28241548dea85cb24c40058922857b1fac63483ae85731ecc12a87b6856b0b8c50342af8a9e18b2151c0d913fe175c19d87a8852f1da41d5429587661f02145c5290a5a12bc4c442818b6a09f6380879684db126428c426580221102131ca310eba130c348410b82160362130cc5b197a18b2124c5991b0d090e27c86d108c5090614786d11465042e4dc810a845b0ad415b829d05363d5a114ce730ba208f4706420f8ba214b20eac4f908b9071e3948aae838715942e88c86837b1f5c5d741b38f7e1f04307880e833f017c28d418f88d61d5436f41898d6a39aa0bec5051b7a1e5c28c822701de126c3f9881900c201143c841758be2179c484800b11f505c67be803c82db140c4a3416599ba002c0ae415f98c6386c683415d8a062d420adc92f0b4624820a4cd471dd20c4a091c0ff0246057a08ecf99062504363838ea682171ea439385d481cf167c7a640e18cde1dc474f821d038e102206cc7a70f4a0ce42ea40c7826201fa056c81110de140c565853b1636000421040a59e1a3bfa04cc42507ee117a044c01705c601741478fef1c0600f40a68089004e08ec1168239031607541e18c9f025e0dfc3eb87db0ad202cc036800902660d2c32e8953037a2fac3db4089802e0a3c1718fef1c0606bc32a819080cf0b8c00b806703d501fe30c800b0c3901ee0a98ba080cb002c044405d83660a0c0f54055884e13a422f40478b32179c023404b807600dc14181eb14460ee2023c549165a2c2c31583dd18f900fe2858daa806708dc11e83be801701ec01f80330f9e1f4c3e5804708ea002c48c898300ba24b2005c03f008e11d401984b500161f4c31087af0aea012c02a890b1242152432e892900d62214052891f09da2e9c2078ddf0132333202ac03f008e012c02a805d818e280202ac03f008e11d446d40478066182c02380ad1fbe00f2023c00b00661f2c3e7803f1b6203640ae80330fa61f2c6d8800b0aea1b6c31087af00aa011c2b080dc808f011c4858ab71241011e02e804705320192023c2cf00fe0c841a683f3164a2a6486d82ff060205b4023884280ff0174032c06512290156483897908b224bc4a8891b0d46140c1a682cf053235fc71882b30346068403f807d1aa633344448c6f1d063b7402a849b180d036632e803e80cb3a3403240d7908a07da066c10d01c220aa01fc03f00f70f8c01940658d46022c03d405b8e021c0c3ff40578432363201fc8eb00ae019401f80330fa6016a05ace8316661dba01fc03f11d502964398099207d022e3858d9880f73a542a485030ffe2a04716841d055d00fe032808b00f612d401987d30f9e002c3108575014a00fc49689290dee1a8c3a1868b083a29cc5c18bd50dc216dc2da846f0432308a01fc0330f9e00fc4764099823a181a02bc0330f9e23b201fc0330c42019403d84b5011600fc16482cf00ae0e1476987930066182c87e8a731706165c18d8b6f1519015e37b89010d46026201fc0330c4201943e7807b096a022c37b860b1bae00fc6708901085e1a8c3a18056807f002c019862100ca1f3c3e9807b096a022c0528a730b6a1bdc3cc83291d1a00fc1aa8357101100fe01f807b007201940058a730b2e420c54681650dee1e6401986210f9e1f4c25a808b014a16d41948e8d0ffe20ec802842f1a7e26643b7877516321d0c3a38e25034e01fc15b40a59296253c49089950dee02663a18bc500ad022e03d80330f9e019401f808b0b2e19543c99084811700e48418d3080f7019401f803d11d600cc3e788ed17060c6c0ba406580ca23ba01fc0330c1600fc3df40659b0600ca02ec90f1ede23e201fc0330f961f4c3e7803f11de23b4475805b8dee02d201fc0330f9e012c7a8803e809700cc3e588ee807f00cc30587990f2e165c18d80988067016c019804b007e01746ee87bf00ca0dec3f284830016056c4d3859507aa03345ca8f5880cb00cc32b800b0066016c01f805d009601ec3df87d1014a035c281806507d216b404588e681af002c4a4894f15c6031e2cb89a6814b002c5a2407b87663772035c3f322ca392202ec0330cae0172032c06b1221017602580a506c2002c01f805b00661b6c05287af0aea035c02e904301ae002c01f804b006615d43d780a50db6016c02e8fc3131626345f880650a060fa40c0806b00f600f42d68ed70f361af408587970646126c3fe899d011625bc47f8457033e0a6468081a31dba3cbc15c408b95c6) (ReplayFast.packedGroup 6 0x31ec51f48618e2a2642277c9fb0cae034a274c96512b62bfc4c2407b80d201ea264c5d1020608f401684af0a51109e63d8b9c80f70b8c03d4233884e13bc2314127802e0b84093802d1dc20fd40f581ad22c213220f5c1e9046607aa093c3fd09d21192063cbe7018e01fc09380ba90bb1d3c4ce4847807600dc03f43ed93ea0fb2099c1331e0521163cf90a91351210e52388d89083201c679483f8d96322a206c40d11e120ae0348108848b1a8c12287491d061eca122cabf0d4609144f9811f133a1d245ea86e10f321e5c0798219091e1ff2122c7490ee20914553482780760b743038a3c902b205401e481981e616e240ac3831eb5203e32d865700c51fee381870115051fde2c1857f0a22167c3ff47f59a9e14fa343c50b11c519c63438f270ce11fce7cd83ba833b067449247f19496243a210c86f0841098615c8b3b04c11f864ad85a3129d132e2a484ca8fbf21744a5461182b218421d9c6b9155508a62b387cb045217447398529076635441a0447b85363da2156cacd0f6e0ab43c840d187d22392064c20904060344064847b00591f4601b8039059a04aa3e1c6d11c9d05360a6808302791ef61db81eb03da06bc7b947a3866e06f23cec6a313991e06278803c8b9f173c690477f851e0b8c70b4779819600b2145c23105151dae3668a2c8ddf0fd4294427599ee09d2284cdc70c59025e3318665207a1bbc2848f611eea3e6c04b46ef8cc6199481e86ef08fa3e6c18b47638ec616a42d388028ec71e6c3cb83290e1e200a3b0c5651c5d1d36278878a8e87256c6de894e8c371f4c30d473f8bca160a30dce390c351c9e3638e4e8e2b1f6460641858036061237cc4db0bd218aa2abc3c908e10d3e210886907dd095e2f6855683e709ac6e5834f0e8e07cc12b46bd8d7a3e4425f46e990061ffc42287ef07923934372874703ed1af63d289b90f5117e63f987ff104a1fbc1e48da28b1f442c87b82c08a8b171c3d64459a07a164c62182b68823256c2f5896487e313cc1ff8464861f2cb42a283dd0c56302c66642e58a5a14a403489a91f2d0b366ea8310824321841f8407580ea0482165c8fd12d231ac4d142b7856e190c2c7859309a200f215bc0d513910a16504898484c71b24534422d997205220cec5e70be20b920ccc7a9050a1e9a0a1c5f90bfa202a039c19911c61ac40cc88e300e623bc0a188a111b222f447488dd111a104446d4199828623a446c88dd059622f4005848d11b206746e088a080e722f40a188e90d5223640ce88a111ba0b2c0cc88e3001623c4246869b162a098c5128f3d21b63a1415b8073061e33e20ccc8dd033a155403b850b0a7e19ec11641439142236446e82cb117a050c35e88ef0aaa01dc2858d930cf638246f585e511e206641a587c683330b3403b82b721b63a140cc865d006a267447588450ffa11646a187010dc91af60a188a111ba236416688db08221ac647886a5891a2822208c03f11ca06563e5861c8287236446e82cb117a238c46c88a100ee155400588f10d3623742468dad032a0adc3c7829d0326094c5068b390a7e2674403840f0fd61a5c1e384110d32237c0a186c111da239c139866d1b0a043234dc7af091a1ed223ac7af11d211d446c44738e9a11ca348c5d1155919ee28585fd00ea14f20bec5a302f915c62b887b689930e8405c42f58bce16743cd82270a9e142c29e84c9055e1e442be810f00922a0c17a8fda8c771f6c147863789f23c72312c7cf0c3b2c8c30dc1910f7d1866638847083cf1b1c0da869683bf079c0ef4615851a3d92143c7db1bd200f414387848c270a6c3c846118ad638ba305c6051d31181e1bb909e8c030a3401645f38bd62bba094c5f30252001a2f9d0e30252036a2f7c62b0c5a125c42345db8c023aaa15ac1590fb60ad22ebc15905be0f022e2c5c72062358205acc6f016916ee0da82c689cb0fc45bb84e4833f16dc0cf45af8b6a3e7c74842819d2a0a0454188cf1b4e1ed22d0cda50c7e20222cac35d166d16363a8835b0f69162e2fb8ddb0c5916262fb8e7a82fb05f46dd44cb9afa3e12226c7cb03650a564e986c70f820a5422681911446293432f869709f2132a21ac65f0cc23b3a20bc431086a1462070c69d082d008e01180e08b0f04b465b45858d5a3aea0c0c55f147501b62a2818080c7034480d400d80c60032029c05300190026004806c81b7002406d4007800e036a2b6c8c90b46231a0adc15b1245155e2cc8de28aa314142d084930a31151e15087ea8a7325744ad895912aa24d43a48e5c8a6f1ecc62c90768a67055c67f448d891a2362291c8f11496236228bcaef1dd9141e2818549141913fe0ac856b0c9513ee3c78e1289bb1e5c28b866c89b301646b5425d8a9e0ae412e44c981d603cc15744c3927e15444bb8621011e15344ad800b130a1f7c353854f0c4229e466c85410a1e28c43478a650572273c08d8b1a897f1ea42ed8c4c894b25846368968893f0514318449ba0522a1a246c8dd06b223c20bac17511f912267ca8b350e6a390223ac68511ba23c463d8a4888b71d44110445988d63e4a22bcd6d1fae37f222aca6d0ba22ae410744519ada37f47738fd6889f293401e444d8f8204cc3df444b897e07dc4228841006a1804246429382b21f6c1e1425987720964115831084b30a4c12c83108893175419e8f168867))) (q (q (ReplayFast.packedGroup 6 0x2fc163803116de34ec12f80fb017e0e14163803116de34ec12f8b91041a08ac0298385058e03ec7388659101e00f46eb84cd0f0d00c61c280bf058e00c40bb825f061a3d6a018c0e1070a02fc01887c500a70f3c2a0403181c20e1418c80f9063602fc16082c711de002c09485870b8a036c3e080531bae0ed403f86350c7214b40184129870a002c01c803b0b8a03ea070c385063202fc47780e10c4a0e14163812901f6211c6eb4129870a0c6400585c5025a1f1a07dc655037d038607c87390c4a0c6c1c282c100160b841e7834901c214e42b9822c81c3002c77740bf870a002c05f80e1062102fe3288385001621846eb80bf0c4a211a05fc00b070a194443080e904be02fc1898b3106363b4c6eb85e503f601bc47787af0fca18d431c80fb05c205245018165057614f207dc00b05d6458464180318f3600c43a140bf80160e1432888611bae211c328800b025203ec87180bf070a21840748dd70bca23bc47187af0c4a18e43e98c831d1e05942be87e1006315b4018815a90c33d6c1068027025119461c2800b10c2081432848619ff21712328c6510322375a328cdd700de179400588e30bc3283c57945c58622218418c45418f8215043e344ad8b2e361c02c90388203005c36882e1001613e42b58191029e19443248465020212b42e285e080bf157428c851b00be358a0eec1dd07810e562fa83949123002c47147f7828a23422bfc7f70b3615fa447cc5103ed222e01f88a0911324842cc8924831b009c07c818c910b2d4c4724815807200dc40a487592c231844a546eb8cc61bac06583168e8f17fc1db4389966a0e22371c80d10e207dc6ca86e28d771d1c7a245ef8c5614ec25b85ee8567011415943a386a638cc1d188230ffa085463f41d38d76074a090c121133921be72383e52275094e3e4825290d71eb4434c31104062cd2128c7c904a21f02428cbe519191c4e3eb8ebe8a3f089c428887b11160cac01080ef01d61c4c28f83eb0a11010602087ea90cb1c0c22342798e0609e20b0c55f09c20584734486181f2001a3cfc80b05421fba377ca711d0d004e403801308810e2637783888a731b3c29c452b876214aa114c2cd01c3038418c415d845205723bdc2df0b1d1de601580290ace0db23b5c34b17710fb63ed8b9707d91d9e147876a8e1713e4365878289031aa47fa885b162a2794578811f10b103261038203019200f423b84810ef11bc6279842c80d733ec403806a8dbf216c2d045c58ad21b442e2467f851e0a4a2a0c1910fc9147674f829b056111ee1f2847b0f21131e28e80f100c112e650688070b5e2a0a059c2e3001a02ca21ec5e517d63dd467a44378aaa22820c3c1870d863c121c4c5290a5a0ff486543878b16316c42c43098b3a15ec2348308812b025422041f18f220a840f843558f923bec129c25314d90c2617a8b5285fb320c296865b07410b6e84389d284a73e4471f425187120e1c01e871913a6134437883090f4d08464e987c103ce134c79541a383460d541584093874a04441d5403185ae2e0435d8273052e084401883a51e4a0ea43ca87fd158a2c64414887d0976138c129810f02262b34470403185ae09cc10886bb052e2e040188cd31a822b143fe879510520eac088814b012621f469584b904a20b6c271409385ae09cc35d821100622b143ca83ab02220a5c66987fd10522e040a5808f150635040ae82bb0a7614f425b8093100e094456742118652439a018c2550d760b5c14b827317020844018811b0222047c1ab83ab0f2a0c9c58c81f91506201417e8437087a150217ec2d704e61aec59f81a8852f1c2c17e421184aa084414b88071d1a2a0a14bc945098e1314686421185ae1aec2d182970422023c58c870d1506201c26384c502ba0aec29d425384e61aec0a5821104a60b6a14bcb81128a169c2d486df04222c643ca870d052e1ff433f42118ece12ec10887988dbf09cc6698ac50ffa1e54414814b07550b6e16d8c52855f179c157418b8d9610042b284f90bbe11940c580188bbf15947b28c868b8b049c1c8803c8b130b8c5d64545851e3e72277c3b90ef60ef2116c22d0a5a13bc29745398316322a277c4ad0bbe03ec4e5427d8b6209f2274c50f13410ace02082b2829f053c04380ba81c7010c07180c489870adc3174443864a305a208ce7f1c4103f607e816283e31e4436f86e1053e11b423481f113650ede2ed82b913390ade50e8b6883bb34541de40e181f204a204bc3b7066e077438a89fb09862cd41018097188e1fa43da409793f61c542218c0d10c2025c0ee83b7066e0adc2618597166a084c208879f09d224d44ac88ad0a8a1d242c480e10cae255a274cb0909dd104649f8965116e25dc208895b09d230bc2c485ff01ce1d7c40444c393f61c540ee83b7066e218415b8443202e1bcc29c85c5127e2ec44bb42b78b8e30f406782b6876f077438a89fb076e239463d8aff11c50ede0ee809700361c544fd85c7076e1eb437984c311d90ede60684430e2a019432b83b72075151619b90170a8a165c4aa8935115a13846b745c593f61c5426181dc876f0cf41db83b51d4513be49b8b071275130e47288df18f60eca0eec44311e1025e27784430e2a27ec261886512d2250c4bd8b050a9a0f744ae90790b8e01a44d4809703ba1712261c4c312c921964fd88df11d2) (ReplayFast.packedGroup 6 0x283c4488aeb00fa00fc28580d101f623ac184861311de27ec38988e111b63bec2cc8ab1198230dc609447f91de0c2647280d1061111c630d84711b9e23b223ec849056a2fba23cc083007911c6472839b1122283c068850b06ea23bc0df857b16162cec5a98b7d0f361be41e684911f0a11c4438881c86eb1f3423c83750f8111e63e68dcc86eb0dd40c64459982a2242184c50b0611115e87c8bc888ab1dc424b877288a305541c6864a84b7159c12d427b8c0a15c213ac27504f5008e00f802282531e3c09442db85b63e9212ec5f104b90a560b8829484b30dbc12c4075827601d2108c7c90421091637b8244889315d430f44438aea1772003c575000d036e2ba80da884715d430b44138b26238a205d03d11c50fde7a788e287c711fc47143d98b92238a1e8c5cd11c5033e06788e281ab035447143cf8b8e238a1dac47911c50e5e2e588e287231834471438f8c12238a1c6c5c311c50dde2e088e286c316fc471434f8b7a238a1a4c48311c50c3e24288e285eb11f447142db899239ca168c3b50f790a563e7829484b30b7c12c42c39cda104a131c3230885049e2b4812680eb17f403a425f8fb61d32014c0290a65067e2ae819e84b71f5422a415d89261392005c00b02b909461e3834e84670d843e8422f8fb21122052c6cf014902263648088845b0ddc533422b8c0e1dea03dc56900f50826362823283d71b3c78640998d820262064c2090191077e21781de82e31f2422840f587ee349a072c0170ad6053c0da801702e102e600b86c901e9021e5f9898f0592237416c88a101a2039404381eb11be005c11588f102e223a405c8ad911d905c636480f51fc205c2115c00b0d0e263c07280d1141e0b2429e806f058507ae07288e50abe263c16480d103d623a4114cbf3131e0b24114853d00de3eb2114cbf3131e0b24343800b11e20e5c3db41eb967e01bc1628f6306961a1c50883e281cb2fcc4c78193036a23a407288df0d4e2a22072cbf3131e06d447488dd05b2228406880b911da039456c88f081cb002c471898f17e6237416c88a1002e239450782c915d601bc160838d199e15a447085991b0e13641574087931e0b64450808705923f34162898f07061032063c6a708321a2c608875d0ebe2ffa05cc98f17e61b441c8801711d20b2405c81eb018e053c27c8ba90faa00f4269878318523424324871914c1031e164898f17e602e447481eb045223c400b86d111ca283c1f480c703560394473915311d61c6411588e1045a056c232803907ea333c3329160845b135c27a8e0f1f322a7a115c5151c8a333418788e3081e165c7408ee481cb195c07242298da20e4400b8457018e274a0f5cbf3002e1b442b5856911ca23840f588f10016011c47141eb8ad60344072856911c215ac47280d10a8607ac32b88e71c8a238c565806f0cca198c81e84ad08b107ae3d7856b0357034420640b991ba23bc03280fb11e202e42b5856903d6239205cc06501f623c446e80b911b606ac1a98f4683d72b7447040b980ca03ec4788bf3002e07ac4728a110696198c05c41eb80ca03ec478898f17e61b441c880170592053c27c8ba9007a342421184d301720d2c5048e5f11c506ae032800b131e2fcc3688391002e0b2420685e501a2053c27c8ba9007a119421184cf0cee195c73c840a81eb06d413181eb1bb22d2a05cc98f059219948b080b907420e3a032c0f500c9040645287b280cb019447188e511d623bc474898f02022dac478410180fe06b207ac0650d0e238c47488eb11ba0b644508bf3038a263c15281ab114a3bc43ab875500fe236c08088df0aa61a9c20c8791053e1a3c53c85fd1ca1019647588ef11d2002c03280f511e106ae46e88ef11d22fcc4c788e3173a23c403f90f90355081647081fd880e237a0d5c2d911422e744788ee311be1404080c6d107221f3c08040f591da3d44122406591d6237447782d9114223a45f982c9001623c445281fd00ca3b8c46f406580ca005c5d484f90ad60f442328609099e0f746848bb30b22192c07a802d07fe06aa0fed15311c902160f3865507b202120fdc6a30d19064675682b9100d04a62bd858102323c2207dc19101f6195c00588e311de2214473812911c906fe0df88ee8383153446f41bf8b3a23920d9c8ef035b002c47190f913e223920c8c2510f921c647508ab3035a0cf40c889f4835b1f24750871904a2002c0838341046a08bc16d8663090e3dda0c8c7c109463d62094c70f05e903ee3e787c101f604a4825818d8016238c0bcc50b01b9056e368825a82931b4400b856b07a104b62a984190fe904a63e7860f0f7d03ee3e781b280ff00c41c2800b00fe00dc07d82c705a2097c0dd83110632199c07c80da81f701fc01883851bae211c07487d30c7218d42f2806f01f63a3c1898149063614b456681fc81f701fc018800b00760e141148dd7108e189466480e90fa6097c10281ef0382197c77880e080ff002c03f806f11c6375c2f281910bc1038637088ea80ff00c41c2800b058e01fc0da81ad1eb6161c333818d01b502fe538888480ff0e14163800b017e05dc2e2807f063102fe01880bf0e6e355c1c28b911d82400205fc385058e00c400588e302f206fc349865f00c6375c01e8191099a02fc664888511dd02fe76082910f0d01fe0968dd680a7398c4704031870a)) (q (ReplayFast.packedGroup 6 0x9ac13980c10e0e1da43b687f71fee1a2c0b780c310163944418829d13420f1c33840c380b6239444885ed141e18c2060c27304d609c447289b10cda05ac0c1882d100e04fc2f68a0f093218b4038c59f08110196270855f030201c424f813f00c901e620f88e880cb201c0868aa880b7013c226818d009e1f2c085802280b3013c113898f089a021a027c01111ce008c07d88ed11de1c1411388dd11d21a744488ae3136216742d185a70b5219b43cc83d5064e2a0c3ff802f07c2013c28887e70f22012457b404f8022239c01180fb11da23bc38289b1112205ac60a402f8ffe218c0fc83ef00061022011c01111ce089c46e889100b6008c02788ef005e29c406b404f9122142c02788e90022239c34e805b1122089c46e80230f92039c475879100b21d543ab899d100e202c43d80650cda19bc0b5807911b6094c07488e108f6236203cc89105da0a8477d87ef02e20f1c4728a0f1be5019644886fd0dfe1b743fe806511b6030439f89d280cb1ff43b2822711ba390c12988e5141e238462281450a110166474801111ce1a7402d88eb11221e44027822711ba008c3b280e71fee1a2c0b780590dfa1bfc03288db1c86094c4728a0f01a223847158d7b083e325a032c8e90022239c34e889105da0a8477d89d302e217944728cc11dba26ca02cc16f0cda19bc0c786e1078e092c10b899d105e1fac15081f6809f004402d8891044e237401180591c86094c4728a0f04ae2382011c8eb11d2239c34e88ed1de23e047fb89b102ce220c0118e4d13ba063c562818308da20b4402880d100e1f9c0d281f701860d44289829d056601e4027405b81ce237c47588e90022239c34e822711ba021c4c7806517e60b6402d87cb02e222844768ef11f0215ac00b800b0d2223840cc85490d1603c45ac858481cf089c00888e7020e00bc07388e91122153460a88e502e23bea083c89111d20044473869d01ce041c03f88d90a1604b2083c8910f5e390c12988e511c205942cc8ac281cf23ac47488e70d3a23b47788f810ede2b842188a9480b7089c0328195010d0166113801111ce00bc46e88db06a2224406188eb00620c6c18e831f00b21e3c2828513060e23840fa8e7314de23942f6857e80b3089c46e88db063e0c7400888e7005e224447587911c8e0a841798a6f0dce160c77885e513a500c61a880c306060c041d283a7042a07d43c782a10272044c5378582805f23ac73388ee802323a411388dd112219a402c876501f623ac01888db01ce188408388ef00ca43e409488e102ba237c353879b0b4e16a4743870300b61ff4431884b10fa00bc45085630296139c5c7818b00220684404418b9b963fca0a5c75513dd00be42588290c42089c46e808f0316091c0a5802f034309dc049418b8d4e22447fa850b083226ac2a987550a7617f44ce415d880e062c2ef872d107d04a611388ef21f236f4448410781ce1f3c46d822711ba05c43948af507b6236470c8b2f046a08e444688bd0d9a18dc34186590809039e11388e51122039c3948af5038e2cbc083802d088608e441f81c081cf089c0d9403191d2016407d88eb044e237444882ed02ba23bc032803101ce236438087030c4a23940df82050f360ca43fd805b0ffa2084094878f0a22068c0d082b106ae0e7c4ce85e90c5904a63098791053a29bc09441f18b46141447282050492372430985191d2a17e20aec7650cd2390c0e3825311ca08142cb88e101a2343420f84191d2210740ae862a81cf0164477889101af1e5c31281be80b323a411388dd11da266420080e711de016446d865711d600c47a886bf0f3a23643cb8329064e125440186e10d762db406b405981ce23bc1138891213201646de88e080b3039c4778999044e237402c88e5140223a42cb840105f243aa073c40100b22394476899911d222443e582a311b6195c47580e70de627fc06f850b03e1066644888db11c214140f840e791ca195c47588910f960a8c46d81990636089c46e8fa507b6383447082390b2e141406e82a501ce2fcc7488bc507ba237c367868281cf14140f98791053e0a844db8ae101ce069441c87eb08da106c2bd858102323942073c2731a82115404984b7082e210202cc8e9112201640e0409b8fee18ca038c4e10c6230bc3fb4059844e188404388dd11da2664474889101ce003c02c8071117a09cc50780d10a1607440e98b0b15d6066c3448d41158a08942f780b70b3e046c5f2407191220c24113862111ba005c36788a1178e051c31080d11616302c318405981ce003c448822711ba1884043854300e2005c4508147013601642b782af0b2e3b6a073c891044e2374184837500e21b3c2a1862101a22c2c023840f11c2117c2b484d715162282038c999044e23744768621010e150c217866911d2224445e827301a22c2c57589e1083a11942b488a1028e0b5444a867b15a2039c038863119760fcc619859d1d96366a232c50b0c4203442a188e10ade16641248d7b0a3238ac2a8808f192a206a1bac891044e2374476830906ea22f4585840f08ba135c6a084018cae3bc21bac62111221b3c66584650952321c02388e086130f742008f3511c108164728bc70ab2157c102422788e2236430d88e50736224450780d1007e2bac18488ed06ea23bc0df8b5316761e6c1138bfa861311c446c861b11ca) (q (ReplayFast.packedGroup 6 0x1e5c7318597027d05c600b86cf09da15ac5d08be71709059e35c8799011605c43b8416591c223644c78bef11ca21dc477884902b223c40a688ed038a0e6c36d87451b7205940b3802d0962122c27584ff11be1ae453985b717063f040b8cba5043e2dea0b3c8f10e8a2fbc4c782c9051208f458741658bca2afa0b0c33f0b1105365f786cd0e721cac005814d17de263c147825f11c905365f7898f051e21244c7815311e22364164814b9422292c1a588db1f360ee20a2c55f11d23cf4353827d0f321b846cb8b8b043232420a1c0cf1e2504fe1a48137871e3c02088c333066a0db2076c34b09c2157c359839b027e2b7c0c0813701da04441dc82670eea1dcc38487070ea2214209fc5f70bea1ec43b9822119ee2d3c13a41398fb627d419f83371456329c27b85211f8e42341f641338da20a3c0ed41298ad6056400b81af084a053472a41058fb2175432940098ad6005c27f846308ba041429386cf0012297a08bc84917de263c23e8a51048604cc3bf407d90921884043839b011e23b4470854f021e2afc47585030e9231bc3a8807d06fa19744804113819e104a03ecccd1596140c056880b00fa205c4368f5f098d043e26f85f10a9e1ae42708cc50302282c565810f17fa116c65e410b8a16153c5ce82b90c16392c63789e6820f0ffc27984b308ce0ed422280ef8632196c20540e988163c4a073c361071a00b206bc7db0ecd03261b0838d0c021f6c3c240c589e20e3c32740c381aa0c4a060c4f915f502de36687db051e0544516834481670f5c663409d82a602ca04dc6cd0f09024e126888e80e30f44038407f941a064203cc4671e0101ce1b783111f1a0dc41dd8b6f203101963da875b00c901c61cb802c80cb3ab4509899c80c31e9c3d2839713e901663eb8726809f3c048508412809b312c59091071e25011e3309072806315a450c402f8cc2197c20580239eb6211c789400b804623b4008802f0caa0014472862511b603ec11388dd0dde23bc0b8800a805f004400288e5004623b431288db01f6089c46e829511de1954377402380e2089c46e800511ca19a43568023005e00c445e8b41163212ec023804d0f961874226800b800a2394113807300160372026cd3f11dd011e21c866c806300bc01181c5006223642a180230cd21d9400288e50022089c46e88910a161524470804711de1f2c32e85d105b614ac34840478d5a2b8c3cc85a70b520c9c401883317821e42018c011036a00c415f82e1086d00c600288e5044e23741c28030805f008c11388dd000a2394008802f0592263c5f981b516963b4c018cf2b11b63f3c798402f806200bc02640318046013402788910a16089c46e86ad000a239458c8e9f006219b43c8849300b2011c4774059912223ac334822711ba1d943c98ae308ae3f942d4807f0dd20a7446c404f8d5a339a026c8910a16089c46e86ad0cd21d9400288e5006223ac7c08a9515761e4405a86bb02d601340c188651ae623bc1a58df8809b142c4168831100e050c29e8cd5013900be11388dd0d5a09cc6f781cd03a22244285822711ba00144728791005e011e3e5844d0c3a3bea017c50b0d5a23bc5718705052e168c2d480b5163219b421d802e808b005c02340059122001460a40318cba0042002c0110cba018402782270c42021c008868511ba224402c88eb11da239c3698b49152a19bc35d80050b36167c2cc80310dca15dc0328251161500c60b582170ffa2a0c204899d101a09cc0fb82f30125001635d866f02d62a543c780050062202c4ce8863105e011403c809b0af61b946f681f6808b1e3c026804509f6160404dc4691a72157c270809b1cd100c63c78621027e17b4548862f0afa030408b80b6800b2a541508079018611b423487ef000a202c433803102c20fba061c78f0dca0bec2c040798ab20f9412b899e80c31e3c11388dd112203ec475807911c209242ac8599008a095c06189d30bca2b442bd857d1c560184236881310421f9c72380c48187224403c88e10b32089c46e862101f623ac4778b53140206b405f87010e0601fc0f888d880f3188407d88eb112211fc11388dd00221884043804f11221f2412983550f8229b446d82a504220d2c18d82a1141e22f41d28c9d18aa2bac1348b1a809f1e3c3108891096a17a402788ed01f623ac235857b037e16643e488e10f823cac1aa404f809e01c647380598caa0042027c4db112217a43c7822711ba1ab401189b10eea2c643b7816b04e213042bd86d900e1008e3348765002219747c0401191d20044473869d004603ec476804f0e9601e4345404f88b21e3c02d88e5004603ec476801111ce089c46e8059009e1e4c36d88e90d3a224406180d71362220c336877507ba135c24980e707520eac548834b05de0c6c46d8d9b17260c4418980df0b3e03bc01680c9135213ec25985d911c1039e249813f0c52189c4ce857b106e155a06bc0c308b2016c472802301f623b400888e7044e237402c804f0f2623a434e88910e0e1c2406b81450ffa200c42b813f028a1e3c4ce84731b7e1dcc19886290c4e3cfa06bc02301f623b400888e70e121c1c379845900b6239411388dd00b2013c3c9889107520eac1a582ef0636236c6cd8b930b3e03bc3d684fb166a2382061c45900b6239401180fb11da0044473822711ba23a434e889104e2) (ReplayFast.packedGroup 6 0x3645aa88e6822f036447380a500aa23645f7800b11e221244c781170d8e23a43ae89fb11de046447281590ace11f43ed834b0f6e28242f2834f0c9904663cc879b17161c442d985a0822f036447380a500aa23645f7800b11e221244c788ed18f231ec3a8874f0d92237c082871516aa23ba082c08f073623942af84e101a22ce435540d9814a2fbc00588f101b21b343618c7a81b3029400580d90cae31e206cc84900aa003432c8bef0cb60e8446c800b11e2263c164828f0f0a1e1c3ed87d709ae239450788ef0f36165c298840301a22d840a540a580aa0034424898f01b2041405288e70da61acc08b88de814b159c32c865b014a0e844778ae50a590426104808881b3015442481050ace263c0ac88d9001623c400682c91346236c06c88ef0f661ed457285e50696192c23e84d711da1dcc689826711ce0ee43bc8f9a81b31f6406c4105801623c4076ca8711c902963ec85d10f4901f63ec83770f55015605288ef00aa21245f7898f059201f40ac87d901da0cf414483c280fb002c47888e501a201f43d940ed91c2140c05288ef001a263c3ec85d50f560cdc06e40a591b2002c478805511da23843cd85b50b6e140c2a48a0d0f322e9459c870d101102762838b39133901564708bef11b20034424898f05920a3c02a829311ca01746e288ee80bb0a3c14988e5001623c43eb8bb500c217cc46d405591b2002c478898f00aa017447783370299017647080551b8a239202ac8e111b2002c4788849131e11f43ed8159069604e447787991b7a1e6c2cb849d0b6e03145cc8efb11b61edc5a382ff19661ed45098119049e2022006c84917de263c16486f3001a0a3c02e88ef00aa23945ab829280ab2fbc46c800b11e2263c424800d00ba23bc02a88e705920a3c01488df0d661bcc1cd87970f3239b453e85970b66238433683dd013a2e544758e6b0446292c6c6409d80d214c202ec28f14561f5c0b04029802e1b44751823b03d90036047805511ce1bcc46c898f07362fbc16488ed001623c4014800d11de3c2c02e88e5141e034457187b70b6616c41b4836b10a21e6404cc2231361017600b81590ad60d0c72a8c9f0262017461f8b2914ad0176364864d0c960b442798b290e810036014805517de23b44c7800d11d6017447281590ad61f64052873b0956041202ec00b174623c2022cb4d11d100360148bef00aa239c4c789a91802054c03d88e118062394022805d07a2003446d405d8016148a022c00b11e2391447486c900890036067838b02120034187841280530b244c78bef038a0154047800b11e2239c01488e511da237c02e86f3076631e460080ed142100a602e88df00aa1b4c5f7800b11da263c0ac87d9014a00a404c8c0318f100a62ea87d9020a00a4255802c81332fbc00588f100aa239c37981c5131e0e6c2a1856711c20fac2818e910cea03c43b78771043a125467b8b7a80bb002c02a8f0b0cba1cda02ac6f317de263c16488490016059438b8d590e3e1c8c476815300aa01a403d88df03163ee4472405597de236400588f1028a059438b8c7b11da1d3c38f88ef131e21246ac81530e42015437982c911c204f40c1805d11be062c47287970f32398c59c8597063601ac1de88db0c72050a02ec6c3002e15ac02e81871e1e00f404c80830139060e02a81650e2e1c7c00588f1028a23b43a7898f06962e6446d88ef11e21edc302806a827b23bc5f7800b131e21240a988ed11e20b2407a88df09fa060c0c5834b173223943db88db0bca343c22840f5802e2e8409e81871d9e109407a418391de2fbc005898f1092054c47682c911be13f40c588e50f32398c18d845107720e44141803c82cb051400588f10caa3cf20a6c8db06c6328a0a2c849029a23840fe818311d6053447088d905a6212402a8bef131e0b240c6873902ca002c478872911de1ce403480df0de60e6c0a28b5307b214c43408b2107f60d7c0d783f708250636217818311d60534470884900aa1bcc4c788ed0d72063455588e4831b05642b3818d0e6a1ccc27e8104831b002c47888ef048a30820c1c14d11c221243798bef131e1c5c6ac88ed00f6237c1d98165830623920a6c8d917de002c478884900aa1bcc0e2898f07360b240b287170e42356438f88ed01be054c477816711be005c3678549029a0d2c15483631bd6236c7cd804b018600f20b2c14d17de063446f86cf02c9063646c800b11e20b244c7884906960d8c46d818d11da0da415486f30736156c35c83b30f66377c4728d2d10ee214c28087711afa087c195418d8e72054c19a84ee82cb23645f7800b11e20d8c46d884900aa263c1648165002e0a3c39c808900ce054c19a804a82cb263c5f7884903d6005c00588f111d623b45d188e50ad60fc443b873c829b002c80a405580160152052c289047a3e7202ac14d02ca1bcc4c782c9109223b402a8153014a237c0c5871f18f20eca0c5c4e10d72188447787dd0eea099c76240a580aa21240b286f3131e2fbc03d88e1014a1c7c11f40a582ca05344768cf111e101560a688ed1092059447886f317de263c4ff8d5911de23ac63c824511d21b0c1d988df002e07ac052805500590596478814d17de263c164884911da23940ac81650ace060c6ac88eb06da0a2411e876b0771060e013907082cb263c472887711de1bcc470816511d6))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c7c58477007a0e0c09a4089884e23c203ac6bd0ba204240c88c3c805700ac01d81a2805700ac03a85d1155a18e4044818c8057174401587ad021200ee47888eb1bee23b2015cb4300a61744015831b02121e847cc83b1091612ac2988cb91da220547a9864f089200ec25a8f5b069604ec06d82d911b9036e1428117027500ae06d802b095e14c465c8ed1075d036e0168231062e0b341198cb91ece036c09b4053801617440c38567027a014c3ea84f90ca6055451587a480a7014c47840cd8d7a00c4422900c80a7061c09e812b00a6023c00485d10c422374476848d1b120ba40188069187a0c6c7cc83a711b63bec2c680cd060104ae32a847480a7061c2b385d100a601360a2804c80a704f40c385670ba20ba4018852900d23e6407a83f50f5a08c41d0812b000e00ec3308b2100a61ee20cacc790d3504f609e825b030d04f609e865711e204f40c385670ba206540af8bcd0bca28240e0ccef1e0106562b385d105ca19941d082e8827b061c2b385d105fa23c40c385670ba204f42948ced1e02179475b41878ba2061c2b281950faa06b627c8d3d0ca603fc68b41a19f3203d46a487ac832b23c40d68195030e15942e881a1036714b4013ccb9004e040c19c8ed10711009e61e838b004e0e220d6c195030e15942e8820f1972104c78983490bca0e4401e81ad179a23c20d6c1090c8506560c38565032a068e2e88529041e32e40b241878ba2061c3ea8e4302be23c43db85e51412019a0d0c15f1411061e358818683332d0c2084195827a23c20c3c1870cae17440ca810911e22f342f28f1301133c0465c8088832b061c2e887a9187a06444788bcd0bca3c4c0618f008323044c0678ced031f3f4c789418d9e2605947e941098ba23e6408489d71aa2338c209418b99723c4a0c3c48d11e231e43da41398bb2013409c852c83070a8417b86e708da11ac4cf414ba01242041a98d66822f045c5048930822f0e9408b83a68277282445d41178276045a026c04d0a5901d645480d3028a250c49888bb123a01d40a541679a721b920b2c41318963c4a003c1ff15d208cc003416182c21f8c3d4416194561eb20a6c14520990136027804d0a51052e2858985130225cc82686f50f22391c05a83e10d761e7a0a2c145125637dc49641458bf6282452090af1bee24620a0d029173904de1f18136827b17ec75b413985ea013a099c19d0f6e24c2098c1590ace173a094c36f02b2175c2b38d1f0b9e0a344c48fc8823b184430a85d68233047c74b411782823892084c1091972104c78984a11fa5042629685310c72128478041058de6386207bc7a51f221e9a07ac73b005a2cd429681030f5903661e787ad187a1c94067811309a22e6408e40c3879e30f465a80f7011333b42984083879e1ebc3f18a1500cf1e943d4823d1e020e4c78940598dca1b843ac846e80ab078c0f286d10035012e3318665081500e6331840b062d007e3a8885c801b2e945c5885d0f650026424808f11b2263c1cd800b11e2007c477800911be00e447280d1001a23b456f81810f6e16cc1b4836b141632f2006cbef00961b1c4c7828f0072034400488df11ca157c02a831b001a0b243c384d700b22d841dc4059807223940058baa80a7179478040398592263c5f7884900aa0c6c33f805311c2056446c800b0096016446d800911be019c5948f6507720a0c478855305ce030c01e8567007239540f081d90d2e103c68184d3170e3c02033c8f106962e643db85e50bf60d3c3da8f01069231e2029c98f0012237c46c805917de002c00f88ef009601540e2839b11da23c4045855b1afa132c08c81668013016446d8bef003e23bc025805506360034424898f0592005c364805d11da036447281590ad60d0c0338ba10112395404688e7077a04c418a870516e607a40d7812901060024230864107ea014c78940d9931e2fbc424800d0096017400588f1014b0fa408c87b28113005c2b58c9f1ca9019e0ac856b01e90176099808880b3236400588f106c6016402a831b059221244c78bef051e0a4c0058ca311e1016646c800b11e20d8c02581190f69007e02a831b17de236400588f1001a21244c7839b00b2239402e88ed149623c44728793003e21545d28b8b1af2200200fc32d003e0cba02ecbef11b2263c424800d00aa0c6c164805c80b31f647ce87ab05121752025c8d9001623c40258c7b13320294474404b91d2015418d800d10922fbc4c782c9051e016434c86a70d3a237c473801703d6019c025878702a613d4016405991b2002c47888e900b22294052c0d90d19016667c86db17de236400588f100aa0c6c1648849131e0a3c14988e50eca00341cd805911c2156402e88ef1b4a16b453e863f1d9a2e2c388880715060c9428f405997de236400588f100aa0c6c1648849131e0a3c14988e5011e0e6c50789fb11de369431f8b8b00b2029206cc2a70f6902963cb8ebd0b66088c648405991ca023c3ca80d104c1015646c800b11e2263c02a80a501b2239c08b88e500b223a463d875f0eba27ec4778da50f321e6c5c587111f69016608b80a500aa2fbc46c800b11e221244c7810911be016447687510e9e041202cc0d911ce2fbc4c7800d00b223bc54e8cac8213002c00b85690212046632e8c78822f2fbc005898f001a029408b8f3711da015463c871511de) (ReplayFast.packedGroup 6 0x840178007019e23b428185070b2a16344ce882f106e1954814915b15fa42bc86c86a30f223b740fd80af151e05bc0fb402f804200bc031892b125a37dc028406385da00bc21780d3014201d4017802100a319541bb82a313a2456c2f2834b00a2018c7cc84f307fe12cc1da80e902f603ba050c021014217ec32a89d0814325f401082a3005e0ddc32a902922b60d2c0288063020e3e6203ac5050bf62b6468685070b2a1edc2c680b8808b0ea475783a6804323c446e88e701a601d447680a1005e10bc310865d1c22140c2a486ad0a0e1ed42c68359006a201c41e887b019a00842718d410f220114078c16f034901d603a80a08173204405c842081a7001c47040cfa006278a058c7b70f221814301829f054219b457e83e50eb6267a050c0070c4200bc7c088f111ba23b421788e70d5a31e447085490a061dc43b78e1104d6360405a8840805f23c401788dc8083156c2818cd91596317c7238040811b140c156402f805e195c04688ed005e034c1ad835d000e02c4050800711be41ec47383eb0a06033a06dc3cb0079033e50580f1100e033608681248143001c49989490d3e0282058d07b0e921d3c40380a10cba25ac49d83eb14f6140c078810c814319744a5408d8f6a00bc03ac8ed0e9233a2031c3770f5900be8038655005d01464ff87a10119011e1ef846d198500be0038050804725346fb894e800f002c03a8007005e23944788047004617ac32b81008047001c02388e911e2028445288eb1dc6237c7d48022808f1954017c00b000e06ac01788f080631edc1a5886a805f00bc0038047085e108c5048b9d11ca1a9405886bd00c61f8c01881b30e321eb47cc833b07fa13d40b180db0a6102c617680b0817300041e68bf4816309543d888eb22a61d64285810b000211b45fa402f805e011a018c569006214b47cc806902c1008e05083cf01623e6419d83fd006214c465c8ed1004502c61e78161011b033c189402f800e023401780b881430f3c35e87e30e3202843d6402f879e28443d9834b005e22940588c7a81730f3c00387b70f660d2c01784a5188e02c638c886b0143014c7cc402f8cba00ba046c3cf0bca3c4c067816106723e641fe843c808f011c03ac0070355018e1e78b35067228241a58868808f23c402383cf166a0ce42cb8a0906962e743d8850b1b3a15f2026c925148a23f2023c04d000e011c38c87ad1f320cec029842300c625a44a1854d0cba25ea031c05314120d2c332866300c614b4298857319da129c81b865d040e0c34215906309aa11e2031c665074215cc07e8cb91cfe346c294813519da129c81b865d040e445a029c2f50096104a023c8f1000e014c2118a090696011c29685310ae633b4352867d0f5a3e641fc84a7015219840319161058e06ec34a8172808f014c5048b9d0f62011c0298a09069632e4352831306763b4468d8f5b218602a2029c007009a014c51581611f3201d429685310ae633b40b28f97094e3c04091830b081638542f28847011a198405082910dae1e1a050c2e11d8502360468c0917a2020e36380b880eb001c03a808319da3c042f28047808e0402041c0750a5202840588083008e42cc1a582c50326040438d8cfd0f62077c346408381a2020a05cc1af0d2d020e24687b680eb15cc65c81650a51014e06781650a6229dc294404d91e201340298075079d014e02680070fc62ab425f87a5165e26a40818e590a61013600387e311e203dc02683cf166a30fc50482310fd1013600387e3076214c435e804d11e2014c5ce80472051014e00387e3076214c435e804d0a5202c405088f100ce020c2f2834b05823ada026c8f1009a0f3c061804d0bb22cd400385730fc63e6407b823100a63964297405399720c5a026c0070ae61f8c29685290f4a06644d48103097d001e029844d000e096c02640899486236a026c007011201343948e18815717ec87240a991be23a404fc50b1cc902263ea85d10aca06b2026c007009a0f74676808911e2001c72185fb0f6e43a485d86b3020a19b2044ce430ba2104c68b8e1901f21cc41a0404d800e174429885d11a2e2c7c70c402b91ba0b64450402785c202e2003c0530056001c2e885650a520fd410788f1004e0e84332802b0ba215940298007009a23c2013c02700eb051432e8074804f083c65c85d103463c4c32e85e50a6d001e2e885650a520fd41fe820f03863e643d68027019a01a41d08047034203d40448007047608dc276838f1e02192c05980ab0152118c65486d4804f14a41fe802719720682015c02b0cae027c01586552102052c8ad409f8056174404f81098ace0bf204fc053005619542e8809f02561c7c65a83391f320cec201836d022e14c204fc4890ba2042465a87ad031a033c4ff402b8056159c2e882e90a5201a41ee8ced013e013c0a68c3d165e396204fc5d10056159c174809f008e04ac172877682570504840409f8ba200ac2b3852900a633b417481c108260e441c7803d070202247cc83f9074206dc04f40898f5a0a2c16640758bf614da015c8f100ea00ac04480c38bf61032044c5d10112030c59789a90f4a39642988fd30315030e08180f90a6233b420940898ba212fc0448ced0186063a044c04f1e0218e42964075805601d432e8088822f1af42e886470c8a18e406dc7ad06763e6465c85251a36)) (q (ReplayFast.packedGroup 6 0x32a006c00d00460024010800d1df601bc0108a1100660d8c0ba803a8067008482b803a801b23b400680330042315c5f64033801a236401088e5019a35e45d28b8b102221e406788ea801b003446c40319a4601b2006c02100662394006804f0cba35e406988e0801b0bb46918aff001a2e945c5874911c227e41a585eb0cca001c19b808f073600c443489a901be054c41580cb197a0f140c0810a80db17ac4fc82b910b2046c764400d8ab217ac006403f80422392019c021006600fc81d400d8b322e2c036800c80ff14142cc8d9e807f0084017803f00423d2201fc03f11b20234470403f8042013c03f8905116e00fc4b2404f879e013a03fc021000e0bb41cd8d230f6e0ae4507807f1116228c33d885880ff23f46c988ae806f03c45404033806e00cc010800900fe3bec03785f10a2e236203fc6db0066008417688e100fe00e601c804e81273d5478980d5007901fe2a588e50b3217ac2c5807f009a1ecc411801e80df23f405789108073001c19b83d1072e26a401682030512080401c404f800e0cdc3d68c3d02260d243768b991b1500ce019804f004700845eb802302ea292c82b404f806600840048efb007605d40579056807719748354033804200cc0174037804200ba019c007066e00cc1e780d9028630f2019ca090696001c19b886b0cca21a43758c3c80470b2c48840218042024c01d90408043001c43b800700de00cc01180930a86001c3ec85d10042013c071815905be0f4c32984cd0c0e112401b81dc81c700841b98b9d0e8a23aa03ed1671179013e0498023009e40a45ce8020809f17442a1804f000d008e011800700df1c54019d0510125008e0498543000e1f64037907b0576056401183770066435432640238a92008a019c007066e05643ec837700fa1bc4216873b09da2e64019406f800e1f642e88021146a01ba049c00710ee024a069c8e911b231ec0fd89f315b2047c07b40b58e8a2aec54a900f17722afc4ee879102d2093410b82f70895024e05888f1007623b44738f2d012502c6601800680f32afc80785e500f1024e35688eb18f23e0455d87911772277405a860b02d20bdc10b80928103142c04040af95de14d460c408191c217ec156406f8bf62f5a027cfcb086a14b201dc021000e1c5401d404190ee001a010c0070fb2174451a871500c221dc652823d18ca27d4027834c800f002c01080071316010447840498b3201fa020c049000e008405880410db61d94472806f1242222403f406f8db61d947d0806f11c101fe2f585050b163bf403f85190af60ae42ff83c90c3101be2cc85eb0a0a162c0378efc8083012432b8081015e249c05880491262008449280070cba24a434e885b12420a943b280d3033a0102069c021026502be4788049010202447e28a1101d902460258091072e014a048c3cb1f320c4c18b8383040600f4016834907a2044a040c8f100921b6c05887650042001c05780d302be020446e808704fe3bec7568a1301221e4446c8f830561034e024848d0f6e1794331866501d20f441cb802d1f32080c01c40af8cba0122048c901122a0b3c14c8aef0bee02ba040c9470fe223e203fc5ab04d901be2cc85eb0e8e176c036c823009b14140264049809223aa033c8dd10862392024c8f10092008432a80d100cd012602488f0809b146c0718d1c809303d4026804912562bc44944049809a03d480e802101ea013400380b10eca1f7c5e8806f00fe25d46d08559054a2b5c281806d10e62fe47568791056e01243188147163501fe15287b30eb22bc475682b90ab238ac43a850300fd01be6188962809b01bc152804d124e24ac0108925000e248407a80b10eca1edc3d9875900830ae42ac85030c163184666879117f2267442c82a1053e010458d82bd056e0244318406f809a03d447a8007011a2482026c8e701ea013406980f901ea1a14058876500de1ecc15c8ead0a0e225a037c55901621edc3d982b91d5a0d2c3ac8801103e01bc152808f18c22a04024808080df3184666806f081e0b040f382ea81f302c43b28007209e156471587b30572291475687590ac2318403fc79117f2012403f8b1b14f6051c15b8630809b03d43d9802101ea01344b187590eb600840038a0f02da0a940108007128e02c43c885950f6e2b2c666834b00de012420782c11636079c6f840f79f060aaa07ac5f101d902c601088f111ca2a1c47880b118f503be64c8afe8163197405840ed80422392067ca951b2a403a066c8eb16fe239203fc5f10dfe01fc54140b1804223c4017cc7901d900864788021005e390c06187d506ee3a82055c6f3145619b406f8d62805f23c401087d5005e1ca405886551c8602aa058c3770f4902263a985fb0f22391c3dd836506ce060a028c8a5173900be46e802f00a2236c4528afc80cf2bc447440518042014446e80671c860222033c8dd0faa390c1bb806717e6034c46d835311ce23ac05885490de61bf43db87ab0c0a0c6c6bf83a707460e92058c8e711d6236c45e85030d6a02c2033c1b50d8e0ddc3ea87a500ce13e43be86970cbe04ba05cc2c9010a2fca057cb8d1ce90286385883480eb3d0447340678faa0ddc3d487a5145603fc062864f0722113a031c0d507223c4a028c8f1004200bc5e685e50bf60ddc3ea8066805f390c010c8f10042195c46e802f028a) (ReplayFast.packedGroup 6 0x3cc47788bd11ba37ec34285a70bb61d8c3fe8a83107a005446f80411b4e2e7200ac7f9054a1a14217850b141217ec1ad839d076e06a450685550029018602088de809f23b4473800d117a1ad4000839b11e2239c47788bd009e073c472903b1cda0dbc02387970f322d4c2d9831b1b1a0c4c602804b11d5013e00088bd11da239c4778685000e145431080470f2e1e642cb8049009e017202fc7db05be05642b38433018a053c01e405d81e619bc36c8c24809f000446f80f3073623bc2d3804d808228245ce8c050eb2305c6c640498d8a15943088ea50032082485e8a32808f000447780438cba29c2020c5530a1628245ce860b082a095444b403f89f21b143c1401f933a007c50e8d12800f001c470403380023c2a003c00b0002001c78588f1000223bc473800711da1c1436984dd016a32b2014c02900b9001e47080070002002c47788e511e22b7400088ef001609744784029851e0b8c014400791c2002c00388e711e200cc47440398fb60a3c16e803700aa06c43c09046806700044778f2d0a9231cc69b860b0b421c442238ebc800f002c00388e08063182c25c40078cba001a010c2e10061001e4788549000e3cb4010403184820392010c00111de23ac47385070042351430588df0b2e184446e8dfb0501001e00580068043000447388ef14e229ea00dc3350041001e34280070cba000415d88ef11ce23ac47088a11e5a006c46c8a7100ee16bc0cf839b0f322a0429f8299053a0a6c6c68a7b043212f43724007800e197400dc00111de237447388eb11e223846fd85950a0e0a02006c2dd0109001e32e839b001a006c003828f0d8e29aa006c39b0482001e00088ef11ce23ac4708f2d14e2000447788a1117a067c2d7879903121ad44328a831b1a21bc3364001800201040064001800e00fc000803101620032018c0330062002c4784031810200c445e88e7001a390c4758039001a001c0ac804311b2238416f855b045e184446f40438d6a001c0ac88d911c2236c16f8505152e08bc3c886110542237c1f586b70a32011c2d28e04807300c445e88eb1142003472188e7001a1ad400387d9180a238446d85050f22391c15080ab00be165c3d2400d8002001c4fd8039112223c4470800d11b20344046403b8bea1d643d94039801623c44728a0f0002001c02682ed066e06f40008765007201244a64039800e0e6c47085eb0f661d6415c89f90b32141412483871a3a15ec2c58613008611b44cf400d800e00043eb803b009e0cdc1b7884f001a00e416f8dd316c60b1c05183bf02ee0a34106404f809e00ec152800b11ca23c45078031000e0e6c2f381cf122e142c5ce87b70eb61d6408c88588077001c00089fb01f600ec3d188f10062437c026ca0f0062001c1cd81cf009a243a01dc00101f600c4048903a8063001c00080310d9a0a3c01d4031800201b4030850b000e00c438980dc806300c4478406d8062000447880070fae3732030c031112223c2018c00100c2390c01840618002001c1cd8a0f009e00c417689fb11c22394026c5fb0b3228242c582b9009a0e1c411809c806300c40bc804f80660002018c007000201840188241015200ca018c00100c2013c00382dd051e1f5c019850b006225ac4b0894b0b322b0c49d86d1145e27d47d18a4e80c3001c16e828f0d8e01ba018c001006601b400080610d0a00c2037c0070fae01bc4fa872f0f1a1e92037c0070fae286a019c0070fae00ca036c00101621c640308007051e1f5c3c487c31e223ddc33281bd045a0cf41054061800e0b7419b836f149d013e003803f93f60002018c7af114a00c42858aff0112244201dc0070fae1ca43c24039800e0cdc039403782a20de41e0403380c21cc4515807114b100865cc83be8003002c4788001004200cc32a911a8067195c000c00111d900c657f89628047181c2c7400d800e0dbc6c54001807e00040068021000e008c0e7849b14220d2c7444023807e0004011800d11b6126c00382df005f3ebc7c681b90cbe4582000c023001a0084003803f000200c44c5808f054a0e6c67d8b891af223842f88ad9021e02b2000c021001a008c01f802f011e0a940038d7914220d2c01881cf19f62e240278097085e15a403d8001079e04e44fa8c3c80032bfc2f587491d92042c0008b1a806300fc00688db005f0a94003839b05da00c4048402391ce00840068007004600bc0e788db06de362c0f78c7913ba23aa017c0210046001c00688e5006600dc8ad8d7911b600bc6584037800e0b7419b836f109e2d8c6c5882716523b0c10640339c0235e446d8cfb17122674017c83711d6033406740238042008c0068007005e073c47288db066e0dbc4278b670cba00cc03f80ee8067198c205402f8042003401188e51af200bc32e81c5054a00cc2fb88db19f6202c41d88e118f623a401b8ff6806719748b6402f800e0cdc01c807f11c1008e010802f12da00bc0068021000e01b40e78913109e32e4011402f804200bc01f8033001a0a940108007073628446bc806d039e230432e88e90d4200ec56c406d807e28441a5800d009e31ec543404f9d12001a01dc5f710b100ce0068007109e32e4011800d000e0dbc6c581ef006640a45a480e080670084003884f0cc2197c066840a8047001c427836f066e2d9c5c98b350cba30f4298809707ea))) (q (q (ReplayFast.packedGroup 6 0x7c78580210076003c3b288f100331a7442d8da511ca114c0688a0f16761b7c0128ddb04f621fc729400f8016000400f8f0b00420064007803b11e21d940e288dd0d3a3ad46d28453006a376c1ae90db0fda011201ac69d10b63ad436f8035065221342f1879a801f23c401d803f0032008434e845310b63ad46d28241051e1f6c3b2862111be10642a98b2b04f6064c40386df088221ec06f800f09ce2e5421f904707c213dc278802d00862364274812c80870b743038c810775010604f88de807f0084538801f0c42001c28a803b0d3a1e5c33786d90f32088c40c805111e100ee00f88e88033000401d8021003e3e1c0038f0b11d2006446d88f110b618fc45e8c35007e23742ca85a101be0ca486d879b0696165c2d4804b00a6351c016403f91b6216c3b288bd0c421f6c01f801d11be355420c855311b209ec0948265114100fe46d803f1412142c3c8804111b20c8459c829d0536354a020c34b0fb60e6c152811d10b222842aa867a807f1f6c1a780631c7a1d841c7863d0079006600082ed0042007c47488bd1f0e23c461a8da51e1600ec36d8621000e145400c88dd21f643e406183531d3a16e200cc8bd1836236442d863f0eca188401f888107ba006400e88df0832154c5d8827b069e099402f88a080331f6c45e8c1b11b2159402188a1003215540ea840f170e35941a785e51c7900fe60d88d910b618fc61a87650c4205fc01f88df0832154c595827b0392110201fc7db0c7e36940208791008622842aa8e8b007e168433583250f31010e3ed8a511e860472020c50b0a1a143c1a787eb1c7a32c450a403f8f1e0a843058d53102226745c388791c0e1faa01dc02114e2007c47888e911d622f479e8ff70f6603840cd81971ef2221c3cc89db0f6a0bc4225402994a2184408e8f650c0e1c7414690868043000447740158d8a13e402480151eca08dc3c5401f8016000a00ac7db0d8a012427c8c931ec9000e0008685000e145447788e711e2000c46c8015038a00843b2801f073619740ca401f803e2b8c382879901e61ab40208058803f2b8c382879901e62e9435685a700521ff401f85db003d00a63828098804300540e2800311b223c4473800711da00ec010848d00521acc46f804700ce000436388ef0a2a18841a784f90aca0dec3cb800111ba23bc86d8dfb153629142dc88db0bca122c0748f010106199405940298002237446c88e711de436c6fd80430f2e147436c84090cdd008600081c511b2239c47780210d66011c3cb800111da237c01488a1073623bc342824111ca2f1c2d885b30f322e2c02686db01a22cf454382b9098a225a026c8e7000e1454475804d1b4e217c54182230432059c339404d9346015c370402180020e6c46c88e711de1a1402387970f3203cc01088e5008316c41d6803e8043000447787990f2e0084473403b91da000c3588001002a071400188d911e2239c477803b00821acc46f8797000209040df404180020e6c47786850f2e169c2d48799007e088c7358cac807f1ff46c6883905320d8c76c8b8d0a3a069a01dc001002a0a3c1cd86c70006236447888e711de1bcc387878709ae3cdc47281bf0bd61e6c577862f01d63e1200ac0010006236447888e711de001c28a88bd0d6a00ec3828ae3002a1e64079803f1bf62c6452286231ff500fe00088ef15c622f4382879901e623c400a86b500b218842d881cf075a363201dc00111ce22f435a800311b223c447780070a2a00ec01f88dd148a010c3cb879907d2017201fc0010076239c45e86b511de0e6c02387970f3203cc01f81cf11ca16c46c68c05195900fe00088ef11ce1e6435a87970043001c28a80208077000c47886a5000223b447388bd0d6a23c44778685000e0e6c01d87970f32165c0df85a70b52012402688de807700041cd88e70006236447888ef000e1bec387803b0f3600fc0e788e51f0a17ac5c58b3b01d60ae42af84c2807f23b437986850fb600fc030403b800223b43428597037e01240304003800223c447388ef00061c1457185970f3203cc020804f0075019600088ef0e0a1e643568e0111b633ec03283951af20b0c3db4065800223bc02cc70500b9013e00086ad11de343c2d388db1c0223746fd858d0bb61ff400f4041800223bc47388f1000622f400a8ae30b2e00ee03c8cac8043188402e401595c61c143cc80f31a46343c5b285a7002a3634541858d0bb6201a00ac6ad044609bc33a877503a610ec6754003800223c447388ef11da013c46e80030d6a1acc45e88df0cba06d47be88eb14e2005401088e51bf61bbc6a28a9d1cda236c079831b150600ec0f782cc80771b847568da680430004477865d14e223ac0da8f7d11ba001c28a86210f320c6c19390f91a8a0b3440c81ef091e1b9200ac00111de197405f80211142142c2fd855514120d2c56485ba8007000402788dd11e2239c4778dfb002a071432e88eb14e235147358a9d0db203cc541840910e2000c0b581690f2201642bc86e4802b013c46e88f111ce1a1400a81cf11ca0104023865d000222f447788eb007605fc0c4403b800223bc6fd8e6d0f2e16cc54187fd1d5a23ac336803b00ca369c1ad86e2808300044728ead11de06fc2f58aff13f23aa43cd82b9112e0e7c64440158002013c47888e711de001c28a8621008e1e5c3cc805d0002) (ReplayFast.packedGroup 5 0x64310800f00120a943b2808f003623745f982d70052005c46f84190d4e154c13d80310c0628940094029801e006c46e82d717e6023c47888e90032188400482a50eca001c47380750052237c20c855304f600c4301863f002500a62b380510da2049c2e9803a8037023c478802111d20064310800f00120a943b28035117a1aa401480411e5a23842a4817d18e634dc00d860b11b60dfc4ce88230086179452888df08320f9c81f84410ffa2c6c08a81cb06460a848948300808723c447480190f660e640258f3c8083003c3ed808f00120a940ae88df008200c2014c0190fb623c40038029008317942fd834f07a500a6473800711d2003c00c808f11e2008400482a50062237c30880290b2e4532014c7db005100fe1b787f2806b1f6c147800f00120ad42a281590c0e1d3427886cd000e159c3298c3f208d0066474876511e2006447388e50cae010a00cc019004100c613d80c6801f002c0078655006200d40208031007e003c334842f02ba23c401088e911ba23842d185fb0b5e28247488d0d06b60d7402440178d9613e42b58051002e0b841f88d09005a05540b8404191e20104018803f001e0084474809f11be011c01f800f016e1f6c176804f1cc61bcc385404f82ba1f6c1cd804f0e2e1c2a023c6cb008e057421787db11c2398c37980a1173901064788031007e008447488db008223842d185af141231cc131879a808323a4007815d00810126639841d024100d605488f08063003c32a88f10062012401f800f11c200844748f2d0a9234dc305801b11ba289425c8213064e039c3cc87031b6a23ac01a848c803723a4176839b0cae23ac00d84811179014627c8148809f231c240894c80371b3400d838d0e720322018c03111e101363ed86cd051e00dc0234031809200fc026802120f618843b288e111d2236c79688df1a6e0dfc2d7841918e6182c57b86a71002267440880310852209443f8323022a139c3cc843f04360f7c2a38304809b012401f804d004243e447088e911ba236c79683530a92436c3cc837f1b6a00c2026c04d0041012e3ed86cb09f21c5c02380c102a20e44146804a809b1f6c00786cb09f2238447488db1e5a152469b860b06fe12e4109827901ce23ac02381510722193a025c0e70c9d0126478803f001e057432b88e911be3cf4771401b851e1f6c04d873902ae031400d40478e2e0a1a022c655001d00fe0078655007d010e8a988ea807f003c47888e5150e195c79e403b89f21b4400b815b024e2f9c33c403580c6012c09f80da804b0a3c16e86070bae015416283bb006e2d7c7b940018002029a00fc001068d003e473800b0002)) (q (ReplayFast.packedGroup 4 0x5403e856702b2001400482c90026007468f84350175004e473807d000a00241648013000a00541648009003e000469a86af0b52169c01184b5182e282200fc34f00460e3c27684fe8037001400d8655000d006e00286550a2a001470088db000223b44738d0f00ca2b8a00bc56702b2044412c400d800223b45058015000a005c46d800d00d6238400cc34f0211005e16f8159144e08ac12c8f8d1f3606e41b0813722c1005611388e5000223c40528004801f0114002c02111d2001402d800f11e20914475805b0002195c019400f800223b2006c60518710016113800111e223a447680d115b100060078005001202e400040058002003c004800d117a459c00780090002001400687db059219540ac8007086600542b38131003a02f40a78069007a00b4278828d1a32194c61f8292800b003c04388e5000a003c0008009001a01f416481cf002700bc46d4001801600640078009059223c4474801300fa00ac14787db002e013406b86cd11d600fc4f2834b07820eec0008157003e18ec0c24017801e0b2400c801300561f6c004807d051e00dc45088f1004223a400388e700ea114c31f885b002e17942fd8605069e168471e80df21da2e5409f82870072075c01240178aaa188400787650482237c20c827b012a2cfa009c8f111d2) (q (ReplayFast.packedGroup 2 0x165400785e50bf6204400388e710f20d3c7f280cf11b623ac7c780928007002c00686550005003e32a800d802223c40108001006623b44748245183d0016113802111e2003c0048001073623b400d807d000a001c470808b001a398c6de8d0f0995001603e800111da002400a8005002e236c6878018800b) (ReplayFast.packedGroup 1 0x3400080050042002c46e88ed11e2000c1648009010e2fcc015802711be154c50582290b1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312359 : (runProg 6 (evenMask 217) (s2312359,get4 s2312359 0) p2312359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h43 h58 h59 h60 h61 h64 h90 h107 h113 h119 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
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
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2312359 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,Z1733,Z2398⟩,⟨⟨(R Z495 u3 3),Z3746,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1193,Z1890,Z2586⟩,⟨⟨(R u70 Z674 70),Z4071,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1451 u61 61) u157 157),(R Z2063 u72 72),Z2761⟩,⟨⟨Z858,Z4161,Z858,Z858⟩,Z1571,(R (R Z2301 u61 61) u173 173),Z2903⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3441,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1073 6),(R Z1769 u3 3),Z2435⟩,⟨⟨Z557,(R (R Z4016 u26 26) u90 90),Z557,Z557⟩,(R u57 Z1235 57),(R u70 Z1938 70),Z2651⟩,⟨⟨(R Z709 u143 143),Z4091,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1485,Z2154,Z2785⟩,⟨Z913,Z1595,Z2334,Z3199⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3519,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1110,(R Z1823 u164 164),Z2475⟩,⟨⟨Z590,Z4034,Z590,Z590⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1974 7),Z2676⟩,⟨⟨Z751,Z4111,Z751,Z751⟩,(R Z1528 u90 90),(R (R (R u43 Z2195 43) u59 59) u171 171),Z2805⟩,⟨(R Z948 u67 67),Z1638,Z2358,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3633,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u71 Z1150 71),Z1849,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨(R u6 Z635 6),(R (R Z4052 u26 26) u90 90),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1409,Z2028,(R (R (R Z2722 u49 49) u61 61) u181 181)⟩,⟨⟨(R Z790 u72 72),Z4141,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1546,(R u60 Z2242 60),Z2829⟩,⟨Z996,Z1696,Z2380,(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,(R Z1743 u66 66),Z2410⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3757,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1200,(R Z1901 u69 69),Z2613⟩,⟨⟨Z682,Z4076,Z682,Z682⟩,Z1456,(R u57 Z2074 57),Z2766⟩,⟨Z878,Z1576,Z2311,(R Z2909 u119 119)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3470,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1079 u150 150),(R (R Z1794 u67 67) u107 107),Z2450⟩,⟨⟨Z564,Z4020,Z564,Z564⟩,Z1328,(R u70 Z1946 70),(R u60 Z2656 60)⟩,⟨⟨(R u71 Z723 71),Z4096,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1497,(R (R Z2164 u105 105) u122 122),Z2790⟩,⟨(R Z924 u3 3),(R (R Z1612 u64 64) u160 160),Z2339,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3545,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1120 7),Z1832,Z2482⟩,⟨⟨Z609,Z4039,Z609,Z609⟩,Z1375,(R u71 Z1988 71),Z2683⟩,⟨⟨(R Z760 u8 8),Z4116,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1533 u90 90),(R u60 (R u43 Z2226 43) 60),Z2811⟩,⟨Z954,(R u1 Z1647 1),Z2362,Z3292⟩⟩,⟨⟨⟨Z460,Z3642,Z460,Z460⟩,Z1168,Z1860,Z2541⟩,⟨⟨(R u6 Z644 6),(R (R Z4057 u26 26) u90 90),(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1425 u90 90) u124 124),Z2038,(R u113 Z2732 113)⟩,⟨⟨(R u1 Z798 1),Z4146,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1552,Z2264,Z2863⟩,⟨Z1001,Z1705,Z2384,Z3318⟩⟩⟩,⟨⟨⟨⟨Z161,Z3390,Z161,Z161⟩,(R Z1056 u69 69),(R u43 Z1748 43),Z2418⟩,⟨⟨Z528,Z3820,Z528,Z528⟩,(R Z1210 u72 72),(R u6 Z1915 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z4082,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2081 57),Z2771⟩,⟨(R (R Z896 u66 66) u90 90),Z1582,(R Z2326 u125 125),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3491,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1093 70),Z1800,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z569,Z4025,Z569,Z569⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1951 70),Z2660⟩,⟨⟨(R u71 Z730 71),Z4101,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1506 u26 26),(R (R Z2168 u105 105) u122 122),Z2794⟩,⟨Z929,Z1622,Z2343,Z3231⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3598,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1127 7),Z1838,Z2486⟩,⟨⟨Z618,Z4043,Z618,Z618⟩,(R u60 Z1384 60),(R u71 Z1999 71),Z2692⟩,⟨⟨Z775,Z4121,Z775,Z775⟩,Z1537,(R u43 Z2230 43),Z2815⟩,⟨(R Z976 u148 148),(R u65 Z1670 65),Z2367,Z3299⟩⟩,⟨⟨⟨(R u43 Z478 43),Z3661,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1178,(R Z1875 u5 5),(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),(R (R Z4062 u26 26) u90 90),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1430,Z2045,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4151,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1562,(R (R Z2273 u107 107) u124 124),(R (R Z2881 u64 64) u184 184)⟩,⟨Z1013,(R Z1716 u2 2),(R u43 Z2388 43),Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3417,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1065 6),(R u43 Z1754 43),(R Z2430 u107 107)⟩,⟨⟨(R Z550 u140 140),Z3825,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 Z1229 57),(R u6 Z1923 6),Z2647⟩,⟨⟨(R u7 Z701 7),Z4086,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2138 u58 58) u170 170),Z2781⟩,⟨Z903,Z1586,Z2330,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3500,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1100 70),Z1810,Z2467⟩,⟨⟨Z577,Z4030,Z577,Z577⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1967 7),(R u60 Z2664 60)⟩,⟨⟨Z742,Z4106,Z742,Z742⟩,Z1516,(R u43 Z2188 43),Z2801⟩,⟨Z939,Z1634,Z2351,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z421,Z3610,Z421,Z421⟩,(R u71 Z1139 71),Z1842,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨(R Z627 u69 69),(R (R Z4048 u26 26) u90 90),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u60 Z1394 60),Z2016,(R Z2698 u124 124)⟩,⟨⟨Z784,Z4134,Z784,Z784⟩,Z1541,(R u60 Z2235 60),Z2820⟩,⟨Z983,(R u113 (R u65 Z1682 65) 113),Z2372,Z3306⟩⟩,⟨⟨⟨Z486,Z3670,Z486,Z486⟩,(R Z1187 u8 8),Z1883,(R u113 Z2570 113)⟩,⟨⟨(R u70 Z667 70),Z4066,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1440,Z2054,Z2757⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4156,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1566,Z2281,Z2897⟩,⟨(R Z1027 u5 5),Z1724,(R u43 Z2393 43),Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3378,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1039,Z1736,(R u43 Z2399 43)⟩,⟨⟨Z501,Z3749,Z501,Z501⟩,Z1194,Z1892,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z676 70),Z4072,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1452 u61 61) u157 157),(R u57 (R u43 Z2067 43) 57),Z2762⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z4163,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,Z1572,(R (R Z2302 u61 61) u173 173),(R Z2906 u119 119)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3443,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1074 6),Z1773,Z2437⟩,⟨⟨Z559,Z4017,Z559,Z559⟩,(R Z1237 u26 26),(R u70 Z1940 70),(R u60 Z2652 60)⟩,⟨⟨(R u71 Z714 71),Z4093,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,Z2156,Z2786⟩,⟨Z916,Z1601,Z2335,Z3200⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3522,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1113 7),(R Z1824 u164 164),Z2476⟩,⟨⟨Z596,Z4035,Z596,Z596⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1976 7),Z2677⟩,⟨⟨Z752,Z4112,Z752,Z752⟩,(R Z1529 u90 90),Z2223,Z2807⟩,⟨(R Z950 u67 67),Z1639,Z2359,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z448,Z3635,Z448,Z448⟩,(R u71 Z1153 71),Z1850,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R u6 Z638 6),(R (R Z4054 u26 26) u90 90),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1418,(R Z2033 u8 8),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R Z791 u72 72),Z4142,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1547,(R u60 Z2243 60),Z2830⟩,⟨Z998,Z1698,Z2381,(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),(R Z1744 u66 66),Z2411⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3810,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1202,Z1905,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨Z686,Z4077,Z686,Z686⟩,Z1457,(R u57 (R u43 Z2076 43) 57),Z2767⟩,⟨Z884,Z1578,Z2317,(R Z2910 u119 119)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3472,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),(R (R Z1796 u67 67) u107 107),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z565,Z4021,Z565,Z565⟩,Z1333,(R u70 Z1947 70),Z2657⟩,⟨⟨(R u71 Z726 71),Z4097,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1502 u26 26),(R Z2165 u105 105),Z2791⟩,⟨Z925,(R (R Z1613 u64 64) u160 160),Z2340,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3546,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1122 7),Z1833,Z2483⟩,⟨⟨Z612,Z4040,Z612,Z612⟩,Z1380,(R u71 Z1991 71),Z2685⟩,⟨⟨(R Z761 u8 8),Z4117,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1534,(R u43 Z2227 43),Z2812⟩,⟨Z959,(R u1 Z1649 1),Z2363,Z3293⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3644,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,Z1172,Z1866,Z2560⟩,⟨⟨(R u6 Z647 6),(R (R Z4058 u26 26) u90 90),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1427 u90 90) u124 124),Z2039,(R u113 Z2733 113)⟩,⟨⟨(R u1 Z800 1),Z4147,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1553,Z2267,Z2869⟩,⟨Z1002,Z1707,Z2385,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3412,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1057,Z1749,Z2422⟩,⟨⟨Z532,Z3821,Z532,Z532⟩,(R Z1212 u72 72),(R u6 Z1918 6),(R u113 Z2624 113)⟩,⟨⟨(R u7 Z695 7),Z4083,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2083 57),Z2776⟩,⟨Z898,Z1583,(R (R Z2327 u105 105) u125 125),Z3158⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3495,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1095 70),Z1801,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z574,Z4026,Z574,Z574⟩,(R (R Z1345 u59 59) u155 155),Z1952,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z732 71),Z4102,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1509,(R u43 Z2181 43),Z2796⟩,⟨Z931,Z1623,Z2345,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3599,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1129 7),Z1839,Z2487⟩,⟨⟨Z619,Z4044,Z619,Z619⟩,(R u60 Z1385 60),(R u71 Z2002 71),(R Z2694 u124 124)⟩,⟨⟨Z777,Z4122,Z777,Z777⟩,Z1538,(R u60 (R u43 Z2231 43) 60),Z2817⟩,⟨(R Z977 u148 148),(R u65 Z1673 65),Z2368,Z3300⟩⟩,⟨⟨⟨Z480,Z3663,Z480,Z480⟩,Z1181,(R Z1876 u5 5),(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨(R u6 Z653 6),Z4063,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1433,Z2048,Z2753⟩,⟨⟨(R u65 Z824 65),Z4152,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1563,(R (R Z2274 u107 107) u124 124),(R (R Z2884 u64 64) u184 184)⟩,⟨Z1019,(R Z1718 u2 2),(R u43 Z2389 43),Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3420,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1067 6),Z1758,(R Z2431 u107 107)⟩,⟨⟨(R Z553 u140 140),Z3854,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1231 57),(R u6 Z1924 6),Z2648⟩,⟨⟨(R u7 Z703 7),Z4088,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,(R (R Z2140 u58 58) u170 170),Z2782⟩,⟨Z905,Z1587,Z2331,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3501,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1102 70),Z1812,Z2468⟩,⟨⟨Z578,Z4031,Z578,Z578⟩,Z1354,(R u7 Z1968 7),(R u60 Z2665 60)⟩,⟨⟨Z745,Z4107,Z745,Z745⟩,Z1517,(R (R (R u43 Z2191 43) u59 59) u171 171),Z2802⟩,⟨Z942,Z1635,Z2353,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨Z425,Z3611,Z425,Z425⟩,(R u71 Z1142 71),Z1846,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨(R Z628 u69 69),(R (R Z4049 u26 26) u90 90),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u60 Z1395 60),Z2019,Z2700⟩,⟨⟨(R Z786 u72 72),Z4136,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1543,(R u60 Z2237 60),Z2821⟩,⟨Z986,(R u113 (R u65 Z1685 65) 113),Z2374,Z3310⟩⟩,⟨⟨⟨(R u43 Z487 43),Z3689,(R u43 Z487 43),(R u43 Z487 43)⟩,(R Z1189 u8 8),Z1884,(R u113 Z2571 113)⟩,⟨⟨(R u70 Z668 70),Z4068,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1445,(R Z2059 u72 72),Z2758⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4157,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1567,(R (R Z2297 u61 61) u173 173),Z2900⟩,⟨Z1032,Z1727,(R u43 Z2394 43),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3380,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1041,(R Z1741 u66 66),(R u43 Z2401 43)⟩,⟨⟨Z503,Z3750,Z503,Z503⟩,Z1196,Z1895,Z2594⟩,⟨⟨(R u70 Z677 70),Z4073,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2070 57),Z2764⟩,⟨⟨Z872,Z4164,Z872,Z872⟩,Z1573,Z2304,(R Z2907 u119 119)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3446,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1076 6),Z1775,Z2439⟩,⟨⟨Z561,Z4018,Z561,Z561⟩,Z1322,(R u70 Z1941 70),Z2653⟩,⟨⟨(R u71 Z720 71),Z4094,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1491,Z2158,Z2787⟩,⟨(R Z919 u3 3),(R (R Z1609 u64 64) u160 160),Z2336,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3524,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),(R Z1825 u164 164),Z2478⟩,⟨⟨(R Z601 u5 5),Z4036,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1373 u123 123),(R u7 Z1977 7),Z2679⟩,⟨⟨Z755,Z4114,Z755,Z755⟩,(R Z1530 u90 90),(R u43 Z2224 43),Z2808⟩,⟨Z951,Z1640,Z2360,(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨⟨Z451,Z3639,Z451,Z451⟩,(R Z1158 u119 119),Z1851,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R u6 Z641 6),(R (R Z4055 u26 26) u90 90),(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1423 u90 90) u124 124),(R Z2034 u8 8),(R (R (R Z2725 u49 49) u61 61) u181 181)⟩,⟨⟨Z792,Z4143,Z792,Z792⟩,Z1549,Z2260,Z2859⟩,⟨Z999,Z1701,Z2382,(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3386,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1053 u69 69),(R Z1745 u66 66),Z2412⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3811,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1204,(R u6 Z1912 6),(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R u7 Z688 7),Z4078,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,(R u57 (R u43 Z2078 43) 57),Z2768⟩,⟨(R (R Z892 u66 66) u90 90),Z1579,(R (R Z2323 u105 105) u125 125),Z2911⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3488,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1089 70),(R (R Z1798 u67 67) u107 107),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z566,Z4023,Z566,Z566⟩,Z1334,(R u70 Z1949 70),(R u60 Z2658 60)⟩,⟨⟨(R u71 Z727 71),Z4098,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1503 u26 26),(R (R Z2166 u105 105) u122 122),Z2792⟩,⟨Z926,Z1615,Z2341,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3550,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1124 7),Z1836,Z2484⟩,⟨⟨Z613,Z4041,Z613,Z613⟩,Z1381,(R u71 Z1993 71),Z2686⟩,⟨⟨Z771,Z4118,Z771,Z771⟩,Z1535,(R u43 Z2228 43),Z2813⟩,⟨(R Z973 u148 148),(R u1 Z1653 1),Z2365,Z3294⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3645,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,Z1174,Z1869,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨(R u6 Z648 6),(R (R Z4059 u26 26) u90 90),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,Z2042,Z2736⟩,⟨⟨(R u1 Z804 1),Z4148,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1555,(R (R Z2270 u107 107) u124 124),Z2875⟩,⟨Z1003,Z1710,Z2386,Z3320⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3413,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1060 6),(R u43 Z1751 43),Z2424⟩,⟨⟨Z535,Z3823,Z535,Z535⟩,(R Z1213 u72 72),(R u6 Z1920 6),(R u113 Z2636 113)⟩,⟨⟨(R u7 Z697 7),Z4084,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),Z2117,Z2777⟩,⟨Z900,Z1584,(R (R Z2328 u105 105) u125 125),Z3178⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3496,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1097 70),Z1804,Z2464⟩,⟨⟨Z575,Z4027,Z575,Z575⟩,(R (R Z1346 u59 59) u155 155),Z1958,(R u60 Z2662 60)⟩,⟨⟨Z735,Z4104,Z735,Z735⟩,Z1510,(R u43 Z2183 43),Z2797⟩,⟨Z933,Z1626,Z2346,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3602,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1130 7),Z1840,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨Z622,Z4046,Z622,Z622⟩,Z1392,(R Z2005 u119 119),(R Z2695 u124 124)⟩,⟨⟨Z778,Z4132,Z778,Z778⟩,Z1539,(R u60 (R u43 Z2233 43) 60),Z2818⟩,⟨Z979,(R u113 (R u65 Z1676 65) 113),Z2369,Z3304⟩⟩,⟨⟨⟨(R u43 Z481 43),Z3665,(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1184 u8 8),Z1880,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z4064,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1434,Z2049,Z2754⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4153,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1564,Z2276,(R (R Z2885 u64 64) u184 184)⟩,⟨Z1022,Z1721,Z2390,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3425,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1069 6),(R u43 Z1760 43),(R Z2433 u107 107)⟩,⟨⟨Z554,Z3866,Z554,Z554⟩,(R u57 Z1232 57),(R u6 Z1925 6),(R u60 Z2649 60)⟩,⟨⟨(R u7 Z704 7),Z4089,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1483,(R (R Z2141 u58 58) u170 170),Z2783⟩,⟨Z907,Z1589,Z2332,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3505,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1103 70),Z1817,Z2470⟩,⟨⟨Z579,(R (R Z4032 u26 26) u90 90),Z579,Z579⟩,Z1365,(R u7 Z1971 7),(R u60 Z2667 60)⟩,⟨⟨Z746,Z4108,Z746,Z746⟩,Z1522,(R (R (R u43 Z2193 43) u59 59) u171 171),Z2803⟩,⟨(R Z945 u67 67),Z1636,Z2356,Z3247⟩⟩,⟨⟨⟨Z428,Z3613,Z428,Z428⟩,(R u71 Z1144 71),Z1847,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨(R Z631 u69 69),(R (R Z4050 u26 26) u90 90),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1406,Z2022,Z2703⟩,⟨⟨(R Z787 u72 72),Z4139,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1544,(R u60 Z2239 60),Z2823⟩,⟨Z992,Z1693,Z2377,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u43 Z490 43),Z3690,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1190,Z1886,(R u113 Z2573 113)⟩,⟨⟨(R u70 Z670 70),Z4069,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1449 u157 157),(R Z2060 u72 72),Z2759⟩,⟨⟨Z845,Z4158,Z845,Z845⟩,Z1569,(R (R Z2299 u61 61) u173 173),Z2901⟩,⟨Z1034,Z1730,(R u43 Z2395 43),Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,(R Z1742 u66 66),Z2406⟩,⟨⟨Z506,Z3756,Z506,Z506⟩,Z1198,(R Z1900 u69 69),Z2604⟩,⟨⟨(R u70 Z679 70),Z4075,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2072 57),Z2765⟩,⟨⟨Z875,Z4167,Z875,Z875⟩,Z1575,Z2306,(R Z2908 u119 119)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3469,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1077 6),Z1778,Z2444⟩,⟨⟨Z563,Z4019,Z563,Z563⟩,Z1327,(R u70 Z1944 70),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z721 71),Z4095,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1496,Z2161,Z2788⟩,⟨(R Z921 u3 3),(R (R Z1610 u64 64) u160 160),Z2337,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3525,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1118 7),Z1828,Z2480⟩,⟨⟨(R Z602 u5 5),Z4037,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1978 7),Z2680⟩,⟨⟨Z758,Z4115,Z758,Z758⟩,(R Z1532 u90 90),(R u43 Z2225 43),Z2810⟩,⟨Z952,(R u1 Z1644 1),Z2361,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨Z454,Z3641,Z454,Z454⟩,Z1163,Z1852,(R u113 Z2537 113)⟩,⟨⟨(R u6 Z642 6),(R (R Z4056 u26 26) u90 90),(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1424 u90 90) u124 124),(R Z2035 u8 8),(R (R (R Z2726 u49 49) u61 61) u181 181)⟩,⟨⟨(R u1 Z795 1),Z4145,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2262,Z2862⟩,⟨Z1000,Z1704,(R u43 Z2383 43),Z3317⟩⟩⟩,⟨⟨⟨⟨Z141,Z3388,Z141,Z141⟩,(R Z1055 u69 69),Z1746,Z2416⟩,⟨⟨Z527,Z3817,Z527,Z527⟩,Z1207,(R u6 Z1914 6),(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),Z4079,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,(R u57 (R u43 Z2080 43) 57),Z2770⟩,⟨(R (R Z895 u66 66) u90 90),Z1581,(R (R Z2325 u105 105) u125 125),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3489,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),Z1799,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z568,Z4024,Z568,Z568⟩,Z1336,(R u70 Z1950 70),Z2659⟩,⟨⟨(R u71 Z729 71),Z4100,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1504 u26 26),(R (R Z2167 u105 105) u122 122),Z2793⟩,⟨Z928,Z1617,Z2342,Z3211⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3555,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1126 7),Z1837,Z2485⟩,⟨⟨Z616,Z4042,Z616,Z616⟩,(R u60 Z1382 60),(R u71 Z1997 71),Z2689⟩,⟨⟨Z772,Z4119,Z772,Z772⟩,Z1536,(R u60 (R u43 Z2229 43) 60),Z2814⟩,⟨(R Z975 u148 148),(R (R Z1661 u49 49) u161 161),Z2366,Z3298⟩⟩,⟨⟨⟨Z474,Z3651,Z474,Z474⟩,Z1176,(R Z1874 u5 5),(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),(R (R Z4061 u26 26) u90 90),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1429,Z2043,(R u113 Z2745 113)⟩,⟨⟨(R u1 Z806 1),Z4149,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1561,(R (R Z2272 u107 107) u124 124),(R (R Z2880 u64 64) u184 184)⟩,⟨Z1004,(R Z1715 u2 2),(R u43 Z2387 43),Z3321⟩⟩⟩,⟨⟨⟨⟨Z187,Z3415,Z187,Z187⟩,(R u6 Z1063 6),Z1752,(R Z2429 u107 107)⟩,⟨⟨Z538,Z3824,Z538,Z538⟩,(R Z1214 u72 72),(R u6 Z1921 6),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u7 Z700 7),Z4085,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1479 u89 89) u125 125),Z2122,Z2780⟩,⟨Z902,Z1585,Z2329,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3498,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1099 70),Z1806,Z2466⟩,⟨⟨Z576,Z4028,Z576,Z576⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1965 7),Z2663⟩,⟨⟨Z739,Z4105,Z739,Z739⟩,Z1511,(R u43 Z2185 43),Z2800⟩,⟨Z935,Z1628,Z2348,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3603,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1132 u151 151),Z1841,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z625,Z4047,Z625,Z625⟩,(R u60 Z1393 60),Z2011,(R Z2697 u124 124)⟩,⟨⟨Z781,Z4133,Z781,Z781⟩,Z1540,Z2234,Z2819⟩,⟨Z981,(R u65 Z1679 65),Z2371,Z3305⟩⟩,⟨⟨⟨(R u43 Z484 43),Z3668,(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1186 u8 8),Z1881,(R u113 Z2568 113)⟩,⟨⟨(R u70 Z664 70),Z4065,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1439,Z2051,Z2755⟩,⟨⟨(R u65 Z830 65),Z4154,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1565,Z2278,Z2896⟩,⟨(R Z1025 u5 5),Z1722,Z2392,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3427,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1071 6),(R u43 Z1763 43),(R Z2434 u107 107)⟩,⟨⟨Z556,Z3868,Z556,Z556⟩,(R u57 Z1234 57),(R u70 Z1935 70),Z2650⟩,⟨⟨(R u7 Z706 7),Z4090,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1484,(R (R Z2143 u58 58) u170 170),Z2784⟩,⟨Z911,Z1590,Z2333,Z3198⟩⟩,⟨⟨⟨Z368,Z3517,Z368,Z368⟩,Z1105,(R Z1820 u164 164),Z2471⟩,⟨⟨Z580,Z4033,Z580,Z580⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1973 7),Z2674⟩,⟨⟨Z749,Z4109,Z749,Z749⟩,Z1523,(R (R (R u43 Z2194 43) u59 59) u171 171),Z2804⟩,⟨(R Z947 u67 67),Z1637,Z2357,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨Z434,Z3632,Z434,Z434⟩,(R u71 Z1148 71),Z1848,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨Z633,(R (R Z4051 u26 26) u90 90),Z633,Z633⟩,Z1407,Z2025,(R (R (R Z2721 u49 49) u61 61) u181 181)⟩,⟨⟨(R Z789 u72 72),Z4140,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1545,(R u60 Z2240 60),Z2824⟩,⟨Z993,Z1695,Z2379,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u43 Z493 43),Z3696,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1191,Z1889,Z2579⟩,⟨⟨(R u70 Z673 70),Z4070,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1450 u61 61) u157 157),(R Z2061 u72 72),Z2760⟩,⟨⟨Z849,Z4160,Z849,Z849⟩,Z1570,(R (R Z2300 u61 61) u173 173),Z2902⟩,⟨Z1035,Z1731,Z2396,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312359 ok2312359)
