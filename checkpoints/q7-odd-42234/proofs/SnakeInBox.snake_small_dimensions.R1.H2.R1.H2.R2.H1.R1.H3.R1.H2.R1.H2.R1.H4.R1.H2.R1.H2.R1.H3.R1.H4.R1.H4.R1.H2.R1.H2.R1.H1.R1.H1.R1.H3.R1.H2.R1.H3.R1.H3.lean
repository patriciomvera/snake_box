import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126458467762266) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446959) (lf 14899789974) (lf 9482770504547611443392)) (node (lf 1712273) (lf 104466155389082) (lf 140202699612319) (lf 3547567)) (node (lf 12684861589) (lf 9445602264933595545776) (lf 136904835670185) (lf 14630821978)) (node (lf 127005338443943) (lf 129207314768067) (lf 13577312605488242360368) (lf 123155503644696))) (node (node (node (lf 1220741) (lf 139653278580836) (lf 1220741) (lf 1220741)) (lf 1482805) (lf 1117015867454455960) (lf 3195149)) (node (lf 10256524826167014998022) (lf 139101174472877) (lf 9445746397716005126304) (lf 3391835)) (node (lf 14966579355) (lf 918844288368394372) (lf 62129722662957) (lf 12080021511)) (node (lf 101716168319113) (lf 15906611405) (lf 17249018073) (lf 105565196386356))) (node (node (lf 110512261243017) (lf 35737953558581) (lf 8389369947) (lf 3490077)) (node (lf 101715631349897) (lf 140200686117051) (lf 1612345848116068390) (lf 3457383)) (node (lf 7084274890716363292816) (lf 13893165251) (lf 62129856897103) (lf 16107233392)) (node (lf 129205167055019) (lf 8781650092566125297862) (lf 17249050845) (lf 16644489270))) (node (node (lf 1433745) (lf 136901614297241) (lf 53332690034767) (lf 3522869)) (node (lf 120407194820755) (lf 35738356260897) (lf 57731139051561) (lf 3441021)) (node (lf 125905692565667) (lf 8560262142083443769540) (lf 131407411994799) (lf 15033573472)) (node (lf 15906218149) (lf 8855446076609906966672) (lf 141304359002353) (lf 123158187999296)))) (node (node (node (node (lf 1204359) (lf 138553095848026) (lf 1204359) (lf 1204359)) (lf 106114751783085) (lf 5973286937) (lf 3195139)) (node (lf 10134659219) (lf 68723570860085) (lf 53332690051153) (lf 3424585)) (node (lf 1302559) (lf 9445602263833815416992) (lf 131407546245323) (lf 1917061)) (node (lf 127005875298467) (lf 6241787981) (lf 9445818464107210014928) (lf 16644243480))) (node (node (node (lf 188423) (lf 138553901154406) (lf 188423) (lf 188423)) (lf 11363464596172608667668) (lf 122610379350219) (lf 3162383)) (node (lf 10671562903) (lf 1564735) (lf 59930162274341) (lf 3490145)) (node (lf 8191210140627843104918) (lf 1026932878649892996) (lf 139104396091627) (lf 12483354682)) (node (lf 8560118005452542083208) (lf 6375989319) (lf 16711884985) (lf 125356405981236))) (node (node (lf 9887797121271134814212) (lf 35737953558553) (lf 6510321693) (lf 3408169)) (node (lf 7969822186296669536392) (lf 140200686117023) (lf 130857454854310) (lf 3285391)) (node (lf 1335331) (lf 8486430125394151096454) (lf 13503584176538181550126) (lf 16912539772)) (node (lf 3288703013) (lf 62128917192781) (lf 1153060608667254972) (lf 109963645616186))) (node (node (lf 1695879) (lf 136901614182553) (lf 69825498701855) (lf 3473719)) (node (lf 981871590655615122) (lf 11806208975238779568160) (lf 136905372803303) (lf 3506559)) (node (lf 8412526040113556504708) (lf 8560262142083443753096) (lf 140203773452463) (lf 16107315312)) (node (lf 7449468967) (lf 186923151458372) (lf 141304358969569) (lf 16644571200)))) (node (node (node (node (lf 1597587) (lf 15705309280) (lf 1597587) (lf 1597587)) (lf 106114751766697) (lf 15101272217) (lf 3482023)) (node (lf 3556941843) (lf 95509714830349899919622172) (lf 12986944728738600452128) (lf 3440973)) (node (lf 6375596055) (lf 13624729795) (lf 130857723322570) (lf 16912449541)) (node (lf 8486322024707362447494) (lf 13758980293) (lf 9445818464106941382832) (lf 102265856147496))) (node (node (node (lf 1237127) (lf 16913350780) (lf 1237127) (lf 1237127)) (lf 105015777091735) (lf 122060556427466) (lf 3326223)) (node (lf 12282224791) (lf 35738356211743) (lf 13134568226422339960868) (lf 3391845)) (node (lf 53330676293661) (lf 56630151012419) (lf 139104127639757) (lf 14630469639)) (node (lf 1342104577880981547) (lf 14966989007) (lf 1024091) (lf 16644472884))) (node (node (lf 1286277) (lf 35737953443865) (lf 139103053766861) (lf 3522857)) (node (lf 50029725442067) (lf 140200551866543) (lf 1908841) (lf 3457393)) (node (lf 11476983971) (lf 99135754527527676485877768) (lf 132507192090799) (lf 11275477032)) (node (lf 7315365933) (lf 123709085573325) (lf 141304358887647) (lf 126456320278586))) (node (node (lf 927837191354318982) (lf 105016045559979) (lf 123710025195679) (lf 3178813)) (node (lf 85837127663781805736280084) (lf 141300197744817) (lf 136904835915945) (lf 10201636888)) (node (lf 56628003282983) (lf 120410416455883) (lf 9372026984762365821102) (lf 16912621692)) (node (lf 12819243183) (lf 1531274456746983444) (lf 141304224686305) (lf 126457259802696)))) (node (node (node (node (lf 172037) (lf 139653010145376) (lf 172037) (lf 172037)) (lf 7084346957107568115856) (lf 136904298930377) (lf 3178761)) (node (lf 810733704834072708) (lf 103916399665325) (lf 141302345474265) (lf 3473749)) (node (lf 12819112095) (lf 6778560579) (lf 130857655943338) (lf 10200743943)) (node (lf 89464347826477860678582308) (lf 14832771277) (lf 2039989) (lf 138549740404776))) (node (node (node (lf 40134926082057) (lf 139654083887216) (lf 40134926082057) (lf 40134926082057)) (lf 101167352037526) (lf 122060489179290) (lf 3424537)) (node (lf 84628054252196339615170568) (lf 96114251527134608856825886) (lf 1892455) (lf 3539301)) (node (lf 123708011454623) (lf 127007083520195) (lf 9298226494919463764140) (lf 15301927012)) (node (lf 129204227498147) (lf 16040714443) (lf 745531) (lf 105565330604086))) (node (node (lf 1679533) (lf 106115288719513) (lf 1008927827197264028) (lf 3391797)) (node (lf 120407194837147) (lf 7084410014100092207262) (lf 62129454243913) (lf 3449251)) (node (lf 29140078370853) (lf 128107132035271) (lf 140203907735759) (lf 12886089792)) (node (lf 15906218155) (lf 132505178579145) (lf 140754603065534) (lf 138550948364346))) (node (node (lf 663569) (lf 104466222637226) (lf 14967070927) (lf 3408193)) (node (lf 14832345243) (lf 141300197728433) (lf 128108474212521) (lf 12482723845)) (node (lf 96218610196643) (lf 129207314784459) (lf 62129856716849) (lf 100065759117336)) (node (lf 12819226791) (lf 14899937478) (lf 141303956250817) (lf 138551887888456))))) (node (node (node (node (node (lf 1204357) (lf 15705260122) (lf 1204357) (lf 1204357)) (lf 62126769446957) (lf 1777753) (lf 9482761497348356702400)) (node (lf 1543675923) (lf 1548349) (lf 17114587343) (lf 3211591)) (node (lf 14832345237) (lf 9445602264933595545760) (lf 9150666052579048063176) (lf 15033475168)) (node (lf 127005875314855) (lf 981897982156300482) (lf 13577312604388730732592) (lf 125354526933016))) (node (node (node (lf 1351813) (lf 15705358438) (lf 1351813) (lf 1351813)) (lf 1387141674337476644) (lf 1794139) (lf 3244301)) (node (lf 100615582834835) (lf 139101174472861) (lf 9445746397715736690848) (lf 3408225)) (node (lf 12819095703) (lf 8412634141899923931268) (lf 13429788193594314162220) (lf 12080701492)) (node (lf 128105521160357) (lf 8707854109071898132676) (lf 17249018041) (lf 109963242962996))) (node (node (lf 6198790635083801870468) (lf 31339772813353) (lf 6241869853) (lf 3277089)) (node (lf 6789122479188201341064) (lf 106115691372703) (lf 131407277777095) (lf 3506535)) (node (lf 8264866511433774596240) (lf 127007486173379) (lf 62129856897071) (lf 2031623)) (node (lf 129205167022243) (lf 1712209) (lf 17249050813) (lf 138550679928886))) (node (node (lf 1695889) (lf 106115288604825) (lf 69825498701915) (lf 3359031)) (node (lf 120409073901723) (lf 35738356162593) (lf 62129453998121) (lf 3473789)) (node (lf 125905692598437) (lf 7969930299079227113608) (lf 140203773485263) (lf 15302008932)) (node (lf 15906349229) (lf 8855446076609906933904) (lf 141304359002337) (lf 125357211287616)))) (node (node (node (node (lf 1335431) (lf 139652607492186) (lf 1335431) (lf 1335431)) (lf 106114751783081) (lf 53332287234073) (lf 3219847)) (node (lf 10403094675) (lf 35738221977645) (lf 53332555735073) (lf 3457353)) (node (lf 2214846487) (lf 5033746499) (lf 131407546245291) (lf 16107217008)) (node (lf 127005875364007) (lf 7315497029) (lf 9445818464107210014896) (lf 138548666662936))) (node (node (node (lf 319495) (lf 139653412798566) (lf 319495) (lf 319495)) (lf 1396149973103861798) (lf 122610379350171) (lf 3211535)) (node (lf 12282175639) (lf 35738356244535) (lf 1603340847951945796) (lf 3514795)) (node (lf 1318945) (lf 1630279) (lf 132507057873101) (lf 12886007872)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 141303956185305) (lf 126455917625396))) (node (node (lf 1286289) (lf 35737953542185) (lf 123709890977997) (lf 3424553)) (node (lf 7969822190145161576584) (lf 105015911309487) (lf 1071984270166769830) (lf 3342703)) (node (lf 1306066984232058915) (lf 1646665) (lf 132507192090855) (lf 17046683655)) (node (lf 4094042157) (lf 62128917192777) (lf 2089087) (lf 119859250413626))) (node (node (lf 1433759) (lf 9150449853405299277976) (lf 15101321435) (lf 3506487)) (node (lf 1946378261) (lf 11806208975238511067168) (lf 132506789404873) (lf 1106053)) (node (lf 8412526040113757855876) (lf 1663051) (lf 9372026984762366017742) (lf 2031633)) (node (lf 7449600047) (lf 186923151458324) (lf 141304358969537) (lf 138551351017536)))) (node (node (node (node (lf 1597603) (lf 131956428636256) (lf 1597603) (lf 1597603)) (lf 132503030833321) (lf 16711885001) (lf 3514795)) (node (lf 3556974613) (lf 106115557187757) (lf 12986944728738332016672) (lf 3342673)) (node (lf 6375858207) (lf 111063963566275) (lf 130857723322538) (lf 16912523388)) (node (lf 8486322024707295297670) (lf 14832738507) (lf 9445818463007429755056) (lf 109962437656616))) (node (node (node (lf 1368199) (lf 17047568510) (lf 1368199) (lf 1368199)) (lf 105015642742935) (lf 999920078253801626) (lf 3391763)) (node (lf 6715326495144419672198) (lf 69823350956087) (lf 15906709733) (lf 3424613)) (node (lf 53330676293657) (lf 12027628456416746422278) (lf 139104127639725) (lf 14630838362)) (node (lf 102816082665643) (lf 16040730831) (lf 1024059) (lf 138550545711156))) (node (node (lf 1417349) (lf 101717107974297) (lf 139103053766813) (lf 3162411)) (node (lf 50029859659795) (lf 140200551866527) (lf 62129454243941) (lf 3482023)) (node (lf 93469629776035) (lf 99135754527527676485861384) (lf 140203907735783) (lf 12080783412)) (node (lf 11879686315) (lf 123709085573321) (lf 141304358887615) (lf 15704997946))) (node (node (lf 1187857) (lf 105016045559963) (lf 17114603743) (lf 3277119)) (node (lf 10805813403) (lf 141300197744801) (lf 128108608430249) (lf 11275378728)) (node (lf 56628540153895) (lf 129206509478091) (lf 9372026984762097385646) (lf 17046683665)) (node (lf 11745452199) (lf 14967054535) (lf 141304224686273) (lf 15705112648)))) (node (node (node (node (lf 303109) (lf 15705342052) (lf 303109) (lf 303109)) (lf 8855234388183685070992) (lf 123709622395033) (lf 3211529)) (node (lf 810733705035423876) (lf 103916399665309) (lf 9445746397716005191888) (lf 3490133)) (node (lf 14966595743) (lf 55530505183301) (lf 1941613) (lf 10201653272)) (node (lf 89464347826474012186542088) (lf 15906513101) (lf 2072805) (lf 139649252048936))) (node (node (node (lf 79790579942186610048679940) (lf 16913465468) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 855785096552431766) (lf 1810525) (lf 3490073)) (node (lf 84628054252200188107210760) (lf 106115691405495) (lf 1612349146718330950) (lf 3359079)) (node (lf 106113677893785) (lf 13893181639) (lf 9298240007367613317292) (lf 15435874311)) (node (lf 129205167038635) (lf 14966972615) (lf 2072701) (lf 119858981978166))) (node (node (lf 918828892453732484) (lf 136902151184567) (lf 1135028616763637916) (lf 3424565)) (node (lf 102814874558611) (lf 9371810785588483047582) (lf 57731273269289) (lf 3187075)) (node (lf 55528894308389) (lf 128106595147913) (lf 140203907735727) (lf 13422960712)) (node (lf 11879686309) (lf 132506252353737) (lf 140754602934462) (lf 139650460008506))) (node (node (lf 1187977) (lf 104466222637210) (lf 17114587355) (lf 3440961)) (node (lf 10805813397) (lf 141300197728417) (lf 136905372803273) (lf 12483338298)) (node (lf 100616656707747) (lf 120410416439491) (lf 62129722499121) (lf 102264782405656)) (node (lf 16040452263) (lf 14899937430) (lf 141303956119745) (lf 139651399532616))))) (node (node (node (node (node (lf 1335429) (lf 131956025983066) (lf 1335429) (lf 1335429)) (lf 62126769446953) (lf 6510288969) (lf 3162371)) (node (lf 1812111379) (lf 35738222026805) (lf 17114587295) (lf 3375433)) (node (lf 14832607389) (lf 9445602264933595480224) (lf 9150666052579048063144) (lf 15301910628)) (node (lf 100617059360931) (lf 1053955576194228418) (lf 132507192074449) (lf 126454038577176))) (node (node (node (lf 1613957) (lf 131956831289446) (lf 1613957) (lf 1613957)) (lf 1387141674337476628) (lf 6376087579) (lf 3260685)) (node (lf 10268893331) (lf 7084401006900703232156) (lf 9445746396616225063072) (lf 3440993)) (node (lf 14966579351) (lf 1026930679425286276) (lf 13429788191944442740780) (lf 12214255623)) (node (lf 6789194545579406164104) (lf 1695823) (lf 16712016089) (lf 119858847760436))) (node (node (lf 7379382255801213173892) (lf 31339772813337) (lf 6510321741) (lf 3391779)) (node (lf 7969714099905612644488) (lf 140200686117047) (lf 131407143297191) (lf 3539303)) (node (lf 8265006124671624773776) (lf 15503777987) (lf 69826438291535) (lf 2031751)) (node (lf 837765199746654370) (lf 62128917192783) (lf 141304224653533) (lf 139650191573046))) (node (node (lf 1302663) (lf 136902151184553) (lf 53332690034719) (lf 3408183)) (node (lf 120409073868947) (lf 35738221944865) (lf 136904835916005) (lf 3383707)) (node (lf 6641602578041397330052) (lf 8560262138234951729288) (lf 140203773485231) (lf 15436226662)) (node (lf 8707709976289488486564) (lf 5973254165) (lf 141304359002305) (lf 126456722931776)))) (node (node (node (node (lf 1597575) (lf 125359358771296) (lf 1597575) (lf 1597575)) (lf 132503030849705) (lf 15101272265) (lf 3350935)) (node (lf 10403111059) (lf 35738221977629) (lf 12986944728738600517712) (lf 3490121)) (node (lf 2080595991) (lf 13356277955) (lf 130307900137643) (lf 2031621)) (node (lf 6715398561535624495238) (lf 100344827939109294114947140) (lf 8892402629997261095088) (lf 139648178307096))) (node (node (node (lf 581639) (lf 16108044400) (lf 581639) (lf 581639)) (lf 1396149973103861782) (lf 121510733373595) (lf 3244303)) (node (lf 10671546515) (lf 69823350956091) (lf 1603340847951945764) (lf 3539297)) (node (lf 53328528793625) (lf 56629748359235) (lf 132507057873069) (lf 13422362631)) (node (lf 8560118009301034107016) (lf 14027448523) (lf 1153058409375531192) (lf 15704948788))) (node (node (lf 1417361) (lf 35737953542169) (lf 139103322218715) (lf 3457321)) (node (lf 7969822190145161560200) (lf 105015911309471) (lf 127558852591782) (lf 3408241)) (node (lf 11208532131) (lf 40136939708425) (lf 140203907735787) (lf 17046757502)) (node (lf 7315267629) (lf 101553901283135817486237712) (lf 8523604031) (lf 123157785346106))) (node (node (lf 1695903) (lf 1531963) (lf 123710025195727) (lf 3522871)) (node (lf 4093878293) (lf 11806208974138999439392) (lf 132506789404841) (lf 1187845)) (node (lf 1368103) (lf 50032947060803) (lf 9372026984762366017710) (lf 2031761)) (node (lf 11879702699) (lf 186922882859028) (lf 141304358904001) (lf 139650862661696)))) (node (node (node (node (lf 873787397950718084) (lf 16644833376) (lf 873787397950718084) (lf 873787397950718084)) (lf 132504104607917) (lf 14564270233) (lf 3547567)) (node (lf 3557007381) (lf 106115557187741) (lf 12986944727638820388896) (lf 3391829)) (node (lf 10805829787) (lf 1613893) (lf 1071986469458493610) (lf 17046741118)) (node (lf 1384489) (lf 15906480331) (lf 2072825) (lf 119858042454056))) (node (node (node (lf 1630343) (lf 16644964464) (lf 1630343) (lf 1630343)) (lf 104465954168998) (lf 122060556427418) (lf 3227927)) (node (lf 1253401) (lf 69823350956079) (lf 15638241477) (lf 3457381)) (node (lf 87045020344130017658339344) (lf 113812943986883) (lf 9298240007368016167116) (lf 15033491552)) (node (lf 129204361732267) (lf 13893198023) (lf 1040475) (lf 139650057355316))) (node (node (lf 1417373) (lf 136901614297269) (lf 139103322218701) (lf 3211569)) (node (lf 10404224882845128286226) (lf 140200551833775) (lf 57731273498697) (lf 3506545)) (node (lf 1351717) (lf 128106595147973) (lf 132507192058063) (lf 12482723857)) (node (lf 11611234469) (lf 132505178595529) (lf 141304358756543) (lf 131953878499386))) (node (node (lf 139273) (lf 103916399583387) (lf 140202833862863) (lf 3350935)) (node (lf 10537361557) (lf 106115557171377) (lf 136905372803301) (lf 12080685108)) (node (lf 56628540137507) (lf 120410282221763) (lf 1974385) (lf 17046839422)) (node (lf 12819226795) (lf 14967054487) (lf 141304224555201) (lf 131954818023496)))) (node (node (node (node (lf 565253) (lf 16644866148) (lf 565253) (lf 565253)) (lf 8855301943827497320592) (lf 136904298930329) (lf 3227913)) (node (lf 1237015) (lf 139100906021037) (lf 8302034753247350751392) (lf 3539285)) (node (lf 10671579287) (lf 6778593349) (lf 68727060930661) (lf 11274616839)) (node (lf 89464347826477860678582280) (lf 14832738501) (lf 2072757) (lf 100067638165556))) (node (node (node (lf 79791760533807327459983364) (lf 17047683198) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 104465886920854) (lf 6510321755) (lf 3522841)) (node (lf 84628054252200188107194376) (lf 106115691405487) (lf 1612349146718330918) (lf 3408231)) (node (lf 123708011454621) (lf 127007486189767) (lf 1957999) (lf 15436144742)) (node (lf 102816082649251) (lf 16040714439) (lf 1711436585126035516) (lf 123157516910646))) (node (node (lf 9961593105864873607174) (lf 101717107875993) (lf 1135030266232406172) (lf 3473717)) (node (lf 120409073885339) (lf 1581121) (lf 62129454227529) (lf 3219847)) (node (lf 55528894341157) (lf 128107668906181) (lf 140203773485287) (lf 14630469649)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 140203706269886) (lf 109964048269376))) (node (node (lf 1319057) (lf 855787295844155546) (lf 14967070879) (lf 3473729)) (node (lf 12684894365) (lf 141300197630113) (lf 136905372803241) (lf 12885991488)) (node (lf 127004935774371) (lf 129206509461699) (lf 13577312605488510992464) (lf 109961363914776)) (node (lf 16040583343) (lf 14497136790) (lf 141303419248833) (lf 123159932829786))))) (node (node (node (node (node (lf 1597573) (lf 16644784218) (lf 1597573) (lf 1597573)) (lf 91880723694654925561987088) (lf 6510288921) (lf 3187075)) (node (lf 1234000593027235859) (lf 68723839311931) (lf 1843297) (lf 3408201)) (node (lf 8117414157133615939732) (lf 9445602264933327044768) (lf 9150634525732254580904) (lf 15436128358)) (node (lf 127005338427555) (lf 1053962173398212802) (lf 141303419314385) (lf 131951596797976))) (node (node (node (lf 73735) (lf 16644882534) (lf 73735) (lf 73735)) (lf 1387139475112755220) (lf 12765570287955624935450) (lf 3326221)) (node (lf 100615985504407) (lf 9298023808193998979228) (lf 1876069) (lf 3473761)) (node (lf 14966841503) (lf 1026932878448541828) (lf 132507057873125) (lf 12482723847)) (node (lf 8560118009301034123428) (lf 5436465223) (lf 16712016057) (lf 123157382692916))) (node (node (lf 7379454313395251101828) (lf 35737953558569) (lf 8389402717) (lf 3375401)) (node (lf 7969822190145161576596) (lf 140200686117039) (lf 130857454854342) (lf 3342701)) (node (lf 8265006124671624741008) (lf 15503843527) (lf 69826438291503) (lf 16912449543)) (node (lf 1053937981860438178) (lf 53331750395977) (lf 16980484317) (lf 105565599039546))) (node (node (lf 1433735) (lf 136902151184537) (lf 69825498701903) (lf 3424567)) (node (lf 837756402579759250) (lf 11806208975238779568176) (lf 128108608659657) (lf 3441023)) (node (lf 8412526037914533249156) (lf 8560262142083443769480) (lf 140203773452495) (lf 1917073)) (node (lf 7449485359) (lf 6241689621) (lf 141304358969585) (lf 131954281152576)))) (node (node (node (node (lf 1335443) (lf 126458870415456) (lf 1335443) (lf 1335443)) (lf 132504104607919) (lf 16711950553) (lf 3449251)) (node (lf 84672462880915) (lf 68723839311925) (lf 12986944728738600517664) (lf 3539273)) (node (lf 4228112407) (lf 13624713411) (lf 131407411765419) (lf 2031749)) (node (lf 8486285992611741450374) (lf 14027432139) (lf 9445818464107209818288) (lf 100066832859176))) (node (node (node (lf 1122439) (lf 2031850) (lf 1122439) (lf 1122439)) (lf 1396146674501730326) (lf 122610245001371) (lf 3260687)) (node (lf 12282159251) (lf 35738356211759) (lf 1603338648727093284) (lf 3375461)) (node (lf 53330676293663) (lf 56630151028807) (lf 130307900350637) (lf 13422878792)) (node (lf 1400875) (lf 14027448519) (lf 1040509) (lf 131953475846196))) (node (node (lf 1679505) (lf 31339638497305) (lf 123709890977949) (lf 3506473)) (node (lf 1269787) (lf 140200551866551) (lf 130857387475110) (lf 3441009)) (node (lf 11476967587) (lf 99135754527527676485877828) (lf 132507192090831) (lf 10201735192)) (node (lf 4094009381) (lf 114912858317001) (lf 1720444884026638398) (lf 125356808634426))) (node (node (lf 1695919) (lf 11584834534455803985946) (lf 140202833862875) (lf 3359035)) (node (lf 6241361941) (lf 141300197744825) (lf 136904835915977) (lf 1187973)) (node (lf 30239321546787) (lf 50033081278531) (lf 8855513644349823500462) (lf 16912449553)) (node (lf 11879702695) (lf 186923151294484) (lf 141304224751809) (lf 119860189937736)))) (node (node (node (node (lf 73733) (lf 138553498501216) (lf 73733) (lf 73733)) (lf 132504104607913) (lf 16711884953) (lf 3383707)) (node (lf 86321931657363) (lf 139101174472891) (lf 123710025113761) (lf 3424597)) (node (lf 10805829783) (lf 5167947843) (lf 129758144315562) (lf 1187975)) (node (lf 26940786663461) (lf 14027432133) (lf 2040037) (lf 16644374568))) (node (node (node (lf 1122313) (lf 138554572243056) (lf 1122313) (lf 1122313)) (lf 104465954168982) (lf 120960977551514) (lf 3408153)) (node (lf 84628054252200188107210772) (lf 69823216705591) (lf 128108474179749) (lf 3506533)) (node (lf 106113677910169) (lf 13490512067) (lf 9298240007368016167084) (lf 15301640199)) (node (lf 102815948431523) (lf 14966972619) (lf 1040443) (lf 102266795671606))) (node (node (lf 1679517) (lf 106115288719529) (lf 139103322218653) (lf 3375413)) (node (lf 102815008792731) (lf 140200551833759) (lf 57731273498665) (lf 3252619)) (node (lf 55528894275619) (lf 119311039013063) (lf 132507192058031) (lf 12483436602)) (node (lf 12684992683) (lf 123709085556937) (lf 140754603065566) (lf 16644522042))) (node (node (lf 270353) (lf 105015911211163) (lf 140202833862815) (lf 3375425)) (node (lf 12684861595) (lf 106115557105825) (lf 132506789388489) (lf 12214902838)) (node (lf 56628540203047) (lf 129206375243971) (lf 62129856946225) (lf 98966247473176)) (node (lf 16040452267) (lf 14966907031) (lf 141303956250849) (lf 16644636744)))) (node (node (node (node (lf 1122437) (lf 138553766936676) (lf 1122437) (lf 1122437)) (lf 8855301943827497287824) (lf 136903761928345) (lf 3178765)) (node (lf 30238650327059) (lf 139100906021021) (lf 9445746397716005191840) (lf 3359067)) (node (lf 12819095707) (lf 6778626117) (lf 62129722662989) (lf 11275395112)) (node (lf 89464347826477860678565896) (lf 15906480325) (lf 17249018089) (lf 102266661453876))) (node (node (node (lf 79791760605864921497911300) (lf 139654889193596) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1515577) (lf 6241869901) (lf 3162395)) (node (lf 119307817394327) (lf 106115691405471) (lf 13208364209916567142438) (lf 3424615)) (node (lf 123708011454617) (lf 15503794375) (lf 69826572574823) (lf 1917063)) (node (lf 129204361715875) (lf 16040845519) (lf 17249050861) (lf 131953610063926))) (node (node (lf 1302673) (lf 136901614297257) (lf 1826911) (lf 3506485)) (node (lf 102815008776339) (lf 35738356260913) (lf 62129454227497) (lf 3416479)) (node (lf 95119098552483) (lf 128107668971721) (lf 131407411994831) (lf 14630920282)) (node (lf 12684992677) (lf 8855378520966094717072) (lf 141304359002361) (lf 119859653066816))) (node (node (lf 1450129) (lf 103366643761306) (lf 140202699612367) (lf 3522881)) (node (lf 14832378013) (lf 7121298999747529801888) (lf 132506789159081) (lf 13422862408)) (node (lf 100617059377319) (lf 129207314800843) (lf 13577312605488510992432) (lf 119856968712216)) (node (lf 1450033) (lf 122060287819926) (lf 9482770506746634698944) (lf 125358956118106))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12aa34bc6d90d2d1ace36c86b2917f1db42ca88be8c731b6431c48bf8ee21db422d891b090e22fc48ec5e90b5e1dd247ec4d711f91a2636c86888cdb1a04336467f8022023433f491b8096013c22e49198aba175a468c51d11a1245e18e83f08c631784318490f810201fc28d890f0b19245629e851092271b4c368491187960d3a316c62d00b9243e2a58766921b15743b348b98bca22e2354c6ab0d51242e00880e50cfd242628d858f0a9a1d9a483c5730a2124162788750920324042bf4903813a0ff2480c53d0bb1239e2f088e691ff056c25648fd82b612ba47dc4e90b2123e6040807b067e13bc209836691db101c47648f78126089a47ac4050796123222dc8eb08b5199e36c86668d7f1b6435f48f382b6088c441887e91e302ac065445b809e012c22e846b08b5239e473876691df16643a948ed8266123a475c5950ed923a62cc876c91cf020403f854d0a52163a472c2050afd238e18e83e8825b04b424948e18312133a46fc189099923761c284308cff0e1421c46158c2a19fa46dc385086d23661e5857c8dbb0f2c2c146098dba1822315c62b00b9073e0e781c905d9235e09782b105d5187e30f804891ab0b0418248d381260faa468c31d0955181e44684aa8c0b181c30248cf81260892466c31d09561ad41f448cb861e0e4419348c9830606aa34dc2a30d35231e2ab8187099104f609e8457093d23162eb85db0592219a2aac3470aa9230e1ce83269183155c2c848bf80fa02043b0840f094514e6026804f010214e42c948bd849e00e405e435787f60d5c20048bb822e048c182486b88a621aa45cc2c50bb522de20d84a2916b0cf4263468b8da61a2a2aac555098d22ce0b6822a916305b426446738a9a2042317c62f0d9219ca318c5530bad183602e860d0c61183e30783f08d2b1a5436f86a2915f039414046518c2a1942325c6d90c95211e423865a915b14fc25d48ab857608da454c2cf04f5229e24188a58ace175a451c16d047922860fc80708c1f1a5c24a860f0d4919c632c8678852319c414846598dbe196244fc46b07f51ac636f86b08c8f216c323463b8d5618ea44ec4730bb519de141827a8cc7198c37286768c7f1b6c31f489b824e0b6a44cc47b0869193628e84d309591846308864c912f11e41bf8438912b0a5c13d425784ae08ea449c5530bb1224612f8238911f0e0421c46618c2a198234dc2a100b5184e309869a911b0fb435ac6b50da61a62445c22711131a6c355865e910f1a1c442c6df0d29220e437865c8cdf11ec20046178c2e19ba346c6130d19220632b86bb8dca1aea43fc31d095d219e1de886690f3070c28c486783fa01c2408c5e70bad09c6138881090c70e5421b48518cd21b0636986c084e321e440b88671032218c428850f0382070c0dd87610e6a1c0c43e8071076a0df41db8401002a17742eb80a505820dcc044808d04e2051c2e0810700b521f616984850bb9219e43c881710a2218c0e081c303761d8439a87030b6a219c3fe838106fe0de400a807100b60394229887c90f3214443181c1038606ec3b087350e0616bc2d888190ffa0e041bf8379002a01c402d887901ca0b4c082827a90fb09ec093843490f3214443181c103861d8439a87030b5e16c440c87fd070221e400a887b81ca10d243ac2bf04f521be30886b490cb05cc115485190c607040dd87610e6a1c0c4378851103216bc2da88170ffa038c06e807110b2016c2888451077e10c2428c86f10c607040dd87610e6a1c0c42888170b621ff407180dd10f2219402d843107421442437c7350ec221d443784390ffa16d440c85b1102e09ec16988650bae16fc288486f90c607040dd886f0ffa16c4428881690df1d8439a8703086e21e440c85af102e21bc229805a90eb218c0e087610e6a09d443a881910a2205c2d887fd087221e6240847f00e121de2a685d890bb00040ae885c90eb218c13a81bb0ec21c0c2d785b5102e1ff414f805b10df114421b486b88a2016a431c86304fe1cd43b0886b103221bc43285190a26218c381886d102e16c43fe837f00e221ce168828090df21ac40c886305a60a02436c29f10b121ae43187610e0616bc40b886b04fe219e2d78817053e219a435c51710b20a7c13f48638ec21cd4381886b01ee218c071886910ca20642d78867102e216428b48698a2614640f1839500b5218e43580f70ec21c0c3fe88690b62218a435c7610e0621b407280db0ffa09e42d8886b102e2164289486d902a1c0c39a876104f2047c43585130a320e54436801510de03741bf805b00e20784438c1f902a521be3fe85b10b2a205a436c7610e6a0e041be87fd00e216d4168881890d7047c3b087350e0607f403885630772206428b85af0b6a205c3fe80dd10b121a63fe85b1102e16d440c85170ec21c0c13980f7053a016c1b98869024220542ef85da90d31ff42da88190ec21cd403885650a25219e3b087030b5e16d440b87fd053a0de402d48658aca158c038462b8c561886024860b8c161882431c859102d1816302800090c30e0428b485f8002217602486050db6187a42dc6e50cc52166299853100b5215e1bf885588fe10c2429c33f07f121462ca8814909f0dec189484d82ea05dc425c00100ba182436e862a909318ac02e48478c1e1b82422c30f0a21210e05583fc9083207441384d31069) (ReplayFast.packedGroup 6 0x20422d84a4827304f422689b9086a04e4073808d113d26ee03e8081094526e6226846b093d25ee0248692887f10fc1f4497184961fa21e4c25102660baa1c5c61d0c4503be1e4838b0af9028609880ef091d020e04180a0908f211c112407980f225ea341c24d12e1189632e86c10e2d0cce3418332826b26e4218410b891e12340858135079218924dcc121086d0e262498389091d26de0c28234931f09b43e5898e936b0e3c1ee47538ea60024006800b0d5526ce26b84ae9363002c36f49af842a164a4d6c0ab019126ae20b8988935302441f549a789f616b24d2c4170b59268e19f84ce931f263c2db883e91c72634469448b8cbe18ec309865d0d16024c2038039063a238c45e848b06a526860a881c4931f16dc4c74971850a19c20f4c7ed05561f120f3c1e703d2066218bc31707d112c618e84b08ce3024c4b886710449267e0dc8512933b0254112499b82360c124ccc00d001200ca4cbc03906a5265628f83c90af9264e1db89289323152c263498f8b2a20f24c6c449088a18824c5c595100d222e049888b11a7101c46945238a460124363498981560fea4c3c20505cd2616055823682b3056411142b7856e08b24c1c07900ee124a3afc75f001a002400586528cc7081433146438b2a20fa312c6250c8526062ca88088e5f0a14397497f89061214006497d838614da4bdc3c9078a18aa4bcc1f703f6054a4bbc187099d25ce4af851092b301bc1db85190e5207123e9c5b30fa524be01a803107f922b62d88802912b02cc1fe47458e8a20b23e5c5b30e9b16bc3ed474989be2072023c07b008d1d1628e881a8e8302bc11b473f8b6216cc3e5473d843607740e9c1d30a251ce602b80e68e6b00d401984ce8e671444394853a82cb053c0b2472f8496056c111472b87020c4a394c51103b21462391c13304a20bb20b2c1d502c9198e155824702e608ac33182e68e37135c497471789a622b200ac70b00291c4e37e871a8e031c4c38b46e58e061b9236fc70f0dbd1b6e38a86da8daf1c2436b46c98dfe1b22355c6f50d551a8637886a08d3f1c1c34f46918e0a1a42340c6f30d0119d637d86748ca71c04329471f85762252038c6ef00e119163778644805f007c01746eb8046256203ac1ed12e5011e00f80468087007c0214045803e011201ec075007900ee03a803a807f01d401f403d804e00f201dc027007500fe013803e80e31bac038400d801a01c2005c00b00e100260048070802b1d0400a471b8e56005238bc74900291b9639a80148dbf1d1400a46db8e9a005236bc73f00291b2639780148d571c8c00a46a18e36005234fc73d00291a4639c80148d031c7c00a46758e520052329c7330029191638b801480cf019c00a406580ca005201ac035002900ce0198014805f00bc00a406980d20052018c0310029012633a80488c4b1b2431246358dae18d230ec6d70c39190636d865282971b7c0a540878dbe021a31ec6df0d4118ce372869e8c4f1a0431e40f18d5603c21c6c6910719052e322814a81e3190407840878c66021a024c6270091188e31180488c4b189402442b98a7e0ae2479c4e111e5233626a88cc909b00ac42648d189b22342462c035118914e603f853892bb09a44ae493f89a624fa4aac26912a90b0e12c82c291ff135c47f413d8bea04f2050c029014104d603b8134866700b4199403d802e00f201dc01700750f3603c83cc807f005c01f495983aa25624b9c07f12e524ee040893a9187009446143e381020f8a1a4c03506910c960128324808f00bc02343dd81020f721f0c08107c10f7e04083de8133008404c421b80fe086a10cc07f0431087e03f821e828301f40a0414780fa051a021c02f008501160178044828701f40a14867806a219a059c031016506460198190831b00cc0c64321804a0c8204dc0210135087603f821c82d7008c0b5414580fa05120c9c0330325063e019818e864f00941934323804a0c8a194c025065105a6011816882cf008c0b34165804605924a1c07d1285256e010895a92530e4449448cb804a232a4bac40f07f125ce0e9821c92e304cc12682e892df041422e896d80b20a9a4b5c04101950ece2c583b30b2525a61bf855f0a21259e1bf83c092cb010406649638a1a10da36cc0e304f5196e36c865a92c3048413d495f8a5614b402d4629837609e202ec62900b91b4e23785da8da3117c1e184928cab07ac0f4822a8c17162c1cd85908c131b4436986a6800318240004207840e0124305865492bb140420f85ac92b7022c07a809892b3053c0b4495782a209e24aac041083e032a4a9c22f02aa05b40d349518aba17724a7c53d0bb925360f982808c5f05d425e42b98a82150c02e862f0571252e2808949882616b24a3c1c304f1251623d85dc928704540798142928317ec28085ac8a6f0a0413c80f710d114d629a80590a6d24fe29f84bc927b060c11a48e589be239222bc1890479068e22a845700b506860d181a106d10a9602b805905490b0e16180a7046d24ee1cd83dc9273091c155822a914300cc45049378ab60b442ec4935880a238a499c2d7126312142ed492f82b624ac47f492d82461002314c6db0c5124ae441822292530c3c1c249278aa61da2492c5dd0bae0b04301492387d21ad4257488789a60c741a7888707d124862ef85d6923f08142c1491b89a6)) (q (ReplayFast.packedGroup 6 0x1a040ad84e1088e248a05fc003000a001c2f785950e02008c377805312021c1c2d98675057622ac11a818b043602fc2f589e8817f01442d68307022e02fa480c007000a000c37784b9014e165438085b30b5e19d438a82bb0bb2289c11a4023940e1c14377801f000e00140018023138a27c40d6869f002a07fc26a80a70b2a1c0428e85af11a21c5435882c50d9a24022f7c007000a000c2f786de93ab1bbc16682cb00e1050e3778007000a000c04e80ab02861a8205bc133016d17be00380050006277c2f7870313d217a44d285b30df5269637782cf0bb208d42ed81fb13a917be2f782330de117be0028003000e166435586fd00422822053c007000a000c2f785eb13d21c02010c23f140e1c143778007000a000c38785990d56029c35e80210e2a2694350824f049a1bcc38989c513e21a7c00a893f02da08d42db82bb0ce92696387823f04671bbc20b89ac804300140018007047e1c3c2cc86ab134a1bf4125824d0de61bc44ec86ef00a2008400f82d7147608cc0618a3f019128ee029801f004606940d484fd1459269611f870f0dde0b1411b80ab0dde0b140028003000e166435586a1049e276437940a7800a000c003823f0e1e166435586ef14421c544d28713058a17ac11b80a70d42093c3798a3b024a176a053c6ef047e00140038003134a1c4c16282350bd6029c51d85d913f700144fd8a2694771bbc11f8005000e000c4d28713058a08d42f5817f0bb617641df8070934b00140018007047e1664355824b049a1bcc3788a3b144a269251fc41d028928f61bf854f0a2128962f38a2493b31bbc11f823502fe08dc0028003000e166435580ab01621a84038824d090627643894a3b940e1c140038003000a271434f86b109fa140400a86ff147323444ef49c58dde007c01184f1138928de2188a35877e1442519c56308fe1772518c4c5080128be2678233080128b60f8821c945702ac208889e945307e40c741438266024c05b40bf817e103c0a14a2783f6063a512c5eb13d928760c7823c93e71bbc11a823d015609aa4f2c59d0e011bbe003800500061bbc36f49d588ea27ca377c6ef0b321bd24c3c44107d51c2610286f7879616020acc28b02b10726145822303920b9a377c9e50de2001c0028003130e1c244f286f10dde1bdc05480510042007c06289d507f51bde003800500061b7c37b8715000e0014001859514391bde37b8003000e001423d86530e1e16542d88700942707041404a0d87ee0d8a4f1c38b00751bde50987090dde01440a289e50de208840298007000a000c38082a7141a1bdc4c3c4170dbd1bde38486ef13ca1bc4010801f000e001400189e3018a027436f87090dfa0a3c4f286f10dee09040038005000609a4340822d0dae199c339867b130e00524fdc56713f5283638486fd0dee014c003800500060aa4155867504f228342ee46ef8006001c0028a210e2a11cc509870113ca1bc420886ef0b62194c44f83f90152288c2eb88671139288e2f4870e9443000c0028007143f284c50ec5af0e01286e0f985129433070428c4a17877a0fe250ac1fd05b5284e0018007000a165436f4873838221ca508c28f13bd283e0e3827e933b0a344ce4a0d83ee01c42b181c693eb009400f84ff13e927960018005000e1b7c37b87090dfa0904003800500062794505c7031413165438089e7851e024c22384071111279605a8007000a000c20789e508761654380844113ce194a4f2c7090dfa000c00280070b2a1c0414786f70482024c112865f0cb6184c37089e5000e001400189170d9228243858a0189f62802504c51d0b79245e20489168e13001c00280030e1e1c244ef448b8126122a503c5970e1d1c2638489e8938310744e049a78bf2269a502c15b09c221fa4f8c4fd13e1280e0c684ce9403009400f83db081a0da24efc5950e01270613389c0926324c437a49c18042007c4e04931800e001400185990dbd1c263848a0112620b0416382c900e200144ef493180060014003870912621762500c709000a000c00385d7126317ac36f47098e12001c002800312621b7a4eec0e30872143c1404931859217ac49847098e1227724ffc29704f123162f288c493fb10541fd49fb8ad201c24fcc1c10a2527de159822a93e3007c01189f093eb0f6c1b449f388ee01c24f8c217035927be2ad855900e1278e0288021003e278a245c15b0916089a4f6c053003e008c0d481ad03de087247ec007000a000c27484fd0d3e23f434049eb8bd227a62d78714935b008400f89ac93cf11ac21a83a9113d27962cb870493c7033406481170289278618e815b12451c262b2870893bf256438449dd80e2158c38449db858227662f585da90bf0c7c18c885e814f008400f8137014e030a4ebc11f05b1275608d814493a713ec1b449d184f6075c14042b989a623fc38d81730d5e0a3c35d885b097a08bc115810f0571198e1438662939f056c4e449cd91ca272e35886cc93931acc25649c7859e09e2138c5b304e21f3242ec435087204141c9805a8227055c42e402d805a18840894889844a22241f543a9823a02ca089c3a9022621224e2c18304be06a24e1c00b001a00c24e0c13f019926fe2a584c8937b14a441749bb842a163a09cc46b0271233e12688ce86470d54186832288b7009c015873702b6066a09ec9bb00fa) (ReplayFast.packedGroup 6 0x32c044809887e308041f84715810201fc2a988fa827b1db44758771123a04f2389c38108611c3e0ad87528e170734173470781ca09fa382c31d0eb51c0e28e87688dff25ec1e646fd81ca10da37dc3cb063a15f44e584aa8deb111c20288cc8de7020403f89088de301fc03e88d4827b103c09e46ef842e162a368c2a303a91b2e11c8a29046d0a6e0e1851685330a6414d805a8c1b1834365469f8a12078443882328d370b442b285dc8ca7070413c81fd0a2518ae1d0810500b506060c084c88bdf121416485da8a6f090411543f1840618aa001c00310b90f0e00189c285d3000c4cc42b9800625f2033c00300cd0a1e001897280cb000c0324031800600c2034c00300d100ce001803284d7000c4974035800600d212ac0030e69068e00181a28467000c29b42318006257a114c0030d350886001886a80b7000c02d41e7800621a20eac00310b1063e001886c8287024c0998143017a238c30d803e82e3041407c827c8227090c15c40a78a3a12b2029c1d50389014614785bc803f0c7c18c8112802b05c40f384bc800f024c00f400589fa16b2001c931002a0144387823f0806001c002800304661a84029818f049e093436487030de625043894051800e001400186df002a100c3778007000a000c0c7870300a21bcc12f80530d9227d428089ed014e16b20c7c6ef080e1bc4130823280a3001c002800300a2165438089eb0b5e1c542d989a50ce9014e20186ef081226b43784051802a1bbc00380050006098412d86a10dfa102404986c904aa014434f40238ac227e200ac003000e00143778023002a08c437840258aba176200ac007000a000c01186ef002a194a010c4df139d005601186ef000e001400180150bde1c4a00ac2dd0126281c3828221016a008c0108007000a000c0c7819502b609ac00a869d0cc228441144015812600541f6401f863a22345024015831e0b740118221016a065413585a90126281c3828021031e056c00a870705ba008c11080b5032a09ac0038003000a0c7436484ef00a61b343248025003e0da41e182870e160f6c5054287940e1c140ad80150e0e008410284df0b02066429e88b084ab13bc012801f067e104c1b2418f8de6001c00280030dde063c011401580461bbc0038005000600540c7c25f0dbd050e145815d045102e61a4840080a3281c382815b09ae009400f8007000a000c2ca85a90e020a3c114865d10de23fc43f851d0d921c2c1ed89d2802b001c002800300461bbc01088fd00a2005438a81430e0611ac5158901000e000c00286a10d02281c38286ab04d6103c1fd83f90126027419582e90c6e1af405c871700721c2c50086c88287005438a86ef000e0014001868111fa1bf40118021004a007c0c7853f0e162524355870f04c21a84099809305d218dc3518143117a1b2420983fb0da2274a0c7c0230dde001c002800312020a1c028818f08f2275447e8007000a000c01180210dde0fc4118c2610dbd063e14386ef140e1c14003800500061a0426b80230042063c4ea823108020cec37f870f04aa0984355848b0d41063e3778007000a000c47e84b90046008437a806f031e08f405586fa8deb12e43778007000a000c47e802300421bd437dc90107e11bd6377800701562624200841506910fc60028003000e1aac3778a070e0a1a0426b86fd0d42024c17486370d7a050c45184bc85d3281c382807182b6014e32c8226802b014414386ef000e0014001868111fa1bf425c802100a60b3c23d83f10bb6177429e89ef13f6005411e80ab0d42288c38186f505d20a0c4e381f700e228cc0e346f5940e1c140038005000619f448988e50e1e14742ef8700850f01443778007000a000c3408023050e194e48086f485d3001c00280030d0204cc39182e9040a0aa438583f113de1772143c6fb0042281c38284d711fa1bf4397870f000e000c002828711e61b2420980230cba1b0432985b70e29194e377847b07f20fec1958231129e12ea143c285050e1bd2028c007000a000c32980510b721bea143c007000a000c14389e48cef0a1438d40518006001c00286ef00a20b3c50f871480a3000c02884b907e203a400380050ca6008c37789490d5619dc32f86130e1e09843508093130e277a4a4c003000e001401186ef1203095436f4677800e001400186810046008450387050dde08840ad890104c21a8404986770451240647e84b9000a27cc4a6818e91fb008c3778007000a000c2f7c25b0dbd0fc6377800500d602c450e42c5816208f2011c5ef000e0014001802314421c541f886df000a1bbc16282350bd623f4277818f03f6176247ec5eb12910fc6510871500461c3c2808a25129502fe05f818e8047001c002800300461b7a183c0e70869086e0e28512817f07ec50d402380461bfc2f780bf0e06281c38280050006001c2cc86ab063a0c1c34083f10d6e184c10d83e887e3281c5028704860f281c3828703000a000c00389c513e21a7c00a8a39140e1c1418e80050006001c2cc86ab0d6e184c11986a101260fc410dc44713bd02fe5038705000a000c00385990d561bfc4e086a1063a024c4468007000600142cc86ab140e1c1418e88fd002a281437989c514721a7a011c6ff0bde1c3c05f85f90b5a008c20787028047281c38285ef063a000c00280070b2a1c042cc86ab0046))) (q (q (ReplayFast.packedGroup 6 0x15429d870f0ba6159428781710c761f6405880a9050a065c3c58241055619c2387c5dd0a26048c0fa863a8e0b10e4218896f01f211741d08705077a1444418470587f60cdc08e808d0c76039c381c02f0e030b4437dc1bd04f11bce3788439086203e41cc845c8de30eb41c783e08ddb232c21c843101f20e7422e41c98b2e165440f85990f660fe40e487c3087a0fec4c4809d0de10726195843d09a61d1c388824110621bb42ee82a90de61bec23283fb013a16e411687d90cca19a433382d10cb21b0433d863b133a12ec0e4864b0a8601e43fc8405110d1bee37982a9048210f41fd809d0b7208b43ec866b05a21aa431d88f50c961fe2379c12307f51bb6195843d0a7a0ef42b284bb0c761af444288d30f1602a41fd45d18b2a17542e8848308f6121431d86ed10111bc63c5840711a600e405b46ed8b721f6411988308d3b05fc11a40b78126093405b4147828a051c07d8041019108ce01081c1046515b608082a685cf1654173856d0bb219f62a688308cef156424185d68adb165441885950ce6049c371863b126e1f6433e867285cf165433b882908e6205c41b82e70ada1f0a32ec2d50d1d15b637185830bb215942b642e78b2e165440f84d30b321ecc34e82e70f3205cc121815b0e36088c32e86110d8206642bb84bc8d3b1b8c2cc85950f661a742b6863b05920b4c3f582850fb11a762b2869d0bb21f6416382850fd50b9e2ca8597103e16643d986e30dda159434e85d90fb20b1c17387ea8ddb16642ca87b30b2e207c2b6863b05920b4c3f582e70fb11b8e24185630bad15b62ca85db0ada121431d469d85a21a3e2b285d885cf090415586830f16105c4ae87f9080a0c741e582e706560fe433ec47b0b722022173c4d3069e1a1c342868f0d621aec30a84ab097615dc17346778b2a20c2327c1fd0add192e241864586760fe231dc02100160034004870088e717a4239889c8c4f146c288874488e70084207847307f6175c1fc860d8246219a2c1c02105ae0b5409e800b001a002413583c30b5208e22b6c4830bb617742d08a168ad701040d64549808206aa29cc1fb00f5129e1fd80b101521e743de87b910da1de203dc02100f5044e28e8112803f093c00f448b8ad601bc2b6410b9306042a1e4c4dd0df5007e270848a8037006c00f43a98b96263a1b2c24b0ced0566125815886a30efc4ac431b8aba133a18ac1f31341053e1da885880a7053c02942e9811a0ea2128c365075e0da20f5c8b5033b0084004800d001609520cbc7c30b2a1f020bec7970306209a09ec021114101ee00582e88073189c34e4021804200e43b14063851e0186120822280bf0b3c11a404b8156094c11c40398b2e1db2016c01101cd00863b685990e6a1dd43b680390bbe1dc409e8761088e179c3b4817d0bd61d6403d802d0e9e018402f80630ea6012c02882690dc200843a840398e6a1dd43b681970a921d94475803909f61d6c3b8807b027a1bd43b0419791d61dc43b4876d02fa018c030805f11d21d4c03d802d0e9e04f43b0804b088e099c13487590ea201440ad84df13921b820bec76d005a105c3a7407b8eda05f403d872e82fb1db439a87750bbe179c3818770814f070c2894081910a0fa203fc17b046901ce0078098805b00b4141807311d61dc439a87750eda16cc3ab86f10eb20a3c477402d80e623ac3b8807b027a1d84016886f0dc6111c2de407b8e6a1dd428e86f30ed101ce39a877500e6177c3b640738e6a1dd409e876100c2017c03187710eda17ac3ac859910da1d4a027c42f04f5013616085d8805b00b43b487350eea239c01687690e6a1dd43b685e70de600e426884fb0e0a12aa01cc7350eea129c040807f0b22153429c402d91d61dc4016876509a6029c0aa851d027a1d8403f807b00c2017c03186f50eb601343b685990b5200e43a981ad11fe1d42026c13d0ec223ac3b8802d0eca134c28e86f50eb612ac18a80a7010201ec1b4876d0073018402f80630a0216643878750805b00b43ad88f90ed900b60cb84a7117e1cd43ba804d009e183438a87690eda21ac3ac802d0ea213c4475853b0ece01840268063009e157428985110992131c188817d134219141c180e5113100b609e876102660f2c20580730dda094401c820510fe067432786110c9618ec346867d0d9e02f44cb83510e460f242c1858101da0c6c0e881eb005921ae3b6886b0e6a1dd42f580250ecd21ae39a877505821d5c47585b30ee11c5639a87750a921db2306c7350eea13743b687690a93179c38a41978e6a1dd40b6888d0eb6065c26884dd124e13220cbc16d114613240cb84e90ed9065e0cb876c896318342a441978ed222c4367813d0ec222343ad83cb02da228c267832b0992102c278875100720d4434386b1032e21ac397419782da13242788751027a1d843ad83cb0b06065c25848b1827a1d84446875b079605b445184cf06561324205868906a200e4482876c91471cd44868774911b05b43b687350eea13bc48684c88c8f08bc323819a90ff138401c8251026608141e584930d4a1a9c32586891226067c4cb84a90db921c60b5815290db09344f3486b8a3a1da4274890e90d3148430f4247848e135c0b984bd0d8a19b44fb485d835a06ac0a6816890b30c441a447358eda16bc397c5950ee101f64c6861a809701f403d804b019a) (ReplayFast.packedGroup 6 0xe04288478f868a00d23a7c2c5047a1d3c3c787a300610b1616b82c48f5b14e426647a3868a133a36dc009001a1b6a0eec5910b12077410c47a1890a02c4518479f8aba1b5a3c9c345068e002401a461980ba186401f478f8ace15a41e147718ee2100212cc25911551dde21a843101ba0de402d4629853a18a20dfc1bf00150a5614a829300b51c2e14f829d00b507460e8870a8da306dc13c402180421b42315c0210c551dd601088c48007008400142b980420ae2143c021050d002e010800a80130084004400d804200323b8c02112fd068e01081a2846300841184229804208a2110c0210441011601080448edb0084433405b8042016a0f3c02103cd075601081d4831f00840c747698ece207c2ca881c8ecf166c2cb883a8857008413c827b0376037402d40e98042179416085d90b9209e413d85db03ee0efc076842b001203a237fc02100f60024006800b006a132a35dc25d11e11ae60ef81688cc3008400689b08ca320e415987e68983127c251839907bd0a6601082988143123405086fe875700840ea851285bf0fe4200841501650a461dc81cb887219bc218810f81f20e1a076c12712c10056121817309ae056c25786af0d721aec42d86510cc212f4260822b045e00540cc8223044e0eac08781cb05be03b402e82908ecb0acc2e747638ec620fc2d8880a8ec716bc2da88088ec320dc2d788388eb7201c2da883c8eb3145c28881f7038919d6010800b0012003433a44db82e6136c260400584ca17e400243b5876a0c441c14757889e10d23a9c01306fa071a3a7c0af04791cd62b485dc870f04741c3472f81ba09fa391c4190f6113fe27f85488e2b049c08f84348e0b0d1c51745598ab2175a380c123011d1a6e13489648c970eb44da44198b321eb4325869b0f5e19cc20c87b48d3715d42cc87ad0b2a1ecc2cb85b30b5e16c43cf87b50f4a1a6c16982d10ea6158c42b837f0a220e84399469b8b3216543d985b10f4a16bc3da85b30f3e192c3d685dd13ba28cc3a985650d351a7e0928127046d192e2cc85950f66192c34dc5af0f69192e2cc85950f6611ec2d887a48c4f104c0a7460d83161322253c413094d174e09384c9098e0eec09e45d180420e041bc80dd01ca016c34f8066883316542d787b28087008427d83db0832269c24d826704ca010c2c1c9d306ce0c34461450b87260e12253c85300e90d86120824b0f1d092609182d8817710e421880f901cd01d62cb85950b320fe41fd82e70b3e01d437686f306c20ed40a7831106d202ec2ee8123027a160c1e181f503e20924052804104d6054c0b5805903c2192c1c2424980420fe418883b507f60b9c2d1859f0b2e16542cc85d100860ba400781a7086a05a41c9821d80aa117205dc0210b2a165c1fc83fb05ce01d4376859f0de60d840a78369006e0c441da85a30bd6027419581c90b3214f42e9850b00d602c4054811d0ade010c21a83790a1e10ec22e828100aa087405d85970b661f5428e87ce817702ec37085b30f3e01443e340bb8c721afc38084a70f421e743bb84070266092405d44a7894e18342d987c68c1b199c32d828f0482254c030450b878615940fb838500ae01641c982a7086a09e41c3c08d01cd0b9e01085db0c1a175a03ac1c908820fe419585970b2a16642f5850b0dc20e1c03a8627077a0b9a1c3c3fb07f20ed418883870706015c02c8395054e192c2e9850f04f21cfa325c5dd0a26048c0fa83c28a171c54285851d0d35142e2d8880485cf0fec0e485970e8a1cbc1e180a90a361c14391407583920d8422083fb0b46167c2f5832b0b2e16542cc87150dc21acc34486bf05ce14d4391872f0a160f0c1de864b0a321bac03a87350e9e203c41287f10ea3137418e840512211d3e47f874f09aa134c3fa474f895613040b681a7063a1e4a39ac7af0f5623443d1450b87f6048c08e85dd0a160a0439f43c3804200241e1472f8aca17740fa85188e47165c34d42e783920d842cb82e70d3716c43ff42e78b3207242f5836108821c54370832b05ce0cec34d47158b621e9402887de8d3700840e483fb0e0a02a4052869b07851c1635f81c90bd61664382870f09a612ec29e851111591a6e456869b0e7d1c3e3d5880f0fca21b43c247058f5e204c3f3886d0f0d1c0e3d487e310da1e0a380c80f101a204c26984ba8883111c22087fc8ba300841e1826b0166160c4db436180420fec2cf85eb0392165c2ca85990dda1bcc21c8431023a023407c843b12de117407383a106c217441b4833b066e1c0c1e145d1804217ac19581c90b2e1664173881b0a220a6c34d83bd001a1a42173c2e7104a204c37a87f486c300843a2862705361a6c1de800d04d50b9e28e82e70f56203c3f287f100a210141e584dd063a1b84344834e85cf147426982e70a3a1bd413842e78f461f7402886e10d7e12ec48a87f28393165c2ca881f105211cc40b82e70bd6179c2d087eb106e134c2e881c910120d843fc8405063a0f2c1fc832b029e0d3c2188687087602021b0c59508e60b9c2f388290ba2205c2cf85a10bd61fac41b81c910121bcc2cb86ed0b320d841b48705076a0c441fd8715086a0474046863b005e1c3c02b805901ce0a9c380470f823a18ec04683850aca177438782d10a76015407347158b420fec2ca85eb0fd6179c40b85990f66165c1c9845d070a)) (q (ReplayFast.packedGroup 6 0x10023abc4b50172038c4ee875713a20a1a25ac551046502e600683c301710ffe1bd800c843b016410e432383be0a9a0dbc43901ca06dc0d980350682087e00680e30871013e3a1876b104e1e5c10f881c805b00b41ce84b5009e0ca41ae832307f10c3e01a803107fd059e14a81bb128e059c10a829503c9013e027802d08520c3c23d847912e613bc4af88fa92e700b41ce84b5065123ae14a827c861f013c016839d09ea13ec194421f802a1f02027c82f009e00b4214890d12b1013e475802d805a0c3c10f8595009e10c2450c8a10f65256623c847d001925062368471001922863fc8799103e205c00f878a809f11ec016830f009e221a44cc59f06011b5e0e386d183e607dc2674209852606cc10443258f820acc3f4421f805a0c3c417804f826a2474486800c805b00b44ac8430805b22642ca821f0da2013c4c98135113225cc01686d7114211fc0058987096a25042cf897b03be0c94280816a930f179c49b48a1809e221a368c04f043e00b44cc88a10da2261a4ccc993026a266436b404f809e087c4ac89a4809f226410f802d0b2a013c4d88430809f11ec016821f128e013c37e895290ef179c43b49b5853610bc4bb49b1872210aa4d0c9a5085e25dc14081bb0382016c08086df134220b24d6c04f12bd269621b82750a2d2686092808e933309e40de84790015261e21884350722037402d46d793261b5a4bfc3bb077e133a0c3c8c5030e002a4bec1b702a525ee2ed85d908fe25e42b747bf80ce01a403288a28ca319443df497783860a024b9c8eb0b32226610f89590dfa226436f496180160614462c8c50015257e288890d0ae5256625a88ca92a7019c03480651185253e414881f106e1e643f587c3129b14fc12346638cc620fa1b2c79b0f6a0d943f649498f9620fa483c90d123a241a331c7db105620e43cd87ed0cc61f124a0c4e509de0c921b2c51d06c91b4e2f486d2843f12d410f493982e624e2498c46b086108ee03d83c3047524be34686d483d307a43ed49298fa20ab43f2492785661f1a48ec37f146d082610481e484af00c40198256922b0dfc51a40e180da038423e84348d0b185c23880e10869185e1bf846d086109be13786170d0907362c081cd0af92446180830504c6250a487c19d12ee0952044c0890061243628881f70a2d24262db87ce920b23bc29f89018b6e1f52477c5b70fa1230e31d85af0db521160af815281c301ac2b980e089cf16cc3ea4355836a144a193c7c705661eda0dfc1bf0a25038606c80e1064e016a045c431011610da193c99f00c90c8611b8235006206141e1408b8242022a10fc32506ba0d544618327119610dc02b838707f9039e40a84070f1100b625a80e711de0c84273830f108a00b41ce832909f6140410f88fb8b2a221a139c46d0781087e00982d1058223ec10f843901f209dc139805b03ca16640b348fd8596283a422c0e711de20bc190c30f0a2e22dc42282770872049c19048fb85a211fc00648f98376145a273c12709cd23ce005887091e311ec478876d0bad23c623d83f891df00b4475c4b5118523a645b81bb11cf144c28b837f0ae5239613b843881cf12d407348e3885214441df857291a316cc3eb4739889e016a1a8c1fd0bad0c861df800c81cf0c8401680e70852234409388c300260d4400644e780da047c494843886431ce425b40e7805a230c4658011087203e408f80e6805b12d40164113822620e2016c321005a232c28b8277086d0c8625a832109ce00b246ac83d116b16bc41d44e7919622d446884e706a210c2273c8cb09cd23460fe8510805b12d401648a190f62284218482d80120edc37e46d78dfa1b5a411c8230a7e20b245ec40107f2105c17448a38ae2067216cc06f05b12286494830f00d121c623c8867801a00241354859868200d23e9c8bd0b910a962788a02805b0c8401688cb116a0a94218402d805a0b4444387398b2a20ba2eac7c104821fa2016c02d0ba9139e27384368bab232c45a85d510b2139a2eac8cb086d139e00680090e720c9a152c47901ef003400486d6805b12dc2ca88cb086e12dc21887af00d60b1c2ea85c90b3a0a9407b802d064d022e04588a2896f1f4c4184433864a0ca400887388643219c00988a110e212dc45f88d10016038c093843312520de40e183210a26139c27b857291a307e4462c1bd02a522fe16882d3001521c6450886700260c9c465832500b20a6c2188127001604f40de82d111321404443859d10e11d163a28830917b09cc21b4899853620ba443c8871131228625a88a0916f07f40fa85129143004c19388cb00ae228244cc899107d228645088b5824e047c21948a1801e2282458c7cb1025228e07a80e69027263c3ec47af931e1f5a07dc0c9019603ec04c47878faa1f9c3d788130d061e1a450c0e7086d22662d78830911b207c3a3876f10521e643e180150f65044e3b9874b0f36208441587b502261f12443c5af1065219e25a886690d708440f248679196216623c843090a70a7c02d482581ba040413f428780b60de4143481b8a2614ac11882990e5d203e091811d0501202e0fc82da8337056c125819a8db7002c36d47f58a9e15441e147f387b622da3f8c1310266278a3eec5bf0a251b1e0fc818c8a4b012436385248e9f048414080ed03ae071a0c5c18b047a1d3c1fb89768f47) (ReplayFast.packedGroup 6 0x20e2498c8370a7e20fa48ec3a10a75235628e86f48ceb17ac2ed85d7058e0b242b1867491a7263c3e84853829a00ca327c3fb07f2053c08742918bae0a442ed449984861ec2148c2910c9d07964988499021f10c4087843882c7058c0f247d38bca176a37ec2ab0d051a162d9883a81170254045467f87720e1216cc06d05b1185e2f285d6877b0ef41dc831300d115be036806b0add126624c889e85230ef4148408d811a19fc21c8393086914de1bf87288a0b0dfc399449d8232048c065446d858e0b2431d43ed84220bfa1f0c3a108610f56169898700c90d7e1c984388437178410d4359846228f2177c2d10572019a10dc54d0bad063e1ec87f882c311ec2eb4139814a00c207ac35f019903ce11384a907d9022e048801a805f20f4017882e809f2214469402f91aa00bc44081d508a604e2017c161009e141446a8967005a022c079802f11010386256801b095500be070838101c20de401740f3811600b402788d502c203cc282408b8116013c46a81610a06180430b8359110103ce07a888081172354045853308d617c4440408b91aa1134027808b02c203cc2814139831e258a079c02d027203ca017c91d045210ac15f82290b9210ac32982ef027a23a4005882d005e086a09cc5f50fa610342e4870b027103ce01689990fa611ac2068685086a03cc24e438783761c1a045c08b105d0bc60f98151032503d614b8221042226c429b40e18dfa0a6c4d886de8117058402785050a0623541ea846d04c6010420a80f502c2013c28184150a0a23541ea8263008200b4178808b009e0584282850311aa0f5401682f11332241c48e837901c2267a178c99908a2088411482110a6e220207ac53103aa114c07a408b852e08a41518379086e022c1c380c8843705a40d2820b05e215cc429821a81eb04ec06680cb01ea225c1f08437086a232c506499b81ca01a2236c5f5027e106c4dc43d5905e23540b0804f0a0611b4440818f06b300b4385845106f20f544d086fd06b20c4c36f446d809e235423686010c2e075422989631101185e02788d50b92266c440446d91aa113430b81d50a66220406e877708da11c433081c104fd185e46a844d009e0584281802d0fa626c430b8685133f1984329888092c703744b1872e93370884299845111d2214a4b3c59d11a91f4e1eb89a080972624025898508f211f409e449d8fa612724a1c94304f524463a0807f12a5239637581a4916b077c32947d386b20fe23d7c44b07ae126a3d1c297057a244413d404f809e20f2380c52b07a91a4e0dd827e8cd712bc44180608b0f049c4cd45858e5e0374182c1f504f5084e14a82bd0609013e41788b5009e2204294802d0cd6084c1bc89a10dfa161c2c287d30f45084e294870b085628f44d6404f809e22d444082130be119ae110842911f1084e1098529048e0a7429bc1bb0e0e057c36f41b9947a002c2a881be82bf057c0dc81e48a0f098c09f830889430e0439443d98b661f221eac37905350c964c387010011091e1c08a3d12f6087a096c0dd0871013e02789bd1169013e41781610a0e22d401683d9009e17cc114859d0b9228f411083a90259013e0278880814316743d8404f82c2141c45a83d5005a0f642dd834b0aea09b42ce87b10142091c40a804f10a6049c1658a3d0cc1091e238846d0d25028645a81610a0e00b41ec859d0f6209b41ea85bb069615d42508815009e2394429404f8f2e25c440e815b0fd2209c3b5870d0f820c940278173048e14dc18f85450cca19ac32c86a9044e05641f383e501410f5622f83d5005a0f643d785f3045216742e4898f044204b609687d68f5f117c01689990f5e17c414e81bb0e0e1b7c4a3899f11ca09fc0718a148f470ae43d186de91cb0b34165866106fe153c47285148d2725ec33043cd81ca261c44b828108fa070400441678536251c1bc8294825b259c0b34049809218843498849079a04b24b3c2bd057e19821eac54f07aa0cec4b34999870226624e0c295085526de4c787ce874f0e9c25d43d98a520de41ec84510745214e215862910a517c61108776894314a422685f107b61724250849b01fa106c21a8431022a0de4114814093430de41d1498d931a04c424a40f381e60502473c0af066e00d20b0c83d02c222061d487d68147028c0184185817e22040c288e69103054405f44b3910208920b0c4b302c124b6286827e8ec31d842d788290f861fac29f876483b30a4c0ec8278864b0c9441e4915885e0c4c033482d905a21ea2acc47f0ab105862cd816089ef0b34165800a82c300b427b882f02c224b448a89a1135b22dc093866082c30a6c0e189a506f20dfc289816100b615cc06e88b712ed24b64d8892d0dbd268648a895f070210a41bc89a1135924b6072898710f610e447488b706f20dfc02d892d001126c61c083130a220ef44af49a58536070c0a9837f0a2607ec2b94999866e0c4a1bac435086203741ba805a930f039443d89d104f610e439c8105072611724bec0e30eaf27443ab49578526255c4be4757800609ea250c4a106be127a27bc82f12f628f427b847d0cc113de41784f70ead24b609189988eaf28f44bd866101c610e40a78987125a1d5a330c0090cc12666081808e93271ddc39cc44b0e71261e51e897b0172038c21c814f07f21004054842092f722dc25a4973829e)))) (q (q (q (ReplayFast.packedGroup 6 0x3cc2cb804f0b760ca415380af12a616a40c2847908fa0e6c27b8320830b12244d2818502d608741d444898ea610d421880e306fe094c05c41858386061414d8513046a0dfc0fe8572815f165c027832901e616ec13683cd01ca225c2d480af02250ca62cb80f3009e16ec0d0848906521d4c1cd850d0cf711e423e89610a7707840b5450d87f2053c218439b84da044e2d781128343165c153804e81e7013c2dd85ff0b2e03cc209895d1296097c153846704d6070c24d847908fa002c0bc884502a6143429d839b073e0682286c8b71369126e1fd86450e9a02ca233c3cd01ca225c24d847d08ce002224dc0e5112e0fec43d874d12de1d4c32983c281e7013c2cb85bb12c6111c0798045054e143433d84030b5e126c410467b801e0ca43a9867b075211e423e8349112919ee0e1825f122205ec27b884508f21dda286c95309120f3407288970b52169405787030dd61ae438340af815e0b2c166807b04710a9e2dd83810f521d4c389843712b203740e0851903fa09e40f1c1e3054d12264a983cd01ca225c1a483f907fa11f41e18467838222dc383820183c61ed2079c04f0b76165c4b1841704d2080407983290a3616bc41588210dea1fea194c1c30536144c1bf814f0ae607f44da83f884030e043d487530e2610dc09a895912b603f406383f70e560e7c19440f38e02254a027c597009e16544b1881f0fd620a43d98711107e1dbc3a388370f8a1e6426989310496044428d81970f16024c20380f30ff207463d481d10386269414d851302d60dfc45a857283a3104c4a984a70a1a0b2c1e64197935602ac130898508f213dc365404f8b2e06543ea859512c617fc40f87eb10521ecc388883f0ede1d1c41b878b09a624c4049824d080e04cc07987f90286252c33d86a50d9e1b9c12f89950ec2065c234846705660804424804f0c4e07443d140f387960f2428f852109121a5c32d80f28fe304f411c47ed806200cc11c47d5832a02d413485950bfe207c3f588290e2220fc3b78747106e252c26989310ff2258c03ec31d080a0f2c1e4851f0a42122434b868906a600ec03e83e88e03029407283fd112e0d2214cc1c30faa206c2a7800b01c609fc38082988fcf039416d8009105a09ec2c18a3c8fab15440e0881a8f8b253c41f47b58a76247443147a98702241c4d8890d11c61bb237bc4d90ded1e8e146862085d727440e34201855e0804175479b87960fc42c0461981ba0a02247c2d30bb5122635286cf0b0208041c4846908ce21244c683f087131b9c36786a50926173c1718580809f0934269857d0afe1224100804e809304cc1c480488223273447f404f8266024c027848f0c6e02dc05e81110c31050e34b86390cb6050a3c6c2d307a90bbe17780e510e50f56071897700d612041ea87878702087a177c56503820bbc1c0851888ff11fc519837f0ac6215421c821d123a09dc28a4753843a24723a7c2d10aca08ca2b6c0ed13a215b404745858116088a096c37f025a0d620a2c97b0a5a08c43bb896f0b0903f60a280fd0b091c6e3f687c504820a3c410882b0f3620cc38d851b12f51d3603580e3086a10e41c9896f043a117413f8103064a1d341c28013038d1d361c081c300c91c0e0d681a903de064a347c4fd04e116462c8893b0b15107e163868e84cf099c20f89a68de726a4070469b812a0faa33fc52102ba12b233ac40b10fd19c6007880c8a1b11f4438407780ee14320c5c2d50315102609384088c5715740b08025114e175c242862a8c9f15742f485d708de11d42ec81270c5704f4267819d03ea146445b83950769050e12681428093260c024432581ca0c92313c24d0ce1174610587a28a1b005c3f8418b8ad2062a204c06b0e9d094e28685d0808717e4021407588e601d2003c409000d02de20380b6839711ec0e540e9852e03a2025c25300950bbe2b282ee81ff11ac07f45f780de1d4a2c1c1e30c5515ae131856a8ab304bc24745478a82212215ac2b50a8e173a293c527147902ee2ca80ba855b0ab43ea44e787f6189c20044a788260fec47383f8855b1f9c15687868937268441c43db8f1a1ed434187ec87b31ea441043b38b260ecc1ee40bb8b2e02ea173c5d70bb615642ad830685b314e40d54291883e1a6a138c2690b59014e48680530a2d045e16c85dc817702ec08b80ff102503062fb83db018216b20a0c5990f65045e05d8975081e0fec2d9811681ff103c1fd80ff12e9045e3a680ff8bd20b9a060c0c10946126c07f8117028103062fb83db0fe6126c0608582817722c40e488b104e217ac05d85b30cea0a42138c271039222c2138c599017622c4253864f082e1c3c45880bb094e193c20b82710e06139c46a83d8860f104c05c811f024625cc21c40bb916220442ad86730bce15642ed80bb023e048c21c8435072619fc188866e8177002400680bb0cfe015c1c9830686d3107c02086ed0de60da24b1c8170b5e20624a6c7ed0f6a21b43c64309929a0c2422e494d87422532184c10501fe0c224a6c3990b25203605786ca8ca319443c347e3929a258a3d4c7b50ff61e6c00f878c8f071f8c3e787a9104220343c182ad0d0526863da87fb0fda20643c6831d0796024c099860e92470c74491499f8ff60f2440c49678786002407d43a9886a10c40a788bc86cb258c409874d07520d9441049639202) (ReplayFast.packedGroup 6 0x230c15e820b038208cc13c89c1050214e414182fb06f2256c0d3829112be0554174851b07fa0cac0bc84470b7a1b84359817f0b5e20aa0bfc5af107219344104179905220fc3b488370c4a05fa0b3c14308fa11e42cb80490b2a09940a28005042e13f40578417008a06ac0d6813d079a214a0a2c47d08f2258c4618179057a08cc0a289b4828716540b38143110d059e2cb80490b2a099403f84130a0219144d383fb06d20ba43ab82bf057a230a0a1c0490b2a099403f83a9028602fe2cb8049017e12240e1829b02ce144c1bf82bd0ae505fe3d987c30f1605ee12288f682f3258c46182bd03820f344a9838110c214640a2c51b0a7a05142d78839133e20820a2c81f106e0f243fc41438bf2085c27e8308822701b403580e300ca087c0e3839311d502fe376807f00920ea43a989b112a602961e680e5057e0af444b80b8811b117406e843909ce0e04018407f80920aec2ca825b115602c411a807f08f208ec29c8233110d01fe03f80490576165412d8235110e270402c83790eee0e8414d80be80ff012412d88ab01620aec3a082350226068403f807b04ae0dec1a08439086203742ca845d07320e741d083c10e56122c2fc821709fa164a024c0490b2a22c2027c0ab04c21fc44c2404b8fb21fac3cc89390f85012602580490b2a10642cc8597011a013c23c847d014a050c41f40a584da15d42d787eb06c20292027c5950b32013c209804b028a221a046c5950b32012c0278413110e0234153814482b30c1413f40af870225642a88a18814b20a438887b30fd61e643b787c3111a207c0b9831f13ee1994358865911fe26740ac8522809f01240258595083216642cb80a5110e09b4027817f08f211f405781438e361b6a057c26d0b5e013a052c0490096065c05288330b32165c2ca85af114102962cc859502fe11e423e808d054e256400580090b521fb2046c2cb0969013e40f87f9063a2232024c04b015e16640248819014a1654056883f009e253423c847d011902960248819009602bc2cc859502860e6a024c04911f50236209859904d201044b3820d01fa13fc4aa80cd03e602944128098809f16542098599011a19141fc83fb04d21d3419b80a5078609ac106817909fd012602580af082616641a58597032a165420c80ad0286013c0a2847d0b5e1e2c3f587c300920acc0e181b90c4e08c4141872e828b051432283fb0e9a0f0a0a1c59508261664134804102860514322874d12cd050e020847908fa259c25a820d027a13fa056c41304be044c0bd81a10c8a02c41e140498aea20a4388878b0f66207c3f587c30ede1d1c20382b30286189c35286e705060a2c14680ad08be0ad42e78545009102b61fd80f3061e02b41e687e703ea1c1a057c59900961654057883f1032165c410882b0ff61bd428d883302fe25ec51e847d0db502be2cc80ae831f22f421c40af831e165c0258595110e13f42ca841902fe11e423e823903d209a402785af015d08e62d7882883d316bc3b487eb0f861fe431d84d5063a12d40e0820d12f604f411881a70e5e0554141866a82ff05140bf40af815e15d4388878b0f66207c3f587c30ff21dbc0f480930566135418e84450892189c14585230c0d07a6388878b0f66207c3f587c30ff21dbc049831d02660acc26a89170c1e189c34c83c705160a3443785230955063e025825f034216542cc811302fe221a0bdc11304be224420084e7046e05ec21c82cd027a039442c411384be068408982a682ff04b43a680b88227097c0d0832081f70fe41fd80f30676119a057c405080e1df203ec3f907f6053c057404f8b5e205a025c07d0096013c07d807d0096013c2cb83d9136e263c46987910fc61eda07dc5950cc501f6025804f0176117c03e84130b32063c32881e904721b9c31c865b0cce1afc15685970f06044c11f80fb1295044e0bf871706560ff404e8113045a0adc49341e98fb607a41ed8818855b1f343f087810f4e0a144674239920a16dc19385ce831f257407dc5950bfd01f602785951292165402780bb08be012c03e859712c606540c78599121219440bf84dd01f501f62ff8195016a105c13485970b5a258c268807d129105fe24d87e481f705fc2db853f0f921f3c3db8405063a0f2c3b2838907921ba4344851f0a421aa407d835280fb01f40bfc5b70f8d01f647789010b6e01f207dc077092501f629f86f90e4e1d543e4807d0f9d012e02785950bfe03ec0bf85991026012c387859706c9012e20980ab04c2012c1fe835b0b5905fe11c841701f6013c05d845f0b3205fa11cc0fb008e013c05d845f0b32012c0bfc597055903ee2ca85ff009e02ec23e847904be165c19488c3110e05fc11c80ab008a08d40fa81f103fa22dc28c81a503c210bc3da404b809602ac130867101f50f664c787c6855b0ab41ec8818855b1e0c156898f0f9a1f1c3e487910cea1dea24dc9290f0a1eac34187d088cf0ba41fac4390a1610d21cdc94d107d02361fd8645011a126a027c04f11f50ca612f894a864311e423e83f500f62242153c47908fa23ca0d0c2cb0d390616120822c82271e743dc87bd016e1de2079c3f907f60c44057c2e90871013e2cc80f30b2e013c2dd826d015e104c23381a112a6061408941d1934a194c0ef816a830b104c0e887530cf60fec3228431086a02c412983c2815f)) (q (ReplayFast.packedGroup 6 0x11427480890092004c463800b01c60fd2024c003008a00c402480898a96264c03ac1bb0a5a144a022c595008a221a024c0490f1e25d2022c0310006011404484ef0b2a01d44c9859f0b4a130408c800b030e0784011407580ea02b2044c045038600c42ca80031326015404480f701c609fc0f381df02a613144ba408980ea02940f08186808b000c04484ef09ca00c42ca814313260f7c0228111015e130c4ba411190f60e1c0048583004502be12a83810e6501164c980550b3216540358045015e019419281190136167c20e84a2811300c42ca80030286264c2cc8055011201ac02280af00ca0c94091809b082e227a044c0f7130e0294019852f070200342b0873280930394024887a8063000c01884e90aaa0222046c05712d902260188595011a000c2748088820b087422e81c7020a1c1a07dc37f022100c62ca803101f6221a088c55f10f103ee001859712d20dfc3a9843080930d7c4854031811a00c402482bf057a002a024c595000603ec27284f10062044400980030b3201240c3816b00b2087446e4111800603ec27284f10062165400185990092002c0c3853b004503ee04685950006022607b82bf009316643a64031811a000c02482bf057a03dc01888a28093000c0248031011a030404480e301ca04f43c784ce8113000c2cc808d009200c40608595087210d41c9821d12de0e1447e831101660222018c00309ca165404680fb01ca09dc01887130ea6218207dc00309ca16540468439086a0e4c1c0875308ba22dc0818325006101262ca808d000603dc2cc804881ef010c09e876d099103060fe8570816707e4267408d800602342748555016603ec2fc8595130e000c27480c1006603dc10e81130086003419c820f0aae1642059c00309d202cc07dc8c712fa002a059c595130e000c27480c1006603dc0598311043e10e42ab80dd099211740f783a107321632019c033006a133207bc431086a038c0218311006903064c380a50a9608c412a80dd111d02ce2ca821d000613a426684c70aae14e40e380e30b3225bc13e408d800602342ca8987018201b41a383f90802105c059825b046a165c2d281890dda0ef426340c18b2a165c4438987000603043a984310e26142415c803081e70d0c427408d8006165c0468595130e1d4c37680f700da0d1c4b483f9080203cc20b80b30b4a237a07bc0030b2a261c2cb86ed011a1d4c06080f30b321d344b786fb114503ce10e87bf0f1e0c4c1c9845d0dae05c2060c98700ea008c05dc00d001600c2046c87b086210d4046834701760ee445e88e10061023643d84350b32165406e80e30182228c04682790646061c3c783f90b4a02e2060c43501ba038c218887b0e260de4018842b0646061a05dc06f00da0ffc21840a5930e01d4011800d001600d405240b9899a131c0fd8570815b0ae42b0800a814b1eb448740898ae20a92021c4cd0a72131a001c04301fe000a03ec8bf01ed010e001804308d602ea021c5970b321654001846b081e25d41fd80ad011217ec03e864500861ebc1e182bd01e501f623583fb015a14340a7844b0e720a540db827905760af403e80b9027e0ebc2514089800611ac20783fb0b2e04b404484fb01810226001840f08d604b432283fb015a0f0c05285970b321654044880b142a07c40a280fb022214041348548828b050c4c988e90e6601540f18144811311ac04440ad81c6048c3ab40a58b32165425380ad016213dc4b08165014a09e2096c00308d625d40a7843901c6103c2868739036e113c1fd859502c204b44434161800611ac4ba814f0872038c207850d0e7216540b0876d0e52221a0b0c59508d61664044c089110d03ce14a8757130e058413c80e301ba122c29a80f282c3050c4e0414584a60562044c1430eae261c06e842b0112078c19189a512a5050e02c844b0eed04b63fa82310a2903ce375805b12ae08244a980f3118504464198745104616bc414881f106e1fac3d981110f3103ce1e9833507fe09ca05fc6b5123502be2388074814b059430c8322811b21ec0de81b306ea019a044c3810e261ce42c188f880ff14744664075808a038c4c3897700c90116035806d0f0d000e001847b0176276c2ca8599008a01242f382e711e2176a022c47b0b2a01d403f85a102c2176c16882cf0eda0114183407f80da21f416983d50add0126036874c808b0ee40c740058bf20994002821709fa105c2c8804505b1000e2ca88b10b2a000c4434031806a00c420040038b2a01fc0248003082602fc133808908f211f4057808d014a09aa044c3fb0c8a03cc17480890eae003c15f80b2817f000c20985950286012405f847908fa02342cc859711860af40e08233138214e402c837902d6145c462839f133209aa05fc41307f20fec19d83370112070c40785990b2e230c15e81d1046607640b5897881130c3c04483cd057a0c92001c595028601fc0248597017e000c23c847d015e02342cc801f014b002c15e84b4803f09ac20b801e811b11f423c83cd057a002200fc6810d921a4437286a1003e1aaa001c3a9043a0294046801303860a64096816b0692054c45e819100060562046c08d06f214ac0c78247006902fe2ca8597009205142ca80be811b02341d441438b321654443814308fa11e42cb80490b2a099403f8167082614044a589a712c6) (ReplayFast.packedGroup 6 0x18242464035879600d20a2c1c304fd011616482c70015010e0228042826b157409a831a8287157c2b0800a80d30afc005406788020fec19f842080cb01940348067001504f63ff84df0f2904d618a8518823701044c480ab0d76046c0a34105890a120c005410185ae002a03dc5eb083e1b8c2f78008806b04cc2058494801b10f4445400b8cc2002608085a5020a002c0068009006a01ec2668002820b1d7c2ca85b10c750406005886680ab01540dd83aa81ff02f41f440fd88260cfc27783f9008a010c09283fc81f71d740078772817b1fe418e881e807300e405e40cf8a3e21a205dc32d065e212a058c441101210f440b40a1835606a4108816880eb098c02080fb0355012609d8964805f003c017403180de01ac10581ab027a0bfa016c5950ec5003e00780ff001e11bc417802d0ac60dfc01880490bad00b603a800f08de00b44174075801e178c41d88d1105e0bbc03a408d8a5a074c2c5402d9232003c237889d005a02ec091811f113e19bc21c840d029d0126007846f03c900c61bf8563001e11bc43c8993087212844cd402d86a22272007c0490b2e012423d8003014215742eb85eb12a200b404680050062003c4eb8249086a0fec05885ab099102c610e8753062a144a007c10506fe25a41f0800e814301240468005096d02362ca8049811a1f5c342808d0fae205423d85bb105e086c41a80491466158c1bf86e3112e215c2ce82a90c2e072c06785c50f621fa4195833b0a2a0a143b487f7035e09bc3a84049905e023440a803108f6198405081050b360b5c4a2853d016219bc195882711721fa410d87d71082012408c87890b3a0b1411b87b102da08fc1428093096612fa024c2d70091028633087d70f82028433780a902461e243e9859d0fd21bf43d840a18b361f043eb87750fd20aac19580fd104e198410d8835103a2104080853d09761b0c34687510fee046405041018cc204044a240fd81fa1982096c7a105890236018847b011a04b4417813500e904b60468031105e01d42b1837f112e28cc23f887901ba039413b812d0dbd0236018847b011a20ba09ac5630a4e2492096c23110c1012602485da823302a44fe40498b82012207ec95101fa18aa05dc0090175045e2dd87688227221432c858507d103ce2a180f2822305440c6410592a2157416b819c8203175c07ec5c10e29023607e866105a6277404640fd8ac6175c1bf88550be217140dd851481f715ac0a6819281e705dc25e40c180ee0d4a05cc8350e921e5a059c835006700cc3fb40a58fee0c7440e4031814a000c23d800500d615a439a85d705aa0b1c2cf8030814b11ec05282c70bba159441740a5814a20ec23d80b305a22342059c5db0bba156c30140a18f121a0c05040a588f620bc2b280a5128902be2df88b68137004404d40ad86561d42052c5d703ea1f7204dc33705bd023e2788012811b0b4c2ee40898baa1ec203ec26312d501d63c6866080931c4c21a8349023a19ba018c5dd006203da019c4dd103900c62b38116805b154c408401f851e01441208846802715840c0400f8abe1412002c005001e1204169897c801f001423d8013000a000c016800f003e00c4005859f114900c600184e50026003c0018005005a00c4006879f033900c600280030ace01a407989210dd9003e0018005005a003c072887b001210e42b3837f06e22484082402d85a21cd200fc01f0016000c0028567068e131a00fc005000600cc00f80f70e6a003200fc5670686131a009c0050006193c2f4846f0da62294168807c800b00c423e8003006200b42748045000a231c00540058026000c01684e90bf200c4022804300ea165c19f8005068a03dc2cc80b90092007a03ac04500ea002c05240758aae083c460860b092e084a016c03108fa23ec2ca8031000600b4272811900ea03ec0054075800600c400988fb0b2a00b4272811911861654272811909e225fc1db83bf12d214dc0c685190e7a1ed415d825b04ea2262016c04501ee010c1a283f3079a09ac2cb81190015004e0188003005a13a42ca804500ea004c463800b08e2038c09380ed12ee16644b7808d11b501d60018031005a13a402285950b3202242a5899100ea0a1c06e808f08e2044a047c0f7015a1bfa044c003006200b420484e9008a03dc04480330012012602488ae811313a40228011015d01161dd83bf098d00b62ca8031005a0114071812712ee221a022c00300620114016859700160464443402d80061664022803101121394060808f0232230c071811100ca0e0409a87530a2200b4261872a811f0304001808909ca00c429a802d0812000c27784f1008e16640228031114602cc1f9878f07ee039404785a701fa056408080cb013502ce05980028183000c04484e5008a00c444380c10233008c2b081c10a3210bc1008158818311c446140b3808a00c436880b3115e245414040b3818202ca057c78f008502260228003015e022402180f7079a1e3a044c0af0112000c2cc803101c6044e093811100660e0409a896f04f5044609281270ad902e63c98042815f011400180b9015e01ac02480f7115e1e3a057c003008a00c445180e3024e0bac14040ad8ac2070428c88af070200d2052c47112820024019408988d600c2024c1f303ee1322022c4790063000c0188045068e25d2022c0310006))) (q (q (ReplayFast.packedGroup 6 0x5fc1a788310a3614f4195831b12a206b4363408f8d4a1a5c2cb80fe80f701ec418408d8122025407c407f925e0d4a024c2630091018e08a811d019500b60d481db0355007e4c0802d100601ec00f4051876e03ca00fc02d08e616ec058801f0fbe018c40285970ffe147437080510831007e03188050b2e1ffc28e807f003e1e544e7841880c7200c00f87950b321e9404687df0496165c3ff815b0b2a202401685e70a9a19cc2ec85b3034224dc0b282cf07621eec0ee806309d2195c400885b03190236016807b100501fe2cb801f027a201401687950ffe179c26884d70246200200fc595003e066c058401f83021ff409a877f003e25743f78405131620242cb87ff082e1a3c046807e803f007c40285e713161d8a00fc98b101206043fe81350efe165c3ff851d011e20042d786f503d21fbc2f587df0832014437086b30c9a246c045801f02361eea047c08f1005066e239819a826b04d420c407f900a01fc4004135826a101c3fe818188e616540cd4135816a1654404813503020a0c14481a1036a11cc0f141b584ca066c2f582c112860c0a0cdc1e3101106062ca8809026a06d412287bb0b2a066c3b185eb030106d60498888826b02d42d781e908e604d43fe4197845221aa0c6c17310ca27dc154887703d1051e1e5814711b100fe01f883082a319540a8410185aa04020c4c79709321f0207cc0c30055000e00180f903ad033e07c80ce829f000c07c814e8177000c07c80ba82a303e400184b0822f000c07c885e822703e40018112821f000c07c879a81fb03e410340fb81f21492076c00301f20fc2045c0f90006022a070c0f90006038200ac0f90006005200dc00301f2006a03cc00300f1000600180008187000c30240a3800603e4424406b800603e4316405d81f2000c02e404781f2188a021c0f90c4100ae07c861e805303e4426401389e6004a001c0030e85009e279833f082a010a001c0030e7601ac38e80030e7603f439685970e6e138401387190b321c84127845b0c921ac4502402780061cec02380fd0e5a165c39b802b004e00a402784170b321c94390808d0e3a090c270815b0c8d0236278827080d7023c0cd40038e8612e400187310b2a01aa036c5d90bae22dc082404780da011c3a5406d801e177c398806b8b621d1a023c5af0b2a1d1a022c2d304f609e4017894701be035c0ea851101da176c2f1854d0376016c08e806b00da1704022830d0ee101161d1835707c500be0e181bb01be035c1bb805a800f17cc2948007005e03ec2e480450a22145c0b881ed044206e40e58197021e0d5a022c5950a5201143ad85f30a52001c01780fb0b9208842298359036a06e42148215001622ec1ab40078be614a4046854b0a22011c2e48393000e25a4110844d07ba26ea003c5290a9614442f980470b920e4c2ca808d036e1e5c28987f7022e16743d883b5099e001c0a881f30f120634161866106fa0eb405189bb04b20c52023c08d0a9614a428881b7008e16543cb85130fee045c2f9859d0f620a5c11482a105460dcc1c7858f041e0bd417b8007038a002c3c480730152030a017c5950be614a407d85c903da00bc2288221089a06220f6c5950a5201143ad41b98be6165401789af044102362a5808c81f7165407d80f7107903ee294804481ef165414b8880811b17cc27585290dde0232047c595000a00fe04784f10aba041431585a101ed005e07c8017071600fa07cc0fb01f216bc3b740fb8ed603ec0dc41238aa6048a07dc5b101f50196032805a837316543b740f98b2a1daa046c54b0a52144c288858b0b1202340f683ad071e0864005822900b6172407c8875037107be0f4883c83d70f14230848c833b11940ce41b58aa2144c0da8286800b1d8c00288b083d3190c0f3c5bb03c7078c3e541e584f20b34165800a83c700143b141e1824618340f585a305ae1a7c2ee41238bb2174c2eb40f7898e0d1c1fd85dd024603da0efc4f3119107662eb85d905a204120ebc5430a8d074e2ec85d705a205e20e8c19b105d072e15f86d8838f13b40c184ca837b263c0d0404387fa0fe40548042808b17b42a685d90bae14441db80448373152c4df808d062906de27682170dde16342fe864a8367011408285da8103101426e831d0a42080c04086cd0db906860d081b3001e1cfa0d9c7cb034106c60d8814a835b0544289411b84ba105408d41a18fb216543eb403980720faa0c7c817079620da093c4e1031d03ce2ae812681cb134c33f40db89a603ca032c0db00c9037e06f8064812f025c032409981ca0192008c0110131067621e8558826b1f7c436877e801317ac20f85d70bb6158c16480088027004c005855f03d5049e3948134809f098420b89891086013c3a0819c809f105c42183471312049c027419d8f1e0fdc22b419b8336003c47d419b8b2a22b44184197842a075c2c341938ac6159400540358d2a00d20c8c4550451063e33486c10c221994358817309b6056c0cd834d1365062610a83b2809b17ac0264187827e106c25241818dc61974499800a82f311d40bc417f89c61c220bcc477001505c62a78551001501c6125807082d7134c2a083a70af905a628983b90a2d059e2898519072a0e0a0b2c5d70bb224dc093800a82c30b2c509415384fe09e408f82da829f1ac444286f2829b0b4c168800a828f) (ReplayFast.packedGroup 6 0x172414b81a103a216e40c14069800a05f405b800f000200dc37883cf00d204dc005890d03a101a6000800502fa02dc00780370de2016411f806903a2172414b805900ae010402985170eb20bc403980f5035101a6002817d016e003c00080370de2172414b8065808208fc27981d100a6145c18a81a8806f17d40b88191030e0f5c114400181be000407580b7082202dc0078005027e17d40be8171032208a414b82a1054608fc24f81db071e0f440e8890d0eb2002c0398125018d000603481ef0002037c2da803703a200142da81b30356016c00781c70096013e0dd88f9009e06b44754037890e000406f800f016e05f4002823f03a2008c0e3803707c617242cd82290306007c0bf83a3024210ca01bc5c3038e00dc1058561015e0d5448682ff030604ec02d4037801604dc01b81b9036900de09080d9023e05fc1f6810680470a5c0ef80230abe013c038400180d207bc06f85bb0246049c3918141001e02dc05a812d02fa0654002823f022a00dc2fa80eb0b6e068414b807f03a2194c000843d037205fc0da818d0ae60192000c405079614fc16e80bb00021bdc35281ff11ea125422f8463025605fc17f818d009d01fe20284d90b761c8c0a0800f016e02d4096817d032a001416e843b03a2000435288f508c606cc0d5805b0376058c046810102aa248a000c53f09b20f2c05d81cd0dee03dc20286970d121afc05089a90c5e025403f80ef062e00041a940bb880a14fc26c86cf0daa1a5c35f86a9135223d423480ba81ef101429f84d911b2051c36784690d2e1afc4d480ba81431a5c20283ea80ff03f406d80fa806f01a40f780df000a03dc03481ef0096049c091800502fa02dc00780df02e203ac1e585c9087601a40f781150a7e136411f859b0222029420281d103c2013c0b482f103861bac0d380a103fe00dc03f808883c3049c09180eb07960c0c180812b03fe1254304808882ef16e40d04085820a02144fc40bb8c5e12f425d81770175058e10882930376058a0efc023014e14440c681890306013c00582950011071e2af81de8347041c28841718bea141c2e482110345041e0c1805a81ab038c0b88064801f003c05bc12d038e1c8a034c00501be008603481d0801f0744002802100d2003c0104011882a2594008807c804300140f7802101a9025e1fb81b4804316dc2da81d103420754010813b036603740a28107012e062400f4071816e002a007c00f00e1066e0c6817e825301b40e84075830605fa031c0a9026e1274031819b0251004603980108063105403e80a9008200c403a800b0422094419d805b072e0d9a066c415019a256c00f88cb0de20d8a0efc18d0a21077620a896483b717d40d184a483b3037400f41d78e1609ea0e5c18f02fd072604c81b4838f091408e41c581d623b409e403b93120fec08c803a816f038c13d406781d60474033809d016d06e60cd818b001503e607c83fc80cb029c03240b18bc202c20dbc42308b1007e21b801e836b10d400f40998132007a0d9c453003d06b6216801e81b3036400f40dd81ba007a071c0e3003d06ae228801e833711f400f419788d6007a0c7c44d003d06361bf801e831711e400f41898702007a0c1c379003d044e0898888822f13844f0408d80b2065a00cc0190119007600e8116830310f449a402f838600ba016c04109e600b20bfc431003d00b60c181df005a28b449e4089824e03ac08a86f702450016002808882fb00140c440b9800a02e2033c00500cd02ce00280b281cf001407340a5800a0292019c005006505ee00285d482cf00140be4165800a25c20a9c0050f2d0506002870c827b00143f44135800a1802096c0050f81049e0028834824700143fb411d800a1e2208ac005104d044600285028203001440e40ff800a210207cc33b020208f2075c005102901b6002806d1076003e00785b1003d01b629485e100d9037e00280df003e16c441d406580ca144a06fc00f01ab01c42d781ee80e3001441d405180e20142065c00f003d02f632985170a26054c1dc81e48137064c28840698bca1b8c20f81b28077026c09c4029805208ba000c03b0002186a032c511005f07040dd802f00160dcc2fb8064809f0af4034401f803e201a002c04f000902c631885531126071c1dd8100811f05dc157822a810b15940824011802204e203dc15b02f501b62a6806c80e3062c082405180e201442ee40718ace15a4096800a80a31c14080404f83ce003c2d8801e809b021407580d4809716dc0d04035887a00d449a40058b2a001201fc9b307ca01c2004c0df04f5001600280090391009626986bd0d9a12ec317816b00020cca004c03f00120094418855d03c2003c2ae84c9098e0cf419c816703e60442012c00909de0722004c0090cfa002403d802510521fac2f387f908e6204433b85d903b2041408081f10f86164427e84f50f32012c40f8127028100962f384e9024500260658829106e1fe40048597103e137423988170f16102c0c7800f016203fc05e86990d16265c0474009906e1fe42398817001e013c3f585eb0162101406588290b2e207c07f86990d161d44418832b00121574012804d00a211b2065c4b90391013e0e4804f011f00fc3cc404f8ff211cc40b8405001e02c441b818f032a138c047848d08be013c2cb80ff017a1a64489868b123e)) (q (ReplayFast.packedGroup 6 0xfbc1b68091010600a2002c11501d6101409180e7027a1c8c3588005023600fc0a94005822a1c8c35880e50cb2221420281230806032c21e8141025a000401681d1000a26742dc81530342010400986a50d4e1ab433386bf1226185400680630a8205ac25d862f132a0cc400c83ef0952089a006c659133a18f421e84650562003446b822d0456033c2bb810d013e05d406184bb0616109a009c0cb0e4616e432c899d005a1ac4072863d087a004c0318079074a11842a08491029a006c112809101c2147c067863f002d006e095872305060b9417089470b0200ec36781050cce07040c2827d013a256c062401780c208940ab804d00320dbc21340138cb2267406581090326003428d80a7010a00ea006c6b1095a246c070808b013e034c0434009824e10140918101027a00dc013833f02a602e40ad8205000a19240cc816d06360742002c15b0d62196411383e5095d000e00781290202001408a800f019601b4075843d027a1674391812701fe002400d800302ca09340a9811d001a1a1c351811b02460f2c02f8494801b003c2ce8723027a000c126811d02ca054c065810100da03ac002812701fe002444281810236048a001c00f01961674391813d020201b40758005024e03fc004843d0026192433c86a30d9a01cc0758127019610f40f5813d033a045400d814101da005c00680470086047430e8003021e022401e811b02a6056c0cf401b8a3e0c7c05f8052802f03940ae828b1255003621e81330126003401a8039039e056c00b4013801e032c2ce8723027a040403680eb000a049c07f8009087a221432c807113520fa40a7801b0a3607441118283050a068445489c7008a00bc04d4009822a10f40a0812d000200b403980090d4606740f5805d002200ac03186b500a50046072888300c90026039802d02821ac44428113029e03944d483e9050a033c00e801b0c8205d40d84005801e01b4075813d0b3a1c8c25c8009002200040b2824d02a604740588005003e0742004c00f00da167439180090252003a004c0090c6e199435186cd00a2049c06580eb087a04f40398013006602e4013811d00ce117c0e24073812a0a344444013825a03ac09380cb087a07ac0ce801280bf0c7408b83cb01020302009c4b9020205042e581d10aba05444ca810f00be048c02e89a3055e22ca004c0cb01d610f4080813d110a01c40c089a907d2048c028810100361964358812d00ca018400e8283050a05240d08073095a134405c81d10aba004c26382d306720022039c51b03a2157428981af029605b40b784c909e6054a036c00f00b3032c0e8805902ed01960ae828b00c101662f1874f03a605e42478192803f01b409380cb087a040409180a5016606041e580810d32221434b868b0d461d441a98495065601dc079851f06d60e32007c06503de007c0e8800f00e6012a007c1ef0096007c0e88529001e074400f852901aa01640eb88b71135016629480d50e161a4c02c40738a520354039800f8356003a039c1610e1609ec13f82cd0376002c02d818d0366076202cc055036a06cc02d401f83de16d40de801f03a200c409a804900e61c2c02c81b303b214242e440738a62060c02a818b12bd016638581d103aa01ca02ac1ab00e9007e2cd81d1024e00c4075813d026a07bc080859d003e1c8c37386390d1216d402a8561028606e403380a9023210040568122803f074403e8031026a07bc02c85cf0b6e0aa40d085b500aa15842af800b01c609ec140870b0a1e06ac00f405983a200c4075813503de117c23185b700aa068402c81b303560754385807380e6016a03ec03103de04d40e8853d00ab16d42db81a100aa01f2024c055009206cc14f80dd036a05640dc407d809206cc14f80dd03b224b42e44073837602f2038c4430d3501a6481822c807f056c01f4037827a09340bd8165006e0472031c0a300ba010c067831f123500de0028152806307bc0e885b50b6e0684031818f006200dc0cb81b50336062414e81bb01c6002c04c827903fa06fa031c5330b6a00da02fc0ed019e15fa02cc5610abe015e00580e30369014e18f843e809307540d14037832e063c0e5818303121c2c02d81c901ba0512018c197039500b606d8851011d0046391823f0002092c0b3805e801f060c06a801e800b09740164001800a00040e8800701bd000606f80b702fa00040078005047e00dc018822900a6015c2e485e503de07442da84150082004409d804900fa03344ad809680231054013804100b6004410882f300d2057c02c85170192062409c4057806200140be80b7001e000411f806300ae07ba031c037019606dc09d810303b9015e2da817d006206cc02d8005047e02dc00080410422014c0138069082a018c00780050b9607440de805702d2002a037c169009d015e0d9805b00de013a029c5bb0ecd00c605b800102fa009c00280530bca07bc05b817d000208fc01884f900ae010400882f305fa01a44ff804a80d30bc4472405992b609ec0de4031800a014c02c805702fa02dc0008041047e166c42e82f905fa00c2029c0530356015c0bb8005001e03a4032c5b503dd014e002800f0b920a5c02c805702fa02dc0008041047e01a41c8806503a2014c28b875905e201cc0d481a506ba0bdc4b2406582fa02dc007806480d3003c03483a3000a) (ReplayFast.packedGroup 4 0x37c0e88001000e000a000c59d000201640184001800600840e8859b000207bc0de85b500150006391800502a604040ad81ef01d6049c0a0800305ba16ec000812d131e002408a8173002a24fc35e86c30d8a1ac432c86a90cda039403d822710ca08bc04a83e507ce1734085400983de06f42da8008800b07bc2da80050095002e00182bb0e3e18a44ff81c1005e038c06e800b03aa016c28883bf00a900160018297001a001432981b90336015a002c00d000616fc0ea85d1000a07640c6800a801b000c0d981ab03aa016c0dd806e8013000c00481b30356171c02d81c7009d002600180230b7e00140a18048800b000c14b82bf0b9209ec06b81d48007166c007859d00da000c09480eb080a048c20380e70806040409e8723024e002407f80050c92003408d80ab02a605940ad8205033205b407c400d8d4619e408a80cb087a0504391812d000200340988095051a2674176865f0c2603c41f7842501a20c64248857b0af20092006c011005a1b3435e86a30cca032c21e8141002601e400684610a82124425d858105c60cac03440138d7a1a8c33c8665087a119409782b111ae124411685790af6043404f84bb004a038418586af0c66109a006c43d00c601e4051805d00d61adc3598043019e18d4309831f071a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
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
  intro h42 h53 h58 h60 h61 h64 h106 h107 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4134,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1172,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3315⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R Z1480 u89 89) u125 125),Z2424,Z3620⟩,⟨(R u70 Z676 70),Z1635,Z2693,Z3922⟩,⟨Z931,Z1895,(R Z2884 u64 64),Z4024⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4152,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1269,(R Z2275 u106 106),Z3373⟩,⟨(R Z496 u43 43),Z1522,Z2485,Z3735⟩,⟨(R u71 Z727 71),(R Z1741 u106 106),Z2766,Z3947⟩,⟨Z991,(R u70 Z1951 70),(R u122 Z3090 122),Z4050⟩⟩,⟨⟨Z187,Z1376,(R u42 Z2335 42),Z3456⟩,⟨Z570,Z1564,(R (R Z2618 u49 49) u59 59),Z3789⟩,⟨Z786,(R u107 Z1783 107),Z2812,Z3972⟩,⟨Z1045,Z2005,(R u122 Z3196 122),(R Z4074 u60 60)⟩⟩,⟨⟨(R u71 Z302 71),Z1411,Z2384,Z3570⟩,⟨Z619,Z1590,Z2663,Z3876⟩,⟨Z878,Z1846,Z2845,Z4000⟩,⟨(R u70 Z1102 70),Z2061,Z3292,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1191,(R u42 Z2238 42),Z3319⟩,⟨(R u65 Z396 65),Z1488,Z2437,Z3654⟩,⟨Z686,Z1639,Z2729,(R Z3930 u53 53)⟩,⟨Z939,(R u6 Z1920 6),Z2906,(R Z4029 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4156,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1295 u58 58),Z2304,Z3382⟩,⟨(R u107 Z507 107),Z1534,Z2560,Z3762⟩,⟨Z735,(R Z1745 u106 106),Z2781,Z3952⟩,⟨Z1001,(R u7 Z1976 7),(R u122 Z3094 122),Z4056⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1381,(R u42 Z2342 42),Z3509⟩,⟨Z577,Z1570,(R (R Z2642 u113 113) u123 123),Z3823⟩,⟨Z792,Z1795,(R Z2832 u53 53),Z3976⟩,⟨(R u6 Z1069 6),Z2025,(R Z3208 u125 125),Z4078⟩⟩,⟨⟨(R u71 Z310 71),Z1421,Z2392,Z3577⟩,⟨(R Z628 u69 69),(R Z1610 u64 64),Z2678,Z3885⟩,⟨Z896,Z1851,Z2850,Z4008⟩,⟨(R u7 Z1129 7),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3296,(R Z4099 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4142 u53 53),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1200,(R u107 Z2256 107),Z3335⟩,⟨(R u42 Z431 42),Z1505,(R Z2459 u64 64),Z3674⟩,⟨(R u7 Z704 7),(R u65 Z1679 65),(R (R Z2747 u113 113) u125 125),Z3935⟩,⟨Z949,(R u70 Z1938 70),Z2910,Z4034⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4160 u53 53),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1354,(R (R Z2323 u105 105) u125 125),Z3390⟩,⟨(R u107 Z519 107),Z1540,(R Z2567 u58 58),Z3776⟩,⟨Z755,Z1758,Z2787,Z3961⟩,⟨(R (R Z1028 u5 5) u53 53),(R u71 Z1993 71),(R u61 (R u57 Z3111 57) 61),(R Z4060 u60 60)⟩⟩,⟨⟨(R u70 Z274 70),Z1392,Z2363,Z3515⟩,⟨Z587,Z1575,Z2647,Z3829⟩,⟨(R u65 Z830 65),Z1824,Z2836,Z3982⟩,⟨(R u6 Z1077 6),Z2039,Z3245,Z4084⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1456,Z2412,Z3598⟩,⟨Z656,Z1622,Z2682,Z3904⟩,⟨Z905,Z1880,Z2856,Z4012⟩,⟨(R u71 Z1144 71),(R (R u42 Z2143 42) u58 58),Z3304,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4146,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1210,Z2266,Z3351⟩,⟨(R Z472 u106 106),Z1512,Z2473,Z3712⟩,⟨(R u71 Z720 71),(R u42 Z1701 42),(R (R Z2752 u113 113) u125 125),Z3943⟩,⟨Z973,(R u70 Z1946 70),(R u122 (R u121 Z2976 121) 122),Z4046⟩⟩,⟨⟨⟨Z161,Z4164,Z161,Z161⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2328 u105 105) u125 125),Z3434⟩,⟨Z551,Z1558,Z2594,Z3783⟩,⟨Z775,Z1775,Z2804,Z3966⟩,⟨Z1037,(R u71 Z2000 71),(R u61 (R u57 Z3124 57) 61),Z4064⟩⟩,⟨⟨(R u70 Z279 70),Z1407,(R Z2377 u106 106),Z3564⟩,⟨Z610,Z1581,Z2653,Z3861⟩,⟨Z856,Z1831,Z2840,Z3990⟩,⟨(R u70 Z1093 70),Z2049,(R (R Z3259 u123 123) u125 125),Z4088⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1476 u89 89) u125 125),(R u107 Z2419 107),Z3615⟩,⟨(R u70 Z668 70),Z1628,Z2689,Z3911⟩,⟨Z925,Z1886,Z2869,Z4017⟩,⟨(R u71 Z1153 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3308,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4135 u53 53),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1178,Z2223,Z3316⟩,⟨(R u1 Z370 1),Z1481,(R u107 Z2425 107),Z3644⟩,⟨(R u70 Z677 70),Z1636,Z2694,Z3924⟩,⟨Z933,(R Z1900 u69 69),(R Z2885 u64 64),Z4025⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4153 u53 53),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1291 u25 25) u58 58),Z2276,Z3375⟩,⟨Z503,Z1523,Z2486,Z3759⟩,⟨(R u71 Z729 71),Z1742,(R Z2777 u53 53),Z3948⟩,⟨Z992,Z1952,(R u122 Z3091 122),Z4051⟩⟩,⟨⟨Z188,Z1377,(R u42 Z2336 42),Z3472⟩,⟨Z574,Z1566,Z2626,Z3791⟩,⟨Z787,Z1784,Z2813,(R Z3973 u60 60)⟩,⟨Z1048,Z2011,(R u122 Z3197 122),Z4075⟩⟩,⟨⟨(R u71 Z303 71),Z1418,Z2385,Z3572⟩,⟨Z622,Z1595,Z2666,Z3877⟩,⟨Z884,Z1847,Z2846,Z4002⟩,⟨(R u70 Z1103 70),Z2062,Z3293,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4139,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1194,Z2241,Z3320⟩,⟨(R u65 Z399 65),Z1492,Z2450,Z3656⟩,⟨(R u7 Z691 7),(R u1 Z1653 1),Z2730,Z3932⟩,⟨Z942,(R u6 Z1924 6),Z2907,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4157,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1344 u25 25) u59 59),Z2306,Z3384⟩,⟨(R u107 Z510 107),Z1535,(R (R Z2562 u49 49) u58 58),Z3763⟩,⟨Z739,Z1746,Z2782,Z3954⟩,⟨Z1002,(R u7 Z1977 7),Z3095,Z4057⟩⟩,⟨⟨(R u70 Z271 70),Z1386,Z2357,Z3510⟩,⟨Z578,Z1571,(R Z2643 u113 113),Z3825⟩,⟨(R (R Z814 u25 25) u49 49),Z1799,Z2833,Z3977⟩,⟨(R u6 Z1071 6),Z2028,Z3211,Z4081⟩⟩,⟨⟨(R u71 Z311 71),Z1427,(R u107 Z2409 107),Z3578⟩,⟨(R u6 Z638 6),(R Z1612 u64 64),Z2679,Z3898⟩,⟨Z897,Z1852,Z2853,(R Z4009 u60 60)⟩,⟨(R u7 Z1130 7),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3297,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4143,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1202,(R u107 Z2257 107),Z3337⟩,⟨(R u42 Z437 42),Z1509,(R Z2460 u64 64),Z3696⟩,⟨(R u7 Z706 7),(R (R Z1687 u105 105) u113 113),(R (R Z2748 u113 113) u125 125),Z3936⟩,⟨Z950,(R u70 Z1940 70),Z2911,Z4036⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4161 u53 53),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1365,(R Z2324 u105 105),Z3403⟩,⟨Z521,Z1541,(R u122 Z2578 122),Z3778⟩,⟨Z758,(R Z1768 u43 43),Z2788,Z3962⟩,⟨Z1032,(R u71 Z1994 71),(R u61 (R u57 Z3112 57) 61),Z4061⟩⟩,⟨⟨(R u70 Z275 70),Z1404,Z2365,Z3517⟩,⟨Z593,Z1576,Z2648,Z3830⟩,⟨(R (R Z840 u89 89) u113 113),Z1825,Z2837,Z3984⟩,⟨(R u70 Z1086 70),Z2042,Z3246,(R Z4085 u53 53)⟩⟩,⟨⟨Z315,Z1457,(R u107 Z2414 107),Z3610⟩,⟨(R u70 Z661 70),Z1623,Z2683,Z3906⟩,⟨Z907,Z1881,Z2857,Z4013⟩,⟨(R u71 Z1148 71),(R u107 Z2201 107),Z3305,(R Z4108 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4148 u53 53),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1212,Z2267,Z3352⟩,⟨(R Z473 u106 106),Z1513,Z2482,Z3713⟩,⟨(R u71 Z721 71),Z1705,Z2753,Z3944⟩,⟨Z975,(R u70 Z1947 70),(R u122 (R u121 Z2977 121) 122),Z4047⟩⟩,⟨⟨⟨Z162,(R Z4165 u60 60),Z162,Z162⟩,(R Z1373 u123 123),Z2329,Z3437⟩,⟨Z552,Z1561,(R (R Z2615 u49 49) u59 59),Z3784⟩,⟨Z777,(R u107 Z1777 107),Z2805,Z3967⟩,⟨Z1039,(R u71 Z2002 71),Z3158,Z4068⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1408,(R Z2380 u106 106),Z3566⟩,⟨Z612,Z1585,Z2657,Z3866⟩,⟨Z860,Z1835,Z2841,Z3992⟩,⟨(R u70 Z1095 70),Z2054,(R (R Z3260 u123 123) u125 125),Z4089⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z1477 u89 89) u125 125),(R u107 Z2420 107),Z3616⟩,⟨(R u70 Z670 70),Z1629,Z2690,Z3912⟩,⟨Z926,Z1889,Z2875,Z4018⟩,⟨(R u71 Z1155 71),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3309,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1181,(R u42 Z2234 42),Z3317⟩,⟨(R u1 Z373 1),Z1482,(R u107 Z2427 107),Z3652⟩,⟨(R u70 Z679 70),Z1637,Z2695,Z3926⟩,⟨Z935,(R Z1901 u69 69),Z2891,Z4026⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4154,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1292 u25 25) u58 58),(R u61 Z2292 61),Z3376⟩,⟨(R u107 Z504 107),Z1528,Z2487,Z3760⟩,⟨(R u71 Z730 71),(R Z1743 u106 106),(R Z2778 u53 53),Z3949⟩,⟨Z998,Z1958,(R u122 Z3092 122),Z4054⟩⟩,⟨⟨Z189,Z1378,(R u42 Z2340 42),Z3479⟩,⟨Z575,Z1567,Z2639,Z3792⟩,⟨Z789,(R u107 Z1786 107),Z2823,(R Z3974 u60 60)⟩,⟨(R Z1051 u69 69),Z2019,Z3198,Z4076⟩⟩,⟨⟨(R u71 Z308 71),Z1419,Z2386,Z3574⟩,⟨Z625,Z1601,Z2675,Z3881⟩,⟨Z892,Z1849,Z2847,Z4004⟩,⟨Z1105,(R u42 Z2132 42),Z3294,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4140,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1196,(R u107 Z2254 107),Z3328⟩,⟨(R u65 Z405 65),Z1493,(R Z2456 u64 64),Z3658⟩,⟨(R u7 Z697 7),(R u65 Z1670 65),Z2736,(R Z3933 u60 60)⟩,⟨Z945,Z1926,Z2908,Z4031⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4158 u53 53),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1345 u25 25) u59 59),Z2311,Z3385⟩,⟨(R u107 Z513 107),Z1538,(R (R Z2563 u49 49) u58 58),Z3764⟩,⟨Z746,Z1749,Z2783,Z3955⟩,⟨Z1003,(R u71 Z1988 71),(R Z3103 u123 123),(R Z4058 u53 53)⟩⟩,⟨⟨(R u70 Z272 70),Z1387,Z2358,Z3512⟩,⟨Z579,Z1572,(R (R Z2644 u113 113) u123 123),Z3827⟩,⟨(R u65 Z821 65),Z1803,Z2834,Z3978⟩,⟨(R u6 Z1073 6),Z2034,(R u61 Z3227 61),Z4082⟩⟩,⟨⟨(R u71 Z312 71),Z1428,Z2410,Z3579⟩,⟨(R u6 Z650 6),(R Z1613 u64 64),Z2680,Z3900⟩,⟨Z898,Z1857,Z2854,(R Z4010 u60 60)⟩,⟨(R u71 Z1139 71),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3299,Z4101⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4144 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1204,(R u107 Z2258 107),Z3339⟩,⟨(R u42 Z440 42),Z1510,(R Z2461 u64 64),Z3708⟩,⟨(R u71 Z714 71),Z1693,(R Z2750 u125 125),Z3938⟩,⟨Z951,(R u70 Z1941 70),(R u122 (R u121 Z2973 121) 122),Z4039⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4162 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2325 u105 105) u125 125),Z3425⟩,⟨Z527,Z1543,(R u122 Z2581 122),Z3780⟩,⟨Z760,Z1773,Z2800,Z3964⟩,⟨Z1034,(R u71 Z1997 71),(R u61 (R u57 Z3117 57) 61),Z4062⟩⟩,⟨⟨(R u70 Z277 70),Z1405,Z2369,Z3546⟩,⟨(R Z601 u5 5),Z1578,Z2650,Z3831⟩,⟨Z845,Z1828,Z2838,Z3987⟩,⟨(R u70 Z1089 70),Z2043,Z3247,Z4086⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1462,Z2416,Z3613⟩,⟨(R u70 Z664 70),Z1624,Z2684,Z3908⟩,⟨Z913,Z1883,Z2859,Z4014⟩,⟨(R u71 Z1150 71),(R u107 Z2203 107),Z3306,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4150 u60 60),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1213,Z2268,Z3353⟩,⟨Z474,Z1516,Z2483,Z3715⟩,⟨(R u71 Z723 71),(R u42 Z1707 42),Z2764,Z3945⟩,⟨Z976,(R u70 Z1949 70),(R u122 (R u121 Z2979 121) 122),Z4048⟩⟩,⟨⟨⟨Z163,(R Z4166 u60 60),Z163,Z163⟩,(R (R Z1374 u89 89) u123 123),(R u42 Z2330 42),Z3439⟩,⟨Z553,Z1562,(R (R Z2616 u49 49) u59 59),Z3786⟩,⟨Z781,Z1778,Z2806,Z3968⟩,⟨Z1041,(R u71 Z2003 71),(R (R Z3184 u58 58) u64 64),Z4069⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1409,(R Z2381 u106 106),Z3568⟩,⟨Z616,Z1587,Z2659,Z3868⟩,⟨Z863,Z1839,Z2843,Z3997⟩,⟨(R u70 Z1099 70),Z2059,(R (R Z3263 u123 123) u125 125),Z4090⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1478 u125 125),(R u107 Z2421 107),Z3617⟩,⟨(R u70 Z673 70),Z1633,Z2691,Z3914⟩,⟨Z928,Z1890,(R Z2880 u64 64),Z4020⟩,⟨(R u71 Z1156 71),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3310,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4137 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1184,(R u42 Z2236 42),Z3318⟩,⟨(R (R Z391 u25 25) u41 41),Z1485,Z2435,Z3653⟩,⟨Z682,Z1638,Z2697,Z3928⟩,⟨Z937,(R Z1904 u69 69),Z2902,Z4028⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4155 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1293 u25 25) u58 58),(R Z2298 u41 41),Z3380⟩,⟨Z506,Z1533,Z2541,Z3761⟩,⟨(R u71 Z732 71),(R Z1744 u106 106),Z2780,Z3951⟩,⟨Z999,(R u7 Z1965 7),(R u122 Z3093 122),Z4055⟩⟩,⟨⟨Z190,Z1380,(R u42 Z2341 42),Z3508⟩,⟨Z576,Z1569,(R (R Z2641 u113 113) u123 123),Z3817⟩,⟨Z790,(R u107 Z1789 107),Z2824,Z3975⟩,⟨(R Z1053 u69 69),Z2022,(R u122 Z3201 122),Z4077⟩⟩,⟨⟨(R u71 Z309 71),Z1420,Z2390,Z3575⟩,⟨(R Z627 u69 69),(R Z1609 u64 64),Z2676,Z3883⟩,⟨Z895,Z1850,Z2849,(R Z4006 u53 53)⟩,⟨(R u7 Z1120 7),(R u42 Z2135 42),Z3295,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4141,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1198,(R u107 Z2255 107),Z3333⟩,⟨(R (R Z417 u89 89) u105 105),Z1494,(R Z2458 u64 64),Z3660⟩,⟨(R u7 Z703 7),(R u65 Z1673 65),Z2742,(R Z3934 u60 60)⟩,⟨Z947,(R u70 Z1935 70),Z2909,Z4033⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4159 u53 53) u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1346 u25 25) u59 59),Z2317,Z3386⟩,⟨(R u107 Z516 107),Z1539,(R (R Z2565 u49 49) u58 58),Z3775⟩,⟨Z749,Z1752,Z2786,Z3956⟩,⟨Z1004,(R u71 Z1991 71),(R u61 (R u57 Z3106 57) 61),Z4059⟩⟩,⟨⟨(R u70 Z273 70),Z1389,Z2359,Z3514⟩,⟨Z580,Z1573,(R (R Z2646 u113 113) u123 123),Z3828⟩,⟨(R u65 Z824 65),Z1820,Z2835,Z3980⟩,⟨(R u6 Z1074 6),Z2038,(R (R Z3236 u59 59) u64 64),Z4083⟩⟩,⟨⟨(R u71 Z313 71),(R Z1449 u25 25),Z2411,Z3589⟩,⟨(R u6 Z651 6),Z1620,Z2681,Z3902⟩,⟨Z900,Z1863,Z2855,Z4011⟩,⟨(R u71 Z1142 71),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3303,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4145,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1207,(R u107 Z2259 107),Z3341⟩,⟨Z448,Z1511,Z2470,Z3710⟩,⟨(R u71 Z717 71),(R u42 Z1698 42),(R (R Z2751 u113 113) u125 125),Z3942⟩,⟨Z952,(R u70 Z1944 70),(R u122 (R u121 Z2974 121) 122),(R Z4045 u60 60)⟩⟩,⟨⟨⟨Z141,Z4163,Z141,Z141⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2327 u105 105) u125 125),Z3433⟩,⟨Z550,Z1547,Z2583,Z3782⟩,⟨Z771,(R u107 Z1774 107),Z2801,Z3965⟩,⟨Z1035,(R u71 Z1999 71),(R u61 (R u57 Z3118 57) 61),Z4063⟩⟩,⟨⟨(R u70 Z278 70),Z1406,Z2371,Z3563⟩,⟨Z609,Z1579,Z2651,Z3854⟩,⟨Z854,Z1830,Z2839,Z3988⟩,⟨(R u70 Z1091 70),Z2048,(R (R Z3258 u123 123) u125 125),(R Z4087 u60 60)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1468,Z2418,Z3614⟩,⟨(R u70 Z667 70),Z1627,Z2685,Z3910⟩,⟨Z916,Z1884,Z2863,Z4016⟩,⟨(R u71 Z1152 71),(R u107 Z2214 107),Z3307,(R Z4110 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4151,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1214,Z2269,Z3372⟩,⟨Z486,Z1517,Z2484,Z3733⟩,⟨(R u71 Z726 71),(R u42 Z1710 42),Z2765,Z3946⟩,⟨Z977,(R u70 Z1950 70),(R u122 Z3089 122),Z4049⟩⟩,⟨⟨⟨Z164,Z4167,Z164,Z164⟩,Z1375,(R u42 Z2334 42),Z3441⟩,⟨Z560,Z1563,(R Z2617 u49 49),Z3787⟩,⟨Z784,(R u107 Z1780 107),Z2811,(R Z3970 u53 53)⟩,⟨Z1043,(R u71 Z2004 71),(R u122 Z3195 122),Z4073⟩⟩,⟨⟨(R u71 Z301 71),Z1410,Z2382,Z3569⟩,⟨Z618,Z1589,Z2660,Z3875⟩,⟨Z872,Z1842,Z2844,Z3998⟩,⟨(R u70 Z1100 70),Z2060,Z3291,Z4093⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z1479 u89 89) u125 125),Z2422,Z3619⟩,⟨(R u70 Z674 70),Z1634,Z2692,Z3916⟩,⟨Z929,Z1892,(R Z2881 u64 64),Z4023⟩,⟨Z1163,(R (R u107 Z2221 107) u123 123),Z3314,Z4133⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
