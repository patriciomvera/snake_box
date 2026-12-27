import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2268489 : Store4 := (node (node (node (node (node (lf 286739) (lf 4094009387) (lf 120410416439491) (lf 140753327947952)) (node (lf 100615985504407) (lf 30239992635415) (lf 1810629) (lf 3277079)) (node (lf 12684894365) (lf 103916332482716) (lf 69825498701903) (lf 102266795671606)) (node (lf 1368103) (lf 1459208065542299714) (lf 1892455) (lf 1368103))) (node (node (lf 368669) (lf 1433647) (lf 13758980293) (lf 69826371108926)) (node (lf 252215324504653832) (lf 466999) (lf 122060287959238) (lf 3244337)) (node (lf 14966595743) (lf 96111964126363120197550110) (lf 123710025162911) (lf 1753174)) (node (lf 127005875314855) (lf 127007083520195) (lf 7047274569) (lf 127005875314855))) (node (node (lf 5570207763) (lf 855780697969082534) (lf 7449731143) (lf 17248821441)) (node (lf 50031738724379) (lf 101717107875993) (lf 423388948615282714) (lf 3178833)) (node (lf 106113677910169) (lf 140200551833759) (lf 53332555735073) (lf 106113677910169)) (node (lf 101716168335525) (lf 468414498119122952) (lf 495455339820105770) (lf 101716168335525))) (node (node (lf 10537312403) (lf 864788446912544936) (lf 15101206735) (lf 3260685)) (node (lf 1286173) (lf 104466222637226) (lf 1567305453124812828) (lf 3285391)) (node (lf 11208532131) (lf 9445602263833815416992) (lf 9445746396616225063072) (lf 11208532131)) (node (lf 96218878664867) (lf 8560226109437932765320) (lf 69826438324327) (lf 96218878664867)))) (node (node (node (lf 1335443) (lf 4094009381) (lf 981897982156300482) (lf 1153051262549885104)) (node (lf 118208171532435) (lf 105015777091735) (lf 120960776175764) (lf 3277083)) (node (lf 1302559) (lf 35738356244511) (lf 52232909938719) (lf 128655075131446)) (node (lf 56628540153895) (lf 112163609419970) (lf 495453140528414758) (lf 56628540153895))) (node (node (lf 1679517) (lf 3154468903) (lf 15906513101) (lf 140754602934462)) (node (lf 84122774184073) (lf 4362543145) (lf 15101272279) (lf 3277117)) (node (lf 12819095703) (lf 140200686117051) (lf 140202699612375) (lf 139652607492186)) (node (lf 127005875364007) (lf 118211393151171) (lf 860201) (lf 127005875364007))) (node (node (lf 3422773267) (lf 35737416605737) (lf 14966989007) (lf 3195139)) (node (lf 10404368998033204142098) (lf 105565532782744) (lf 122610379350219) (lf 3277139)) (node (lf 123708011454621) (lf 9371806279240076607646) (lf 576514084926259232) (lf 123708011454621)) (node (lf 128105521160357) (lf 110514274869385) (lf 15839617226) (lf 128105521160357))) (node (node (lf 30238247673875) (lf 417811) (lf 1008921229322191048) (lf 3211535)) (node (lf 6241361947) (lf 104466155389082) (lf 14832853149) (lf 3187075)) (node (lf 1351717) (lf 5570601027) (lf 811043) (lf 1351717)) (node (lf 129204227498147) (lf 1663051) (lf 69826438324271) (lf 129204227498147)))) (node (node (node (lf 1122313) (lf 12684992683) (lf 7315497035) (lf 6577340466)) (node (lf 963857191877664914) (lf 104465954168982) (lf 51682885648454) (lf 3211559)) (node (lf 4228112411) (lf 69823350956087) (lf 69825364418591) (lf 1523770)) (node (lf 10846928735012546469922) (lf 47834058006599) (lf 15571148966) (lf 10846928735012546469922))) (node (node (lf 1433759) (lf 7449468967) (lf 8707854109071898132676) (lf 2105473)) (node (lf 119309428007061) (lf 466985) (lf 123709622509721) (lf 3178821)) (node (lf 53330676293663) (lf 140200686117039) (lf 140202699579599) (lf 128658296356966)) (node (lf 1035927981531660455) (lf 1035941177416278210) (lf 128108608430249) (lf 1035927981531660455))) (node (node (lf 10403111059) (lf 11879702701) (lf 1712209) (lf 3293443)) (node (lf 120407060603027) (lf 2287666513556575436826) (lf 122060556427466) (lf 3342685)) (node (lf 1008911880453079196) (lf 4722659250934043246624) (lf 123710025179297) (lf 1008911880453079196)) (node (lf 8560118005452542083208) (lf 119310502125705) (lf 15772237994) (lf 8560118005452542083208))) (node (node (lf 47832447000599) (lf 4093943829) (lf 6107586627) (lf 3326223)) (node (lf 4093878293) (lf 4094124061) (lf 1826911) (lf 100066832859176)) (node (lf 3020234789) (lf 13356277955) (lf 7181459523) (lf 3020234789)) (node (lf 129205167055019) (lf 58829979607107) (lf 13503584176538181550126) (lf 129205167055019)))) (node (node (node (lf 110512261243017) (lf 12684992677) (lf 6241755205) (lf 69826438225983)) (node (lf 18143619768341) (lf 1515577) (lf 423386199232135190) (lf 3244331)) (node (lf 6375858207) (lf 69823216705583) (lf 140202833862875) (lf 1638472)) (node (lf 100616656707747) (lf 56630687948871) (lf 15503769766) (lf 100616656707747))) (node (node (lf 1204243) (lf 12819243183) (lf 6376005711) (lf 8657838145)) (node (lf 7969822186296669536392) (lf 4362543129) (lf 123709622395033) (lf 3342663)) (node (lf 53330676293657) (lf 140200551866551) (lf 9371954918371161194654) (lf 53330676293657)) (node (lf 3837174995301750325284) (lf 40136939708425) (lf 61030211084363) (lf 3837174995301750325284))) (node (node (lf 1946361877) (lf 106114751766697) (lf 1513254010252525640) (lf 3227913)) (node (lf 120409073901723) (lf 279255615845777434) (lf 1810525) (lf 3309933)) (node (lf 3422855203) (lf 9445602264933595545776) (lf 9445746397716005191888) (lf 3422855203)) (node (lf 25841543503907) (lf 128106595131529) (lf 1639370194860736556) (lf 25841543503907))) (node (node (lf 10256777031044749778962) (lf 32988704571412) (lf 1810649) (lf 3277077)) (node (lf 10537361557) (lf 106115557187757) (lf 53332690034719) (lf 123156577386536)) (node (lf 95119098552483) (lf 1613893) (lf 59380608024612) (lf 95119098552483)) (node (lf 1053944578930204834) (lf 129206509478091) (lf 17248919729) (lf 1053944578930204834))))) (node (node (node (node (lf 548883) (lf 3288703013) (lf 129206509461699) (lf 129757943038128)) (node (lf 118208171548823) (lf 279253966913945638) (lf 14832672917) (lf 3162395)) (node (lf 12684861589) (lf 105565801250972) (lf 69825498701855) (lf 105565330604086)) (node (lf 30239321546787) (lf 13490495683) (lf 61029808365639) (lf 30239321546787))) (node (node (lf 630813) (lf 3288719399) (lf 14832738507) (lf 141304358756543)) (node (lf 252219172996694024) (lf 35737953558553) (lf 122060287959190) (lf 3260721)) (node (lf 10671579287) (lf 106115691405495) (lf 140202833862863) (lf 139652339056726)) (node (lf 100617059360931) (lf 118211393167559) (lf 7047274537) (lf 100617059360931))) (node (node (lf 1812127763) (lf 1450033) (lf 7449862223) (lf 141304291655872)) (node (lf 50031738740763) (lf 106115288604825) (lf 423388948615217178) (lf 3211601)) (node (lf 123705863954585) (lf 7084410014100092207262) (lf 576514084926357584) (lf 123705863954585)) (node (lf 128104447402149) (lf 468418346611163144) (lf 486447590205374506) (lf 128104447402149))) (node (node (lf 10537345173) (lf 450611) (lf 14027432137) (lf 3293453)) (node (lf 2214830107) (lf 104466222637210) (lf 15101305051) (lf 3309935)) (node (lf 11476967587) (lf 1597507) (lf 843875) (lf 11476967587)) (node (lf 102816082665643) (lf 8560262138234951729288) (lf 61030076833871) (lf 102816082665643)))) (node (node (node (lf 1597587) (lf 7315365933) (lf 1053955576194228418) (lf 811091)) (node (lf 118209782145171) (lf 101717107859607) (lf 1761367) (lf 3178785)) (node (lf 4228128799) (lf 69823350956091) (lf 69825364451407) (lf 1490998)) (node (lf 56628003266595) (lf 1630279) (lf 468430992672604198) (lf 56628003266595))) (node (node (lf 1679533) (lf 4228243499) (lf 14832738501) (lf 140754602934462)) (node (lf 101715094462613) (lf 4362543129) (lf 14564384969) (lf 3309885)) (node (lf 14966579351) (lf 106115691372719) (lf 122610245099679) (lf 126458870415456)) (node (lf 819750800968704162) (lf 127008023044291) (lf 7047028777) (lf 819750800968704162))) (node (node (lf 5570256915) (lf 1369121227842879528) (lf 13893198023) (lf 3219847)) (node (lf 102815008792731) (lf 1531963) (lf 122610379350171) (lf 3342675)) (node (lf 123708011454617) (lf 1581121) (lf 576514084792041504) (lf 123708011454617)) (node (lf 6789194545579406164104) (lf 119311039013063) (lf 15839617194) (lf 6789194545579406164104))) (node (node (lf 47830433718291) (lf 3959873587) (lf 6107619411) (lf 3244303)) (node (lf 2214830101) (lf 1548349) (lf 15101305037) (lf 3219847)) (node (lf 2751766563) (lf 5033746499) (lf 7181492323) (lf 2751766563)) (node (lf 129205167038635) (lf 58829040083011) (lf 69826438291535) (lf 129205167038635)))) (node (node (node (lf 40134926082057) (lf 15906218155) (lf 5436448837) (lf 2089087)) (node (lf 963870386419859607) (lf 101167352037526) (lf 51682885648406) (lf 3227943)) (node (lf 6375596059) (lf 69823350956079) (lf 105784551419033653416149022) (lf 126456722931776)) (node (lf 10847144907794660253730) (lf 56630151028807) (lf 127558852591782) (lf 10847144907794660253730))) (node (node (lf 1695903) (lf 7449600047) (lf 1695823) (lf 8658083937)) (node (lf 6789122479188201341064) (lf 466969) (lf 15101272265) (lf 3227973)) (node (lf 35736342732825) (lf 140200686117023) (lf 140202699579551) (lf 1884262)) (node (lf 1035927981531652258) (lf 1035945575865450695) (lf 15638012073) (lf 1035927981531652258))) (node (node (lf 84672462880915) (lf 106114751783081) (lf 53331750412365) (lf 3326211)) (node (lf 120409073885339) (lf 279256166205636650) (lf 122060556427418) (lf 3318163)) (node (lf 1008911880453079192) (lf 4722659249834531618848) (lf 123710025113761) (lf 1008911880453079192)) (node (lf 8560118009301034123400) (lf 128107132035269) (lf 1941613) (lf 8560118009301034123400))) (node (node (lf 47832446984211) (lf 32989107339300) (lf 6107586579) (lf 3178773)) (node (lf 6241361941) (lf 4362575917) (lf 53332690034775) (lf 102265856147496)) (node (lf 3020234789) (lf 13624713411) (lf 7315677221) (lf 3020234789)) (node (lf 129205167022243) (lf 12175256455500821782594) (lf 17248919785) (lf 129205167022243)))) (node (node (node (lf 11275534473) (lf 15906218149) (lf 7315497029) (lf 70377267904606)) (node (lf 13745439023113) (lf 4362543159) (lf 122610110881991) (lf 3309867)) (node (lf 10805829787) (lf 69823216705567) (lf 123710025195679) (lf 119861129461846)) (node (lf 127004935774371) (lf 12027664488512367419458) (lf 1908841) (lf 127004935774371))) (node (node (lf 1543675923) (lf 11745452199) (lf 7449747535) (lf 17249067233)) (node (lf 7969822190145161576584) (lf 3825541145) (lf 1008925627905540248) (lf 3195211)) (node (lf 10625612834976808796184) (lf 140200551866543) (lf 9371954918371161129118) (lf 10625612834976808796184)) (node (lf 3837174991453258285064) (lf 44535120453641) (lf 61030211084331) (lf 3837174991453258285064))) (node (node (lf 1243008891927830546) (lf 11879686313) (lf 1513262256791076940) (lf 3178765)) (node (lf 120409073868947) (lf 105016045559963) (lf 53332555817037) (lf 3342701)) (node (lf 2886000675) (lf 9445602264933595545760) (lf 8302034753247350751392) (lf 2886000675)) (node (lf 58827831861283) (lf 119311039013001) (lf 15906726093) (lf 58827831861283))) (node (node (lf 10256777044239291965458) (lf 32989107224596) (lf 14832836757) (lf 3162391)) (node (lf 12684861595) (lf 106115557187741) (lf 53332690001999) (lf 126455112319016)) (node (lf 11275640994) (lf 4899512387) (lf 57181181870116) (lf 11275640994)) (node (lf 1053944579064422562) (lf 120410282221763) (lf 17248886993) (lf 1053944579064422562))))) (node (node (node (node (lf 548899) (lf 4094042157) (lf 129207314800843) (lf 140753327751344)) (node (lf 118209782161559) (lf 279253966913945622) (lf 1810581) (lf 3195163)) (node (lf 14832607389) (lf 1564735) (lf 52232909938767) (lf 123157516910646)) (node (lf 56627600613411) (lf 13758931139) (lf 61029808136231) (lf 56627600613411))) (node (node (lf 147339658756124) (lf 4228259887) (lf 15906480331) (lf 17181958366)) (node (lf 252219172996677640) (lf 4362543159) (lf 118761685827734) (lf 3309873)) (node (lf 12819095707) (lf 106115691405487) (lf 140202833862815) (lf 123159932829786)) (node (lf 127005338427555) (lf 127007486189767) (lf 57731273269289) (lf 127005338427555))) (node (node (lf 3422740499) (lf 26941189365801) (lf 14027448523) (lf 3162371)) (node (lf 50031738707987) (lf 105565532897448) (lf 414381199000682522) (lf 3342673)) (node (lf 123708011454623) (lf 9371810785588751483038) (lf 576514084926357536) (lf 123708011454623)) (node (lf 101716705222823) (lf 468418346611146760) (lf 495454789460115498) (lf 101716705222823))) (node (node (lf 85772108734610) (lf 483379) (lf 15101206733) (lf 3326221)) (node (lf 1946378261) (lf 855787295844155546) (lf 123709890977997) (lf 3342703)) (node (lf 11476983971) (lf 4765294659) (lf 876643) (lf 11476983971)) (node (lf 129204361732267) (lf 8560262142083443769480) (lf 61030076833839) (lf 129204361732267)))) (node (node (node (lf 1597603) (lf 11879686315) (lf 5167996997) (lf 811059)) (node (lf 118209782210711) (lf 105015642742935) (lf 52232641470487) (lf 3211553)) (node (lf 6375612447) (lf 35738356211759) (lf 69825364451359) (lf 126456320278586)) (node (lf 56628540137507) (lf 47833655337027) (lf 128108608413863) (lf 56628540137507))) (node (node (lf 13691617436) (lf 7449468971) (lf 15906480325) (lf 140754602934462)) (node (lf 101715631349911) (lf 532537) (lf 14564384921) (lf 3277119)) (node (lf 14966841503) (lf 106115691372703) (lf 140202699612367) (lf 1835104)) (node (lf 1035923583082487970) (lf 127008023109831) (lf 15638257865) (lf 1035923583082487970))) (node (node (lf 10134659219) (lf 1369129474381430828) (lf 14966972619) (lf 3227907)) (node (lf 120407194837147) (lf 34638710399019) (lf 121510733373595) (lf 3244381)) (node (lf 864779649745649816) (lf 4722659250934311747632) (lf 123710025179345) (lf 864779649745649816)) (node (lf 8560118009301034123428) (lf 114912455614601) (lf 129758144315562) (lf 8560118009301034123428))) (node (node (lf 30238650343447) (lf 3691405347) (lf 5839151171) (lf 3260687)) (node (lf 4093911069) (lf 4362575931) (lf 15101304989) (lf 126454038577176)) (node (lf 2751766563) (lf 5570617411) (lf 6913024067) (lf 2751766563)) (node (lf 102816082649251) (lf 58829979623499) (lf 69826438291503) (lf 102816082649251)))) (node (node (node (lf 145138219417609) (lf 12685025453) (lf 6241787981) (lf 70927023726687)) (node (lf 963870386419851410) (lf 855785096552431766) (lf 47834259308566) (lf 3309863)) (node (lf 4228112407) (lf 69823350956063) (lf 123710025195735) (lf 128655746220096)) (node (lf 10847144912193109418018) (lf 56630687899719) (lf 127558852591782) (lf 10847144912193109418018))) (node (node (lf 1695919) (lf 11879702699) (lf 5436465227) (lf 8658083905)) (node (lf 7969714099905612644488) (lf 35737953443865) (lf 15101272217) (lf 3342661)) (node (lf 53328528777241) (lf 105015911309487) (lf 9371954918371161194702) (lf 1917034)) (node (lf 1384489) (lf 1035945575865442498) (lf 128108541313192) (lf 1384489))) (node (node (lf 1220629) (lf 11879702697) (lf 53331750412361) (lf 3350935)) (node (lf 102815008776339) (lf 279256166205636634) (lf 120960977551514) (lf 3342687)) (node (lf 2617548835) (lf 141300197728441) (lf 141302345490593) (lf 2617548835)) (node (lf 8560118009301034107016) (lf 114912455598217) (lf 7315742797) (lf 8560118009301034107016))) (node (node (lf 47832447049751) (lf 32989107339284) (lf 12470404365078690807826) (lf 3195157)) (node (lf 6241624093) (lf 4362575901) (lf 53332690034767) (lf 105564391079976)) (node (lf 335909) (lf 13624729795) (lf 7315726373) (lf 335909)) (node (lf 837765199746654370) (lf 12175328513094859710530) (lf 15906709713) (lf 837765199746654370)))) (node (node (node (lf 13423018121) (lf 15906349229) (lf 7315628109) (lf 70377267904574)) (node (lf 18143619751945) (lf 3825655849) (lf 122610110881943) (lf 3178801)) (node (lf 10805829783) (lf 69823216672815) (lf 123710025162959) (lf 123159664394326)) (node (lf 100617059377319) (lf 12027736546106405347394) (lf 860263) (lf 100617059377319))) (node (node (lf 1812111379) (lf 12819226795) (lf 7449731147) (lf 17249067201)) (node (lf 7969822190145161560200) (lf 106115288719529) (lf 1794139) (lf 3260747)) (node (lf 10625756950164884652056) (lf 140200551866527) (lf 9371954918370892693662) (lf 10625756950164884652056)) (node (lf 3837174995301750325256) (lf 468418346611163204) (lf 61030076801067) (lf 3837174995301750325256))) (node (node (lf 86321931657363) (lf 12953460909) (lf 114912858317001) (lf 3195149)) (node (lf 837756402579759250) (lf 103916399583387) (lf 53332555816989) (lf 3211631)) (node (lf 3422871587) (lf 9445602264933595480224) (lf 9445746397716005191840) (lf 3422871587)) (node (lf 10994520702001000833058) (lf 8560262142083443769540) (lf 15906726061) (lf 10994520702001000833058))) (node (node (lf 100615582834835) (lf 1499191) (lf 1777861) (lf 3211543)) (node (lf 14832345243) (lf 105565801365676) (lf 69825498701911) (lf 128654135607336)) (node (lf 11544076450) (lf 5167947843) (lf 59380205125668) (lf 11544076450)) (node (lf 1417261) (lf 129206375243971) (lf 17248886961) (lf 1417261))))) (node (node (node (node (lf 141841429446674) (lf 7315267629) (lf 129207314768067) (lf 140753059315888)) (node (lf 100615985488019) (lf 252231819058266134) (lf 1613973) (lf 3244315)) (node (lf 8117414157133615939732) (lf 35738356244535) (lf 69825364451415) (lf 126456051843126)) (node (lf 56628003282983) (lf 13758963909) (lf 495453140528414790) (lf 56628003282983))) (node (node (lf 1417373) (lf 7449485359) (lf 14027432133) (lf 17181958334)) (node (lf 88520954929301) (lf 3825655849) (lf 122060220711062) (lf 3178813)) (node (lf 14966579355) (lf 106115691405471) (lf 122610245099727) (lf 1785946)) (node (lf 127005875298467) (lf 127008023060679) (lf 860233) (lf 127005875298467))) (node (node (lf 5570224147) (lf 35737416622121) (lf 14027448519) (lf 3187075)) (node (lf 10404224882845128286226) (lf 105565532897432) (lf 423388398255423514) (lf 3227987)) (node (lf 106113677893785) (lf 9371810785588483047582) (lf 4722803383716721328160) (lf 106113677893785)) (node (lf 128105521160359) (lf 128106595147973) (lf 130307900137643) (lf 128105521160359))) (node (node (lf 1237015) (lf 417827) (lf 15101206729) (lf 3162383)) (node (lf 4093878299) (lf 103366643761306) (lf 14832853197) (lf 3252619)) (node (lf 93469629776035) (lf 5033730115) (lf 811075) (lf 93469629776035)) (node (lf 102815948431523) (lf 8560262142083443753096) (lf 69826438324303) (lf 102815948431523)))) (node (node (node (lf 13020446866) (lf 11611234469) (lf 6241755211) (lf 679987)) (node (lf 819742003801809042) (lf 104465954168998) (lf 47834326425623) (lf 3277089)) (node (lf 2080595991) (lf 35738356211743) (lf 69825364418639) (lf 128655343566906)) (node (lf 56628540203047) (lf 56629748359235) (lf 15571148998) (lf 56628540203047))) (node (node (lf 148439304618014) (lf 4228243495) (lf 15906611405) (lf 17114579134)) (node (lf 119307817394327) (lf 3825541145) (lf 123709622509769) (lf 3350935)) (node (lf 1318945) (lf 140200686117047) (lf 140202699612319) (lf 139653010145376)) (node (lf 1035927981128999074) (lf 963883583378350274) (lf 15638257833) (lf 1035927981128999074))) (node (node (lf 10403094675) (lf 97318524526761) (lf 14966972615) (lf 3260675)) (node (lf 102814874558611) (lf 34638710399003) (lf 122610245001371) (lf 3277149)) (node (lf 1008894837821505688) (lf 4722659250934311747616) (lf 141302345490649) (lf 1008894837821505688)) (node (lf 8560081976655523119240) (lf 128107668906183) (lf 129758144315562) (lf 8560081976655523119240))) (node (node (lf 47830836387863) (lf 3691405331) (lf 5839151123) (lf 3293455)) (node (lf 6241394717) (lf 4094124077) (lf 1008927827197264028) (lf 1245208)) (node (lf 303139) (lf 3615931174303144902723) (lf 6913024035) (lf 303139)) (node (lf 129204361715875) (lf 58829979639883) (lf 13503516619794991923246) (lf 129204361715875)))) (node (node (node (lf 145140367032329) (lf 15906250925) (lf 7315529805) (lf 70927023726655)) (node (lf 1253401) (lf 104465886920854) (lf 51682885550102) (lf 3195179)) (node (lf 6375596055) (lf 69823216705591) (lf 123710025195727) (lf 1572928)) (node (lf 96218610196643) (lf 56630687883331) (lf 127558852591782) (lf 96218610196643))) (node (node (lf 13825851550) (lf 11879702695) (lf 5436465223) (lf 70927023611969)) (node (lf 7969822190145161576596) (lf 4362543145) (lf 14564270233) (lf 3227975)) (node (lf 53330676293661) (lf 105015911309471) (lf 8265145767599913156766) (lf 2080894)) (node (lf 22542605918217) (lf 1646665) (lf 1925227) (lf 22542605918217))) (node (node (lf 1677893651) (lf 12953460911) (lf 53331750395977) (lf 3178761)) (node (lf 120407194820755) (lf 270248416591036442) (lf 122060489179290) (lf 3195245)) (node (lf 2885984291) (lf 7121298999747529801888) (lf 123709622460577) (lf 2885984291)) (node (lf 1400875) (lf 128107668906181) (lf 7315742765) (lf 1400875))) (node (node (lf 10256632915856673923090) (lf 30789681315860) (lf 14832836805) (lf 3227925)) (node (lf 10805813403) (lf 11658630518499585654812) (lf 69825498701915) (lf 109962437656616)) (node (lf 368677) (lf 111063963566275) (lf 59380608024644) (lf 368677)) (node (lf 1053937981860438178) (lf 120410416455883) (lf 17248919761) (lf 1053937981860438178)))) (node (node (node (lf 13423149193) (lf 8707709976289488486564) (lf 14027432139) (lf 70377267773502)) (node (lf 252219172996694036) (lf 3825655833) (lf 122609976533143) (lf 3211569)) (node (lf 12819112095) (lf 69823216672799) (lf 140202833862871) (lf 126458199326806)) (node (lf 127005338443943) (lf 113812943986883) (lf 7047274537) (lf 127005338443943))) (node (node (lf 3422724115) (lf 12819226791) (lf 6375989319) (lf 141304358772929)) (node (lf 1269787) (lf 106115288719513) (lf 423388948615282762) (lf 3342667)) (node (lf 10625756967207516225564) (lf 140200551833775) (lf 1843297) (lf 10625756967207516225564)) (node (lf 3837174995301750308872) (lf 3837283095438648967176) (lf 495455339820105802) (lf 3837174995301750308872))) (node (node (lf 10268876947) (lf 12953460905) (lf 14027448521) (lf 3244301)) (node (lf 981871590655615122) (lf 105015911211163) (lf 1567303803656044572) (lf 3244399)) (node (lf 3615787041520735256611) (lf 9445602264933327044768) (lf 9445746397716005126304) (lf 3615787041520735256611)) (node (lf 10994736874783114616866) (lf 7969930299079227113608) (lf 130307833036972) (lf 10994736874783114616866))) (node (node (lf 118207768879251) (lf 34638307680279) (lf 1777813) (lf 3227927)) (node (lf 10805813397) (lf 105565801365660) (lf 53332690001951) (lf 1376296)) (node (lf 11544101029) (lf 5167980613) (lf 59380607778852) (lf 11544101029)) (node (lf 3020251173) (lf 129207314784459) (lf 140753327947984) (lf 3020251173))))))
set_option maxRecDepth 524288 in
private def p2268489 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c62b8887f88e2184243ec187030a1cfa43dc4db08ae150a43cc085052121de177854182e209ca13cc67509ba150432580a302e209e20dec1bf037a05540ca40c388e611c4061873e90eb115432e471b862e0a12157c71b0e4e1cb439086ff0e6e11ac0ba86c9055d21ce2bc873d0baa192a438c61f0c36179c2ea85d705e221be18d83190cb90abe2488493055e187a397c05b0c9e19e2157c1150632186c22086610cce19e4347827909821514060872e84f3099426e84db0c8e0bbc13c880700760abc02d472f859e04ec15788068e530c6430d84410ec20e72392c2650c211a1634280c68cff19fc33547238d1604ea342c6850e791c7623584928deb0ab415886f48de30ac415086f08d930bb4364471b8e461c6c39285070e391c6e27b84fd0e351c8e397872309e61ca2436c26b050521ae0f285cc90d314c4433c533006d21960f9874c90c70aec00981be90c306942cc485f908a172242ec035089a174436381f490b716b42c748598256024a2a3c1390a8d215e22783b48f9315ac3e44855824e0372408c3170c3d1f5e00983c28a7300c429e45358a7200cc29a46eb8be61722374c12b01211b9e09580948dc308ec01b46cb89ce1b2a36bc08b05211b4e2b181890c22162c247c48f050d1b2e26484e90d8e00b2364c26505521f5a363c5c90426174215ac139056a0d4a357c1730ebd00963578024800f1abc003402f8da600ba328c6d30ca1198637086608ca71b84329464f8dc2193a35ec6e10d791a8e37086a28ccb1b9c332464d8dce193233fc6e70cfd19de37386768cb31b9c32c46bb8dd61b5a34bc6eb0d7519ee37586968ceb1bac33a466f8dd219ea23ac6c908e919b636584748ccb1b1c23a402f8cde00ba330c66d005d009633280248cbf197c01246538cc20092003c653000d194632880068c9f193c003464d8c9a001a155c563102104ce15581328fbf167c3ef462d8c7a18b20b1c20f02c51d0e095874290131084404485382720aac1a7485180560c0a427c3ad0b31213620285c8853f0a7c3a9484b803202f2424c1e30481211e09382e2908b176c2ee802c8ccf199c0174843842607da3f2c3950fc921061198231050520fe18f883d8a06187a41dc0f304e9198e01286d30cc520e6283846b092120de1318071053e0a1a324c649000d20d62b185870c220db41cd46b38dce1aca419c22504460a0a418c2eb00aa09d20b1c16302f920be0b282e0905b06342b785889057178430d482986f215ea413c63d0c4d053e08d80f7029d209620183769047190423386068e9b0ba417080fb0e9920862bc857f0ace0e0240fc1a1051d2076135831705a9206e0d3829690330e5424b481780e2125a40ac31f1027144430f44fb89f6152421b8490902316742c54429885211a2407c3070505203619d86268e030994131870090170d0429986288e63158c2b287308ccf1ba4333480986e6102a403c26504e520162b1859f0fb9200e25587409003098c15082848fff0c1430e47cd801601443e647fd82ea09da3f6c7ed09451fee0cd85908ff30c2c30e47f78aca15e23fac28500e60a0a335c66b005d1fce23584f30fa11fc609c86390a891fbe00580db0f991fb603382848fd7019c24947e98672189a3f3c3050c3d1f962b585868fc7098c13947e1810a1eaa3efc1750ebd1f760ba857a8fb7174c2bb47618ec200ba3ecc1890b111f5e0ba82728fab021415f80ba8fa705d413d47d180e2124a3e7c1a70b311f3620584d68f9717842c347c98bc216223e3c37b071a0f023e2c26b0c2104ce0998059013d192637586488f8704dc32ec65d005d1f06104820306a517162e285c108220fca3dfc131061e0d423dec05904e91eee156865b84ca0bb413946478cb60092322c6470c891b8e1ca849085ff00bc2f7866f0da61b8a17ec2ff004e0bf23dcc1a50b211ede15e828e8f6b0eb42c747b38756163a3d8c0130149047608e812906b918b6198862c8f5f117c303432f865e18a23d6c3a50b1d1eae25684a48f5316b42c847a7830206ea3d2c32f0c4d1e8e0cf85908f430954303479f8b5e16423cec38b0b311e160c082928d5b0c4430f4321805e0c8433686e10d591b561ca8586887310e43c246718daa195601786550ce11e6e2f5861a8f33158c30847978ac6161a3cac3950f27158c2c5479186460a423c7c1a10b211e3627e861e8f1714c43124789847e00da3c3c6330a0215243c2c43b0c351a0e37486828f07187c221861c8f03147c31446858dd61a123bfc4910882186a3bec5070c3d1dee31d86268ef3149c20284d68eef14a4317477584be0d7a3b9c26304ed1dc631984f70c3d1dbe1d3858e8edb0ccc316476b8c6218923b4c4e309a51d9e12f81cc8ecb14a425347638726161a349c6e70d251d8633586b78dce1ada282c46b0a0a0e64248429d84c60a7413b475f8ac615e23aec1f30ba11d6e2b285c480e701d40398759831a063c39fc73f000d1d5e19e85330c5d1d5606d84d28ea701c4142475183120a0a3a7c33b05d11d362e585d1043a1094016466982d2059a32ec6690c970094325865c8c8b1914003474b800e009432286e90cb51d2620287478a5a13423a2c3170c391d0e227849f0a791d061d384a08e7f00bc32486eb0cd11cf6334802e8e770dcc2e44739858202ea2cac1a10b291c0e15082ad0e05) (ReplayFast.packedGroup 6 0x119c1bc83c50e3101ee2c1807b02d70ac4368413b8e161c5c377864106b5031612e860480f701ec06282ef06320c6c178861b10761954372861b0b4617ba062c61b05620c2c18b831b04ca110409d817504ee015438587170e420314377413f8e421e74377413b85e20ac41328077092219f4340846f08da19d445d864e80f7186c16682cf05de0bc418c831b04ca04fc0ca807b116a21bc32a86e50276182c23984710c9205ac0af887d0bde0fb42e1841d098501ee30d82cf06160c5c18d843d098e130c305847308e2136403d805504e221da03dc2f10562099429f827702d6192403d419588d6124426384c10882103c437413f85de0bc4158830b06320c5c18d8265027e015402b82710b4620d42d488290c2222642b486910d3e065412681b89053182c4148488827f0ac413287fc80f719f4346807b027e027a43bc48906f216a42bd483589c61c9a0abc2d302ae07fc0ef40c5829620d2060c0c50182016a41ac2bf110919c60a5855c8a2719c428947a786ea112c1d7435b82960afc1ad479d829612c43ea4787882621ba3a1c1bf0376088c1264741895e1d02391c3950d6f161c30584908d1f15bc0c285888d170dcc21083888cb3196432f466f8272016a2c1c0e30e6d0e361c683be8a6b04dc0798544877f11b42484247906a1342121c38b0fc1038e071872c8277130420784c681c7038c40882430dfe190c38583bf0dde0afc12388830e421a3c09d42478dde204438586ff0c3e0c1429a86ef10221c2c30f8305097a04ec43c872082770ac430f830b06320c6c30d881111121adc123813b0d1619bc4538666877f1bfc15880e30c3e0c6418d88890f7a1d0c1df87270e461c642c1872110061ccc2d1c5a3111d1c8e30d861f0b56004c43d8722877f1bfc15887bd1112187c18c831b0c36099425e82470f0e1c840ba85a9111e09dc399809d10060efc38c47878dfe0ac43de8889097a091c30f8319063609940ba85a9111e09dc399809d013206ec24b81810f391d0e37f82b10f7a222407188110e16187c18c831b060a09943d387270e861e1c2a2888711690efe45883be8f4f1bfc15887bd1112038c408870b0c3e0c6418d830504ca12f41238743856205d42d4888f04ee1ccc04e87a70e8520ee2f388b88a6b21e429a4835824e1352347c2b10c3e0c2c18c831b0d6e21dc26d854510e204ec330868e882b152420a85448e5306a42cc45838c3e0c6c30d826508d6184424885670b061ca23f6c0f9009e0192391c8b110dd1ade30f830b06320c6c13282f110761c8c13a40e389fa140428184f10fda0acc3de86ff0e422224071861d0d6e1ccc401871902ea0efa35bc6ff0a02140c2d1888c81c71bfc44480e30a02140c18c802f0d4a093435b85ab02ea218a35bc5030a020c6433586b70c3213f439086ff09e2099438c88030e66168c41a48bd831221b245dc16b00b609da41dc26510751fb627e84f104ca1bfc37787210562220c25687ed0e1522e60ba85a910e520ee178883a916f0bb416a47bd84ca0bc43de48b586360c6439e48b388aa0e441e148b1887211041e1471b84d61c6a457c061020d1fb618b87ec915b019c25148ab883e11a2391c8710a8a199c07587228193043c02180c89153158c2cf857a914f110403bc4970922011c03b48a5807611bc24948a384ba1822450c4550a9121de1858319063621da44ec46f0086124a43bc8770c961cf4280889c913f00040028474913b1a3439e8439027615222dec5bd03bd1dfe287877e9137110424848718a0221c23b7c5ad0edd22662b485670c91090e121872c83eb05940fa485385da214a44bc3ad006d225611382310371224e14288410cfe01e2438c4390a851f5e0f485ca8d470bb4098834e84f3032434486a30495090e1328279097a1bfc39b82b101c605d42d486d105e20bbc12184f10a06140427e872111261864446873310061c641df86ef110612b43f6870a877f16a44318013044e06ec39e81810c9616641bf845707160efa121c2b102ea09942d482770da20bbc17882eb0e6e038c38b88710c3e186c408830506360c64385888f0e660bfc21984390882090c3eb8721048e125c097809906b60afc37747d79006220c38c87d70ddd090e3a18181035206e4121803702420d723a1c2970e861662449c5a90e4218743a283190e16199c32a869d0d72220c12686ef10c61c6441a88030e650f1600983c481c70ac4185861d0c3e110c28180e2911b05d42b187df0bda2232439c5650bd221ca071c26506160bb407146d182ea201a26fc1750afd091e2a28549082a009436884de81c709d416a834d10a60d3c01e80e3048e016c33b866a912311344044889856221de1328876910f136c3254885810a02da13cc2790e591976239864c855f0c2c30f42798e6e0abc44386ff111205d415882650b5209cc17782f104ee0154364861f0c360c1418d8319059e1c9c39a871704f2221430584c1098e136c21e865c910b15e42bd85d306f2172424483e91109223e0ba85630fbe1e6c446c57b0e7a106c32542798562099413982eb095a12ac37787190026218c121835d025e1e1c2a485450e7a199c22b82789117176401286da911313dc3934887910e1bfa0edc1db02bd221e39b872709ee16a4438c1750aca0ac42bc8871100d221626c84c2910712b4440c0850945)) (q (ReplayFast.packedGroup 6 0x16624b5c4ab12d527560ce8296938b00dc1d489c493a30d0404382969337266c4e8800e93a70eb419bc335066e00da4e8c3ab0b31273e19182e2939b08e430249cb8116129a4e4c4070b91213e0d3884f006d028615d80130141271e15d80130375271643484a691970b0c0a580b68bd317a446549c38666189a4e0c5fd0be6087a4dfc4d309a2034c1ff802c937b1b1c0fa44ed89da21124ddc01b07bd07be0f780368abb17ec2ae49b985f60be4016495986722564317829705821ba24dbc323051d24be30e878305fd0826105892e8407082410149b58b3a16a437d49b38b521bfa4d8c2e105c607ac069802c935f09cc13b857b01e2106c32f49ad8b3a05dc3af820b04e526ae2b1859d0aed26a627484e7005902b614780ad052d1e0631d87808e57192432582670a811c1638281890e551a3633a868c934f135c3b284d1134b03f44ba4847825a211a4d1c4eb09da00b24d0c4e709a9267e18382a50fe9267622583750811100e006840303ed266e045829692eb048c4ba499981a60b9a4cbc1eb0b95265612d81d29327017c03f80b6932304b409284d2931f190424748c9898a12fc08988c8931b0184029498b8a461892304c5b30c110226044800e9313083413049878aa605244228604809301240634985835216424c1c12d0b22163c22787888933144430f81150931260630f861b097e08cc21e82fe92ff0e543cb497d8846102a4bdc1750de525e6094834292ef135c26880fd01b925d602880dc92e70674147497183e21d324b7c1eb0207040c181496d867e189a4b5c3a3094125a628f862492cf00640ea4965811a128a369c59f0da51fde2eb87f680f706d403d40e38c26038a2a0c2a90a811abe2cf86ae90c716ac43147cb8ad61f2a458c2bd116107d611d81f49273112c49c443980a210e24b1c3e3088e0f9a3d6c7ad006d25861d2885a920b0144482495f80be014a436c31710d9257627b85448fc70a6c3f147c382621f0a4adc80909a1256619c828e92af0c444894955841208140dc495383e6172a4a8c199051d08961a78353044a092a4a7c63d129b0ca4313494b84c60a1a0aac56902aa15e24a4c5af03a50a7e131829e928f081c1058352928b107420b854a9143140445046378c6e250e2818941862a187a49fc5630b1124f60ea81d302c205f249dc63709ee1ab249cc375076124de25684a2926b187c08a8492926701bc28884929137110c44d4931880e1342497c207069924b614b81c7052124ae06d82e6925312fc2dc861a8d871b0c22c492781b61352492c0550911248e05e80bb009a02523fec2b10ff924862bd860d04ed247e1f2878707cd221e1da868586ea1722247c25f0c011106307848e873b13f4319861b092211041ce465d867618ba24dc6b70922125c2f5860b08da11bc443442f89aa1344027849b09110416217810500590446238865c81d3131c25f811101d21a1248ec4670966156248dc5af0f4524661988626922f1c5c31a8736901f1c5c388880f0e1524562d781aa910b119c32085608ae715cc34046bd910a134a1fac3f50d7a1a223ccc2630f31244e131829b050501960818064877f0d941df442d885a0e22488c5070c35243e25b80b4921b03ec06e490b85421f8a484c563121205b4485890c82db1d7c357816c921b21f439e81b9040e192a485c187112a1622484c17302db05b43a5490782de099c13b4295857a0a52038c071013d24160918090920716bc3c7490185e605dc13d48ff88d613cc24848fd849205cc0dc48fb88ce0f7a47cc08d052d235e46b81ac91ef11e426948f188d623c247ac5e10c3923ce1bd85670af51e16033878491e3141c249465788c217fa00ac6570029043623584f30925042e085810d0c3d23be15f80850f2123b619c862e8f4b18f43d248e9845e23a2475c15d02aa09ca474c2230699239e20e85428a830bcc2a048e585e609cc101c2030699165e0cf859691c718e4470c2f5026e0d3a46fc0b50242128a46ec1f105d1236e21f858691b30c1431748d78476172a46ac69303251d3e0f8874e80eb098c14d830f00ea0a12469c52311a318ec31243918a1e0e4424848cf84761642466c1ab0b31232e2f38666822f0c7c14281170c3d232601e80c680db0c7c0368284918f16cc41148c5817e0b8a461c2f70ca61aa2460c25706b922fe31e8624917714bc26848b9895a023a351c3090d4520f618d883c916306741958294908305dc1798272863b0c74420861c914f07c42e5488f8b5205d42bc488d8ace15a432248878b1601bc43e4885889a1352090c12102a11fde0bb87f690ef00a401385de90530e5c1cc873e8f3b034c26a478786e20ed2372c2e904220c0a368c2e304220ba2114c22902b6077234fc5790d031834139464f86720b822d1c56904ce184221cc123011d103e21f81190e790d6e142822f050d0c6602b826904e90b3e00c83e2859b11ac30841bd88da192203dc58300f6222415884b50dde1ef40de42718a16186a0dec30b06320c5c18d84b309521c6439085ab002609c41ca83910cd600bc34986a5049a06f2138c3c3078210e43c3419588ca158209dc14b057e02f203dc58300f60ac436884f105620c2c18b830504ca0bac17882ef02ea16a413b80550e2e04ec3208057032a20d428588b510de22642bc841b0af506562ac848908a2) (ReplayFast.packedGroup 6 0x17241ff868b143611f41e985ad117a28fc46bc9fd0b05209e0f785ca87af12040db83d7143610842e443d7815a06dc07189f907a616b44138487048e0ffc01880d709a604ac28d805307ae27ba06bc0cd01ae0f5c01648278b92172c20281ef11ae0a9c387c297051e275c00741fb89a207ec26a40ad8902038c41380ad01c606dc3878a370b660a9a45ec6f312f622a438643d78fae003a056c0e3036e28dc1eb83d3117a1d243d2862f0c4e14bc37585cb099e121c17e80ad13ca079401b40ad804e041c0fa80ad02a528de4fc81b691771c8439986e30e311c3e2d686270d161baa0fdc127009d06de45d859b03f628dc51c83d707a616b42d9851509c613c41bc87370e1e18c448b8561025e052c39887110e661cd437f87210dde178415d849b0af624fc3108397073206dc18d887d114a0292387c4e30e6e13c41c3870f147f190444281490fcd1c3e3878a02939b273430d4a39917607ec51b84e301c60e24014802b084e28e451f4a418e321ccc36a8720947f146c27887371476245c4298a3d84ae1c1251dca31140528e628b88090a3628e42da84d510aa00dc0048255033a07e41204a3989aa25d401b81a9052d28de0fd88bb13fa13c439b8a050b5e28ca51ac61f0e1f186c4e6870e9467283c30d4a318e220c5c38541fb917607ec21585b3140a19042718a30891b12343084a3187ae0f4c2ac41fb9462138c26884d308562024210844507ae16cc0198035123a156c07b82fd005a0374004817b03f62702518c42b0b6622ec502442b8d160e2421584d086171c4418587168e1f1c3c1858714945f095c3024a2d8a5a14bc01b48bd8a3218ec2718558854f1c4437f870b0e2e0a9c18388bc9177288c45d85b314571cc41bc859b0fb922ee0718a230d160e242da8029005610ac4d087471176134406e8529001200dc0fc8a2984aa289e1208a2583021c643998721072a0aaa511c3790b3616bc510c73513d31bfc0ba89e88a9b1c44396854d0e2d08e611e8239043d287619d8a1c943f257c0074a1b8b660e224adc12d12b52856294862494271cb431c87168363002c20381b0917b1c443858733117a1bfa502c9fd1323160c38840e38902038a4adc033024a202426b41b189ae03f409280dc81c726445098a1b12b622dc07181b1140a1a2c50a4a1d8a5a00da50dc0e31426285e4cb89be942b173c16f84d49427256c0d880e31322281c42e8036940f13442028036940b0e0c00749f98d1617224adc9f701c50d163aa834509a122de01b844d124d214e50a89fc8fcf0314016454d90a61bba144c265116d02f605a828901790d1e01a834281c706c4182899101c6276406d834509a20d1c1928329142a27e21a3c0e30362276406d834509a20b6c06982df13220de42a687e7068e08e40078385005a087c0b4859b140a16bc0bd47e786761d1c01b454d866a0ce450a87e6868b0dcc00740f98952153a071c99101f2281c1a48035047e256c07182390a9a14541a286410c0a0f4c2138a130712002c3738553060a16d450b805514360d8417587110e1609ac150827494370b0c50cc70b0e420a7c3774a1793220d2411c83051196276438080dd01f60d8414c870b0dde1d4c3904a0781c60d144c8832b140e285628b8036940f0d140718641123a1a2c26840e381f20c1407189f989e227e2071c9fd0e6e134407185b30d15153e25184a1006e022c1d4800e868b264407c8345140e256a2a6c54d0a9d284e2d68a130b31153e2a7860492b700d44ad4a1386e20eba508c0510121283e39a89cd8bc21cca07cc9d9024a03e429686230a3228344e68036941b0f4c213846881f327640d884d1101210841b980350712003c0fd80d1005a18942fe85b30c7a05ec17e821e809f013c07c4a0b8e221c5c504c6c90dfd1af62138604836306c44c8803713ee1af40d8880909a2264401b833b064a281e182891709e2280e30f87368d7b06c44c8803713ee00c411f823d1406059c00489d901ba009c35e4a038062003400483890052280a502c7310af5280e06e89d8940307b40b349ff867627ee19e803693ef08f42e547058c82181235ec5b302fd06c60d8870513f60f5c1e383d3006600d41a4834500121af406e80f901ee27fc293851713ed27fe00484a10ab627de39b89f701c6066415e884b01220a4a071c0e30e2103e607c80dc93fb27dc39b49fb806606c40068009071200a406e86bc8e0b0de4296874909a20fdc38285ad0e62166c2d987dd8fba1bfa382c00d07111be638286f893f31cdc4fb861e93eb0e543e541b193ea06c428b87e78e6e27dc27887e693ef18cc39649f5801a13441fb83890b5a16cc4f9c379100927c639a88f50e6506c635e8035001a166c19c87470e920fdc1c485ad0b661cc40d882df06f2059c0b4857a93df09844f6c6430c09201639988050dfd27ae39b872109fa1cb24f4c5650af5279e13182828ea3098c3a849e5805a278e1ff885e8553048c0288094837705d415481ba93c3167449f49df8bca16220cac6410329277612989db86560d7a4a4c25f1291276635e880909a9275e03e82c88423049c1748847042207da4cdc01307010a3614688678a62275c311886703520a5c4cd849f10c1275e14685310a66213e313833f006d0a3614689cb0c5e0cfc1a08896851b18bc19f8341109e225c00789c5051a))) (q (q (ReplayFast.packedGroup 6 0x36c127877905d214ac0f88036823717ac1cc858681ff26a44df40a98b6a061c48e814d015217742f985f5108a26a407f87330b0626a42e985630de60f7c08d46f3911e1bca1efc0d3144103fe2e984b30ac2052407b80ff0202135424485c706f2266445e89ab0df502a639985b5030e0534054891d0236187c1828991123a0ad64dc89b082371bfc2c186f50c3617ac2f687170c3e0c142b185b7062a1cf433a86bb0e5a1c4452c888f115228d420d82691362176417580210492240415a805a815302b42da84670966138c08d8a490912145428d8887104e17241ef8407099e006c0548a1e829b0534399491d8bb60ffc231838709ce10c20a6c5b5030e13c408d814d0ba617744d489bf0b361d7c2c1897a829b16d40c384f1023626440c384f1142e265c4d4411b8966138c3b4891d03c6292449885f30c8203dc08d80ad029a209c2448a3b80be003a51ac563111e0adc139854111520bd4515c41b111510de21b858693c700a44f147e7908a1f9a2a5c139128a152c20989aa89cb176c05684e4939b10742bb44e58bb60ffc27284308fff0ffc218475b8b360de43ed80ac8ab3119c2578558851f1ffc14741878b361d6c1a587330e6a1bfc507861b13c2061c0c489cd0f9528a635a838093e3138c48e49cd91ea10fc08c807b06411d6e398859b097a27c4399873506161c5c37f89cd141e1f243e58a5905960c4c3fb888f087e103c2bd85d50cf61a5c1b2822907e61d6a513c4ab09411b1603e800e88b715b42c343c3894e0f3c25140fd81fa135a1e0c6550d8a0f041e1841308b5288e4dc89ce944326e426a85c705cd286e10982e0941b26a42694a0381a60c0a4fcc377001d22de45b87548e8f095c120440188021d1a4fac52d0c4927ce38c83950e412436174824101b200da127c0db049e1d52460c931001d214e49c84a68fbb0c94460424d8cce1a7412644018802003a3a8c401006d1c2639986ff0e2e1c2c15b87508dfb0864181455d8fca1c822adc03701b2135a1a2c3450359154e00f8a4486e70854120434584760d12056c48101590b5e265824f8da226a2071c1e705d102b6056837301c61342123c25f057a0d5a0f1c55d0ab506de164829081c706dc0f180ad06e6002c07184d5048e2154486824f01ee27f42a98916836f06dc28c852d141a02b41b98247006e14a400685c903c6002c26a8855004e07e41b880e3145e0e0c16b85af14510b5e2da8599030206a437a8701101d06de1bc80e3015a078c1b982470b921354005890d10aa03dc0db802706e20b5c2d787370dfa190c3848035141a27e237ec4f10a2e00dc3948a3a85af13c451a8736836f13c42a982d70b5a16cc0db42d785ae16bc50245538c82145c1ae842784ae00da16bc5b504be0d5c15e8a3b0e6d078e0568373048e038c0f18631049e27f448b885304ae28f4213855313720d72127c52d0a3200dc5098a0d145d078e056837309aa034c2e482d70a52091c296803706e2038c0f18599047606a42d783790b361bf417041e387060e142da802d049e078c5134345846e087a16bc0ad06e6172412384d505ae288c1a245cf847616621a2c0d313e60b742cd83790bfa038c1a2838513710d1627886430fba0d1428b85cf006d27ce2fe80e3140616cc4fa803713e6078c52d821e93eb166c4fa4a03870616d24fcc605046e1662384c03704c21c2216bc2d7015a0dcc2cd85c90b5e0de451042d7815a0dcc2e483790b36297c16b80ad06e6135412380d30b6a27e401b8a0d04aa18124fcc709070a096c01649f3870a00b238ac1e305c11c26224860485af02b41b982470b9213c41bc859b0a2e00dc52f80ad06e6172426a80d301c616d412a82d705c217841a28705084e26e22f0c2550b9f067412043458e6e280c30d8a570bc21c54356870885af078c1a240ad815a0b5c4fc89f3143610842e749f985ae02b407185c9084226c22e7c4d505ba173a35ec52f01b61d3c45b442b90ca003a1a2c6bd00590b5e056842b1122091c4fc82d7068a038c2cd8a2b0b66298c17081ed006e27d629389f494c728ac50d802b0b660b5c056842b11221354069824713f20d14071859b05ba0c0c12f89f50a4e00dc530c197048128ae4fc8a2a885727e41bc859b0856297e2d987dd8e621f7216bc345015a038c16b80d913e616cc3458747006e07b40cb8255048127ce4fc89f2945f18f45174345815a0d144488927001d27e652f85ad13f1297e05685ad08561a2c123859b0b5e249c071800f071200ac0bf8a5f140106f639e846f0379297e227837914ba1f3c41786fd85d627a437e870902ea242a52ec44f0b31280650081a5006d296e0e1824094b305d437f4a578e260c4438349f58e6e1ccc390873513ea1c6252ac0370346280650080368a7300d429c4a5383f627644048033009d1bee37d86c90e25294628a84d081570a3c0558296949f01440074a4d8a36035c2694a4b83de059a524c4050a2e134216bc4d309aa14b440442d5803a0b1c0e5422b85ae0b5411581de948f275c0164a45858a02ca521c1a3052d28fe51c802d13ae00da51cc0d1001d053e1ac835d0586053a51bc03710c2003a026c04d001d28460bc816693df243c05c82c302a1275e0f285ca87af00dc0ce828f052e0b0450840ad890202b21e9c145110906de46b88bc815b0f5c05681b706f2) (ReplayFast.packedGroup 6 0x36c16a8179001d02be04d80af0ab61c5c388842f0b662822217c0610e62166c396809b015e285439087350e221c5c399871904f30e5436a858b0bc617940dec265055a0bb4351861111d606f2057c09b015e14a427880610c761cc439a872d0e421c4438b859b04ca0ab417686c90f761fdc30882750dfe05bc236846f0a6a16cc32682790857175432f4071827201c2057c09b0be617f405784d3017e0d3638b871111b20a220ebc3c310a502be17e87170e220bb43dd826502d226a410f81d711b20b4a030c0610be602bc04d85390c4a14b4168c919006d02be0308845015e034c04d85dd09d203fc3a484d50a5e1af42038037067610aa057c0af00c22114070809b0be628542e9859b0e921894278852f04f216cc42782a684f31ccc38b87110e3222ec39085630af226ac1568265135a11b4237816f06fe1d2a057c06109d22112030c09b00c218f429c80af0e9208e601b81e58c7a2462057c09b0c7a278c27184e90fce157422f86cb0a7218ac198803680c310bc04d8061015e1b2c29785190a5a278c05681e50b6600dc266817b05fa272400782390de6279211cc2fd0472189a0f2c5b508d2181412a8036815f026c3128061815a026c31d85fb085e0bf42fa85b504f214b429785290c46133416889c90ffe00dc00781e5005a03440308489020e12ec057805283cb17f436b81e514b50b46297852d13521324435803684f317ec056809b04f224c43a484d30ffe1b1a13cc42f0bea026c31d85b5036a0bf425e84e9135207f43eb865b0df61c5c388872d05da0ab413287bb0b0605a400789c10072075c3178109060a0d041a6834f05a21c2c419813704f11bee42680368cb726a4217809b05fa1b5c0b4862f067e1c0c38b865b0e2117d604d842f05fa18ec05685b30bea14b429784cd02f61b2c4e48037123a003c36b802d0de703440308489020e12dc0a946d783ca27022fac91d013617d4498874909a61b1e06b8669899a28fa2fac09b0c5e26a404d842f05fa16cc3eb817b13820794426803706820a9a217c09b132e26a44df86bd13921d24297842e8abb189429684688ab71464312455786621d1a29cc3330a5e18aa272c0731001126e36380fe887f07cc0b3443b8082016a21bc43b086d026e04d873687bf26640698361847a0b8a117c257130d026e04d86310b3627f448b8733087e16d438c822f0a2a1c841b08735141e1f921b0c51b0a2e00dc28a872109e21c6412f84e3130e0d8437784b5058615841af85f513ed0d861ca849b06be2774182829f0e1508be1b0809b122e27f4318843f0e321ccc2cd822f0e6a283c272855c845f08bc3b489b901f60c04422855a86c3026c48b89fd0c6210fc38c85b504be1ccc2b1859b07321bbc1ef84f10a2a1c841ca849b06c229044c38a0e89370af440b870a87bf026c48b863113fa10fc2da87190e66158c2cd83df141e1b54272872087bf18c412f83990dde10fc38c87330ac6138c2cd84e50e420e541ef871105660994308846d0b0e046c3c986170c2a06043fa84970e16019c15e829287bf097c3aa83df137d10fe399856309c6166c2d989f108ce12cc37f84f10a2a1584390814b0dde126c3ad838b0aa2052c4dd43df804e21141ef88c0856b2114435418792a21b5c007414f85da0ab41a6414d8af6106c2ec409b830e026c51940a988de184204dc09b0aae061c054814d0e66187c182859b061628c4390839510321e4c0338181052905360a6809b030e155c0548733029e187c182859b0ac61e6c388872d1462099415e88790dde0acc3de89ad10de0dfc22b88e70aed053e185861e829b026c0c3861f060a02a4185843f1461026e04d818701521ccc2b1875b056a187c1828865001e036c127814d0da20b8c29c89a9116e053c095898d06050ad6203858301a613a426a414f84be0ad42ed83ff134210c42e682dd0bf6053a04dc557030e02a42d984e30cd208bc2cd809b0e651396271851509522944232c9390941026e271853f0c36187c3cd85ed060a119425484b509ca1c843778717072a2064159831509220f04023866b071a026c483864c8cd302b4345879d1089155e05485b30e31139612f864113720d742ab81490fcd119624489b10e9a26e44b7443f857a097c2d9822f0c820d7c1ac8149028a052c01687e7003a086423081cb033a00da117c46509c908a649b82d483ff24fc117861c830f061c39880a90b6606d42cd84bd0e661cd438c8a0f0f921f2c47a822f087e103c1c781190cd619ec34b86930b8a056c0c883170452175c0ff8578830f061c42285dd0ba613c4054859b135228342688931019a034420285c70e66003c01b875f032e19a20c3c18709e227244d48a0d09a20ffc01680cd147213364268826885f209c0074187804e07f4056818709e202a42d9859b0ab61ccc38c872d13d613f428085030b061f5c00780390de6022c25184a7127210bc23d84cd00a51bce38882650e1628c43a282a10506224c2f687bd0b0a1d6439e837b0c96115c1de44cd899a217a2c1c40710bd156e01584e3126229344eb8a0687bf05e40f4821e87330b0c0a5836085f3101c363418789e2061c2ee80fe830f02a42d983df09e203fc3eb84f101fe096c0f5802b0732003c06d892b09ae0be40c343df89e2138c50b4399880e2134453855a830f101423489ec829b)) (q (ReplayFast.packedGroup 6 0x189a12cc32902c2189431e8a0b0652126c23d816104b20d5a23dc03308f509663178259067e068401b844b0b250d5e194862f0936058426b81250f1e09663d18342843f134443584ba838309641ab81c1043d12ee2698125110d0a8e390871705461c2a24dc32902c216bc312863d14150dc6019812506821d6c26b800d06ea2332194c5190a5e14b42788037065213644d481fd0b190ca6297852d065200dc0f285190f460584059c49b003e002c471858f0b2207ec26a83710352122406e82a9058a12ec07b80b286531464296852f09e20ca426c89a903fa00dc2c6c2210aa6079422bc7190e5a1c8438b85450a8604c409b845710e90ca6296852f006e14b42978329075e05842d787290b321c0437881810f12189c31e880e865314bc0b0800b077e0ca22a9c6311232284a1dfc0ad13b221dc06e43298a32002c2d7852d0a5e21840b08329123225b431386e7047e16641ba81fb09aa122406e84bb01ee154a194c5af0a5e18f42fe86230dea0ca439485990e020604407432980160dd42c684d50482037401381f885131c44144871682c3058407e8a2d015e27ec31742db8e16296448541618b9e19741df862f067a189431d832902c213a40a8830511da16bc00f8479058a248c50c416189a2134c3aa80d305b60b7c3a8803708960fdc2cc802d02c227022e7c52d0a5e173c01b82d786760b5a2e7c52f0a5a21842e78037101a003c31e80db124e0d84428840a8b9f0efc35e8a2d0c4e17f42f985fb0bca133c1ba85cf05d11796056837709aa10c42c680d3109200b21dfc3bf11da1894317863d060a16440c0870b12261c5a1dfc52d0a5e14641df80370c7a188c467823705d20b84069874710a211a430145a98b4e16a437b40298bca102c3ad802912e9126e29688e688f718bc092875b11c6135a049c00b01b6126c049875508f6014a386c9770ea21fbc00747078d161742376c6ed0e3e1c34151870691cf0ebc2c748e386ea163a430c00d006e0ebc43048d9801e0e842c748c180621cba45ec7b9006d22e638b83110e1522de227858e8e5f1cbc1744237846e16421f5c0db07d61d52428c02910a11fbe22587ce87d70fac3f748878f121642439c9eb09221c82437c257085121ae225858e90bf07ac2ee85ca90a7112c1ee484f921a0b841748215140521363a382e090670984106821505c11c5638a802c904f084c3a382e68fff052408347e782160d3a3e6c32512e11e7612a819d03a50d861b082e68f0f0cd44b8477982fa06ca3a7c4a109461d3c1d184390eb7135c4be84d28ea70cd44b9474f8942128c1ba843909ad1d36250893909a11d1e10e83028e5f1b440fb445b872e116a09ac1350a8918e60a8810107bd10a630384290c010a6e14d87e304ea05bc397459f8d0e1a64064822a82db167c0b6454b8c72152a2aac0190aa91c8e2d589c6842304b410846fb942a189c3c586250a661e242cc8037047a17444fb842513391bce2cf89088daf179c4394555896e27ba03dc61300f508460188210845f155411740738a5a01ca369c48314a51b1e29489a6856b009c15a41b1836224c235ec12d14391ad615e89dc8d5f12b44c946a38352225a201c0350805041610e810489ff0b0c4b3413189fe04c42a244fd89fa20aa0e8c44b07c906ce0ea81d104aa06ca32dc3e507ce1e1c302c3470c5d0a7638586ff14b20a72151c30704d60a8c3a9416182c2003a2fac4a3094224e42f2409b81361dac01245e589a2269426b434780660d1a2c1c4191399108e02887cd09ae108c269455d84d6267a2adc11f025202ea29cc33106670ccc01b44e5867e18ba24dc33d049e003a1f5c42309ad03f6453884501a61d3a039c40500e603f43a440af880a126a039c84510990186194862e804b009404d8061065218f4315852d0a5e0efa030c0610136009431e80730b6a0edc0578a150e62166c39987110e421bfc0eb86ff13d22964158888f04ca26bc2ea86110d6611b41c040738136009431e894d00c2026c012863d0b3628542d980af0e621ccc38887190e421f941ca82650bc6162c308853908da0b54278852d103200dc033807311621c2a16ac32f0c561c2c18284e4815f018439a402581360b54297852d004a02bc1dfc80d006d0b5604d80250c49075e2eb86ae804b026c0eb86230a5214bc29684f10c7602bc03087310b360b542d98735076e1bd429484f10e2e1cb439086ff14b21fdc447857b0baa0efc1c086b5004a0bd429a827a85ab1cc404d859b0b6a0b5439a87330e2e1c64390870b11761c8c1ca8075071a11bc2f187590b150b561eb86d105c60ba401b89a9060608ec26a802912b2002c20541d783ae16cc04d80af11da0b5437a87330e421c2c37f82630da50b563bb896b13fd0a062c582810c21075e04d859b015e23b416a875500c21cc426984d101b224e40eb855b0e69075e0eb84a111da22e216ac5fd013602bc03089a903fa0b541f540718e2e1cb4385872100e21bba2adc7330e2e1c64385872112fe0e5413180750bc6162c217c61108da11bc3ac43eb8c761cc4476862f0e060c1419d833d0e6a1ccc38b872d0e3200dc3858721072a238c219826300ea244c0c787f50cce0dec236836f07d6191a16ac9a901361d5c3bb88ed060a0cec2da870301361c5c3858263050a244c033818103ae128c4e284d7095a) (ReplayFast.packedGroup 6 0x7b40b1823b06ae0a5c1ed82c703660b6a006c5290066019424484b70dd20cec297852d001a0f5c0db400d806614b4297806509120b7429484b70676003400781ed109e03360c08330801b00cc25b82c7099e009419d800d06ee0f2c1e88329035e10bc06980cc8653087c3bc42dd8652216c1ba80d680cb0b743f6806506c10b7619d806305ba1b941b042dd80c611fc297852d0a5200cc26780d7004a0b74007885701660f8c17586fd0032295416d42dd899e00341bb838b0e6214a419d852f0a5a0b741eb80ab136a06041e742dd871614a4267806308fe14bc31c833b00660f7c0d782c512460f3421780cd819a00b416e8372885f1cc421884138ba605821efc0250a52018c23f833b0a5a00cc12a8019123e118c06686fd039e06041558732879f162c39940d781ae1ea40d2800e850f1c04143870a878f02b446785ca876722a437f438593561bb438943718a5e14b451b8a2d001e0f1c3dc42a385461c42199c7970e650cc639086ef106e1c2a197c33f13a901c63818070831311fc194805310b21ca40d48188865328dc00783cf0f710c1e22583750eb5024e01984ab096e0024049425986ea215a114c4190826150a0f4c5650e6906c62a1872c83130f3c2c840d787420dda066c3df0e2902be02f84b7091100ce114876b0452234401940758e321e54390403384b202bc0128075045200cc3bb81b101ae0ec406681290ec9035e3a4840509d226a43638845088e09e2066c07504521ddc0d880af0bea12b41d880370eca0cfc0f440739262134426983ff019a211406b4033815e1ccc38c8721072a01cc11480af0e661c642d080250f2600cc092862e806706040198075045202bc39984d7141a0c1c20385dd0fae1bfc007818913a21c2a183c4d7141a22ac2ee825b0c0501ce03a8229015e1ccc12c87110e5a009438c83950b421e4c0c0830700e600da183c7190b4218b438b87bb02d2296412a81cf039a004400e82c10f8e22cc2ae870a84b301d411480ff90be03fa114c52d0a5e00dc12c8371045109661148519015e14bc296802504b10b562e985cc845314645098228846b08d42e542898ba626ac399422980ea14b428c80af0a5214bc27881bd045109e62e6820d0c0508a638c87330b6e12f439687170e4222ec3888819071a183c23787bb055a0bb40bb816f04ea193429a859e837b03f401b4075837a1dac03a4215896a19c203ac1bd11a201d20b3c30f0eb101d60de80750c5a18f431489f5066501d60b38075037a02bc10a84790be908560de8167135201d447687350e2e0ab438c80af0e6616842b5848b03fa12f43858263042a05a413b88f30af226bc30880410cc9085638580af0e2e1ddc18287091226200412d818100ce08a204dc4510c0501d60b38075015e06f404d89a9042a18f412e832f0e0218f439987210e321cd41ca85a10ad610a4308843308da0b542c542158e661cb439087190e6a1c5c388856b0b4209e203ac1bd00c201d2109c0db07d6135c2228603041a0854495407586520ce405782130e621ccc39087190e6a1c5c38585e300ea0e54131842f0555084e39987210e321cd42ce87e482cf06f405784d109a624e40b3874d094e12b421c87a50eee23b418284d3017e0a220b3c1670c7a06f431241c78e2e1c2c38883070511059e0b381bd09a602fc0e3832882cf06f403081bd09a2084c26980d901a61d5405788ed06520c1416f803707ee1004016870902f228940b34329837a18ba109c1bd0c5a06f426980bf0cba0d320e3c305051106f6057852d0a5e14640de89a909ce11a41c28631142600dc12e8329066228bc082821306b216d40e38556870b02bc01285190a5a06f44d483850c7a097421443858a3206f44d481fd09b214a42788a2d0442115a0dec52f0a5a00dc28c855303790dc63188918837b02bc01285190a5e14b40de8259865200da0dec2590a521464297852d09e202bc0de8221006d06f639887330e5a1c8438c87350e221c5c2d0839505561adc2f181bc84b314bc296803704b218c440643298c7a21ba12cc94f04b222444ec892701a602bc01285190a5e14b401b837108d20ca40164371870a2144059800e84b3146429480af004a14b41d9852f006e09642348357004e0ca6128832884b3214412c4357805a177c06986030bfe188c174823514590966296852f01660cec1b080db04b10ca621486030c461d1c50d425985c6133c4fc421f84b6075410d8602816700dc0f689ff05c102be05982590df618f4039863b0a5218bc05781b1060a18c410f84e91352139c42284690b961f5c4fb820d001e00dc3018341023e16bc16286af0a99087e039862f03621344269821f07fe04942f98668815f14a432e80af0eae00da12cc0b30a521ddc12c803108f616bc1b84259816609641948a150c7a0d5c2948035075a18144e5870c86af1ddc3c485290b320eac014847909450ca612c80b3142a18f43bb8529043e16bc5054259816614a432e88ed0eae00dc1d684a7094212b40f4c43911ed058644786fe8167096405984e30a321da43a489310c5e04941d787890b3102ce12c8161016618bc31281b100e60ebc2cc858f0f1208fc2d785f3024a0d042e58a0d03d206aa059c25902c214b42978a2d0d96079448d80b30652101c1d785990f1208ec31385f30b950ca62e886eb047a)))) (q (q (q (ReplayFast.packedGroup 6 0x3fc030800f0c5e0c1408f834112f2153425b805f015901860068033004a013c02889a909d2211401b845f080a09e2028c00d0e92013c0148073006d013e019800d123a013c2748070809f0034018802909a624c4019802500c200d4027837900ca12ac3bb84a3047e01440078a4b0e6605a42b1859d0af50196019804f06f200a4269800d1262139401280610c5a03f40188035123a11f403886690c4a18bc01380d10ba617dc11f800f0cb6292c0bf8019070901860188035110e18ba027c00d01fa00a4316804f00c100a6296852f047200a2026c25d0c0100a60068a2d005226a426482b4805300cc0328379004a0034014862713ee260c144402980520bf40198065070614bc296800d123a121c038804d02a6023c083800f099e07bc2e8404d801a00cc48e8071004e0134032848700520bf41c1852f0a5a13c40128091099a180c33485cb078e003c0be845107aa041c4af86e1025e019c03e81cf0e060a1c2a486f881230034019891d00e2013403284870c4600a404880d100a61354033807d0b8e1c0c1208181050d024601983830a5e14b41b8800f03de298405982a680cb0034365852f0a5a00dc0328029001a013c12c862680cb14bc29680370066003448e806500e3211452340658a5e0034027815300660134311802905fa14a4012808f0122019407182c705fa01c402a8107099e174411d81af054d023e06888ae809f00cc25b848900c621144eb89e4809b17e411a40298a5e14b40de800d801a18c4312800d0a5e14b4509863105a100360068033004a01341c38029009e1204268404f8c7a202422f87af0bfe09742ef4029809e0034014806184b218ba014c04d00c211dc274804f0da600cc1c1800d0c5e256c0a8802901ae02f2014c34700520372030c00d09a602fc1a6804f80660134006802511da013c27489a9090602dc04780dd02f20182047c8ed0066023c19d803712d60aa404a88270425023e476824f0eee0252027c00d11da00cc0268379004a1344404844b10d6117c4b5804f00c318bc1828a18809f12dc1f280191009013600688bf001a18bc0278259006612dc027804d001a0094030808f006e0d04317408f88be035c1f340618066013c026800d004a018450580af011e049418384d6811f00343174061868618ba027c00d00c200cc012800d011e23b402780ab02f2013405b80cc809f00cc049804e819b0b1c4d48025006e117c090825b0c06086c06681cc8243006c1f083a5073e003c0f382db05d60b841828708811f00cc012800d009a023c25584d301a603643aa84d1015623b4317803705be117c1fb8401089600b41f0801b019a2842055c00d0066009425b804f016e02aa027c3eb01b6013c26b40ab801a00cc012804d096e023c47684e9015502de19e862e815712dc0a8803708be0f9c00c829d12d60b1402a8095016d023e26884d301b200dc027c45f10a501360068033006a00c4316804d09d202ac272808f0016108c3ad804f01ba04840bcc03309561d3a06ec151096e06ca047c033004a0134018800d015625dc27480dd060e13943168a0b015e023c3b2812185461bba057c4b7059d02ae006865c809b003431680310066134c31783050676013c24484b70a990036006848100990036296852f006e0794296852f001a00dc019804d13b203440558051017e22440fd812108fa02bc07181c6804b16b401240af870e00b4128890f016e15541ec83c907aa0b1439486030e62104a026c52d0a5e00dc0f2852d0a5e003401b804d0016132c26c852909e200cc23c848500a602bc42c8179004a215c1ee8451036105e60d487a8815f003402684790a5a14bc01b800b05ae14a401980af004a215c1f180d78032282a057c91b14150136296852f006e0794296800d0a5e00dc0558033015e002c004852901ae0cfc0718905009a1354244840b031200ac231802510ae07e41f085e10035038e19f817a81af14a4296800d0a5e00dc0558033015e069406687a88157002c01980db124e0cec171840b08c610945178850801b14bc2968037006600341c18529001e02ac27489a90996120c12881e10166038c0f2812101ae0b1c50582510b66065c0bc81cc81c70cec07140b3867e068c12040ab83ca00344ec80bf00660e0c007852901561ba405981c701ef0cfc52140b393b20de4297852d067602cc06981ed0dfa213c5008197100902ae00689d900660e0c00783790a5e14a405586d3077e21543dc80f701ae095440240d7896e1b9c056c0b7121e006416240ab806612dc297852d0a520cec05980d303da1d1c1818121109e02b412881a3032e180c16283d512450036297852d006e0794019800d0992035c0128529135213a429780ab04a2282c0db82550dd20cba0dbca0b036e0b1c1988181035e0966182854c84ab0b0400c879c836f12dc09086e7090a06ce2aa82c5016d02ae16b800d83ca00cc0328025001a069417e852900660cfc31380ab0dd205ee19781b6815712dc24481fb00c602ac12c81a3001e06741ee817b07f617dc1a2802c834b00942948033034a0b1c038805509120cc40c082a704aa074c0d783db0c461e820d7c1cd02c609020d2c4b7091207ec12c83e300320a9a032c7a90b5a069446c400d806614b4297806509120b740128529096e1ba419d800d06c21b4417482eb10a2) (ReplayFast.packedGroup 6 0x11643e086c10cce19142b7818b03b2099c0af40dd84fa18ec06e870a875300343934337866e136c26140d78df6035a1d2c1f1114e04942e8413186ce1034098412182ca0484417439f8d06191a1cdc3f107da1d2a16ec5650dbe197c16e85d507da17c42df4399855a210218ac88b0bb2238409b86d9062a0c4c450802e82b7192c36140a9905209a405440d5808e224a058c19102b600142e24053810a220425383ab13a621e414b881b0162014c06a86a2807700fc01d43738f0609ac0218001112503260ef80c8800f001c336432584d2193218ec0fd037907ce31e81f3123221a20f9c63d0eda07ca17ec64f11da07c4434400981f6002210bc31d125d00563338015078107ae2d5841708360f120f3c2170c0d050617e812186e60ba2065c2630639003e2e481f103d6032c01b83f90806003a05cc325024101ce25b8073028212dc2d980b8828305040f34393860a038a173c4b505cd0c3e187873c870f2354335426d82aa09b4141438586e60b820dec1bd10e20c821adc56505990a162b1879304620d0a12ac37b0aed080e0c7830d050502e605c8255006d050e12f8398819b167410482030ebd02ee47980cc809f21ac027403b80760a12040c143010202ea03cc67d09ea13e439e807906b50b6e406878b10d20b6a171c0d505c50e0e364871686fb17a43234377867221921b9c0fb04f1083e328820e8657097c2d7832b0b1d0dc61d4882480e7018c03943598c1a099c134857b000e28a21abc5b306ad01ce161807286af118c1f340af8b6602ba1a6c6630d49071e1d281c683cf02040f340b980320b041a6802d12c60e0c4ca81990d8a02e21a6c38708ba0f9a0bcc0fb02f10d1601a803100f90d0e335869303210a2e01a81b080a70a2c02943418cee197a19fc7b5130a00da19ec72109521cb219dc4490c050cde26384c30222137432f428185021252169c5a50da908062d983dc83e718f43c581f2808709ac3a28811062e1c6c18e81170886224c017804700861a6c308881d05b208042de40c985a60b6407380c8853b052c14e42618a3a09820f9c62d006d032e0f981eb01aa032c1fe802c865710a42238606802f196400b432988c200da0cac4eb0329003e007802c864f113c14343078e6e283c199430386f21222180c5af091d029607680f101490b7e16f85ca85fb0cdc170406f80de01ac39f42f9806a00c403e865c81ff03fc40142e7810a0b3c44188b10a3a00da138c2410cce17a413840ad8fda02b216fc8cf1312180a050c0a10f0a1c8a16ec4f509b6114c2a142db93f618a216bc46b0a1201bc24942d18a3a25aa167c52112c908c62c582310b0d0b1e18a87e6817328ec05c42c58c82097c2338608818b03144d142b593460852109c63b101a084a154c51d0a4200da153c5af0b29097612e89a28547190432b803704af095c300407f87560eb403f429d89722212144c51112690a1e195832d006d09e613c8123001109e652781230015098625483ad0941096e2a18545082e1f0a12cc0410cdd094e3cd85eb11b509461508263022d093e2f58762848314344a040e38296190407141018c7e0404109423f822a187a11cc14b057e0d7a11ac1a1052d087e22182270ccd087618a881284330c4c30e4213835e18920dec5030216151206ec0dd12da06f2107c695032507ee44c85790aee05bc0d140df89622202014c46d005102ce2b580b2819f0354460400f819e003a06ac0d5001d022e045800e80bb017400740db81b6003a01cc039001d002e00580de8013002406f41f98dfe1c8c38c41ef806a00c403e84e483cf006439c41e58e4e1cb4279872083c322e439b41db8e5a1c5c09c86ee81bb25b41a080dc83a711ac3cc41c788be0f920e0c4f71055035e3138625025a01f406b885d089e1f3a0c2c18503b5014e029800e80a30e2c0284087810e003a0dec1af0c5506de12b89da8123241c480809104f506ce3c5896d101600da0d8c2610c0506be2918525006d0696227812b006d068e324837d0c95065e27b861a8313172c2e88425081105f63128627101a04b401b417b857a1e420bcc33511b904c60988543018e10d41fa416783e60b9a0a9c56d10fd05461d0838307b902de1d584a5016e128209ac03703562972092c425133a163a090c327006d047e2d78766820718f4312894f089a29744de85d0820318fc48c40ff8a6214cc1d38025006d03f630d82330c3d038e161877481bb262c01b40d7868e189a068c27704e603c410588c2819b183413382690c9a21f433585ed0b1102fe1918296817b097c46340838ba626aa03fc08300fe22f400740b7893e163a059c3ef0bc616fa056c6d102060b8a055c38f07261cfa04ac4dd0269024e1b2839a8123191417a8646811f07d42e8407180320b0c038825f129213fc01b8141011e086c10782190382156c42d83cb043d023e00c825f0586252427f819b02f901f629b800d0a7901ce0a3884a80e3067c12981d280cb002c04a4061856609a402b827680bf128c041803680a306042c9404f86ea0eba026c5630f8900ce1ac835f137208740808300805311bc30782a502ce1fd2012c5b10b2d0036019800d0a3218ec4f8400d801a18c40128a2d0c4900962a9800d801a00cc012805109d226a442280290c7a0132014c0511352003427488450fae0be402780290066)) (q (ReplayFast.packedGroup 6 0x1c9a087c4e90e4d034e069872681b30364393410d8a561c9a081c51b0e4d03ee28b872681f3145439340e1880a1c9a06fc5270e4d035e2038726819b0ffc39340cb8542032a060c2bb0f6102be2ce875e815b16ac1e240718b6201c2047c2a901f102162d681c680f3003439b40318062002203bc4d10e4d01ae2e983790aed013e26b8726809b16841ca86b700ee17ac2f6867e808b037c154819d008901261568716808b02141608292806b073c161801c8057250c07e8666804f12fc262811300910036013802b006a013401885b700f21cec2e483e906ea023c006872106961c9c399806b008a02bc027408f801a1c9c39081e508d612fa03cc02b004e00d402680310e6601e41a58a13001a1c9c2db89b501160b2c4a98039011e1cb439081e514b215142b1846b097e13042bd81370261023e00687270b6e01143904079809a00c4015834b00f2013c3904079801a1c9c026802700561ccc01a806b003212dc2e485b300f210841ab4079881211140e8406b93e603da027c00d0e4e11ac0f2806b0dde1f4438540458696284c282846b0e5a1bfc26e84db11fe04342b182b7072e184402286f302da0454104888a8057023c02782cb005606d42458027009a00c400687270b6e0d2c3818a130e5a1ccc385859d0ac6098c3088153135a11cc101809705ea037444584db0a96104420d857b02de044432486870d4201e412583370f7e031a04bc47304c6242c0b781110d42089409b81390535023e0268031004e00ac2db81b50696284c00687270e221cb4399826505da158c15682750c22054c4d687bb08e605bc08886450d321a84339822b044a04e4060404f805623b40ad8868805700ac0278971012d013e015803513ed00ae01388690c5e013c0478037025200ac1e185b48057013c01a803106960034056899d0056107c0d840ad806a1722047c027006a00c41a583a30896111c2da85cd0c060834145404f90d218bc027809713fe00d4018834b0b92217c0474097811600c2047c4450515013e01385b510d2289a013c035001a023c4a988a7004e1d5c4348897015a23b448a8598804f023c01a85c9012e1e9c2cc88a712a6013c2d781ab11da06042cd82cb07d20134018834b14260034393872d0e42079438c86ff08d60adc25f84c711fa009c43d84dd021e22741cf80c6812f00d404788a712a61724018834b001a25842d6885b0f5a0e844ff899d10a20b8a027c04f0b1d023e01a85c90b9600c4006808f03ea00ac4ce858f0b5e022a047c0310f3e022e5048710806b00c41a5804d001a1774045803501ae17cc092808f0b2100d60068727011600d438887210e6611ac2b18724806b022c42285dd0bb600c4066809701c2003439380fb0e221c2c01a847308e209ac176829a81f702140d9800d11061eac311899d011e0a5a066c08b009a00c439680cd01161c44182862f10d20884278804d0062174c42280e10696284c006872706121ccc0ed86ef0b3a158c15c87f10ebe136c2a487c10c8e10dc33340cd8696284c2a6408b819a0b6c2f9884501161d5c07085d3009a00c41a58a13001a1cb438580fb015a1cca07dc48b0596003439380dd854a16744d585630af2098c447816f02ee18440a9820308e6044432486870d42197c12584db0a9610343df8079018e130a066c04d108a03842e980310696284c006872701ba03ec396872103ca1c2c39989ab08d60a942b1859d05021d7c308839702b209bc322810d045209fc066864681f70374026800d0e4e03dc018834b009a174c476837703de03ec3f485f70be61ccc4d5856313e60de40b083e1003201aa07dc339034a0a5c14881ad058201aa06ec00d009a0be406e858f07161c9c07bc72d11fe1c8206ec5af0be61fa4312817d0c4e04b4226875d026902b61d287b5006d022e47682fd02f221a2018c717129e00c203ec7210e66074c38540318e2e1c440f9800d0e4e00c403e87a5006b00d4399407d83e618f402688bf0206270c03e404d8ef6084c026863b020203741a38733001a189409681af0f1208f42cc85d106ea0622026c8d313fe1c4431d89690e420374006872708d600d6026870a806311ac390400b8c9a1a82004c0090016084c0338339001a1c9c39a81e90e5a1ccc2ce8031006a20340a0863d11da07b438b84f1068a0ab40458085093a0d8c05686ef03b6071426c84dd09b612243fb809f06f2191c02b857b02de1912018c00900ce23b4013c00d0e4e13c4434871d0e41002e1098339001a23b40958867068a01f4013812114b9002619c800d0e4e0a5c0c08009103606840d482130f4a23b41088869006e22dc4b0859b03d21c8439686ff14b21c5c38c81bb11fe0ee42bd400986720a5c006800b02ca0ba4004812711d9002e0058339052e05ec0d6400b86720a4414b800d006a00c440680f7065e08ec47682e105d20d5407d82c910a2002c51d8199001a1f84256851f0762237c27783c909110716377872d0fe218f438b419984260d12013c72f004e0e120bdc339052205ec14b819903b20714496821311da0844434833b00f9076643b88431099009e39781f7004e09e2004c2e100120ba2007c00f0b95056e0f883350bc101ae377871705721c84006872708d60374509872d03b607943f884dd09b60b5c24984fb11fe1524035838b054e1ccc371839702b6) (ReplayFast.packedGroup 6 0x170a043c6410a7e097c2d78581017a1c6402f8721067a098405b842d0912015413a891b05d600dc154811d0945017e1ad8216804b004402f80250c861cb427b87170ba616bc2ff80f70ee21144073830503c2151c40f82c10ddd009638b80870b4e1c6401287210a0e03aa043c53f0e2e16bc2c0824101ee039c0918721067a009438c80eb09e2128403f84a307161bbc0338133010e106c20b83bc81d71ab407540e7883a039a091c46b0a0e24a44c040f783ca03ae481870a81cf1c5c04382f501de0d3c48181e080bf174c481870b02fa1cb427b826304be0d2c2d781970c060944408845100ae1c6443d854301a213740bb837d1115015e39689030e16006437787f301d5014e01081710492150413d835304d204f4346805a8023004439b403d83fa05dc48089a30d020154181857c8023017c2c089b30dfe29640b0857f0c1618340f485650ad2159c1bc87fd0d3e015417580f101ee004438b808b03b60e6442f870b0c8e197c32286b300ae208437783b7042e007c39080e700a61f841d68847024d004602a86ff0696004401e40f7883210341bf84bf0e32141c075c76f0e41004617589b30dfe16040fe82ef12aa08143888181037e0044073872d09ee065c3b880fd060a03ac385825105fe10f446284c681d7273c2cc8297071625c4091889701ed039e2c0853f134602fc2448719042e0cf201ec0f10cc6191c34d86ab0c8a0bdc01e807b05b2187411681de80bf017c4d986ff14b21c5c04582cb01ca02b4043803f026e03cc4ae40ad8e2e082405681e081cb008c20d841d082215ec490860b0ad2159c46484c50d0e00f432640ad8e2e1bfc4d985d303fa175c10488fd02fe1cd41828181087e1664342870e807f0904038808705ea15cc3e982730af600fc07280eb0c1e099c0e2834f09820d9c189850b0e7d021e120888b0c8e17a410c827080e303cc0d2405f936601c41a5858114b21c2c131825100be235c39680d109ee175420d841d1302182c2bd405f8e161dcc48580f10416094406586ff0696174c2c0817301ea1c642ea841b082e085c39a892f015a1c8451886ef04c2017a038c27d06962964043807111ae1cb427b831d0ee101c637f834b0ba6160403881730e32007c06080f50bae081c10b8863027d03060dc827b04ee039c076860f09820304283813e8373015402c86ef096a04ea0b9c6410b5a021423388a3134501c632086ff0ba6106c20b84110af6182c03884bf0e32007c28380ad027d03d644586630cbe1594352857b0e860de400880bf0e3223cc00981cd01a205cc30840bf8b5a119c0fa408794b21bfc1a585d3083a03cc07a88d70e5a1c4406884f7032e1dc4307826901fa075439a888b12a6003c45382070b92288c0dc83f907fa060401b8087017d075627b810d0b7203a207ac0f3083a136429f80850e3223cc27081a50d9a082c0ea40f381e603d413d41a5834a138210dc7eb046906de23385ad05bd020632082bf029612d40db811f010200da042c5ad09660a741e9801b010a109c411421788d61df44888289072208cc17f407188ce16b42ff4019803201c2108c63d0655006612f82c3003107fe2f681fe841f0484106c0d3108a003a0cec4af08ce15642b0822f05510516320825f057a051400e819d06521c12101c0f90e8102e617d80b8835b0994403827705e200ec02d8673111a1c920b9c1750aca05cc2bd880704ee0dfc178834108750436319810c818711c4239864901860e6c0d6833683f311ac39241f78e020b320a2c145065a0d7a05cc0b906b907d625983e683db037c0f641ef82ea137c114882083db038409080d9006d01a649c8076808721b4107871b00d2010a0f2c17705e61f8a0d6c4f50359076e18886110ac6076a0b9c5650bae05cc2bc415784ca0bb40ab87ba8343068447c833e83b718d4120821683b303e4250415d82ba0642012c3a7004a0aa43a041d5839a09ca0e9c103006d074613282f1039f03ac13a41cd84ce0c920e5c13704b1000e001836b01d106ee2b282630c221fdc1a888e10376244a092c5a704a90336066800f0249071e22a84f50a91071630784c48377088c16e811104da060c2ea834d049506ce066812483631fb42444195829612d40ca41af853a097411c41ad89f21cf20d5c30d061d06a61448320834f220c43c83270fc1069632986ce81c3038403b41998b8617042f383f2803b072c0e685b30039062e06b85c882fb16bc4c7405f8962229c02f412d914e254c2e480e101ae033405c803713720b8a038c17d00e10406150870a805b172442f80cd0059017e154805e8137026c2a14063820a052c32084b5032a0ad401685df137204b403181010692122411e870680ff163c03f84a2803300642d9893d0436075202ec0d302ce041c02e80d70249062607085c881f7038407d807682fb16cc12f845f0c0505ee235891101fa0a241ce889b0ec105e615886fe82db1c2c004871081b7036c090411f88c203ec2af403584be00d408f41658302255a0adc56b0f9220b408d818b016100ae3bf802a82b318dc3c1873c821b179c280861a81bf043406f8036828307e437741398ad623a44ef41358ad6178c3b1413185661bba095c1a70b2104a6288823f1031009e3078026801f254c0074127897a14ea092c4d50e4d0486269872681b7036c393411389ce))) (q (q (ReplayFast.packedGroup 6 0x7c012c34b0a7e01c407a803d0e160304012400380060ea400681e90076016402e85a70e3203fc390846b00bf1844392826302d9017602e872d036a003439a83a90aee15e43fb816f00be1c444a780090e2e1c2c13185710c2211ac08880970e420bd407f865f06fe1c6202fc1b507521c9423581110e421a8407f82110e321c5c1bf82ed0cbe0744112405d8e5a00341d485d300ba1c5c02f85a70aea1c643dd871100121c2c13180ff059a1c8202fc5d300ba1c5c00687350bae17540da83a90c26160402f871100121c2c13185710c22025c17a86530cbe192c33c86b3022205bc483857b03960e040dd81c70355017e2e9805d0e2e003439a85d7036a0ea4132872505da15c423580970e420a34385405d8c7a0c0202cc00d03d20ea4109871103f2015e31d805192d21c8201dc003001a1bfc52c803b00861c444a780090e2e1c2c17a890a80870bc40b5403b936600340f48a590dfe15ec39a81610bae17541d486530cbe19e4359803b00121c2c13187730ae2184421d83810222060c391403b801a1cd40f481610baa175c32f86b30ca619e433186a51366296437f857b0752022c388874304ca1c943fe8571133610ea016c7170e220c2c0ab401985521282001c737000616bc00c8717120616440b2870a80571c5c388830b04ca0bb43fc82af029e0b1c113821f0d3a239412540038006006402188d713662964388802b0076058434f81e905d600b4422810f01a60d840f6403b9366010c46b87110e2e1cb452c86ff0ba602b43b7871911e600b439a85d500a21c2c0f08773019600ec0ac88e10e5500b6453802d021e07b2028c7170c6e296437f805100ae12b427888808057000c00c80430e5a1c5c31b85810e4227ac30d80fd00560584305856500bd00ae00c80030086190c46b87110e4227ac015871901fa186c39687170c6e296437f8581015a015c17f8315083a21c202bc0fd0c3618dc086883b01e6096a015c72d0f1a0c1438b86ff13660edc02b85d302c207bc305802b0d61015e2d68601046e20ca021c043040603e413084a90942128c1d58a0b106a036c090807701b21a2c45e84890362029c0f14043906a26cc37f8a590e2e1c84045804302c21a7c2bf860d03d20bac1bc87fd00b20154422848901a6041c2a8812080871c5c10e808b106a174c056805903d2010c38581e104c61ab424688008087174c52c804300ad01660c4818b114e254c0e980da80af29644d9871911e61c5c0f487350af617541bc8051096a122402a827704d20242028c71914b21bfc16486ef0282028402c81810dae0a3a021c9b300860de42bd81b703d1010e2d684b308ce054405f8489003604ac51d40198006010c04381b50e5a240c385801900a21dbc38c85a7019620fc2c080570e2202940f487350af215dc3fb810d02de0dec1bf873d0cf61a5c0ee819880af0c5c436878304da0e1a028c0030086021c00c89030e161cb43b787190b4e032c41f85d30916098c2d781b5069616040288711025a1cd42ea810d01a200bc0b4816f0d2a00d40c9819f0336252c14180df00ce0c1425383ab019e225a028c0cb0e8a0c5c3c1892f06e6199c3fb85d50f7a191a00cc9030e16098c12f85af0e5a1c844f588110e2220fc065805700a2006438c838d00ba169c04d405d825a176c42289b9021e051c02e409b83d21cd42bc8611021a05bc237873e80a31c8438586ef0662014440b40578c361e3438885d300ae04b4301809b02ee1cd4228841d0bd215240778646810f240c05e870b02fa174c065825100221c642d3870b04c616bc0da85810e4201fc0c08155006a064c0b486910d2a23cc13b8649005e143c452407f8e160cc41c982828087010c03f88d7000626cc37f8a590e22021c0b081e9014b04b4422810f01131f340f640878e220d2c2e9812d0e6a1754068876f0e3223cc040c34b04c6073438586a111de1bbc0098863040e1d0a03fc04311ae000c2c08a590e4227ac30d80fd0c3e015c0b0860b0aca0a2402fc77f05fd015e388834b0ba604b439a85d50bce034430782630351010e0018835010a16a441a8085003e0d2c37f8a590e3223cc021805f0dde0504431806100ae055426f869f0c9a0dfc102865e80bf190441a814b0102085408f870b09e2040c4858811006e0bac3ee871080af218c10381eb01e9010e012870b007b242c0788772804b20d404081b90dde1f4c00980a48007000c39b4011895216bc05b858f0f461fec44b82a90112128a001c011004a000c38b80430e4200f42d3876f0e3100f62d7803d0e5a24ec3b8870b060a068201ec2410b5e12a413080b701d613c4285807f09461bbc0338133007a015c39e81fb04d211cc0308319007218440b482ed033607a421f871080af08840658037011a1c2a01ec2f30079010e23585070efa0c1410d81e08007004400185a70e3202f402b40038022240c38580cb04a2098c01285af0b02010c39684f70ee2065c40883051462000c39087b30ff600e402b871910f6021c02f84dd0a8a03b40e740878b5e1fec2c081770fee1a7c17f82eb0f4610cc171803680bf07ec32986470e7a1a24446843d018e15e40b7833680071dc427b846b11fe017c3bf800302f5010e065825104c606d42c0817d010e268c0fe85dd03d21cd42bc86110ae205bc235811100861a6433581dd07de) (ReplayFast.packedGroup 6 0x106c06882690c1e13dc3b880e906ce004c1ac400b8e6e27f43908873051220a2002c00500061ccc31d83a9001611ac028400b801a158c02f400580161cdc00889170032000c3188015006a007439985630b3a00142f68231127e0e2c0c7802b0e15007641a80f900d200a2002c015006a1c6400187330b3a158c12785b7003a16740da893f0302007c002401d802a00d438c80030e6616742b1824f095216dc31881b50c2e00b43c98181000a0074385826300da20043778067028620c4465401d806a097c15e82e70056007449c816902c60b543af40058cd6006c349800502a6098c0c8402d8716161401589e70e1500ae25484a1055208bc35a401b8ac6167432a866b0db6073430889ad022205bc0a6875e802b000c39985630b3a1c8400a833302361e4c41c86150c2e060441a84970922019c307846d0fea1c2c14a80fb050d006639a80030e6e283c00889170e661674005830707160054014801b0952088400c401b8b3a006a014c4a903b1006e245893f0302007c00d80b3026a174c1628718803f14343108305063e1edc385401b8fee158c32a866b0e7a1ae400d8719071e07343088111120e055447585d501e2192a00dc3b7058a024c3ed40158716000c39985630b3a27cc2598467058a01ac100401180061ccc2b1859d0e6e002c0da853f03fe007c00a87170b6e009c00d8721002220d407c820f0055004638b85b70ac6167412981ff048219ac01781110d361844016826304d21c2c14280ab00221c6200dc5630b3a094c0ff821d0035009e2b1859d04ce05bc483839904e61d7c2bd80f11455006e2ce856301520aac14282630052184200ac53f036a1ccc2ce85630e6e07fc00f8015095200d438c801b0b6e1ccc2b1859d04a607fc013875f0af623cc2e9841b00760424128850d00660a8c385861f0392070c18d89b70e2100ee32a866b0db6073401d40278b6e1ccc2b1859d02d205bc01986610cd600f4344811100460dfc2c186110e4a009c20885768067097c32082510a1a1c2c30f8045057a051418285db006500f60bb816f0e66158c32a866b0db604442ec8611024a073201ac641033a13b416240158a7e06d4399859d0ac61cdc0ff801f0e4216dc39985630b3a094c0ff81b50a7e02f403a89f30e320ccc09486550cd6005436d8693006a0d0c0ae816f02aa15ec20d803b935a176201ac8170c320a7a00fc7330e6e283c39a83070c3618741c584f10232103c34b801f0e420cf4250401f84a619ac349891102b602a200dc83501f2119403b401189520b3c1688787006d003e08886a08017000c4da873314b21cdc0058631122e18d4007801f002212a438886ff0e661f7c45485d308360344131870b059e254c01a808f0b6a095a008c7210e66007c38886350dfe1f7c454841b01a2183c131870b0646004400d86151175007e2db801f0dfd00d623380c50339007e3ef88a91112201c20d82f11115003e39b800b0c6a245c52c8003001e007c38887350dfe1ccc4da87df0baa0344012c7350e661f7c2ea88a9060e0d940408358803f1cd439b8a0f0dfe1ccc4da87210fbe175406880118ac60b4c22d8358801f1cd439986ff04ca158c39287df1152075c403827706d2175417880410cbe0614326400b80061ccc2b1873714b21bfc4da853f02c2002c2db87330dfe2964454841b0ac6094c0ff85d30a7e0044388801f0e2e009410e82410e4220d407c800f0241009632a86db0bb20bcc12489471202014c04e81be803f1bfc3998a591152106c2db80110e22174c1a580d104c61c2c191801f09520b3c4a98971011d007e30787330ac6094c37f88a90e42006c4f98719093202ea00dc72104c61c2c3208379076e12cc0d7835900360d8c1b288fb10720ed442b883501c1004602188891115002e39988a90836158c39b825303fe283c18387350c3618743ec868f03ae046403d8321015200fc2894003800600d4005800d13f9002e01a80030c62003448b800b120616bc12f8301017a01e430388450bba00442308149017228c450c814300c6038a005c003006a003452c89b30dfe18c448b8737007a1c6400f803b0952002c388885f1346022447980130af2137c3068379124a09da009c7110696020407280d080170b2c254834b11e62224012860b0ad2002c377814b0faa1c2c51881ac8017004c030800b0e8500ee38c834b0b6e1c84479803b0e22217c4d180570c1a1a0413b82eb00aa0164096884501a61ffa02cc0f10c160e442b4850711e2229444686730d4e016c17b8863048a01ba02bc88f0af600942e98207025a06fc1dc883880771c64390834b0b020994444827700aa00ec41a80250c16015c37784b50296065410a813b091202d408180650711015e1c8872310c624cc111824c804b223c2bd841b004900ee283846b059a22941c88899116a1b7431088950bdd00d601a80030076284c4a7871104ca0ea439a81f306b61c8201dc03503d200ec1d48213120607dc02b403b83d200d437f82130e2209941c183a9059a1c8413085390f0100d6001891713fa07a439a803b006a169c05e8718806b000c48b890313fa05f42e9870b04c616bc2bc8169017a00d40c0819f00fe252c25482a9115900ee39b8003122e27f437f8a59136600ec447403d8b5a119c042817303ce268a01dc6ff0ba617542eb81730e32)) (q (ReplayFast.packedGroup 5 0x2e509834b075207cc018807c8013000400685630b3a0ea4002872d0e6a017c3fb860f00161c5c00482f5026e04e4139835302ea05bc007824a80130ea42ce8563001a017c235860f0e6a1fdc008871100121c2c06e85d50cbe04440b7818d105a16ec0af40118b3a0bb43dd813902de030c088842b0165002e00083a9001a158c02f800788d607cc390400180061ccc00380050e6e27f42ce81ff0ac6094c39687170c6e1cf400880010e42002c27e846d08de009c32440118b3a07fc2b182530c6e199c34e873d0d7619ac010802305ea04dc11281750fbe22a413985d9039a0d943e540018b3a07fc2b182530c6e1cf433a800105e605dc4d689010d3e09a43378946800316740ff856304a618dc39e86750c96160c2a580110002016c48340118dde122c2ce81ff0ac6094c39e86750cd60044307843b0ffa004c188861d01aa2002009c70b04860a12008c64b0c22098c13481cd0e1607ec0d187e108220e2c1b74007869600144fe80030e661cb439b859d0ac6094c0ff80110026122c00a860f135a0064165801700361c2c08b86610caa00bc44f86bf0d36077400e85b7041a001c4d5836908ea0104023827510020bac182816705ca00e40f880d701be013a003c59d0ac6094c0ff860f022e195436d8661113e1aa433c89ad0bb2008c2c1841705ee09d4020843b000e0db44a285430f2e026430c8800803b1cdc39a8a0f060e0db42e2401b8e660af41918753136e1e440c3895101be0604046854f13c200dc507847d06e1005e2ce860f135a06d40ff856304a61cb40e084f70ee2006c085883f022a1c2c15e88ef136e1bbc0c080a3012a10542a482ab0776005a00cc7330b3a005430789ad03fe158c129872d0e2220f4330802f0d121a6c00c870b146221b438d88f50ee2063406440198e6616742b1825303fe1cb441e802f0d36198400a860f135a122c0da827d003216dc00d889f050a077c1c5836d0fc211d437780410096011c18c809f05b20bac0978305048d006e238801a80331ccc129866b0d26195435f8735141e070405887c8802b1ccc2b187250c221c44131870b057a0c8c0c38753136e1e440c0808d13c200dc507837106f2020c39d40138e6e16744fe81ff0ac6094c396872109fa1e3439a800b08d611b423780130e22083400a870b102a1d6422082aa802b0d2c13e81bd09b206cc51140138b3a07fc2b18253107a22d4324816f015e15ec20d803a8017158c30885a304d2002a008c73700061ccc2ce800513fa07fc2b182530e5a0d2c37f8a5902c2235c50283b30ba6106c068860f04c6099c134870b00160094008820d1446044c06640118696) (q (ReplayFast.packedGroup 2 0x4159817900921bbc320825f00020404071814302960a1c23084b50ac204143824003800205e415980030092040400280730ddd001639b82b304fa27f44f587210e661c64094804c8007000c09880008007000402481010532069a000c0030e66000400480050006002c38882651426158c1d480070c21) (ReplayFast.packedGroup 0 0xc0008101120605e2001c0010092000408087a50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268489 : (runProg 6 (evenMask 217) (s2268489,get4 s2268489 0) p2268489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h44 h58 h59 h61 h62 h119 h120 h122 h126 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u106 := (R (R (R Z4121 u42 42) u62 62) u126 126)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u26 := (R (R (R Z4061 u62 62) u90 90) u126 126)
  have u50 := (R (R (R Z4151 u62 62) u114 114) u126 126)
  have u60 := (R (R (R Z4165 u62 62) u124 124) u126 126)
  have good : Claims4 f s2268489 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u6 Z1065 6),Z1889,(R u120 (R Z2907 u119 119) 120)⟩,⟨Z506,Z1336,(R u122 (R u106 Z2160 106) 122),Z3427⟩,⟨(R u70 Z673 70),(R (R Z1532 u90 90) u126 126),Z2390,Z4063⟩,⟨Z898,(R (R Z1715 u2 2) u42 42),Z2594,Z898⟩⟩,⟨⟨(R u6 Z261 6),Z1110,(R u70 Z1938 70),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R (R Z551 u44 44) u140 140),(R u60 (R u26 Z1379 26) 60),(R (R Z2217 u105 105) u123 123),Z3547⟩,⟨(R u71 Z721 71),Z1555,Z2415,(R (R Z4130 u62 62) u126 126)⟩,⟨Z933,Z1775,(R u60 Z2655 60),Z933⟩⟩,⟨⟨(R u1 Z377 1),(R Z1158 u119 119),(R u7 Z1977 7),(R u120 Z3310 120)⟩,⟨Z590,Z1409,(R (R Z2299 u61 61) u173 173),Z3689⟩,⟨Z771,Z1579,Z2450,Z771⟩,⟨Z979,(R (R Z1823 u44 44) u164 164),(R (R Z2722 u61 61) u181 181),Z979⟩⟩,⟨⟨(R u106 Z454 106),(R Z1210 u72 72),(R u120 Z2045 120),Z3376⟩,⟨Z633,(R (R Z1476 u89 89) u125 125),(R (R Z2355 u42 42) u62 62),Z3823⟩,⟨(R u65 Z821 65),Z1639,Z2487,(R u65 Z821 65)⟩,⟨Z1031,Z1848,Z2817,Z1031⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u6 Z1074 6),(R Z1900 u69 69),(R u120 Z2911 120)⟩,⟨Z513,Z1354,(R u106 (R Z2165 u105 105) 106),Z3446⟩,⟨Z686,Z1537,Z2395,Z4072⟩,⟨Z907,(R (R Z1742 u66 66) u114 114),(R (R Z2616 u59 59) u179 179),Z907⟩⟩,⟨⟨(R u70 Z278 70),(R u7 Z1122 7),(R u70 Z1947 70),(R (R Z3260 u123 123) u125 125)⟩,⟨Z555,(R u26 Z1386 26),(R u106 Z2250 106),Z3602⟩,⟨(R u71 Z729 71),Z1564,Z2420,Z4139⟩,⟨Z942,Z1783,(R u60 (R u50 Z2662 50) 60),Z942⟩⟩,⟨⟨(R u1 Z385 1),Z1174,(R u71 Z1993 71),Z3319⟩,⟨(R Z602 u5 5),(R (R Z1427 u90 90) u124 124),Z2304,Z3703⟩,⟨Z781,Z1586,(R (R Z2460 u44 44) u176 176),Z781⟩,⟨Z992,Z1829,(R (R (R Z2747 u113 113) u119 119) u125 125),Z992⟩⟩,⟨⟨Z477,(R u57 (R u26 Z1226 26) 57),(R Z2059 u72 72),Z3384⟩,⟨(R u6 Z642 6),(R (R Z1480 u89 89) u125 125),(R u106 Z2362 106),Z3866⟩,⟨Z845,(R u1 Z1649 1),(R u57 (R u50 Z2497 50) 57),Z845⟩,⟨Z1037,Z1852,Z2821,Z1037⟩⟩⟩,⟨⟨⟨Z141,(R u70 Z1091 70),(R u6 Z1915 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z522 u67 67),(R (R Z1371 u89 89) u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3500⟩,⟨(R u7 Z700 7),Z1541,Z2401,(R (R Z4088 u62 62) u126 126)⟩,⟨(R Z919 u3 3),Z1751,(R (R (R Z2642 u113 113) u119 119) u123 123),(R Z919 u3 3)⟩⟩,⟨⟨(R u71 Z311 71),(R u7 Z1129 7),Z1952,Z3264⟩,⟨Z569,(R u60 (R u26 Z1390 26) 60),Z2256,Z3632⟩,⟨Z749,Z1569,Z2425,Z4153⟩,⟨(R Z949 u67 67),(R Z1795 u67 67),Z2683,(R Z949 u67 67)⟩⟩,⟨⟨(R u65 Z405 65),(R u120 Z1193 120),Z2011,Z3325⟩,⟨Z613,(R Z1449 u157 157),(R (R Z2323 u105 105) u125 125),Z3749⟩,⟨(R Z789 u72 72),(R Z1612 u160 160),Z2468,(R Z789 u72 72)⟩,⟨Z1001,Z1834,(R (R (R Z2752 u113 113) u119 119) u125 125),Z1001⟩⟩,⟨⟨Z484,(R u26 Z1286 26),(R u57 Z2081 57),Z3390⟩,⟨(R u6 Z650 6),(R u26 Z1487 26),Z2382,Z4033⟩,⟨(R u26 Z856 26),(R u65 Z1670 65),(R u57 Z2505 57),(R u26 Z856 26)⟩,⟨Z1045,Z1869,(R Z2831 u56 56),Z1045⟩⟩⟩,⟨⟨⟨Z187,(R u70 Z1100 70),(R u6 Z1923 6),Z3231⟩,⟨Z528,Z1375,(R (R Z2196 u59 59) u171 171),Z3521⟩,⟨(R u7 Z706 7),Z1549,Z2411,(R (R Z4111 u62 62) u126 126)⟩,⟨Z926,Z1763,(R (R (R Z2646 u113 113) u119 119) u123 123),Z926⟩⟩,⟨⟨Z368,(R u71 Z1144 71),(R u7 Z1967 7),(R u60 Z3283 60)⟩,⟨Z577,(R u60 Z1394 60),Z2267,Z3651⟩,⟨Z758,Z1573,Z2431,Z758⟩,⟨(R Z973 u148 148),Z1803,Z2703,(R Z973 u148 148)⟩⟩,⟨⟨(R u26 Z433 26),Z1200,(R (R Z2034 u8 8) u56 56),Z3353⟩,⟨Z622,(R (R Z1454 u61 61) u157 157),Z2329,Z3816⟩,⟨(R u1 Z800 1),Z1635,Z2482,(R u1 Z800 1)⟩,⟨Z1005,Z1841,(R (R Z2777 u56 56) u62 62),Z1005⟩⟩,⟨⟨(R Z496 u3 3),(R (R (R u26 Z1294 26) u58 58) u154 154),(R u122 (R u106 Z2155 106) 122),Z3417⟩,⟨(R u70 Z664 70),Z1509,Z2386,Z4040⟩,⟨Z872,Z1693,(R (R (R u50 Z2563 50) u58 58) u178 178),Z872⟩,⟨(R Z1055 u69 69),Z1881,(R u120 Z2900 120),(R Z1055 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u6 Z1069 6),Z1890,(R u120 (R Z2908 u119 119) 120)⟩,⟨Z507,(R (R Z1344 u59 59) u155 155),(R u106 Z2161 106),Z3441⟩,⟨(R u70 Z676 70),(R (R Z1533 u90 90) u126 126),Z2392,Z4064⟩,⟨Z900,(R u106 Z1721 106),Z2606,Z900⟩⟩,⟨⟨(R u6 Z262 6),(R u7 Z1116 7),(R u70 Z1940 70),Z3247⟩,⟨(R (R Z552 u44 44) u140 140),Z1381,(R (R Z2219 u105 105) u123 123),Z3548⟩,⟨(R u71 Z723 71),Z1561,Z2416,Z4131⟩,⟨Z935,Z1777,(R u60 Z2656 60),Z935⟩⟩,⟨⟨(R u1 Z379 1),Z1163,(R u7 Z1978 7),(R (R Z3313 u124 124) u126 126)⟩,⟨Z596,Z1418,(R (R Z2300 u61 61) u173 173),Z3690⟩,⟨Z772,Z1581,(R (R Z2456 u44 44) u176 176),Z772⟩,⟨Z981,(R (R Z1824 u44 44) u164 164),(R (R Z2725 u61 61) u181 181),Z981⟩⟩,⟨⟨(R u106 Z460 106),(R u57 (R u26 Z1220 26) 57),(R u120 Z2049 120),Z3378⟩,⟨(R u6 Z635 6),(R (R Z1477 u89 89) u125 125),(R u106 Z2356 106),Z3824⟩,⟨(R u65 Z824 65),Z1640,(R u57 (R u50 Z2490 50) 57),(R u65 Z824 65)⟩,⟨Z1032,Z1849,Z2818,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u6 Z1077 6),(R Z1901 u69 69),(R u57 Z2926 57)⟩,⟨Z516,Z1356,Z2170,Z3469⟩,⟨(R u7 Z694 7),Z1538,Z2396,(R (R Z4075 u62 62) u126 126)⟩,⟨Z911,Z1746,(R (R Z2618 u59 59) u179 179),Z911⟩⟩,⟨⟨(R u70 Z279 70),(R u7 Z1124 7),(R u70 Z1949 70),(R (R Z3261 u119 119) u125 125)⟩,⟨Z556,(R u26 Z1387 26),(R u106 Z2251 106),Z3603⟩,⟨(R u71 Z730 71),Z1565,Z2421,Z4141⟩,⟨(R Z945 u67 67),Z1786,(R u60 Z2667 60),(R Z945 u67 67)⟩⟩,⟨⟨(R u1 Z386 1),(R (R Z1186 u8 8) u56 56),(R u71 Z1997 71),Z3320⟩,⟨Z609,Z1428,Z2306,Z3706⟩,⟨Z784,Z1587,(R (R Z2461 u44 44) u176 176),Z784⟩,⟨Z998,Z1830,(R (R (R Z2748 u113 113) u119 119) u125 125),Z998⟩⟩,⟨⟨Z478,(R u57 Z1229 57),(R u57 Z2076 57),Z3385⟩,⟨(R u6 Z644 6),Z1481,(R u106 Z2366 106),Z3868⟩,⟨(R u26 Z847 26),(R u1 Z1653 1),(R u57 Z2499 57),(R u26 Z847 26)⟩,⟨Z1039,Z1858,Z2823,Z1039⟩⟩⟩,⟨⟨⟨Z161,(R u70 Z1093 70),(R u6 Z1918 6),Z3211⟩,⟨(R Z525 u67 67),(R (R Z1372 u89 89) u123 123),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3501⟩,⟨(R u7 Z701 7),Z1543,Z2404,Z4096⟩,⟨(R Z921 u3 3),Z1752,(R (R Z2643 u113 113) u119 119),(R Z921 u3 3)⟩⟩,⟨⟨(R u71 Z312 71),(R u7 Z1130 7),Z1958,(R u60 Z3270 60)⟩,⟨Z574,(R u60 (R u26 Z1391 26) 60),(R u106 Z2260 106),Z3635⟩,⟨Z751,Z1570,Z2427,(R (R Z4156 u62 62) u126 126)⟩,⟨(R Z950 u67 67),(R Z1797 u67 67),(R u120 Z2692 120),(R Z950 u67 67)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1194,Z2013,Z3327⟩,⟨Z616,(R (R Z1450 u61 61) u157 157),(R (R Z2325 u105 105) u125 125),Z3756⟩,⟨(R Z790 u72 72),(R Z1613 u160 160),Z2470,(R Z790 u72 72)⟩,⟨Z1002,Z1837,Z2753,Z1002⟩⟩,⟨⟨Z490,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u57 Z2083 57),Z3412⟩,⟨(R u6 Z651 6),(R u26 Z1492 26),Z2383,Z4034⟩,⟨(R u50 Z858 50),(R u65 Z1673 65),(R u50 Z2548 50),(R u50 Z858 50)⟩,⟨Z1048,(R Z1874 u5 5),(R u120 Z2896 120),Z1048⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u70 Z1102 70),(R u6 Z1924 6),(R (R (R Z3232 u59 59) u61 61) u191 191)⟩,⟨Z529,(R u26 Z1376 26),Z2201,Z3524⟩,⟨(R u71 Z714 71),Z1550,Z2412,Z4123⟩,⟨Z928,(R Z1768 u3 3),Z2647,Z928⟩⟩,⟨⟨(R u1 Z370 1),(R u71 Z1148 71),(R u7 Z1968 7),(R u120 Z3298 120)⟩,⟨Z578,(R u60 Z1395 60),(R Z2274 u124 124),Z3663⟩,⟨(R Z760 u8 8),Z1575,Z2432,(R Z760 u8 8)⟩,⟨(R Z975 u148 148),Z1806,Z2704,(R Z975 u148 148)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R u120 Z1202 120),(R (R Z2035 u8 8) u56 56),Z3372⟩,⟨Z625,Z1457,Z2331,Z3817⟩,⟨(R u1 Z804 1),Z1636,Z2483,(R u1 Z804 1)⟩,⟨Z1022,Z1843,(R u120 Z2782 120),Z1022⟩⟩,⟨⟨(R Z500 u3 3),(R (R (R u26 Z1295 26) u58 58) u154 154),(R u106 Z2156 106),Z3422⟩,⟨(R u70 Z667 70),Z1510,Z2387,Z4042⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u50 Z1696 50),(R (R (R u50 Z2565 50) u58 58) u178 178),(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R Z1056 u69 69),Z1883,(R u120 Z2902 120),(R Z1056 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u6 Z1071 6),Z1892,(R u120 (R Z2909 u119 119) 120)⟩,⟨Z510,(R (R Z1345 u59 59) u155 155),(R u122 (R u106 Z2162 106) 122),Z3443⟩,⟨(R u70 Z679 70),Z1534,Z2393,Z4069⟩,⟨Z902,(R u106 Z1724 106),Z2613,Z902⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u7 Z1118 7),(R u70 Z1941 70),(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨(R (R Z553 u44 44) u140 140),(R u60 Z1382 60),(R (R Z2220 u105 105) u123 123),Z3550⟩,⟨(R u71 Z726 71),Z1562,Z2418,Z4132⟩,⟨Z937,Z1778,Z2657,Z937⟩⟩,⟨⟨(R u1 Z382 1),Z1164,(R u71 Z1988 71),Z3317⟩,⟨Z599,(R (R Z1423 u90 90) u124 124),(R (R Z2301 u61 61) u173 173),Z3696⟩,⟨Z775,Z1584,(R (R Z2458 u44 44) u176 176),Z775⟩,⟨Z982,(R (R Z1825 u44 44) u164 164),(R (R Z2726 u61 61) u181 181),Z982⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R u57 (R u26 Z1223 26) 57),(R u120 Z2051 120),Z3380⟩,⟨(R u6 Z638 6),(R Z1478 u125 125),Z2357,Z3825⟩,⟨(R u65 Z830 65),(R u1 Z1644 1),(R u57 (R u50 Z2493 50) 57),(R u65 Z830 65)⟩,⟨Z1034,Z1850,Z2819,Z1034⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1086 70),(R u6 Z1912 6),(R u57 Z2927 57)⟩,⟨Z519,Z1365,Z2183,Z3470⟩,⟨(R u7 Z695 7),Z1539,Z2398,Z4084⟩,⟨Z913,Z1748,Z2630,Z913⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u7 Z1126 7),(R u70 Z1950 70),(R (R Z3262 u119 119) u123 123)⟩,⟨Z559,(R u60 (R u26 Z1388 26) 60),(R u106 Z2253 106),Z3610⟩,⟨(R u71 Z732 71),Z1566,Z2422,(R (R Z4145 u62 62) u126 126)⟩,⟨(R Z947 u67 67),Z1789,(R u120 Z2679 120),(R Z947 u67 67)⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1187 u8 8) u56 56),(R u71 Z1999 71),Z3321⟩,⟨Z610,Z1430,Z2311,Z3745⟩,⟨(R Z786 u72 72),(R Z1609 u160 160),Z2466,(R Z786 u72 72)⟩,⟨Z999,Z1832,(R (R Z2750 u119 119) u125 125),Z999⟩⟩,⟨⟨Z480,(R u57 Z1231 57),(R u57 Z2078 57),Z3386⟩,⟨(R u6 Z647 6),(R u26 Z1482 26),(R u106 Z2368 106),Z4026⟩,⟨(R u50 Z849 50),(R u1 Z1655 1),(R u57 Z2502 57),(R u50 Z849 50)⟩,⟨Z1041,Z1860,Z2824,Z1041⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u70 Z1097 70),(R u6 Z1920 6),Z3219⟩,⟨(R Z526 u67 67),(R Z1373 u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3505⟩,⟨(R u7 Z703 7),Z1544,Z2409,Z4097⟩,⟨(R Z924 u3 3),Z1754,(R (R Z2644 u113 113) u123 123),(R Z924 u3 3)⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1139 71),(R u7 Z1962 7),(R u60 Z3271 60)⟩,⟨Z575,Z1392,(R u106 Z2262 106),Z3641⟩,⟨Z752,Z1571,Z2429,(R (R Z4160 u62 62) u126 126)⟩,⟨Z951,(R Z1798 u67 67),(R (R Z2697 u114 114) u124 124),Z951⟩⟩,⟨⟨Z421,(R u120 Z1196 120),Z2016,Z3328⟩,⟨Z618,(R (R Z1451 u61 61) u157 157),(R (R Z2327 u105 105) u125 125),Z3757⟩,⟨(R u1 Z795 1),Z1626,Z2471,(R u1 Z795 1)⟩,⟨Z1003,Z1838,(R u50 Z2759 50),Z1003⟩⟩,⟨⟨Z493,(R (R (R u26 Z1292 26) u58 58) u154 154),(R Z2086 u42 42),Z3413⟩,⟨(R u6 Z653 6),(R u26 Z1493 26),Z2384,Z4035⟩,⟨(R u50 (R u26 Z860 26) 50),(R u65 Z1679 65),(R u50 Z2554 50),(R u50 (R u26 Z860 26) 50)⟩,⟨(R Z1051 u69 69),(R Z1875 u5 5),(R u120 Z2897 120),(R Z1051 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u70 Z1103 70),(R u6 Z1925 6),(R (R (R Z3233 u59 59) u61 61) u191 191)⟩,⟨Z538,(R u26 Z1377 26),Z2203,Z3545⟩,⟨(R u71 Z717 71),Z1552,Z2413,Z4124⟩,⟨Z929,(R Z1769 u3 3),(R u60 (R u50 Z2649 50) 60),Z929⟩⟩,⟨⟨(R u1 Z373 1),(R u71 Z1150 71),(R u7 Z1974 7),(R u120 Z3299 120)⟩,⟨Z579,Z1406,Z2276,Z3666⟩,⟨(R Z761 u8 8),Z1576,Z2433,(R Z761 u8 8)⟩,⟨(R Z976 u148 148),(R (R Z1820 u44 44) u164 164),Z2713,(R Z976 u148 148)⟩⟩,⟨⟨Z448,(R u120 Z1204 120),Z2038,Z3373⟩,⟨(R Z627 u69 69),Z1462,Z2333,Z3820⟩,⟨(R u1 Z806 1),Z1637,Z2484,(R u1 Z806 1)⟩,⟨(R Z1025 u5 5),Z1846,(R u120 Z2783 120),(R Z1025 u5 5)⟩⟩,⟨⟨Z503,Z1322,(R u122 (R u106 Z2157 106) 122),Z3424⟩,⟨(R u70 Z668 70),(R (R Z1529 u90 90) u126 126),Z2388,Z4043⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u50 Z1699 50),(R (R (R u50 Z2566 50) u58 58) u178 178),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨Z1057,Z1884,(R u120 Z2903 120),Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u6 Z1073 6),Z1895,(R u120 (R Z2910 u119 119) 120)⟩,⟨Z512,(R (R Z1346 u59 59) u155 155),(R u122 (R u106 Z2163 106) 122),Z3445⟩,⟨Z682,Z1535,Z2394,Z4071⟩,⟨Z905,(R u106 Z1730 106),(R (R Z2615 u59 59) u179 179),Z905⟩⟩,⟨⟨(R u70 Z277 70),(R u7 Z1120 7),(R u70 Z1944 70),(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨Z554,(R u60 Z1384 60),(R (R Z2222 u105 105) u123 123),Z3598⟩,⟨(R u71 Z727 71),Z1563,Z2419,(R (R Z4138 u62 62) u126 126)⟩,⟨Z939,Z1780,(R u60 (R u50 Z2661 50) 60),Z939⟩⟩,⟨⟨(R u1 Z383 1),Z1168,(R u71 Z1991 71),Z3318⟩,⟨(R Z601 u5 5),(R (R Z1424 u90 90) u124 124),(R (R Z2302 u61 61) u173 173),Z3701⟩,⟨Z777,Z1585,(R Z2459 u176 176),Z777⟩,⟨Z986,Z1828,Z2736,Z986⟩⟩,⟨⟨Z474,(R u57 (R u26 Z1225 26) 57),(R u120 Z2054 120),Z3382⟩,⟨(R u6 Z641 6),(R (R Z1479 u89 89) u125 125),(R u106 Z2360 106),Z3854⟩,⟨(R (R Z840 u89 89) u113 113),(R u1 Z1647 1),(R u57 (R u50 Z2496 50) 57),(R (R Z840 u89 89) u113 113)⟩,⟨Z1035,Z1851,Z2820,Z1035⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u70 Z1089 70),(R u6 Z1914 6),(R u57 Z2928 57)⟩,⟨(R Z521 u67 67),(R (R Z1370 u89 89) u123 123),Z2185,Z3472⟩,⟨(R u7 Z697 7),Z1540,Z2399,Z4085⟩,⟨Z916,Z1749,(R (R (R Z2641 u113 113) u119 119) u123 123),Z916⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u7 Z1127 7),(R u70 Z1951 70),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨Z560,(R u26 Z1389 26),Z2254,Z3613⟩,⟨Z739,Z1567,Z2424,Z4146⟩,⟨(R Z948 u67 67),(R Z1794 u67 67),(R u120 Z2680 120),(R Z948 u67 67)⟩⟩,⟨⟨(R u65 Z399 65),Z1190,(R u71 Z2002 71),Z3323⟩,⟨Z612,Z1431,Z2317,Z3746⟩,⟨(R Z787 u72 72),(R Z1610 u160 160),Z2467,(R Z787 u72 72)⟩,⟨Z1000,Z1833,(R (R Z2751 u113 113) u125 125),Z1000⟩⟩,⟨⟨Z481,(R u57 Z1232 57),(R u57 Z2080 57),Z3388⟩,⟨(R u6 Z648 6),(R u26 Z1486 26),(R Z2379 u126 126),(R (R Z4030 u62 62) u126 126)⟩,⟨(R u50 (R u26 Z854 26) 50),(R Z1661 u161 161),(R u57 Z2503 57),(R u50 (R u26 Z854 26) 50)⟩,⟨Z1043,Z1866,(R Z2829 u56 56),Z1043⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u70 Z1099 70),(R u6 Z1921 6),Z3220⟩,⟨Z527,(R (R Z1374 u89 89) u123 123),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3519⟩,⟨(R u7 Z704 7),Z1547,Z2410,(R (R Z4100 u62 62) u126 126)⟩,⟨Z925,Z1760,(R (R Z2645 u119 119) u123 123),Z925⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1142 71),(R u7 Z1965 7),Z3274⟩,⟨Z576,(R u60 Z1393 60),(R u106 Z2264 106),Z3645⟩,⟨Z755,Z1572,Z2430,(R (R Z4167 u62 62) u126 126)⟩,⟨Z954,Z1799,Z2700,Z954⟩⟩,⟨⟨(R u26 Z424 26),(R u120 Z1198 120),Z2022,Z3351⟩,⟨Z619,(R (R Z1453 u61 61) u157 157),(R (R Z2328 u105 105) u125 125),Z3811⟩,⟨(R u1 Z798 1),Z1634,Z2479,(R u1 Z798 1)⟩,⟨Z1004,Z1839,(R u50 Z2760 50),Z1004⟩⟩,⟨⟨(R Z495 u3 3),(R (R (R u26 Z1293 26) u58 58) u154 154),(R u106 Z2154 106),Z3415⟩,⟨(R u70 Z661 70),(R Z1505 u62 62),Z2385,Z4036⟩,⟨(R u50 (R u26 Z863 26) 50),(R (R Z1687 u105 105) u113 113),(R (R (R u50 Z2562 50) u58 58) u178 178),(R u50 (R u26 Z863 26) 50)⟩,⟨(R Z1053 u69 69),Z1880,(R u120 Z2899 120),(R Z1053 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1105,(R u70 Z1935 70),(R (R (R Z3234 u59 59) u61 61) u191 191)⟩,⟨(R (R Z550 u44 44) u140 140),(R u26 Z1378 26),Z2214,Z3546⟩,⟨(R u71 Z720 71),Z1553,Z2414,Z4126⟩,⟨Z931,Z1773,(R u50 Z2651 50),Z931⟩⟩,⟨⟨(R u1 Z376 1),(R u71 Z1153 71),(R u7 Z1976 7),Z3300⟩,⟨Z580,Z1407,(R (R Z2297 u61 61) u173 173),Z3670⟩,⟨(R Z763 u8 8),Z1578,Z2435,(R Z763 u8 8)⟩,⟨(R Z977 u148 148),(R Z1822 u164 164),(R (R Z2721 u61 61) u181 181),(R Z977 u148 148)⟩⟩,⟨⟨(R u106 Z451 106),(R u120 Z1207 120),(R u120 Z2043 120),Z3375⟩,⟨(R Z628 u69 69),Z1468,(R (R Z2354 u42 42) u62 62),Z3821⟩,⟨(R Z814 u145 145),Z1638,Z2485,(R Z814 u145 145)⟩,⟨(R Z1027 u5 5),Z1847,(R (R Z2804 u114 114) u126 126),(R Z1027 u5 5)⟩⟩,⟨⟨Z504,Z1334,(R u122 (R u106 Z2159 106) 122),Z3425⟩,⟨(R u70 Z670 70),(R (R Z1530 u90 90) u126 126),Z2389,(R (R Z4046 u62 62) u126 126)⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u50 Z1705 50),(R (R (R u50 Z2567 50) u58 58) u178 178),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R u6 Z1063 6),Z1886,(R u120 (R Z2906 u119 119) 120),(R u6 Z1063 6)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268489 ok2268489)
