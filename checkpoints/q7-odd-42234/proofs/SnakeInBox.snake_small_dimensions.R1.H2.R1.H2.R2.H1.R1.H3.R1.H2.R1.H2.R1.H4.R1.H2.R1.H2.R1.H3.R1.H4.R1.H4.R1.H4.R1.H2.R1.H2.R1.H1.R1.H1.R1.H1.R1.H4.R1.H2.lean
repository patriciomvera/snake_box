import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2437641 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129722712141) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 13422862408) (lf 2886000675) (lf 2886000675)) (lf 105016045559963) (lf 62127843418185)) (node (node (lf 918828892453732484) (lf 17248952553) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174995301750325284) (lf 12483436602) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691405495) (lf 52232909905947)) (node (node (lf 87421443301523) (lf 3219847) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719403) (lf 139650057355316) (lf 3288719403) (lf 3288719403)) (lf 11953940561512599404548) (lf 140202833862815)) (node (node (lf 6241394717) (lf 3277117) (lf 6241394717) (lf 6241394717)) (node (lf 1499191) (lf 126459138850916) (lf 1499191) (lf 1499191)) (lf 58829979639883) (lf 57731273482279))) (node (node (node (lf 1597587) (lf 139104396091627) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 16912523388) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723570860061) (lf 8855378520966094717072)) (node (node (lf 1433759) (lf 6577340466) (lf 1433759) (lf 1433759)) (node (lf 128105521225897) (lf 15704662122) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588751483038) (lf 53332555817037)) (node (node (lf 48932092846103) (lf 3293453) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564847) (lf 119859250413626) (lf 1564847) (lf 1564847)) (lf 1630279) (lf 53332555735073)) (node (node (lf 2214846491) (lf 3162443) (lf 2214846491) (lf 2214846491)) (lf 104465954168982) (lf 1053962173398221003) (lf 7584161895))) (node (node (node (lf 581639) (lf 9298240007367613317292) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 12483354682) (lf 1368103) (lf 1368103)) (lf 103916399665309) (lf 14564253847)) (node (node (lf 3422724115) (lf 17249050813) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 125354526933016) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744801) (lf 121510733455517)) (node (node (lf 6789122479188201341064) (lf 3162395) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607919) (lf 138551351017536) (lf 132504104607919) (lf 132504104607919)) (lf 8486430125394151096454) (lf 8302034753247350751392)) (node (node (lf 14966579355) (lf 3277151) (lf 14966579355) (lf 14966579355)) (lf 31339638497305) (lf 15906480331) (lf 108807456308923179341512744))) (node (node (node (lf 630801) (lf 17114652847) (lf 630801) (lf 630801)) (node (lf 100617059377319) (lf 15704580202) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956091) (lf 15101272265)) (node (node (lf 99516071190675) (lf 141304359002305) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094042157) (lf 128654135607336) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 69825498701915)) (node (node (lf 120407060603027) (lf 3309863) (lf 120407060603027) (lf 120407060603027)) (node (lf 92484965266054652776169490) (lf 16107864176) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 128107132035271) (lf 59930162520101)) (node (node (lf 106113677910173) (lf 1187845) (lf 106113677910173) (lf 106113677910173)) (lf 106115288604825) (lf 14027448519) (lf 1925227)))) (node (node (node (node (lf 286727) (lf 59930565189677) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 14630821978) (lf 11476967587) (lf 11476967587)) (lf 104466222637226) (lf 101553901283135817486237712)) (node (node (lf 253959) (lf 17248952497) (lf 253959) (lf 253959)) (node (lf 97318121824421) (lf 13422960712) (lf 97318121824421) (lf 97318121824421)) (lf 106115691372719) (lf 414381199000682522)) (node (node (lf 10671562903) (lf 3285391) (lf 10671562903) (lf 10671562903)) (node (lf 4228243499) (lf 14228570166) (lf 4228243499) (lf 4228243499)) (lf 117111747289283) (lf 140202699612367)) (node (node (lf 10805813403) (lf 3277119) (lf 10805813403) (lf 10805813403)) (node (lf 34638307680279) (lf 139653278580836) (lf 34638307680279) (lf 34638307680279)) (lf 113813212455107) (lf 468430992672604198))) (node (node (node (lf 73733) (lf 130307900350637) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 1187847) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311917) (lf 6107586627)) (node (node (lf 1187857) (lf 1876181) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 16912621692) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356260913) (lf 68725718605853)) (node (node (lf 3246879172297385738248) (lf 3244303) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 62126769446959) (lf 128655343566906) (lf 62126769446959) (lf 62126769446959)) (lf 12027628456416746422278) (lf 436900846807679008)) (node (node (lf 2080595991) (lf 3342667) (lf 2080595991) (lf 2080595991)) (lf 1515577) (lf 5167996997) (lf 7047274537))) (node (node (node (lf 1630343) (lf 16175161519) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 13422878792) (lf 56628003282983) (lf 56628003282983)) (lf 106115557138589) (lf 14899937430)) (node (node (lf 5570256915) (lf 2089087) (lf 5570256915) (lf 5570256915)) (node (lf 129204361715875) (lf 138548666662936) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728433) (lf 139103322218709)) (node (node (lf 7969822190145161576584) (lf 3178785) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607913) (lf 123158724870216) (lf 132504104607913) (lf 132504104607913)) (lf 44535120453641) (lf 9445746396616225063072)) (node (node (lf 8191210140627843104918) (lf 3178857) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362543145) (lf 14832738501) (lf 132506789404873))) (node (node (node (lf 630813) (lf 1144046262452601006) (lf 630813) (lf 630813)) (node (lf 127005338427555) (lf 16912539772) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956079) (lf 123709622493337)) (node (node (lf 117108525703317) (lf 141304224686305) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315365933) (lf 100067638165556) (lf 7315365933) (lf 7315365933)) (lf 5570617411) (lf 69825364451407)) (node (node (lf 120409073901723) (lf 3260715) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538930286629) (lf 125358956118106) (lf 33538930286629) (lf 33538930286629)) (lf 128107668906181) (lf 486445941139456036)) (node (node (lf 106113677893785) (lf 10201636888) (lf 106113677893785) (lf 106113677893785)) (lf 1531963) (lf 14966972619) (lf 59380809351210)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129722662989) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 15301910628) (lf 29139809902627) (lf 29139809902627)) (lf 104466155389082) (lf 123709085573321)) (node (node (lf 647215) (lf 141303419347121) (lf 647215) (lf 647215)) (node (lf 97318121824393) (lf 14630920282) (lf 97318121824393) (lf 97318121824393)) (lf 140200686117023) (lf 121510733373595)) (node (node (lf 12282224791) (lf 3178761) (lf 12282224791) (lf 12282224791)) (node (lf 11879702695) (lf 126456051843126) (lf 11879702695) (lf 11879702695)) (lf 125907840344261) (lf 9371954918371161129118)) (node (node (lf 10805813397) (lf 3195205) (lf 10805813397) (lf 10805813397)) (node (lf 279253966913945622) (lf 139653412798566) (lf 279253966913945622) (lf 279253966913945622)) (lf 129206375243971) (lf 15638257831))) (node (node (node (lf 1122437) (lf 132507057823949) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 10201653272) (lf 125905692598437) (lf 125905692598437)) (lf 95507501207548606221221916) (lf 121510599237781)) (node (node (lf 663569) (lf 2072701) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (lf 292768064666533936) (lf 12839492372788972978204)) (node (node (lf 84122774184073) (lf 3178773) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446953) (lf 109964048269376) (lf 62126769446953) (lf 62126769446953)) (lf 127007083520195) (lf 123710025212065)) (node (node (lf 6375596055) (lf 3162451) (lf 6375596055) (lf 6375596055)) (lf 3825655861) (lf 6241787981) (lf 62129454227497))) (node (node (node (lf 79791760533807327459983364) (lf 17114734799) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 14630838362) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401697964) (lf 1777753)) (node (node (lf 10403111059) (lf 8523595838) (lf 10403111059) (lf 10403111059)) (node (lf 1053937981860438178) (lf 102265856147496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7121298999747529801888) (lf 9298167940976811344076)) (node (node (lf 50031738740763) (lf 3178789) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421747) (lf 131954818023496) (lf 3691421747) (lf 3691421747)) (lf 3837283095438648967176) (lf 6778806307)) (node (node (lf 53330676293663) (lf 3252619) (lf 53330676293663) (lf 53330676293663)) (lf 101717107974313) (lf 1695823) (lf 132506789388457))) (node (node (node (lf 1417361) (lf 62129655578704) (lf 1417361) (lf 1417361)) (node (lf 8486285992611741450374) (lf 10201735192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705591) (lf 1794139)) (node (node (lf 7822230220957683957892) (lf 1157564759124345056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906218155) (lf 14228553780) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 15101321435)) (node (node (lf 981886983952629915) (lf 3211569) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 270246767524986900) (lf 138553095848026) (lf 270246767524986900) (lf 270246767524986900)) (lf 7969930299079227113608) (lf 15906709733)) (node (node (lf 7084274890716363292816) (lf 12080685108) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 34638576115755) (lf 1827023) (lf 15906726091)))) (node (node (node (node (lf 1204359) (lf 68726792429645) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 15704563818) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504365) (lf 132505178579145)) (node (node (lf 1695889) (lf 9445818463007429755056) (lf 1695889) (lf 1695889)) (node (lf 97318121808009) (lf 15302008932) (lf 97318121808009) (lf 97318121808009)) (lf 140200551866543) (lf 999920078253801626)) (node (node (lf 13745439023113) (lf 3178765) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226795) (lf 139650191573046) (lf 12819226795) (lf 12819226795)) (lf 8412634141899923931268) (lf 53332690051105)) (node (node (lf 14832345237) (lf 3162439) (lf 14832345237) (lf 14832345237)) (node (lf 105015777091735) (lf 138554572243056) (lf 105015777091735) (lf 105015777091735)) (lf 129207314800843) (lf 62129454243941))) (node (node (node (lf 1105927) (lf 9298240007368016167116) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 12080701492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557187757) (lf 14832803989)) (node (node (lf 1712273) (lf 8389361724) (lf 1712273) (lf 1712273)) (node (lf 10994736874783114616866) (lf 109961363914776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744829) (lf 139103322218715)) (node (node (lf 119307817394327) (lf 3162391) (lf 119307817394327) (lf 119307817394327)) (node (lf 97318524526761) (lf 125357211287616) (lf 97318524526761) (lf 97318524526761)) (lf 13893165251) (lf 141302345474265)) (node (node (lf 12819112095) (lf 3178845) (lf 12819112095) (lf 12819112095)) (lf 3825655833) (lf 7315628109) (lf 7584161865))) (node (node (node (lf 7379382255801213173892) (lf 15772475567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811120685952352403462) (lf 15301927012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1564735) (lf 5973286937)) (node (node (lf 29139004497941) (lf 17114587327) (lf 29139004497941) (lf 29139004497941)) (node (lf 3020251173) (lf 119858042454056) (lf 3020251173) (lf 3020251173)) (lf 9445602264933327044768) (lf 9298154428528259072156)) (node (node (lf 10404369013426501156891) (lf 3162407) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3959873587) (lf 15034122336) (lf 3959873587) (lf 3959873587)) (lf 114912455614661) (lf 7181459523)) (node (node (lf 53330676293657) (lf 1105925) (lf 53330676293657) (lf 53330676293657)) (lf 101717107875993) (lf 6375989323) (lf 1080992019110461608))) (node (node (node (lf 1679493) (lf 508966138500743216) (lf 1679493) (lf 1679493)) (node (lf 26940786663461) (lf 12080783412) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672799) (lf 51133398278219)) (node (node (lf 30238650343447) (lf 1157563658807279808) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906218149) (lf 126455917625396) (lf 15906218149) (lf 15906218149)) (lf 55530236715075) (lf 15101321423)) (node (node (lf 4093878299) (lf 3195187) (lf 4093878299) (lf 4093878299)) (node (lf 12685090997) (lf 128657893703776) (lf 12685090997) (lf 12685090997)) (lf 8560262142083443753096) (lf 130307497435301)) (node (node (lf 1335331) (lf 12483338298) (lf 1335331) (lf 1335331)) (lf 279256166205636650) (lf 53331750412361) (lf 129758144315562))))) (node (node (node (node (node (lf 286725) (lf 62129722712109) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 1736709) (lf 3422871587) (lf 3422871587)) (lf 103916399583387) (lf 62128917192781)) (node (node (lf 253969) (lf 16175145169) (lf 253969) (lf 253969)) (node (lf 3837174991453258285064) (lf 12885426193) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691405487) (lf 423388948615282762)) (node (node (lf 100615582834835) (lf 3227907) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719399) (lf 102266795671606) (lf 3288719399) (lf 3288719399)) (lf 112713432342723) (lf 14967070927)) (node (node (lf 4093878293) (lf 3309885) (lf 4093878293) (lf 4093878293)) (node (lf 34638441930791) (lf 128658162139236) (lf 34638441930791) (lf 34638441930791)) (lf 58829979607107) (lf 56631493189671))) (node (node (node (lf 1597603) (lf 132507057873101) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 17046683653) (lf 95119098552483) (lf 95119098552483)) (lf 35738221977645) (lf 8855446076609906966672)) (node (node (lf 1695903) (lf 2072805) (lf 1695903) (lf 1695903)) (node (lf 128104984289417) (lf 16107044881) (lf 128104984289417) (lf 128104984289417)) (lf 9371810785588483047582) (lf 68725987057755)) (node (node (lf 18143619751945) (lf 3326221) (lf 18143619751945) (lf 18143619751945)) (node (lf 1450033) (lf 123157785346106) (lf 1450033) (lf 1450033)) (lf 56629748359235) (lf 436900847076180048)) (node (node (lf 2214846487) (lf 3195211) (lf 2214846487) (lf 2214846487)) (lf 101167352037526) (lf 1053962173398212802) (lf 62129454243913))) (node (node (node (lf 1122439) (lf 16175161575) (lf 1122439) (lf 1122439)) (node (lf 30239321546787) (lf 12885426183) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021037) (lf 14966907031)) (node (node (lf 5570207763) (lf 141304224522429) (lf 5570207763) (lf 5570207763)) (node (lf 129204227498147) (lf 126454038577176) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171377) (lf 139103053766861)) (node (node (lf 7969714099905612644488) (lf 3195163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751766697) (lf 139650862661696) (lf 106114751766697) (lf 106114751766697)) (lf 1646665) (lf 9445746397716005191840)) (node (node (lf 12819095703) (lf 3293535) (lf 12819095703) (lf 12819095703)) (lf 3825639465) (lf 14027432133) (lf 132506789404901))) (node (node (node (lf 237573) (lf 1144046262452797646) (lf 237573) (lf 237573)) (node (lf 127005338443943) (lf 16107044871) (lf 127005338443943) (lf 127005338443943)) (lf 35738356211759) (lf 15101272217)) (node (node (lf 117108257235091) (lf 141304358904033) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315267629) (lf 131952670539816) (lf 7315267629) (lf 7315267629)) (lf 5570601027) (lf 53332690034719)) (node (node (lf 120409073885339) (lf 3162411) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482805) (lf 16913170556) (lf 1482805) (lf 1482805)) (lf 128107668906183) (lf 55531981545509)) (node (node (lf 106113677910169) (lf 1089553) (lf 106113677910169) (lf 106113677910169)) (lf 864792845495992472) (lf 14966989007) (lf 59930565173291)))) (node (node (node (node (lf 286739) (lf 68726792478797) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 15033171973) (lf 11476983971) (lf 11476983971)) (lf 104466222637210) (lf 101553901350691461298487312)) (node (node (lf 647175) (lf 16174948529) (lf 647175) (lf 647175)) (node (lf 101716168335525) (lf 1736721) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372703) (lf 423388398255423514)) (node (node (lf 12282175639) (lf 3293443) (lf 12282175639) (lf 12282175639)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (lf 125907840311491) (lf 140202699612319)) (node (node (lf 10537361557) (lf 3309887) (lf 10537361557) (lf 10537361557)) (node (lf 30239992635415) (lf 128658296356966) (lf 30239992635415) (lf 30239992635415)) (lf 120410416455883) (lf 57181517430822))) (node (node (node (lf 172037) (lf 139104127639757) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 1105937) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311901) (lf 6107586579)) (node (node (lf 139273) (lf 1876149) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 17046683665) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356260897) (lf 68725987057741)) (node (node (lf 3246879176145877778440) (lf 3260687) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 35737416605737) (lf 131953878499386) (lf 35737416605737) (lf 35737416605737)) (lf 12027736542807803314182) (lf 436899747296051232)) (node (node (lf 4228112411) (lf 3178833) (lf 4228112411) (lf 4228112411)) (lf 35737953558581) (lf 6241755211) (lf 57731273269289))) (node (node (node (lf 1122313) (lf 17114734823) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 1736711) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472885) (lf 14497136790)) (node (node (lf 3025491222364862709779) (lf 1040478) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167055019) (lf 139648178307096) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728417) (lf 123709890928797)) (node (node (lf 7969822190145161560200) (lf 3211553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7084346957107568115856) (lf 125357748158536) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 44535120437257) (lf 6913040483)) (node (node (lf 1318945) (lf 3195245) (lf 1318945) (lf 1318945)) (lf 4362543129) (lf 15906480325) (lf 132506789404841))) (node (node (node (lf 630829) (lf 1144046262184165550) (lf 630829) (lf 630829)) (node (lf 127005875298467) (lf 17046683655) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956063) (lf 119311307448473)) (node (node (lf 117110136316053) (lf 141304224686273) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686315) (lf 102266661453876) (lf 11879686315) (lf 11879686315)) (lf 5570650179) (lf 69825364451359)) (node (node (lf 120409073868947) (lf 3309867) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661720085) (lf 126458467762266) (lf 33538661720085) (lf 33538661720085)) (lf 128107668971721) (lf 468429893160960036)) (node (node (lf 123705863938201) (lf 11274616837) (lf 123705863938201) (lf 123705863938201)) (lf 34638710399019) (lf 1695947) (lf 59380809154602)))) (node (node (node (node (lf 1204357) (lf 62129722662957) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 15435874309) (lf 55528894275619) (lf 55528894275619)) (lf 1548349) (lf 132505178595529)) (node (node (lf 9961593105864873607174) (lf 141303419314385) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 15033171985) (lf 128104984289447) (lf 128104984289447)) (lf 105015911309487) (lf 122610245001371)) (node (node (lf 6715326495144419672198) (lf 3211529) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819243183) (lf 128655075131446) (lf 12819243183) (lf 12819243183)) (lf 125908377215173) (lf 1843297)) (node (node (lf 12684894365) (lf 3227973) (lf 12684894365) (lf 12684894365)) (node (lf 252231819058266134) (lf 131957099724906) (lf 252231819058266134) (lf 252231819058266134)) (lf 129207314784459) (lf 15503777959))) (node (node (node (lf 1220741) (lf 132507057823917) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 11274616839) (lf 125906229469349) (lf 125906229469349)) (lf 95509714830349899919622172) (lf 14564368581)) (node (node (lf 1187977) (lf 68726792364093) (lf 1187977) (lf 1187977)) (node (lf 58827831894059) (lf 100065759117336) (lf 58827831894059) (lf 58827831894059)) (lf 292768064666533920) (lf 12839492374438441746460)) (node (node (lf 101715094462613) (lf 3195157) (lf 101715094462613) (lf 101715094462613)) (node (lf 91880723694654925561987088) (lf 14228652096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 13893181639) (lf 141302345490641)) (node (node (lf 6375858207) (lf 3227987) (lf 6375858207) (lf 6375858207)) (lf 35737953558553) (lf 7315529805) (lf 7047258185))) (node (node (node (lf 79791760605864921497911300) (lf 17114734767) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 15033171975) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9298023808194401697948) (lf 6510288969)) (node (node (lf 84672462880915) (lf 17249067231) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944579064430763) (lf 105564391079976) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545776) (lf 8265136760400524181660)) (node (node (lf 50031738707987) (lf 3195173) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959857203) (lf 138551887888456) (lf 3959857203) (lf 3959857203)) (lf 3837319124235667931144) (lf 7181492323)) (node (node (lf 35736342732825) (lf 3187075) (lf 35736342732825) (lf 35736342732825)) (lf 101717107974297) (lf 5436465227) (lf 128108474212521))) (node (node (node (lf 1679505) (lf 62129655578672) (lf 1679505) (lf 1679505)) (node (lf 8486322024707362447494) (lf 11274616849) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705583) (lf 52233044189267)) (node (node (lf 7822230220957885309060) (lf 1157564759124345024) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879686309) (lf 119858847760436) (lf 11879686309) (lf 11879686309)) (lf 13624729795) (lf 123710025195727)) (node (node (lf 1286173) (lf 3244337) (lf 1286173) (lf 1286173)) (node (lf 252230719546621972) (lf 139652607492186) (lf 252230719546621972) (lf 252230719546621972)) (lf 8560226109437932765320) (lf 130307766132933)) (node (node (lf 8264866511433774596240) (lf 12214255621) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638576115739) (lf 1712209) (lf 15906726059)))) (node (node (node (node (lf 1335431) (lf 68726792429613) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 16107044869) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504349) (lf 132506252353741)) (node (node (lf 1302663) (lf 811091) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 15435874321) (lf 128104984289445) (lf 128104984289445)) (lf 140200551866527) (lf 120960977551514)) (node (node (lf 18143619768329) (lf 3195149) (lf 18143619768329) (lf 18143619768329)) (node (lf 1433771) (lf 105565599039546) (lf 1433771) (lf 1433771)) (lf 8412670170696942895236) (lf 53332690018385)) (node (node (lf 14832607389) (lf 3211591) (lf 14832607389) (lf 14832607389)) (node (lf 101717107859607) (lf 139654083887216) (lf 101717107859607) (lf 101717107859607)) (lf 129207314768067) (lf 7047274597))) (node (node (node (lf 73735) (lf 9298240007368016167084) (lf 73735) (lf 73735)) (node (lf 8412526037914533249156) (lf 12214255623) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557187741) (lf 14295802005)) (node (node (lf 1204243) (lf 68726725247036) (lf 1204243) (lf 1204243)) (node (lf 10994736881380318609451) (lf 14228324376) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691389089) (lf 123709890977949)) (node (node (lf 119309428007063) (lf 3211543) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751783085) (lf 126456722931776) (lf 106114751783085) (lf 106114751783085)) (lf 127007486173379) (lf 123709890961569)) (node (node (lf 14966595743) (lf 3195229) (lf 14966595743) (lf 14966595743)) (lf 35737953542185) (lf 14027432139) (lf 7584161833))) (node (node (node (lf 7379454313395251101828) (lf 17114685647) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218610196643) (lf 15435874311) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244535) (lf 15101272277)) (node (node (lf 10182728842672787832836) (lf 140754602934462) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094009387) (lf 123156577386536) (lf 4094009387) (lf 4094009387)) (lf 9445602263833815416992) (lf 9298167940976408625308)) (node (node (lf 102815008792731) (lf 3211559) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405347) (lf 15302557796) (lf 3691405347) (lf 3691405347)) (lf 119310502125765) (lf 7181459491)) (node (node (lf 87045020344130017658339344) (lf 1089543) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115288703145) (lf 6375989319) (lf 1049465172316979368))) (node (node (node (lf 1417373) (lf 17248952557) (lf 1417373) (lf 1417373)) (node (lf 57727649128487) (lf 12214255633) (lf 57727649128487) (lf 57727649128487)) (lf 96111964126363120197550110) (lf 51133398278171)) (node (node (lf 30238650327059) (lf 3162371) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906349229) (lf 128654940913716) (lf 15906349229) (lf 15906349229)) (lf 55530505150531) (lf 17114603743)) (node (node (lf 6241361947) (lf 3309875) (lf 6241361947) (lf 6241361947)) (node (lf 12685058213) (lf 131956428636256) (lf 12685058213) (lf 12685058213)) (lf 1663051) (lf 15369543845)) (node (node (lf 2617548835) (lf 12885426181) (lf 2617548835) (lf 2617548835)) (lf 279256166205636634) (lf 62127843434569) (lf 1941613))))) (node (node (node (node (node (lf 548869) (lf 68726792478821) (lf 548869) (lf 548869)) (node (lf 3615787041520735256611) (lf 1736837) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 105015911211163) (lf 62128917192777)) (node (node (lf 385041) (lf 16175145137) (lf 385041) (lf 385041)) (node (lf 3837174995301750325256) (lf 12886089792) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691405471) (lf 423388948615282714)) (node (node (lf 10268893331) (lf 3252619) (lf 10268893331) (lf 10268893331)) (node (lf 4228259887) (lf 105565330604086) (lf 4228259887) (lf 4228259887)) (lf 117111478853827) (lf 17114587355)) (node (node (lf 6241361941) (lf 3162431) (lf 6241361941) (lf 6241361941)) (node (lf 34638441930775) (lf 131956697071716) (lf 34638441930775) (lf 34638441930775)) (lf 12175256455500821782594) (lf 57181517660230))) (node (node (node (lf 873787397950718084) (lf 132507057873069) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 17046741118) (lf 99517145063587) (lf 99517145063587)) (lf 35738221977629) (lf 8855446076609906933904)) (node (node (lf 1695919) (lf 2072789) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 16107315312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371806279240076607646) (lf 53332555816989)) (node (node (lf 48930482233365) (lf 3162383) (lf 48930482233365) (lf 48930482233365)) (node (lf 35737416622121) (lf 125356808634426) (lf 35737416622121) (lf 35737416622121)) (lf 56630151028807) (lf 436900847076180000)) (node (node (lf 4228128799) (lf 3244363) (lf 4228128799) (lf 4228128799)) (lf 855785096552431766) (lf 1679437) (lf 62129454243881))) (node (node (node (lf 1237127) (lf 17114734827) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 12886007872) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021021) (lf 14899937478)) (node (node (lf 1812127763) (lf 16980484285) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 128653061865496) (lf 129205167038635) (lf 129205167038635)) (lf 106115557171361) (lf 139103053766813)) (node (node (lf 7969822190145161576596) (lf 3244315) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132503030833321) (lf 14228717640) (lf 132503030833321) (lf 132503030833321)) (lf 44535120453701) (lf 9445746397716005126304)) (node (node (lf 14966579351) (lf 3318163) (lf 14966579351) (lf 14966579351)) (lf 3825639449) (lf 14832771277) (lf 128108608659657))) (node (node (node (lf 368645) (lf 1144046262452797614) (lf 368645) (lf 368645)) (node (lf 127005875314855) (lf 16107233392) (lf 127005875314855) (lf 127005875314855)) (lf 35738356211743) (lf 14564270233)) (node (node (lf 117110136283283) (lf 141304358904001) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009381) (lf 138549740404776) (lf 4094009381) (lf 4094009381)) (lf 6644342851) (lf 69825498701903)) (node (node (lf 102815008776339) (lf 3195179) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834789) (lf 17047388286) (lf 33538661834789) (lf 33538661834789)) (lf 128106595147913) (lf 59930162274341)) (node (node (lf 123705863954585) (lf 1187973) (lf 123705863954585) (lf 123705863954585)) (lf 833265998702641304) (lf 1712335) (lf 59930564976683)))) (node (node (node (node (lf 548883) (lf 68726792478765) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 15033475168) (lf 93469629776035) (lf 93469629776035)) (lf 855787295844155546) (lf 114912858317001)) (node (node (lf 385055) (lf 141303419347177) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 1736849) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117047) (lf 122610379350219)) (node (node (lf 10671546515) (lf 3326211) (lf 10671546515) (lf 10671546515)) (node (lf 279249568330498086) (lf 123157516910646) (lf 279249568330498086) (lf 279249568330498086)) (lf 125908377182403) (lf 17114587343)) (node (node (lf 12684861595) (lf 3350935) (lf 12684861595) (lf 12684861595)) (node (lf 34638307581975) (lf 131956831289446) (lf 34638307581975) (lf 34638307581975)) (lf 129206509478091) (lf 56631426072614))) (node (node (node (lf 303109) (lf 139104127639725) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 1187975) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810925) (lf 1522266157645053970)) (node (node (lf 270353) (lf 1745077) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 17046839422) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356162593) (lf 68725987057693)) (node (node (lf 3246879176145877762056) (lf 3293455) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 62125695672361) (lf 138550948364346) (lf 62125695672361) (lf 62125695672361)) (lf 12027736546106338197510) (lf 123710025212113)) (node (node (lf 6375596059) (lf 3211601) (lf 6375596059) (lf 6375596059)) (lf 31339772813353) (lf 7315497035) (lf 7584161893))) (node (node (node (lf 40134926082057) (lf 16175128783) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003266595) (lf 1736839) (lf 56628003266595) (lf 56628003266595)) (lf 139101174472877) (lf 122060287819926)) (node (node (lf 10134659219) (lf 1040446) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 98967321215016) (lf 129205167022243) (lf 129205167022243)) (lf 141300197695649) (lf 139103322218701)) (node (node (lf 1269787) (lf 3244321) (lf 1269787) (lf 1269787)) (node (lf 8855234388183685070992) (lf 126457259802696) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 3837319128084159971396) (lf 7181475939)) (node (node (lf 35736342749209) (lf 3342701) (lf 35736342749209) (lf 35736342749209)) (lf 3825541145) (lf 15906611405) (lf 128108608430249))) (node (node (node (lf 9887797121271134814212) (lf 1144042963649282222) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875364007) (lf 17046757502) (lf 127005875364007) (lf 127005875364007)) (lf 34638576148527) (lf 123709622395033)) (node (node (lf 6641530511650192507012) (lf 141304224555201) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11611234469) (lf 105565196386356) (lf 11611234469) (lf 11611234469)) (lf 3615931174303144902723) (lf 12913153249393756454942)) (node (node (lf 837756402579759250) (lf 3326251) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2213861519564692815892) (lf 128657491050586) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 128107668906121) (lf 486444291670442020)) (node (node (lf 123708011454621) (lf 11275378728) (lf 123708011454621) (lf 123708011454621)) (lf 34638710399003) (lf 14966972615) (lf 486447590205374506)))) (node (node (node (node (lf 1335429) (lf 68727060930637) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 15436128358) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026805) (lf 132506252353743)) (node (node (lf 1302673) (lf 141303419314353) (lf 1302673) (lf 1302673)) (node (lf 101716168335497) (lf 15033573472) (lf 101716168335497) (lf 101716168335497)) (lf 105015911309471) (lf 122060556427466)) (node (node (lf 1253401) (lf 3227913) (lf 1253401) (lf 1253401)) (node (lf 1450159) (lf 131953610063926) (lf 1450159) (lf 1450159)) (lf 125908377247941) (lf 53332690051161)) (node (node (lf 14832378013) (lf 3293509) (lf 14832378013) (lf 14832378013)) (node (lf 279253966913847318) (lf 138554169589866) (lf 279253966913847318) (lf 279253966913847318)) (lf 120410416439491) (lf 127558852591782))) (node (node (node (lf 1351813) (lf 139104396091597) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 11275395112) (lf 125906229502117) (lf 125906229502117)) (lf 95509714830349899516968988) (lf 14832804037)) (node (node (lf 1319057) (lf 8389492828) (lf 1319057) (lf 1319057)) (node (lf 58827831861283) (lf 102264782405656) (lf 58827831861283) (lf 58827831861283)) (lf 292768064398032928) (lf 123709890978005)) (node (node (lf 88520954929289) (lf 3227925) (lf 88520954929289) (lf 88520954929289)) (node (lf 91882494582086001678942224) (lf 119859653066816) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127007486189767) (lf 141302345490593)) (node (node (lf 10805829787) (lf 3277139) (lf 10805829787) (lf 10805829787)) (lf 4362543159) (lf 6241755205) (lf 7047258153))) (node (node (node (lf 110512261243017) (lf 17114685671) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811084653856798556166) (lf 15033491552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298010295745849426076) (lf 53332287234073)) (node (node (lf 1220629) (lf 17249067199) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 109962437656616) (lf 1417261) (lf 1417261)) (lf 9445602264933595545760) (lf 9298167940976811344028)) (node (node (lf 10404224882845128286226) (lf 3227941) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557187619) (lf 139651399532616) (lf 3557187619) (lf 3557187619)) (lf 3837319128084159971336) (lf 6913024067)) (node (node (lf 53328528777241) (lf 3219847) (lf 53328528777241) (lf 53328528777241)) (lf 106115288719529) (lf 5436465223) (lf 132506789159081))) (node (node (node (lf 1286277) (lf 62129655382064) (lf 1286277) (lf 1286277)) (node (lf 8486322024707295297670) (lf 11275477032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705567) (lf 52233044189259)) (node (node (lf 1237015) (lf 1157564759124213952) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 123157382692916) (lf 12685025453) (lf 12685025453)) (lf 111063963566275) (lf 140202833862875)) (node (node (lf 2214830107) (lf 3260721) (lf 2214830107) (lf 2214830107)) (node (lf 270245118056103956) (lf 125359358771296) (lf 270245118056103956) (lf 270245118056103956)) (lf 8560262138234951729288) (lf 15638241477)) (node (node (lf 8265006124671624773776) (lf 12214902838) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 34638576050203) (lf 53331750412365) (lf 130307900137643)))) (node (node (node (node (lf 1597575) (lf 110016382146554406048989228) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 16107217008) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860085) (lf 132506252353737)) (node (node (lf 1433735) (lf 811059) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 15436226662) (lf 128105521160357) (lf 128105521160357)) (lf 140200551833775) (lf 122060489179290)) (node (node (lf 31338296188951) (lf 3244301) (lf 31338296188951) (lf 31338296188951)) (node (lf 12819226791) (lf 109963645616186) (lf 12819226791) (lf 12819226791)) (lf 8412670172895966150788) (lf 53332689952801)) (node (node (lf 8117414157133615939732) (lf 3227975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015642742935) (lf 139654889193596) (lf 105015642742935) (lf 105015642742935)) (lf 981897982156300482) (lf 57731273498697))) (node (node (node (lf 188423) (lf 9298240007368015970476) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 12214919222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472891) (lf 990910679573102740)) (node (node (lf 1543675923) (lf 68726725247036) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 119856968712216) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744825) (lf 121510733455565)) (node (node (lf 88520954912905) (lf 3227927) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783081) (lf 128655746220096) (lf 106114751783081) (lf 106114751783081)) (lf 15503777987) (lf 141302345441441)) (node (node (lf 10671579287) (lf 3277149) (lf 10671579287) (lf 10671579287)) (lf 35737953542169) (lf 13758980293) (lf 62129453998121))) (node (node (node (lf 237585) (lf 17114685615) (lf 237585) (lf 237585)) (node (lf 100616656707747) (lf 15436144742) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244527) (lf 14564368585)) (node (node (lf 10182836931262867980292) (lf 141304359002353) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7315234859) (lf 125355600674856) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 1826911)) (node (node (lf 120407194837147) (lf 3227943) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691405331) (lf 15436775526) (lf 3691405331) (lf 3691405331)) (lf 128106595147973) (lf 1876069)) (node (node (lf 87046200935750735069642768) (lf 1106053) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288703129) (lf 423382350740144198) (lf 1080992019110232232))) (node (node (node (lf 1679517) (lf 16175177937) (lf 1679517) (lf 1679517)) (node (lf 26940786647049) (lf 12215001142) (lf 26940786647049) (lf 26940786647049)) (lf 96114251527134608856825886) (lf 51133398212635)) (node (node (lf 10256524826167014998022) (lf 3187075) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8707709976289488486564) (lf 131953475846196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530505183301) (lf 15101321375)) (node (node (lf 2214830101) (lf 3178813) (lf 2214830101) (lf 2214830101)) (node (lf 12148056213) (lf 138553498501216) (lf 12148056213) (lf 12148056213)) (lf 58829979623499) (lf 1062977070777794724)) (node (node (lf 2885984291) (lf 12885991488) (lf 2885984291) (lf 2885984291)) (lf 270248416591036442) (lf 62128917192783) (lf 62129722712165))))) (node (node (node (node (node (lf 155655) (lf 59930565189709) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 14630469637) (lf 11208532131) (lf 11208532131)) (lf 855787295844155546) (lf 101553310987325458780586000)) (node (node (lf 647185) (lf 17248952529) (lf 647185) (lf 647185)) (node (lf 3837174995301750308872) (lf 13422362641) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200686117051) (lf 423388948615217178)) (node (node (lf 100615985504407) (lf 3260675) (lf 100615985504407) (lf 100615985504407)) (node (lf 3154468903) (lf 109963377180726) (lf 3154468903) (lf 3154468903)) (lf 125907571876035) (lf 14967070879)) (node (node (lf 6241624093) (lf 3211583) (lf 6241624093) (lf 6241624093)) (node (lf 34638307680295) (lf 138553766936676) (lf 34638307680295) (lf 34638307680295)) (lf 12175328513094859710530) (lf 57181517660198))) (node (node (node (lf 1089541) (lf 130307900350669) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 139271) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311925) (lf 8855446076609772716176)) (node (node (lf 927837191354318982) (lf 2072757) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 16912449553) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1581121) (lf 68725718605901)) (node (node (lf 3246879176145877778452) (lf 3211535) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 62125695688745) (lf 126456320278586) (lf 62125695688745) (lf 62125695688745)) (lf 56630151012419) (lf 436900847076114464)) (node (node (lf 6375612447) (lf 3293515) (lf 6375612447) (lf 6375612447)) (lf 104465886920854) (lf 5436448843) (lf 7047274569))) (node (node (node (lf 1368199) (lf 16175161551) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 13422362631) (lf 30239724216359) (lf 30239724216359)) (lf 106115557138605) (lf 122060287819926)) (node (node (lf 5570224147) (lf 1153060608667254972) (lf 5570224147) (lf 5570224147)) (node (lf 102816082649251) (lf 131951596797976) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728441) (lf 123709890928845)) (node (node (lf 7969822186296669536392) (lf 3277083) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132504104607917) (lf 119860189937736) (lf 132504104607917) (lf 132504104607917)) (lf 40136939708425) (lf 9445746397715736690848)) (node (node (lf 14966841503) (lf 3342687) (lf 14966841503) (lf 14966841503)) (lf 35737953443865) (lf 15906513101) (lf 128108608659625))) (node (node (node (lf 368669) (lf 1080992568866095278) (lf 368669) (lf 368669)) (node (lf 100617059360931) (lf 16912449543) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956087) (lf 123709622493385)) (node (node (lf 99516339658901) (lf 141304358772929) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234853) (lf 139649252048936) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 69825498701855)) (node (node (lf 120407194820755) (lf 3244331) (lf 120407194820755) (lf 120407194820755)) (node (lf 29140480991253) (lf 123159932829786) (lf 29140480991253) (lf 29140480991253)) (lf 128107132035269) (lf 486445941139456068)) (node (node (lf 123708011454623) (lf 10200743941) (lf 123708011454623) (lf 123708011454623)) (lf 864792845361676440) (lf 13893198023) (lf 59380809351242)))) (node (node (node (node (lf 548899) (lf 68727060930661) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 15301640197) (lf 1351717) (lf 1351717)) (lf 103366643761306) (lf 123709085573325)) (node (node (lf 647199) (lf 132507057856721) (lf 647199) (lf 647199)) (node (lf 101716705222823) (lf 14630469649) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117039) (lf 122610379350171)) (node (node (lf 12282159251) (lf 3350935) (lf 12282159251) (lf 12282159251)) (node (lf 11879702699) (lf 125356540198966) (lf 11879702699) (lf 11879702699)) (lf 117111747322053) (lf 17114587295)) (node (node (lf 14832345243) (lf 3178821) (lf 14832345243) (lf 14832345243)) (node (lf 279253966913945638) (lf 138553901154406) (lf 279253966913945638) (lf 279253966913945638)) (lf 120410282221763) (lf 15638257863))) (node (node (node (lf 565253) (lf 139104396091621) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 10200743943) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810909) (lf 14832836821)) (node (node (lf 401425) (lf 138553767657652) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 92369177608216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738221944865) (lf 12839366271999406604316)) (node (node (lf 88520954929301) (lf 3326223) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446957) (lf 139650460008506) (lf 62126769446957) (lf 62126769446957)) (lf 13490512067) (lf 141302345490653)) (node (node (lf 4228112407) (lf 3342673) (lf 4228112407) (lf 4228112407)) (lf 31339772813337) (lf 5436448837) (lf 62129454227529))) (node (node (node (lf 79790579942186610048679940) (lf 16175128751) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540137507) (lf 14630469639) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472861) (lf 14899789974)) (node (node (lf 10403094675) (lf 8523595838) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 100066832859176) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197630113) (lf 139103322218653)) (node (node (lf 50031738724379) (lf 3277089) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855301943827497320592) (lf 128656283091016) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 3246987285079943315464) (lf 6778806339)) (node (node (lf 53328528793625) (lf 3285391) (lf 53328528793625) (lf 53328528793625)) (lf 106115288719541) (lf 8707854109071898132676) (lf 132506789388489))) (node (node (node (lf 1286289) (lf 1974385) (lf 1286289) (lf 1286289)) (node (lf 6715398561535624495238) (lf 10200743953) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 34638576148511) (lf 1008925627771322520)) (node (node (lf 7822122132367603810436) (lf 141303419248833) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992683) (lf 109963242962996) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 12913288357382577569822)) (node (node (lf 981871590655615122) (lf 3178801) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 270246767524986916) (lf 131956025983066) (lf 270246767524986916) (lf 270246767524986916)) (lf 8560262142083443769540) (lf 486445941139210276)) (node (node (lf 123708011454617) (lf 12080021509) (lf 123708011454617) (lf 123708011454617)) (lf 33539064422427) (lf 1695943) (lf 58830449360938)))) (node (node (node (node (lf 1597573) (lf 68727060930605) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 15704342533) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311931) (lf 123709085556937)) (node (node (lf 1433745) (lf 132506789224625) (lf 1433745) (lf 1433745)) (node (lf 128105521160359) (lf 15301640209) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866551) (lf 122060556427418)) (node (node (lf 18143619768341) (lf 3326217) (lf 18143619768341) (lf 18143619768341)) (node (lf 11745452199) (lf 138550679928886) (lf 11745452199) (lf 11745452199)) (lf 7822338331541218279556) (lf 53332690051153)) (node (node (lf 12684861589) (lf 3342661) (lf 12684861589) (lf 12684861589)) (node (lf 105015777091751) (lf 139653681234026) (lf 105015777091751) (lf 105015777091751)) (lf 129206509461699) (lf 1908841))) (node (node (node (lf 1613957) (lf 139104396091565) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 12080021511) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557187765) (lf 121510330671253)) (node (node (lf 1450129) (lf 8389492796) (lf 1450129) (lf 1450129)) (node (lf 10994520702001000833058) (lf 105563317338136) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 292766964886405152) (lf 123709890977997)) (node (node (lf 101715631349911) (lf 3277077) (lf 101715631349911) (lf 101715631349911)) (node (lf 91882494649641645491191824) (lf 123158187999296) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 15503794375) (lf 123709890961617)) (node (node (lf 10805829783) (lf 3342675) (lf 10805829783) (lf 10805829783)) (lf 3825655849) (lf 7315497029) (lf 57731139051561))) (node (node (node (lf 6198790635083801870468) (lf 15772475599) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811120682653817520134) (lf 15301640199) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 9298023808193998979228) (lf 6510288921)) (node (node (lf 29138736029715) (lf 141304358756543) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 14228455464) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595480224) (lf 9298167940976811278492)) (node (node (lf 10404368998033204142098) (lf 3309861) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187603) (lf 14631469146) (lf 3557187603) (lf 3557187603)) (lf 3837319128084159954952) (lf 6913024035)) (node (node (lf 53330676293661) (lf 57349) (lf 53330676293661) (lf 53330676293661)) (lf 106115288719513) (lf 6376005711) (lf 1080992019110461640))) (node (node (node (lf 1417349) (lf 62129386946608) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 12080021521) (lf 1384489) (lf 1384489)) (lf 69823216672815) (lf 52233044189211)) (node (node (lf 30238247673875) (lf 1157564758318907584) (lf 30238247673875) (lf 30238247673875)) (node (lf 12684992677) (lf 125356405981236) (lf 12684992677) (lf 12684992677)) (lf 1613893) (lf 123710025195679)) (node (node (lf 1946378261) (lf 3309873) (lf 1946378261) (lf 1946378261)) (node (lf 270246767524872212) (lf 126458870415456) (lf 270246767524872212) (lf 270246767524872212)) (lf 8560262142083443769480) (lf 15638241445)) (node (node (lf 8265006124671624741008) (lf 12482723845) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 32439015923739) (lf 62127843434573) (lf 15772246187)))) (node (node (node (node (lf 1335443) (lf 110016824881924623630434348) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 16912449541) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860077) (lf 8265082710607389065360)) (node (node (lf 1695879) (lf 679987) (lf 1695879) (lf 1695879)) (node (lf 128104447385737) (lf 15704342545) (lf 128104447385737) (lf 128104447385737)) (lf 140200551833759) (lf 1810525)) (node (node (lf 48930482233367) (lf 3260685) (lf 48930482233367) (lf 48930482233367)) (node (lf 1433767) (lf 14228602938) (lf 1433767) (lf 1433767)) (lf 8412670172896167501956) (lf 53332555800657)) (node (node (lf 1302559) (lf 3342663) (lf 1302559) (lf 1302559)) (lf 104465954168998) (lf 1053955576194228418) (lf 57731273498665))) (node (node (node (lf 319495) (lf 9298226494919463764140) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 12482723847) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103916399665325) (lf 14967054487)) (node (node (lf 1812111379) (lf 17249050845) (lf 1812111379) (lf 1812111379)) (node (lf 129204361732267) (lf 123155503644696) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 139103053766869)) (node (node (lf 119309428007061) (lf 3277079) (lf 119309428007061) (lf 119309428007061)) (node (lf 132503030849705) (lf 131954281152576) (lf 132503030849705) (lf 132503030849705)) (lf 15503843527) (lf 9445746397716005191888)) (node (node (lf 12819095707) (lf 3342685) (lf 12819095707) (lf 12819095707)) (lf 4362543157) (lf 14832738507) (lf 7047028777))) (node (node (node (lf 368657) (lf 17114652879) (lf 368657) (lf 368657)) (node (lf 127004935774371) (lf 15704342535) (lf 127004935774371) (lf 127004935774371)) (lf 35738356244511) (lf 14564368537)) (node (node (lf 86321931657363) (lf 141304359002337) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703013) (lf 126455112319016) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 53332690034767)) (node (node (lf 102814874558611) (lf 3260711) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840787) (lf 15705210986) (lf 3959840787) (lf 3959840787)) (lf 119311039013063) (lf 59930430972003)) (node (node (lf 87046201075363972919820304) (lf 139269) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 101716973658265) (lf 14027448523) (lf 1080992018976014504))) (node (node (node (lf 1679533) (lf 16175177905) (lf 1679533) (lf 1679533)) (node (lf 2066251531580122365960) (lf 12482723857) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 96114251522628260181950494) (lf 52232909905995)) (node (node (lf 10256632915856606773254) (lf 3195139) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (lf 11953832472922519257092) (lf 140202833862863)) (node (node (lf 4093911069) (lf 3195197) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163456660) (lf 139653010145376) (lf 846777897163456660) (lf 846777897163456660)) (lf 50033081278531) (lf 1892455)) (node (node (lf 6644080675) (lf 13422362629) (lf 6644080675) (lf 6644080675)) (lf 279255615845777434) (lf 53331750395977) (lf 68727060930667))))))
set_option maxRecDepth 524288 in
private def p2437641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfba1c5c11f04f604741c5838d1885313e38288da988727ac1f78c42989b212c3278a2318971b744684c4394261e5c12087950a6e27fc3dc8a1b109630fa1f7c797048200b401587a10f361e9c50d8a0f13fe310c4fd834907dd31261b989ee988f11340404c438396076450586610c3a310c3a38c458df630fa621c8e3187f2334511411f84f627ac120811d035203d4031800113ae047c4f980ff127624044a1815506da27bc60cc353120b00b4015837286db0f441d1411f84f6047c08e81a901ea0e2c1c6836c886b1484325436d93d604541b681d9141624141208c191426308c507802d005610d2619c9e113b21bec5fb841103920c6c0534905805e00a44828a131846283c3e989ff119a288c37d85530a42193a1f7c37313de0f6c11982a686db27ac1208063005a00ac000836d02aa250c480892707de30ca21ac373115627ba1f7c9df13ae0fbc482809304a2284a1b6c241005a00ac1b6843518673064509837313de30b66118c259156283a611c74b188130660178029184a27fc2a989698a421e5221ac9eb00ca018c4ef802f005a00ac014800113ae0fbc4828a1304a2024c492892711fa24044a4897d1286077c0ab83f906e610d435188b512d227fc2a985570f0618146208a1b0fa2283a4b4c7d50fa6286c4aec80f141d24160178029184a1f2c4ff8a1b0aa6155c50185210c0a306432543ef984630cc509436d93f627ac12089e113b2019403189df004e001400189d7060e0fbc1b689ef07b630b44b48093124a249c49488fd120224144a4896512ba26740ef82b904aa1d4c6208a0f046630fc15580590a8614a43c24c41805e00b43b54c3f8fa61f444ff8a1b187b181443b4c378e0a193a60fc8e1187525a61b689ef060e019403189df0006000461b8c1f11fa25240ef8c3d140e055c4a3890912d20ae43a987850a42176c32788d10e0a288a61ec8a71877287c61cc6a3117130de6118a12986b14943c24c33805e00b460d89ff0fa6283c3a5876a983f01940018963183d308e6128c22985b0c1c03289df0006275c199896f11fa24944ac89630126095460fc2b90ea61e142908525183e27fa613c9d112b909ee13d82410f52309c50945dd93c2276424a8493014d09ee13d811f023a06a407a80630002275c61680ff127224ec49e893f11fa24044828909128624a44af81550bba055a617c9ff0cfb14dc60e45dd93be00b401489d7185e0924049828712de252460d89ff0bba12b461945dd80ca018c4ef81df066e1b7c2fe87230cfa17745018521183930ce08a89d913c2009c13b8057005e00b425781d906620fe45058a1b113a198430e876b141e280c3e78c318a2615e2617c02d0052000c4eb825906060a1a616c0f50352047c123824b142630944ff8c1b1857277c0178029000a275c0498929120a2674296855284f709ec61587a9023a3052615c27b1426090408e8c27182930a637e8746984f1e5c3df89ff182f14dc3ca4c15805a00a414343f792520fd64e8899c84f706a41838c1507ea09ec1fb452b8ea622821fbc9f3060e090407a89df0002275c07f893d120a24a404985d113c227641d388cd1446127c24e80a684f7018c0d48001060e30541fb83ef182e055c13d83f5023e047407a89df005e00a400289d70496284c1b689ef0a56024c4948905133a14b42a989ff184b14dc60fca03183b1974325452b8496284c13d8307023e03d42958a17183627fc29b8c1d119e2154511452b849609ec08f80f5183e23f44cc852a9847306c4ff4c198cb6282a295c5811426072c00289d7183627fc2958537183a233c51185dd184630644fd4c238be6308450585fd1096286a610c8e70cc21bec3a34c1d8dba1b7c32686611415306e01780291835305e183806513be000c4eb89411286251c47e89011212249c49d896901260ae460e89ef182e307e13d811f01ea00bc014824b1426307c60d89fe983f25bc4a485371832019403189df03be0cdc2fe88710ffe229c50f4c1d823a0db6016802b06d9306e2a985d50aad30660ec8a0b178e198451186fb0c99305e00089d701fd30560328063000600040aa82b71827251c4e7896898230d4c20e836e981f1d2c3b44c0d902a205c0364c0b86020ada604c9a113a6263a5fec5ef17f9301e43085ef014d30163a687fd0fd1300e1908c01909a029a5ffc74d100a1f9a5fec321014d2fee0b1816b02d22fec01282c1058e02042c580a697f7058c0b4858f0b2a020415e80a697f31d343f74bf7893612640534bf5864621ca5f9c7fd0ecd2fc60ad840a97df083c1b74bed81aa0dca5f5c16b0d2d2fa6125838e97cf19443224be58d8602025f1c20f04192f8642e885b014d2f7e48d89d512952f764938bdb80da2f66480891a91f723ec0084bd78b361fe25eac01100da23ec4e9891897a71eb43b44bcf979e24925e8c9a1179f274c4d5482b905a20ac0404bcd8b322f2e3848694979310dc2054bc788e223325e2c80f1787109c45b4bc18a6e19125dfc59509e92ef612782511777004404988ff13aa249a5dcc901176f249c0494bb584c2029c05980b514e22ece1ec81489763042c3254baf8a6e2eb6132879497572be43d08afc97530efc5824ba7960a0f245674ba596ba1e845b04ba397422c141df8ae897430ec41da8aec973f2e7c5c087a117092e7e3cd87ad1719) (q (ReplayFast.packedGroup 6 0xf541d38a0313d6090413f8c5881cb0f14016802b00520ddc09684ab1889018e1e28c68800303944f9811d13f603d44f783cf074600041e689eb04ca284c0908c2c800303944f9811d13f603d44f78c61091a288c22c8c8b00c6277c01580290002275c467812d03621c7407f81df1272274c4a4427f8f521efc46b411d8796322c07a802b00520474511812d03b2322208ec3cb13de03944f98c8b01ea00ac014812d023a284c13f8a028897175c465427f83b2282c632865b08b219241d386f918d504764668459074e0e8412083d118da27aa072c0f5191627bc07c811d01ca09fc511844b191124261ed8c74889700a401583b9193a27ec09681cb022a280c4848ca7183e27ac22c83db09aa104c2258c4f140d24260e589e113b2009c5098c2f143619f44ff8c1b00b227ac1ed83490f961364156848f1211306e3df8c1b18b2091c6154c2f991a327c6284c1f83960ee46538c41195227ac50d895f082610dc1fd89f684ff27bc08e827e92bf0f6c4af427f805200ac1dc8c8b01ea32744fd812d039609fc467871d1416318c501427f805a00a422c838d08e227dc21b84d709aa0c8c1ed827e823b328408e48d7985e284a08ec9fb077227bc64580f513c227640158029025a072c08e8a2311ce23945058a1b140632344ff865d183a14cc324853711ae1c143878a13140e029c6538c1f13d6104c1ed8cab867a1342646c02f00521ee46464c9f805e00a42908537193e27fa654c7a11859310644e8c40994f092c6364ca59846283a08ec02900560ee4645812d01f203d403189df005e275c6528a0b03be252447e8925119a232c23b8093189a176c2eb866102393296014802b0772322c09680f50e3a232a651c3db0692134238ec02f00521b7438e8a030c92193c32e85210239328664580f51939327e3dc8552925f024c487892e993b00a401583b9025a07645058c9f1446119c64e4c9f98be280a64ecc651405326e20e83fa993318143944c9382d61a72648c4ef0a8132363028556906320c40404c8b81ea322c511865101ea3262635c9e113b209b463580a6990f0ee40964c49906a226261fc8311131250e41a8c929203123463043f38e961e121f6c74b0f110e2e24083a0823f125c205411d8a9e27fa072c11f01ca047407a838b08b2321c1d483a0871732141e283cb13de27ec630848d187d04863cd8c24823f000403181a913ae03941c080ff127624044a1815501ea00b40908c8b1446323422c83f307da047c1d089fb079e0e2a1d9c31d014d0e262908784870b1ba446840e5823a06a407a802b005227cc1d989fb19220e141c480e50259101e37288ca81cb11640a6806313be00044eb86570cb2322c5018a0b13fe288c23b847113ee05544a18901124e024c2e8865113c22764016802b183a192429786fd014e31244ec8027086e101c163802501ca034a64ccc730c91325e3308648992b1bc43244c93906e0202648c11d19220ee46424c9181ea32321d9c0f50766323408f8c8b1445323e1ac838e991b322c3288c8c9283274c4a04c8d9446312c3244c8b8cae32265018c5f14150ece4f983b3190f0474642c02b005204b2641c1c709453206382869698ff1c340534c7d93aa250a63dc4c7081531e621e840a98ef11644674c758692136213fc27f13d531be3d08c3b8ea61e1a619c41711710db638185990d39047e0d480630002275c230846702aa03fc4a189d5127504761b68459023e04740d480f500c600b4015800113ae31bc5098c3313f630ec4f980ff18c224ec4f78901128605541f98372987711640e581a9029a03d44f089d9071230ec4f58c590f76286c427884d1096029c51181c918e71b744654c33823e04740d480f5186531c629e864e98df116408f811d035203d461989fb18da27ac63789f307aa0e82637c11d023e31b44f580f5035230cc1c48c3a98db1ea462c4c3b805a00ac62489fb08b205341ed8c6d1876288c2388c6e987711640e5814d1876281c22583ed18df2f244fb4c3b93c2276438286970d3a193c0e484f30b7e179c5f0859e88970f6c0e58c1f09aa112c61d4c6d93f611640e5814d13c2276403189df0002275c50581df129223f4492894102aa11c42368a2301261bec47385d10392136419e80a6986711640e5802d005600a425681d90956282c1bb827f13de27ac61989f307a20e82619c14d00c6277c00089d708ce116c2318a2313ee055461989430ba22ee2635c6fd0c9131a6016802b18b70d441b94c55890e2f221b6c11f023a06a407a80630002275c62a89f301fe24ec480894302aa316c1b68a1298cf1b844674c6583b2282c631c8cf0cb6313636e864886db0db462689ea98c30f3c1d04c4d98b21eec3df8a1b13fe14dc626436d805a00ac132836d13de0d4c1b94c5f8cb61bec3244c5b805a00a462f8c5b13d5317e62289fb07aa2334511848d0741317648289ee98b71ea41414c59805a00a41414c578e0e193a62ac38f06a227bc629c8ad1405314660e89fe988330943cd8c40988b07645058a030cb631143244c43919e288a4afc34909b524264f089d907de1c3438780a687df1e4c327438b86de27ba13dc02d00560dda12bc6b50d2d047e13d89eb048204740d480f500c6000c00089d7023e0e2c4f980ff127624fc1b68901121227bc4a1895f02aa094c12b83530616) (ReplayFast.packedGroup 6 0x2cf26bcc35908b60e3a1d9c047076535de1a9835116052fde0538bf71ae535d624f8d738e1e236a6b8c1c30c9d35be3a5874d171535b64e989249ad713c42cf4d6986a60dba6b3c497074d30c6198887895331e643b348c38e961e7c6834073918601ca36bc65d178101ce5548d0900de01cc36986db0dae2a7461888a90c5e2a646b2c6451ac71d2c1c446d78dae2a9434f88b51152354454c4d618ea634026aec35107620e426abc0f50c9d1b4e36986b5151930c63cd87a715322a2432e8c308daf2a3431786d6995332a446646d79a12357454e86450a421b5c6ab4d5f848232226aecd090da619144618aa90dae14dc5448a8d11521ad454c8a951ab7203c66f4d59915a2a326abc7850e96353e54c88a91519352e1f084d09a07044c47ec0d10815230e36986bf15191b5e3dc8d0315111b4e68480b9016a01bc03988fd0dae1b4c36c87471a9623b44618aad150a353c46646d7914a1b5a6aac21906e5354e69586489aa32014696c84315411b5e68480b911fa02d403780730dae1d1c5548d5115321a7c4568a791a3a2a944778d2c9aa301bc03988a311521b6268fc04d050530c63cb87a7186133ee68f8cfb14f930c66188a889a0702e405987970f42340c2bb4d4f88b2025403784611502102c0b780d10c9130c605c80b3186135362a582869a97237c3a34d498dc2232a6a3c7851a73148432248fd91fa34e26a2c4611199350e22c88cc9a831f3c44c4d3f8e9a1da269ec929012534ee3ad88a09a7301bc039862f0da534de23888ce9a6b238460f4d33804205ac6714d318ff634be34f88b49a5b32845424d2b81ea0e42694c80f0ecd349e2098d258d3e22e2691c8451541348622c841309a1347e05a80b307520ec41dc8a7914e2197c075814a9a1334246398aac9a3b203c45a4d1b89022a0268cc8a50dad345e3a987849a2b181432987229a270d441b74d1182163002679c65719e5343e1ab8d0d8c562282685c219181d3426039870500de1bec65b86d69a0f08643b54d058ff61d9a681c53715390fde29483f701253406125878699ff08641b74cfd82160f5c0a44cfb816a02cc1d483c514e233e6085814899ef10541fd4cf586a22282679c1d90e4933c610c837699df14842b84ced866221ca675c69f0e8933a63a687fd0ed1339e036858513422462672c26b0f29338e2cf869c99c30d641c84cdf8c0a21c266ec60510f1336e05b80b304ca0a9266cc4fd0ecd335e36e869499ab201445b4cd384961e22668cc730c9d333e3a687fd0f5a1d9a666c1d301b2049a665c459074d2f764ea88fe92db2f74049490f92da161448789a899930b9416f84b6998f0d441c84cc58fde1fa42d68584998720145e14cc183a2119425a4cbf81b20dc265ec415096532ee1df8353082a0dba65cc265074d32ce6598cb7914a2a3265ac91900d932ce5508aa9151a22a44568a9914f21d3440288b70826109c20e8a85150232cc20482b10fd132ce22c8487119a2ab2658c413117132be20e88b8995b121c26b4bb99772246a47ec65b151923ee47e88fa9953116420984d6994f201445a4ca58ff622d2650c4271171327e3ff88b4993b1a9c354806c9343274c4d0445389e216f428e445188a601ec2284c3f8c3630fa646c3d5191709941564c47889e311a644c3d5073d31b60f686cf0e8531ae46d849117f931a62e680810d9e20fa632c53d18ca193c427884d0222029a632c0230a7a1e54427826e98c7172428e47b78f6e318c56a87b11695318e3de87af15b91ede3db8b8498a70f04628c04d02591ede5a887b715c5157e324855f0c9d30b60db81c309ad2f963628be4985714e427a4c1f891a236a601c3e103de05222eec66d0e8d09fe50185dd13d622b44f783c304fd300632f864a84ff17744f5827f1405277e37c873e93af213c60049898a6e192a2eec00113ce262400080f513c227644eb8c5313de31442ee83bf076227ec4f9864b0c9217b437e89df014d17766288c5313de03d463485dd13e5275e60f89ef1416275c4ff865318a203d401780290c96148461583bf076227ec4f98c030aa530ae4eb89ff0ca6314429089d713fe03d46348c2b185a27ca60fca0b13ae27fc32980f5183d314600089e707520f7c1ec89ef188b31a44f94bb58692134a4ebcc4513de00044f3805501ea27844ec866513ae052432586490a6606ec0538c5113f62ed462cc3b118d131464f080f50002279c332805513ae05240a381910c9206ec25381f50df6288c466845908ce0e844f94c4f863e0ab24ebc00113ce31144f7802d00560ea44eb4c458002279c07a805507be19940a380eb1405310e12d82aa988314cc3254c2f84ba0e8a616ca13184b09941d14c0381ea27844ec87b90f4e286c5098265074a122c6014c1f8c9627fc2908c1f13fe1ecc6124c2b8f4e307e01780290aa5306e37c8c198a6619325dac9f313bf12245da83a48bbb192c32485ed01ea30642ee427f8002279c07a865f04fe192436e80f5005a00ac014837318320a0c1a889f7048227cc1d38459092e310a4ebc3d918b627ca4c4c65f140525fe50b8805141d24e623388cc8bbb27dc2ee83a091af119c467471d86620a1a255cca514250486049847b1256273c4c4411d84821e2a072c9d512fd018e23088ce800303d4645800100c627cc07289fb078a30644fb838b0902))) (q (q (ReplayFast.packedGroup 6 0x37845b088ef1bc636e26f2ccd510862d7a6ecca8d1bb137864378b6311e2203c33088b70c9a104c39a84d09b7b2a3452683af16ba36ec3bd8de116c636f45b08d0309a2378e421841319aa2d7a6f0c43d1bc136f65268b63101e36f26f0cd0309a136ee3e685370cca0154156857704c6192c32281090bc6029a5f6cb5b075e2d7447288e116c22d8c4078bed1b7536f66818da709a12fb629b866511a619121d7c77b161209dc5268a8b1406292c5468a05075e2fb43ae87d311562bc41a883b11b7a313c5b28ddb09a61354191834906862d8443b85f31b5e2aec6e888a316c537461d88ddf06a2233423c84771ba1377e12787570f0d36be3e9866500aa07a46d785789bb72a345028413087a10ec21c836f1bb62d8a627c8db1baa1c3402a8bf7067a313a6dec77b1612150c6de832306922d846ef887310ee16cc4518bcf96ca2a2c52588f10e26232c466844b0c0e06cc23b8bce9bbf0d245b084cf0fa629345468a0511c22fd45b187fb0ffe2d7c4698be10c9e19240e481650a5e156c01282270ef936f63e988ab15e21dec5848351076236f45468a051bbe37845b088ef1b72104c21d843906de20c4040820f0a221df26f0c8a316ca21bc47888cb0dba325a6efc7d30ef62c244558af107620d445468a0511c2239c5b18db9082610ec21c836f1bb702041078511116e1fec3be4dbd8cca01540a3814901aa133c1b9820f055d2fb65468a0516b636f45f68ddb16c20d243ea84d31bbb104c21e843b08722d8c0408619116e1fec44c4ddb951a28146e58b63087a134c26a8323068621cc3fd88c71b06375e6d8840a9bab236c2f8870f0df62fdc19e84d309b210ec0f94bed9b7a0ebc5f68dd71baa2d925e7cbcf012537566ea8b5a9bb310f44768db89baf2d6c3a588e511c22d845b1880f0ed2083c5fa8da9054d2fb65ad8bed16ca37561f98dd38a4233426e3c2cd081137162f880a697db1f545b08b5b11c22d8c4078bed1b7723845b188e7151a369c6dcc40b1b6213425f6c2a31b710ebe3bd8b0904ee29345458a0314962a3450280f51b761d743e988ab15e20d446e28b65075e0ec41c8839308f211dc120824f17da2aec6e68b631b8e0c8c6e8834916c137464398877102e112c049892713aa373e48d8953181a087c06c83729b8f134c1538d9f88262fba5f6c7d30212199402a8105055a0aac19e8227014e00942998d9e875f1f4c3bd8b0911562bc41a880f517da2aec1d783930482371c5268dc897db22ac57887d30cca01541d883510726090415682ab099e083c5f6814a9b8b1f4c5268a8d1b8a236c38786fb0e1a2fdc19e831f09a61364156843b026a07ca6e2c77b161222ac57883510fa603d452688e511c22d8c1d88393048237146e38dc991fa044c0de840a9b8f104c2648dc69b8b2d845268a8d02120154156832317c221cc3ff8b5e9b771dec5848a4d151a2d6c3a58dbb16ca37146de8abb077237345b18dcb16c20d243ea8dc909a606dc209843b116e07cc3fd861d1131373621e84d511fa06dc0894dcb901e21cc45b83230826134a6e2c77b16122d6c6dd8b650e9629346de8abb077237145b08d031b931f541a4877b1612134420984370f0e23345788241070e371e1b7820f054d340e0db84cb1a0537165b2886f07e614846e38dc516c5371e4768b59087a1dec5268a8d140a23f408981bd038a06dc46584d10dc20d0c5ab8be50d2d371645888f11b87232c6e0c6611b7f1b743224dbd96b636ec5b28b5b0cca36d26dcc80f1b7136ee5268a8d1b76236c37d870d0e0a2d645fb8b57062a214c2698b61087a36dc5b14dbb8ef62c243a58543094e23944708b6116c6203c3b4820f10e61e1c19183030482366c1534db98e961da44398787041e0c8c12082a49b6f1a8c68e4db591961b746b24db38c3a07b46d04db1836a06240f94daf8a2202026d6c69f193d369e20988b69b4b203c45b477b87aa0e7c12e826107161dec3288a4d151a28140858111021e2aec05380250cae14e45ac8bdf8df219123bdca4d151a0f541cf8261071604440538a0504ba043c012853902162aec1328b5d048203d42538a8b1406369c5a280590f4e36945b285eb0be21e2c3c386450e961d4c33788cd119613d45ad8b5f0e2606cc28588ab108e2bc445187750ef62d841e28b63055e0c8c1a1887310ee02042a48173025630345ef81de9b4f293454683d5073e09841c58111014e281412e810f004a14e41328b5d1b4e1e6c5ad85070bd613d26d5c6a31169369e1ea839f04ca2d745028a4d04ba2a34130838b0222029c08780250a72369c6d4c2410f0d369e3a5875316b62d7c283859709e936965268a8d17c2368e3c3875316bd368641888989b3f141c2ba483b87520ec4578843709a120c64198830907320e403f883a9b372ccc4708b6311ca2d845a28a8b14961e5c6cd8ad70f9a1f4c5ae8b5b0e96203c3b487670f0a21c443984df0baa0b7c1998d9d8a5225bc4ccc9d31331366e3cb824b16ba1f1442a8b5b16be203c3a6887304f21da26ccc7690ede1d3c27f4d978e961e1a6cac265073d364e3d88cec9b230d6423883fa9b1f2f1c4668d8d88c22c126c5c26b074d362629a87949b0f1ab445c817f0e49361624a8bfc9b071b3436780808973131c25c839e9b03071c2504d7f8f361e226bec48b020e0e826bdcb29082e) (ReplayFast.packedGroup 6 0x246c4e08c0d0dda10bc64e88b89bef1b744078b5b0ff62a2c5018a8d140a104c21d84391172133c1b780810d3e07fc10788a10efa19cc2de869516ad2fd66e4886f116223c43bd8bf5149a369c39a42a3851e2d146e48b65054637765b1843d11da2d64681c60510e237dc4cec8a316b5248639e840a899f205c45c836f06e2087c0c28957099e30321d7c8b710e20ebc217842d0c02267247ec06d099f271449042a39b922d94458886f11e2340c19184cf09920a8c47e87c716b63746407887291fb21bc3bd8b09051e09dc5458a03149628145ae87d70eba22ac5788dd11576198c601814b11fa21dc46580f10be61b740cc87409a073724458886f11e21dec5848277149a2a2c5018735082610dc2658af110760d4445b88b906de0dc44078817030a2d6c60687c7123a2d744e88ddf12aa087a39ec16500491cd626887350e7a07bc68186489b9323844738be116c5370e5af8db58ffe22da5f0c77b16120a3c5a28b590ca6181413b8a4d1516280c546899510e221dc3ff880f102e20541918b5f16b621545f088ab16ba2bc46ef8351076236d4209836f06e2087c4ab89c5124201b4356817d0e5536d62688d9d83c606dc3378648932b1b743828d1512531a8c5ab48ff91562bc21d7c873116e10b4199428f875e0f84494899516ba1f341478b61069229345468dbd09ae37240f389d6851f0ebc1d483db15e21dec584835104ee129c2a183e1125223fc5b28d9d132a2d743e68537051e370c6e4428f851e1e524cac2770ef62c241d783e107b62bc4494899516c20d243ea8db49baf13a43c24db5894e150c47f8b651b7a37243308db49b932a346874dbd951a28146ee4db58c3a22643fd8db5082610f445b8b629b6b2a3450284d71bae07b43c288311b371d2c5ad499584ee129c3bd8b090a860ebc1d483e115760f6c578892911fe2d941a88a8b1406292c6ef8dc91b3a26543308dbd1bae36d43c28b5b0eaa23341c688a31b362d8c0e58dd10646135a4cac4a711fe2d941a889951c053676209843d16c622dc4078b5b0fa6376a4cac251094e2aec47f8b6516b22a2c5018a4b151a26545ad88a316c637441918d0e932b2a2c5018a4b0e960fcc6ce89951bee2d8a6e4c77b16120ebc1d483db15e20d4413b84a70a860f8449488ff16ca19445268db516b61f4c6ed88cb0dba37243244dd78a4236fc4654995901e22dc3b3842d09be26526decc731bf5366e095812700a6035c4898bdd97ba0042687cdd709ad26564398871066616bc4bb84ff138a265247fc351149a2a2c5018a4b151a236c37d870f0e1a1c145ac8be117ee2d5c5af82ff10a621845b08b5d0ea61e1c127852b1a1e1e143148011120623fc4e889d512e6266c29485fd10e221dc1718332979f035c0654929875e0f8455d877b16120f6c57883a912522d6c1a8854304ee2a2c5018a4b1b7a2d746cd8b65179e2d844778b590cae232c46686e70dca11dc0498e03124a0e344e9891100a604a406b8bbd0eaa1e1427488a0979f2d6c2a184a711462f3a701c3930f1603d46e94bcf96ca377c1a88a8b1406292c5b18dd1119a0c145e788171b9f373c19989d512e12f3e5b1886f10e22f3c45a4dfb87261e2c6fcc0f50a4219326cdc4a711ca23844738b6116c6366c5ac4dbd8fa637ea6cdc351149a2a2c5018a4b151a377c6de82511b36205c3ff8b5f17c2067c6e789d5124e25c404983330bfa21da6e7c8171b9d366e5458a031b3537d63518c9e9b7b1e2c2908dbc9b3721cc43888b70c0610bc2168bd9866626760368bd912e124a66cd83af07521dec58483db15e20d442a18a8b149637d45b088e511de2d945ac88cd119611dc23c86dd0dca024c49489d1133a38045ae85370c9e03d46fc83929c031d2c3c288a109d214a26ffc6ab09c637f603684ff123a264e4e889929beb366c1d783a90ef62c241ed8af1098e0d442a184a704ee2a2c5258df316ca37d44768b591bee36745ae8dfb8a6e36f46fcc2410f2936766cb82511b3a0fca6fbcd4916ae29345468a050ffa2d7c20482c518e62f9434a8bfb0d2d37d64378b63101e21c468e8bcf8b622f3a6f9c3a90ef62c241ed8af106a2129c13b8a8b140623844738b6316b2203c45b887310e210bc216860300da246c4ea8971066637c61828303071d366e3e68b5d075e1dec26383e1149a366c5b283f30a4231cc6e4864e9bdf0b2c2044d9d8e96303c3b3887310e2086c26f83330bfa36726cdc7cd16ba1d2c3bd8b090a86129c3c382511b3537b620984089b3f134c6cf82ae932327544c84deb887a360c4634de98ffa2d7a6f3c0cf031603c26f1c2090479378602a8140989f082c2044bed862e10421d7c77b1612293454683af16ba14dc3e68bed11561e54578824106a20ec46de8c4f16ca0e4c07a8cd09b7b0e4c07a8de097db29341d78b5d0a6e1f345468bed189e2d946de8cd09b9b134c26c843b037607ca6decbed151a29341d78b5d0f9a1dec5ad8537140a378c1a4833d16c236f46e68dcb16c5378e29b87cd09a613646dd8437087610e40db811303e6007c330823d0c8a0a9c37c8263014d2fb61d78b5d0a6e2fb46f0c64f11a637666398b6497db2fb4264833d075e2d743e685370ef629346e48dbd949a2a343328055021215dc05385e30c892fb65ad83af16ba14dc5268a8d17da36ec6de8dd916c6)) (q (ReplayFast.packedGroup 6 0xb3405383af1c230704706c1bd0c9d381e18d84088e6b1dec52687349bd711dc4664dc5844e0a241d787949b672d641478b610f5a2d6c6d988a311e136ce6cf8a4d151a2814470885510c22d8c5af8c9f0d3e1a8c5ab8bfb881610245fd81691b8a1a526d0c055029525a612089689b3f0a3c3cb8a8d140a2d746cf8db3087610e40408ba50f360d2430c8da116b536ce6cf8b5d051e1e5c5468a05174a1e6c1a48b5b09ae36cc687c4d307c2343a6cfc77b16122d741478797151a28145d2879b10f62d6c47f8d9f082610dc21d843915e202041a8851117dd367e1478ba511de23945b28b5d0f362d6c44383491b3d373e2f88dae9b3f1dec5ac828f0f2e29345468a050816102418d8d9f07c2232c36e86e116ae05ac0b48113014e36be2f7864e9b3f13446dc80551b5e2f8611882ae93931e9c14749258fea1a6a47fc3b111fd24860b4840a9233062426a47c1901a202c03644cf84ee2a2c5018a4b07b62bc46f98093124e24944ea89d3123627246fb88050f81131628384f4875f14d4298892085470704205428f97c20a8c3bd8b09051e2d1454684cf07520f841ed8abb15e219641d78b61069213145b1843d09ae072c68781e7119a11e46cf44c5875e2d841478b45099e0f8455d83db15e21dec58483a917c20a8c5468a0511961b7448c8b591b9e104c21d84c5087222e4040869f1bab186c3a24dcf8ef62c241478b4517c2133c1d483e115760f6c57883af16c20d2448c8b590cb2233423c82a309ae072c0f38d9f86a229345458a0314962a346cf8b5f13ae2d743a9852b0f0e1e14274838d0a4a2ef46e5c0d7024d367e4248847014d3036411882501010ebe1478b45099e0f8455d83db15e21dec58483a917c20a8c25382771516280c5258a8d140a0ebc5b1843d1c0e2d646cf8b5f181a07b436784d7118e0c8c3fd88729b3f2a2c52588cb119a06cc6cf87fd1339367e1a8887310e237c42fd8093124a274c4b7833305c20b7c1b74c0d9056231c6c18995858a10221d7c351075d133e151877b16120a3c5268a8d140a26545ac84cf16c20d2426984d9082610dc21e81ef15e22d8c02c8351076222dc1b78d9f041e1f443e582a516b62d7412087610f0d133e4ca8b5917c20a8c3bd8b09051e2d145458a0314962a345028dcf15e2133c191834310ee21cc2fd87fb1baa0ec41a888cd08ee11e4049892713aa246c64e8c0c899f1dec5848dcf15e20ec41a8899516b20a8c1478277149a2a2c5018a8d140a134c26c8413087a07bc5b180591b96367c45b8b5b099e1f1c6ef8b5c9b9f0a8c4558b5b1b96229c5b1499597c20a8c3bd8b091516280c5258a8d140a26545b0834909a6104c21b843d087610e45788b6301020d441d8836f116e16941738df31c0a23342038dce9adb35b404949958ef62c241478b450ca62f841518a8b1406292c3028deb15e20d441d8887110ee0c8c6f884d309b210f40e58b630e521b946f98e05132937ae151843709a60c8c43b4bf785e20b425f0cb65054637ac1478b4516ca2f841f083db15e21dec58483a90546293454682771c0e2d8446d88530e1a2fda703c71306a22aec2538a8b14062a34302887110ee0c8c1718df1066625c44ea891b1c0e2d8c21e8d0e9c0f37746064be185462f846f5cc7f16b137566f58b6298ff1bec46d4be1854629345468be116c20d2426c8dd503c6236c4298c7e97c30a3c5a282a31c0e10f45b1871317c1381e2698323069230f45b04bb99b4e134a151c77b16120a3c5a282a316c2239447588ef16ca2d8c5ac8bb907520f841ed8abb15e2246648c86531c0a0d446f982771516280c52588cd119611dc3728093124e275448d89531c0e383445c842d00da16cc2db872b0aae046c091839306e607ec10f49199be62a2c5018a4b1bee2464707c9d3124a233446584770dca024a5dcc77b16120a8c5b088e516ca23bc5ac88eb16c60a3c5a286531be60d245458a031496233446584770dca024c49389d512362ee45788351076238146fb8e0d117210b403684130b6613440e5872a9c1b1aac459806d1c170b9c1b74bb986921dec5848a4d151a10dc65188ab179210245ad831b036a2ee440280a7108e2d7a704c5550aae137c2804e079032206c0364e058d5a37ee21788b89bef22dc45a842f085a1aac0364df388f2340e37388ce977310dc5ac8a4d1516292c5468a05116a1a7c35586a316ae36e45e4840903c62fec0b582b10d2a1b7438188cf014e11dc23c82cb058e024c5af8025124e1d3426e89d50fda268c2c2499597723032151c995051e2d1415183e115761dec58483db15e20d4426383a9094e09dc5458a031496340c4768b63075f233423b8479075e205c6ee8c0d1232246c4e989d5124a25c404983330bf621da6eec0d9085e0dc2681c8c910de2d6468188f09b9f11dc4b6499596ca0a3c5a288e716b2181415183e10cde23845b18abb0ef62c241ed8af106a20ea425382771516280c6f9899510ee21c417187ff16be21545ae8dfb1bbe09446e74dc986a20ec464ec42f17ea22e25f7cbef0ef92fd60c28370854737245b2828f168a0a8c6ee49219242029a151c2a31b922d9443788b111e21c4c3bd8b09051e2d1413b8a4d1516280c5258bf5101e205c5ad88ab15e20d441d888cd119611dc23c8df70e6a0c8c43b85fb0126249c49589d5139e) (ReplayFast.packedGroup 6 0x28c2515ca0d145928265128a2a93b328644ec49d5940227524e9c9f113a527464f489d0939f28544e749cb9422272a4e2c9ed1389270e4fc89c2937728244dd4a41890231e2053c9e5014d26de4f289b6936b278c4da40438062010a01cc9db00712636013898c93bb00d4605434f861e0d3a02dc03100b5015e018805680b300c402c405181560142027c0ab009d014e055805280a300ec028404f8076013a029c03b00a5029e4ee80a6803b0074053401b8036029a00cc019014d00965328024947b29340124a39948a009251aca3d004928c65348024945b29540124a2b94da00924ecca6100492756524802493a728e401249d1946200924e7ca5d0049272e52c8024938b28d401249c3948200924ddca51004926de5168024936b28ac012409d813a009204dc09b004901260248024808f011c01240438086009201cc039004926364ec8024813f027c0124045808a0092036c98d00d900464c68010922f263448b4093938a024a485c9c51215269e4e289a6936727144e1491f939e247a486c9cf1219241e4e7890692eb273c4ba492b93a224aa481c9d1120525564e88954927b274449e493593a224d248ac9d112290d864ea8360936327544e549a393aa26ea4c2c9d5134525964ea896492a727544a9493393aa24ca4bcc9d312f125ee4e9898492c7274c4b1495993a62562316c9b50c5925e64d8862c925b26dc316492b936618b21b0c97906c1248e4bd8360812724b4049491f9256024a036c92300d9247648e806c921b247c0364011921a0042485c90b0021241e48380109207240c0084c65803a31925dec03f177931ae0248c6a9afb1d2c6bf4ccd877a33323c6c7530f1935ae3cc8d969a1701246c24c9187ae35f2636c79f1a15318e4768c6c980f012460340fd807a03f219bc0af066d0cd6057833483b702b40ed41df815a077a0eec0ad03b9036e01580da81bb00ac06e4333815e0cca110c02d04410876016821c843f00b410f40ff807a03fa12ac03f04a9094e01f825284b300fc12c4529808214a2296c0410a5913fe01784fe8a0300bc28046078162181a028c02900a1013e014804e8c1702c4305460981621822029c02900a5302e1768de2869f02dc1a74bfd809232425fdc03718c5189605c86248a8301242a0451b806e146a02dc04300b5189e05c86268c4702e4311462181721882076c03301d903be01980ee81e300cc078434d816e0d321a5c0b7069507c605a81f083ef02d40fb40578086015a02cc04300b10b5e16b8c0a83e702d40f94bef80922ff2089c045022509ce023827284df011c1374517806e145a079c03301e508fe01a823e83eb02d40fa4275808e09d2138c04704e1147601b851c8a3300dc28c451f806e147a11ec035047908e601a8238847700d411d4237806a08da4ebc0b51b6127260198de6924f16f46b54453806e114a48dc89d06b608743b4434f85d60d3a47fc1d9077a12ca41dc19b0db601fc22b47c198ce2d623bdc05502911cf62cc86948e6b18342b8461f8e061a52267c1e909b513262f28898875f1ecc5a2429580aa15da147c28f090e0a466a18b64851f0a3c1488b45052a0d243dc8b60852b0a445a289c916ba0a3c3cb877b161229345468a05052a1ee43d98b6116b6212c426884f13ae23fc5b283af07b62bc41a888cb0992104c21d843906de20c4040820f1132170c3be44c9949a2a3450284d703c2079c4188b5911321b8430f8b570b8a2fea1d7c291168a27245ae828f0f722d845468a4d13ae0a5426c81e70376367214ac291168a27245ae828f0ef62c245268a8b1406292c54687b916c2212c42189d711d623bc5b28b5f033e2d8c5ac88cd119611dc37286e101262d5c493816913aa2f2448d8af11bee38143e04291875e0a5419e8349086e2bc43bd8b0906a210e45468a05087602042098d9f051e1e5c2648b5b0a22133c1d882910bde21a44138bee852314443ca829105121cf2264c29506922d843d6828e852b0ebc264828f0f2e0a545ad87ad1b7a2d8214acd9f075e10e45468a050876020414787970a221cd429b85110f2a0a2c14a873d8efa171c2b947358e6a0ebc21c8a8d140a10ec0408d9f051e1e5c30b85370e791cd626484d91b3e0ebc21d8a4d151a14dc6dd81f31b9a06dc32744cf875e10f45b184131b3e212c42a84cb9b862d821d7ca8d149a0a3c3cb8d9f09920ebc265834916c21eb45ad8343067a133a265c33d10be029c15188da875f2a345268d9f0992135c26587351b660ebc41d44cb90c2132a6d9ca4d151a275c61681bb1a1f14dc327483b89922a34687473d8cc215ba39aca8d149a367c26484d509a60cf4265828f0f2e0d245b087ad16b60d0c267ca4d151a281439e44cb90be029c0dd88da8993133c1478d9f0826132421e8b630ef62c24265883b0e6a2d6c21b8af106a21e5c6ed47358f5a37945b044cf9b3e1dfc2a1828f0ef62c2439a886f11ca23ac477884316ca2d8c5ac8b5f1b66233446584770dca133a6d9ca8d149a367c4eb834909a2078c6dc4d898cc2191239acd9f051e2d843d68b5b0f2e29345468a051b66239c1d78735067a0d0c39ecdc50816102439e886905a2097c6c4473d8fe6215c166877d014e141c39e43af851e367c3cb8e07081610241d788690c2214d46c482951c2719842bb43af9b3e29345468a0510ae)))) (q (q (ReplayFast.packedGroup 6 0x11cc23a8a931416294c1f48a45195e16e43548bdb176e3c2e37488ca9e133bb47398f091e0e3bce5038a8f1de53c267838edf951e293c5038ede944f161c4d4806d144e0042783c6a3195d3bb67768ae707863c1a0d4c1a9018a055a783ceed15ce3c047394f05835e06940954f038e961e7c3b54ed383563b4a780c41d16ca3a4477fc8a917113bb63388e731dda2b6c1e18efa9dfb1abc48689bc9df710745498a0b06a632bc45b8bf51df316e435789bf1c9a01b2776ceed11993bde00d89c49dcb38941e28eef155d321605f80da8e2b1c543388ee51de6316662c89f28e2b19c477288cf195e1b7438a87191de6321473489e69c6b38d406d4ef59516280c33883c31de70d4c20e8caf1c0a0fec46786ab0dce3b4a776ce731dda3bca72bc6ab1cad3bce3388dcb07520f142388459159e3bc67278aae9ddf1b747344dcb88e22b3c5198a7308c2116420e8eef0cae32bc70288b70d56372c4654eef95a639445574ebd97b63af45db4eed9ce60f0c7684eeb8016036a774c34711313af63728eab08961aac7158728800300ac01480010251372e239847108ea0d4c3728719123e2edc6428947127e2f6c16e83fd02ae3af46e54ee78216051a768ced11dcb10745458e911dc722a454b4ed186a624147688caf1dbe00f401d865702563b8638c88ca9dbf32bc3558e0508e611d47268bdb1dbb101c5db4ed1883a3b4455d8e9111522b0276dcd691c9a3b661088bd49da3118423884591db23b445218e5114753b664fd8e5113e53b466578ed10e2a232a769c3531c9a0dc448680bf128e055a768c47508e611847028caf0d563b4c7688ed79c9a2f6a76ac00b001e18b2768c94b1da22eda769c47308ea1b945db8e8517b53b4622581db0e513b3e4a08cb49d9b0ae41fe4eab8dca3aaa739ce731d972bfc764c8a515e13b1e70e87229d8b1d3457d4ec38ea21d3c5ee4e739ce63b065be8ebf914a2d6275ec0c501fd313607a8c4c9d77105447f4eb99686116c58c4eb78216262633289889d6b09ac29f8ea49d6702ac05782869d63053434b44e589ca2282757c6971d5b05341fd4eab88961c8a754c6051695304e0ab8c1305713a7e4398871064e387274ac41503a212ca739c3531ce63a545b18ae5173a0f0c6a288a9170e0864748841b08323aa436e86e70dca3a7a754c8cb17393a9e0dd84d69d4b007400c80469d4701341424ea18fd216b43f74e9f8f6a287c5538a67119a2f1c2398b17176e35b44978bdb12de267c7348e99066e2b246f38b531c021b5c5c74e9d809a155a74ace951d3722945b24e95914a2a345028ad714062a2c52583c311462d6c10c87b51d22104c20a841b08322ccc46586e70dca23345e3845908e60fac5848bb71ada2f6c4b78e9316be3a645b08821118e1b1474a8be49d33204474bc60310e13a564378347066e135c269828107ae09040f98c2d074d3a4e3a688070fd105d61a98461082a05d2748c2191ad13a3e10c876e82eb0dc41fd84b111fe12cc05f8175064a036c49a8d3c9d1b34fc5af4e898bd2249a739ce731d122d62745c7550eae2eea744ce7316ca39cc743c8cb0dc22d5a742c3c31c9b0d4c7264e8391462dc2740c5d30b0d39fe30286550e4539ce7398e7d914a2df273dc8a515fd39e631589029cef207c03689cc9ceb137c2964e739cda22946a48b709ce32a6c52d896c9cdf1efc5a54e6d914a2e72735c1d9025539a632f8e6782161922732c7531a8d398e3ac8e618c52228272fc1db0e55397612482451775396e0eb87249cb31a8472bc5ff0e45395636b867d0be207143884e53866212c2728c3d71c9f042c1d04e4d8832392e10a836e9c930a1c14281fb04b129361988a4c9c8f18ac3148151177539165c98605169d390e19883bb0961390623883908a1b143427a4e3f864e21da71ec47508e625b271dc41306dd38e63a688a09c6f036c483893682a7054c5ea4e35926a2472719c6050aa938c605880ad0e512a46548801d0032006c4dd4e2f8e961d345b5885516d938b61a988a09c5338a40aa4e2b83b624344a74e2998fa2eda713ce2707920efc5664e2795a60f0c5764e259c4a0edc1e18ae89c4b2b341d88ace94a310545284e238e1a1c3c00e4e218bc617b42bb4e1f95a61ec459f4e1d8c0617f44b64e1b939633544ec4e199c322b3c1e68ab29c330ee41db8aae9c2f13c434d4e15962620145874df795b6194c56a4de7879a01341434de596fe1a8c5b94de397121ed45734ddb86360c7c1064db3809201143254d8d9b1a36ca6e6c46108e22c126c6c8cf1a6e36326decdbd1b8b2e5c4028b889b8707040b64dbd972e367c5c44dbb9ade36e640287669b672c6c46b8b029b6327644e58d9f8e9a1d9a63ccc79172620145c24d9d8c0a01342aa4d8597122b9c5c88b190e96334a55ccab90ca6196455f4ab99692195c55c4d7f8a1e15c267fc0b300b531e63ff880f1705302e5ba8657158129a65ba86a316d129165228a69116929b608783a094d322dc20e8af50d462bca532c9bb0d4628aa530ccaf116a203c57b4a5d806600dc31e4a5980fa05b2524c2091491295610c8c10948b291445a4a5186a60eec67f4a4d83b20f1c25b4a4985da08da522cb230d462c8251ec217181d246e1a8891a94731e641f94025943a009251aca05147928c64fe8a38945b27d451a4a219442) (q (ReplayFast.packedGroup 6 0x2b944528ad69ceb1bf437c8ea49aa708847a78d531e9e33fc7a9835304423d8473a8b5311960f0c36e8f5d159207bc3318f550e861d1c58b85c508e20e4431080f50bc2193273ac221119633fc3dd88a3114a23345e38e750dd20f0c5e388cd114a1eec5ad8e7516ae3a4422586b908263dd44384f7f807600fc52b821905053df605880af10ed3dee23988cc9ef33acc10c8a969eef07bc1eb84d49eeb1fec4634e7596b62c2473a8f55157534267ba80b5017234243a44f71914a2cca7a7c8cb1ec208847a78f7104413da663186b91ed21a5c0f3816d01a232527bac0b501721d1a7b8c6dd1ee2229433086450a4214dc7b9ca3916b93dc64518f6f914a2d6a7b6c2871ed70a0c18183369ed31ae437887429ecf181c7b1c06d135d39d61e08cbf06a6241472682191d66292c78d8e751c793d865cc8f59914a2d827a9c2211ea63d846a9c3c311963d8c7ac86dd06a63d9c7298ab70cc62ccc7348d5316093d9e36e84611b9a2adc7b2c6631ccd3d667b183c306a639344828cbf119a1eec2308a8314862cc402686591eb63d627b1cd45167d3d8667f88ed17322d4c4658f5d159207bc3318cfd1ebf2f1c58b4f5d878639343dd8a1f154e299c0268659197e3d6c7ac88cc9eb7112c2ed85549eb338f430088710b6e3a727abcac91eab07bc1eb866319f13d4e11088cb1ea63d544794e53882a394a7aac8a3114a2ccc5288b5a9ea723b45cc8f4f919a1b742388b171e9e2b243368e669e9f3a143dd83c3143e2a9c5338353197e3d3c5c78f551e3638f473a8f529eab176c51c8f53970e3d464548b629e9f1b747a6c661178139d610c881106e61da406b8ec28cab195473a4f499bca3d1465a8f478d56205445a4f458d5a3d0621088b89b97181432a8e7f1cae1ca43568dca9e73264c48e4f15865a21e2784cd871cae32d26f2c41f11eb205c45b42219e8222c47368b011bca23d447888cd10de129c53b8a3713de2bd4566847508e211cc57488cb0dba1b9478d8d6d1a7a254c4b78c271e8e3c5455883cd0cae3c24577804d1e8a379c72482851e723d243a58221083e3d2e17388b69e9301343c285210a46193c72e80f506be04a406188a09e8b0cdc171841f116d3c267a38f4515f22bc432e86450a421e143a58f089e8b29e43e48f449e8f29e456687970f7e1ea45778af91e8b14dc6328ce50c9e043c4e94f43901a22da7a0ce6d1d953cfe290811c9e7b1b7479dc6651ccd3c562388f149e731d5c12287869e6f13c42de85189e6b2f1c5744f3393222f6c10b8d989cdb05d45738e6d1e030f0c7804f2d922a2472788c1d901b539b60ba8e6d16c93c1e30185b710e13bee07a83a09cdb05d47364ef58e962e42779c30505093b7e4c984fe9da723f44b5841d06a630447698ede9de30cb440b88729dcb00ac01683749c3b02c470e4edf87fa084415c4ed7848235aa768c3c1197e3b5a721c4151c85372e0e7896c948b3cb434a4715926a036a0bac1750e2a2b6c1e18a45078619c477d47158e2a0f0c56b871507863b941e28e250752233c22c8ef08e2b05d438a8f110ce2372c466471582ea1c547688f071dea2d5a38ac1751e661b8438a8edf1de51c5676887149e673b444674f318bfa161a797c963057139f62908d109c031a94797417582ea380473e48018c0220044384f2f829e1a12700ce0111953cb60e0869a9e57076c48f894e9e33062c06780ec9d0f19743244e0182ea37947438f1911e221bc4668ae51d0a35145538a670dca1b9c239809312ee0cdc70087bf1bce22a410c8b869c032a9c37386e514ce11cc69e83f515ca1b741a98b530dae2e3c3d48e011e5322a45c34f19914a05d273ac04d0aaa39d42ab4e33808200ec7198a469d0f3a1c0ba4ec786a63ca2743c6dd06a622945728ac9078639a432f8f19162d05d60ba8b589383247c4e086ec82eb3a1c6f28ec702ea232a794c41b17e905d656b87170dca1b9c79483c116c6280c5458a4b1d0a05d45998cbf11d62d843dd88cd1e3621c42dc8bda9e531b9437386dd0d3e2a2c5258abb078605d434b8b3313923c9408586490cca33fc08583d7028213047274ec79d8e3c92793cd3716113c965e38b089d8f37947928f2715ae233c230847308ea0f045b18a031516292c59986571d0a23ac5b08cbf1d8d3c9e56b86e50dce0f045b18a8b14963a140ba8b3311d62d8465f88cd14962a2c37286e708e635b47934cbf86a6106c65f4f278f762a2c5018cb51d322672792cad71196379436e86e70dca2d8c5458a4b15760f0c085864902ea19443328b3319fe2d141eb88eb16c2181439581cb0282272445f86969e4702c4056872a9e43107c45b82dd07f13c6e23a8473176d39ce40d8a3c9c830d647204de59bca39cc5808af115ea3c6c4658b009e3f233c2398475117222d43918eab083e3c762d9896c9e371b9c3728f1b0d561ab44668a77146e27bc2398bb717b6107c45b881b1e113c6e45c88b5083e108446686e50dce29dc51b89ef08e62edc5ed88191e113c662388d529e2f03d43244f1595d23c4e22c8e509e1322a457b4eed94f2006400e801b13a5397e7558d6d1d7a25242d98e5e9bcb39cc7768f091bca32ba784ceed1ce63c4c1e18eed1ce63c24789cadb1e233c1c56c4f099dda39cc7848a45948a2d9c787c41d06a632bc786c3fb0cee233a522ce4d16ce) (ReplayFast.packedGroup 6 0x40d2828c5d12055413e32d8a04a09b3e845db48f5885a23d2825c479209303e41c850478d3e00dc0198017002a004c51a90458cba18f2821c037006218743308578a04f40ec4f28a2513ea410c00b80150026409c0125043a08a28446529042a08b005c00a8013117222d47e5842f10323ffe4028fff13b1410e01b80350fa21df281ed03d1441410637088cf0d0a11640a6840aa07f10cc4868980976b23ac5da503d914a28d281dc017002a004c5109039914a281281bc651206b00dc0198017002a004c34f863d146940ce4f28a2513f22f1c4fa503189c21612817c41d1b4940b665789d2a0570b2c05344bb89761d0a4f2c9e5205327c4811c8ad1409405648689810861279600b80150026279424880a31f761c3c46d88e111ca2884012901510aa408c53290279a3a4062811c017002a004c8118caf138640960b4901f0d39408e0518017002a004c34f8697146a06f452e864f0cba150280ac01700f24052810c1690d2d407e3fb8410a03b1da41b787fb0826231a80dc8a914693d4e3d88f52a033403c50850159432167c80a49e593ca403e4548a0493cb27d44f28853091e218418a831f002e217403c80a50b3e28640098015139e1d4c0128a110ffa284400b8013002a009480788d3146a229400b8015002600944e78a110f3200c401a8a211a0227b415482a50fae0f841ed8d1d115e1a7c52e866700ea07cc6d384d693cb029c42885f10bde17ac42d89e4a02f10f420449e59432005c00a8013004a279447388e1144240567df8c9ea027121c46d5011886e1022807c017002a004c46d88e711c2288468e8fbf802e0054009869f0d2a29924f2c9e5002e00540098a351f7e193c32f8112a01b0c541a64e9588be3a52681c4751a0531ae4708c6aa0171994324500990c2029a803c41d116d401613084890749400e10d842306dd40066f58bb69fff278c00b8015004e004c42188cd1196273c23b8fc30f360fca7fec65f13d13fee3048ff983aa1caa7fbc1ef09b13fbe01880351fdd3fd630e85789fe71ed410c87689fe3072c2594fef86920aba7f6c6dd1a6d3fae3a7875111f53fa612582809dcf00cc0188ee69fcf00947e089ce9fcb052c0a381b703e93f8e40780249fc306f434b4fdf8bd21a6a69fc1bb03e920a610d8d3e904f20a44138080907f01f403d883e8f571eac3c44fdd88160bbc2084307860e080415b4fdb86621eec43b4f338c0e3ccc4d64fd9916e22d421584290b623d9a7ebc7691fab22741b74fd3892e10227e8c5a909fd3f3e54a801b003228aa7e6c6970d3a066c2df80809f9710b47e4c81b116d3f163a8835511413f063a587991f821e127e1c0411f893f0646585db1f8601044668fc103661e643a5880f1efa24bc4cf87670bb63f1e26f85289f8b2f6c7db4fc38f321d2c40788710a8a1d9a7e0c30b1ad53efe63586449f7b22841c8838f0eaa03dc07c8bbc9f77239c63f4fb9837a044a7dbc5db1f6b06cc5db4fa187220c2c1c94ef981ae0d5c1b84ee58fa6342602a857480b71064110805b1df23e846844e8d803600740224d098cc6196c55d405b883210747d18fb71aa608841f4841911623b9422888ef1a1210742388459161e3a3402d8fb49d1b3edc20c8e8d04413ede1108ef908313ed67d18ac09f4310741e0865b1f413ece4548b329dcb106420e84611dca0f0c5998e911eef22a459c4ee588321074230847108b2354c11088ef1df23ddc746c41d06a61c4c1e08a551dca393452b8a971d193ec6477861d195e3ebe34f8fad98e61cfa77cc7131152280c7428ef89eef3ddc7d1c3c31d213e867488b5a93bf18544ef4ef99516292c746cef9119510666a9822108323a347d18fa09f4b02c40558557150d3e8e20983c31d22228c32d8b5a9d1b3a347d0c65b16c53a36474846108b222944518a8d140a2ccc5ad82190f6a3a34463873b1f413a363fd88211d193e8626b83471b053e7e10c87b51a7d016e0f783d709b20bd422a819b032e1d240a5861d00b53e6e30d87489f1f07bc1eb814a9eef2ce45878f771581318e1a384d6933b0334076441988c2354c11083c311961b747c78b63151a28145998c6312861064748899c88332d8c4748a0314962a2c1e1846108e211641a98413083610647cd88a316b608643da837301ae231c35c8faf16ad3e3e1e18fa50dba0f0c230847108b20d4c209841b08323e7c7d08f2904321ed41b98eb301aa22945a08fa311de035c7d68f8f1f5f1ba478d8e3d1d861da42db876a9f5b1cfc31e85f30c3a13dc5a98fab8cb23a727d4caa71f4f22945454fa59d223ca27d1cb1716822b244778f769f430f0c4824f9f94ce3e764528a4a9f372d8c55d8b09166623a47bb4f698de23da27cccf29133a2d8a794c8a51e513e3e36486b516e1354e6a98ecd1f1d3e5e1fc8f9583fa0b6415c4f938f5a2b727c8c1ff043d3e3e56b8ae3083a22dc40788a915b93e3640788789f170bd41a64ecd9aa608844658ecd1f153b4e40788709d9b10741a983c30f7632bc45b8de506de3dec40a87ff042223347638353083a3b947be8cb51da6258c33b8ecc9f171c4c5318a1b15463a144668ef9995e107445b85b907863b1c71e86e91df13e2654b8f8791522a2a7c2c8a916c13e0e35386a91c793e064a081a89eeb07bc3a14f5d8aba13bc28c4f53843233a26a9cd531e9f))) (q (q (ReplayFast.packedGroup 6 0xe7a843c86f207618fc83f84a720f6046400b80150026425c4e18481073e090485189d32142421a852c1e709b1428e0198035086e0dfa850d00f14221ed44f1802704323ff47e58e05050223f44bb8337213b0c144665097a076403c508907b14aa40a284ad00f142204640188017002a004c01a82ab1fde099412080251ad6273a846c16d0d2d18fe31f8a0493db12347dd463f93da005c00a801320fe046403a90970cb6283431f84590902122c246816d144a233c36e86e1137618bc34b463fa12e196c00b8013002a3b9c08c807507420e7c088863f03e642348408017002a004c458909b082622e484a8a64a1371354268889511e1423608c908d073d425e00a8013002e22b44e9811914ba1a7c4528a21195e270c240838b073e04440098015002e22945108a5d0d3e01d445c8413081610240b7868f062e19142f780a69dcf3b9c08c508da01e423284ac013002a005c4528a21201e28442098cd51172276434f86950b320c7c053508d91b623943c887d693db28048078a11023200c400b8015002600d43d9908d13da0aac13282411b2e273a846d0291402423483d900f14221ecc83f8017002a004c10c90972136303c84a8768a137403c508821914021ecc08c8017002a004c3fd909b1432201451088eb213a285485083a1073e090413682810646132426c81b7014d428608c848909162134053509da01e284408c909d04820e7c22c848d213f2334512509d8f66427284dc013002e00548078a1114021ecc08c8843139e426c1cf8241213b35f42a38282a1370464244848b2133211c0534ee78cbe3b9a84bd00f1422086400b801500261dac78190958e9a2854849c84313b142368078a11002e00540098025146a42344079080a12313e43a7876aa11f0d5447d508d802e0054009900f14221ecc83d8a35115a274c10c827720fe1dbc607876909f213f450a889d0ea20dbc1b990810306104c00a8013002e22b44e98025201e284408c89e313b601dc013841d1f9634744e18cb50d3e12041c588fb14ba0e7c06b826d13d20d3409c84d0a117046424a8493014d42263788694a10f410c506507f940a00540098017115a274c4fe907f1e3a420e34f86c913c941fe00b8013002a41fc4e889fd141a420c00a8013002e22b44e98119210a0e82841ca0d002e004c00a907f13a222b44e989fd2106421622c88a51442109c47f50838232004c00b8015115a41fc08889d1190242064528a209f7f237446d4c81802a004c00b89d313fa01dc03a88b108ae32045328ca09903109c506900f1422005c00a801319aa23fc4ec8c811386102416580a70b321c0c7df8ca0990301d400983e908c230cc0b68a250d3e320283fc0150026005c45689d313fa197c83eca5d0d3e40e44f2507b802e00540098a35115a274c1e289e90cbe004c00b8015146a0ea445689d3078a27a47738118a0130054804906ca0f306940d388cea0ef220446d507587ae41ce085838aa0e3042c3318c94a0df0c74138506d863e09c2835c241074d41a613883a6a0cf0464832c39f074e042c1f3506186164182831c20303f60dba830c3030961417e4538a20a0bb22b451a4119823240a282dc3311879392e2118e4aa0b31264204505788460dbc82ac2df0961414e21281d70965414645e8a04a09f211447c4d3f8dc2235a45ec075006600c432f81431a7e192208cc8bd13d204644fe80370066005c00a8013146a197c452863d13ea2882826c2cb08213cb6796804ea08f255410f50378bb61e12804c85f201140d619084a2a0670b2c24c84109db3085476c4cbd8756116c65e50278e9e240a7fac03700621f547fa49f58d3e328245ec017002a004c45e8a0d13ea1a7c80cca351e3b00dc0198bce9b63237c63f49f593ea28125e7c65b0c7927d600b8015002604644fe88a513cb328451048bd8026005400b903d002e005400989f5023227f40ec871306a20eac1b189e313b601dc03a80271162109c6ee845706de23fc51a8cc908b2116c23184651386102420588bd0d5629945ed816911522edc8288e1a917b076432b89e313b6009c67988bd0e56175c78e4119823240a20acc8051b6104664fa89e5144a40cc00b8015002604644e29019207608643da83b106a20fa425389e3004e3f2c1b9836f085e3ff45ed8cb5123a25c44a089931ffe056406b8155179e226c7f9876b101e138c27f8de71be20cda7ffc479072206c44674ffd90323a3c4bcc5b51169056610c815912f13b8605f815492f30ec47e5835106de10bc45a88191a3a287400b801500263ffa0acc9e9076208641a887b506de10bc20983731f96129c4f189db006600c400b8015004e004c81b88b31fe63a3c3a687510e9e28d42da89d911f62f6c05e83911f42116475e8bb70812102c50685d1059607bc33480a7037a050a08cc9f5076240cc1f489e5144a278c01b8033002e005401380132076409c34f9047140240d450686ab0d5a1a8c3298a35115218f450887b31f9637cc65a894102b23ff44f18a0d0d5a009c35580150026005c51a88a914223f2c036891d196a2f6c3518a01179e0464005800f125904661a889e313b6009c4bc80c31206138c274854d0aa617e408c904c92f3226c351835106e222cc3b384f912f203dc7708126979f0d444ed802711423f143a788fb01ee2f3a81ad027209e) (ReplayFast.packedGroup 6 0x38a63458683035605ec7144e8d8c3a199c39f4e758cb6191272bc81919b137fe20e842d08f625ec65a45f99cae1c8c39285f902fe25b26d9c49111b528b653e801b003200745164d838dae19f40e281129a3323ac1a4889899031c642594c698c3a23bc3a44c47805e00b43b74c0d80da273440e4bed8ec23f525f2cfdf0d2d2746538801b003a00644e84bd586a20eac1c74a5d865e25b2009c0131f9928960098e74943b004c74648278026209a50cc0131d6928560098ea4813b004c04e409b8026026a022c0130089027e009809e808f004c0234a11802636ca024c013009120c60098830941b004c6c14a0580263032500c01318d1250e009894293fb004c62349f180262f92040c013010120ae009882a93d3066c0c7840c93b7228445a8e051bfd22f62e585188f2319ac0a14119831a05b2053c80f181d01e60ca81f280ef0ec468940758bae3ed201bc2490f0d00ce1ea84811b2900c60098047008a0d441a98a2d1ace270a013c21306aa0dca00bc48d002b0f541d24013a052004c00a8017004e28d44528a210ca2297434f88b50026005c00a8a35004e194452e803313b222945108075144a403c508880f143a1fec03b86b5023200dc0188079014e28c47aa89d10cb227548218ff50c3a1f242b88fb10a66270c845859d207640ac3fc40a78026005c00a8a35004e194483e40778232283432b89e91dce042c1eb88bc80eb403c508880f108a2872019d00f1422005c00a8013100a4202013d00f1422046400b8015002600cc01389e907a60f644e989c500ea28643a68ff3100a40f203ac013002e00548078a11023200cc01389e907a6274c1ec89c504320f5c4fe8cbb13861e4450a807510ae422a03ac013002e00548078a11023200cc01389e907a6274c1ec89c504320f5c4fe8cbb13861e4450a807700ea276c42b8859014e05a42058a35114a115a4edc013002e00548078a11023200cc01389e907a6274c1ec89c504320f5c4fe907b0f6a32ec4e18791142a01d44f8840b02de041c1d3824105020cc44ed49f1823200cc01389e907a60f5c03b80752072115a013c0272051278e40d8429116d009e00b8015002628d4013900f1422005c00a8013114a3f2c51040278026005c00a8a35004e278c84049e590fa1d124f1c791142a27c45e149db90862872013d07b002e00540098033023228c48078a1107aa271410c8a3513ca0dcc06c80d7002e00540098a312102005c00a8013006604648078a1107aa27143da82190f2228544f189db004e27c43b487510e9e3ff45ea49f18026005c00a900f13e228424f2c017002a004c01981191462403c50883d5138a1ed410c8a350f22285444e876913ca27c64078805212628724f2c015002e004c84047918f2228124ddc42304360dda3c8cbed1402004c00b8015190226ec019811913e20f644e8879113fa346450681d907a2274c78e902319e61cac36e86e10c0a289450e8fbf13c9408e00b801500261a8c8404f1d9a32283400b80150026046401989f107a2274c1ec89d10f2242144fe4bed9902346432e8bec9903346400b80150026046401989f107a20f644e887911e3a27f400a8013002e274c50688a51442109c47f84590232320432e81110e0e192278ec79113fa00540098017023200cc4f883d113a6346450683d913a22294510842711fe11643bf8c81014604443838e918a82193a68cc017002a004c08c803313e20f444e9879113fa3c7400b80150026420a5f6c07500f2346452e49f18f2200cc08c8017002a004c4f88bed141a41c482e83e697db408c3898791006604641f3810b20a127e60858e670c9e19942a049f18f2227f45f689f91d22105482f89f09d23005c00a8013138a2fb44fc907b2052403c7488a10a0bf005c00a8013082e417a5f6c11917da116424b909ea0cf10ac80cc6a911712fb600980750efe40ec0b78017002a40645f689d2a033004c00b8015114e40625f6c3630f221dfc00a906717da09c280cc40b1442104c45c869f2032299281dc119002a028408890689fdf1bac4674791a076004c00b8015006604641e789d307aa27148078a110e963fcc3c88a251f82201450e89d9109204640098017002a00cc1e789d307aa27148078a1120f629544e184810efe09c47f7900982220e9a7f7c1190026005c00a8033079e274c1ea89c5201e28443a58ff3100a27643c88a251f82426450e4fe78dce232a3c8d00f1422005c00a8013207228844078805143a21144ec463f885e03641bb4033a0fe046431f8033144a12341d0839f1fce1e447f788db038a40227f7c241201e284401b8031002e005403c801311ca239c84389cf04e235f405285211fdd421e01b803100f21e4c42f8fef8c4615ca3c8d07f023200cc512848d002a18fc7f3839f0f2228743e4906c8f230464246839f201e21bc3c887d89fcf403c50880170026005483f8119006628942468d95139e18fc7f380250f321d2c6d4839e9fcf1f547f74033a01e284481d863f20fe005c00a8013006642543ea87cd1fcd00d67e080248067005c00a8013138a403c5089087004a1ec481d880f0c7e150c4f18033004e00d468e88b70826061c1bf89d31f963ff47f98e8f00da1d3c84bc99709fd421e00b80150026271481d863f20fe41ec8078a110232421c3e4902313a629544e1848120da)) (q (ReplayFast.packedGroup 6 0x15d42f085789a5b01bc00d8019003a273a691c06f0036006400e8a30876701bc1d94a158036285268dcabb114a2b22037c06f1a9d344e1e7848d073d33ee6a1839e99d311c46474ce1884e336e1d58d12996f092c5ea4cb3882601da656c7050d2932361b7837706ae036a556c0d706e52aa684e8876954b249c34a4a9d892e0e7a54ac10b07a60e8a546c7bd19bd2a265ed8074950b082411c4a81922201441424a7d871215c253ac10b120129c66d384da817303d461b409984ba0e7a04bc01f01e1025622d8ce080e71a4c205406f996e2aa45468073154a01bc5568097012a02644568eed1a4602e24f0c4b3096e0c1419a40b9954a401c45b8a810826109c54288e5195902a6337864480e72a340398a9d0e9632dc554880f0f321d9c05c8a95012e025404c88ad1dda29c478380b9152a32dc5548073153a1e647028fcb0e96203c3b380a913c201b44cb878509be13fa538c80f01722a543cc8cde933326642944a2980461472369c35107250de607c812a816f1d4485a40b58ffa21c2059c48d191101ce0378aad10aa32ca038c7ad19d101be03787ad154a1e6c54e8843196501be04c8097012a35647768379015227843698a71078a01bc53a821900e2226c44f8ff30ed60dbc1b982e90b6e138c06c8a8d00da23f4452899712ee2aa427f880f009a3dac6f3407180e22a7404c8097012a3564776806f14ea32dc5548073113a3fcc4078d51154901ce4f080a90132025c04a8d591dda02e454a86d314e20f1465b8aa91f9638140378a751ffa24747e2821914520dcc45080d7204d01c60388cb7155101c60388099012e02546ac8eed00de29d463682191e0616dc3a580b9152a28a405489e11c0a3f2c7e288a1196a0d5c47d84df0f0901c604c8097012a3564776806f14ea31b410c8f030b6e1b4c53883c50e9600dc05c88c91cda227c271836f06e60ba406c80d7151a410c4528805155101be6ac8379150a1d7405a83e91512323453e83d50efe232c03980b9152a02dc0598097012a01c403780990dba1b8454886970d2a05b400f810f047a192432782af0ac642da646cbc701692a2605a8a9d15122f1c53e4a8986f22a1405c8a95016a33ec6818099012e02546ac8eed06a61b4c53883c50eba28a405b80b3015201c44f083d5191a336c3e6820f047a2a241b9909103f23dec06b8bba99f702e42038a94816b02e454a8a81080e026404b80951ab23bb405c8a950da629c432b83c5196e2aa47e58e0504ee0de45428a290152278405a8d2d103201b447e8bdb135e258468d8a7d07aa120467d8d9508262a745f68e5f176e073c3738729119e1824782854b0a921dac3c4821304a5397e466830b1b2d346e1e28a290152346a696c0b9152a38141e28a290152278445b88b508261aac67d8bdb14fa346e1a88d2c816b026404b80951ab23bb405c8a95078a2aa47e58e0506f22a144648a29016e02d405489e110de203c68e88f1116e1aac2098bdb19f6135c53e8d1b1a5b412c8004d218bfa21c267dc0b7016a0f5424084d08da72a3432f8d21022a026404b80951ab23bb405c8a9506f22a1451480b5016602a44f0807319fa33ec53e83510da60f8453a821900ee0dcc06a81830c7a050c45284f701ea2aa43b78fa107223f2c45984791cbd348604c8097012a35647768379150a02d4059865100e62a3467e8cfb14fa0d4436983e114ea08641b980d50c7a229427b8aa90ede3c0c4078805153a34b455246d3816e02d40598149029603d43698d2107213f2620f8fc8a187008407650b985c60ba425b50838b7216cc3954baf85c20cd2550c6e7136f11ac4674379a1060de43cb87b50f361ecc53a8a9d175e2a221bcc8cb01722a5484188cd08c22a0422c8073094e025c04a80990dba1b8454886970d2a05ac2bd89b7073e0de420482b117f22a842cd90b886f301c40378379196e115a4dbc2411b2e2a7413589b70b3632ca860c6a3194d42fe4098cb4a17b1d2c3cf8d00a1770abc1568207047942e604a806f2172007c166816ca173025c03889b702d60b3a85bc4f30a8142d60fd8768a167197c3244a79830212ca369c0d506e203ac53c40b981721b4c55650b18cea1f9a853c42706a20dc2369ca8d0cb6429a05cc6d3151a02e405a865b18e61d02857c01f02d942b66f588f512d942ae21488b705c612da52ec32914b942a640b832f10e5429e05c80b500e61bec3a050a381aa03d40a150a187aa365284fc46911991c7602683c70e39271e03689c6a133080c4505095882e22da849c5d710e1422e2cd8694a10f014c0964bad8f8e2eb2842c331096d420e49c8a7ca0ff073c392507d85c612c283dc3a7052e0e82834c10f074d417e0b5840ea0bb206445a50518d4e22d2821c9e1015224745149043048a240a821ca290152278448e8cb51206258c1aa903d8576081281dc8050ed13d8e7b18608a07305ac34d4d23900a348a656c0b7016a32b268dc35106a6346c53e502b884e0dc26aac3c31aa940a63b5889d06e5408e049896104a5142e2858c2aa01f1204807818b1791403e455807b09020f3c1bf839f0812102c105818904720a242684ff58ffa1f9a7efcb031ac22ca27e6c3a320de0e827dac2cd0ff13ec621f844101013c7645a88b9102a108465a4ee78e0e059c34b4eb58b9a066c0404e798c5239e2752c18902d9) (ReplayFast.packedGroup 6 0x473632e90c4a39707642138bc513c1472613083a6a38f127424f801ca38b09841d251c3867a0a928e0cebb158546fe3ff8bc2a37b099460b51bb8ffe401a8dcc53d009146de088917aa013127c80451b5884e12ca8d3d1a3234d46ce8008794a363044424583a6a33714fc2458489233546be1ea8c24a35b120420551ab84ca0f543e591a9a08642828d3c1c70be20c848d2c019003a28228d1c5f1038e4686190801aa33f043c327519d89160ecc1e78489143a0e8a8cdc01b231d466642c88571439465e426884f143946564aa891c87df1c3c08883eea327166c167519187a236528c7c53d0a7e0064024518d90be006a8c5c3d1184946263ff8872a30f09b450c864ea30b02f407f518390a240028c0c44903e53ac661983fb0d3e3ac268fc3cd1a3d45fe179834ca2fb1a7c619517b90be218450e517999fe0522711ce230c9d447637b911ca2ef0c441a6517587ae0e2a8b9c7cb1a3145c642988511439111e2248447010145be34b869502c645b62c98080a2d7110c4ca5169a2d22adc1da8ab2a2d30f2c1dc8b04a2cf0994059516583ca127c08381c89f071eec43846cb8d96281278ecf7b119a3c2c23a8de51f0635b478e51638d5225b2797c45b1e5d4586164801aa2bf11841fc515d91261d0a8adc43b087202028acc445088602028abc481073d41f6174907ca0ab0b9482a5155908e212400c5153a2a22b743d48b80a2a31e6c3da8ade9d6b2e1c3da8ae480df01bc75a4c6b80de31aa009c06f002528960378a24904f01bc4134a1980de286200dc06f003500660378018803b01bc00e4e2380de388a418c06f1061342e0378d0a941b01bc5064a0580de2812632c06f18c928060378a00928701bc4a149fd80de27f24f8c06f13e1301e0378c0680af01bc02b405980de01625f7c06f17dd02060378080905701bc415514f85d240528a6c06f0812102c16281630101452e1b783730ed6060c2db891ca2931e6c10d8c0f05d20dba8a3c74b0f361d9a67cc3d919f1451603786c10d7a020281dc74d2075450e62f86fb0cb6043c08886450bde2874892831b082206340b7514187b2393a89fc3bd1df144f64718c7ea2772f745ed83551c9544e680083a6a26f2e6c2338b3ea26b1eac44e8392a2672c341258b769e5f0ed479751318e861d1c2e28620a20301bc37d8c7f093644027d8c06f1f6144be499894aa25b116c797512b8c8a193c332811293cb21ec4f24ef780de007477b504380de0e8c8218794a25317ac34e8c370d2a449e0c790daa24b126470342a3838e0a8a137c31f04dd448e03786c70d960202890c6bd0d350b3e3fc831b059d447e037801b003200744e147ab84961eaa2cbc0230b2e0b4288ec06f0b26020435d911b82ba1a5a60bc7cd182d44661138ddaa1b706f486d51178cb62bc288ac7ff15f544260e39108a2271164625511182c6103a2d3c5a71a862c02887c79b15f131060858c40a21b1be486250058faa4012885c3b915d144260df86968b4f236476485a69f03127c24e8eec8b4f2bfc7c08afd0b4e125c2468aeb15da42544078ee08b4f169c57450e98c0213f42a645a79f022bf457f83210b4e12442438eed15d6216c42f85eb06b22bec57c87530ffe14ac64f87e70cf21a7c874510783de1d1a2d3cf8115fe2e84576832115fa116453b89ef1e5e2bac24d8eed10b6217c57d8af917561ffc64f87530f0e42a445b88710fd21f9c0c385a7060e258c65a4f2f882e0d6461990951bca323c1fd83f90b7205ec3ff8cb520c208047974f8195fe116453b89ef06422114425885115f62be477684910936127c5768aeb15d2105c1ac8ba10a5630cc84a8f2107f60e442dc817b196a19ec7c04ee195ee1a0e4548af0835b1a2434181ad1dc144163ea8898a2070d1c26d510197de191287fc2411b2d43f66cf8afaa1f7043404d50f98386034a5f8c0a100f60d2c24284c317e143de080809a9d4b06f40688ea4a1eb3f0457e50f3838a071c1d050f184c23222877c25f055543b6086816701a543ae2f683b2a1d31a545794db98e9a36e2873caeb06b22ba2872c5bf0b3d438e592821915a1438634e8695031e05b286fc07b0db54376595880f1649436e068816ca1b301bc82188daa1af203c57b8ca11671435657e8ca1167d1e763ce879916a1287603780191439434e3a590d295331d2c54c50d38f0a1e7c3cc8ae2a1a324a45ac50cfa19a1a7434a818f0b8a1b6a866c5df0b76188a865c4530d3a1a540c785c90db507de130839e83eb07d40fb819100aa051a864c32110cd431e38690c58a66191285bc06f0036007400c8a20a16b15d42bb85c30a39410e0e18beea04f0154157500580aa0ab2800c31f14293fd60888648942b01bc50a4ecd80de1c3c711801b003228b40238045074d37fe49488b488330d8c20c4dbb884e37fa02dc36300b5354e13b8ecc90cb23246a9417586c605d2431c7e11b75029e3cc80a69053202441446d590c6029443246d18da201f436a4f3381623cca20cc8c9083137fe2178dfe80b709dc02d4ecd91923b327e8c7a91a01354e1b18d5282eb23240ba4e5d807e39722c4c5890a153cae0568f2a9ce3284c7384fb98e9a3fd2725c3bb1c9528f63cf8a3c9bcf1efc6f34e738f3e39ca03ac0b100e93ede0208fb69ed70f548024e6d89c23f426acc5e7216d35460688fb89a9f))))) (q (q (q (ReplayFast.packedGroup 6 0x20294cc1c70e060c8400e523ba52648ec45a5297963e2d944328af0a52b23345b25293995e4a4657e8c9f15f54a06051928091b31dd446c528f841a0272883c8e7220d4a3686e88b4a517070c0df80d301354a2620e841715d94a1e5928c3316714a16117844706fd4a0e91e88b524094a0605284a4a4ff193486d869c82b3007400d801902b1236646c8635097549e605181bf124e1a7246cc4bb08a62fec01088d90d3a071c19092298be200728d3c6dd08b248a25f9c8d90d392f9691e88b4954b48f445a8bf291b3063c0df816c89771dd446c84bb06422f9488484590be2007493c48d98e0a12ee46c84bb154a2f948458beb1396469c6a18a08a34f2f9455284bb17d6422c04e809f2212229485b879721160274884809f10aa34b43a584f7108a34a401248d988b2114c34a88d9119a469a25dc775097549e600c927e9d5f012461b4a59808a193239ec73d003112ee52c88a506422a9452c91091d5e22b431985a7097649e42f880188977129425086950b320ecc88f8a1d234a0e8c1ea84bb02e949e636e8be5154a29648848eaf08b24a042829278a5033cdc34d816d00f60b3a757c32117ca2a9452c910908b22f3488f801d003242dc45685a70062107446c8eae954b1dd4552527f9896282293cc8cf141146865f591a10d2917a600c85e9207149565ca8b17171e35845724fdf964e3f7c56844bda4aa2cb225dc4bd097549b62de84f10a2d49ae86d8698a4b32cb45ce925595ca354c57f51bb919a2cbc5cb8b9b23762c02000c00113cd48ee59487ff165548ce5cb87ff173533de1a98cf6a44f08845974aa5a4662a945f291e702d6468434a88a52212116427b92550f2e12645e5801d24b1468649384f1013d2a9691988a5246644245f2845924ca49b493591a1094a2a9427b923aa34346849135263a1c62baa913d26324f21a5449385df244d49c632d9270a4c71224884926324e215a43eb526389ee498c34a8f370f9a49ce4568220a4d74424932927324d6129293ec3b106e149d658c83b1160149ce93a926d24ca442422c848924e61b7437988cf234949ce919926d24ea23bc7469272a4eb4994919845909ee495493a527b8e0649de00e8019142149d627b8797243e49d46b79276a4f315a49395277915a169c34a922f0faa3cda93ac7c924e73cdc34a52718c921914937ca1d021e14e4024526da2124994250926b954a468636e91a0954b029455252698826493a933c8051f3d4996382925ea4c72ca45928ccf1655497e34a92578bd6249a919ca5908a61a5492b923317ca497c381801ca4c308ec17e521997122e5c3a69218a4bf114c28d85690d3605ac508525d8032009292dc9d91396333c0125259a16e05664ec81591395495e52c845308b2126434a86dd1753233c5b24ba197422ea291dc6dd2475495636e922894b3114c919832124aa187c52c525588a61a6a52cc01d0032296428e5253831a436a916c0cf245949460688d51245a052a5f9cb87172a2fcc5cc524f98f222da926cb2d15fe2d04528ca5115c9159e2b385c30a3d492e2ae84ef0a35492659c842715ed491e11482fca343116427b922897cb2f9488491a0a48b0cc459c523d98f248f45c35243916e2c9420e8af6a4830b1c106523f8932126c00d523d972a1ff45cc523b919e48e65c48b97199e2e6a91bcae716020f0c5738b9117d22c6291acd6f0ed623345c45233838e06fc34c4be597ca15a42ae92318e061912917c175165a2b445929221165148b60c5816c97cb1dd45f2511384422cb25f2c0a32226008c00f851900fa05b45f2522b844a0832914c7972429326e1a98c9aa44f1cfc2608740a3832ddc5938b3b23822be2912cb5f0ea62d72911c7531fa144ce8998adaa43b15a42ae8644a42b233c90f51138eea444a908c76b10c62bec10c8ae0a227484445292150bd23ed43cb84f7243a444c90f52158046485434a5221900a3fca90fcdbd173948760118709179648562c585e7242948463ba9210a43348645805217a42e2e7290dcadf1a0e2e0290ccae71a0e2e2290bcae7171237147f98b009adf35bc5c187531701485628c85690c89484e5c98ae3170a3e7c57e521188a6187a907cb99172a01c45c3520d8e9a1daa905cf5315ad48261a88be8a40f2f0c599520597322e546678b86a40722943ba851ca403111404051ff87520ec41d18a2c9f7b16c477e4e8b9f7a228423b8e8a806b00d44e551fd838606f420851fb80fa01fc22a51f991de441a8fbc79b1b2d47d6236846f176d08ce11983db06fd47ce3a987a10f09469600d91a49f3723bc7cd51f18b8617243a451ef901e1da28f6c33d23d7122426c51e986921f2c15651e797ca249c34d51e5908e212450e51e38a0615cc8f0c5bb09e9477e11290ee8bbb18742ee51dd845e0dfa8edc6450c9214fc8ecc10914393cb60eb81d91e5911fe4c5847ea3af203c84a4153829e054a8eac8ad1611471e387870d1429467e3518ca09f03381447a8e9e9b3b2b245cc8d9d16f93b3600c826d20d1394e729870d10c223647664e53a33e3e044258e52a33f007c8cf91c7093a127c8c751c7a33e1e4c8344f8191aa46dc6c591b90c9d394e42f8c1f11b6471c7138459092e127424f8f81223e463400c8d23138a394c01251d382d234b28e8c10b0cc6193463f849f17dd473e08583d70749) (q (ReplayFast.packedGroup 6 0x339a9b5cb3b237e2e329b4c2cd0821492e456924aa6af2c3c49c8b38a5bf232c50452ab9672201459e524ba556492c2b487750a35492e3ba855d114e4d5c81c84f70f2e28d47da924b25be1a529b3cddb00354d9600d82672481492e3ba924b255d4d8e04e809f01364bea9b0ce5f12d94d7e920825b00694906920801aa6bb232c8d2535b9f6a027c9accef510d54d5e3ba8452a6ab027404f809b00694d4e7e08b24a6a309b41cf534f90ca3cd29a6cacd1a022ba29a5d2d323ce249c051922ca6933bd430f886aa4d749ac32453479676116c588455d8eea15729a2d2af0bde15029a1c8b925e34a249788aeaa68322e445a8d7b0ffe2cac6198b3ea67f2c7c599846125294cf66a28aeca6772d041e48ae4a673345c61d88cb00824cde18585db03662702099c39f02660e9a99ac181096d0e9650a8a1d07494cce593900715f14cc66da8b14a65f2c6c5e18aeaa6230004988532d9656219457e532b9652219457d532981a2011288ad11515f93ae675c8b2ea64f2c9c2308b3aa64b119c58d53238dee1a5c0da888111061d1296dd2db11990a8684d82a109ad4c8620e8f348c3f166430f531f857e4c7619d82fca63745849475319a2c2083298bc045008e005298acb01077e2d0a989c2f508a94c467638efca4a71bc434b92530c994bce05192f2a61f4bcc986c5990de61a52947d001251e21aa384c6970d361c24493530b87f24c260d58156a60f0164982c3e305494c0e43b82e310e14c061fe83fb06120ae297fc15d01014bde2a08c36a5e3109c58d4919831a2462237c29309a111b61fd83fd08b611b423782b513f6290c5dd52e19c622a4a896ca8b14062d845848b33225a2c7a966c4d309ae0f844eb5299a32a0872922cb3f08b62c528f2d2cd161132b69228adc8abb32b42ae88a523c903360668044a3cb4a6422991e50d294b3622d8b32995b157494c92cd0dba32b427b870525c13bd618d87f89b870ec41e28ab29b732c945e38b0e8abb32b46dc855d1b864bdc97886dd09ee1e5c77a4035803200d277ac8cb1a532e2477a8d28806b42dc696801b006a469297ec2bf25fa02728f2cbfb0a3a114c03e807f23c94bf612d820ca4fb2c5493e8afca5f7006497cd0b71a5a006c4e58025101e451a97bccad1b7215746e1921d0fad4bd6111820ca5e7028443552f1995a36e42ae8dc3258b48d43eb52658586083290fcb2b195e2bf2890c16701353b365c391f7171d370e3e688571b863cdc28c92b9224201f442c81c124f515766dc8cad0fbe1f642b4855d1b86191433e87072331370e42b8bfb0a3a114c03f87f9148a45841674db9995a100496a92f109ee499497a92d50f2e4b1445691e71b721f349794db9838213dc3cb85190fae487c03e8dc30dba1e5c3818ecd1b714b1696a851d0a36114c925807d0ad24b1297ad2d509ee1e5c95c86950f9a114c45692f2a4cb4b5493252f39ade490e91e92050ece490a978ccad0fbe15742b484f70f2e4abc92f92df8dba4b7a962d2c50d354bbe91e88b724094bb63788644a5d72c3c7e08b14a5d33f0459f52e7a51222da972d00715e94b8e36e92e1919648e296fc8cb243d4b3e3ea92cea5bb2c6c96dc46716054b660f38c68a5af10741fe4cad995a4b5631a8bfaa5770b0c3fc4cada57632b495a87d500fa01fc2de92b923cb1a6c6e190bd803e0b3a656ccad2576100487387c9217a291422988ad243a1b7437b92d4a17b21248aa88472002479400d8ef71a5a272c1d390bd14594b5611088cb165d4b4e34a92d30d35439e42187da9aef35dc87352d188e22c2295dd2bb25324b442b488a50a3a114c34d807d0aba4b12969c1c124594b4695d92cf914a146a966c6952597229422952c984da0e9a95dd2bb195a4b1e3cb86dd119613dc90f52c5a1b6192a90acb1d0ca62c8a6dcd2151b724b0e5968471162d36e696084711b713d7e7af8b2c9b7336e459252c1a5822c3a6dccdb916514b065898e151b3d4afe32d8c94a57b2c942308b38a577487495ccf370a32172434a52b7965a11845a052ad84322bfa94cc6bf17f549ee00c816c995b32b491ac5690aba4aba656cf370a321724656520d84324832914c45b1671469e94388b9194e35ea200c7750801236618c831305f912ee59e87ff167d100646c92ad245212ec34f84f70802469c35f9282a45313c43fc8321080a1a740e39228a34f12ec2e4851f0ad24ab427792990c89221658783b115ed100625d8635255a13c446c84bb080227c444290cb858a1fe2442c40111b212ec4f884430b92147c3ea87c90ad24ab427784f1004613dc93c90cb0906007445385f104761a742028884a197110c95b879724f6116418c8313246a0bf2200c4bb0b92147c3e488d9255a13c495b845909ee1e5c8d390cb0d3a1aec202840101022f5c4429235841e48d2442c88505f9469e46c92ad256e13dc0e391a70642211c00e52b78932126c428801ca55b12ec31a92ac9a532e245cd8d2917394ad63e887d50a3149e60e39278a46f2c645808351246d4ace3fc8599119a469293dd27b0946070c0e3864ca4f712543228703003649ea958cbef255f1c1432252ad89764aae3ba8bfaa5530c8416287f90b3221aa953c1c314394a961f284daa547327c59f52a18be221aa94fccaf15e14a766198b3297d30edc5f44bf38042166c5f9529b8d76) (ReplayFast.packedGroup 6 0x211c6a18da29d2335643274da39092409465bc01d143a3a4209cc139107722a45b244f1890613c23bac42d1e8504e66398138880b2b941e68ac8827322a409c42119ada25bc19b4139915604e45b2420584220d5412282048583473c33741398eea0b043e787d100e61e5c41d86951ab204e4322864f021619ba09cc79705821f3c3e880730eea20ec34b86951ab22fac322864f0cde04e43bb813b080a426c8ad84030b1e01141068241196d10160b48483080a09cc6d14a498b2a007241dc83b0902394433786450a422d7c68b8b5c936701fc86f483b8d3e479c92a88b9119a1164209840b031e1b6c03f85a508b21a7c45c84130812292420581690d2205ac45a82e91076313c92085d113662be45888b77085e37cc23b8e70936726cc5af483b916a22e417482d105fe027427a852110762be45888b77085e37cc7558e709077345c5af477585821f3c3e887970eea1a546ac864f0c8a19bc0858b65119a4db44d98e888eeb0b043e8879711561a7c41d8775173920ee9048d431076102c204818f0db601fc18d82d1189e4192904c69f24aa2334963936d13674b2c61d46ed8816103c18c82d085830b043cb90890af61c4c1f4867116ca2d7c5ae88cd26721d4c4658083154e1f9c3a98c3b1a2e1fbc40685db060e1bb44d9896a9bdb41f445b4da3841a28742ca8044996f368c5ae4c63971e2b945a08b17196e2bfa160cded11561adc35d80810f9e1f4463186451ab20b043bb92b898c71adc35d8081068e23bc8ad8c630e76198c24092a49ebb0edc9044ded96c622ac3e786b70d76020434f92351ab237b422c8f5c9bdb0b046f688b885831a740b582c1057a012429c8568a46b1adc35d80810fa201cc322864f0cc648d40e1832109462874087839d0eee4dc45df8044a46b0f9c34f8fdd02d61a446a8839f09ea01146588c4e9ebb23343bacb0119422d0a2b4c01d02d21a72039c0730b9248d43ba924b0a3e15a47ae8644a5c7373475c4c638d761cec39c8c6301014b7e5ac860516894b3e63f8739255d4b2e56b824b16114b1e57d8ca116794b164028b3894b3012452c423ba2b60b146e3823b25730d1c8ad82fc951b2b745a58a8d16e94ad68ad840ca4b72c8c6198b36a49748d436e87050ab948d631a8072a4531bcc37b801ca1fb43f46cf8e8f15c1230e204830f09a5146e8ad88c3010113c61a084d680e701cc278851b0d2911be1ea846f191148661a483d509a145768ae8740a4070edc58451e7968a194c5ac51a18b7222da81cd2291649146e382807309e21dd420084f70a364b8a80fcaf104322b5a5d3c881118d146e039851b0a1237622aec8cb16c9146e03984f10aba1dd445384010dba13dc3cb88a50a36147a2aec7050ab9271615e840891870af498e4693974e0ed41db8ad28c770bac204455d80e613c42008775258d146e3ea92188803291430f8ef5003901ce31d851b0aba10044e28775118601cc27b92030b7a456434985e920664d8a039c51b0eea230c200855d0c76271434984f70c3e01cc81c935911a6231c9b140738802157403989c49187230c200855d0c76407c4e246939f6a1a4c9b4501fa4061a4c80f48c3938a1b7431d855d0802371c46192b50b7a40e4522809d013e21149ae48c38a361dd44e2863b0aba492c20084f723ce40cc46145e9a4061a4c9b486dd08220b141658081032e4b7c8d085e8a43701cc9ac51e78dba01cc8f352038d36100c3fc51a1838a034a819c70b02d640cc2f449c58c76146c2ae840109ee1a5434b916f240616f42cc82c50eea271495a8409058a05a45f582f7251e05a442e92fa938b1dd4925863b0aba45bc162869702d21a542cc851b080213dc2048beb05ee4d9c461c9d31396273c46189c48e130124022864e8c7746843ba921b259e18ec36e87090eea492c27b87972433232c90c521b8eea1c2431d86dd0a3613dc3cb88cb17122e5c4318b9c8c77468428d855d0c761dd4925840109ee1e5c95c90e70faa0b0420482f7243609049b8521b9ade1e1c90d8af8a3431dd4384855d0c76100427b92e323412f2e12e839f053a0832384c63b0eea1574384816924b648d43ea8f371796214c00d52358eea146c91a87daa4b71dd428d92c4a34313dc97790e78d2a1a5c2de816301013a265898467167918ee2ae91a10dba3a2481c870525bd146e2ae84010a36215c42c877521ce18ec166801b02d21042873c7c90f96439a31dc51b10aa1dd42ae863b24061b7496f92cb2071480e34a85bd240518ee28d88550eea157431d87cd1e6e4ae481c86dd25bd18ee28d88550eea157442c924b09ee1e5c92d86dd25be05ac81c85e908a6071431d80d2a4b72fac9b7520d8de245ba8f3d03925bd146e3ba855d0a361f2495c8f37148a1e5c92587cb2072479c28c807f047e4dca8f3c4f72419146e3ba855d080213dc28d91e702d205ac92d93750f9a4ae445292050be2006c163926908114dd68f3816309ee1f7c287808125df0b04204841308864bba92dc4f724b5146e3ba855d249613dc28e851b08a601fc3e69039148a1a5411f925b26e71c0c134d24104d2006a9b8c2c1041948364e989cb138a48344ec52ada55a2b929b7c9d31396288401289c5101e3a3a7cfcb8715ca2bfc7cf8b94a26f44dc58a536d9676119c5884ce79b6a327c3ff818710e61fa43f582e10eb2))) (q (q (ReplayFast.packedGroup 6 0x1772487c90f198622945af5357887a231a661c90f19864d3e4528b5ca5df06d47bcc18903e1399630e86610e7d330e09c890f1ade1e5c3388e65094e22946618acd146e29dc68b80371ac2232c2ed88cd0366024c4c5847b04421c4c4e04cc39ef219c456b83c3119647dc68b8cc311993de654b8a5715ba2bdc4658d17006e35849774e65921e04e43ed8797114a30ec46688cb1a2e389c6b786711cca3de4578436186c200342c287e70fde20241834f7995ae330e414830b0bb63de402d8ff30432330a908c3070fdd399646684591a2e148461d824111961b749ab8645073e19941f3490f82721e5c48784a71cca299c5538b8f170e2e545728aff119647dc124824b25de345a732c90f094e04e46b787db0f2e3994908906517154b1e35a8e8ca443264427f5065919641943c252119ade488496383811ade150c338934f242240ec6118ca719aa2ffc2da82e5030e39b44c78997134201b40439030a69f2a5c52b8add15ee232c68b803725df23342ed81b300b60482732cb5f1ade3994910cadf15f248845c04e65a58e35bc732822116b640ec66a880524c6104c3f4848125dd399633086f11cc94b1e9638adf15f22e0499ec21920754b1e6b788cb0dba373456e8d01161d243e09c8d6f0f2e19c4466890f154e2e3c5c38b95256e2d0457288cb15fe30ec68b92ad07d211a44148ff30bb6330e7db876b100e25944c284df060e16145fc490f8f2e04e47138d6f0fb6243c6618b83167a2bec57092c72422109c10c869f09ee0ddc06a90449987243c3cb81390fb6330c68b92559196419629086dd0cba19126e6cca726ba2ffa487c79702722d7c6618c3b048219c448788cd08b24192661caf91676330c5c0490f919a35bc9ab88cb1b9a3a249b692552422397c81d88051876345c6538cd509be16d417281fb17fe1fa42ed890f056d4cc62978048a6572aec32c8b44a64346741d0531b8e2619ba949c3c907962aba92ccb1f1a8a2cca722cb9316f239144384d31a67a2baa3b8c7e715f5191e5958bc7162904e6451813889770f2459e4139827220ea20cc6f10cc2191a1fbc69d031e209a081c103008904e64558139083212ec3b887d324b21e5c2a187d307ee1dcc46586dd0eee34c47efd2930ac7193c2b1864887ef35dc712934f147e29fc5938ad116063f441258deb1ffe232c3aa878b0bb60fda3b8c4bb083204e43b98fdf0ee21ddc9bb87dd119a116483d9293821e0444022931b0b3217c48704d31a11634c49bb4fdf9fbe22a47924fdf82724df2673c33310ed12ee09c84190f2e3f7c3e9932119ce22a446588cd1a8a116483d847508e61b743cb86712282043c08890e11ab2191433787130976299c5538b8f172a2d4c4e091bb8a4a345a25dc45920f60444087929323761a7c34b90db0232062423784baa377401c45b8afd15f60fac9b74ce78ce227dc51f8a7f165a2c745958b290ffe232c43891bb0c0a18042fd81b319ce0c244e053218ce24cac7af9321178e4cc4589537b95de0ec4583537995e20ec4584532b947e29fc5968b1d16562ca458187ff10e2232c8dd86050bf611e423b89c09fbf1e5c3ee932d24b24cac7ef838126f221941108af90cc21bc4322852123e54de6995932d0ffe27dc53f8b2715a22bac3a98871119646ec0d98db5193e00dc2d88dba883320ec4558418874b026c518809d079e0e92988c1610d2d393649789af26f1106609c87cf0fa21e5c20c4e03883a0d4c1fc44199c062cb45728aff08322332701c6711c064dec54d8adf169a2be459383c304421c4c8388ac30cb232bc8038e4d0b724c429bdce030ce24df4110871320e24dec4548ad6a6f7233402d937b15dd4dfe1e183cd15614dee239847500b629dc51b8ab10cb201349bd88caa6fb22a458f537b9382112c29285549de709247794e03a6f6380c593537b919a2f1c567805b15d1380e6bb8e2515a22c0c1258e02a6f3154c2aa85af0c154d6e0e9896ca54b2b441db8b028ee71dcc0394fdf9fbe4a9457d8af915d2358456652a5919a2f1c02d8ace82731dc409c529ba2b646b290dd15b0d361fd420742f188720bc42044eaf96a62e6466f8b7c9857451434b49e9803a28747574139914604e22f4c4950926006a09cc07302724a9461589e926ee282494d85f10bd20c840e391a498573ed49bc85930b3208ac040886b02c60c849b449e998e627a22f4c5f126b2166c34685930bd2486a4f4c07302724a94615937725364d6c9bd85930b320b34115916f010221ac19089e8a53705ac98e8beb0d3a4aa419085930b32020494d8018a6f701cc9bb809f013a21aa9bbc59b09ea17bc9ac4c2ba6f24ddc61553799f6a0b341068599063e21aa9bbcd43263930ae9bb85991856027a9bbd3590b361c229bac8ab16014dce34b869502c6163c04053719a2e2e529b7c7ff193e1fac9aec69f267315ec34a531d82d62fac7ee840b0d3a4514904819b25f716fc36d52ef85621022009c1691fba004a952c1390da948de21c8c4f26e1004e009840a9b4714bc27a456b8e8a15ac3a141398fa204e442388491b46469438388ab108e21248d2902508b2125491b4da398e6368a94dc1c30332034a6d1cda30271492e904916ea46b0c846f752098d6e4a6a6d1c7cf1b45437e33191f8a137211c4248cb702d21a746ac86451e87193c084866e9b47) (ReplayFast.packedGroup 6 0x274c11d873d0dba419436e908b068a01ec95988ef2706211c44188490e8a079c00d538381364232959c451146a43e611182c305f91cf636e92b3045e0d1403d807f07b623bc22390f9205a4c7c1bf873d01dd4ace36e908b0f2e419451a82c325ea09044668d97264d419634b8a2b82ce45524e1c9d304761a7c51589c316c53bd6027855693871a7c1a286dd268622e447784131386166c5f988471dea135c0f3801c93871a7c9a192b303ce41944e192b9908e48a2959c3450d3e4d0c4778ca9117141960f39154a05b0f840f784da938740b44e14fb594b204143244a2b8476274c5b1822f068a32c451582fd057e211c832801c945708bc1a2807b0dba32c417e82c3057e28ac7da869d0b320064832d0f920c94a765938c33167543e647781e712bd419694e8b1e9f6b059c423927a9457270c04d809f0086011c61982a507b6348a4e9c6dd13a620949dd8b630ff64e524e9c6dd027208ec90d89d3170e3ed49dd8ba715ee28ac34f8beb0d2e1a5487c89ca9f6b04e44e98b5a9463164c7da4a2b80fe0b1465088b91672104c95c905f0446272a4e9c6dd243608ec3ea879720ca28c49dd82c5174e274c5c78af914561a7c5f586970d2a273c87cc1690b3248a2515c07f194222e459d84132572417c11189ce93a71b749dd82c5271e1b749dd8ba7068a0b1416a921b13a605ac98e905f0d3a10e417b85990642455487c849501c609d498349d39456274c01c898d136a288437286e712f245be702936094631b7490d87970ce21c4c35a8257261a2fac8b7816905aa2e9c91489cf007226344e989b514424acc84d8a30a5671ad49869229013a0d141628073204a23bc21c92b9053a134c22c92b2a1371d2c5e183bf1942206477e938314f1419636e823b0faa419484d53b7919a492e22c8410a1f34c7487c8018a437166c42388490ad141965ae86dd0476419492586dd058a2f5c147921b17d628d49c7c223041a4e1e12091f6a453212400d521b8d3e2d8c5998ca115e141965d3924aa04b186c9c74ba7887e0d145d34ef78e7219125d3c2c5045e0bf21b0c16b263a0db420887070596006211dc1390fb60d8477b93ab204a08ec3fd8821104a28145c39145115a2bdc5e190071672486c592423ba04a04e43ed83611dee4eac11d86bf2452229c5d393868477232c09c9025276e0d8477b906504422c943ed93ab0dba4ee4466845904764eee8a2916ea77304e48128add276e2bdc1e18ef720ca2dd45c38a57152e283c59c88cd1786328423487190d5642e49cc53b7915a3bda923c2c3248d4ed62cd8da2a437058c90d5025a04a232a9d9d07515d54ec632b8a6ea75f38144b653ad830a0dda832c1390fb61bc49c5502582721f6c1b08ef720ca1b749c5902524e62c9a812c6dd108e21244668d2d08b240929d5c8230b26186428786bd0b9d0e1e9c0838711414ea64bc89e31cbe4e629d3c0ad015e12d2832c7970e9604e43ed90651ded4e2e35a88811d192e9e8ac8821174d4e1e1108b24a4534e1c37b86f310924554914801b139548062ea8784a3a745348b59200a0bb3d1471e4defa2b637ba77bc8cb02720d843ed86dd271a41749c38ef723a64e2c59351d3a7120b142218847246a474c2074ef78dba4e1c9d38ef727162b4277bd389058a110c82f8847246a103c0b48ef6a74f1e5c9c9874b0f121b749c388b10fc221bc5458b590dca1b9c5db89b1114e0884578901f163e3fcc78193890b6e0b5440f53a588b2118458f916b27114e8e4538af0a743076432b90830e5616bc8a3505da0ba2d729cdc8cd060a0c2c1404d279a4e1d1282ed05d15ad3fee4d58ffaa0bb41749c681390fb64e6c1db83cd273f1b745848f3b15754e76304872aa73721bc9cd8b63151639cc4bc879727261d2c3c48c230dba150c5ac86e50dce2edc6b68bdb122225bc4d586ad066e182445c817f0e56194432b805115760a1473392caa7372d8c5458e7312f21e5c9c9874b0f12308c5ac93998dca1b9c5db8bdb272f1ab421588b8a72b22d434f916ea0bb41749c653938492365a9c8c5b90ecd41763cb905ca71f208c2c986b70b9d417672f87130ce241744664a79885629e445c505d95161d2c3c4905c92f320644bc91468f13010401f8788a71b04e45ad538b914e08829c4c9f122dd4e1e41086b911d21874463856b0e7e064c33686970d2a06d42c989fd03e14e162c985cea70711a482ec1b30f0a176c4e04d058d564172542d0790e51243e3cb84f71a0a01ca431c2ed15090d861b0890f115a2d7a1b0c90f02720d844658b810f2e19c443188a7171d218e5098a9b2076218c6538cd505ca16d40c3806d13522ffc9aec5d920610d8648781390fb61e5c9ae83611196229c9c15099a3ee345c46689390bb611a40d980931a7a25841fa8253270242629c1ca7313d62b949b6d03b10c6329c66a8d171cbe233417285b5030e3f0a1b0c8a711961b741b08dcd154d0d861b18d6f0a8619c41b04e939d42139c2948585130a266a1b0cc231876345c46681b30bb609141258249007e3edc69e8e9312ca0fd46a2938106c22282749c1b30bb6092c124803f012634f44c583f508f64e049b688a086c30d8403582b71d254e062ed84e90a514dbe1e7839ea6db0d7c1f88e5d09ce2fe21b0c98512ca0d829aec1391ade1f6c3cb906516b5330e47785dd83de)) (q (ReplayFast.packedGroup 6 0x5344418b7f1e8a32d448e8bdb12c624d44b888ad16024c547d1835306e2472c775930091074e2c441895ea57b03b45b252b3827203b4649911b027203b45ce8dc516862f0c5809193915a2d928b0c2b70fd1446e5f5908b14120b346e3840f037e4ae2649cb9d16861a7c88d8c3319262cba88dcfcf1739324e88d921b22c24ae48ae8a090b32324a8b0c16922c230ac8b6c2c5081d45860b4840b081e070c1668a0901a61a740cc92faa2bb4ae48d28a090596417a88dd209058a211c42491a502d2103a7e7cdc511693a9e0e38ea6979f44440b183198632102a3fac01d1f9d0b068ad848309ad08ee1ed822f054903b66398bcf01da08ec3ea81390f2e0b043fa911b114a2e0c5c08a57152e19c461d8d17119623346dc8241061614842ed845903664af432291cf2636270288dc79707d22e0c5a58b81152e35bc3388c3b1a2e232c466830b0bb6148c7db8965130a1a54662857b060e0b743f347f581da4d3c46580ed027208ec5e78d6f114a1f5413b87970ce21fd2160cd6f04ee19c44f886b90d7e0b548ae911b17022e0c6dc88cd18761e1422c92bd048214841608644a23709dc338911aa2bb35bc1f4911b152e2e045a58b8316ea233461d878511961b9418585231f6e45564b28985060e331288dcb5d0fea232a85ec8a715f51fd63c48b4516be2a2c3fa509ba2b2231a5e7c8cb01da2f3c11d502587aa02645369316979f229436e8bcf21361a542c99024a1371b745e786c3204b233422c8b1f274a2f1c599902516114176497899f270140964fe83d517692f8e3b585b7103d2f3e410921b2712110c1a282c521f2417c51a4ba7830227824e9c81b0ed20b9445b49cf8d6a1bc44e1c65b2112356432248939f924172447c34907b623bc22384d281db03b44654297904a2e9a076c13904761f5413b87970ce20a5c6b780ed152e295c5c08b4b17062e1c61d8d17119a0c2c2ed8fb70a4606cc69e8965130a309c662820104a611c4183880d05b622da076c297027235bc11d87d504ee1e5c33880ed14ce2a9c5c78b9516a61fd661d8d17119a0c2c2ed8fb70a4606cc69e8965130a309c662820104a611c4183880905b21da2076c7f5052e04e411d8d6f121e1e5c33880ed115a223c4029333100a311c66a936d119a1fa41f58a7e911f1e5c54f8a5f142e2e2c5948afb1f92223c1a48b3d2752426a447c797153e297c50b8b8b16522bec4bc8e5f111e32bc34f8353083a25e450b8a5f153e1e5c38989cf21363bf44498b3d1d8e05ec1d483c507f62b1422c8ff681db1b7433889c3153e297c50b8b8b12f2397c076914518561a540b180810b7622b457d8fcb111e273e50b8a5f153e1b74389909b167a23bc32d873e81db270c45680ec93871b746e640ed85aa2a7c52f8a1717162bec4bc8e5f01da223e44786e50dce4eba076cafb142e297c54f834500f60b5436e86710e261ad484d8beb167a10e4477902d01da2f3a3fac13916b60a5c3cb87f4911f2ddc5bc8a0b15264db23facb6316ba2d7c5458a0326d90a8604f859e852f04e44e982970ff60a845c38b2516b622b439ed00715ed0a8614b8a05104a223c44687fb13a61b7411d87970e7a45146158695211606340ae8161031216643fa874505422e3c51090b7181e096c5f142a1915a1e5c45b88b51386401c94485a70541270e5918aeb0dca1b9c3558fcb13851cf60b986dd0e7a311c5b18b1f116e22d420f8b590dca1b9c3558b5d14962a2c9b0473da4121d140c48696852f274c36e81390e7a26d414b9025228a273c615502582720a5c5ad4ca38cc645724e7c6950b2602040ae81612572272a14bc73d13a61b7411d87d512be0a5c5b1495f936a451461586950b261664040815d02c24ae404e8cb6852f274c39e89b50dba1e5c14b895f139e1a7c58f90bd146a4ae40cf8b590dca3d143558b5d14962a2c5018af11cbe35b47e58cb4939f22e445a82e922a9257e4da80730dba4094904808126221b744e78a34852f1cf44e986dd0476257c14b8ca3217b1a5c34a816122d9328e3cb89b50dba2d6451a8b5d14962a2c50192b927521a5c34a8b33037e06d42c984471945273e88d92b8852f08ec3ea89d30e7a257c4da86dd052e42f42c98d590d2202040cc80d3020a02a24dac02323250a5e4e9869f11721e5c11d87d50e7a257c45a8b1f0842206417484130dba2d6437286e7136a08944238541139e063c0cc837f0d3a0a5c5e5c7f70419273e42380810b261fe48b0869d21b6315a4dac9cf007226d44c6936092bf2c7c36e8073204a02049049089261a1a5c88e818d0312257c6a288491a45257e477895e8e7b274c3f086dd027221bc16a873d141e2a5c5c38b2517962dd47a2938d115a2bdc65790070d5630325e5c88316b51cf603989d30dba08ec3ea87970e7a2e3c3a58a2b179628847af810f0c9e211c2a04bcb8586233422c8bcb258528ae2cd838909e91cf636e89d30e7a08ec9598697115a28ac0b6c69721160d1403d816d270606fc0da8223058643e4440845109b20a5c10652b38dba274c39e888305aa1e5c34f88ad22ab22e445a881922aa1b9437389c3195e108457c8a7713de28dc9b049c393ee270a8aacb23195e2bd24e1caeb147e29fc8b78b26910701ec35a8257264645540b6473d80f6274c36e823b0faa1cf44d986970d2a436c748473d9386) (ReplayFast.packedGroup 6 0x2e745c8874b006a2dfc3eb91931602203c5118aab0a8634a4053821b06cd0e961668da904190d9e45b836513b500d609c801517122e445ce80ed1736029c3cb8d290e26203c5118aab0ce200d4580821b116e22d421785b51df900d68c98015806a04e400a8b75083203b43eb87d906ce2bdc5c38b8514ae2a5c50784a704ee1e5c47a8e051196101c46686dd0dce11644418deb213a2c3c8c483d5074a2e0c90e93b49107024c70e897719cd0d9e09c8015115a2d6a00ac0ed006a106409c87d70fb22a2400a40ef96fa195c56440158f2e03bc44188cb0a863ed43a58fc116fa2b2457f86e50dce0f1432b91f714722a9c5338277119a0c2c00a8d3d122a0fd40298529270204a426f88a106ce1daa544c13901da1f643eb803501de220c46586650a861b747338a8914ce2a9c5c78b7d15fe2c5c3a586e50dce0d448fb82511a7a0fd451c938111412a267e08b7715f22c4437286e71a3a1aac3568fcb1bd639c2441cb7b15fa2e345cc87971196298c50d8aa30dca1b9c4bc8fcb22dd03be46585430f2e03bc4418fb51f82273e4568b6291072a8c50d8a6317322e345bd8ac70e961b94373865712f2274c72f8d6d135632d430486ad1ff103be02a88ad01de2d721c6cfc116f503be3a586650dba03bc4878a39219e33ba077cb8d115a220a01ac035027203b43ec87d70832232c33086f1170a295c54b87130f2e19c4077838d119a11640d989cf161e37ac4e0909316b61fec35a825700e63c6431e49cf8c8a14bc1ea83a594da02649aa438d95ee198452b8a970e2619c41f081ef00aa41c40a58149161e221406a810906a20dc420988cd1bd63ffc22c89c109a2174419e8a1c81df22b41ed86610de2129c4668459071a03bc6dc864514da14cc2978099074903be1ed86f1086e273c205931d01de0dfa1c6c8cd036611641ed866114ae2a5c389867103de01548388149161e36e40848deb086e102c4e0838d0ba2287201ac0ed006a232c5c78b8d101e284c52d8a9b0f2e22d445b818710e621c446682e1213a16c4544438d867a07bc02a814b09a2120c9164035806a232a00ac459048203d41c68015162d062e12d91c2806b03b401a8b9902721f5c51c85211b81033e46688a10616080c8114035883203b409c87d70fb2324c46586dd0cce1ad47e08a1b15461d2c3cb936d1726243c986908b0c7a095c34a88ad0316033c78c859326aa0f840f780550102052411181bd0069324e076888298670b34106441981da04e43eb8797083230cc6498b851672232c5ba8b8714ae2a5c50790a9119a11a47a39398a0cb1aac45a4c938f2e324c5c688cb1f6b2ddc5c7880f116a1c5c4384c9399262e6492a8a3899271e5c7e08aa31436298c59f8b7b2752232a619c13916b603b44418b5c9457220c5ad44198de203b409c841914562e345c08b8f15f22f1459d4a2b883203b447981390fae28ac5c38b3915ee30cc6504a2b88321e5c09c80ed0fae324c4798a2a9e1315843224c938d3e324a752c3bf1561324e3a587130ce21e246498b99154e28e46b588cd266e232a649cfc121a9106607688f302721f5c20c8b8d17022e3c68e8c338d3e28ae330873f0ac2362220cc0ed11e604e43eb8a2b18662e1c59c8419164930ce51580ed11e604e43eb856b1f822cac59f841998661a7c20c456b9682351459644198cc215ac39f856108323a9434b4a2b81da23cc09c87d70fb219844e78645218a158429785630e7e1d1c0db86bb03e24d7c7da4035a1164bf401a40ef82c603ba4e7c22f044a48249b98beb26a9220e5b08fc116c505b621e8483259a102a076cc9302da1b7409c80ed17122e443a58a2315561e5c5ce88830faa2d544e78b7f0ca628ac5b29065165e361c4568b01083a0d4c7e58cd511423c244a08963160219c43818707234a0bfc8ae83a924ea0f142448e4f159545761a9841d18220dc41098f9501864c049848e02a0cb2e445b288ad16020fa45aa8b89173a1d2c5bf86530dba288c55587030e0e469417f88491b8a2e5c7e587691e12084c4b19160a043030c06d4a2b81da04e45c4816d173a2d0c8c98b01084e33545cb87030e0e21248d249cf8de205b2441c0ed02da220c59786f123260882441c1390fb603b4573816d17122e443a5879711064af44568b01242e3fcc9d587fb22b601cc51587030e0e4572441c1390fb6150c0768ae7173a05b436e8b8917221d2c5118aab10de1e5c5a183c9121e39cc3788b7f16ca220c56588ad0cd62c04213821906ee03544afcca10d3e18f2441c65719e6076435586ad0e522f6c4d692010c1105b60768e9b02d9208e47588c709b607a44a1416d827203b45ce8823165e4af444187d520422c048038caf0ff6371434f895f20ca05b2441c0ed11064af44119273165d220e95e888311de4b1c4e7511b8cc21d1a7e7cb89172231b45734eeb8a420fb2411c0ed110604e4775882317122e746e68b9690472fac88d908b22b628244118a309dd703b45ce888302721a7c5b291451f9e10e441282c524363baa810c8ad25793bae775840e9107220c649c0ed1d35220e07681391712220c64992bd115a1142649cb9d082633545cb921b192634945ce4eeb8d2205ac95d8a0899272fac50490212571220e0768b9d168604e45c48a231556324c9598b2f082e425466a87fb1b8a206440d92bd0d2e)))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc0398ce3223a059c456809b08a20a4e111820d052643e2161cce7121e1f5c3ec8015058623e26c7c48f092242da492c34309a10b0e32e8563243a4abc9da856510ba287408681bd14b21a5c34e8c2b0586088c34f87f106860bf420984c7124a090445c8ecc9a4322dc3f38d7a99df01546774ce7921e1f5c00a85332251276e01788b7200e10b453f89db1645338e35a82570cce48b431e49e9803227a266bc49b263a026a0c4c1b5031249ea649c5bf0d39308e4298a1c921f243c00a4999803600744e5490f8e0a26644874a89901228f24ccc56310a241dc42992a6922f49ec00e8ce2921f1c14428907710a621ac65b48f7a1b21922441cb39212a2c92435c705038606fc1b0869c8adb2d8c237cb1f16b62d7c4028401a12a2cca1b0c5631d210d3e0f68744853f0f8426c429da5ce4cba146c41d1f4507ae2cd84008273041402240cf9b2e0c0c4394015819e3a6c00a40cf827200540678f6e81db269c4bb40cf819e4d3c00a40cf8f2e04e407687d90fae150c00a8a8903d6033c14f87fb04ee0a341b08f59053a0d3c4878069158a451c51c83c503aa036432b84df025a13fc0298917132d0d3e1a78069228e21c451c85d50c0e137c4cc89aa851b1e5c09c80ed0fae150c00a8a89019e1fec41581731d920a3414ec34f1846303c8a38f7d10e23c1c51c821b0bfa0a721a7cc23181e451c7be88711472086c2d785d51ecd0a7e3fd86bf13e21ae416a882d1ade21ac13b8af116c20d3c5ac8abb14962a2c5018b5f051e0f1458f8ccf1a42233478d8f07197e2f6a067c01501da0a7c0678f59114a243c5af44198de236221b0cafd121e2bea067c0ed053e04e46b78a89002a1f5c2a187d90f2e1afc35c8b5d04ee0d845b080cf16b2292c5458b5f163e1ff41a98ccf0a5623344388d2109c63c6c2d79220819f29dc51b8a39019e35aa1b0c277051e0d3e20c8f7d0f122ccc1b08b5e85df195c5ac429f802a0a7c9a740cf819e232a14fc29f03d6005409c80ed0fae1f64177834f0b264d221a7c073069e4bcc4fe8c730c3e1a5c2b189d71aa22874190846e869f23b44418661118e45647b442ef827203b43eb8015053e07ac17788f7118e4d242c992f322b231cc34b856301a20462177c6f10cc24c3c34b8f791e121d0214fc01513e21afc09c80ed0fae1f643cb82ef06860a7c2b68b61051e232c6b58241069e083c15283d50d1b3c9458f434f9472176c3a58543181e1dac408833989be14a4910899a819f176c57a8aeb0dce3dec5e3905d019d0a7e076829f0e061a349ac429f802a1b0c17789fd027203b43ec89f1068643e43eb8073276a1ae436286bf14b22d8419c834f0aca0a7c326927f263e04342cc8a1c94fb2bd432b8ab094632bac1e28ab486730b1482f42ef802a1afc0f58a89027203b43eb8da916c20bbc2b68d6b048231cc07680151b8204e43eb8073276a27c43ec8fdf06724c12177cc7301da04e43eb82ef0aca1912177c13901da1f643eb8073276a005435f86b916c24e1c36289f10d8628c417792f5069d28c603993b50d721b144f886c3067243e41a7490f9f72232c2bd8cd690d71afc5ae41eb827203b43ec87d7002a07ac08a88a5051e2c7c4658bc7273d0d3e51c886b0a42433431185e30d3a49fc0b5809e83d703b40f586d4857f178c86241eb802a07ac46280ed057e0d3c09c87d70fb200544529349219a243c5ae492585ee0bd4152490f80aa199443542bf83d60054462813901da1f5c336828d03d60d3c00a8073110645644528b5d14721484929428d802a03b47ac41eb869e2a2400a80ed03d623dc46388a50ff620ac0b9828d16c20afc59d8af9264e2c9c53e83bf082a3fc215fc13901da1f5c2a187970e961da401691471efa21cc4388a3905be16bc2ea829d89be266465a428d82c6249488841eb869e2a2400a813901da1f5c3ec8a31051a0a740f582bf0ff63b5c4878a7d96762be49938b27077e10541a9837101aa3ab40ce490f827203b43eb866d0fb201543cb88710be621ae3cb874b121e29f215fc29d03d619b402a807326ee4c3498782bf10d60f645e7cd8f25b62c6a435c1490296287406f80cd05924a3a15fc07d179e453450e8bb309450a76415930d2692164c040930f06720bf415882c5057e3bb488f8fb51a450a3609c80ed0fb200541a7828d053a229430f886b246a339a518cb8d167e2bf45188c931dae2cac230841506a6232c1fd86dd029a095c5b04ed780f64832649cb3f10564d246a2859316560204162833905f928c657e8797041e277414d8cbb181e2cac3fd905f17ae009488890f9146202021a7c015027203b43eb87d90d7e27c46d4834f08860bd464980551dae0a92811cb3b077e2be276bcb611dae2cec6a28b26869f36a4076801513e220b435f81390fae1f6402a8dc1067243e417e834f054a324e1ec8c92869f03b400a8dc113e220b4039937702721f5c18b827525423f7a19cc82d069e0ce43fc85eb10d53ed620a835322bd37064f8882d0d864aa48e94da981da00544f8882d0d7e2a2409c87d913ba0a3414e82f70ff217ac348886b081e339e190839f1927363c58f4a89914e0052504d3391f71220e30b938488332a8c5318b8d167e0d845c9436d8c4615c21b0d099119500d69da8a0902d60d841b684850906469200ac0150f2e04e40768b891736) (ReplayFast.packedGroup 6 0x285c52f8a9f12d94ba65078a57152e25b219fc33f04c20ab21a5cb3d194e2ce218cc319081d0c5644c831506954b9e4028afaa5c7044450e52db916e4af65af880516b54ae63228649257214cc95e52d78c8a19246ac92b2a5a315dc2ba85c30c454b0e1c88e4126494af66a890e58d3a439434b41f7892607da7f8cff115f9331e1d58cc6a57708c43be52b98c8a192427992b39aa21a72957c6451ab21a52617c10b185d172e2e5851ea553136426992a1832607ca3d2c7a519d94a3e070810101a54a1e42e801b247e335a515ca2b16b920f603e807b10791bb67d8808102c61bb261ec7a3187949ce50a8a1d1ace28b292ecfdd05a11c2e38592558936236a74bc8151d2d494e1948872a4a3126c66bc16926d202843858cd70b3615a2921c5210add48d626d831309a948ae9758b16945728ac5b25221a5d22ce28e2c3d92389487e594885d223d2a9600c801d1549275600c801d0036275290ec3430462409a90dc66d03ca1d0a90bc511010148362eb8874852b19b430e82949893186462452099026086c6074367805a0d9a8ffc7fd1b2547be50e91ee9e5b02b47964d1f8f7e347a807c71302e91106220900e9e3f38c478f45f99c6217e28e5c3bd23953cce6238f329d3f3df474f446d86b211b27ecc0b11fb136666238d9882db0cf40b6436d80860db28f7ca1523fd47b64538ec880b7232402d491b988e246a067c799019d084605782109187120c46151d3837a4942796c0291e5944d61259134a3a31e6c72f4d5386c6354a126c7570499470e3cf9392a2df18dc9a551658ea600da874c7ad23dd1ebe3d790e8a287125c8a14bcb8e022f2a11dc343047540ce8198bea840b1d5c102515f86a64b5a8aec65b25d92fce5f9908aa29b1c048b2512987aa47b2893c6fb23a131063328c40943309b450c511d87d24b8a888c5a926b92e861b18ba08b2f02942cb50318b5240c2037c2fb00dd409e1f09026a21302b405784b6849b09343c350f9a0c21e1a86ac2511875433e05f9300a13335bc450508d803200748708da900fa16fc846438d96fa2dd45bb838d16fd17162e685c51131417675d8ac09fe32bdc3fe8afa9fc72bdc5668d9315d93f860108da90d393f7e1108aea9f6b25c41994f79a65a2e6a7b7c5cd10813da604d809f013a245a1b6c049013e0db26dccdb917113d9e00d925c9e87177c2dd86209e4b3c6c59749998032266278dd35316553c2610380469d9f3b3c3244ed7a5a22c7a767c6451ab23ab2766c8db0ac64322756c695224e1a72748c23105f9046647088da80e701cc45181189b832bec65d8b3c9b5317ac2cf4119921e04640398dc10d2a15ec4528b5f06c22d8246acb2500e22caa1c4cb3d076a2c4a1b0cfb916b50466039890f0232228c3ec411980e6228c48787d700e6005408c88e107110a4e76781a88233005442e885b121e1f5c03988a71b821a5c8458695029a164c3f887f7023223541b091090526230446d43619dda348c1b08cf6852705740b380810526026a46acda9223d046674890010032287408c83a711aa231a748d109037a41ea6e0c073002a243c3eb88bf0711304e25884b3060206846094d218b6a4e42435caf70e962be21b0cd2308b628b2139c52b167501ce03988a916c60054487836104e601cc45488ab10d6158c8648fbb2512132a435caeb10d6158c8648fba90d72cac59491bf16351f763ff89da8ee3028c3b8477791ce307a3b9c663022509ce0398773121e005443587dd10b61ddc42e82729797239c6d9486b802a2174039885b0fa60d8465b886b18fe2f2c6ac869d0d2a06f439c8c949797193c9678fe086c301cc45588a906c2243c5b1923b0d3e2d845ae8b5f0d2a1ffc69049b58b7e1a5a2b1c5ef22510d860398773002a216c42e83610fa61ddc139d3b50ac628740de810d0222011434e827317950fde4d983f686c3005442e885b00e622a44da8cb713661a5434b81bd06c126d600a8cb707ee15047a1934487ef166c84583f7136934862bd89da99cf14cc95749db8ea61f9a039c073121e1f5c00a838991b60c84435856317de44a450e407393b62e3c5c3874b002a01cc48787d7171e1e5c3308389255d276e00a807311ce243c67389db247a35bc69093410af61a7c8444ce7971a2e0459d91d7164d276e00a807311ce339c48787d710ba1e5c90e8661276a158c95789db022214841f98ce3941e2a5c5c28b2516723cbc5874a098372070c0a449dba23e348c4ed909485874a1c45a88b921ba203c20b8b3e80e701cc1618b6281db03b419942c3921e0b0c039923d116a1a7c5b08b5b14122d7a161c07316c6243c3eb8ce700e6005442e88f90fb22d74161908b19c636a634b81bd0ac5338e00c8aa5803628d24edc01900363f8c4e542c38d3e22e4209885d0f2e158c90e93b5143a04340de809b0d3a164c3fb86db03322c7c65788b505862bdc228c3db044a0dfa161c80f1b2e487c120922a80e7339c48787d7058620e4039845119c61dc6050886688a3243c1618d6f0fae11445cc8b87172a28245be8b95170e2e6491e85430f2e19c434f8aa50fce21c474c85d31cda30248184451921e23e4161923d1ade339c3eb85430fb21e5c8648867063e114434a857b115a32246bb924313b61dc2228d23d1a5d0b0e48787d70fb2005416188e70d6a1a5484582570fe2)) (q (ReplayFast.packedGroup 6 0x163e3a0813d0ae10ce62c58617180d088e456813b0446144c27b88a519ae1c1434a9257044722a411142a18bce13cc87242238b1e088c5cf8f290d7e1a7c09d854324760ce2111cf290d7e1af434f87050276088c34e90cd0c5e0a840108be085433ca4317870504461a74866813b0d7e1af434f82a100462f862cf8be125a90a86794862f0e0a088c34e90cd02761afc35e869f054214c45f0856e84472184111816710be00625f0c7cd196d088e09d8f290d222f8431786bf247a1af48a2869f06da32dc111825f041a0ac445a8f75972a318c3f44cb7a47a32da794c13b0e0a1a5c2c78f290ee248b48224f2982761c1436b477b87c21dea4e2c4991389391698790588b1f22a42c74d8f803a0db22c7cd8f173e163c35f923d0d3e04ec2a188b5067348f45ca8b9916fa2e1c5c78871199e17f4301833926e1363e2c786bf247a1a7c45a87050b1e1afc42f8861247a1af45ca90b7093605a49b6869d256a15ec15887ea99df2e6491e8cef0be621c2677cd6f247a18c45c78cef26e1163e38286950d2e2fac2bd8169114a48f42f58d8f10ce432489288db082623e48ad858f013a376c10788b7241d363e430801d00364dca603c861180e006c9af857099b742dc9888eec981339b4604903099af1a7c9414cb7916a3e7a2d7c5b50b5e1c8a631cb950e9a2e1a169c2d3171d2f8629884f497ab2bf43d68af693872bec57e8db515fd2356071866b0c790b4e5c68af9164e40bc5c0413b91aa1c1409d82d313863b3c42d8cb70c5e271e84586970a8206f461b49c38276229446a82d310b6494450e801d25ed235642e813a8ddf35b47a445ffa6120ff2254c3d3074104ee38282d302761ad44e1434b8cd23dd2118c7a10f4e2d420d3c8e7202504ee45688d5228a0b5435f869f0e0a0b4c09d82311d9e194432f81a72476214c47288db10a2124465b434586862f820d3cb8f143e2a9c5338b7d16a62e5457f8b2d15920f1465f81a71732239446d88511b1d069e3d386051a2a200461e8d1718761cac5ed83030a4a069c5db42318276235435f869f0e0a0b4c70d823111522f92118cb8f16fa2d4c5ca8b990f4e181405a8f288277235435f914505aa1a7c38282d3119219c409d8ecf0ca2197c9a18a1f154e2df45a98b4115fe2cb4564841506a60efc0ec8cf306e203643958e950bae17fc4e386ee8277235434f813b11520d2a09dc70511aa451416986bf19ae22245c78b53172a2d0457f87a7077e2c5c09d8345041e2e1c66d823118c62b942548fe89113125c722434596822bfc1df8b5305a62e3c3d38753154e287c16a8671162e0d4409d820f06e642443b4914b1142030c495413b962e0b4c5c78b530f4e2bfc5a0890f027611646318bd51aba0d1412080f521664c1a09dcb1705a62e3c3a988db11121e1461d8d010a420904572864f0c8a4c1c09d82a699af23e466b88db092e43245f792b10bd6193c32f92b29d5f0d1411782ae9c37121c706434b9c360d2a722c3811fba214c428816924e5386e45c88b519424b9c9244e0d91ca236a6bdc79b0f4e2d2a5dfc01b1c36348a46ac8d505a61c1434a8d590d2e193c0de85eb1439235616987050d2a15ec42988a511522e7c72244b989723f4a39ec80505390b4e42a88a910960b4a318cb8715fe3fcc57242d38e0a2efc42f886105a61b0435e89170e7a18c23dbc16721c91cf60df81c31fc2439462b8023237118c65df82d30d7e463491e870510be1af48a2869f11b623e439e86450c6235ec75787b707b64a1239ec53d26c218bc32442d390c2217c5df918d0e0a1a5434b857b211a3b9c0de8c570a7a01243c98da900fe0b4c45288ad041a3914107923d241e1cf45a787b317051cf66e6873d11a92efe8c68e0d0e0a217c6498bbf228a4d4c24d81691fb94d4e42f8c0723652efe34b8bbf02d24d4a8c6c705257e095c8ae81bd180d38363cb8e0d0d3e1afc91e8d7a9c1b1c1434b918d10c2217c3c78e0d2119463638286970d2a21845f58169149246343844eaf9d5e48ec9c14eafa47a48ec75753858f722d2a9c1cb990f5a2e1a17ec34309a20a2c17e537797322b946768b409af722d47574883a47a4ddc9278d7b17fe220a9bbcb99172a3ee45c34e45a47a39143f3874d170a2d2c66f8b74a49b469c9268b86a5cb4b94591453b8a7600729b9c9d913322ffc85b4d4b83c6352a9b6c85f1926218447c870b26a600744cc90b71b9a27629b5c7b30f6a2b529b4d15b0811386e85b8eed084e386a9b0cead0b3e439403e90daa6bf006400e8042a6bb17ac27991b2a6ab05a424d934aa6a7218400d534b814249729a4c84f00354d162e4851ea6830bac16853399682119c58b525da4ba1042699c21915a9324e0b58beb192634ca99bcbef23654cce1908868808f011c0248794977f1a5434b8169236613cc024453b8a762efa997c01d00361c22993caf706a22c3a992c5ef0f294c8e2f08746a5ab1a5c34e92d5263f179c2b7531ba5f62b2298bc7530fd14c4600e801b0032348c01291bf13b14b1657c936b17153a2670a8e8908ce4b12987cbeb058e0af49b9809ca60b2c945938b2f16563f0459642c186760b0297ec2c5104e1fe297dcac3158e3f045605221a4422cea97ad07909654bce58c922b1621335e051849b19ae1dc287acaf916022bfc87a8af6a5530d0424492a8a5d7) (ReplayFast.packedGroup 6 0x497c522877d09e63c24804456d8e0a02e45eb8d7f11b62f8443388e5006234ac649856c97d71c1405c8bd71afe236c5f0886711ca324c6958293806219c41494be18e0a02e45eb8d7f1a562f8405c803116b22d8c5af8c2b17d535fe0e181bf054230da695c70501722f5c7df88671a5646dc1f78c371b1641a48dc4d2b81721c147df886711b623846498bd700622c7c5848b3323ca2d841da8d2b26c230dc29b8b450f72228c4444d2b80622c7c1ac853d1a56315a5ebc019265d20b69c4882d058a110c82f8bd71afe371c3844c9381721c14649932f02d24d5401190e49aff126c91f801d0e11348e0ab81fd07f92a965018a8b14962d645b18b1f154a2d6c5b08f45033e365c74c8de5101e029c05b90071d3e4a62684d04f11b533be5ac8b3315e23aec55d4cdb84960a12637cb9518de2e6266bd027040e09d265bcb1507622bf2615c03116c62d7c3828dcd11562d6a5f5c84b16c21ffc5789007163e292c5458a03051e212c56b8b6110be1ffc3dd8aa5033e3e025f0c8db109623e2149cb1f23ca0a4a5e6c2ed05a1200e197880310e52efe1288d968953041c2544a49a0722c3a4f8c7b90f762b5248bc2b70fd9243e45f86948c6723543198b8491ab1eec7c948c18c722e143d98b5091132d7c96f80b516b5174e01088888173217405c44b986b212e205cc853017112e620b8eb08527280c5458b63163e2d7c5998b09082e0d641da8a79116e202c40683fb05260e420b0c0a526c2058404e40b980622d8401884b90172218458f867114062a2c5ac8b5d16c62d7c5d287ff1e9222d44ed88711a2e268435584e70ba6161205cc85310ba02e41c4c03116c102e605c836180622d7a05cc0a501421c1425c80b9093a400483490e10af600c44518360817312e438288611d9a238405080a501722de45948b3d07122c4c1ac845b072203d461b8649118215043328ac51d7642f205cc4b910c202e2460c02105f502e63828ecd11c200c45ae8b1f166647945d28b0906b20ed468b83910a4202e231cc7ad270912e6429863909320284052870511b6400418d88f9097218e438284990062217446088db11f221849128b09051e3f4456b48c1806221845ae463989321c1446d88c10c712226297912a8f6f2ddc3d08b7a8f230d6484c46c192a6087231cce45138a27c217dc4f321c1064e26984d922b6111c17d819308a918d66bd8b4d0c271ecc5c042319c3e2ce20accb7916ea2bd47a98ada827708c45a687b9171900c609d803102b21bd447192c682b300c44228158831304ac537407980f2135a0acc8ad0e0a00c4309818910a623940ac92570d2a1a74360885124f649e446d415980622394429813b0a1e144c27b88a522b6121c425925710a21a5434e914502d20d1c4cc90b702b24b348a841898276184c28785050a261c1401888a50c7245bc92b885310a21a5434e8ead03121a7c360927b249a1edc93c8f690f2218d412e83a68f2301543c846398276184c28285130e0a00c4452925710a6214434e8c9302d22efa309c7050062243c309863911ca214444486c10d7a36cc48b48898062214434b8e0d037e42323dbc7b7122d18e631c88890d7a1b04309890f0e0a00c409d863510a2245c32e8ff48c6b1c1431a4639915204ec33588890d7a1b0434f8613121e1c1401881a7114a2144926891705a601542bc888711b643640dc86390f210a86150869c9113184c382813b0d2e2354335863d01d22f82309c705006222a470d87050062184c5249145111218d2524c13b0062069c382890f0cba2922309c705027600c40d3866b0c262f340b4849b0d3a236c15088870add184e649816b0c261a725e6c7050276243c45291cd003a2efa524c6950d2e2fac0b48a490c26006c2cf804926be18646bf46138c264c7a487c853006118d609d865d25710b4e3358d08834f1f244874161893a099c1d3410d87b2015419f4031834e043437a86b504ae2f3401881612066059c42e927a806322b40d3810d0dea095c45488a50d6a2f34845885d006213dc169801b10aa4d8a018c1a7021a1bd412b813b1152229435a8bcd21162174333863d01aa3c6401882d3837a317a018ceed143a42dc00d91ef0062010c02488550aea40ac3ec8c031a45043638282d3034e04ec8e6865d0c92043442e80188c671ed4571462f901e2bf2169c13b05a6141428984f7034e1c14317885b114a18d4319885d0d2e4be40de8648980f2e1c7818ae48d7f4bfc615462f90aa069a169c8ad05a50db65c383f3171d0b4e0d3836d180e18e4169885b21da0062169c1a70e0a0db442a88a90c5e301c35f86bd0d3e04ec65b807319ae188c2b78521173e0b4c3c2874b170a2c945308b8699af028c2cc90e0996f069c09d885b250e49446c74c0790ba069a1b6c8ad02761c1434b836d11ab3c64822436d82761a5c4528695034e164c8458bcd0cd6235431e836d01d24a1c5f0d0db0c91163e3a58fcb014e0d9c8a3453b893a472219ccdc322162ac2111c8ad1e31069e11186b50dea497c11186f50d6a1a542bd813b1152229412b86670c7a069c9168bcb1105069e09d82230d6a1bd433386950c7a095c4568f190a7622a445281690672069c5cf923d19de336c6d391248a7718442f3858e86731bd412b81690276199c35a863d115a3c6434a88610a760ce42cf86110a6a))) (q (q (ReplayFast.packedGroup 6 0x8be33285bb021622b40808535002a1f4c02a80230a5e0afc2b88503088e0204117823b11b209d22ddc3e101ce159e0f48da0857f159c27a85bb0bbe1682066c109020a19941f08055019a0afc297857123c219941f087091b4207a4441470987c2039c09789c6857f0114112818b143a14cc15f8570819b042408281010a6a1f543e987970cca0f8402a80cd025e07a43848a1d1106140c022822503151c2627b90c7218a31cc69440cd915a14d43e9810102121f5433283e100aa368407389c70a060334112818b143a431c51540158062005229ac1090cca14d444487090a662872384c66511120cf48138225020a14bc32187088a6b040433283e100aa03ac073812f121e033429a852f0ae9243e01182251156310c00d8533216914d60668503088e02041a1890e820319941f080550f9a249c0808a1d0a6a17942bb41018f9a0f8402a91df0cca04040e181e30136368429880e70aee15d42e189c7888e2494040492784c60cf4156490f917e0ab4268839d04e922fe05280a1067a0ab41d984d091130f8402a8da10aee15d40f485c31107111c8ee808090f7089412e82aa907b233c2388b1e905b04040f18de08fbb0f141ab8aac8e1740ec10988290e9a329c66a8d2106ca10bc450891d1cf23bf2382c5e50deb17c43a345638c9204245eb44b991d23a3217dc74d19e9068e0d281a3072102e63298b5080e740c448b403180e6216c039803110aa02e437a8c7f05262f5c0e181bf192a30dc34e86611ab100c6039885b00e60bec0184361803a3d9a17dc0b90dea217442a870502222f5a0b0c157260100c605c88df11ce238c03981610ac600c425c8b98806302e447388df02c21c140188b17160a2c0c38580b90dea06f41b040318172239c46f81610e0a00c45a08b1b05f61c2e42e8a1c85f702e437a81bd0d2e1a7c6578d1d05f62bb2018c0310172237c0b0870501ea21ec1da809516591c1605c86f5192a30dc3308739211615022b1c85500e50bee4558b3882c32174943925113d101ce05c86f505f6158c0b0807301721bd463f8d7f17ad0d868be869685f7058403980b90dea1c2c0b38c7f17ae2fbc95885eb186e198c95942a19016203448e4167892e236a0b0c3610172239c150807305f605840188b3282c302e447186f502c21dc42b18bd682c3058405c88e711c622c437a885f17ae35fc0de8167192a30dc39c91b92112362c2bd84b90ffe22dc4418427115620b217dc1610172239c47182a100e61bd40b5816917ae0bec38285e721121a7c95180b90dea01cc0b0816917ae05ac17d87050bce422434f82a111c622c43ee8be5194222ac57e42fb85f602e23eec0b90e0a179c6d690888ee7007400c801b13b115b656983cd156d13364588be487133f6461842a180e602e437a82a118fe35fc5eb8bef0bd64ac42b18c370d3a198c24b8d5085f7125c2f585ef259e4222150c0b911be1dca039c0b900e60a4e1908c7e82c302e437a869705423bda039c0310172237c47388e30142029437a8293093a218418f90690712058487082fb0af6249c9678c370d2e436c41e8b610ee602e437a8073110622ac3be92c5041e1f742664389817200c44718b610172237c01887730ada2d7a149c0b911be239c1c4829289732cac92284b890f7280c5458b1f1e5e2c2225cc0b90dea2cac59f84b9162920b69448aea8ee700c45b1438980622d7c05c88e3071202e447188df0dea21840508499263a1c14290856d172a2e3c8f98b988e0b02e437a8c370ee619122b6c0b90dea327c6da869f0826391214fc1e3053d0ad615a83f887df0fbc804411996c62d8468e8b5a817302e442d8031023202e438288510bd61a5434f8b6316be327c5b0411991460462266cdc116510fde59d8b4d20b62b7a08cc0b910b602e438285630e0a046405c84970999046608c80b90e0a0fdc2b68533186e35442f5869c8adb00c433792d687ef02e41fb866519cd0fde05c8851023200c41fb44cd91b617ac48743f7973e22245b0411990be02e605c870517ae15b408c925110f601cc45f849f0222236c6848901186e19244e383f7105a156c1d083a707aa133413881c9040e0574413877c938f00c445748bf8e0a15b405c8bd70232494443d88bf07ee2114382803114062a2c5ac8b63163e2c245ae8ba516c22aec1dc8f491bbe271c62b81bd0d2e22ac34f929e938f292c501852111561e145788755083a3be447d43f7a4a200c40848be1186e271c1fb854093670bbc55d48bf8ada00c408c870501722f5c928887b108a2e7c5528b5c905b00c43378ece8233228c38280b917ae15b4416811917e621ec0e18c370a822f84290849f092221140188b9f1491046645187050ada21ec42280b917ae00c45cf8119022230dc29089b2823315b43828031023202e44168bd7117e315c08488a7163e479467748bf90f615b43828845173e00c408c80b9105a2f5c29088bf17c229264538a4897c304248054a4997c22d645f587850e9621ac59c8a4920b92fae9a391c097c32c941f98b26917f21ec2b6870511b602e45eb88bf138d26ce5ae83f316b521ee42a856d8e0a02e45eb8031192635fc46d8d2b17c201cc433887b17d6044461b86490ada30ac4d98d8f0a5e156c872877d02ce3c241d34d8f80622ff42a0866f11561df40119141046d30ae0888c371dce) (ReplayFast.packedGroup 6 0x47aa37fcc1f17961bfa766c1ef0cda1d2275cc8ed118d3ac60a783fa8dff1bfc00c4d7590b621746ba80188e031bfc3804ead89aa136c189834c8e031c0400c41f184ca07c474fc3a7022232520f8ce9f1d5a3ac41ea8b43160209943e58795264a4cdc6858b2f075207c2758c2650f96410c6ca4ead84ca1f2c1e8904323213a7e3e582650a7a1e5273fcd6d1cc325bc4f040dd825604b405e80dc9cbb211c4248018837306e40db83a69c9b1e64900887089f72f7427d8bda9c8b071c00c4e3587aa0e2a70fc4932099386e19887b10501128e05180a509410b7e3cc920910260b7a24dc40f081206fc25144998936126400c4e158e1e0062178c40b05e2063c0404e0da2b6102a377c6e70ddd37a64bc88b71172474440d91629bc30b34207434f91de0d3a6e2c7551cc13706248848f003136b62988da38a0a15ba6c7c53d1a57191437c86478c962fac322455d9366191c32886450dba1bec2ae4ce78be20062413cbe50c891fce2f891b28fe3192c32281c52331191e29b932a8b97191c5cd45c19a562da214dd1b90a7e006421b848502ca102a144cc47141d08ce14480e10466026c12f82250fe60832119c53d051222b406688a70466209c2e587f10fe603841be84f50136097c1064299890a1022144c28903c63682144c3db114e08cc44185c106fe209c45680cd0b96339c14d828905321e540a086410295339e1ed84d119ce363c6d0c85710b200626c7c1bf251d339e2288ce7013511262428018846701f403d844901ce08cc4204d838536136a6bfd32510d135c656583b9163134b632786490a6e19ba695c7ad16dd34a60e38d7099df2da45b6807116dd027e3e58349054d02768ce91908137026c04f809d0031339e8dc84f499af14f427a4cafa2b6121426b4c95909e213400c4c7595d22b34621c24b1af930de47689fd09a930662d88c30980348bc9134bf389aa136448c931297af2d6c3d68b6085d70bac1a64bad87a6393a548c35910e221cc2fd8df123ea41245db4a65989a390251ac66d00aa310a516c4591ab907d6109800b004e0dbc0c18e3483770154733810b19f206ec0fa4a1d808e09945d68bef03860e8a50ac03d007e1b4c51d4a1187c231d24eac85b0031272e24f80188f3b1e743c349999c424b424c6cde916b51fd640588b48ee70dcc1b7818305d240fa1b0c04d1c99040646585db0f15012644e83571cba1e1a012c89b1fa1007663082208033009450e801d003600640188a910092272c51a8c5f0fea229485b8101218221143b940498036007400c901a8087084c73c88a080731a9c34485ad1169005e00b802598fe469200bc01b003a00640248043002e1e5c61b8361109634b43d3879b13aa266451a851317e5005e50e8a15002e30643fa801b003a006401c8d2d109600945088a351b06275430280310036007400c87f5185628d45eb86dd131a1c8a508c01b003a00640248a1d14212746332877a807300e44ea801b003a00640248a1d183a28d201cc01b003a00640248a1d00722744508cc01146900e660c8543003a006c00c8115007219bc5084039806230643fa801d003600645eb86dd0072009473f898d94ca420201cc031152230643fa8bd70dba287450a8017145a30ac00e801b0032263401c88450ee6435445290b70d4636ac45c872505d2324e0e785f89833007400d80191832196c51a4c7f98e62f5a621c61d0faa15da61bc01b003a00640248a150f2e1e843ca8d2c9857194460cc01b24ed2fce32e85748b87198429b864c820b170c2e48744808b0424082934900892fae32181c523652f962f891b3038a192a137c26f0f292eee4c483978212465a0f8c39708b232ec20a8353041e0fe41b882b101aa08349454047975a14f413287c7264a41a40238d8b22324b8a0cac73f0e8e06540f84ba58b021f9a556c03116de21145b64aa5951e00c45554a59963200c45854a499a922c62510c2b307f127a62078409037e40d24ecceb9223a4b724e3ce15162d249e6e28b9c921f2da45b8880516d90c5630d831491132c2c2338b34910f447464748398df61cfa416c26101651cd65a18b011632429c5ce470996562c9451c8b268dab204485f45df96322e4412586d28b77148c2928bba85bf303c43980b705be09e494c4573a1a22d8a29ace6707460e8437e86f907650c9625884b3064a4d6a17ed21d242d08f615682ab068608f215fcbad0477122c5f7422f80aa0f84493834923d2409c50a81e3045e0be417682f705fa1994504422f80aa03341a483e123d2409c12f822f03c6020411e823b1e1214c42838573110e0a7c26d81c3032e050211dc3e101be20b2117c07f0c3208f428887930ae5033633280cc820328844e5802514ca3472075c3e100aa335c15640cd819a0f8402a81470ef603840f180eb045e0404326852f14b108be07580cd183103ae45380cd00aa0f840a380eb045e38843e987d50f9a1c34515422f819a1dec0f1805507c2051c0708101266203343254101844a062c00d40cd914e03341178109020a040429a80150cca16ec0b7810b07c2015415f85df067a0c74152823b044a020402285030b22368a2efca1d094a14cc21b840f058a0b3404080450a061cd215fc48f218e2872117c0cd0cca14d408087d3021204143ea83e100aa20e41178045044a062c50e90c70da9)) (q (ReplayFast.packedGroup 6 0x176e82f8be5164e2c0c9be8b250f361d2c6b984a70e26300459789f714fe28fc79291d1163e22b4575870b1652397446588cd0f0a067c2ed81209b9b0f5c29a4d739ae62cac6008b2f18e619845f28b270c8a192429081111b9a1e6c9be8b249b9b345c72e8b289ae72c6c6e68b1e9803440c6b986fb0c8a192486c88e31656237c59688e716362c7c45688a9180135ce88190c700622c845918bdf165a1a8c58f88ad11522c9468e88b916564bc44728dc1218235cc90f50f3876a43cc58d4be5a20614dc5f28bc0a207197458f50f387020ec41dc92a515d6033455a4f39964a2bac7e58b2b0f5a2b449318ffd1e7142ce43090b29e732c944fb8a7f21ba4a3445b8d99030e3ce2876c26521420f5482150e588b2011a870c6dd0dad43263de8c30a17f14dc97650bd960614d411f4783913a1e0c1c950b783de0f5c26c50b390be2f2c88f4cb3841e32ca484ca951eca09845124901869223942468901140224240db9180940312341ea84d2905f196c3a14017869218743ea8899104220bc41b894314020d3c0f685f11d4e135c1908016a11b1ecc6cf508b8e9a2f4a43ac87310ea1ee430349b98f5209dc5758a7f147e2c94931874b238631b43b58d6d0b6e26e44fb8a7f147e2c7c4528b2d084e32846f48377030a1aba730c1811cc141fe4bc91d112d93b76409842304363f545e94dcd914a22b44548b2d18032bac5e28b24955b08fc58188530e02236c24f8851223d099e6db8b2a847f417c5918b03163e2ab434f86a30d561ab4590907f047e00c46a18b2e847f22b40188b2f11522c9411f826718e621646e68b2884cf099c3818707223d099e34a869704ce17ac88f42678222193c6c5853d224108fe53f89f7164a2bac0188b231f962f6c4b88b2f147e2c9c8e8908d047e099c88f819f1db9099e0188b2f14fe28fc2e88fe7176d08fe5928b270e9622c45758b231f9602940508267073e0e9c11f827707aa472c58d423f8d2e436c03d8031180208fc8459319021d099e133826120d942360188c73165d41fe5818b23163e417c55686a3164200c45978ab518833bbc4654aad963e22a459288ad15d6417c5918b0313ee29fc51f8aad156a41fc5978c411942347458d8b2b211a2c9c8d58ad10f6a22e4216842f1ffa2f6c4a590b31dde1c92859d07903b5423665089791c0a3f2c8e88ebd0dce41e43924c41915222b46888521188232449a14c41a42a3adc5938b25188230ac6be88b904824bc419091cea0ff22a459288ad15d6328468e8b1b165632441eb848d23060e7a556cb1f11522c9482f8b23194e22d459490dd155a35244228b2e955b417c5918b1f115a2bac32b88b511522c94653880f14fe3f2c40c89f71c0a2f6c86e8b29147e2ab45978eab20fe2edc8e88843164d41fe373907e857f0afc850508987b219940dd508191be27564ea906990ba1c0446d505f965a2f7e4528b1e9443258412a44fb9d861da43b3821309f51cbe1ac890317ba34f48fa8a208bc318842f08bde85831b1c891872f0e620b02729cb7d0c0a2e62192c3c706490b7e03582de81a300c40684035806200d2726c74b1c991e763a5879c910f0e0444340b58f5a02d2717c3811ca52e963a98ba49933194c64c479982ca4d2a364c799241112e636484b8977f1e645df416b8062450a0afc0311c5d026e0af809a82cb059404d410f821e026a06fc0df0135038e071809a81c3038404d40f182d6026a05dc0bb0135008601080f082df00840b7401f803e05ba089c01f022541765728d1f16a51c765cc8ae516821c745a9505b8a6619943265059844e0a9415387d300b11bfe473885d0dfd2ece02a8bb2a09f4ce45ce4445888a2ba2826c0bd0da5275642e849f13a940e626d903909a910062008b1ea093232c3728f7b0ddd29b65368099013517562ea878aa08b192432786610a81006e42c801aa07f07bc336874086230e7c18886fea0730c4c8bf503387620d44705c42d1c1622da29ac10b0a6940be24384d4a057466c24587950fe60e748c34e01838e4cda16bc98f132e258c6b688fb00da0b5c371862b1c01409e0eb8728888b2bb42338b0081a3125c0b385f10ee2219c89c831b1fa6104422280d102dd406e05181e70dfa44c2805d22116813fa698d8aca9fc3216c42e80189fbb2d7498b8b5e9f27097c60b473b8e763b9a366c6cd13f907160e291709daf3b5c5b24f81814602844364f6790a23d9c42989ca9ed32cd42308b2081a7034c04d4f6790a61c047df4ec59d8a2bda7a4c49109ad3ca60c7840a934f176415b896b134e024c37591109e33236c24880189e1307bc47784da9def02849544eed90a61bfa31dc341091e13620a0c141159a0f145578e271c4a18ec56882210deb1234728463b959a0f145578e271c4a0ea483945cd95c2201456e42f18b9a01bc1784141959a0f145578e271c4a0ea40a088ef0dea393a1a6c4d10c760d34187840882832abc0f78acd02821bd426c84d505ea45dc1cf86f5891a1204573886515a1050655781ef1d9e050456b866922460d1c26c848b0032185437a4ee79dda28320a0c1ef1d9e3b9c77b80190916041c26a84d905ea3c243368cff0282065c8ba84549e1307bc63491789def07bc77b4ee783de3b3c77380191def185433187489ddb11348814ee783de122c61b86cd0c3643cc3a24ecf8682) (ReplayFast.packedGroup 6 0x42b46e486a91c1e22e4209817f0306135c26a889707ba1d1c6e6865118a11f96425892689d7213463c41b198f206c4123c4851929090e8478e0e8363116463c87cb0b9a22c4202916318ae271c8a88359048606c464782471e362e0c40d8459199622c40188491121e00642e892eb08423ac20d8cb831036285c8a884591162271c665819f094a00c44878151011e0d641fd83ff191e0e444598421040203ec0d886870d0a13ac51342439162271c8a8835908b2332c6a189270062124448780190ba2090c0a8839107f60ffc0d888b30fca1a1a121c805152e283c52b880d06b2398c647824704863ce40a9842107f5381e21b8e06a2c7213c63c5151965220145924c53885e036445c818118a5332e40c880b1705179e2f685e70d29315e63c8c950222315c82f86fd0c9e22c463c884b124e32540888cca98af22c463c884b124e32540888d49121e315c665c8cd0f26332a8a5c0f519994476458890f1a92447482f46139af6184a8a2c7070e0600628a1c4c910d944ae5c088051715449677689c6a23f0d1c891511d8cb64af269dc35b1a754466112809ea2170f6485951038c9642f632281090fe5011629e853f008942ce0858c24a0bf417c5ba50ad9e722e0c40d92ea9e73203440292e8880b101479c908f915a4af282fc80516f140de3368c689e93201440d8a9f20fe2e2a79cc4050b9a0f0c7074b4f969e20145a5440595ca10141e18afe880b2b9420283b7138d3c96244848b003112ee8ce8bac880b101425d8bad08b2123478dc8cd124d12ee99d85cd09760f2459c44bb8b9a201425d4e0fa5ce2bda202c4050b9a0f346e6cac5100a2b026cac8ef088e135426981ed1b1b0d1c040444188820f3c240838b179235ce6b981bd003d35ce99481bd02dd30a632d8c018a7e19125fac1e71e912ab642987008cef40dc465461fa0860e7a2edc6631b990d9683c81de847f176c58e89f714fe28fc58f88a5115a22a45968aeb164a1ecc1b28b27047e1c4c33b8f250e162ca45568173085e281445c869f0d522c840f5861f0a824572556cb1f11522c941b28b270e9622945968677165e176c58e87b3115a2bac51f8a7f13ee3f2c61a907f1e4a08fc389870b21e62ca24dcc3b106a23ffa33bc23f163e22a45928365164e1d2c2ed8b1d0f66196c37d8d46847f2c7c4548b2506ca2c9c3a585db163a1ecc4568aeb114a2cb44fb8a7f147e2c8c11f83b106a2395c8a48e05196a19dc5978031164243046db8b29108a2caa33bd1d11ffe26e21b2c365163e22a459288a5165a329c946884316510d9658f88a9164a22b457588a5165a27dc53f8a3f06ca2c840188b2f1f9619dc3898e050d5608fc65a83b106a23ffc70749b9880e35b233bcb1f114a2cb42ed8b1d11522c943d988ad15d627dc53f8a3f0e162ca433b8bc510862caa33bc69f06ca2c845918b1f114a2cb44548b25115a2bac2ed8b1d0f6629fc4fb8a3f0e162ca49868fcb163626e433b8aad160635dc600820f18523bf42178bf4985322b434f930d163626e433b88a9164a176c58e87b30b4a16e42d88c29223e291437b86bf0b361a5c890825f24c930a642788711655300603b818711663bf42da876e955b2ab48504677914a2cb44548b25115a2bac7e585db163a1ecc4fb8a7f15a2498c33b8ffd196a10bc9d64aad8912122c88f49b995d60ea41e18a3107622b445818d951922122488f4365963e229459686a30bb62c744548b250f6622b457589f714fe28fc3858b2910860d9233bc69f0bb62c744548b250f6622b457588a5165a27dc51f8ad124c6424433b88b306ee0dbc060908e8cef27dc51f8ff31d1e22747f584f706e61f7406a8ab50c7f19a431e4365914a2cb43518b230d521a9c34f85db163a22a459287b3115a2bac4fb8a7f147e2cac86e863f15a226e447a8bc5116e084c1b4836506d6247465a8b1b1cf222847f590b3165e2ab458191af214203d422c88cf0cee032a556c8ad15d622a459288a5165a176c58e87b313ee29fc51f8fff10e217ec85649b9914a2cb44568aeb11522c942ed8b1d0f662cac86e863f15a227dc53f8a3f21221dbc3b488f5178a13dc44e8751123a2c6c48187dd156a0f84334863d01aa0dcc1d890bc8c7f27dc53f8a3f078608647f9889d0ea21d3c74788f506e613dc48e80d5120618f43ee86691569176e2a185db0c7e2c9c3e287cd0f922c7c45288ad1e722cb231fcc290c7e2b4460085db0faa1f4c78d905e8c7f0d8c2ed877f002a2c841e18d73070208fc3898d8d0f9e2ab45978f0b0c7e26e44dbc6eb136d18fe58d905f0bb61e5c1e18d8d0f9e2c941b1827724c61dfc00a8b211ae60e0411f8aad165e3c2c4fb8a7f147e22c4739933d115e2ca43338dcd156a18fc83f90f3833e39726c6c5db04ee1dfc6c64d738bb609dc3bf8d731b1b4df43ec4c0198022cba6b9cb0304961f3c8fb8b24802f231400b4be58e9622840538365116d2ab64718aac8bb72f945938c01165e176c9be8b2517be2c8c11f89f714fe28fc596897923a237cc2038bb71ae62f6c7028c289ae72cb47e58c299ae62baa2edcc01165e19842ed838121e630a46c686dd0c9203d49618d731aed30a69be8c28a18f07bc4778a109853417c5f28b27180235cc5758b250f36198438989f714fe28fc79288ef0c3a1c2c5948e5d03ce30a26b9c8ad163d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4aac121849f88d62332121ccb1011e4aac45881f7124e427c2a180130c2635bc61a8789199642b402e842b11721aa435689c1119507de63c824320be238c45885430026184c04792ab196235bc66581f7079644f4149885108b2006453c87850f0e067c24f8525215a09444e341f78486417c37d8c7911c637340fb866311ed090e4588031121e023c12147ef88d64bd22fcd05f18be1bec4718387a1b219120eac8b9084e22b4707408f83aa1b7404780131ade32c41c38d7b0f0a14840fbcdcd257a197c32241d5811e373465883871af6004c6b78c7903aa214c95e87850bba197c69c41d599620e1c6bd8b4f002635bc61a8cb1070e35ec45881f720be2d3c3298d87124e1fbc0098d6f0f1225fc7a4808f1b9a22c40fb905f119e37cc22c8e51138d023e458882f124e232c65883871af622c40fb905f169e194c047882f124e474440285f9153e004c6b78789094e25fc3738f490d5a07547a288b90e56060c3c48785119a152464381208bf332c40098d6f1869023e0098d6f19620e1c6bd88b103ee417c5a786530f1225fc5c1880d0fde249c018890f0d4622e46298a27011e1b7c2fc4c53970632c41c38d7b116207dc82f8b4f0fde249c018890f0d4622e42098c7911ca459486a85cd138e0d245004a27970632c41c38d7b116207dc82f8b4f0ca61fbc4938031121e1a8c45c880d002635bc3c4897f144e324c3924a27916207dc82f8387169e32c46bd87ef124e332c018890f18f2239436e86e3202642b47a291508fdf2e0c4068a971962004c6b7897f199630d461d8d17119623346a4830b0a463f0c7db8f4522a90e1e0fb905f1962004c6b788b10a8620bc49383870f362e0c52b8a97080e232c46686e10dce289c6e68c0b18a60c2c184878d1d261fba629cccb18f221bc8568d6d0d5a3fea513c1f720be22c4417892719620e1c3cd8b8311961b9c203801322a61e5c6658c79019a223c70789c71c0a37ac79c492181c6051a169c52f0a0a0b4a447c66500aa043467e81e31cce388400c4387905e22c4493854303ee417c2538cb1002635bc4bf8ccb0f12101c4478b83152e20344658c3b119a345c373830b1f8624bc7a2899f070e0482447c1f720be22c441789271962101c2a1897f199631e4437880510362a7c490888f20f241fc356817f117124860fb905f116220bc4938407002625fc32b8dcd257a22b47078e051e92340c6f9915120ea271a447d1d1080e223c373907f1ada1ab44d5939c911f361c7b18728905f31e4417885118f223946e088da905f31e43f2c8530bbb1c3470a41f78fca31e447781f710a61774428801903ce2fd420988b90d3e20bc95e45dd9962223c6bd88b10bba37345a78c7903ee23bc19183490b9a101402689210509223e0fb8c7911de18744478347144d223e42988ef10a200640f38d2717e90d7e4778349111d07de63c88ef094e32c40098d6f0ff622c449381f70b9a454c3c4867706be2d3c30e8c57068e226400a88cb119a1e1c680890f18a609245e4805d0d523d040904c5798f207dc1af8b4f11de289e51392bc98a706cc4664bc9802635bc658878912fe332c8568f4922ca2e0a513d1231d190d7e0099153116210146b78927196219dc3c485cd0bba373438984a712fe332c2a1804d0fb6289c1918de7050a07ec1258249119623343c281b3215a01742dd89c102420d7c6864a278bba373432c80131ade22c44938cb10cee31e44778ccb0ff622648a1861b05fe0c8446588cd1a0206cc4e390ad18a6383c1e78d9483ef289c0fb488f8c3a44120fbcbc903da079c63c83491162249c2ee88ef0e2632c40098d6f12fe332c62b861b0c3a1854040888f169e016400c82d51c1e184c17f87890cee3ac454f8b8303ee104c21784d31e920f544dc89c683ef004c6b788b1124e32c433b878912fe31e478d8015121e37a40fb8fee9e370d2418f82a9055a083c1ea8077138d07de4588927196225fc6f4847908ea271c8a883d503ed3ac640288cb119a345c54b81b31f8627046fdc6a91bf532c6009912a98af31e41a488b1124e23bc0098ccb0ff6226400a88cb121e1ba437588cd223a1cfc34f88b90826134c1ea83db138e383c23b842f21592f2663c834911de22c451384d709b2104c1ea89c7179234943a24bc99162249c63c861b22b63ac2513c45911623c6a2eecc7911de07bc95e87e50bba289c1a583470d3e2f2462b8cb12059315e0098c790ff61f6c45c914308260c8426b4bc9a57a31e447787e5069619a48fc86150d3e289c1a38853003232c45fa47e598f22ab436e88b10fc9289e891834a9243092c8924897866a12d2121d2ab0d46328412140139162315c0098c791096249c445ce891199004e009905f116231e44258927144e315c4e3819f199622c46a4890f178e232c46691510dca116423b8bc9215a38147074013916231e44258927144e004c62b89c703ce31e447787fb178e232c8a886dd09d61d1444c834722464af2275c1e711de222c30d8cae83631214490401398f2325444b86dd1162315c4e384eb0062249c0d888cd08e2004c8a84eb1978e45425e4c1691791289e64a8c78912f22c427580310fcb232c49344eb98f222c43f288cb22c613ac00c819f1162243c0d88c790f96173420287c9169e315c4e38ccb0dba212c49386e10dd2417c47781e71bd6) (q (ReplayFast.packedGroup 6 0x22c445c8573115229a26e6ce630fc637326f4c67b1cf207f48af4dcd82a60ff26c8c0311b221d748038845011d010e20e8353077e32ec5f680429b231074803880f16f630e45b74a459f96205c5c246bf85ce46541e04257815e02b420e825715060efc25b425780c20174042808700be020c7c392e906a62a2c803880f1546107445c869f011e0a34539825715261a8c5478aa51cba1074522859301420fa48a286bf0d2e01ec0a690db1b22179c53d42579516021c042808300c2017402f83e914aa2aac72e884303ce39c43a588a11b9a095c5474dcd8cf6364432d824314f529565e58e5c949f0f0c1d883c514e629ec5378349091a42da289ca97057e2a6a1e0c7611f21077e1e0841d06a60dc406a8ef914aa32fc13b83631da23b6c4a58a4b14ae293c5298089007a01041e0812b1b9a291c28981df0cce257a527c713044230e40188a4e9b9b1efc2a944e589c613926d1c34111de07bc19084d89a4f01fc03d86d89a1b2a548378e4e99fb0dfc665c8ab047132c658c83b715cd314e3e180148e431f2c00a471f8bfa1b7c391458f88364c021d2ce9b006908f633285710af214dc00a403596ca2e6c6588b9d101e1eb401a8c5316a900d64568c9319622dfc5ce8b9b101e2c042a187ad1556288c11e8219006a2b9a11ec7690ede22d445b874f0d5a1aac2168dfc806b2e745cd880f1602401c59785431b562dcc3d683a5047a2b2c7028fcb0b1e1c7c3b78c0f09ee2e447c980348e3f09dc5ce8b010a862aac51183c51f96203c3d68d1d116e1aac1b5891d10e2245439090868b1f2e745cd880f0f5a1d74555871e847b2e745cd880f1602401c59785431b562dcc3d6875d155601541f09073163249d47e5858f01ea1b4c120823d0e3f2e5c91c903b0e9a0d9a1d2cb9d101e1eb445a871f10e108f611e8b9110ae1b5c3e68bea847b1eb43ae877f014e1d2c00a820f074a08f22c7c80f1602150c555867d0b1e2e42658ceff16c9324e5a18e9b192632c45c48b9d17864dd2658cb9b1d362e748c98b43178a2c02649ce9b17362d945ce880f1dfd0c362fe80b485670ca4830845d05660c32643c10b074e09b400c8663048531e60bf818302591676011859c85ef0bdc0cb80808bcf0f547b583a1228a3c942f3864e8a23185c28885788ff307641e3812a8b3b1fe42f5859c98af102424a84930031314e5cd8cdf16fd1ef623581cd236915663de832d102e337212bc6f10cb61ad43a08c530de2095c35a865b22ba4afc9578d5121b61564074863c98a71bc412b86b50cb6090c32292af245a156431e4bc98216393c7e685e92346416a5a7c0a504b64902530c42d1e963f52513c66912ff042c1218e691ed61be400c42f5891a0f5c0f790b709aa0bd480648f7936e3c2c6b6489781b6002c86745f58dbe1a842fa87229117262433285370f8a42f243dc84b15f920be38092550031201658087b19192111622288cc8c272e646028b948bf330bc48445518d52247213ec6fb0c8a4c8c89841f786424a9a0eacafd03aa2bdc40788b7084229847e488c921ea29dc51b89ef044222bc0fb90bf1e3a2bca0fbcacd15de1c4c3d8880f14ee28dc4f78f1d15e63bf48ae85b50c0214843b7887904fa15420eac8c9222e0882047d2bd03aa22c4086892718f2023c32886570bf1074e1c38c5e811f0754458810d124e07dc5a78c7903a6417c30e88e30cce023c34f8838811f07dc5a781d503a6417c33388b1021a249c63c88e3011e44048d341d583ee2d3c6e692bd0cd622c404792ab021a249c0fb8b4f18f2075482f861d11c622b47078ca10d3e2ab439f41d59162023c955810d124e00c448786a303a917362ee91cd17c200620e9c8b1021a249c018890f0d46023c9558cf30dc622c408689270062243c35181d3011e4aac0fb897f199631e443783cb03b233cc36f90ad010a1cac85c8f6283a722c408689270062243c04790672555043604792ab03ee2d3c65880131ade31e4458810d0f2e00543ea8677121e17344db90671791043604792ab1962004c6b7810d0b9a454c0e98677093e2f220e9c013021a454c45881f7169e31e40e9905f0c3a023c9558cb11ade10ac45c92bd0d3e1aa4333890f11961e1436e85210d2a495c2b7410d83a6417c04792ab021a0f2c3098dcc83a7023c955909f1996101c550939721590436658808f2556427c0098d6f12fe332c0e9879b17062a5c40688cd11963514235810d196a42b47e189630bb248443c6410d83ee2d3c63c808f2556332c4bf8cb103a61e6c5c1880d14ae2a5c84f88cb2732417c30e86dd116210ac45c92bd0d3e1aa43338741121e095c08692ee83a709dc658808f2556427c0098d6f199631e443787890cee20bc2358805215a3734033805d0856074c73f482f811e4aac84f897f199631e443793a714f241f45ed90ad12e241e444b4805900a09dc4178e0f011e4aac0098d6f196219dc84f81f7169e332c63c8e8908d60a54856939720bd20be04792ab002635bc65886770f12427c6658c7910de109c6509109119a11ac8568d6d00ce3982402c08f07b2222a309c1f7169e023c9558c7911620ea41da83bf138e383c14ac05510f6187433682950af213bc0708103028d17be2978da284871bf47fa410d98f207dc5a782951192023c00988cd1d1204342f7886c83ef07dc4588927011e) (ReplayFast.packedGroup 6 0x228417388fd12d61c4c77e81df0cf600245258a5526010a36139900705ce107445c85b9005a07fc12b828d00b60f0c64d8ec7181a0dd450b408b8e26022c28ac05b1199022e0458a2f155e077c3908abc83bf09cc80382e7083a22e42dc802d04ae077c2a8408b84e6401c173841d117216e4016825706a60f146ee87891dfa247404581de802b1c4c28a85d104e600b40ff8257083a401c45c85b905ce00543c48a2f157a1d6c3548c0d123a08640ef478984e6401c173841d117216e43cb802d04ae0d4c1e28ddd1dfa3c3423a805b1c7a11cc35f878914661f2c738401598a6005442b808e8a2b23bc3898273041e401c3fd84c90692211c2f8808f0a2a09cc80382e7083a22e42dc802d04ae0d4c55d8ad7078a016c6ee8f0f1df9145630a88ef0fc613243be83470a2a448c1a780808fc720cc4189123069d14060f782931e110dd633d8efc83270d2479284d90326079c1af8c7f00b20cfa149c4c90be201bc4f2427386a610741ba802b1ad207fc12b9007117216e40c282930eba1404139890d181a24dc1e288a10fc632141fe4a17a00e0d4c450805b0fc6380a4cbc45922810b761b183c302820ec450b427386a610741ba900705ba0ff405f8f210356116414988b9030a09cc6b488b106c60f0c65d83b1078a050406d89311282055c3388c39132e285e5868b05218e370a4cbc8a915762ccc2b9881d869223bc85b450186a610741ba88b9030a401c6b482570186140416e8f2107fa06ac33d8157128a24d440e4501818606142dc802b121a24dc40e429386a610741ba88b9030a00ac6b482930186140440ec3c501b5140620e88b9200e16e4021825706a624c449b8941121a3f2c16e8f2117120ff423a867b02ad0a4e20e8d69078a0d4c4509007011e1f8420e8375117206142dc8273005607fc12b829314ae303416e884307fa2e0405f87570eaa38da149c41d1172061480385b90056095c1a98fcb0a0109ce1a9841d06ea00ac6b48257200e22e41e285b9030a09cc0478a450fc21402139cf8503ff095c20e8353200e22e46da88f50b72207435481ff1ad20dd4015890d11fa24dc4b5827283ff207420e804310de36d447a88b9200e16e412b86a9005a23f44b581ff0cf6255c149880f06a622841e08d531dfd207620e80431172401c2dc88f504ae0d8c40e802d132e09dc1e182211d8e1c4c77e4997903a401c407841d117223d46da899685270a4c021886f200e203c47a841d1b6a22e440e8b651aa6265e4cb817b22be07fc0fe904712cd265e0169007101e107445c85b911ea36d412b8353121a23f435f894712ae25ac450821f03fe03240fe930a903b107445c90070b7223d46da825706a635a41ba83c500560614280c90d11fa24dc4b5889685271074021886f1172401c2dc88f51b6a095c1a986a916ca280c525890d11fa247449b896b1aa6077c6b4837504e70f1444b41df883a22e435490070b72095c1a98de9142d010e12b841d06a60d8c1f482730526401c45c85b914be241460883711d8e0b9c48688fd128e255c4b5804316662d846da81ff017e077c0ab867b149622841e082771db644b43aa8e2f16b9077e046845f024b3e54701404386a629a4139829314be241420e88b91d8e095c80385b918220b9c03689cd123a1c4c77e812514c62cfc3ad80431039049620e8273052622e45348a5f1d8e095c1a98905200e16e460882e70e263bf447e896b12ae243449b83711b6a203c44b81ff0cf6077c4508125078242147bb41ff883a0d4c1fd915f06123e520efc2730526401c5348a5f18220b9c20e88b91d8e0d4c48285b904ae243449b88fd12d60dc46da8897101e1c4c77e895700da265c33d88a1078207fc5f981530a0200ec0ef4bf3883a09cc1498a5f200e304417388b91d8e0d4c48285b904ae243449b88fd12d60dc46da889712ae0f043dd880f17b6256c3aa8f771e5e0cc472184b708ba048c7244a5fa00e0efc59f8b33101e3dda50bc6bf1141179642e8a16852729a414985e5142f216c5e580188bcb107413985e5249e22a45af429394d2239c14948bb96c2203c5ad45e594d2239c139841d11620d8c1f48db511760ea41e183b1078a2b8c58a8ac7091a07bc85b8bf309aa44a41a1914d08aa1c0400c819b0bca1d1245dc03104e610746da8b6f14c6286c608875b84ae107480388b90d521d6c150427394d200c412b841d06a6401c45c82731176297c4828c111d8e0a8450b8a4b0eb62d5a52fc8e306c60ea41e181410692214442980190922429252ad0070fc222a4047475b8b72095c20e83530eb637a4450427384e6295420e88b9200e16e4437825706a60efc65d88a1120a0dc47638a6117da07fc48e8c0d0a561d643f183fd017e240c4258a5a84e729541a982728eb71d6c4068dcc84e7211442582731679295620e88b90d3e29a44718a5516661bec32d8c5f10721d0c30a81b71845295620e88b9200e16e4534871304ae0d4c50b83bf1976241476382e71dfa24745258de8942f29a40e9c8e30df6196c0e9419389a647ec0c94a1191c63bb245dca690062095c20e83531b2229540478b6d14be285c5c18a111176304435386a9043624746f4884b2131295652a8a689423238c50883c503de2b12508c36307860ec41e2814116262b142468a109b2329a44548a5516bd29a66c88031083a))) (q (q (ReplayFast.packedGroup 6 0x4ba40e28a7306ea2a8c1a484d309b2104c0f388b71cba04321fdc1bb15260714539819314ee239c4168701202634d453f8009154d06ee0dd8fa8851b07145398653150e2a2c9d8810b2282307473481df8bda3c920ddc1c514e60f540c98a77035602ac05681bb15461d6c537865704ae29fc09584811df506ee05780b107f63e320d5c1c514e60ea40d58a9303be2a0c1e583b514de29ec14686510ca606ec543428d83be2a0c1da8a7b079629bc0d58a93015a02c43f8872883bf1e24551828d154e14040ef428d8f122a8c1468a770762140453d428d8f122a8c14683758f5a0dd20efca7b0762077a3adc7f10eb51e260c98a77076229ec1e28a6f0f121fc67778a8a8f1306ac549819314ee0f1453783b114f61d6e71881c514e6194c3ad87d5150d1d6e0e28a730ca6223c54342c98d463c8a0d5c3a9038a29cc0d58a7b07620ee41da8a7714de2a0c0f782c9218e116439088cd15551c86477863b0bf31244289c85100310b260e28a73019a2a1c55187b9010e0214041806100ba017c4538aa711560dd497441ab859206ac53743ad8fa230fa164c3a9059229dc1df8a83075a2a8c280cf7d07f7071453987ad0f42144a1d6c3a9059229dc1df8a83038a29cc04380850106018402e805f069223bc8638f09149e11642408f2508262aac53f850106a61f443e5872125d239c4547874b1c5a0fec34088ce859307142fc8a7283570f140d541c5838a0f0c0d54273801206aa106c78914ed07165458083010a017c043805d00c209cc73880af01561ea40e28285049629ec46586dd119a116412080ad1cd229bc106812b01ea0e9a106c083010a017c043805d00c209cc73880af01561ea40e28285049629ec46586dd04823acc10786510cb219143248a870a4214bc29981111a2e043c6158a9f059208320e2c1c51f5107ae32c8a871516187462f86fb239a308442981b71855071655581c514ee07ac1db83c9079a1d6a0f5c1c514ee07ac5518aab0106021402f808700ba01841398e710f5202bc05580ad050a09041258a7b1a262a0c25a8459073e0e9c1e980f514de44f40958657152507160f58aa31556020c042805f010e017403082731ce21ea405780ab078600241d6828514fe29ec1208497074e1f8c54188e5038a404a1d6c083010a017c043805d00c209cc73880af01560eb466d47e3884e44223c4c25714fd1d6e53d8a8314ea29ba139c05f010e0184042805d010609cc975819314ee1d6c55392671f111d6e0c98a770786017c0438061010a017404188a325d208643da8eb28bff1a7c2f3c08f1169154605780b110860ff643b8aa286eb02bc0588f8c851b22ac54b427390862a8c0f5c7bb1ef9077e4538a76835729dc0c9c8ad151505ee088919882eb14f43f84161a13a0cca045c1e71cb9022659780091601010e02186a90d4e23f2021c8b9116a10ac40c88fc802b0d0c0404009808602240048f0115cd002613b808b06ea022c13b8043011209cc0168257083a0d4c5bf8c39200e22e417385b9121a1afc4a388a1002a002400581fd0bfd049627b863c8117010c0ff8089173610741a9836311723d140bd8ec716fe0fec1e2931524ea116440e8aca8113022420e800711720d8c8078e2702ea0a342a84089883a001c45c835304ee02240bd8ec707f60ea41e28ba1077e11647278ab68113001c803841d117216e413982e7005a095c1a9890d0d7e251c450801508ea118452181df0012002c6914015883a22e41398e03193607f433d8008800f0054253841d06a622e404580070d5a05ec76383fb0752116472782dc800f401c20e88b90b7209cc173802d04ae0d4c486891d11fa251c4aa896b032605d413b86bf1142001c0ef8009001607f41fc83fd08ea055a004c273200e0b9c20e88b90b72095c01688fd12d624744aa890d128e0d4c10f8cd5260203240ab808d03560492003c00701120024529821f187233540b041938e260a341ba408b802a07fc5318d5303be022c0ff8b7b07d2010c1b18f79200e107445c85b904e60b9c016825706a62d8477e8185144e49f2045c1ff1aa6298c0ef8b6f07d2010c1b18f79200e107445c85b90d3e09cc1738015022a00b412b83531c0a243448e88fd0d7e24dc4b588a10116335444b927d0216179a045c95505ce087c005800f12550056139802d03fe095c20e8353002a298c5638d53200e22e40ef83c51bba3be417385b9121a24740458efc802b107400a817504ee064c0f58c3914a6077a0f5c41d117205d413b90070b7209cc173802d04ae0d4c55e8b67078a377477c890d123a022e045894712aa33543ad4193802a19c40c9875d115205d413b9007083a22e42dc827305ce00b412b835316b22aec0f58e05078a3be4150890d12aa251c3adc21f1a06348a0f5c41d15760f1477c808a83270054803808f0fc219c40ba8277083a22e42dc827305ce00b412b83530326370c1b88ec7121a23f435f893712d6228444b80c30115064e00a90070ff6107445c869f011e07ac0ba8721069209cc10783d5054e097408785e68117401c20e88b90b7209cc173802d03fe095c1a983c51bba243447e8efd181a251c4b582132602340c0ab401581160054389841d11620fa445c828d032615467638374832723bc1b183a91b86064c0a0437586a6095c139802d083a22e480385b90d7e) (ReplayFast.packedGroup 6 0xf60c48a5b007a442c517403d807a0f2c0c48a5b04ca1f1c9928a4b143a011c1cc8e010c92196c1468a52807b062452d8a4b00823444517803d146e04a66a191908083295c0c48a5b032a462c51b803d145e0f64612403d94ae0e5452387b3077e00ec01e8041051a19645298553025213dc06a8a4b0cb6229431e89f514cd06561ca8a470f6623240c48a5b094e292c01d8041021628bc1e5828d0cb2294c2aa85f30a7e04443218641114a065400c884f11e50fee3a0812f0c790e560c491bd14b50dd629b8e1285eb324464a41eb8f7207aa164c7cd0a6e199488142c191ce3bb417a429b8fca307a146c03b007a195c73541eb8a86194c71941c587b230ba0ddc6fd243506ae4548a56832722b451b418983261e6c0c44193808200fc1f6818994ae02c64548a4a81570efc50a4087859a0b140b2815b0b220202042c0a10146315c24d4083a1ae22d2030c80f16d1017e2ee91da80bb203c5ba4029800e00a401d896c800f2a2c02f806101060214043805d1f0e4ba400387b3150e1e6c54d80ab152614dc3cb86d70cba1b7488193b11c6102ae02f806101060214043805d1f0e4ba400387ad15461e6c54d87b3150e071453980ab154e02c4541834911de095c1af8aab192a1fec0f380ac8163017c0308083010a021c02e8f8725d2001c3d683fb154502ae02f806101060214043805d1f0e4ba400387b3150e1eb455181c514e623a400b8192800f02ac0e28a73048206ac02f806101060214043805d03124bac0588c3b1536097c1318789150606ec0038a7b03d611641c78395119e0d4407a86dd14ee0a6c32741eb9f5202ac0e28a730482017c0308083010a021c02e8f8725d2062497580b118762a6c12f82631efa2a8c0dd8ca7109a32544658bff0f321b742bd86750ad22a3a058cf7d15462aac02f806101060214043805d1f0e4ba40558241109602c20ddc05f00c2020c042808700ba3e1c97492eb015609040038a7b035629fc1ac8ce907262aac55280f51516317c4528a9321822a9a0c4c05f00c2020c042808700ba3e1c97480ab04821544058d1f71ce102be3d08870815b32a445b40ab95163b8c54581bb03d62a1c3d981c514e60a340558a6f07c202bc04380850106018402e805f0aa20b249758aa32076083c04f40ab951607ac5438659051a02bc2e68a93000e29ec0d580ab015a02c432d812d0256035407a8c5f0c9606243248aab0a4214fc37e84710a9e006453f84f7058218f2146c5cd152607ac5438a83051a29bc32c8a8b035602ac056812b0f1203d462f8aaa851b02bc2e68a930cc6001c53d828d08ce2aac106c6fb10c2476a0c4cc5f0c92312c55540af815e14040f58a87031219645378a8b0ca2020c042805f010e01740308e710b9a2a4c0e28a7307c207bc1ba8aa306923c2413989fd22b6111c1068aa684e71b1c7cd40af83d62a1c0c4865914de020c042805f010e01740308e710f4e1734549800714f602bc058827307f909f6473827c84e711640e28a73218e09cc541418983d62a1c041808500be021c02e80611ce21e9c2e68a93000e29ec3ad8aa303121f8c55585ef14fe1fc422c845b0e622a0a3f8c00714f61734549875b15461f8c55585ef14fe0d6437d81eb150e1e9c05880ab035615542908d5707211f8e3ad8aa303d62a1c3d387891506350c398c1eb03563e9427b8a87016202ac2aa85210b9a2a4c0038a7b038a29cc05690c7069223bc5378059025a0aa415680d5041e0f6c53b807708262a2c26b865b0c8a1cc431e41898106021402f808700ba0184738875b154607ac54387a7016202ac0d585550a421734549800714f6071453980ad0fa24ba40c48a8b0dba1bec32d8aab0c9603d446b88cf02562a0c22c90c714dd1d6e0f58a870f4e3df22e6c1eb150e194c71886dd1f1206260f58a87035602ac05680b10f66155454585210c8a197c0c4864e83d707ac54d81c5182e29ca164c7ad1ef9095e30e88530e020d7c1a488510032079c5fa806f0e8907ae0f58a830eb62a4c3c48aa51556095c0d580af015a12d422c8a8b0592195c53788530b990b2654992e105921b747df8aa68f13001c53d81ab08ce4e9a3adca8307f6095a2f7c8e310a6214441743fb800e29ec0d580af015a12d4139c45908ce44f4555425786ea2a8a0f5c0af016207ac12b8aa283d73ea40e28a73071629bc1398a7f0efe06ac05580ad0bde03d4095865107f62a4c477835f0c3a07ac3fd8aab1f5e22d22f7c0ad016217bc54983fb0e521b747438a8a8bdf071453987d511de18743308c1b22022a2c55585ef11961b74822438b86920e2a139cfa704e62a9a00bc01706bd14061468a8287f7071453983490ca6195c5438a6f07170f848024375815e02c412b428d83564e9a12bc7a110ed026e04d8080837722945534007800e064e541819314ee06ac3f18fa8800f001c549828d038a29cc1ea819314ee06ac05580ad1f4e2a9c12b8a7f071641cc0c4c0f50311001e0e28a7307aa06ec5538375032629dc240848d14fe001c55541bb914606ea1bac1c514e60e841cf8099022209845129271151506ee02f806101060214043805d25d20fec55581bb15260dd4792848b0be22fbc322865b15150dd602f806101060214043805d25d2071453983d51f4e2a9c1ba850111de2a8a280c05f00c2020c042808700ba)) (q (ReplayFast.packedGroup 6 0x4c609781ef115a199430b8c21026237643a04131a3aa04bc0f786171842199406685c911561f649218640825f22b445381a7025e104c2b988b916c504be0d388a70cca475406683dd025e04d41bf81450a4214dc297853301c222ac116813d0262192411c823d05461c3c320423d80321c44472863a847301fc75688f10e1e4d9a116d36703c604240a4414587ba04d41bf812f00fe22b44538665019a126c322864b026205142a788ab216a08b48d18394845b3ab446988f0828b140c8f08570826b04bc03f80cd1996083c116820904720df4097807d034e229c33288ad23aa06ec06683dd028a007c0b8840f0bba123c429823f06b208f4321917b0cca454c3ec813513321344025832316ba0a1c5718ae5014e2b7211ec6651312192c8a9852116ba08f442e9098847b226c6698ad6828b078c084814484730824116812f00fa069c456866523aa03343228be1218a2f04290801f0032103c32085210472226c56b8fd116b908e611e885d0f2108d6428828282e317c4388412f834e199411a8171025e0cec11c81e30e2217347104239825e1994325833b025e069c11a8171115a199406683dd02121c4471085e3026215bc1bf823907ba0dfc0d3807b05e60bb46b984d1081e4a0219dc551025f069c11a8171114e19948ea80cd07ba148429b852f0a660cec1fe81e901021924097813904520dfa1fec3dd1156190432481090032120c26a84d1068223c219dc3dd0e22190c0f181c7028a135426880e71b1a23c20b8c665115a0f741fe870d0bba1c3c247855303d2020419d84d311ca188c09a852f0c8627140b88565027a15e4455851c8acb0dfc11480d2826b199432581351331154e2ee848f0e1a199445680cd07ba135426888e50676188c04080e7028a0dfc321856f047322ac514823887fb199445680cd07ba19145f085d30c9214cc00c88ab10a6123c28e86230af204d4268833b201908d633280cd046a07a40f180810aa6159432283fd0a660a0a2b2c1e901020f742ee833b091e234c269455383c6069c4538665019a0f742a9803511e20ff436e8711119e14cc22c849b05e6134a1fec5510a6e0ff22a9c1e3034e475406683dd0f921f3c1a3888109a6154c38880190aa2120c29086408aa714cc2f88550893716441bf4235914e19941ee82350a5e14cc2b2854f0292052c08480e70032020419d822909a2136c46c848f111a23c211ac8a7115a199432283dd0dba08d42ee848f11a613521fec8ab0fb108d611a839508b22ea21cac4d5112a134211ac03511e20e520d3c3dd046a069c223866503620ff42a98019115a191436e849b0682134422c80311751154e332923087fb0424383864c836300c48ea80cd0a4214dc45586410362154a0d3c235114e00c433291d5019a0f7403f81a711e2126c756843707fa148429b85748a9f038409c814487fb01f4326927f21b626d20d3c07f0cca0f740d386190a9e10dc0d883fd0aa645142b785c921cd153e5dd8619034e00c433291d5019a0f742a781450ad215bc2908575915619022b4c07d21b616f42e4869a8a9f18640d380310cca22ac32085210ade16f42e492d2847b2c9c5928c4315a108d645380310cca4754066854f034e15a42ba85210a6e08d409788ab22a636143248fed047d08d629b8521034e15a40f4803123aa03341ee823d088e02041bf82350c8308fc8a98bc71b0908f629b8521034e15a40f4866523aa033430c86410dba192409a823d0b7a17249354641806222ac11f91531a6e36122bac1a70ad219942ba86190aee173609a864a8aeb07a433288ad07ba111c36d80810b9a0dfc114864b026a436c09c8e170ae917363328591825e192a2b4c1e30aa615a48a285508ad310dc06683dd09060c6420482bd05960b1c3768cfd01e204f48f14553886e14bc299801909060c6420482c701e1153e24d854f0aa31994322454f914e00c445685370a0322ac515449ba28a1b7401888a711e222b48ea83dd093600c441e8034893710dc461430f91ca00c41ee843718aa121c24d891909a6078c1a3816f003e038467e42eb861e0baa24dc437205d06a61fc83ff02f206a21fec48308120c3c26841bb915a06ea1ccc6170d6e1d020ddd20303750e5663b84d4831319b40c441eb9a4e3ab20ddc0cd115a2b5a0d5c1ef07ba1d0c0dd8ecd0df2185c00c84472469064e47386fb0e85062630e91f91b4602c637c86fd00310106421808e807f14dc137403d83de40da01dca4b115a00fc1d4803b007a290c0c48a5b146e0f0c1d88a3314761f3413291a8807f02c401f8041146500fe0d5803f146d00ee52581931f3a299c01e8a430312296c0f58a33073200ec531803d148607ac519818914b60ec48d58a3a83d70f0c52387bf149622a47bf403b8076291a0d5cf9d14ce00f452181890732296a01dca4b0326292c0d58f9d14ce07ac529803d1486062452d803b14660e541ccc009147e00cc50a43959496196c01e8a4307620f1451d897f145d00ee10c803a851b1be4614428390a600620cac08f1b5500ee1e1803a81571ee466f403d949600f40c9403f915a292a01ec0ab007a29ac01f8a53032a28bc1e5828c832b062452d8a4b0cbe218402f403f807a29ac0c48a5b149646dc62f403d949600f451983c91152010201dc03f00761efc14140419496295c3da8f7f0325) (ReplayFast.packedGroup 6 0x21bc0048cbb06e22dc40318e9516e6214c585845b1af2025482b84b11d7609e483080bd12eb03f419a8975127d214e42985dd15573efc428849c954f41d455e4aa580622c84551c4871f752a7e5c8803116d52a6e11e8833130222d42194a9796c632845994a93873a410a548c7c50a6e0444087850726ba13d2547c2270f8e43ba545c2cb003111fe049847e950f218438049dba60607aa2f1c6a31a290b5e4ed8ba50b060b5a281cd870e4622d445c85030b66178a541c85110a600642ee92548adb4a4c2b64a7f9406172253dc25108c60e3a53bc465034612ca537c4b1034a12da535d0a90f0e08b40fd904691ff198447f492987921eec1988a6b07920cc453987bb14de30544948ef11fb633b40f588b3129612dc0d281dd14ee26b403a85d70616299c3034a7787920cc43dd8a7319da22cc25b81a514de305477881eb129624a40ee81cb23122d7c0dd8fdb1162232c5b285f30ae61a7c37d874110aa19845ae8b450bf60134779833a94e710ac99a4a6f902a3062535c4b1116633b20c9c66303de064a533c3cd1d450d360f783d3086e120426a88ef069923fe29b87c919ca363c087864a8e2b0ed41a8837120ae357447f822d017a1c52531c3b508ce320446b4a5f84ee454c52f8b81137e16e41dd82190d3e284c213881b06de3f541bb835506ae1dac06a818509ee08b45ae863d073213e432e8b4c94bf2e0452f821907763f547f94a5f884e26fe9a78b8e8d6701b44df86b294bb22a45ae4a5b90ba17722fcc48f0bf1295e1a88fa094ab024c4bb44cf87c2133a529c3cf0c3618547928d94949f0d24816489189a2224426a4a4b8f3641f482a8c0e8feb1aac3fa4391817a0e42523c2cb24950c5603f831483cb07940838148948b006430a86f921bd290e0108138947f24ec36f86e306fa03f47d04a3b90c21772317cdab117232843179248946f10842b44a3382ca102a517c4ff0ed528a6303806d135d17b62f683a3038e0eca512cf8b09a928864b2837c8a0306346b944918a02288214fc491053d285e59f83b51629051e55e8b21078a32fa071c0e30272051a074c0e90acd285636b85370e0e1fca4fac89d06aa0d5c3b58011212d257e0478bc28acf0f842b34921901e2f92306c009047d143e3a58cf48a0b08e44bb41b5836a06f40a44313884e0ddc7ea80d50ed613dc4af42d793b64c5c74c887305ae39b2081c05507b2040c00c8261055a0cf418981331fc90bce0838bb2820701541ec850f0102353c28282f304ba040c49042f385560bcc156450f8a1e18342bc49e58cc60f4c29a49cb8a66006214ac7d50529271667f8f548b3b01fc1a382c50b3a49824e0c4851cb926d66f88732934f13cc29c935893330d6461382528287079487b81428ff327f475c43c78dae19f43e4884d17d504b60ec83c70ff24614096471d8e3a2b224bfc1c721d525b64d081ba925f26141be439b8736034a48fc9350459127624e89ca923b074439646758cb62df2002c7a1000a424c465400591961e8448e88cd03660bb44d4837d13b64c5c45b88b5030e0b6c2d5867503d600142c2491d90e60c0c61d490da13a21ca485caef200e2c72483c0a507aa3c946554897912e0062481c215085a01da47ecfb1063123ee2da88d891ef0b9446cc1870ac9234e04788b6912f125492e489595f60ec45894893971247dc5c8480b901a202c0dd488f8d161a1c2e486a5045922361cc83589103366c5ae483d872a06ea021c33b0375001e00380428d7f001c35f4833800e3032417c0071c5520760038fbc807700ec00388f685af00ec00382d68fe300ec00390488e5f00ec003872e89f7001c01d84fa824300ec00381208fc7001c01d907e8fb300ec00389a685bf001c16f46d5800e1b520fac00703e91bbe01d80070ddd1e46003803b1db116ee01d80070b751e26003803b152101260038048864b00ec00383248e17001c01d870a8ee7001c3b943618076001c1b0475b800e4a62150c00705411cce0038bd88e63001c73b472d8076001c52e4711800e00ec449470d800e40521b3c00706cd084601d82108ddb001c01d89c08c83001c01d939888db001c23641538076001c0a9463b80763faa311c03b000e3a2a30cc00700763c722f1c007229d174e003803b2275173601d80071c51172601d8e788b7b001c6dd4075807601d22c8c0071f8515d601d80071b9515be01d8ec28ad3001c01d8e3c8acb001c77e45538076001c75e455180763caa28ec03b1c39140e01d8f1e8a0300ec48540118076004224dc03b120d106601d8bdc87fb00ec0038e46873300ec4814395807623ea1bec03b000e2eda1acc03b000e34f219dc007007635b2176c03b000e24ba141c03b000e247a049c03b000e024a11ec007121908e600388fc80db001c036422d800e24720f5c00717b506ee0038cb48363001c5de41ab95be2b747e08ae2834f4dac7378adc8027004c45a41458faa15ba09ec8b50b96203c6dc4131978e2c7a097c12f115a376429b8550825f04bc0f7866502621bc41cc844703621062098c12f114e0f740c48131086e069c47388ad0a0104c609788a7115a19948ea81bb019a04c4223813d028a22ac0d388e716ca4c143208df91c81069e45381ef0cca22b406683dd03d606aa0a2c6650e5a1ccc0d5413da3aa22b409781ef18422c7c09acbc716c9)))) (q (q (q (ReplayFast.packedGroup 6 0x2cd40068b4716ae1d743d9858d021a021c4568af3178a0c064218b6e810f163404d8b3505e600345a387b313c612e45908713140e2dac3a58979186a47447e08087082622e4180856508d606141be833b134625bc3678cf115e610fc5ab871301362cd42c68b6b140e021c20988b913c625e42b28173116222b422b40878b1a2dac7e08b6f05e600345a387b312f2026c59a89e309722c843ae810d16ae1c4c5038947117222dc34f83010aca1fec22c81731b8e102c20482c5010e020430d85cf0a12059472e487586623a3c10c8d4d219112e604d8b3516ae051c28043019bda29e48d08564801b2d5c04d887516d600341808b6f097221f45b944b981da12e45b888e31d1a1a7c04d8b3510fe22e2180c301111123de69c878a91131e8433380ed1a8d21f644488cc801b21d45b58b570e2600345b787a117522da43a588f7114a21f45b848f796d22dac5b787a101362cd41c088a516e2203c7e080cf16e639347f08d9323ee067c05b8998860b41ac8fb400d96ae09e40768b5709722dc4179809b10de0e0443a8b6b0cce150c59a8713140e1e6c3a588f7116e22e440d88190d3e15947468a79030229cc471830516e619dc235846106b2024c4c9897713c2003410c8500801b0c4c3b584ff001a003c49184e491ef026c0768b5709722dc459a887f884e140243ec75d140e2fbc5b6410d96d2026c59a871313c62da45038b6d021a179c66a88fb1b3d21d65ab80ed0dad1b3e45c897913c61abc19a8a728b3b06142dc82e70ac914064568af2869f315c0afc501082103b663986fb16e5026e1a78b6f0b3a2dac04d8b730bee2bcc25386cf16d2057c07685e516d903b636487a11ea61ff466787e710e6393406780ed206120d64c5847c8d9f026c5b985f715e6228c5b8800915491676608809b982e2dc42ce834f01362dba2cec34f16de17dc57984a70e2622d447a88b7085e21d21a7c5f715e61c4c50388ef0b3a1fec43e86cf16e22a1c34f88350e8a0d3c0f388f7140a20c464a8b6d16d222dc5b589791052236241ac6dd11962ab45b946cf90fa21fc4778835128627f436781ed09ae1d1419081c719cd2a1e652859c91ef16740f681e710623254606459d950e1a7c60b8b7111ee2d1c1af861d11de17dc579800916422d5c8918347087222d444c87cf0b3a023a543cc1716e217dc5798009164223dc5a3861d11de19847d68a8691ef2a6c47b858c97e323bc6ea87f891ef2da43d9871317e22dcc4658c2316d6210c47b4c23919a06cc3d9874b23a219dc3764bf1909621145b58bf116d92a6e47785f715e62a6c3cb87bf0f4e2b645b583491146325444c8b7109d62eca54dca9b1d050eb61a483ac982b390482580f703612a6e54d8b6d11de17dc5798bf116d6212c3e18c9516e6079c46586dd00122c84275874511320d1c60a4bf18ea617dc579871300122c8461d87850a4a2a1c46588cd03660c2c3764a9b8eba23bc43785f715e6129c50387e11146211472e8b7116e6079c46586dd00122c8424284eb0e8a1a7c45c8413085e10b454d84d509ae16941a4834717e2020260fc7a922ca1d4c33b8d61119a232c0d9812092db23343acc3090eb123de47b8b6c8b2f3ff446c458d982e2dc204dc80f1835021e16582c5010e00642c68597013521d650388cb119a307c0f5896d135a024484e8874983f21bc2d88b5710e222a42e0496d836606ec0f5833b12e201d49068f8302c11d663f487eb0eb216ac2ec896d0b09307678b812698372ea45b4401591da27f461b84d303da005260cc8ed118e1d140f6882a8893120c2244c17914a2d5a60ad12316ad30465e58b7291ef1d345b48e57140e2db42f38cd511ee40ea606cb690f362daa5fac34907b6134a5f9c2e505c2379a5f7c5e72076348447b8cd4979721845e58beb90be00625eec2e51a421592179c5f705e52a4e8c88a9323152f6e0bf872a97b3275c90c4bc18e9619dc3f14bbd8d3e173a179cbbd15e5040e33580e90206078c17943698ed20da445b4bbd878a2af41d88b0b077e2cd41d4907317652ede0588f64976700245904ba186923c22543c5ef16e526f6232837c8d63203c5e186b086b702dc1ad838e92eb16c446c44b18962251e21386b18bee2bca258c4b115e622b46ff8b668bef22b45ab44b18e961e843b4874b16ce10b421787a1140e033c2588cdd06cd12c67f987331cae0d9a197c8731e0e1cca180c74b04f322a45b441a18a021022068c8df210203440abca8711b5051e25383e900122dc40ab84591ed22dcc6d88353082a09e41f484a702ae116c5858bb308ba117c1df83710012281c5b38301095a0cc41978ad9034212c4302851d168e42240a344b1896221c20d0cb670ca60682258ca070e56420c0c2823d137a1ac2180c27917662d9c0ab845d08be32ec1df8353082a0dc413c84b702fa281c18082e710e50c0628e887683432d1c5b3865721122af20abc415077e12cc1a9837102fa09e472184b120ae32ec50383f919ee07f40d080bf0602304c0ab8945128e255411e8283043e17dc05a427984f235145b9427996de0fa413c86dd17421bec5b3427996de10541a983bf176e2ef4585845b14ee32ec1b88d79012a415c258906104f202f408b8974977b2aac0048b70976f00245b88cbd15562c2a5d9c86f0b822ea64548b5697432c8420a83bf06a6) (ReplayFast.packedGroup 6 0x1d2c3b483511fe6084c10d88a11b8a29ec31585c9083225144b9822d066a1a849d085a9198228fc0aa8686829b377c2e440b3829a047c24b8031040e48f410581a102e60ac47ba81f90062125c0a6820b034220f408f8207247a059c059815f2425059e08f81f9115e05341058207236e219c2f8816b11f2059a0afc031001a02cc0af87010eed07e60188497029a082c0d0883d153a047c103923d088222b41e88b6303f222d2105c031029a125c052828a840f0a840a6885125c505360a6884b029a125c1d3826d1b164974132811f07d200c4006923d0c66082c0b3879310be00640b2820711ce4ddc45a924f0d521a9c2098fd305a201fc2d084f509ee0c141b188ad04622d845ad8d9315ad0c1687e9248840f082c0b3811f029a125c1d38265247a00c4006820711f1082e0a68497074e09b42ee42078882484c0ac8dab1f3d053624b83a70482047c018800d040e082c12e814c840f0a8408f8d6f092e0e841d3824104e238d410383d1247a1dc4503924f082649247e991f705621fa45c542a18142029424b803122720a2e18d834e837b35bc3f48ae117063fcc57d41a1a4ba06f40d042079c6a17bc24b83a107a20e9c132811f006200341038209811e2032103cb87060a2e3a0afcdab02b1053628487710bde35bc8a98787171e06545bb411f840e3f4c24b811f074e0c5c1048c4f17ee0534150826520f6057a0a6c8a9040e3f4c1588f51029a081c24b811f074e3f4c18b83ef17d5081e24b811f074e081c105831708064972103c207092e047c1d3828b0a7609943b88dcf00310a2e103811f092e0e9c01883ef0a120a2c052885f04e10fbe1f787708517125c89c4207892e10440c6811f074e00c4418828b098e0a842ee80231b16081c28490770efa028c32786490ab61502263c11f092e0c7c1d342a1909609c2145c18d1062125c1d083a70a76099483d828b02bf1df42ee86490c9e156c4288bfc823f125c018811f02be102208fc11f092e00c418d81bc83f32d8456b8929166506f692e82d100f635ca08fc497006205cc163811e82e747f4284411f8562047c2f78f51236e05ac0a6cb5f16c21ffc7ee411f8062125c41e8a9d075207e47a885dd02ce06f4088810b0032214447c8441098e047c0a68d7302e622a44d9803121a200340008b5f252222e421688b5193e0a845c685c90a56251c34441bd909645ec47c81bd18f5281e24b83a704824004428885f18de2e3a284c4090a1210424a3c3570af924b606f80d292470f2c565491d944a136243eca3b10f91bbe37286ee921f00c400648fb83ae2472447c88f0d421a1a104c209179923766c19038912f288415b430792d60c1a118cad313f62cfc1188ef10e1918be6db862f167120f6105815f189d20366d588b715ea109c59b47eb8146028444b457d8b0615f441e47198d161c6434445f7877e400a2e0c96313420adc81887ea828f08647f98d5506de01860c186d4801b018459a85f715e6305c5b88ca100c22cd460b8b7117522da40a3800d16ce281c35588cd13c611a432088ca8b1b109c65088b70d5a1aac40688cd03d62a8423488888403094c100800f19890e6e2128ccd227e03fa09fc10b1cce193c29e8d0b1c9e0e9c6c5813f0736059450c4501a10641921c8c0c1072112e62308c8100c5115e3dd8286828f2d5c0a3850086cf16bc27f4011802224b20a3c1470b1905c646e8a82828f2dcc0b8814716da018459a88a916d22f144228b6e86030d5c1cc41718fc2018459a8427116205c448788b682e322a40a3c8b1001a01840a38b3480c300345b385f715e601845b58c1716e20c045b6817116e6212c5b787ff11ea02ac6ff88a916d233bc2e084b90e9a0d9a0b8cc1716e20c045b685f715e601845b5817100122c84464845716de23ec6f588cd161611640198ad924ce2da43e18c9518ca04446c5879891f700345b38c1716e201845b585f715e60c047028a0716da1fd43ba88c908ae2dbc0f58889033e3252444c8cb0dca0df2180c06116d6215422b83008e1f08649cd4457982e2dc40068b671e8e01845b5800d11122d9c5b986e7182e2dc42fb8af311ea101c70280091642281c0f5837d1bd62c2c019907515b22af422b8c1a82e305c4639870f16e522264658b7282e300340b8806114762daa43fcd571ab921f6470886110be3c62258c8571e4a4282199c85708910bce3c3878b0eaa14a2030c0610b1909e6981833280c317dc5798bb3001a0bcc2fb8af316ce281c030827916e638142038ba916d234147e587e303d61b9c6f99079135a233c5858459035e12c4394860920ea2af40958549009a35f46af8ad88d9f0c2c09044b1801a2d9c32b8aa684f31b3c030cb5704f2018445b427980c209e400684b080c322a403047ab81ee188a367c23516dd12c62588a98846b1f944728db304691ac64708d748b3b092c3d583b70a460e541ae80fb072515ce7e487e28a13063400f44b996d22db40478d9e88af3f2c10c81bb0fba18ec87441478ae63282086c86110be0fbc00c40ed913a0d541ab909f0b761e1204dc08f21290036076809b166a1c4c5038b57021a00345b985f715e6305c5b88427028e2c8422b8b6f11c6059c585807706a2328445b859d06e1115e04d8b35182e2dc45ab86b104f1043604d8b35077e1402043c65918a100365ab82790136)) (q (ReplayFast.packedGroup 6 0x3c4208495185624564204494d8dc2140a484c57b0551230e240840922ae230c2698c4f26811e7e36180808d1f05bc00f80e08a371944733413791d6229c21e887b202e102c36286c313ba05a434780810a3648dc1a3801901e2134c26b853903e604dc327478d86fa26143a68bf9198a003c2738d170f1a1e7c4cc48fb827e042c96487be91bf05a4205487b91d64d5a3dfc7070e0600623dec1111a591e4e2e4822c83a3075c0e880428e7b1cf402f88a70f2622b445d4793939e017a39ec05f108a023c456885316c5167687f90088b0727c457187bf16a1055e46f81568a8b26345b0452590be127222fd05d1591017e065887b1dc2240422f875d0a4a2bec038820f1fc60e4457a86fb08be1eb448080cb1e9a2bc462f865b0c8a21848db879310e6017c19193068a4b2154065445f8eba21bc06588551fe1100e084917a87231c4c1c8890f1d92081c57f80cb10aa4a421c8caf112021c4c422890f114a2bfc454820886bb3b2410341518c0a194c64c8909204e07440a841fb8a52266c4cf8419049a0bb2065cec90195054619d86d519b903ee3298605193219cc39540318196237c01885a720d1032e3418af70062211457e8aff101e24045768af90f3621ac4f7890f1a3a2f4c35186a70d52081c0678af10ece22dc72692f1085207ac0dd837d019603ec29a859d02d62ba207dc68315f22bdc3cd8031108a2bf457f880f121e34745788207016e35f429086fb1ce9032e1168993071213fc007853480631a0c57b890115da243c01880cb1d922bfc39e808f11f5032e57d8af915ee1e6c43589ef15fa3fc48fb8bd303f6033c0328fb9180a2e94676821d0b0625444ac896306760e5412982b702a2117c315835d072203ec06540318a8a2bbc4808aed08062e8c29280308a8b253434189010a8a05c43de8afe8a8b2bec57c8af70f362bf47f888711a2e151466745258796237c292494d92021a0c57b8ec90e7b2bec39e8afe928f1d4c87c48fb916a17bc1034525a24e2ac2194c6050ca63f6c43888770652251c29289090dc60d6448a894d11f607647838ef4929b1cac84186a50e59251e302887706524c0c7ed86530aaa15347838f2d19321cac37186df0d4a00a2484c6050e52396447d49019202242411a8afc925b0ce48638e2484fb07bc331827c92533894473848f067a220a484caf50d062bdc4878ec91b6e2bfa480c5a71f75220e1d48ff7067121461b183c514620024564483d8f92187a406c26b0c3d1f9643985b310ed1ef648788451506238c10447a387b2006218eca95063a2eb23c8caed02ce2e8c71383c5062e2ada3bbc6b5055103b63d180ec80cb019c0324311879e0c42001c35500051d6e3568e5a8e6b14f44d346d9a62a1cd2002c7ff0009034624b80d08da301ec97e46718ce21b6200fc671003d05be338816e8d3719c436845a38ce2168a006c69b00191a5e34b800c8e77448400640f181e200322cac59500191af635e800c8d8b1b1400646918d2200320aec15d00191a3e347800c82c7058c006416982d20032361c6c300191c1e383800c8def1bdc00646f38de60032378c6f100191aee35d800c8d731ae400646b78d6e003235ac6b5001916662cc800c8e071c0c006458b8b1600322cdc59b0019164e2c9800c85bf008c29e826e83eb00b4535406580ca0b7a001c00303e91ce60778d9c89f7311c27d47119a0a1c4235fc41f146d189e50a8e54877b0ef43de45e18bc2189a34ec3bf1db9066e0cd8f288d33378c6c246958f7e299a043c3cd010d19ae3df8faa85bb0efc16e429987a63432042c29901090a561e982948b5f1ce439d45a1942224022adc02d0f2114ee4768ee685fb1f4c17e422f8f9a08ba29ac02d0eb5122624490f081a317bc06840e98cd603a2295c7cd21d90a6e472829a87570eac8534509805a1afa12bc8e504ad141e0508b4e898f0f3c99041c5838a242200bc8ed002d11061ed888287df198c29a43d98cc244321e0c2e7078106062838ee482cf389c5d183a907de0efc1e28ab702ce42cc59d416787b206041f783bf02ce232c3f28b4282cf0f640c083ef077e2e8c2208b411556059a220c3d903020fbc1df8ba31162002458d8167108a02ca1ecc3ef077e0f1455b83d9174506061f783bf078a2adc5d1818107b31b747348b3285531a54006418197460fbc1df83c5156e100c5988b3f166e181432987a71c4e32640e581810a4215540258cf90cbe2cca0d2c699001906061f783bf08062cc459b8b3f0ca61e9c64c8e2704ee0f144fd8d15030211040d28ab717460f6415444418c0a076c4a5894d122a013c2ab85af13b5100e1f783bf078a2adc713908917450fbe7138ba315da0f2c55885a722810f667138ba304c2042c32791c7228a4c54633800c869f1a7400643179eca02c413082a880632bb41e58ab1174600c4182cf650dba1bec0b3c8cb262900c6018800d15ea0c145d181671a924c520b3c0b302cd00c657d8aed07962ac48118e27174600c498a810b20e2422457787a71ba6345a182caff077e2d02154c10b07b20e8a150c7a10f0d0a2e08591c484db04e44964231873e0f3c1ea822084170aa41f08058803b3dac244801c840f2bfc3518af483f32ddc5c786a3253906864d9908923cd05ce5968a51170d059e018800d25e230e45918a6915e9057e1da879b228e) (ReplayFast.packedGroup 6 0x3414356841308aa13e42478a05112a40ec1728535045a002c4958d3a891f07a42d3889088ab1d9c3b7875105ca14d217cd103008a1922156c349128623ac15642af80aa1f5485d82f9055d113e37c8c0080df01bc65b8e25002a0ec402f8b01031622144668383059235ac57c406f823a4dec00a83b1196e1fec0558af500de19a49bc406f87522e8c712818b196e00541d8805f16021fec9bd80ab15ea07bc03788cb119a2f1c36e845915d61d042e3884122b62492037c06f1ede233422c8924889b0b8439981611cae13f44b887510d821dba17ec10913a10bde30287b90e262bfc4788879064629c216ec59905510ab622784ce8557213c00c429f8102058c34b41c38bc6232c52c40978b32013e37982a8802b062c00a40218cc6363a00ac01526f60ce45d183a9110a1ecc0278097196e070c0f7802108b2135426888ed0646374458b429381620a342b140218042233493a41c3812e32dc00a937b110a1ecc586811d1ab62c5a0cbc6e70dca21dc981909d14aa0582010c0210303060458b4021921e025c65b804f110a0ce45748ba3075222c46db8b0d03de239c26a8487004210745814097809e0ce47128ba307520d2404b8b1911ca0a7c269848f0a25025e04b8ba306720ea40278e250692065c4118b1703c639742f383390752013c5d18e2506923c24586819710462c5c35188851a0a27cc5748fcb1c0a06ec4bd8009094e397446688cb112a271c0d9875908f506d62c982a8832f0ce41d4804f1746389434f809703c6350c5da8b171cba179a04bc3a9009e2e8c71283491a861342027c88515d20ce45d18413012e013c58a8197161a0b740f781b524ea070c58b8d2503de31dc36e8ca28387113c21e89430d9a4a041908e4517e106d62fc8ba2832f04740cb404f812e104c00a937b110a1ecc57483c51c4a09dc5d1886f0fae1dfc0da8b0d0ca61814010843d1aee2c0c43e9275080e340c7bd833b06b224441fa804f0aae1554272852c836b025c00a886f0fae2e8c0da89fd089a1b345e59275174623b419c81ef002a389433181c320361d0c30780190dba0cf463b8882836b104c0108884812f104c4428097110a04747128ba306922ba419c8b17032e2c3416e81ef11de0a4c22482aa832f2c5c2098ae91746335444a800911722c0c34f86a322b6052e2c9800d01d305a472e4097996e0474010cda5162d005619c8e2505ee025c22a8cb706720054586802124ea052c4428d490672389402a8ba3075219940da80e9032e159a0dac10903c628240da87070391052e3bf875d0295025e22a8021067238941648cb71746025c0f181e9162203a40a5c18125e50476452937881d31e8419c86651c4a01545d183a90fa60bf47728d4f0a42006419e811d0559025e22a80210ac2184497980e90672389402a8ba3075219943bd814b114a025c52140e98672389430882c900420ce400a8b0d174638940748455196e221402a83a916224bcc5248a390d8a1484332814b1392003422990cd0ae1184619c8ba31c4a115465b805507521f4c45f8561162203ac3d0832310ee17cc332877b0aee04244e5456186720b2471244ef91522c2222acba31c4a0ce4117c38b0faa0d2418f80eb109a08ba155c0091605008619c8e25174600841a4838b11ca0a7c8c14275910a062e45493788043008419c4181914a2c2206fc071228e084c10d80cf05ad00869bc88a5121e00545868cb7162e1a8c9bc88a91a3a221200ace2500aa2e8c1d481ef0cda25fc06f814b0042185c00a81811632239c44184d50686065c8ad84548303037c308897f0042389402a8ba30cda300c0f783a91192060416481091622006419e818a830338945d183a912fe008406f8617002a184402a866d18064764131825b25e6060409c40df867225fc0108e2500aa2e8c3368c0303de0ea4155927501be09d419e826304b61364588813911da48ac0c0c52f030109d6058866d00aa07bc0a5903f0e8e066447682c904ea4bcc454809681bf037c17bc2c916210aae19c8ba312521c0488340df8cda01540f7814b03160d0c0e1922b0fa614442bb82ab0af2020411384ef01bd070e4768a0d0e91062e15684d90fa623b491540218cda0ea47128055174607bc0a58c0303860b24588818b0ac230842bb8571004249d43e986f9016248ac1d9833d11da47c417b45619c4a2e8c1d486170c2200646e0833d24ea0ecc17bc2ad054a1f4c17b922b11da2372010c66d00aa40fc2bb8571033218dc3e9802117f5062e71280550cda0ea45d181ef1806070c1648b110a5e14cc321813900320ecc6e0833d031649d415682270ac248ac476874692ff0ce47128ba3125a330c51a897f071529ae0b1800c94d3438446543c386c60f0c0a04a6790a222d457f41ff972607fc5944a51962e02cc5964a3f8d720aa251dd35125c60e8224ec49d1b6128de0788696944b1adc35d8080875b23bc1d64a2182d21bdc34b4a158c2a1bcc3a24a1182ca0722503c61d1a8127c63e888ef0692079c61f8cae89e7111c30d90de831b1bc41548697031a436c64b864f09e6356429f859e84df09bc8d98111098d276e1a786970b7e36a24acc01926920c6c4ac49cf98ca1c1c64a49a784ca35fa105c79924ba14f4708409f8692082c04f49518f7e1a5a44bc309112d16962d289511d411e7e362879e92b3))) (q (q (ReplayFast.packedGroup 6 0x41c64a47298e52229c4528a0316be2d6c5998af10e9a0efc466845908d611a447f8b450f6620a401d87d315ae407c7f99091100e06ec212836f06023c2c1ac47d384ca3a7a394c72919291cbe39486b9128623140b183190e5e1a5a3dcc9d911991e764528b65114a2ccc584846725291e468878af68f0f23a435c86f10c2e1a5c7328d590c22193c3318d508ef72c2449c8b328eb3208447486b90296426a3a4cb5f0e9a2d6a394c6b914411c261da8b1881db228c07646cfa26e2c545718f5d17191a868a08493176d167e2cf81a481db03b435088a7060b0c142ab46a18d4203b645280ed1665110e1f484431e162334465869183661b3a076c8a501da2d92308c6f10c8905ee0bd88590161170e378864881db18440768691179e19846a288cb0dba05ec69c870882f705ec2e14611914a2d94348844301da1d1c4528f590e5218445ad8381213e3c2c4db8543114e12ac1ac83f5184e22045ae8af1054228e42dd8fc71a0e080a394c691114e18446a187288c23229430847478cc21e5c5cf85371a551c0625a8baf0965187e132861e8b9f1f9438043bb877608647e282591c35094e2c985ce8407080c12945bb8676051c4cc80b70b76418a397c6f300311a464528637114a2d9445280ed114e1a441f48b61173e163a348c3e90d221514319858f24251a4629b86611e9a3e4c3e686fd0162363c3259329021e0c6c81a84108a5b3f14414852c8b1f163c5af461192722c22221c6b90d221bc434b82dd08860b140b4801906421022076c8a516ca3dc445188cd1eb21844233846908d611644528b09114e2bc41df872916b61a745a28a0311822d744408c350f3a03b42b8837d0676051c0f58999084a418a394c85910ae28ec00c8c8707ce044465c46d58e5a1b5443947238dee0062380ca2910ed1b0600c81690d2d1a86453800a8d370f2c56b831715751a4637886b9147e164c2cd9159010228dc0b18de08c871f1c0238321134d184630888a50c6f49645b246178de228fa308c8a516be228c4528b651182229c7ac83e9114a163e4c68b5b15e21d345e9821b042614b22bfc1b30dd914b646588cd212606cc296445b90be126215ac45b029d02f622d8415017a29dc1d8862b0c5217d415a872e89db035c07b812686030d54180449b8afe13b2236c4fb06f9053e20a83531b8a228465d837119ee0fe43158681029e19ec0fe8cf3093624dc810415386a617240a989670b1e08b21b3c62b07fa11b205ec41514ee0ec469d8e630bea0dc466380bd0e5d05463d686290c5601c41868ccf0ffa084c92985c9072a0d644c786e302a20d9a307cfe10c8a14bc51945f984260b5a2e3c6a51ff106c637186df036107ee3d6869d06a229ec4508dc503f61a8435286790cf608b4447899304260d9c3b541fb8e4a1c8c38f860303a106c63d683511b8a228431581fb036116ee21286d48ae3204466c456796ea1ecc5a44563842617222b0caef0cb22ac22abc79107963a921dfc3bf0f2114b644b8c04842f202410b4513913e1a220d8c1b11af9085e10b8768809f16540274387870e1922111c2230c7913960f7866904e513264938bc3173913063a58c34891f1b8c1be446388c626f21d8c3bf20a61c520efce691c9e077c688403f8f8a00fa1c1c6b7144a111c1a3808b09b50a9e15282a70faa016217ed3331c0e21a2167c81b04361da20e0c1e305f9006e42b8593059e003415481c100350bde16290cb08921a4495a42af887a216442b844911be0062149c90f0b9e22a434d42759bbe09d43aa839884eb377c3c3878504a216ea113c66310b211520c5c66308a901d66f588cb00ea233208ec22704be0a9a00ac34308720b14748400b802a0ec413a8aeb03162e8c1578485192a002c00a83b104ea2bac5d182af08920e0c9bd829315ea017c08e8aff03160ea465b82f710ae4452005c015076209d45758ba3055e11240c5838326f60a4c57a86531c4a017c580800b0396130425f848f196e18142f584e4891f1f2c26442af802a0ec41498e2500be04740c582af08260ce45d183a9091e134c6a58c9511e113966a4872b0e521a7c36e82a8891f0e0c9bd801507620a4c57a86531c4a017c08e8aff055e104c5d183a906460d2465b88f10f72181426a8879039622cc3954293802a0ec413a8aeb03160abc2098e2506722e8c1d481ef26f219a424784d1067a0a4a247c28d08910e0e712818b05920ce213ac0150762017c5e38b00831700541d8805f16022be413a8cb7031622141c18d6a84eb00541d88af9067238945d182750f4e08bc9bd4275802a0ec457c8275002a0ec402f8b011b2e0e0e1c188cc88ab02c42b142af855e00541d8805f1602232c9bc8797002a0ec419c86dd0cbe22a44428bd50f360be457c42afa6f20ce41578669174607bc00a83b100be2c044528aff1196233469286dd08b21d0449685f3196e3b4c4548884855f4de400a83b11cf600541d88e2500be2c0457a8bc715d627bc13b8ba3094e22c445b88b9119a232c6f9869f040e1ab423b86dd0dca1c5c19d819710161a5c57e80e9112909e63028279187901be47686b9118d002e19c80151c4a2e8c1d487fb00de0d2415683b115fe002c57a8da71e11002e71280150762017c5808ba3067201bc1568aff13de062c44283a906920abc9bd87b30ff609dc6a488b5116e) (ReplayFast.packedGroup 6 0x232c58f85d70cfe06cc23986ec856b2d7c578828f241507ee76b88cc8363122400c41a38d72025a0d0cafd0a1e2e320b8c8cb1f721b74484414f96be15140a78af082ab1fec3b281519c76231a0a7c74d1c5a14b207ec02d087a1214463840b02b620aa04ac4190129034620c8095017b1b8c0d18724812b24ec1be80fd14ad00b6451802c80a7093c81e402d81a200b4453805f114a059c04a805313662ccc0d0885302162d6c80f8ad716c232ec70d8b1f0482359a029c8a501a2229c0b380bd012a0e04016805f121e23245018b5916662d6c4408b5d0f36055444f85f710a62d840a8832916be055c02981d70d4a414c21287250e3e43e41b78681091e11fc10989652601014e452802d121e280c59988a700be214c5b08151113e17dc314879b00a62c7c65d814f08ba084c53f81530bea0d62029c8a5005a214c5b08a03114e3a640f5805282ab02540168853114a2d6c05e8b5d0f3622040688b3316b2229c0b38095070200b402f890f11922d840aa81d70d4a414c21287250e3e43e43718e2d08fd0556452802d114e017c0688167017a2d640aa8b3280a7125c59989131b2e090454e83a701ea042c55d83e703b204ac13b805282ab2d845ad890f14062d743cd869d0652037c44088a11c5a0d5c0aa8157833e3f820aacfc502aa20442fa925308d905560dd8941072a05546cb83f30a4e139c396833b0e320c2c25a40df96c22d6c3cd8a0316be151406f40bd812a04340164095914e034401688a5012a055c584805f06a20bbc8f38b33136619444228167121e280c5ac8b5b17ae2d8434e817111022d7453d82b50c5618a416b81b1017a01a40eb800314fe10641ac848f03f50b5e339867b0cf23484001888e856b017c1a886511366479c0b8836683f717f439341b188ca331c07a84350f0902f61a88a7b16c21a745ac8a031d3214740f5848f0e4e02f443b41718a6e100c3254157908a059c02f890f0ac621545cf8b5916662c245ad888116ba2d8419481b103f502f625684af0761025645380d102ce00b402f890f114a02546b780bd16be2ccc8f38b090a86280c5ac8b5d05ae05c415a8b1e812b229405e8b0901a222944d991e7059200b45af8b33114e017c5ad809515ae1d3458f8ff302e2151205ec8a701a2059c016805f121e22945018b5f16b22ccc5848b5b02ae0d4405e8b1f02e205445b0415796be2c2417d8b5a81a300b4453805f02ae42040688bdf06a614946b78f67173e243c45288a1095636c424e8b5f16662d6c5ae854516c211642e880cf187602dc1fe8cf686cf2204450415782ae229c016805f114a1bec6d8845916b62d743cd8d63056721fc5844157805a21540ab8bdf114e35dc02f83bf121e22945018b5f16662c245ad841508b618a437d884b1e9a15145eb8b61168a21c403b82b30bf6084c1b3445b914a00b442a863682af116c0ab448f8dbe123a361cb5d15ae48947e842d7973e12ac5ac8b5b16ba15145b09147019e377c40182d6812b0ed404a80f5131118de5af8e3916b518264a081ac8a4b14940ab406387f22d92016c8a516ca229403183f9005916965e8860881db2c241da8b32805b229459988a516ca00b4076879d0b4a229431b8461163d18de01680ed0f3a169403188a516b22c7c3f088cf0dca1b9c84f809312d60c549d145a581d21694361814a8b4b387c8ac840b081e12541628019010216643628a6a8b1f24e4586457b8dca1b9c2bd43f99a922d621cdcb59166634fc58440ed914622940768b64860f0e6c18e87be842f1d3410b40ed9196018c45280ed0dc22d62076c8a5166603b41fc86e70dca22944538b5f16b62d7499f8af123ee1e6c1f48939119a11a44148093060e1e322bdc09303a225dc380439b952a042c1208eeb0c9d03b64528b33114a2d6c1fc86e70dca1b744538063005a22945018b5f15e21d34466925908b211a4233828306762c2449f813f157626cc2d287d3073606ec56b87b5105100be36181b4805b228c4528b33005a2e7c0318c93114a229c5ac8b6102ce12ac5ad8b5d15e224e474c869d14722c2429088cb0dba1b94373864f17ce03d40858abb03b23334095872d005211a425a402d81da3dc2015c02f005600b481489ee8ac731644f740ed87f203b40318c93114a496449c8b091a92216442b87bf003204fc3de43f980c63afa0c6c18d199d03b645280ed0c6d06368188fb881db228c1f48c93114a229c5b08bd70b1d018e4528b6501da018c0c6431586a610547cb8cba80c7228c45288a715e20efc59987e116b6210c5ae8881062a2c7c2308353082a32ec0318e2d149633dc1fc83710426030c340817718250c564528b5b114e2bc41df8b3310862d743cd8881140620844748759109226dc785909f119a0cec1ac845912de45ac50688c70826456418a88a10ac60dba18ac61b16b62ccc501886f060202c47328745168a0c540e5909104ee33244f0418d9d36228c0c688a5267d06364528b33114e1e740c687291ade22945018b5f16b62d74578879b11961b747b28abb1052345c94a909f0a42116401d8d890c9e16940dd932b229506363948d6f0f3a03b447486b90de2185c34b8f650af64bbc3a2861b0fb6063446387fb0fae1f9c59e47db8d7223a4397909a8faf351411f43158fb60c52394c79d01da22943949258820f0ea42ab8e27184a)) (q (ReplayFast.packedGroup 6 0xc341fc8b00861b0fe47e742ad847201344bb8f6c8463037c00b802d045e10f424080b71b8e0b2c4218e5d04e246c2117c0df10a6005c0b641f38ca226cc28d8bb102160f5c2f68e5082db088411f4099909a1f2429b91b3139e3394383873b13b501e601688eb087a1204520850f02c605a41eb894303e621ec26b83470f3d01be016843d0e5e01ba032c74b00ca0cbc3b34017914e228c45280df054a2d9401680df00f2026400b830d054a18d41478b5b16ba2c7c6cb88cd048211641188ed68133068c117407981be0a945b280df054a0c3400b8099070a01e44a18837005a0d243ea88eb189227f4156879f02da07ec1ea848909b61efc4eb869682db00b40b1816d12a101e601683490faa23ac62489fd2286231c7c0832100f10e1601683490faa23ac62489fd1042346472e8c2d1d4e157a04cc0df054a2d9400b866f061a037c152802d070a0ab404c828f03f5026601688eb07aa026477b87bf0c9219146ac82a9069e1b1486d4385802e19bc18680df055a21243df864907e20b7e0888e5c855b0fe400bc0df055a229400b42ad805a07bc15683e10cc614ec7cd87f8802f037c152801716c90a9611a802c802f0e1416f802d07aa0c3406f8017095e18d46b78059069223ac578828f16b62d7c5ae80fd163e0d4c68b8c3b0a42090432282a50b5e083c3b58155181d143e016843d11850e1618680df005a005c25786350f0e12ac00588c9051e2d7c76b8b0916ba2aec58f8d771cc60e3c1c28c14895f037c0168017061a0d24422850f0f0e12bc5b2450f805a0d2447584f587aa139e72e84b583ce122c26c44af8c6a12ac4408e5d005a002c41088eb0146079c37e80b517e235dc11f86cd1142135c3148459168a2c245ae8abb191e30d460a430d914a0c3406f87cb005a0d2447584af059231244fe8c95185a3a9c69644af81be1f2c016887d06920acc5b2828f0d190c3645280df005a0d243e580170566002c421887d11d62d94578828f16b62d7c76b8b4516120d4458f874d0f66390467480f50482027c107876b0ed223443fd81550dba45cc39b864885df112426b42b387aa442c02c8c8a8517198417740df914e00be451802f005a0acc4f684af005e0c34145805f121e22945b080df02b112be016802f0d620aca16bc6670af10a2e016802f056627b40168d3511c212342f882d7095e1dc4433828b067a44a49508a00895f1ac401642b39eb22294186802f095e00b402f8fbb0df6116463582b2895f00bc5ac84af00be243c06fcb5d0a8a02ac06f44af805a238442d885d0bba3c62186c02f05af21f401640d1861a1ff484582130f5a20a43a683511cc638e431582d701a112b632b87ad1cc63a6471c862b0b920e54116898f0b8e181427f445b88b61f3429b87070fe500be0178e9a893b2bd44328b2288ff41d459144739daa266217bcf25147507063618b0882630bdc2cc86d0805f228c7ac88a7005d02de0168481202d018679e88ca805f00b4098802f00c2129c0e08b7515ee02dc59282211aa6442c5cf88cb0dba042c32481970cca3aa205bc02f016e04c20e0c02f02620184452847308fe08820d1c10b034607047b589ca88ff442c24e86dd08fd1276085864f0a423dca23fc997119d11ce4528131005e02dc58f41a38cca2ec205bd075005900be4528b5b114a00b401780b703464a5a05bc061114a00bc0988b59013202dc58f4099805a0f5421e84811482275c80b8907124a026416840b79a06101c7bd837d130a2d7c6a4818c805f01844528131005a02dc5ac9297090229048b59017059635240b48163003202042f8802e816f229405b80fd95760f1457840b78262229401687ad01fa12c4255827707022c7c55d8af116ba32fc05b42af87d6233205bcf7b0f5a1b243a588cd1ad619dc2b484751332204405b4131914a2c2415788a5026111b6302819688bb117456642af914e0aba232cadb15c2232c7dc8ccf0ffa101c37080ab18110abe7ac82af005a22940d142af914a0abc58444358d3e1a5a157c8cb00c210d44528b590dc22b5c1578b5d11023f4222ecfd115f1116e7c98d0f1b42354487d859b069d110e3df82dd85ba1b0221ac8a503f600b4452828e8807166c39a84f487e319143248d591aa20d3a1d8c64506cf356415442af855e00b2199cac70cae2dea17dc7cd0c4d0bbe12187a285bf00b424480b0856b4dfc0a041a3856a2d6a05ac02d11da11248b59017141a02d207ec28f0059018645188a516ca22940308b5a816b03f45454061805a02d4452806103460e0445384a716ba23348fb84590482110c644929683470b640d1802c8343068458a41a391022c245ae8d01178e2b5c0bac28f047d01864528b5b016a2294030817b005a12c42ed8381114e129c4588d1b15ae407c5a28d1f08864a5a030c2d916c2068c453800b1e1600ac5848af11bd60d444dc8359067605d444d85c90426009c1b7806117a505d616c81a3005a229c0058f0b16122bc44dc8deb06fa0d4401588a10ade2f1c11f843d06660b7c6e3866102ea02ea16fc02d087a0a3c1998dc70fbe0b7c05d42d98e8e23020d1c02d0d72185c37881a30b263d3431089fd183102d64528b65114a2d6c452802d0e263d6445380b4829f01c46678fb9119a232c6028e3903fa0c2416c83f10fb102d63d68b5f029e0ad405a8fb9119a) (ReplayFast.packedGroup 6 0x2bdc57f80b507ae136c3d98aef040e22d2295c67d21f63252103c0170d3e147410344db802e129c4f78aff0efe22d435386a9116e10c60d482e5207614aa037c1ed00dd06a60f5870d12b611c46748deb06b60952072c01703ca2ba45808af713de2bfc56687b509b6203c68e82b1116e061c07289e31862235c38b881c81cb005c57f8d1d159a203c45b818713de2c041588deb0f6a01ac38986ab080e37cc11083590e1a264c17285591b3101ae0c3880f0a5a22743a687511ffe112c63e896501ca268c357806b057210c423881a91c81136e0f28b01088a005c26d8afd15ee2b343da89ef15fe129c28d88b5116e061c2d3822115ea1aac2af870c8b4f005c57f8af7116e1ed445a8afd0a1f27bc389850e89b707945808445002e2bf457b8acd0f6a07945748b0113de2bfc253851b116a22dc35386a909b6157e10b852b90862bea26dcbc70e19113632c804d09b5079600b8b0115ee2bfc0f2880f1a3a1a7c45b8413030e157c2d7844d25e205c457d85a708120b2c221444d802e2bfc40788b70f5a27bc0198aeb1ef6113437784070e22233a226c01700662bac7bd8aff083e129c13b8187101e27bc40e88790a56113457745af802e1eb44f78aff0c321a9c575803315da278c84f89b703d6112a2afc01715fe2bdc0f2880f1fc6005c57f89ef15ee2c040f28acd0562347440788b708261a7c2af8fdf235a05c40b48da115f5157e00b8aff13de2bdc56682b1101e22dc3d687131de234740c385578f5a115e40e8ed28563347440788b7030e3c2c30c8db70d4e0ac438681bb213e26dc19d42b18f5a0b94196876f10f2115c2a58f3283cb005c57b8aff15fa07945768843109a2bec762808f0136335457584130fd20ac462b454583fa1fa229dc6790fd914966a48af48a1f14b44218ec483cb2bf457b91ab159a1ed400b84a715fa2c0457b89ef15fe2b340f2822115ea3f7c682848107ae22d445b8dab0d5a104c386840b042e03a457d43d7802e143a0f2c017159a2bf457b89ef15fe02d4389851b116a22dc34f81870a3a2bbc67f85250a5a079455885610a761dbc6f384fd05c215920f2c8ef07ae07bc3348ecf142a079400c453b830e0b943b1881d1d3914b60c38bdd0ed1149600b8aef030e1c4c25389ef15fe1a9c7aa8ab10ac201345f984da8a3b199c96c8c948a37005c57e850f80822bfa27ac73b0391136e0f5822d129624d41b280dc895f0d447ff8deb08970df42258ed288ff41d4560443d987a0bca21acd550b0e02fc375868a87fb002c2ab910b1c4d0fe6048909d0b9d0fc65ec91ac870b11fc55f4375921e21140ca432f91de07bc7678bb684c30d2447783d5096a0a9c130900101624312190c10b1ed62eda18dcdfb085e1bc445c80e908690c3603681bb135e0e5430584f90a461532181c8450bcd0bbe074869685a31bc4330861d1cca1d0434b88ef25dd0ab673282a5909202c2123c8ef069213d20f0c8ef06be0d243fd8a051cba078405642319e0a233a117cdeb0e1e2b3a0a8c009163d037e2cd8cd6816f1bc47a640b5802e22ba037c43b05dd00f600b8b3912be2e1a016c8ef06920f5425a8c94803f005c5ce8b8915ce499c5cb40179146229c45280df002e2b5c05b8b5b007a00b400f80b5108a23b400b91ed02a21b3450683470116136c26b832100de00b450683470d9a23b404584d7091639720a8c02d016a08fc1a98219104223b40a840b5908e02d2037d28103160f9201ec01715ae00f405b806f16b502de00b83c323d901be5af801f0f6a01bc11f86b9005a23b400b874d15e2407c1a9901c807b00f41528b64807b005c56b803d16b5018e224801903ce135201ec03d005a007c476806303de02dc21e84f1005a07bc47686630e0a062a05bc03d16be0e046bb801f005a018c0f7800b002e2bc458f9223016e2d720aac8a104321d3410b876b1ad20dcc27e841b123e408205bc2190cc62eec1b98e4119fe428a031cb5f002e015c437801f1576488c0318b5d0c3a1f241ba403d803e005c01680b703de00f41178ace807b007c01680b703de005c01e822f161d00f600f802d016e23b401e843d16120f5c461403d803e00b405b81ef002e00f41178b12807b007c01680b703de005c0aa83a9007a002a0aac01f0e9a1ed401681ef11da08c410c876b0ed22c2458f83d706a614ec0aa4231805a07bc00b8ae9045f0f5c01ec53b007a271205bc01715ae2d7c55d801f016e2d6c00b82b510de018c2a187b500562bc43da82170e9a08643b58769163e201c1a98cbf1cc63b7c11640638f6a005c15a802b15e21ed410b874d005a129c10c80630ed62d1465f84fd055902de5af8abb161202dc5ad413789e202c205bc86f026e02dc18d828a826f1ed41f48017056a00ac57880638f6a085c3a6802d094e22c410c876b168a1da468f8de709fa13e418183370ee60c044b9401f914e007a017c9b3025e479a00fc8a3114a00bc031890f002e007c0b6802d138204da00fc017003e018c487802f005a088411f822f048e04de016843d026e102c0b18942845f005c8a98ad716be2c246b08b5c80c700bc1528062803f229c451801e80f318a4315841907fa15f4247888e803f00b406f88eb002e214c118822f087a120452080b720ea01e445289d713ba13c426b834705a2313c8d89241003e066c43d87fb109a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ab42d784b28b8f212422145af802e2cb450f84a710862e5440387730b5a2d4c84882e3802e287c253835106022c5c4b99075159201346f382e31ed916b63e486268b0334147fe8ada8a9b02d402586b50a9a23bc28e86f10cb6191432485198e7e0d2c3a1853d0c3607b428c855f933a18f22a6c017016a012c35a871301ca18cc5cc8a1b1ef21c2c1048b928a5706142b2420990b2368437b82dc81b301dc0c18c5a8097039406c804b170a210c01e404b809603645c28b890412039216ccd4916e9082600b91ab161e2e1c02088431706049600b8b871bf622d43ba8deb13721a9c78592e881b3005c02580d9173a2e6c421808f024a005c5ce8dab16fd049600b80e510862e5c5118b9d016a1c4c29582d916a9036606c804b01ca04942af854d108608222afcfcb1bf6286c59f8427178623344db924f10321164234913710b207ac1be82650ba24b8c1d3454d8e2602d42958843011e2f0c4fd8b3107af2cf416cc7b30e150b5e5988939160d049606c80e50096049416b8d4916f50b5e09280b505ae0f1c2b380411b550b5e092802b008236ac140c70b10862de2092cfcb024a1ecc16c8dfb016a46ac02088b50d3e1a9c28e89ff160e07ac6f583d6824b3f2c6fd8009005604945958033162a37ac4dc82d7116a1a9c14042d790320a060f582d6824b02d41a488ef008222d445b86a7082607ac146865b11961b7437486eb0c920df461682ff0031036602580e5016a0364140801716822e6409287b314d22d4a092c01703ca005c4db87cb0cb60a346c7852b11962d4c36e86e905f2192456480f50cb23334092854d06fa13ec1ab862b0fba3be405d88a1041e105412f8c6318662cb22a6c01705fe37ac00c8111162d049621181248503005c5cc82810f66146c5a94281802e2e6402591ab162e039406c80b503ca005c6f589b906a22e6450f85150502448c16a882518c62e543b488a1042617245e3896706b20adc2c087ec8503005c5cc88ef0e260d243e5851d0cea0a346c788bd0c7a03541b8884f082600640588c2d0c91036600b804b01ca02d42af81e5002e2e6406c87b30a562d4a06cc0170e262d045cc87cb01b219d42958b5311961b7432282f90c92148456480f50cb2333414085b70b661532295c7cb0cce18746d68f930a55157e00b8b990ff646ac58b851503c9146e1e380b48a2b005c1a487cb11de226464a84eb178e2cb2025c01701ca02d40258b871712146c28a821597862ce20eec067042a0cac7258377096e0d5c0ee912f01b5145600b8b85170e157c0d385150b4f36ac5ba4515802e14545c3455f802e129c56e8b85170e283c00488b5164a1a7c35186a70d522dd445b851d082610b45a5823903d625dc4a58365051a157c560804d010e0dac7b6455f91de07bc278818a8a37005c5c284db80822e1a025c0e50096378c26d45139596035431f44db802e2e74573933d172e210c5cd404b81ca02d402584db0a2618cc3da81a70a3614545e18ad2824b0b5410d89bb22463f5406a81250ed9146e6d58ada8a2b34bc28e45138efe22d43518c470e16143c571884315c1143e45a86a9188e1a9c7e5822d132608e44bb896103d62f0c10c800f27360f5a26dc01700962e64259c6311086318a0d6c0170306287c11c89830a2a10ca025c0e5009606b404784b3108618ca259c81910361dfc6fd802b03d612cc46689b708d20b5a259c81b103237ec1168993047225dc4b08ad3001e37ac21841ad802e012c0728a1f17323ad457292ad168205cc1f4815501b23524060415580d216dc2dc85ad0ed640a444d87510e9e06b43448945017e0e6206cc01710120552060c017136e287c06c8281084a2fb4678836f0ed603040bb817d113e0d5428984b30d0a138423486e911190a0600b8a1f045f06ec103d09f0075036600b8a1f030a1aca025c0e50efe02d4253828101b200ac025808f045e081c218c81b1bf6206411c8977045a264c4b081eb001e0f5e4dc82d79e160df2025c01700564ab40f28017162e316c03b818305d22b945cc84a70ff60b5c0258b53100e16dc2d98b950cd62b2414682268503005c75a80410c6503661c084a701ca1dfc05a802b01b237ec047881b103208e4116896112ee264c007820790862b8a007c21927360cdc1408259001e000c3a88de7145d036600b802b255a079400b8ae51732129c3fd820705ae2d4c67f80d900960b8c6f38f5681b3005c06c837702fe021c7ab40d9802e035406c8ac90cd23e3a16bc8ef0f92147430e8ee92245081e00b880702ab210c5ca404b802e2e643988239045a1d344bb876b1eda13dc025820716a64244026830102aa1dca103c7c90c3a0b5a0f2cd4916f906160c2818706ed039600b877f15fe27bc57b8b0103ca2ba40728277040e0f5c25387b087af0b8468e880f116e061c6f587ad00d602ac3558df30352112c17289911b310b8668e880f116e061c6f587ad0d4e0b840f581a9136e112a170c80f0f5a0b84439420781ca07945808207088a005c13b8ae915ee2bfc1eb87b30a3622d400b8afd15de129c57f80b50d3e147457a86ab0d5a22dc42189ef15f63b145e387e905b61c321ebc017094e2bf45748af713de2bfc3bf851b116a22dc0c383d715ea1aac21843d7802e2bfc45b88b515fa143c57b420795fa0794402801701ca09dc0f28ae91602) (q (ReplayFast.packedGroup 6 0x21ca0bdc9a1188e08647f9939b2122226c44e863b086a0cea0a7c01700961c4c07280b5029e05ec5a08675035a119c46b8c4d1ab906b600b8147162d05ee00b804b029e05ec38980b50cea0a342588b17035a2cb412c88590f1e0a06058864484b3363c42c80b10032192487d82cd23f906b62388a65119d053e00b8b87172a3ee4465867f029d05ee00b808d16a62e1c025886f11823c2c072877f016a1f7c57292ad097a3d4c5ca817b0e3a2d0408a869d213e26dc43a8e1b119a0d644088467184e000c12c417b802e1c4c33a828d1b1e191c2248147162e01dc209840b0812371c0b282cb231d051e1218da0813f1eb404f408d811a1f3405a8667051a14dc323408d8a861c4c025886f01ca23544328f0b011a37ec47a809f15ba051c65680831672492453786a7213e4ba20a3ca0f11ea37ec78585430e26129c0a3817b116a1a9c0f589ad0c0e21c20bdca0f102a06ec0f589ad0c0e38fc19d8173833e36820a3c017141e21bc5c1923d1196233409283f90dd6048204fc8f51bf63c2c4078d1d188e1a9c0f589ad0c0e3b4a046c01700962354785854301ca1dfc50f8b8715ca4ab4046909f066226dc1ac828706760df448a8c2700a21f742b78147113e0d441dd408d802e2e1c02588d501ca2b947a98b95255a21bc43280b50cce02343188e8f1fae226c44e84f71aaa03540c1863d0d3e448c16a8433035a25f42d48608811b005c50f88110ee60d440bd8b168097005c072808d173a2e6c5c48a2300962dfc0b98b550f663f2c70282810f96210c0f88b971b7a132458c874d0fea40ec27c8b4306a222840dd820f0426027c1ca8241018e1b4a140cb9b1086007a0b9c08d0a362e6a025c017011a288c5c48b9b173a0394389804b16aa1ecc3858843172d012e00b80b500961ad40468b9b173a039428e8b4300822f0a046c017011a05cc5c38b8524920a020b9c017011a012c072817317322cfc21382d716f622e434f84b9116e2cac1b5808e85af005c5cc80e5011a2cfc21380b500961ad4004924f04122caa131c009165505ce0b9808d0096039413182f910860fa405a83c7011e12cc45b856307ae109c216842f05ae2cf458287b32076341484684071bd6084c2e081ba89b7163c59b43d7916e158c21383d705ad0be697882819086234a131c01702e6023402580e5016a0be45be83c716a6210c00b8b4115421ecc14083e9172a20a426d909f04c5136e00b8b41143e09dc40384b3162e413c46b8deb0af512ce1328c95037305a40888707092a06e40e442f9809602340b982810f9602d4378828d0cb6363c17c4281802e15aa0b9c017011a03940b98b87170a2ce45e1801709b505ce00b808d009603940b98b991ef22cfc2138bc31172023c12ac69f06d505ce04680b5009603940b9825500820f1c0d382810b9e22d445b86ab0d5a109c2168c4715a606ec10c939b1fe618ec7f387dd0aa50956025808d002e05cc05a85ad04aa0cde82788cc84ab310412a4173816a039438980b70de20a3432d81a70c8a14f417c817300820a020b9c01702e62d0217cc6b5146e1a5c0b49348850322d46238bc31f9622dc2cb8ad284ab005c95683e708be090467d408d802e012c072808d04aa283c5c38b8523562c3c17c8b75008222dc216842f116a37cc6f586ab09650956046804b01ca0cdc12a828116f6286c0048fcb1a0a381459581eb00662c546f98deb111111fe0dd8df31bd61612140c337016a0f1c0208281016a0f1c8d58fcb1a0a381423f83511be637ac62e84b38b0a06ea23fce051a0a3f2c4f98b070376210c3d989a116264b043a6840720621f9a140ca0b0ace0a0212ac01701ca012c0468337016a2e645be91ab162e09541e38b530f6637ac6f98bc71086098e00b8c63172a1da4414840704260df44b2916084ab005c025808d01ca0cdc5cc91ab162e2df423f80171bd637cc1a88b990f96287c13b84a70efe2f1c5968843172a201c20387730126083c1098961013e0954131825f0da60e3c3df80f508b2193c29e8799231d11fe2d680b4866f02d438986b5066e0be450d80b7118200243858b2b17260dae42c844285f302d435a87cb235623bc378828d0cb6210c6c785c305f21cfc6a8861b0b3d0cde00b80b50d6a2e643e591ab0a3a2c5c28a86f10cb6210c6c782f90c9220fc45e855e811b02d402580e509662e1456e854d04422c9400b8b87170a01045ba8a0f094e22d435586ad116e10b411c8977078e2d2c4218b830bda02344dc85d7066e2c3c1b58de708fd17b600b8b87116e10b445a86ad0d56283c20388cb12da4ba22ebd0791372021c23f8b0e8a9b005c56e8b87141e1c4c35a88ef0a3a2d2c0048b250a9a22d445b8413085a10bc46c881d0b6a19ac56081ef0696285427887228a9b082404744b3802e03942a684b30c662e6450d8ae316f608647e585811c0a4e6c0dd8fe70b0b101c19d44b38a9a088405a804b01ca12cc02085850b9e1ed40d38adb1776195c55745cf916a311c7e588b7078e16042178df70aca08b410c8653132636622c2c0b5078e069c05a83c7008222d434f88b7085e10b4253802b0b0208b403681bb0aca264c4d485af0b0a1da481d889d0c763f9c1b980d70aa60bfc9cd823f08862b822c2c219108643f457084f9080e16145ff45af9a663662259c017044202d40728eb515ca) (ReplayFast.packedGroup 6 0x51c015815521e906b637883b0832b00ec83381ba82ab00ac57c886b22a64d3406880b4828f0124015871302aa051a0c6c5c912e505ce0dd857d12c6245a0aac08f1ade454c7f989eb0e162b820a3c08f00562c0457c8afb159a47dc46581bd049209148a38a3d116e2ffc46683eb0fb1023615691230d8e0d1c045c08b195e397202dc017172a2e3c63688071e06287c1b684df05c627d2024c01700562e3c3a58b9d255a2b9457f8a1f22a61c4c05a86311e06397c33b805b011a2e646a990d3119a35ac7e888cb09be06cc02485bb0241023600b87e1171e2b949568f030b6e1d2c33b8e5f15fe1c4c437808d165a051c5a08155136e058635a81598de20bba0aac2ed139a207c211832b217226ec0ee8123050d051e00b8aff15ca2e3c9568f030b6e1f84437808d143e129c3b98351162e034632d80c184863972046c017143e0234742873080b7005c5c78f030b6e1d2c5ce86771cbe2e5446588cd1a022a240d9805b02420304376404b802e2cb42538a1f05c605543b9402b8096215400b804b121e00ac5c380d1032a2dd2068c04b10aa00ac025805f179600f2015c04b00be243c0a387ad005603445e28db70e16056442a8b7882b321545e58b3c81a3005c0a387ad0056012c02f816116fa056442a80170f5a21bc487923d18c62e54902876901ca20a4109889f095a2b24164910b16a62c5c32980d082b3005c0a38159009505860a387ad005621bc025805f016a05840c68855002e09dc487877f18c62e543b488290426039444f862b0c5217241468c5f02e603d45a98571045a06b459680b3162e1b4c7d08490835b005c65f8ac910c2062a072c01701c9063600b88552479058600b815980be2b947a988551729051e0ac81470096243c4258b7b0d4621542f34159828e012c02f816102b22f2c5e18b3e82e71bec36b41618096051c0b087b302e621142f7808f121622dc12b92f082c31c4c0b04173809606340a3804b00be212c571933d02e50636425863282c3017c004802b0e1605840b9c8551725058642285ef1651056642a808e828f005c025884b173103964508e2d06a22942046c41b1f45012e00b80b501ca012c0468b9d17121eb44078d1d116e10bc0ac8146829f06bc23e4147802e2e740048b2f11ea288c3d6886f006a347434f8bc51686203c0dd814715ce00cc58c8351136a21ca0a3ca2304323a3c7f984f7113a18ec6aa87dd0a25023602580e5016a02340a3814f04ee06b40c6816102e61e5c313863882e72dd450788f51c0a101c5348b4b0c0a2aa40b988b517863374355873282c30394025808d028e053c13b8bc50f5a203c68e828911ea22dc21781d11a0a05820e8c8f50aad063600b886f247a06345ba80ab14d22d2a0c6c01710de48f413b8bc50f5a34740c686ab0d5a0a2447a8161847225dc0b088790e2e232a0d6c209035a02d404686b5028e039400481d0841302343898147009603943d6880f1a3a0a2447a88b7085e115a0d6c0e5009602340a38713031a283c0d680b70c7106b600b886f247a22d443885b111ea2364927418d802e21bc91e87ad1a3a0a2447a924f11b205662d88ed2829f051c02580e5016a235447a814f02b2063456e8b751c0a101c5348b4b0c0a38fc0b988b50d5606b49744173902a05cc974418d82b2053c072804b028e235447a886f10ca02344078d1d0b02311c45b869f11b210bc1168993031a02ac2d7418d8b02150c6cc836b21c5056600b814f01ca012c0a388d511ea023443780b5247a05642f382891c0a1aac116806d132626a40c68a69151906362038e0511ea11940c682192736366497581ad8c0a194c3738a84829f051c05a808d0096039438986b5029e21bc43281ad03a3082459241ad8e26235447a880f1a3a311c45b88d90b6221c20a7c01711aa23d4437923d249e179c144842f103a21c20a3c017016a0234025886f01ca2e1c9c181ad0fc2053c5be840703a20bec5a98e5304462d0484f8aa1012625ac0a38337037309940dc8da08447005c13b840709622c5c1a88deb1ffe024c4bb80ab094e204c0b0887683a3005c0258b87029e2df4203886f2706287c05a80e504422b9495684bd04462d4c3ef8e530ca638fc12c865f104e14843d7855505ae2d04198869d1542074425b842500510b5e00b8e3f143e129c83a8b1706a23ffc03b8c5b06fa060c0f587731e29096600b8b5315ca117c4b48738844729a405a414f809602340d6886f016a053c2a180170d6a1c4c33a86f10b860aa434b85931e6e088c2f083fa835b005c5c3886f172a48143098fb91196233418485d9222206cc497414f802e023405b8b52828f005c5a08b2d256e0c52046c04b01ca02d40468147029e06b45ba86a30dc2345417d8b4a835b2f143d6880f1a3a0b5435186a914162cdc47a92e503d600cc2578b0c829f235478582d51bf623d416c880f188e36dc0a7870b037605ec56d414f9b6e027a0a3c017011a079203ac07510ed04960f58971035902360a7804b10de023446080e5024a2f1412c4125809621bc04688c1029e0b5407288f51bf63c2c05a8a0f169604940dd865b028e2c3c9938deb1ffe0cea16ac81520a1049600b8a0f10de2e0c91e924f024a232c466880123121bac84e85bc84b323d46fd8f0b0e26203c68e809f188e1a9c38581eb037625c40bd81ad82c2))) (q (q (ReplayFast.packedGroup 6 0x226c10c800f1eda3fcc6aa807727363f9c01488b32042195c75540938056009c57c809316ed0326075825b01c5024e0499153142600246828e051f962c9c11680c9114235bc3af88b51b561a7c2e340939426129c43780091a0a38147e58b27045a024c56f8d49019222846b780e91fce232c36e86e5069e39c42c98deb25362c42064ca1306a20c0458884dd07aa120453640939a0a3f2c702822d132607ac4b8895b122606ec10c800f1eda4e6c62d8fe706a2228431d80d70aa6012e32980508023005c253886f004e00ac05a8aff171e2e743cd874b0cee397c0258125113e452406483e9028e056458b8fff05060bb40498ed5135225ac15b81830fc203a4008914709c618b406180c706e2357420984591bc2103405d82cb0b3606863df834e8023005c3cd874b0cee397c44f8fff05da27341418ed51302452450f881f00d210cc1b880c3002213a41f94183802e2e541b684e91989056600b805b171d051e00b81e48193005c5968f5f002e2e3c3cd874b0cee397c5be8d03012625ac1418125113e452413b886f0702051c3f081591daa0fcc15c852109d234443168ac901de030c06480c71df2049c1ff84130396116490c41598c52088a0a3c017171e19dc1ac8c2705da26a45ca8d49040230ea092c017171e1d2c71688a1165a0d4458b805b87aa4e1c8ab404b802e2e740158b8f0f36009c72f874b0cee2df457f8a1f094e21bc05a8ae5255a18c41109113180e16dc3b98351162e016c025809f81d24a6c045c6bd0295012e00b8a1f094e16dc3b98357113e1b8463385cd09c2012c4fa404992420682013c027016a00ac02f80490f361bec32d8d648093005c3898b8f142601245cf8b8d178a2cec38585e51715012600b8b8f108a023c11a8bc31675009e00b8713005602d40248277013e009c5cf90f50956022c0538b9b02f6049491040a78e963f2c4078d1d17ca029c45b8d210426061c3c988d8824b005c0458713173e12ac3858009260a3f045c98245173e3f2c0e8408b8e262e7c2558fcb171a203c68e88b7030e115c5c68d1d173e203c45b818717222f147e584ab04ee0b540924027802e027c024802b016a009c045879b0956051c5808b43001213246508b2f0d3e05643cd8bc310321d2c4e98dfb045a196c18982130b9222841a880c11631051e3cd886f04ee1c4c0a386b502f62bb4004870b16362cf451080e90d2e1b7437988cf148e00620bdc79b1cbe25e43a589d302e641e42358a790a0a1c020b9c79b0e9619dc72f8bc1012610ac4bb8ba71171051e3cd874b0cee397c4bc89d30e260654576870b1bf60a1c59e408b804e027c0158b9100562be459d8427001233546508b2717161a7c0ac802b15f22cec7e58bc3103237ec21388cd0fde11a47858e70804f00ac05a8173004e1ad40a38256804f060c580808b02e6012404f80b514461d2c3cd834900122cbc0bd8acb0cb605545aa8e570cb20784167802683c32b2c6ee8351048e2c62013c74b10de1c4c11680271f8a22841ab8301061a13e4291849a804f23bc013418381161e6c0b98049013e00ac05a81e10956095c3cd874b13a619dc0c18dfb050d060e140879b0e9619dc0f08aeb02f615845588183050f43cc3f141838cb61aa445c818302fe0a9460e428182c2108480c41619f921e6c3a5867712f21f8c2b48fee811705cc04f802b016a2be4004808b02c22c9a045c09f00562e4457c8173009202d404581e10c69022e0048b2702f62b0c6fd8fcb1426129c38981e1169a196432d808b050e22d4353823d0376253c31d836509da0a02143c8190ec206ec3ee863a811700245938a131cae08b4509834911de0a1c45080278b92084c013876b01aa13dc31e86c701150a1e1a88281848e2c420bdc8ef02f5096632d8489050105ee52784e522b505ce04f808f005635bc38981730f3622d42558c0f1a4222dc17288d9030e0a1c3cd817a82e7027c0158a1315f22e2c12c802b17162be450980b50cb6027c6b788ef0bce1a7c4ef886d17fe0bfc33c8172850f2c043858b9684b3023c3898fcb0bce22dc46c85ab17fd05ce04780091f8a22847e585e71bf60d5c353817284af1ad437883670379088e00b874b0f36287c1768359139a0c0445091490b92084c5f18c0e837b196c308409f802e00ac5c7879b0e26027c05a415591de0ab4365835e828f199c96c8e5c813f005c5ce836d1196148436e86750c8901260aa8147009200ac8a980b5013e2b9c10c81bd1686196c18941bd97222b9c10c80a717363c0c8a98ffd00122cbc7e584ab094e23bc0b08dfb03d625c432d808d1eda2d5472e854704861a6204fc04902aa00ac7e591530956051c3f08713037a027c7e08e5f12f22b8c10c8223244232840ca852a8447005c05a802b0e26454c02481470fc2055425581bd013e00249828223048b1ad4378844305520b2c241859326d1088e7e5915303a312ac6fd817b97821bac465409f9f962e3456f880f1a3a08647fe81850aca06ec785817b013d06f60158fcb22a612ac00480b5037a07441118ad115a60c6c21387ef1781088e32d8fcb001208641898b1b063608268798bc083a32cec56f8a5f194106f68a984ab11de06f43a586771cba196c7e5819f03ce1bf43f187431bf61ad20dec4a710de454c255800915be2c9c10c939b02c210c42874155802e) (ReplayFast.packedGroup 6 0x382c00b8b871c0a101c6f58fff06fa0a0c974893312a63b54355821f116a316c06180db0cae420c08b8a2d0815003e0018b891a92005c0018b89170e00ac5c0840715ee002459280b5141e004404580e9013e456c6f08b0f264e003c6f58fff0eaa1d5c1be8419017608044654011802e2e1c5c48b83011e232c37385ec801f005c0018b8700562e0457b8b0f264e40cc45084071bd63ffc1418ed506fa254c012821f18b6030c6eb862c8007005c0158027001e243c0018b8f16ee1a8c68e83031719000e00b800f00be243c013802b016a1e6c00f84ab00222df45cc8035000623e45a0832916a6197452d83868007005c00f8011004e2df4015800f00be005c48780350f362e642558029000500d600b879b17321b24255874b247a48145ca80cf17a602ac2fc4029802e243c35280690d921d2c3f08029162e0d445df80d911423714109862b0b9210644d2848f006a0dc40bc817f111e3a0439340358d4a01a40be81770e4e3cc44474003802e129c3cd8b990d9212ac3a5890f00921f8401a8353114218ac00186031022033c01b40038f360d4c6e2874b11421b2411681eb02a6264c109824d00061dac27f84c101f6073c1be4049802e2e643cd84ab0e9648f40678ff300ca0a8201ac017094e1b243a5879b121e1f840148b1706a22efc450862b006a180c40880379fe613ec7da8878806b0d443a5822d047217244b5821300a500a63cd802880231e6c0158027003e12ac007805f121e004401a80a716f500d602f890f0f3637ec3a589d31a0a36dc11680290092053458a40298b3a3f8200fc017001e2114437874b0f36017c4878027005612ac0088b7d172a0394414889f003e2d04014842503ae251c1b784b70432084c0c683348053005c487879b0e9621140728b95105221bc0148b2d01662c5c0af8807029a08b2014c79b082a32ec4a3821300f217245d288070459007e11a800e8023023c6d5870b16f1003e00b80270056003c01a838d21ea00445c78b8d1a0a00247e58e05101e34746db8407260a22dc34f841302e22e2c22180a505fe0b2c7388c5713722c42008c0170056003c5cf8027095643d41c68035016a1d2c33b8e5f0022402c550833b06b2309c00f8b9911963a6446682a10daa1b7482784670b7610947348203149a3fa200fcfcb1c0a1f8a008c017004e003c01a802b173e397c3a5867721ea0e3425380111732232c466836d0dce0cec176896f133e007c1f4812106a23f4445082792701007e00b80270056003c5cf80350e9619dc72f838d21ea004446586e7050635245cc82a1119a444c9828277024a11c42394011802e00d45cf84ab071a3f2c071400f804e00ac007801115f22e4400b8b8f1676109c5bb8d0511721ab44668fcb154211a40144011802e003c013802b016a1e6c2558011173a2c045bf8b43001238146828ca109922cbc34f86a301d21a5c3df8017173a002459784271c3e0b2c58c841108b21c52008c0170f361d2c0088aff15ea2bb44e98aa1272e2f02008c01710de00445be8b41003e1e6c72f874b0cee2a8419d896f06fa26c41ac806700d210940eb89e1043231b4781836f103e0c0426f8d16803f1e6c72f874b0cee2a841be8933003e108c10d914913763f5c1ab8f112171007e3cd8e5f0e9619dc550837d03d634849d0801715921e6c49c8017162e39f41f9401190de0044702842f166e22e40bd8219030900463cd874b13a62f04075849f166d003e013802b016a0044007812703062dfc3cd8d051c0a0024597874b13a612ac00f803727262b9c039805b163101ce1288892806f005c3a5879b1142274c7028d0500da26a411c898b12d608b44c981bb001200dc4938b971b7a1da46d584e309fe084c8dd8072806f1d2c3cd88a1126a2cbc3f082bb03a22b9c01b8b19040a11641c78d5d049e031c6eb8398840b129c879847d071e093c2e481e0806f0b7c71a401f86a22c64240879b09561d2c11681eb060213748128ae7003e00dc3cd90f306fa149c1f941d1913e35540e890208307009c3cd802b09561d2c4e9818301c7381407141e181d2022c70641838f361d2c4e9870b16f2060c64e820883a308641028f030fba138c1ca41838f360024591874b13a60d445868183085e37ec45c80e90d3e387c22141838f360822093c011001e1e6c3a5802713a600ac25584a710de2c0457a89790cee47440c1889f024e3d143568aeb194e179c45c841302f205fc0e880e9235a37845748fff06fa0a0c0f0895313223b5413b821d0ed6138c27f862d0ca602ec28182018b36079636e834e83c32ba444f8acd18ea092c1c984e9018e18b20e8c6ad0dc218a43438d870e4e161c32985a48307009c57a8b01001e1e6c01584ab0022049c7a286ad15d6179c45c841320820566074840b063211243df81478b320d3a093caf5160203ae3cd874b13a6038e7f38bc08127110c0748e1e801f00440158b91016a00ac0138af916ee024c00786350cba454c0048b2701c6232c0758deb162103ae1ea84811b7e14bc53640e38056009c57c8fcb16ee34147028fe70051003e5098d051f9638141168993126a07ac4b8895b047a002459384a710de003c56f8d4901c637ac58883d5090241d45368ac31c6a137432b80f50c5a030c77c81270826072c90c40e39fce3f2c6828e050053101c738400f913e)) (q (ReplayFast.packedGroup 6 0x7bc09b41d782ee198445488ef075a0d2406d81ed0e0a01ba0eac4a707d20a3c0cd41cf91de079c30e86fd223506360d0810302a105de330861d11de31a439f81ed016220c41a08a068113000c0c6811b01121f0c3788177139e32540b4884313b505de3e188a9109a1bc405b884f003205a4510834f0d762894936883125750226044818d0236047c0018177039e34c2022c663008907464548052839f1f0c42686f1005a325479289cf03ce04446c584f4808b34ac02285c2837b22d43f3869f121106360818b65031a06860818af0831b040c5ae810300a6046c0d0818d024e040c00187131666489421381bd168a1e9c4658c35213e1fbc37641bd8de21984466846716123cec12186110b860b441ec852f144a043c11593648343046c09380e90de21a5c51282c5276d0636081818d16b9066e56b8c1f16bd06360938103094e0fa41478ad7183e05645af4089811201220c2c8ef0692139a0bfc6f1012e0aa46ac859b0c9e0444914810e823f040c08f416d8f521e9c56a415fa2b6020415e8c56823705fc08d810302d9029e05388cc8237040c5b2811b02be040c08b884d109e1efc00c81690d2e1a7c0618af082bf057c0bf4183901641440dd417f82062d620bec1690fd6008c4ed415f82be05e6081805282bf040c0af816d9a922d920afc0030236057c0b681030f8621344e7844912b20284383817882db05b40afc11b02062d940018843051e057a0bcc84d089200640b4834f0d2e066c2df803482bf0afc2b1815f02ef3cd4575415f80122c0c08c8b2882b303a40ac915b0b2621240d0411b82062d9408d810300061d74437817916b1046e0818b6502be088408184a710de2bc40298a0316b22d7458f8ad70f52381460f840716be05f40bb8b09259637ac4dc89030da60cec0dd821112921aac14288b52106046c0ed41779a9205da0becb59080e2b5c3d48053094e26cc32b865320ea2c249658deb1372240c19d82111501057e0818b6502062d6443780030206057c3ae817995e2014c5018b330186481c7028407084e163484f8aa10d560cec419893121560b9c0ec8c8c822f047c08b417781d24a6c0b5c8cb0b2607920afc12702ab040c147414d81ca0534812915b0b2a142a0a9c3d50902039494d858914d90536240907507e1049e081812595e2047e11f800900a5046670287750fea11fa08bcaed15ea3b2c57592f109724d0a081c8a9000503ee46688cb0d2230ea078c2590902039429c9024802302d4078801081eb120420440f191de02d432d86b50de202dc30885190b85022e42d849914b6022a077c48120ea46b420489d705d6135a075c859116a36ac34f844281cb38d424492e2802f005c14940e3802e299a06dc0170ce1036600b885081a3005c0fc40c9802e03ba059c0170165031e00b811e8187005c54b40c1802e101205fc01703a902ee00b8fe88157005c72940a7802e413a052c0172015027e00b86d88127005c4e1408d802e0462045c0171a11020e00b90f480f3005c5154073802e48f2034c01711e5019e00b88f080cb005c5a0405b802e23e2029c01716c5012600b8b9c807b005c5a94035802e1b6a013c017170d003e0f080e908921c0c0a34003802e00ac0018b81170e003c5c28af7173e00d448782d51bf600f459c8bc3004e002459280b50cb6317c37d816b0c8a03d458793270a420e4c67087850496142201ec017006a000c5c38af700122c942438fbb004f005c0018b87001e2e140158b9f006a243c57b8b8100122c9405a8b75004e1a8c047862f1172121c209803d00722d2a01ec017170e1a8c45c84131942283c47a82d51bf608b44c981eb0bc6181432986e3091e38243958c3d039620bc08d8323064e134452b8add07aa2c3a01ccdc70cba296c3074035802e000c5c38af700562e040078b8500122c9447a8b9f141e02d45c4800511962e0c36e803516ea00e459c8083213e2f0c34f8815032a1ddc2b282dd0d2e166c539818501e232b410785068073005c5c08b85173e2e2401a8b75119a2e1c46581b30dba00145c1845900122c9447a865b006e0b546fd8f0b25d20c2c47b40378d6a1ddc16e85931bdd00d600b88cd170e232c0d988f5141e101c7028e9725d2007e116909d06160fd421e400f802e000c57b8b87001e2114047801f0429009e00b85a7170d007e11a800f8006007c57b803d0006007c59c8b89016a003c32d893901822c3a00fc017003e000c5c38b890056009c6b78b83011e232c85888b4804f003c0158003170202d4013915302aa35ea013c017003e003c4778003170e2e240158b8115ee283c05a80091bf62c94785808d1696232c37580d1161e4c9c6f5837d06b2254c13a862b1142298497486a7007222d405f80c506e61e0c89a83c0803f003c01580b500231ad4477865b037a1bc43a1873f06963a340f6861517fa1504861863c801f005c0018b8715ee2dd40078b39233e005c0018b87001e492457b8b3916ea005c5c38b891172004434f84b914c62c940498b0e801f000c5ba8b891a92005c0018b89170e00ac5c08b75016a003c3cb91531af6009c2038af700122c9456087a9141e004400f809f113622743c08b0f209600a63d58392804f19741a4805507c20e2c08182d30191007e00b800316ea2e1c57b80b500122c9404580e9013e456c58793271142) (ReplayFast.packedGroup 6 0x104c5c5885d090e371c2ee885b1fc2078c0848be1146607247118d590c4a2ff400b815b0da2020204ac01100ea389425381150096240448786a3020a1e8445c841d085e104c45a88170ffe0b544648003020e121c02885630e3e01b411681eb135213bc1a88ddf1b8a02f42e48095018b161c1be8689018a3e82028c8c90ca6046c1a88905047208b44c5891500a2047c1258be91de6053c1c9411f95ae2b8401c8ad482372c4c5848039160d041e71287a11aee2c0c4fb8ad11b8a08e4036824b17d2262c4cf8393035e11f43c580911be230f429441059c4a03ee00180d5801e3e12025ce25001e08841d2804b15ea282c5bb8b7b0f6e2c3456d9133119623341a88903036611dc64e878b0202164416a86ec8097003c02589ef17562be45748afd159a232c466824b0dce1b9423b835906fa0fd47788e97015a0bcc0f586050d5a2f6c45c404b9c4a012c06a80db96222b7c1a88deb193a240c6f984071e8e39c206ac7a1119a232c37386e51c0a23d474b80ad0ac6007c2a940ad8dca1b9c329871b1552065c1ac812104960fd4179404b9c4a003c5c68a1b162a2b8c3d4835104962fa44818c9d08f211dc08083590aa20df4108891503d60a14025850080eb1bd400783a51e262332008c0750022016203ac0110016049a02fc1eb0e6601d202cc00b02a900b6454828e802300b4008403b964a099c591402d891a0f847274011801e0e94008802d15ea003c57e89ef20ea1fc4575402d802241d4306401184ee129c00881a3007900464df800f1ec21e8476083a50156065c465400f807600440058107001d0046008800f0076002c016814126fe00ec00582f5001d004601d8167001e00ec00591ab07862bd41c8803b001e002c8d583c3056a08849d9400f8076003c02f83bf001e00ec14d800a801f003c01d800b0752030c477832f056a0d2406a8b011d962be400887d1030a0eb406d8059067e0d148a180810ff607b4056401196023b2c4f7803b0752002c19782b5016a004457b80f1050228c206ac03b0752003c061800b065e0354079c8a901f9036e30e866106be027c13087790289035601d800f0186002c1d4832f056a02d407880d881870c14005406380160f0c51383be803b027c32e864509121efa007c00f003a1494580401d801e00ec03183c51596352455f400f80760ea4005800f00c60ad40b3834901aa1f44454801d00b219bc19f87bf0c8a1924088926e803b00ec0058167056a030c1d4834901aa027c00e8111021e011c2ca81b081ab097482c401d803a1efc32740c38902053204fc52f0a663c94812406380c62bc401d800b02ce41d4085801d00c60ea404f8b5900a600246a48b2e813f042c3df864f0476393a007c03b02ce129c05a8063001e027c4f78b011d962bd41ae8a7d1299027e01d80b500c6059c00583a9078a2b04561879b01b201bc8ab824118763974562400f816a00ec0b384a700160e0404f89ef16022bdc765886b0f222bd457c89d3080e028457580fb001e2bea050cf451a062f0204fc0b500c600ec0b383c51582346c561874b0f360da406c800f011d018e01d816700160ea40ef401d82ce002c7b5801d07862baa01dc09f00a600ec0e98062813f00ec03188e31506017c0a881d3007501ee3518b5880c7000c0e880630076017c48781031666467c5ac4063846a00ea023c52f098900ee001811b0076018c4548c950186011c03d83e700de02263bd8b64808f000c08d803b00c622a464a80c30dfa3d3403d8059008e0f8c54780a11086022429e8d290415022687d816501a603540798191013e350c0e44047892a011a03dc003023600ec03188a9192a030c3e186fd1e9a2d9458f808918ca0f9c06d807b0ff60a7402940db979e04441d1407b81120f9c12088871612044413583a1251603cc03e807b0a2e08dc3be408996ca2f3c87288cc80c7046c044803b000622a45788003192a1bf40f380a1115223bc3e1884d023e11244f880db18ca210c2d1812307ca018c209843b22b6186c082813710622ef209bc8b900a5048e0888d8b1421030e050884d031501be0888495074100ee001883b0342000c52e8123007601bc044811b000607440b6871310de05dc6fd8f0b11524cac0008ad7026e2ccc5a280c3084e427c4db83610d4e44fc1be85230ba5048e0018a5d007601bc09380890236000c0e8871300061d74437818902064cac785800115762ccc5a280c3077a109c5e1909f0f4e1a9c19d8195131e26ac85582e70c160ddc0918e088313000c35088a90ef500ee00188a915e2046c001806f011222a4029861d115219845998a031bf632845e1909f00761a7c353880b03762d7c85c8849039602c43a04177822a22a438981379666280c56b842711721a9c84f89b703ba0652037c06f1076000a037c1a100de049c044811b026e121437e817701b6014c995800313e2079c47784a707d21d744378dfb00022d740cd87e1031213ac6754189a6562d1456b8abb0f4e22e445a842d106616dc2d98e9c81b71bf40f388ef0cc6042486f87430392186c0c780da82ef1bf40f388ef0cb609cc3a1911f195d04de093810316ba39740ea406f8236000c0938089039e1f3c477817703ae01bc02b8189026e456c26185c480df05dc33088a90f9e187447785770a2214cc06d8019068201ba09bc8ef1986)))) (q (q (q (ReplayFast.packedGroup 6 0x160c0128043161a2b3c58386050066070a012c00f16f62c540128ae31c0a240c6f98deb0aa61aac2808eab0aa1017e08a800f002241d41c2932d15a227dc3dd8eb7163a181446580339c7e1b9c0284031801e0e9400880310752002c019910b237a12c450e8a31118201cc0718289249e4b943558059880e1afc4664031802200ac341800f074a004401582bf188a00a401880439372010a028c8f51c0a00e2021cdeb11ea37240728039880e0df47a381ea8063002400882bf005a2c0a014c01101aa00aa012c0b916f5005678582d50085004600a8ecb004a00540e880151d96004405a8063000500560148011002a002c57c83c3078a0c8456140298072004400a8031001e020c014800b20ea03ca014c03915d600e4014801100622c044f78619002200e4018800f00522c040028afb0f4200540058713006e0ad446588cd1ef6116423a90250dda166c2e890930ff64d6201cc01500720f0c00a800b002241d407880fc80730054005801107860c8406c40378de23d9200ac0150341005e04b8a250d6e0bc40984015802200a401b801500722c440c68aa317220d4416a8f0b193a23d46f589b91ce10056008818d154600dc01c83e900521c4c25387a105aa23d46fd8015002e2b9c2ef8a231632092c0f58351071e261c4cd81af08fa02446f88ef30f16025417940179bf623d416a8f0b11961bac00b83511bd62414021401793e62b3c0f5898700bd00565518003107609dc6fd88f50f420b541f4875d094e00144668f0b11961b7437580511626048400b890d155207bc33187fb0be61d0400a9123051d014647a8050802f1e844f98ab30242093418580170eaa0a8201bc03714ba000a01bc0110de206344878039000600a403680a915ce2c6402c835117d2116401b8b6481531e8438988cd119622a40d992cb1612040423b86ec80db05540c64059921e003c9198b970ea606f2028c351120a016201cc00314ba063483a8011000601441c083e90eba00a438984a711ea01b401c8dfb05aa20ec3d088cd1e16232c3758121049a0c2c150889d0eaa24140dd897b00be005c5574039802200a40c6806d00060144454803916c9025e378869702c6110c0da809702bd00e637887a120ea129c46688cb15ae02a483a838107d2129c0cd803903662aec5a2804d1de63d6c09040a98de20fa49958039033501b6078828e80bf1e8446688cb0dd611ec554824907f23bcc2a4878a80b31e846f5805e8097288404b80188073325c6c483d90516148429782cb021e376c62b8785041e104c7ea4029801e2bf4014800f15fa012c1e28ac70072002a028c6ff018d012e0078afd001205545954039801241d45954029878602a200bc239045a255c02c4011802e3b2c00880259a360f140bc40178022003c00b83390096009457a8a0b16ee2dec3db8b0d15b644cc55f8351120632741c980f71a02377c3aa8399045a205445a85b11f0500960258011002e0ce401289ef07222be45748ab116022b34465845d04961b9c372889b113a00a2012c011002e0ce40018a5d094e004400b804b0072243c35180250672000c3d082d5116a22e440b87ff082610bc20e80510ac61c7c036822d03d626a427783511bbe371405e85c9018a0e62028c7a1121e23242538657020e121c0284039804a0ce400783a50442036c00f87a1119623342b183510dce1b9423b8c9d06fa23d474b81ea804b0ce4001875d001e2e3450d8b1515c6098c56383330f520d441258be90012240c64e8459072603e401283a5121e1a8c6d588b916c2104c05687f50b6e16cc5c98e9d00722d42056c8330472435441a402584960e4c07b80f90f520404012862280b3087c3ee83988097004400b833900b2049a023c7a1119a012c74b847700bd005e00880171202123405682b50006011c072c8a916b1011e48786a31172104c02380b31b8e41b48048fe0815b005c48080ad0012039459140ad802e02b4072c0b310b60392056c901008f243c35188b9083a08fa00bc011001e0e94033804713de020c57a8af915fa352400288cb0fe22bec36e8aeb002e03bc209915b11721a7c0da4047808e04141108011001e019c1d28381094e02b4505849d16ee1edc56d8abf1196001446686dd03662de447a80ef0826456c45c869f036a3c2c6fd8121213a0c2c34a83f8815b011c0828011056a000c110800f074a0e042538a5d003f0ad43d088cd11961b9c37280ad11ea381474b8001003e0482082c011056a03ea054cf850005011e00783a50022011c1e28ac725f62afc4f380a90fe228c2054cabf1a92005a025c4070f42232c74b86e708da07ac090899b06160bca023c00f074a000c1ea80670022011c466845900124094591801702a601bc48c816e808f012c0018011008e00246a48017164d011e0018277001e129c3d08005119a352446584590012005c236902503fe2c742cd80468097000c008800f16f600246a48b2b002f120407290250e06165429c80470a1a02a2008c0171d9600441e18178802f004408a800f094e01d4712804b1192243c480801714162ddc5bd87b7161a2b6c89982d512060d445f48009193a371411c806d0726262c4cf81af08fa1e2c0488df11de614a404ac54910ed005e2538115002201d40258901121e3894001800f0d46041404a8009116a22e459387fb0ffe) (ReplayFast.packedGroup 6 0x23a01cc79b095600ac389800f12f208fc140803900f200ce001808f079e23bc0198383055900e63cd874b13a622d446c88b68067000c47783cf011e0e0c0bf402b801e014c0158031801e00b65ad879b16b900ae0078b65001e2d6c0078b1f09562d747e480a116b100968e88e730329007e0048b8916ea302c00ac6a31299003e456800280172cec4fd8b3916362d0c59b879b1f920282004c3630007007c00583fd0342000c01980528007000c007801f006600948df806316c9000e019800300161dea001c0330006007c0868b648007003c0018025084e002c1df88b90d5223d413d87ef213e0052001c033003e009400583bf0006002400791bf047e00ac01483e700de36845af400f801e00cc5b0402580160092015c90f003e003c0dc8642805304fc47d84930f7d007e01c803116ba007c0658029084e00c4005802d1746000c3ae890f00561e8416a88b90d522c245e18ce107560d440218dc50ab6092c82640438a1207d201fc7ff262e43546ef82b6805b00b401cc03100a500b60188b5d0056007c0658029084e00c448787a111721a8c0928b5901661bec7f09009022200b2015c02b0063007c0058031019500a600f800b019600961df8fb30005007e007800b008e2e8c001875d003e01245808b911736288c5a18b190f42109c1a88a7700ee327447a8bc314f6205411681eb1bbe25541be821f049617547ed401f808601440128047007e00a400f8713007224e45884039884e002c5d187a12152233445c846713e600e440a8bc2804b0094023c04716ca002c98a8102808f010c029801f0016030c0218af1008e010c00f8b5d11ea0e043898051084e32845e1827b0b7200e2028c00b1665011e0078b610087003c01988a9010500e621387ef213e1e840ca80390aca0cc45394039832a159464e889d06aa0a8433b89988067002c018c3bf0205007e00783a50016007c26d800f074a002c00f8029007e00c4584803904ee158c0048025127200cc59d403f8016029a01cc00f074a002c0b3801f00521b3c47a8c451196136c70286e7007237ac84f8b048053002c22240258016003c89b88cc803f00a400783a5006200fc0298277004a0fa45ae87a915e2002c1f389b302ce00041c0802b240e23d446688cb102a11641cf824105421e2c44e8c9d0b22427c00f8b36807f003c1d28053004a0fa45ae8af11366002c0b3800100562d64019c8cd119606cc47a8e05008e427c02840318016059c08140298052002c0b3800f074a040c085806100562d64007800b02760fdc46688cb08b21b741d3802d9e7e193a015c00f16c100a600783a51a864502012c00b02ce045a00bc439132900463788a25036a0a7a005c00b004a2f2c008400b802e3b2c01583a9001600a41e1402b802e01b40294017801e009400880170752002c01483c3056a2c0483a8033017e2baa014c011004a0afc05a828d05ed005e0128011094e00ac00b80290086021c03a89ef16022ba4558802d00ae2b343dd861905aa2bac0188deb007e1584577804d0126024400a86a9012900fe33087c5007e14446d082cd22b60212016c9ef002200ac30c802d15d501d60438029002e004403a802a810f004401588a9010e2bc204acc791171024e40b832d116e0b946f34091a0f20de2043c011004a00ac02188a9016e005c0148b6511ea158c00780870b062c244dc8deb1b924cac55d8ad7168a013404881eb102a180445a85b50cd502461be8f5b1195021e0048174808700440158683002200ac0218029002e01d641d806d11ea37ec6228b091bd626e400a4043802200ac4548af1002e003c01280110056198c308853d0b8604e429f845500ea22a45848043252d01d61f087c7067a0472021c6630c22170c29e853f021204e422a8449058e09a46598408802f004400b8042806327bc007929101263bc4354870c802f0044012802b006600a415f83810e26129c00b806d15762d945018ad700620b549958b45009a23d46fd822d047a24f44a78365010e04ac06b80ff0dd608c2036c011115200aa00bc02911ea003c008802b057e009405b803311524cac00080290e264a5c56b8481002e2d7c3ff8c9f1b6a25d47c14033857e3adc4e24025802200cc005802b004a0742019c011021a003c0128f611d823b2c03a8d1b074a101c00883c5005603243bf82bf1e9e1eec018803d015601345548655133e0bb43738230806331cc01940258062002c008802b01ca003c018800b00220094015890f11522d846fa806390aa2d7a02fcdab16b100c6008810d004b00c4110802500160f0c9d982b4804b004401280438d0600aa012c025002200ac018800f074a010c55c85830002018c03680e500be37ac4dc805080bf101c47a8ab3159e017c583406d804a00c403183e500862ae4000800f002200ac3ae8067074a2dec7bc8b1515c6381408c8903119a2e4c22c80eb1066216428081cb1239018e008802b01ca00940218ab901f6000400780310b060044015822100ce0e946a4806301de22a420984cb04aa22e2031c40711ea2ad45688b1d00bf181471f80510dce15d2021c025002200ac018800f00ce0e9445487c50a6e1e5446688cb063e116436e803307ca00fc48e8d2d036e044a019c5370f8a3394548864e804b00c4110800f074a0454008802b001e129c02f8c451116)) (q (ReplayFast.packedGroup 6 0x6fc6ac834e803b007401c403395ba0f34560401d800600744778001075201dc0198e19196204bc33181ef19fe010e0a48109148a0d046a184d8806701dc00e8001001e176c02b80330092454c05180c100860d04423809e80af2b9c1e68aca8067000c02480330de2015c52988ef00020ea445a88b70d3e104c3a280c906820d1c25f809f01024dbc2c5806104e103266a184d280ef007400083a900ee02a405ec00f16120ee455d40a9a18e02a40e38da3094902a600184f3174101de03b801c814712ac45a86a9163e2d6c0b08b5c80ef000c00788ab0692010c47788b708260a445fa402f95b60edc586401d8006007411f8001115600bc6b88077161a0ee455f40779e8a340c05183b9162227cc03b8b0e8147340c7a28ac313ce2b0403bc4070ae500be0078b59001e2d9400188ab003a04bc31a84ab001e08fc793801f8dca36e438888cc803b000c017823f094e000400e80771156000c00f800f175a11643e08b64803f454c255801f018e02a400a83cd15cd01de001801d047e000405180c71156000c00780bd0ba2211c03b40c795b60f3455f40bd9e4a027c18f936e8147000c18e810b09761efc6d7401d800608fc455801d0c6a02f405140c5801e2d9205ec4ab001e017c5ae8b5b16ca2d6440d80a08147000c000823f003a122404f834907521efc00780a30cde1914324853914da043c1ce8225054d028e24487bf013e042c6d7401d8006122404f88ab003a003c03d88470bcd027e00192e3098d0076001809f1156122400e87bf0c9e044400c85d1108e01dc5bb8b7516fe232c8e8857f119901de0478f450bce22dc5b286ab083e280c03b402f8146000c007802e8153279c5618acb157e3d140b040a3800622b40f94097818e12c43ef4001800200e203bc569119900ae0f786f10cc603143a08f430349000600188ab001e000404b846e8003003c000890f012e028c0154059811e017a000c001012e003c05a8b648027000c1e783a318c2193c2458a188003025c000800f08dd000604b84a7000203240d38077011e0a24015800f002602a402c86a3017a2aea02cc02b0002025c00780c9094e069c03b8059002502a600981a719fe023c02c805f1eaa02a202cc08f116e0a245b28b5b16be1d342968d2100b103261a4802b0f96003c00082b30192032e1d78b5a819300ac13b800f094e025c04780010efe01dc45b8421083e002404788b705122d7c5848b6516b62d146cf84fd035101de04782890bce22dc0c38b29164a1d346908076812f025c42a802a8173003c2004097801e2d9404b800f24b102b64ae8288812f00ac42a802b015a000405c87df018e003c04b8b1e818f000c1e7902b10ae28ea05cc02b015a12c40078b1f10aa025e04b85cb01722d9205ec00900021aa43538b4516ca2c7c5ad8ad71f92113204bc0bd012e024600188ad0121031600183dd0cc607bc8e980628187215c1138003121e019c3128253088e02fc26781e901ce0cf40ce815d003102fe0018447010211041a1924701c102f6015800f012e010420040af80062eb454a826b0766038494540ad908600aa04bc02b015a003c4878096815304d4584400180920002042c2c908b500060078085012201240158001001e243c42a80a3811e2f2c02f406b9bd601aa000c0850056028c007855d000202bc5b280a9163d02be0158085015e003c05b83a5009202d69278b1f16b62d845af82af180902be05780b5001e02145b28b1f00a32f1c02840b980a2186413f8e40816b00ac00780af016e021434683a4815f00ac056c003079e215c17b40a38006028c09740ab847e280c5b280a98c322d82053c7031e75028e75b802a8137000c3e4866d07be015451a91df0a62325407081428133000c13283d110790216042884b005502160018085013200ac42188ab08dd0266042802b0126025e3468b648127000c3e483cf101a14dc8de8092812b210c04c4093800621341374085878e00ae01c8049001e0214015809196662c7c5ad91d716c100ae049802b0bca028c01580850126003c5cf8091012e129c04a809b1bca12ac48782d500e6493c2108b09157607ac3c48b448147024c01585e50bfe064a04dc085001e024c015809711ce19842f280730bce1a7c41c8b5d0be602ba04bc085001e2d8204ac085173e00ac48782d509562c9c59290dd0e96347445b86a900ed024600188e7079e12344ea831124d2134a02ec05f01220172049c093007100ee161803b0d462dec59b91d716e9024e00188ab010a00ac487800f00be024c02ec05d16f5024e042802b121e0246351808c810b000c0428087915a014a042c049010e00ac422808508dd021e0158845010a074c015890f011e22d43518b3701362c8a042c2350055020e00183db03de1c84863407d811e017c487407780122c9403ac9d30e1901b697787448057000c455802a80c7000c0f783dd0cc60522030c0a30de642bc0d24057800623bc1e7807d03da1aec6ca8a151e4901464f98619162900560048014809322ac001402b801e2d94015800f03f500ae0158039801e014a015c00f16b6003c5b2800f16ba00e4015800f0f3612ac11f8281006e1d2c3cd867713a625e47e08b331576105c230817b0fde0c9201cc00f16b6003c01c8b5c808f073c3d14039801e00e45b24043800623bc1e784b51cba) (ReplayFast.packedGroup 6 0x12c2c988fc80a7000c01e88ad07be01543ea866d0c3a3abc2bc8a2508a6014637882a88077000c1ef803a807b09dc013803d001e2d9400b80cb009f0024047800107d222dc00f85e7085610a45ad8b0916be0ed4233835b0e9a40ec6908534802f000407480171a86102a01ec003004e0f7c005800f009e00f45c481f1060e2a7a027c00307be1e5c30f8634807b000c019803b8f962a4a00ec00101d2387c00b801c806718d48f384ab16662d6c5a28b5911022d744f18d05186a2a8472f87e3005719043ad4027800622b40138b64804700040748023081e0c642058c830fee0d3a013c02710de000c00588ad04ee2ccc5018b5b16120ed40bd82c916b9009e00590888047000c0008fb1000203a40b5401d800203a42058459092a233c00c86dd028d005e001800108263ec445c92db0d3e052a005c0031156000c00088ad0016004c00e801700a5007600183dd086e243c62a84872022218c175837f09a2039c0f1868e802f000c0058013000222b400b834d003a2d8400dc00914062b5c5b28b5b00360ac200ec0030026000400b834d0e26002c45684a7003900860568a1a803b18cc5018b6516b6006c5b08b091a3a203c45b800900d5005e001800b0026000445684a700ce005c097800900020fa45018ad716b62d145ac808d16c215644078d050d5a1c3445b401780060f7421b848109a60bac07a400b800622b402980030002004c18788ad07ba10dc00b8cff034e007400581ef11de13c426a84851489002e253800107d2007c0058015940600545b2401f8012023c2f392db05122d6c5a2818716be1d344e98e570e1900760018001115a10dc8f381ef11de018c27881091489005e001800100260c3c1ee88ad086e129c097848105ea454c00e80171b8e33f48368132803b0024255800107d2023c2f38d6f116e2d6c690818700e9004e0018001115a0a3a005c1590003000c45580210002004c00e803d0016003c5b0880f003d008600e8013000201941e58d1a803f004c200401d800622ac0008013003a003c00f401d8026000400e80810046000400e80130102002e0058845001e0082011ca1719c6203c05c401d8006071400e4021802611ba00ec0130016243c00e803b0071007601c80030016211445680208027000c45580030016004c00080231c32123400e83a9004e239c37f831101822ee2013c0010026008c019800b003a243c06386a306ea34740274023800622ac0018013001600040118a750191008e009800b0002003c01182c10035008e00780270016003c009890f00022114060805e8027000401180130179008e00188ab001e014c00180cd0046003c005827d004f002c02e890e8047000c007800b108a020c4558053004301f40054013800622ac001800b22ce004c2d08b9f1a26090401080271b2e26fa010c0090006002c416848d013e216c39e80130b42003c487802311ce0c44010402380f61332010cda71401004e0018a75001700041d48013001615b434980a1015e000a00fc0771665002e00188ab00060004009801f22d2002c0518023014a0f2c05d401f800622ac0008013003e02040058090803f000c0e2809c8037480c56b40138092003c00d800b00020ea400f802100ae007470c80850056004a027cac7079a2b8a015c00b0155004e17b86f9016e1f7c04b8013101a179c087869f009d0086001800b003602a409787df19fe00040648cb1254a0ea4030801f03de198c010854f00a2000c331802b0c22289429f82291bb6062a054c5db003f006c0078001003e00be55d83cd15ad007e007800b163e0e9400d8001013a032400f802e813b002c1d280010752350c7274085803a4bec1e681aa8037003c5b2800f03f6006c050807f80060a448c8401b8006028404e828d000622ac0688001017a003c029800300160214050800f01a20e9405580b50152006c3fd8da70465006e03f801b0d3e04f2054c003088e147c11980df018602fc0cc818f08a209b2042c00301a2028400583a5000204bc054800f0156021405a40d18006028400581290749028600188ab00c3002c021c00f00f1002e00080a100161ee4030400b8006028400083a900163864658812f19fe034447781ef0cc6010a068c00311560004050800b005e032465892a5001e007e7938a03003d03267a783b70301002e00080a1001602f2054c1810772346a005c00b014200041d480a9001e2d941cb800107520344064805281a3000c12f911881930124020884d0556032429e8cd08193000c07080d300be1cea050c0030142002c00083a9019215b4057ce4f063a128c6c0810b18e202ba064c003014746448c584a303ed028600580010752213417b4015802a2d6200ecf4f079a346a005c01d0016000400780ec810301941da818080c31c245a1400b803a00041d4800b00c20fbc2b6407787922b5a030c01d0016003c00082770d362cca01ecac107962ce2011c9231685002e00e800b000600042b68299063a2eb401184a31b0227e2005c0030016000400e80650796346c4df9089063a2a545d6803d048212843d38d290a420fb47cc400b8006018400e800f1156000403b86352112002a03bc07b095603442008b6516b6496c40d80a1163d018600e800f00020184024800b80160f2c55d406180060074844831d175a042c3df84a10c9e))) (q (q (ReplayFast.packedGroup 6 0x260178b6516b600245b04019800a0004007800d0031005600780150026022200cc8bb04aa22d200ac005001e01fa006c015001a023c00788b70512179c0c380190d4e2ccc214822f16c90066006808f001e179c45b80270016006c006808f000a003c45b85e7030e0a2400083e916be2d945ad80190e9a2aec02782171a4201540f5893b1612002c2ae8095168a2d640268aa10259006e006808f001e22dc2f382770033061c0478b5f16b640ec3a682e51a42151402b4015801e0034002808f116e129c00083e9003e2d7c5b28b5b012600a2006c843000b00140068001002a02cc00781c0802b0054002890f001a002c00780190ada12ac45d88b5116e36ac35386a916662d8455d8b5b16ba2b5c2148e4d153230c406781eb045a0e242a5837d126a19640e680608033243c2f2805c802b001448780010023211404788b5001e17bc03d4005801a00041f48011011e35bc00a8005249e22d40c384ab13a61d9c69081eb00aa06ec4d0801911962334103911108d611a45ff844b172500665738b910f4a2e6a00ac011011e003400a800f0036129c00c88b4803700540088d6f011e00041f488b70956179c35386a900350056008808f001e005400e802b004a2d92015c011011e003c45a88b7004f1c4c0254025801a00aa00ec00d0022003c253800107d22d940cd8b5c802b002c4d9932b1a5e0b42008c043001e003400a84ab0022006445a88b905d22ccc2158b5b16ba00b45b24019804a2d92008c00101d20064008803322d9006600a800f16ca003c006801d007500562558001001a003c2538159002a009c00c88b511720ba4023800d001e002c9958abb1cba00bc5b28b5b16ba2b5c5a2819f1e16013463c87e2802b002c4d98014804f00040ac84a700161a7c03d86a30d4e1aa45018abb005e2d945ad8b5d15ae23bc1568027168900b64db8bc0804f39cc033400d80020fa4007800d121e009c016808f016600dc92788b5030e2ccc3538a0316c22d745af8b09085208e44b5803e806f003c0068001005a243c01ac5ef00b100b6007800d108a243c5018b6111762d6c4408b5d05aa347435480cf13a639340dd81570675009e1478000801b003c03c886f0026003c13b800b09562aec5998b6516b600345ae4017801e005c5b2401b80aa274c16d8b81262e2e0a00cc4830596018a002cb8517022e240028b82801b0f2c0bd400b801600e2004c00915ad002e02480350cc600340078019004e00b40058b61041a006a005c019001e0034016800b16c209dc3bf8027006a198c5998a0316122d6c1da806b041a2d92016c0270032003c01a8713001600345cf802d00821a4c45a8b33006e280c5b08b5b11022d741988c310ece4b2c72682850a963f62020c02d004e00640078277116a00de0068b9f00161a9c3548b3314062d845848b5b11022d741da8bd313a639340f5805708c60d6a016c00d001e22ea013c00f006a198c0068001004e014c727810b00ca01bc24b83b30162193429f8078803300d4331800b0002243c01b86f100ea19142e1844f0a7a042400c813904d20b1c01689e8806b0034005800100b601dc02080351925010642f849910c2177446d4035801601f4007839b009200d445a800f16b600345b0869f0016243c649800100ee05c41b58b5e806b00344878001001e01dc3fd8073010221640b484430e0e04244c49345069e100c2c98041006a3784136407d80fa01da040cda100e501f6013800b001a00040298e4f021601bc50c8459092e193c6258c9280ef01240058001001e01d403b808b00b101de006807880eb003c006890f00f1002600482b080d70024170406780121132001c2fd0005019618e800280c7404400140618012037202bc0090a690156004870c80a72a5400140419f62000a01ec009043900ce21f8002805b0dec001402787a6000a006c0031156000400685ef0006021c0068845121e023c007805e801b012401c800f16ca003c006800b0ef5003600689e50005009659986a714062b5c5ad802516b9008e56b87b516b500360058023001a003c02f808f007a2d92006c00d0046069c005800f16ca009c01d801700824b6c5af8b5b0053013c58440278046003c0058b65000200a40194023818a00340118027001e002c1cd402780060004016800307a62f2400040238016003400780270076010445b802316b62c245af804f0f6a2b5a027c0090e9a22d40c3800107d2311c69089d312721c3201dcb331612235c8a984ab15ae2d6c5ac8b5d1ce634148e18640805b325424a84a8804f0004007801d25b6104c0138c95054605f2013c00100060f4c013402b89562ccc56b8b5b16b22d7455091c31ce634140158bc0804f393c14c80a70bd1003600180870006003401388ad005a2d9400188ad0196000c18b88ad04ee21bc00580ed16662d6c4f1803b1086023c2f38b5f188e1aa4022c207030500ee5ad8b5d095605ea016c003004e22b4006802d00762d92016c003013622b4016403b800622b404d829504ee21bc00584ab16662d6c5848b5d136e278c1da8172804f000c8c98027001e032c013803b001e002c13b804f007b210c019403b804e002c01d800f00662d92006c039007a014c022800c80970a245ad87490a5901163e58044801b000400686630bce1a7c0d6400d80060a5c0748a25001a) (ReplayFast.packedGroup 3 0x210c0024007801e000c0658017011e004c2f388b70d3e104c00280990002001c0b48c9480130f1c00240078632102c6418696800b01240188003809200e40028003121e003c004800b011e017c5e58b3316b62d845af91ff0016023c002800f0012000c000890f00be2f2c45b80b3116a2ccc214802116b6001c4ab8b5f16c201c45848749123600f431b81fd0a75002e0028855000500260078003121e000442280348007002c006800f004200540048005001e00642f3800d00021a7c005801b016e1bc40288f430d2e00742f58002803b01a4036401b8d3e0e945af8b6102e22d6a00cc015001a002c00780210032)) (q (ReplayFast.packedGroup 1 0xc0d380090c65000602480010006003c5eb4001809200040028011121d00160078013000e001404785e7116e2ccc354842914062d940228b5e800b) (ReplayFast.packedGroup 0 0x390092000400180230002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437641 : (runProg 6 (evenMask 217) (s2437641,get4 s2437641 0) p2437641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h42 h58 h59 h60 h61 h64 h107 h119 h122 h125 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437641 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z804 1),Z3916,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1457,Z2023⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u119 Z2890 119),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z973 u148 148),Z3988,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1561,Z2289⟩,⟨⟨Z501,Z3320,Z501,Z501⟩,⟨(R u7 Z1113 7),Z4062,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1718 u42 42),Z2418⟩,⟨⟨(R u6 Z648 6),Z3602,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1322,Z4147,Z1322,Z1322⟩,Z1866,Z2598⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2781,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z870,Z3936,Z870,Z870⟩,Z1491,Z2060⟩,⟨⟨(R u71 Z311 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z995,Z4006,Z995,Z995⟩,Z1584,Z2331⟩,⟨⟨Z537,Z3378,Z537,Z537⟩,⟨(R u119 (R u71 Z1156 71) 119),Z4081,(R u119 (R u71 Z1156 71) 119),(R u119 (R u71 Z1156 71) 119)⟩,Z1746,Z2450⟩,⟨⟨(R u7 Z688 7),Z3661,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1371 u89 89) u123 123),(R Z1902 u69 69),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2805,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z3952,Z898,Z898⟩,Z1513,(R u107 Z2205 107)⟩,⟨⟨(R u1 Z376 1),(R u122 Z3197 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z4025,Z1035,Z1035⟩,Z1623,Z2362⟩,⟨⟨Z574,Z3441,Z574,Z574⟩,⟨Z1198,Z4100,Z1198,Z1198⟩,Z1795,Z2483⟩,⟨⟨(R u71 Z727 71),Z3754,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1389,(R u70 Z1941 70),Z2670⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u119 Z2850 119),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z929,Z3970,Z929,Z929⟩,Z1538,(R u107 Z2254 107)⟩,⟨⟨Z450,Z3294,Z450,Z450⟩,⟨(R u6 Z1071 6),Z4043,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),Z2385⟩,⟨⟨Z613,Z3505,Z613,Z613⟩,⟨Z1237,(R Z4119 u42 42),Z1237,Z1237⟩,Z1831,Z2548⟩,⟨⟨Z768,Z3900,Z768,Z768⟩,Z1418,(R u71 Z1991 71),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2760,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z3922,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1476 u89 89) u125 125),Z2034⟩,⟨⟨(R u7 Z292 7),(R u119 Z2894 119),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z978,Z3992,Z978,Z978⟩,Z1565,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u107 Z507 107),Z3324,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u7 Z1124 7),(R Z4066 u42 42),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1724,Z2422⟩,⟨⟨(R u70 Z661 70),Z3610,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1334,Z4152,Z1334,Z1334⟩,Z1879,(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2786,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3940,Z876,Z876⟩,Z1496,(R u57 Z2081 57)⟩,⟨⟨Z315,(R u122 (R u121 Z2980 121) 122),Z315,Z315⟩,⟨Z1000,Z4012,Z1000,Z1000⟩,Z1589,Z2339⟩,⟨⟨(R Z551 u140 140),Z3385,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1172,Z4085,Z1172,Z1172⟩,(R Z1768 u43 43),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z697 7),Z3670,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1375,(R u6 Z1912 6),(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u119 Z2836 119),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z3956,Z905,Z905⟩,Z1519,(R (R u107 (R Z2219 u105 105) 107) u123 123)⟩,⟨⟨(R u1 Z386 1),Z3211,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1043,Z4030,Z1043,Z1043⟩,Z1628,Z2367⟩,⟨⟨Z578,Z3469,Z578,Z578⟩,⟨Z1207,Z4105,Z1207,Z1207⟩,Z1806,Z2487⟩,⟨⟨Z735,Z3793,Z735,Z735⟩,(R u60 Z1393 60),(R u70 Z1949 70),Z2679⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u119 Z2856 119),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z937,Z3976,Z937,Z937⟩,Z1543,Z2262⟩,⟨⟨Z460,Z3304,Z460,Z460⟩,⟨(R u6 Z1077 6),Z4048,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1655 1),Z2396⟩,⟨⟨Z622,Z3522,Z622,Z622⟩,⟨Z1280,Z4133,Z1280,Z1280⟩,Z1839,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z777,Z3904,Z777,Z777⟩,Z1428,(R u71 Z1999 71),(R (R (R Z2722 u55 55) u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2765,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3926,Z847,Z847⟩,(R (R Z1480 u89 89) u125 125),Z2042⟩,⟨⟨(R u7 Z297 7),Z2900,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z983,Z3998,Z983,Z983⟩,Z1570,Z2311⟩,⟨⟨(R u107 Z519 107),Z3351,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u71 Z1142 71),Z4071,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1731,Z2432⟩,⟨⟨(R u70 Z670 70),Z3633,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4157,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1884,(R u119 Z2627 119)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2791,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z3944,Z884,Z884⟩,Z1502,Z2156⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3158,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z4016,Z1004,Z1004⟩,(R (R Z1609 u64 64) u160 160),(R Z2354 u42 42)⟩,⟨⟨Z555,Z3412,Z555,Z555⟩,⟨Z1181,Z4090,Z1181,Z1181⟩,Z1775,Z2465⟩,⟨⟨(R u7 Z704 7),Z3697,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u60 Z1379 60),(R u6 Z1920 6),Z2660⟩⟩,⟨⟨⟨Z163,(R u119 Z2840 119),Z163,Z163⟩,⟨Z916,Z3962,Z916,Z916⟩,Z1529,Z2223⟩,⟨⟨(R u65 Z405 65),(R (R (R (R Z3237 u55 55) u59 59) u61 61) u191 191),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1053 u69 69),Z4034,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1634,Z2376⟩,⟨⟨Z596,Z3488,Z596,Z596⟩,⟨(R u57 Z1220 57),Z4109,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1822 u164 164),(R u57 Z2497 57)⟩,⟨⟨Z749,Z3854,Z749,Z749⟩,Z1403,Z1958,Z2686⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z947,Z3980,Z947,Z947⟩,Z1547,Z2276⟩,⟨⟨Z472,(R Z3311 u124 124),Z472,Z472⟩,⟨(R u70 Z1093 70),(R Z4052 u42 42),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),(R u107 Z2409 107)⟩,⟨⟨(R Z630 u69 69),Z3546,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1292 u58 58) u154 154),Z4138,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1847,(R u122 Z2578 122)⟩,⟨⟨Z786,Z3908,Z786,Z786⟩,Z1439,(R u119 (R u71 Z2004 71) 119),(R u119 Z2729 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2770,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3930,Z860,Z860⟩,Z1486,Z2049⟩,⟨⟨(R u71 Z303 71),Z2911,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z989,Z4002,Z989,Z989⟩,Z1575,(R Z2326 u125 125)⟩,⟨⟨Z529,Z3372,Z529,Z529⟩,⟨(R u71 Z1150 71),Z4076,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1742,Z2439⟩,⟨⟨(R u70 Z677 70),Z3642,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1354,Z4163,Z1354,Z1354⟩,Z1892,Z2648⟩⟩,⟨⟨⟨Z88,Z2800,Z88,Z88⟩,⟨Z894,Z3948,Z894,Z894⟩,Z1509,(R u122 Z2162 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1027 u5 5),Z4020,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1617,Z2358⟩,⟨⟨Z560,Z3422,Z560,Z560⟩,⟨Z1190,Z4095,Z1190,Z1190⟩,(R u107 Z1783 107),Z2473⟩,⟨⟨(R u71 Z720 71),Z3742,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u60 Z1385 60),(R u6 Z1925 6),(R u60 Z2664 60)⟩⟩,⟨⟨⟨Z189,(R u119 Z2845 119),Z189,Z189⟩,⟨Z924,Z3966,Z924,Z924⟩,Z1534,(R u60 Z2243 60)⟩,⟨⟨Z433,(R u119 Z3257 119),Z433,Z433⟩,⟨(R u6 Z1063 6),Z4039,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1638,Z2380⟩,⟨⟨(R Z604 u5 5),Z3498,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 Z1229 57),(R Z4115 u42 42),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1826,(R u57 Z2505 57)⟩,⟨⟨Z758,Z3896,Z758,Z758⟩,Z1409,(R u7 Z1973 7),(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z2885 u64 64) u184 184),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z952,Z3984,Z952,Z952⟩,Z1553,Z2281⟩,⟨⟨Z480,(R Z3316 u124 124),Z480,Z480⟩,⟨(R u70 Z1102 70),Z4057,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1696,(R u107 Z2413 107)⟩,⟨⟨(R u6 Z641 6),Z3555,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u122 Z1308 122),Z4142,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1851,Z2586⟩,⟨⟨Z792,Z3912,Z792,Z792⟩,(R (R Z1450 u61 61) u157 157),Z2016,(R (R Z2751 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2757,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z806 1),(R Z3917 u42 42),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1462,Z2025⟩,⟨⟨(R u7 Z285 7),(R u119 Z2891 119),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z975 u148 148),Z3989,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1562,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z503,Z3321,Z503,Z503⟩,⟨(R u7 Z1116 7),Z4063,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1720,(R u107 Z2419 107)⟩,⟨⟨(R u6 Z650 6),Z3603,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1327,Z4148,Z1327,Z1327⟩,Z1869,Z2610⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3937,Z872,Z872⟩,Z1492,Z2061⟩,⟨⟨(R u71 Z312 71),(R u122 (R u121 Z2977 121) 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z996,Z4007,Z996,Z996⟩,Z1585,Z2332⟩,⟨⟨Z538,Z3380,Z538,Z538⟩,⟨Z1163,Z4082,Z1163,Z1163⟩,Z1749,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z691 7),Z3663,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1372 u89 89) u123 123),(R Z1904 u69 69),Z2653⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u119 Z2833 119),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z900,Z3953,Z900,Z900⟩,Z1516,(R u107 Z2214 107)⟩,⟨⟨(R u1 Z377 1),Z3200,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1037,Z4026,Z1037,Z1037⟩,Z1624,Z2363⟩,⟨⟨Z575,Z3443,Z575,Z575⟩,⟨Z1200,Z4101,Z1200,Z1200⟩,Z1799,Z2484⟩,⟨⟨(R u71 Z729 71),Z3755,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u60 Z1390 60),(R u70 Z1944 70),Z2674⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u119 Z2853 119),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z931,Z3971,Z931,Z931⟩,Z1539,(R u107 Z2256 107)⟩,⟨⟨Z451,Z3298,Z451,Z451⟩,⟨(R u6 Z1073 6),Z4044,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1649 1),Z2386⟩,⟨⟨Z616,Z3517,Z616,Z616⟩,⟨Z1269,(R Z4121 u42 42),Z1269,Z1269⟩,Z1833,Z2551⟩,⟨⟨Z771,Z3901,Z771,Z771⟩,(R Z1424 u124 124),(R u71 Z1993 71),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2761,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3923,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1477 u89 89) u125 125),Z2035⟩,⟨⟨(R u7 Z294 7),(R u119 Z2895 119),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z979,(R Z3993 u42 42),Z979,Z979⟩,Z1566,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u107 Z510 107),Z3325,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u7 Z1127 7),Z4068,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1725,Z2424⟩,⟨⟨(R u70 Z664 70),Z3611,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1336,Z4153,Z1336,Z1336⟩,Z1880,(R (R (R Z2619 u55 55) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2787,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3941,Z878,Z878⟩,Z1497,(R u57 Z2083 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u122 (R u121 Z2981 121) 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z4013,Z1001,Z1001⟩,Z1590,Z2343⟩,⟨⟨(R Z552 u140 140),Z3386,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1174,Z4086,Z1174,Z1174⟩,(R Z1770 u43 43),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 Z700 7),Z3689,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1376,(R u6 Z1914 6),Z2657⟩⟩,⟨⟨⟨Z141,(R u119 Z2837 119),Z141,Z141⟩,⟨Z907,(R Z3957 u42 42),Z907,Z907⟩,Z1520,(R (R u107 (R Z2220 u105 105) 107) u123 123)⟩,⟨⟨(R Z391 u137 137),(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1045,Z4031,Z1045,Z1045⟩,Z1629,Z2368⟩,⟨⟨Z579,Z3470,Z579,Z579⟩,⟨Z1210,Z4106,Z1210,Z1210⟩,Z1812,(R u57 Z2490 57)⟩,⟨⟨Z739,Z3811,Z739,Z739⟩,(R u60 Z1394 60),(R u70 Z1950 70),Z2680⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u119 Z2857 119),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z939,Z3977,Z939,Z939⟩,Z1544,Z2264⟩,⟨⟨Z463,Z3305,Z463,Z463⟩,⟨(R u70 Z1086 70),Z4049,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1658 1),Z2398⟩,⟨⟨Z625,Z3524,Z625,Z625⟩,⟨Z1286,Z4134,Z1286,Z1286⟩,Z1842,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z778,Z3905,Z778,Z778⟩,Z1430,(R u119 (R u71 Z2000 71) 119),(R (R (R Z2724 u55 55) u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2766,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3927,Z854,Z854⟩,Z1481,Z2043⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2902,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,Z3999,Z984,Z984⟩,Z1571,Z2317⟩,⟨⟨Z521,Z3352,Z521,Z521⟩,⟨(R u71 Z1144 71),Z4072,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1733,Z2435⟩,⟨⟨(R u70 Z673 70),Z3635,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4158,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1886,(R u119 Z2639 119)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2792,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z3945,Z886,Z886⟩,Z1505,(R u122 Z2157 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3178,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1019,Z4017,Z1019,Z1019⟩,(R (R Z1610 u64 64) u160 160),(R Z2355 u42 42)⟩,⟨⟨Z556,Z3413,Z556,Z556⟩,⟨Z1184,(R Z4091 u42 42),Z1184,Z1184⟩,(R u107 Z1777 107),Z2469⟩,⟨⟨(R u7 Z706 7),Z3701,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1381,(R u6 Z1921 6),(R u60 Z2661 60)⟩⟩,⟨⟨⟨Z164,(R u119 Z2841 119),Z164,Z164⟩,⟨Z919,Z3963,Z919,Z919⟩,Z1530,(R u60 Z2240 60)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u119 Z3245 119),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1054 u69 69),Z4035,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1635,Z2377⟩,⟨⟨Z599,Z3489,Z599,Z599⟩,⟨(R u57 Z1223 57),Z4111,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1823 u164 164),(R u57 Z2499 57)⟩,⟨⟨Z751,Z3866,Z751,Z751⟩,Z1404,(R u7 Z1962 7),Z2689⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z949,Z3981,Z949,Z949⟩,Z1549,Z2277⟩,⟨⟨Z473,(R Z3312 u124 124),Z473,Z473⟩,⟨(R u70 Z1095 70),Z4054,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1679 65),Z2410⟩,⟨⟨Z633,Z3547,Z633,Z633⟩,⟨(R (R Z1293 u58 58) u154 154),Z4139,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1848,Z2579⟩,⟨⟨Z787,Z3909,Z787,Z787⟩,Z1440,Z2011,(R u119 Z2730 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2771,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3931,Z863,Z863⟩,Z1487,Z2051⟩,⟨⟨(R u71 Z308 71),(R u57 Z2926 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z990,Z4003,Z990,Z990⟩,Z1576,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z532,Z3373,Z532,Z532⟩,⟨(R u119 (R u71 Z1152 71) 119),Z4077,(R u119 (R u71 Z1152 71) 119),(R u119 (R u71 Z1152 71) 119)⟩,Z1743,Z2440⟩,⟨⟨(R u70 Z679 70),Z3644,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1356,Z4164,Z1356,Z1356⟩,Z1895,(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z3949,Z895,Z895⟩,Z1510,(R u122 Z2163 122)⟩,⟨⟨Z368,(R (R (R Z3183 u58 58) u61 61) u190 190),Z368,Z368⟩,⟨(R Z1028 u5 5),(R Z4021 u42 42),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1619,Z2359⟩,⟨⟨Z563,Z3424,Z563,Z563⟩,⟨Z1191,Z4096,Z1191,Z1191⟩,Z1784,Z2474⟩,⟨⟨(R u71 Z721 71),Z3743,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1386,(R u70 Z1935 70),(R u60 Z2665 60)⟩⟩,⟨⟨⟨Z190,(R u119 Z2846 119),Z190,Z190⟩,⟨Z925,Z3967,Z925,Z925⟩,Z1535,(R u107 Z2250 107)⟩,⟨⟨(R Z443 u42 42),(R (R Z3260 u123 123) u125 125),(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u6 Z1065 6),Z4040,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1639,Z2381⟩,⟨⟨Z609,Z3500,Z609,Z609⟩,⟨(R u57 Z1231 57),(R Z4116 u42 42),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1827,(R u57 Z2506 57)⟩,⟨⟨Z760,Z3897,Z760,Z760⟩,Z1412,(R u7 Z1976 7),(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u119 Z2887 119),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z958,Z3985,Z958,Z958⟩,Z1555,Z2283⟩,⟨⟨Z486,Z3317,Z486,Z486⟩,⟨(R u70 Z1103 70),Z4058,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1699,(R u107 Z2414 107)⟩,⟨⟨(R u6 Z642 6),Z3560,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u122 Z1313 122),Z4143,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1852,(R u122 Z2587 122)⟩,⟨⟨(R u1 Z795 1),Z3913,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1451 u61 61) u157 157),Z2017,Z2753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2758,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z814 u145 145),(R Z3918 u42 42),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1468,Z2028⟩,⟨⟨(R u7 Z286 7),(R u119 Z2892 119),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z976 u148 148),Z3990,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1563,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u107 Z504 107),Z3322,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u7 Z1118 7),Z4064,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1721,(R u107 Z2420 107)⟩,⟨⟨(R u6 Z651 6),Z3606,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1328,Z4149,Z1328,Z1328⟩,(R Z1874 u5 5),(R (R (R Z2615 u55 55) u59 59) u179 179)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2783,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3938,Z873,Z873⟩,Z1493,Z2062⟩,⟨⟨(R u71 Z313 71),(R u122 (R u121 Z2978 121) 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z4008,Z998,Z998⟩,Z1586,Z2333⟩,⟨⟨Z540,Z3382,Z540,Z540⟩,⟨Z1168,Z4083,Z1168,Z1168⟩,Z1752,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u7 Z694 7),Z3665,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1373 u123 123),Z1905,Z2654⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u119 Z2834 119),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z3954,Z902,Z902⟩,Z1517,(R (R u107 (R Z2217 u105 105) 107) u123 123)⟩,⟨⟨(R u1 Z379 1),(R u122 Z3202 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,Z4027,Z1039,Z1039⟩,Z1625,Z2365⟩,⟨⟨Z576,Z3445,Z576,Z576⟩,⟨Z1202,(R Z4102 u42 42),Z1202,Z1202⟩,Z1800,Z2485⟩,⟨⟨(R u71 Z730 71),Z3756,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u60 Z1391 60),(R u70 Z1946 70),Z2676⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u119 Z2854 119),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z933,Z3972,Z933,Z933⟩,Z1540,(R u107 Z2258 107)⟩,⟨⟨Z457,Z3299,Z457,Z457⟩,⟨(R u6 Z1074 6),Z4046,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1650 1),Z2390⟩,⟨⟨Z618,Z3519,Z618,Z618⟩,⟨Z1274,(R Z4122 u42 42),Z1274,Z1274⟩,Z1835,Z2560⟩,⟨⟨Z772,Z3902,Z772,Z772⟩,(R Z1425 u124 124),(R u119 (R u71 Z1994 71) 119),Z2710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2762,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3924,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1478 u125 125),Z2038⟩,⟨⟨(R u7 Z295 7),Z2896,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z981,(R Z3994 u42 42),Z981,Z981⟩,Z1567,Z2304⟩,⟨⟨(R u107 Z513 107),Z3327,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R (R Z1132 u55 55) u151 151),Z4069,(R (R Z1132 u55 55) u151 151),(R (R Z1132 u55 55) u151 151)⟩,Z1727,(R u107 Z2425 107)⟩,⟨⟨(R u70 Z667 70),Z3613,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1339,Z4154,Z1339,Z1339⟩,Z1881,(R (R (R Z2620 u55 55) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2788,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3942,Z880,Z880⟩,Z1499,(R (R Z2086 u42 42) u43 43)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 (R u121 Z2982 121) 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z4014,Z1002,Z1002⟩,Z1595,Z2345⟩,⟨⟨(R Z553 u140 140),Z3388,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1176,Z4088,Z1176,Z1176⟩,(R Z1772 u43 43),Z2463⟩,⟨⟨(R u7 Z701 7),Z3690,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1377,(R u6 Z1915 6),(R u60 Z2658 60)⟩⟩,⟨⟨⟨Z161,(R u119 Z2838 119),Z161,Z161⟩,⟨Z911,(R Z3958 u42 42),Z911,Z911⟩,Z1522,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨(R u65 Z396 65),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z4032,Z1048,Z1048⟩,Z1632,Z2369⟩,⟨⟨Z580,Z3471,Z580,Z580⟩,⟨Z1212,Z4107,Z1212,Z1212⟩,(R Z1820 u164 164),(R u57 Z2493 57)⟩,⟨⟨Z745,Z3817,Z745,Z745⟩,(R u60 Z1395 60),(R u70 Z1951 70),Z2683⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u119 Z2858 119),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z942,Z3978,Z942,Z942⟩,Z1545,Z2267⟩,⟨⟨Z468,Z3306,Z468,Z468⟩,⟨(R u70 Z1089 70),Z4050,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1661 u161 161),(R Z2404 u43 43)⟩,⟨⟨(R Z627 u69 69),Z3525,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1290 u154 154),Z4135,(R Z1290 u154 154),(R Z1290 u154 154)⟩,Z1845,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z781,Z3906,Z781,Z781⟩,Z1431,(R u71 Z2002 71),(R (R Z2725 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3928,Z856,Z856⟩,Z1482,Z2045⟩,⟨⟨(R u71 Z301 71),Z2903,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z985,Z4000,Z985,Z985⟩,Z1572,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z527,Z3353,Z527,Z527⟩,⟨(R u119 (R u71 Z1146 71) 119),Z4073,(R u119 (R u71 Z1146 71) 119),(R u119 (R u71 Z1146 71) 119)⟩,Z1736,Z2436⟩,⟨⟨(R u70 Z674 70),Z3639,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4160,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1889,(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2793,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3946,Z889,Z889⟩,Z1507,(R u122 Z2160 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1022,Z4018,Z1022,Z1022⟩,(R (R Z1612 u64 64) u160 160),Z2356⟩,⟨⟨Z558,Z3415,Z558,Z558⟩,⟨Z1186,Z4093,Z1186,Z1186⟩,Z1778,Z2471⟩,⟨⟨(R u71 Z714 71),Z3703,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u60 Z1382 60),(R u6 Z1923 6),(R u60 Z2662 60)⟩⟩,⟨⟨⟨Z187,(R u119 Z2843 119),Z187,Z187⟩,⟨Z921,Z3964,Z921,Z921⟩,Z1532,Z2241⟩,⟨⟨Z421,(R u119 Z3246 119),Z421,Z421⟩,⟨Z1057,Z4036,Z1057,Z1057⟩,Z1636,Z2378⟩,⟨⟨(R Z601 u5 5),Z3491,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1225 57),Z4112,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1824 u164 164),(R u57 Z2502 57)⟩,⟨⟨Z752,Z3868,Z752,Z752⟩,Z1406,(R u7 Z1965 7),Z2692⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z950,Z3982,Z950,Z950⟩,Z1550,Z2278⟩,⟨⟨Z474,(R Z3313 u124 124),Z474,Z474⟩,⟨(R u70 Z1097 70),Z4055,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1687 u105 105) u113 113),Z2411⟩,⟨⟨(R u6 Z635 6),Z3548,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1294 u58 58) u154 154),Z4140,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1849,(R u122 Z2581 122)⟩,⟨⟨Z789,Z3910,Z789,Z789⟩,Z1442,Z2013,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3932,Z866,Z866⟩,Z1488,Z2054⟩,⟨⟨(R u71 Z309 71),(R u57 Z2927 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z4004,Z992,Z992⟩,Z1578,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z533,Z3375,Z533,Z533⟩,⟨(R u71 Z1153 71),Z4078,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1744,Z2444⟩,⟨⟨Z682,Z3645,Z682,Z682⟩,⟨Z1365,Z4167,Z1365,Z1365⟩,(R Z1900 u69 69),Z2650⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z896,Z3950,Z896,Z896⟩,Z1511,(R Z2165 u105 105)⟩,⟨⟨(R u1 Z370 1),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z4023,Z1032,Z1032⟩,Z1620,Z2360⟩,⟨⟨Z564,Z3425,Z564,Z564⟩,⟨Z1194,Z4097,Z1194,Z1194⟩,(R u107 Z1786 107),Z2480⟩,⟨⟨(R u71 Z723 71),Z3746,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1387,(R u70 Z1938 70),Z2666⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u119 Z2847 119),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z926,Z3968,Z926,Z926⟩,Z1536,(R u107 Z2251 107)⟩,⟨⟨(R Z446 u42 42),Z3292,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R u6 Z1067 6),Z4041,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,Z2382⟩,⟨⟨Z610,Z3501,Z610,Z610⟩,⟨(R u57 Z1232 57),(R Z4117 u42 42),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1828,Z2541⟩,⟨⟨Z761,Z3898,Z761,Z761⟩,Z1413,(R (R Z1979 u55 55) u167 167),(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u119 Z2888 119),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z963,Z3986,Z963,Z963⟩,Z1558,Z2285⟩,⟨⟨(R Z496 u43 43),Z3318,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1105,Z4059,Z1105,Z1105⟩,Z1705,(R u107 Z2415 107)⟩,⟨⟨(R u6 Z644 6),Z3598,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u122 Z1315 122),Z4145,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1860,(R Z2590 u113 113)⟩,⟨⟨(R u1 Z798 1),Z3914,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1453 u61 61) u157 157),Z2019,Z2754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2759,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z821 65),Z3921,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1475 u89 89),Z2033⟩,⟨⟨(R u7 Z287 7),(R u119 Z2893 119),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z977 u148 148),Z3991,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1564,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z506,Z3323,Z506,Z506⟩,⟨(R u7 Z1122 7),Z4065,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1722,(R u107 Z2421 107)⟩,⟨⟨(R u6 Z653 6),Z3608,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1333,Z4151,Z1333,Z1333⟩,(R Z1875 u5 5),(R (R (R Z2616 u55 55) u59 59) u179 179)⟩⟩,⟨⟨⟨Z35,Z2785,Z35,Z35⟩,⟨Z875,Z3939,Z875,Z875⟩,Z1494,Z2063⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u122 (R u121 Z2979 121) 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,Z4011,Z999,Z999⟩,Z1587,Z2337⟩,⟨⟨(R Z550 u140 140),Z3384,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1170,Z4084,Z1170,Z1170⟩,Z1758,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z695 7),Z3668,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1374 u89 89) u123 123),(R u6 Z1909 6),(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u119 Z2835 119),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z903,Z3955,Z903,Z903⟩,Z1518,(R u107 (R Z2218 u105 105) 107)⟩,⟨⟨(R u1 Z383 1),(R Z3208 u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1041,Z4028,Z1041,Z1041⟩,Z1626,Z2366⟩,⟨⟨Z577,Z3446,Z577,Z577⟩,⟨Z1204,Z4104,Z1204,Z1204⟩,Z1803,Z2486⟩,⟨⟨(R u71 Z732 71),Z3757,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1392,(R u70 Z1947 70),Z2677⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u119 Z2855 119),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z935,Z3975,Z935,Z935⟩,Z1541,Z2260⟩,⟨⟨Z459,Z3300,Z459,Z459⟩,⟨(R u6 Z1076 6),Z4047,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),Z2392⟩,⟨⟨Z619,Z3521,Z619,Z619⟩,⟨Z1277,Z4132,Z1277,Z1277⟩,Z1837,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z775,Z3903,Z775,Z775⟩,(R Z1427 u124 124),(R u71 Z1997 71),(R (R (R Z2721 u55 55) u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2764,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3925,Z845,Z845⟩,(R (R Z1479 u89 89) u125 125),Z2039⟩,⟨⟨(R u7 Z296 7),Z2897,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z982,Z3997,Z982,Z982⟩,Z1569,Z2306⟩,⟨⟨(R u107 Z516 107),Z3328,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u71 Z1139 71),Z4070,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1730,(R u107 Z2427 107)⟩,⟨⟨(R u70 Z668 70),Z3632,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4156,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,Z1883,(R u119 Z2626 119)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2790,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3943,Z882,Z882⟩,Z1500,(R u122 Z2155 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R u122 Z2998 122) u124 124),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z4015,Z1003,Z1003⟩,Z1601,(R Z2351 u42 42)⟩,⟨⟨Z554,Z3390,Z554,Z554⟩,⟨Z1178,Z4089,Z1178,Z1178⟩,(R u107 Z1774 107),Z2464⟩,⟨⟨(R u7 Z703 7),Z3696,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1378,(R u6 Z1918 6),Z2659⟩⟩,⟨⟨⟨Z162,(R u119 Z2839 119),Z162,Z162⟩,⟨Z913,Z3961,Z913,Z913⟩,Z1523,(R (R u107 (R Z2222 u105 105) 107) u123 123)⟩,⟨⟨(R u65 Z399 65),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z4033,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1633,Z2371⟩,⟨⟨Z590,Z3472,Z590,Z590⟩,⟨Z1213,Z4108,Z1213,Z1213⟩,(R Z1821 u164 164),(R u57 Z2496 57)⟩,⟨⟨Z746,Z3823,Z746,Z746⟩,Z1402,Z1952,Z2685⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2859,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z945,Z3979,Z945,Z945⟩,Z1546,(R Z2275 u124 124)⟩,⟨⟨Z469,Z3310,Z469,Z469⟩,⟨(R u70 Z1091 70),Z4051,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),(R Z2408 u43 43)⟩,⟨⟨(R Z628 u69 69),Z3545,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4136,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1846,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z784,Z3907,Z784,Z784⟩,Z1436,(R u119 (R u71 Z2003 71) 119),(R (R (R Z2726 u55 55) u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2768,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3929,Z858,Z858⟩,Z1485,Z2048⟩,⟨⟨(R u71 Z302 71),Z2904,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z986,Z4001,Z986,Z986⟩,Z1573,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z528,Z3359,Z528,Z528⟩,⟨(R u71 Z1148 71),Z4075,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1741,Z2437⟩,⟨⟨(R u70 Z676 70),Z3641,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1353,Z4161,Z1353,Z1353⟩,Z1890,Z2647⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2794,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z3947,Z892,Z892⟩,Z1508,Z2161⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1025 u5 5),Z4019,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1613 u64 64) u160 160),Z2357⟩,⟨⟨Z559,Z3417,Z559,Z559⟩,⟨Z1187,Z4094,Z1187,Z1187⟩,(R u107 Z1780 107),Z2472⟩,⟨⟨(R u71 Z717 71),Z3706,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u60 Z1384 60),(R u6 Z1924 6),Z2663⟩⟩,⟨⟨⟨Z188,(R u119 Z2844 119),Z188,Z188⟩,⟨Z922,Z3965,Z922,Z922⟩,Z1533,(R u60 Z2242 60)⟩,⟨⟨Z424,Z3247,Z424,Z424⟩,⟨(R u6 Z1060 6),(R Z4037 u42 42),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1637,Z2379⟩,⟨⟨(R Z602 u5 5),Z3495,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1226 57),(R Z4114 u42 42),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1825 u164 164),(R u57 Z2503 57)⟩,⟨⟨Z755,Z3895,Z755,Z755⟩,Z1407,(R u7 Z1967 7),(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z3983,Z951,Z951⟩,Z1552,Z2280⟩,⟨⟨Z477,(R Z3315 u124 124),Z477,Z477⟩,⟨(R u70 Z1100 70),Z4056,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1693,Z2412⟩,⟨⟨(R u6 Z638 6),Z3550,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4141,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1850,(R u122 Z2582 122)⟩,⟨⟨Z790,Z3911,Z790,Z790⟩,Z1445,Z2014,(R u119 Z2742 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2777,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3935,Z868,Z868⟩,Z1490,Z2059⟩,⟨⟨(R u71 Z310 71),(R u57 Z2928 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z993,Z4005,Z993,Z993⟩,Z1579,Z2329⟩,⟨⟨Z534,Z3376,Z534,Z534⟩,⟨(R u119 (R u71 Z1155 71) 119),(R Z4079 u42 42),(R u119 (R u71 Z1155 71) 119),(R u119 (R u71 Z1155 71) 119)⟩,Z1745,Z2446⟩,⟨⟨Z686,Z3651,Z686,Z686⟩,(R (R Z1370 u89 89) u123 123),(R Z1901 u69 69),Z2651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2804,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z3951,Z897,Z897⟩,Z1512,(R u107 Z2203 107)⟩,⟨⟨(R u1 Z373 1),(R u122 Z3196 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1034,Z4024,Z1034,Z1034⟩,Z1621,Z2361⟩,⟨⟨Z569,Z3427,Z569,Z569⟩,⟨Z1196,Z4098,Z1196,Z1196⟩,(R u107 Z1789 107),Z2482⟩,⟨⟨(R u71 Z726 71),Z3749,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u60 Z1388 60),(R u70 Z1940 70),(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u119 Z2849 119),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z928,Z3969,Z928,Z928⟩,Z1537,(R u107 Z2253 107)⟩,⟨⟨Z448,Z3293,Z448,Z448⟩,⟨(R u6 Z1069 6),Z4042,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),Z2384⟩,⟨⟨Z612,Z3503,Z612,Z612⟩,⟨(R u57 Z1235 57),(R Z4118 u42 42),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1830,Z2542⟩,⟨⟨Z763,Z3899,Z763,Z763⟩,Z1415,(R u71 Z1988 71),(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u119 Z2889 119),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z972 u148 148),Z3987,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1560,Z2287⟩,⟨⟨(R Z500 u43 43),Z3319,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨Z1110,Z4061,Z1110,Z1110⟩,(R Z1715 u42 42),Z2416⟩,⟨⟨(R u6 Z647 6),Z3599,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1316 u89 89),Z4146,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1863,Z2594⟩,⟨⟨(R u1 Z802 1),Z3915,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1454 u61 61) u157 157),Z2022,Z2755⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437641 ok2437641)
