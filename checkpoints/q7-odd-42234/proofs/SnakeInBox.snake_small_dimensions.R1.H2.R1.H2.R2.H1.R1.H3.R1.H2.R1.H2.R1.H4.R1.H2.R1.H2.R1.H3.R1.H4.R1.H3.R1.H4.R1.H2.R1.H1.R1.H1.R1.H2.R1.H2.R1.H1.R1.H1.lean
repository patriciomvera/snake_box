import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2312686 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 106115288604825) (lf 6241820701) (lf 3391773)) (node (lf 101715094446217) (lf 1663175) (lf 130857387475110) (lf 3391835)) (node (lf 88521290514584) (lf 14698520779) (lf 7449927727) (lf 3473791)) (node (lf 4094009381) (lf 12544200348022960848916) (lf 140754468700348) (lf 138552693194836))) (node (node (lf 13691617436) (lf 104466222497946) (lf 122610245099727) (lf 3260721)) (node (lf 1286173) (lf 125907840344261) (lf 1925227) (lf 3506533)) (node (lf 1368103) (lf 14027432139) (lf 1076488969238724782) (lf 1376296)) (node (lf 3154468903) (lf 1540278906820018198) (lf 1153061708313116862) (lf 128658162139236))) (node (node (lf 10470228117) (lf 1564735) (lf 6913040483) (lf 3178821)) (node (lf 12684861589) (lf 127007486189767) (lf 130857655943338) (lf 3441009)) (node (lf 10920724719606218145800) (lf 7449731147) (lf 25233924152) (lf 1785946)) (node (lf 3288719401) (lf 136903762026649) (lf 3350935) (lf 3288719401))) (node (node (lf 14362542231) (lf 1581121) (lf 1062977070777794724) (lf 3195211)) (node (lf 14966579355) (lf 128107668906183) (lf 139104127639757) (lf 3539321)) (node (lf 8560081976655523119240) (lf 5436448841) (lf 8523833451) (lf 139650862661696)) (node (lf 4228325399) (lf 122610245001371) (lf 3326221) (lf 4228325399)))) (node (node (node (lf 145140366901257) (lf 105565532782744) (lf 121510733455565) (lf 3309861)) (node (lf 7969714099905612644488) (lf 55531042054213) (lf 136904835915977) (lf 3318163)) (node (lf 2617548835) (lf 15772278987) (lf 69826438291535) (lf 1245208)) (node (lf 12684992683) (lf 119311307415701) (lf 1720444884832075838) (lf 126458199326806))) (node (node (lf 1695903) (lf 1423172670715166748) (lf 140202699612319) (lf 3424567)) (node (lf 4093911069) (lf 1630279) (lf 109411845445267746617638954) (lf 3457383)) (node (lf 6912548903) (lf 14027432133) (lf 7449976881) (lf 117659019165736)) (node (lf 11879702699) (lf 122060287959190) (lf 141304358969537) (lf 128658296356966))) (node (node (lf 1237015) (lf 69823350956079) (lf 6913024035) (lf 3342661)) (node (lf 1302559) (lf 15503909063) (lf 7315742797) (lf 3359091)) (node (lf 128104447402149) (lf 14966989007) (lf 141303956185305) (lf 2031736)) (node (lf 4362477613) (lf 1117012018962530456) (lf 3514795) (lf 4362477613))) (node (node (lf 18143619768341) (lf 11806208975238511067168) (lf 61029808365639) (lf 3391829)) (node (lf 8191210140627843104918) (lf 128106595131529) (lf 1135037413930598604) (lf 3277179)) (node (lf 1400875) (lf 14027440332) (lf 2072701) (lf 125357748158536)) (node (lf 170428060712982) (lf 120960977551514) (lf 3260687) (lf 170428060712982)))) (node (node (node (lf 13423018121) (lf 1564861) (lf 139103053766813) (lf 3408169)) (node (lf 7969822190145161560200) (lf 1459221260487196741) (lf 136904835899561) (lf 3473761)) (node (lf 55528088969251) (lf 5167996997) (lf 131407411994831) (lf 117657945423896)) (node (lf 12684992677) (lf 118761551593620) (lf 1720444884832075838) (lf 139652339056726))) (node (node (lf 1812111379) (lf 12953559213) (lf 1004422578034032798) (lf 3178813)) (node (lf 6241624093) (lf 56630687948871) (lf 131407546245323) (lf 3391851)) (node (lf 10847144907794660253730) (lf 15906480325) (lf 202317522141232) (lf 128654135607336)) (node (lf 11745452199) (lf 119311441764553) (lf 141304291852480) (lf 136355146301546))) (node (node (lf 5838675991) (lf 12953575599) (lf 1603340847750594628) (lf 3293511)) (node (lf 4228112407) (lf 44535120453701) (lf 7315693645) (lf 3506547)) (node (lf 128105521160359) (lf 16040714443) (lf 140754200363224) (lf 116561118134336)) (node (lf 106114751783085) (lf 12765696388745191374922) (lf 3211529) (lf 106114751783085))) (node (node (lf 10330428900450345598984) (lf 7121298999747529801888) (lf 1612345298024710182) (lf 3539285)) (node (lf 35736342732825) (lf 8560226109437932765320) (lf 1135037413527748780) (lf 3441021)) (node (lf 15772000427) (lf 6107603027) (lf 1711436586065559612) (lf 138551887888456)) (node (lf 4362543129) (lf 6241869901) (lf 3326229) (lf 4362543129)))) (node (node (node (lf 147339658756124) (lf 1564843) (lf 995415378645057692) (lf 3309867)) (node (lf 10671595675) (lf 14295867589) (lf 1117020816129425576) (lf 3375461)) (node (lf 125905692598437) (lf 7315529805) (lf 140203773452495) (lf 128653061865496)) (node (lf 1433647) (lf 188022327492678) (lf 140203773386943) (lf 136354072559706))) (node (node (lf 46731190509587) (lf 16980091037) (lf 23623073872) (lf 3440961)) (node (lf 12684861595) (lf 13893181639) (lf 130857723322570) (lf 3285391)) (node (lf 15436464295) (lf 5436465227) (lf 811091) (lf 1572928)) (node (lf 16040452263) (lf 119311441666201) (lf 3195139) (lf 139654620758136))) (node (node (lf 5838725143) (lf 140200686117023) (lf 130307766132933) (lf 3424585)) (node (lf 12819112095) (lf 1477224663142154248) (lf 110016824868412175078228012) (lf 3424633)) (node (lf 128104447385737) (lf 8781650092566125297862) (lf 1153058409375531192) (lf 126456722931776)) (node (lf 105564995961004) (lf 12765696388194831515674) (lf 3195149) (lf 105564995961004))) (node (node (lf 101715094462601) (lf 9445602264933327044768) (lf 130857454854342) (lf 3473751)) (node (lf 10625612834976808796184) (lf 1663051) (lf 7449960527) (lf 3359103)) (node (lf 3288703019) (lf 1744981) (lf 141304224522429) (lf 125358553464916)) (node (lf 8120639513) (lf 68725718605909) (lf 3522841) (lf 8120639513))))) (node (node (node (node (lf 1122313) (lf 136902151184553) (lf 8389369933) (lf 3440927)) (node (lf 119307280490633) (lf 13557612740) (lf 136904835916005) (lf 3440987)) (node (lf 105563922088092) (lf 15772262603) (lf 8523735119) (lf 3506559)) (node (lf 7315365933) (lf 1531274456545656852) (lf 139104060407996) (lf 139652204838996))) (node (node (lf 647215) (lf 1548349) (lf 140202699612375) (lf 3309873)) (node (lf 1946378261) (lf 125908377215173) (lf 61030076801099) (lf 3359079)) (node (lf 2751782947) (lf 13758980293) (lf 1144045712696787118) (lf 105564391079976)) (node (lf 4228243495) (lf 122610110881991) (lf 140203706269886) (lf 136354743648356))) (node (node (lf 14228324501) (lf 4362592303) (lf 7181475939) (lf 3195205)) (node (lf 14832345237) (lf 127008023060679) (lf 1941613) (lf 3457393)) (node (lf 10920724719606218129416) (lf 7449731143) (lf 25233924152) (lf 1867876)) (node (lf 4362477615) (lf 136903761928345) (lf 3416479) (lf 4362477615))) (node (node (lf 117658348617879) (lf 35738356162593) (lf 127558718357668) (lf 3260747)) (node (lf 12819095703) (lf 128106595147913) (lf 139104127639725) (lf 3187075)) (node (lf 8560118005452542083208) (lf 663629) (lf 8523833435) (lf 116561655005256)) (node (lf 4228177943) (lf 122060556427466) (lf 3162383) (lf 4228177943)))) (node (node (node (lf 145140367032329) (lf 136352328261800) (lf 139103053766869) (lf 3326245)) (node (lf 7969822190145161576596) (lf 55531042086981) (lf 136904835915945) (lf 3375457)) (node (lf 2885984291) (lf 129207314800843) (lf 69826438291503) (lf 105563317338136)) (node (lf 15906218155) (lf 121510330671253) (lf 210015244730430) (lf 128657222615126))) (node (node (lf 1695919) (lf 1423205656265465900) (lf 140202699579599) (lf 3473719)) (node (lf 6241394717) (lf 47834058006599) (lf 109412288176133265261412394) (lf 3506535)) (node (lf 56628003266595) (lf 14832771277) (lf 7449747505) (lf 119858042454056)) (node (lf 11879702695) (lf 118761685827734) (lf 141304224751809) (lf 136354877866086))) (node (node (lf 1677910035) (lf 69823350956063) (lf 7181459491) (lf 3162439)) (node (lf 2214846487) (lf 127008023109831) (lf 7315742765) (lf 3391859)) (node (lf 97318121824393) (lf 16040730831) (lf 141303956185273) (lf 2064508)) (node (lf 4362477609) (lf 1117012018962432152) (lf 3547567) (lf 4362477609))) (node (node (lf 18143619768329) (lf 11806208974138999439392) (lf 61029808136231) (lf 3424597)) (node (lf 1318945) (lf 128107668971721) (lf 1135037413930598572) (lf 3375485)) (node (lf 1342097980676988962) (lf 14027440328) (lf 68726792364093) (lf 126457259802696)) (node (lf 1396149973103722518) (lf 122060489179290) (lf 3293455) (lf 1396149973103722518)))) (node (node (node (lf 13423149193) (lf 12819341483) (lf 139103053717709) (lf 3424553)) (node (lf 1269787) (lf 13758963909) (lf 128108474212521) (lf 3490145)) (node (lf 55528357404707) (lf 7315497035) (lf 131407411994799) (lf 119856968712216)) (node (lf 15906218149) (lf 120960574849172) (lf 141304358887647) (lf 125358956118106))) (node (node (lf 1812127763) (lf 12953559197) (lf 1144036915530088606) (lf 3277117)) (node (lf 85837127663781805736280084) (lf 1468220762757857351) (lf 131407546245291) (lf 3441003)) (node (lf 127005338443943) (lf 15906611405) (lf 202317387923504) (lf 136350717116456)) (node (lf 12819226795) (lf 136903762043093) (lf 141304157634752) (lf 138554169589866))) (node (node (lf 2080563219) (lf 12953575583) (lf 1603340847750594596) (lf 3342663)) (node (lf 10551816850933027127318) (lf 44535120437257) (lf 7315693613) (lf 3252619)) (node (lf 128104447402121) (lf 14966972615) (lf 140754200363192) (lf 117660629778496)) (node (lf 106114751783081) (lf 12765561280206010400794) (lf 3227913) (lf 106114751783081))) (node (node (lf 10330428900450345582600) (lf 9445602264933595545776) (lf 1612349146650951718) (lf 3359063)) (node (lf 2214830105) (lf 8560262138234951729288) (lf 1957999) (lf 3473789)) (node (lf 15772016811) (lf 6107619411) (lf 1711436585126035516) (lf 139651399532616)) (node (lf 8120705081) (lf 8389369947) (lf 3227927) (lf 8120705081)))) (node (node (node (lf 1417373) (lf 1564827) (lf 1135028616763703452) (lf 3178801)) (node (lf 14698127515) (lf 15369609413) (lf 1049465172316979368) (lf 3391845)) (node (lf 11544101029) (lf 6241755205) (lf 140203773452463) (lf 136349643374616)) (node (lf 3288719403) (lf 188022327492630) (lf 140754603065566) (lf 138553095848026))) (node (node (lf 46731190542357) (lf 139101174472877) (lf 23623073824) (lf 3506497)) (node (lf 14832345243) (lf 14430052551) (lf 130857723322538) (lf 3342703)) (node (lf 1384489) (lf 5436465223) (lf 203417839222866) (lf 1638472)) (node (lf 16040583343) (lf 136903762043033) (lf 3219847) (lf 139654889193596))) (node (node (lf 10256777031044749778962) (lf 17114325167) (lf 128108474179749) (lf 3457353)) (node (lf 14966595743) (lf 1477224663142137864) (lf 139104127639781) (lf 3449251)) (node (lf 128104984289417) (lf 1712209) (lf 8523849851) (lf 128655746220096)) (node (lf 105564995961000) (lf 122610379350219) (lf 3244301) (lf 105564995961000))) (node (node (lf 119307280507017) (lf 9445602263833815416992) (lf 130857454854310) (lf 3490135)) (node (lf 106113677910173) (lf 1486237360290627659) (lf 7449960495) (lf 3383707)) (node (lf 3288703013) (lf 1531274456545771588) (lf 139104127525053) (lf 126458065109076)) (node (lf 35737953443865) (lf 51133398294557) (lf 3195163) (lf 35737953443865))))) (node (node (node (node (lf 40134926082057) (lf 136902151184537) (lf 8389369885) (lf 3277089)) (node (lf 119309428007061) (lf 1613893) (lf 128108608659657) (lf 3490139)) (node (lf 105563922088088) (lf 129207314784459) (lf 8523735087) (lf 3539327)) (node (lf 11879686315) (lf 121510599237829) (lf 2089087) (lf 119861129461846))) (node (node (lf 148439304618014) (lf 68723839311917) (lf 122610245099679) (lf 3359031)) (node (lf 4093878299) (lf 125908377247941) (lf 109412288176133265261609034) (lf 3408231)) (node (lf 56627600613411) (lf 14832738507) (lf 1144045712428351662) (lf 109962437656616)) (node (lf 7449468967) (lf 122609976533143) (lf 141304359002361) (lf 138553766936676))) (node (node (lf 14228357269) (lf 4362592287) (lf 6778806307) (lf 3227973)) (node (lf 14832607389) (lf 14430101703) (lf 7315742821) (lf 3482023)) (node (lf 97318121824421) (lf 14027448523) (lf 25233924152) (lf 1884262)) (node (lf 35737416605737) (lf 1117012018962530504) (lf 3449251) (lf 35737416605737))) (node (node (lf 14362591383) (lf 11806208975238779568176) (lf 129757741613220) (lf 3342667)) (node (lf 14966579351) (lf 128107132035269) (lf 139104127590605) (lf 3195259)) (node (lf 8560118009301034123400) (lf 663625) (lf 8255266907) (lf 117661166649416)) (node (lf 170428463513638) (lf 999920078253801626) (lf 3211535) (lf 170428463513638)))) (node (node (node (lf 110512261243017) (lf 136352328261784) (lf 121510733455517) (lf 3227943)) (node (lf 7969822186296669536392) (lf 1459212463857270853) (lf 128108608430249) (lf 3408225)) (node (lf 2886000675) (lf 15772377291) (lf 110621361574202983892762670) (lf 109961363914776)) (node (lf 11879686309) (lf 120960776315076) (lf 1720444884832075838) (lf 136353804124246))) (node (node (lf 13825851550) (lf 1423205656265465884) (lf 140202699579551) (lf 3506487)) (node (lf 4093878293) (lf 56630151028807) (lf 109412288167125515646877738) (lf 3539303)) (node (lf 6912532515) (lf 15906513101) (lf 202317522370640) (lf 125355600674856)) (node (lf 12819243183) (lf 999917878962077846) (lf 141304291885304) (lf 138553901154406))) (node (node (lf 47830433718291) (lf 8523341871) (lf 1876069) (lf 3211591)) (node (lf 4228128799) (lf 1035945575865450695) (lf 68726792478821) (lf 3424627)) (node (lf 128104984289447) (lf 13893198023) (lf 141303956054201) (lf 2080894)) (node (lf 11215908654132681343016) (lf 1117012018828214424) (lf 3383707) (lf 11215908654132681343016))) (node (node (lf 10330428900450345598996) (lf 141300197744817) (lf 1612349146651181126) (lf 3473749)) (node (lf 2214846489) (lf 8560262142083443769540) (lf 1067481769849749676) (lf 3391869)) (node (lf 11745468587) (lf 14027423944) (lf 1711436586065690716) (lf 128656283091016)) (node (lf 1515577) (lf 1810525) (lf 3326223) (lf 1515577)))) (node (node (node (lf 368669) (lf 1548459) (lf 139103053717661) (lf 3457321)) (node (lf 50029725442067) (lf 14295834821) (lf 136904835670185) (lf 3514795)) (node (lf 55528357437477) (lf 5436448837) (lf 140203773485263) (lf 125354526933016)) (node (lf 15906349229) (lf 1761367) (lf 141304358887615) (lf 126458467762266))) (node (node (lf 1220629) (lf 16980123837) (lf 1144036915530023070) (lf 3309885)) (node (lf 10805813403) (lf 1468229558850879559) (lf 130307900137643) (lf 3457387)) (node (lf 11678318759) (lf 8707854109071898132676) (lf 1007715) (lf 138549740404776)) (node (lf 16040452267) (lf 119311441764505) (lf 3162371) (lf 139653681234026))) (node (node (lf 47830836371475) (lf 17114341567) (lf 1603336999258325028) (lf 3375433)) (node (lf 10805829787) (lf 1477224663142154308) (lf 8389501005) (lf 3375481)) (node (lf 101716168319113) (lf 16040714439) (lf 140754200232120) (lf 119859653066816)) (node (lf 106114751766697) (lf 12765696388745191374874) (lf 3293449) (lf 106114751766697))) (node (node (lf 88520954929301) (lf 9445602264933595545760) (lf 131407277777095) (lf 3408215)) (node (lf 4362346525) (lf 8560262142083443769480) (lf 7449960551) (lf 3506557)) (node (lf 128654538801323) (lf 5839151123) (lf 141304224653533) (lf 117661971955796)) (node (lf 3825541145) (lf 6241869853) (lf 3424537) (lf 3825541145)))) (node (node (node (lf 1679517) (lf 12819194011) (lf 1135028616763637916) (lf 3211569)) (node (lf 14698143899) (lf 15369674949) (lf 1117020816129196200) (lf 3424613)) (node (lf 15302197413) (lf 7315497029) (lf 1144045712696983758) (lf 138548666662936)) (node (lf 3288719399) (lf 1540278906820018198) (lf 140754603065534) (lf 139652607492186))) (node (node (lf 1243008891927830546) (lf 139101174472861) (lf 23622975520) (lf 3522881)) (node (lf 10805813397) (lf 15503794375) (lf 1071986469458493610) (lf 3375473)) (node (lf 26940786663461) (lf 7449747535) (lf 3080313) (lf 1736788)) (node (lf 8781505959783715651750) (lf 136903762026697) (lf 3293443) (lf 8781505959783715651750))) (node (node (lf 118208171548823) (lf 17114325151) (lf 129757943210180) (lf 3490121)) (node (lf 10671579287) (lf 119310502125765) (lf 130307900350669) (lf 3473785)) (node (lf 6789194545579406164104) (lf 663631) (lf 8389615723) (lf 136352327729216)) (node (lf 105564995944616) (lf 122610379350171) (lf 3260685) (lf 105564995944616))) (node (node (lf 119309428007063) (lf 1630405) (lf 1071984270166769830) (lf 3539287)) (node (lf 106113677910169) (lf 1486246156383649867) (lf 8523735143) (lf 3408255)) (node (lf 4094042157) (lf 1531274456545771540) (lf 140754468831452) (lf 128657088397396)) (node (lf 66524816023593) (lf 6241820749) (lf 3244315) (lf 66524816023593))))) (node (node (node (node (lf 145138219417609) (lf 136901614182553) (lf 105181121517887267174711324) (lf 3178789)) (node (lf 6789122479188201341064) (lf 55530505183301) (lf 128108608659625) (lf 3277149)) (node (lf 105563922071704) (lf 14698537163) (lf 69826438324327) (lf 92369177608216)) (node (lf 11611234469) (lf 121510599237781) (lf 210015244730478) (lf 125358687682646))) (node (node (lf 1433759) (lf 68723839311901) (lf 140202699612367) (lf 3408183)) (node (lf 2214830101) (lf 1026937276964864197) (lf 109412288176133265261609002) (lf 3424615)) (node (lf 56628003282983) (lf 15906480331) (lf 7449976913) (lf 116559507521576)) (node (lf 7449600047) (lf 122060287959238) (lf 141304359002305) (lf 139653278580836))) (node (node (lf 116558702772373) (lf 8523358271) (lf 7181492323) (lf 3293509)) (node (lf 8117414157133615939732) (lf 15503843527) (lf 8389501035) (lf 3506545)) (node (lf 92919941079177) (lf 14027448519) (lf 25233924152) (lf 1917034)) (node (lf 3288703017) (lf 977398781112287384) (lf 3482023) (lf 3288703017))) (node (node (lf 1253401) (lf 11806208975238779568160) (lf 1892455) (lf 3375445)) (node (lf 14966841503) (lf 128107668906181) (lf 139104127590573) (lf 3219847)) (node (lf 8560118009301034107016) (lf 114912858317001) (lf 13946306041455445885018) (lf 119860189937736)) (node (lf 170428463513622) (lf 122060556427418) (lf 3244303) (lf 170428463513622)))) (node (node (node (lf 11275534473) (lf 136351858360472) (lf 139103053766861) (lf 3375401)) (node (lf 7969822190145161576584) (lf 1459221259950293061) (lf 136904835899593) (lf 3440993)) (node (lf 1351717) (lf 1679437) (lf 140203773485287) (lf 116558433779736)) (node (lf 15906250925) (lf 120960776315028) (lf 210015244632126) (lf 138552827412566))) (node (node (lf 1543675923) (lf 1423205656064000028) (lf 1144036915530088654) (lf 3522871)) (node (lf 6241361941) (lf 56630687899719) (lf 109412288176132714901618730) (lf 3359083)) (node (lf 6912598055) (lf 14832738501) (lf 202317522370608) (lf 126455112319016)) (node (lf 16040468655) (lf 122060220711062) (lf 141304291885248) (lf 139653412798566))) (node (node (lf 47830836387863) (lf 8523341855) (lf 59930162274341) (lf 3227975)) (node (lf 4228112411) (lf 1646665) (lf 8389501029) (lf 3473779)) (node (lf 101716168335497) (lf 14966972619) (lf 136904835801273) (lf 109964048269376)) (node (lf 97318524526761) (lf 1794139) (lf 3178761) (lf 97318524526761))) (node (node (lf 10330428896601853558792) (lf 141300197630113) (lf 1612349146651181094) (lf 3490133)) (node (lf 4362346527) (lf 7969930299079227113608) (lf 1135037413930401964) (lf 3416479)) (node (lf 129204361732267) (lf 5839167571) (lf 1711436586065690684) (lf 136352864600136)) (node (lf 4362543145) (lf 6241869909) (lf 3178773) (lf 4362543145)))) (node (node (node (lf 630829) (lf 1548443) (lf 1135028616763703500) (lf 3162411)) (node (lf 1270031589472165906) (lf 15369576645) (lf 1117020816129425608) (lf 3539297)) (node (lf 1315075283132653602) (lf 6241787981) (lf 140203773485231) (lf 126454038577176)) (node (lf 8707709976289488486564) (lf 47834326425623) (lf 141304358756543) (lf 128657491050586))) (node (node (lf 46730922074131) (lf 16980091053) (lf 1144036915261587614) (lf 3350935)) (node (lf 10537361557) (lf 1468229559387799623) (lf 131407411765419) (lf 3309933)) (node (lf 15436415143) (lf 1695823) (lf 1007699) (lf 139649252048936)) (node (lf 12819226791) (lf 136903762043081) (lf 3187075) (lf 138555109113976))) (node (node (lf 5838659603) (lf 140200686117039) (lf 1603340847750348836) (lf 3408201)) (node (lf 10805829783) (lf 1477220814650114056) (lf 8389500973) (lf 3408249)) (node (lf 128105521160357) (lf 16040845519) (lf 136904768684216) (lf 125357211287616)) (node (lf 97318457409704) (lf 12765696388745191309338) (lf 3178765) (lf 97318457409704))) (node (node (lf 101715094462613) (lf 9445602264933595480224) (lf 128108608413863) (lf 3424599)) (node (lf 4362346521) (lf 8560262142083443753096) (lf 8523735147) (lf 3539325)) (node (lf 1417261) (lf 6107586579) (lf 141304224653501) (lf 119860995244116)) (node (lf 8120639529) (lf 51133398294605) (lf 3490073) (lf 8120639529)))) (node (node (node (lf 1679533) (lf 1400987) (lf 1135028616360984732) (lf 3244337)) (node (lf 119857371906203) (lf 117111747322053) (lf 1117020815994978472) (lf 3457381)) (node (lf 15302230181) (lf 7315628109) (lf 1144045712696983726) (lf 139648178307096)) (node (lf 4228259887) (lf 188022327394326) (lf 140754602934462) (lf 126459138850916))) (node (node (lf 117108525703317) (lf 1135012671898615964) (lf 193520221159456) (lf 3547567)) (node (lf 14832378013) (lf 118211393167559) (lf 129758144315562) (lf 3408241)) (node (lf 10920724719606218145828) (lf 5302214727) (lf 25233924152) (lf 1753174)) (node (lf 1450033) (lf 119311307448473) (lf 3326211) (lf 1450033))) (node (node (lf 10604445847) (lf 1144019871287591070) (lf 129757943210148) (lf 3162443)) (node (lf 12819095707) (lf 128106595147973) (lf 130307900350637) (lf 3506553)) (node (lf 8560118009301034123428) (lf 5436448841) (lf 8389615707) (lf 138551351017536)) (node (lf 4228325415) (lf 121510733373595) (lf 3293453) (lf 4228325415))) (node (node (lf 119307817394325) (lf 1663173) (lf 127558852591782) (lf 3359067)) (node (lf 106113677893785) (lf 13893214411) (lf 7449927759) (lf 3441023)) (node (lf 7315267629) (lf 1531270608053633044) (lf 140754468831420) (lf 136353669906516)) (node (lf 66524816023577) (lf 8389369941) (lf 3277083) (lf 66524816023577))))))
set_option maxRecDepth 524288 in
private def p2312686 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x161a4d4c8cf0b0d269e4988586934b120c23d49a38a62268636286c2933f0abc4cec36505a9266e1b289998a5a233436049978a7a23241bd499586e6264e1578991923225a41cc498f850a0dea4c6c2af1141262e27e82af117a161a316c05103e22484123862d03cd2626243845c930f078c239498583ce201c0f245e78bce00923e2c7c50a79260e4bb886f90de14f24bec0a3012d224636d897c8f83224448c45458f8215124c0c169048208824bfc2550b3d25f6347891892f7225421d4935926a079a448c8910a8d25e621f86938d2a1a4a4bbc55d098e15b24bac28508a125ce18687df043e0faa4b8c29d08ba11d4141496f86e624824b6c537073525ae07b8921087625a645d868a92cf04a40f449658d4a170e2e186cb0a75258e27e858692c314fc4afc4cf0f8918a641786ea8b8b171431481e892bb14b44adc6f912b31bec35e49578a4a12e24aac8c10ae1254e2b689519182161a4a7c6ed0d19253627a844708d9252e249820e8b8f1b0c2e38691087117262e48692929313cc2ce494784aa16724a2c13d0a5d250e26184509283246449fc8910a7924f61618489076e0bd249dc3b70aad24e607b843a926f04a42374867825214ec23788670d9524d637f89338db618a2498c6ff125f1b6c353492d89b623c2471c8e30a85172648585c90d8d18b633d86950c5924ae33a86ef0d9524a61b782af05121fde1cc87f706f5249e0ff80f7124b150421d889191221b62491c1cb02812486028839a923f072c297491d87fe0dea48dc36f06f524661b28438922f102c1f149159156114a487c561121d1b2634c85cd8b9a1b2429d469b888614f436b85c30d361314229465f86de0df22ebc01905f6197c2eb48d391a6114a489c80908a518f607b88ae8b97172c31e49118a0e11b2487c4f70b0d2236144888c8f871f0c34e490d86ca14b2485c3650a65242636b853c920f141c23749058aba13342b74903825211c2480c2a905e20f1a47fc24711fb079431485c50dfe162247dc44311f3131422845b98dce16e247bc0f50bcb179401248f580a20e72479c05103d123c611a857e91df22d416a47d5855e0d9429686bd0df61f52476c0ef048a09a2475c0f7087923a6246847891cf175c00c47c58f8a1b622dbc28908a116d62db85b491cb0abc1cc48e38dbe19bc1be48e188a2237e3e2869c8d3f0a24228869f06f5197e371865e90bf08f442f48dd865a0ca422e48db8476139427387eb0042236611e8580847715f42bf823b0fd710443f548d7858211e246ac3b50755234e404853c91a3158c45f48cf8dfe2336444853c8cb71b1432d48cb89861172464c8570dad231e0c88020918b0eec2ab48c38ada230642786ea917f091c2c548bd90720e6233bc6db0ced22ee37d867291630d9445848b9905e1a6245bc4470bdb0abc23645c1804a17042f6452b84d214ac21e48b58d461bec32a46698cd21bbc34648b3846a1602284c5090b0d22c633485c30d1a10e2457c365087922b615d83aa8c271b6c30948ab909e1a62454c2c30755229e151845c914b1f0c33548a389fa2286220846c913f110423846119116184244ec42b113714642cd4899858611e244bc587112b213c3454893836e00b2448c5c50d1d1fbe3f786f8911f0fcc21d433d867a161a446c36505b5222e377869a8bef1a542fb48898b8a1b62443c6d90db618e2442c24703c917ee37385fa9107072c0a14881861a0fa243fc3990686161a43ec5030b0d21ee36e86a908dd18562e3861490f3108418583ea90ef139c01048758b5221ce24582030aa521c62b8886f8dae1bb637786ec90db0ecc2ab486b87661552434c3b30aa1219e2e186a4908b150c422861490cb10941d7486389e611ea430c30d07d5217e11d802090bb21442a0466f8b9219ba42dc5ab0aa91a7e34f86c50cd9216632b88578dde19a242ac29d0719214e2c488518daa213e37d86f8909b20bc36a484b8a62212636c86db0d81211e21183ae908b1b1436e460d8da61832421c5a70af921061548830907f120c2a8465d8b92197241ec4db0afd20ee1de8550907319dc36d86fe8c9f1b4c327483786e620d6158839890670aa423f483187620eaa417c6fb0d4520b622084529057031420e8325066612fa414c56506e214ea408c3251021209e1d983a8904b066c0b548238cbe1b8c320482186aa206240fc3550059207622184c5094d206e22184cd09491abe37586fb0d5d20660dd802c902f0c9c0c58020902b085c1f44813827e1a8c37d860e90230c9c2be480f842e0f9a406c16d0441202e12e825b0059202634d86ef0dad201e02c805710091aa636286a8900b04b409787c98f920002401c25d085a168a400c5c70d3d1ffe02881e68ffb14dc3fdc28906f51fe609481e48fef1fbc33947f58966164c2bf47f388521fc6213802c8fdf173433347ed88ca1174248811a8fd7103c01047e984721f4a3f3c32700411f962d2859e8fc7145c28a802c8bcb17942ecc0190b7716ec2ec47e189ea11ba2dac5b500011f7e18684be8fbb000400c85b50dc6175a3edc6d50c4b1bec31247d98b4a16723ebc6d50a791f56351846c8fa7138c27080208fa3109c1f147cf85860e9a3e6c2b90f970c1c14147c9804a16e437385e48f8f179401247c58ada1f0e2e286f08f831bec36a47bf84fe12e23dec1f30e71) (q (ReplayFast.packedGroup 6 0x2aea57bc4f70f412bd6247855091b3104446c4a47840a291a579c3c315752bc61b7839a95df03bc1334aed81b609da575c4df08c92ba600282da95cf13441b1852c93eb16042be89f507cd2b9622487c895c710041fe85d895c30d9427b852c85a30b4421c4adf824e04943e449ab935614fa1f8c3f106bf0d7c21c4add88c611740c9811a95b7192c3204ad389b62b4c56cc9ed0af92b5e094890695ab0d943b64ad389ce15fc0c8829d08c92b46334837a912f13f444b89188be30a3c01e85f10c912b3e1428acd821e118a565c4db0afa15fc22e832f1593031420c4ac79072161a562c5cb0e092b0e241848f0ed52b0622385070b861bf42c34abf890611e255ec29d050507060e0853095730f0455c4abb8912154255bcab7082a104c3e9885f0afd000614780010c912ae61028554955b11042228aac956f15f42c08ab5847a1f4a559c5c30df92ac6408828306620cbc2be4aaf81f216fc3024aad867e0ad4555c0010ca52aa61fe828b06f52a9e1f7865e954b0dcc1cd4aa38e7207f43904aa183ee1c8254fc42b153b10b40164a9b86920d4c17a4a9986c60d742f24a978736014438c4a9580a20e7a549c1f903ee1c1a548c353069e0a0a547c34906d5241e2238906951b0fcc3cb4a87950e2a2e3da84cd0f4d2a2627a84a4950f1ed454187a6950b277426684509507110c2284a8186ca001416c46fb86ae1494219c027086d10be2198029085d018e07280628ddf07bc0f887068dd3131c26787a08dcf0fcc3c946e580a21c4a371c6db083a0e3236dc39101860e32369c27f05321b3a368c47b09020b8424f4397872e07a2367c4b90d0213c2366c3bd0d7312242ab4695861a0a0a344c3bd0d0b123c2ab46818972062c260467f81ee07ec1354637830e046a00cc6370031000631b80008c1718dc30545f18c6e17c2012c689004916f634485bc8ca31a2432845d58d1217522eec6b90bb916fe35c85be8cc71ae433146218d7218822f9c6d30be5174e36985d28bd71b9c2f546618dce198230bc6e30c2d17a636d85e881671bbc059467b8dde1a0231fc6fb0cfd17e631f85f88c071a5434246018d2a19ea2b3c6e90acd17ae37285668a771b4429d45e98d9a14ea2f0c6cf0a75034e30180d28167180405940258bd600922eec5e9004900662f080188bb7176c00c45bf8bba0062000c5bf000116f62de80009053110c41448b9888222e24f4c44113d122de27a88b6945f081c5174a7f83e6150253ec55b0b11206e2ae881a91e3123c49d48258b5623c20bcc179104929ee062841f003e08fa53cc00d011d29de27b86ff1381279e165848092b7256c2c446cb8dde1b2c4f34a75861612e2539c0ff04f529c609087db83ca1f6c2a04a6f8616144425c46c582e212fa35ac6c50d6929b60068090906704844194a6b8232059a534c203140d299e427890e8d631bbc3584145828a11ea532c4dd09720c8c22e4a6386e61dd2530c7d30afd178e2f1802494bf062c0ba439d855e0e7252ec0eb0db30d9429e86d90db61a3c21e429185220b6a52dc3ed1231177e00c86890bbd29661b9839894af14e42284a5588da14e41cc4a538aba2946263856e949f0fcc3bb495d86ca25744e746c38d861b143484a4d8dda19d2525c27304ea063c1998a49817e0082523c3bb0aa9291648788c112ed290e465852c948312442ab46f98d7a1bec37c8586947f0b2423c4a3d8ab615ba2dcc5b90001191e3448646801701c42e7800a8c3b14d42c345bb839a00642dd861c8c8b1b4c3224a3b826611fa321c6e70c8528e6262877c946f201c1cd4a35816e0112519c2a908f128c64ad852e945f00341e1808e945b078c2c74a2b8abe28a61f9856c944f0af423c4a258a1e168a511c0e500c928860ba8220943f04b4224846e943b243c3be4a1b864e13ba50cc5070b0d285e0b88220942b061c08f4a13852e1172508c7eb141f0c341f14a0d8846168a505c4951275282606a80b502012136426853c873b0e742364a078922154a502c2230add256629686a392b21a8a501c30905052806072802c92db0dcc3bb439d8a720e72339c6d50df619cc36c86db0dfe25b42c349ff8a5e15bc275c6ed0d7d13a6274801f09d527f612e87e293f7157440e464b8dc6192a22bc28d08ad27e622084fd08dd1a9e36d86a708dd245648a890e93ef007400d84ec93eb0f8c0ca80b9102200824f9c0e301ce209a4f8c6f10d1e10142b880a9087527be127858a93db1054209802082ab055c0aa82f693d70d9427a84c70a5927a629f884d08e1279e223853a8d3f110434f49e584b616723fdc3710ff5278e1d9838e90530a24414845110021b3a4f0c02d101610b42cf49df81c60eba4eec44108861ea22f1c6e30bc522e623688b908a124ae29d892b0731276e2d1859b04aa16ca4afc95f0a79276610d83ea93af019404749d580d2197a4e9c5a50b3527462ae84cd0ad9273e2ad8586939b156c2b64891839614ca32cc8910cb1272e2678289114b15b4452837a8cd71b6c335469d8db61a722fac6db0be927262d48554938f08242ab49c58db619624e1c3b10f9d18be31f862e938315842c447c58ab61f124dfc2c900be0eba4dec50f0b3526ee10082709373169c4bf49b786ca03dc21f49b589fa26ce2b189a893630abc4d7c39908da26b635486788a8b151435149ab90a2) (ReplayFast.packedGroup 6 0xa041f14c578922315a62cc3c10081315e1e08c55840e155a5ddc18102fa04fa1cbc39712411ab65dd86ac98a7120c2ab4bbd8b522ae246fc44111bd08be5de822e94af215c4458a568b8b17143784c5185120ffc47045cf888a0424229450d8b9e1432627c4c50a5d191e3238622989b291c02f4a5794ae0dea574c3ff1399050e00281fb01ee072c1b2843d0d1e1a4430989c51342050c574844f121529361b783ff073229344e64c4b82fe060c1354c49863e0c6421f4c47888211ba622c4d311cd310e0f78441025211bc356862f1109256e27b895b123d1a9e09486a69883047c0b34c3f848e163a61ec6770dfe22fa369c29d0da530ee2c58c3981a20e6a61bc36f132d2fee0e18bfa986b11742328157093930ce241855294fb14141268a7c90ff22ec427887e910700140fd8882986315b4465c28511951ffe12387fe985f120423c8151093d30b602083928a53130c294858304460992470c4cf11c1229626388a4985724bc2364c298d521c044e749b186de26c2613c54d02c930961ff8976984727ac1ff86bf0dda25da610c365051214b4113845091bf0ffc144869f08a214dc46f4ab386e62acc5f14c1f849a14142c74bcb9176213c5e58503183b14dc2c34a3394660e6260dc28508b9306626e829b09720d5414146bb898a12922e7c5c10d750d0e2c3839906860ad20cfc19f0b9d295641788bb14a9305e04d80c68c07180c3814c15909214ba609c4c50b6d30461d9838c981f0ccc0628020981b08dc2bf4c0b826611ea604c2590b3d301e2d38c058a36095c2ce4c0381ca017a600c303097d2e2629f880911f5198e5c483e68bff0bf433185fe87fb0d8c1fe843897ff03d4200843a97fb13d43a34bfb839217925fcc0c501760882426c84d116d2fde1c98b8581820102477c447055e23bc5c24bf5807e0f2a5f9c5630b0d2fc61c68393077e01025dacbb50a792fbe267882c97db02fc0804beb804a18640bc4be98a1e1202125c24b0b1d013e027839a91930144036437f91920dfa5d5c51317552f9e21283a8838b071408a813e97cb0d6c1784be38ac6162a5f0c3ff12352f7e1f18bdd86ae12e25edc515084e168a5ecc0cd0b15187e1f689cc8c1b183430f4bd78aba1b2a5eac1cb17a70d942984bd182f609922edc5db000d2f3e0b984c0979b06ec12f4bcb85560e625e4c4f713812f1e2458556978b1594223853a978715542a8849104112f0609a847a977f04d42404bbd8b7e18ca5ddc62f03d12ee602c839a976f18940f442298b7e18cc1144bb58b9a1b5243dc12903ee21ec29f4bb389ea111c4334bb1835e075a5d7c5030b1d2eb61b2843e975705cc25d4ba988160e4a489c9130a7d2e9e07380e10441197630381168c77197431d4b71839604a45b8846e974b0eec5d1c2070aa92e860e5813e973f06c409a4b9d86de264a59bc2f3166e0bda5cdc50f0b392e6612a85a90b3d2e5e381869312312d665ac8918972b133c5c9c9190d1e1a3433b86ed073214dc2b64b9185161f725c7c5cd0dd52e362d588b29717040c06a8b8707cd2e261a783e8970f036c0814b8589ea11b2112c2250ae523d626f84dd0041098e45a82d883d704a402882af000a23d433c867d0c2a17e4317814100e2098c0f547c985621f22463c57f0afa117c06288c6970708dc11c89ed00420cc42be4b81881616042be823704722dfe198802096fb026c1f441a1909214fa086c1a1021a05aa5bdc1cb0a612de622184f708a2247c113c88b0d7d03c611380f104d5068e0f381a3048a178a5bbc31105191b26364845096eb11142e1494589fa156c2c384fd0882156c26786ff0dfa1c0434e892f0dda2684416845113f225142b6856f0302042418d80b10c13177c304811696e70ecc1d34b718d4614ba5b7c5a9148d2db606e805e8347079c0d181e896d7124c00682f28fc3111c3f04b6984fa0eaa5b3c37107a92d96267852c96c71bac31f83d096c319bc29d4b5f888617a25aec587121e13f43d44b5b91f621de455890e8b9f14142c4435f89ca21da004c5cf001103b61b2891906be10f420280ec93ab19dc33589d515e125164fc84cf128a20b258cc66b0cee1a4c32f8b1915e12d664a7856c96af07ec07b826896ab134c2974125889204942374b53964e0e4a2edc5d30bb52d465a082d4863b0d8c18e852c969f0a8c5a6c3b10719016e017805a96970ed41c74b49833e05025a3c40b071d2d161e1868496870d943924b419176195259fc0f908792cf61b7839896770d9427e852c9673122444c46b987861ae23e7c3b70f9d03b607685e4966f0d1c1b44b35877a2c42302c60507c52cce2328b318c6e12fa597c365123202ac21e4b2d86c213242964b2b800a0b5a594cb2707d1181607083e881f303e42ee8604862f10f418b843a964f02dc0204b25816e0e4a591c005056e0b62590c48511312c7e26d8582963b136c2324b1b82421b743548472838314140e04b1980d210ea527c3ff149d2c5e1518390962b1bd4349843a86bf100c1af4b13805e0dd41cd446185461182588c2a3071900ce1ba803307352c3e1a183988a1322f42844b0d88861d1a585c4fd0e892c2627b8746960f16042bf84e70fd52c1607b8708960711142dc48d991b21f4c11d4b0187862bd257fc36f0f2122a61dc88a895fb0cf421c4afb8f16291c38c4af9876e))) (q (q (ReplayFast.packedGroup 6 0x35fe13f83e29afb086c6834227844e1eea570c76915c21e826bdc7b30a0e1eb26bcc7690f421e7c3c389ad0e2935de3a1873b0e421ce40a18708977f122c5df4d7582521f826b9c7a70f061ed43b987bb088631426a1c8090b161bfc37e88890dda14f43bf87a30f6232ec3db4d138efe1edc3c6836f1a25237e69488df0b161bfc37e869d0dda23e43748d4291f31e9447c87b29adf1ba42b748df8f4e1e0c3b987bb0f5e2a2c46f4a87950e1eea172c2e506520a9a455cd291a4e35bc3d287bb0f66162c26288aa9ae31a742284d6f8dd21d342c586ff1adb1a7422887429ad71bfc4448cfa9ad31dc43d987ad0f1e1c744d6c0511359359e3b887b30f5a21343c74d638dd2358c3d24d659a4e34a46ae8d610b161bfc34e84510dd2358e26287b299a7334c29f4b898f721e9c3da876103e62e226b0c72d0f3e1e846afcc6b12622b5a542c7a9150a1d626aec7370f761ebc3da8a8702521a6441787e09a7b1df43a887790ef6322c3934d279a4e34f26adc1bb036612ea69ecd3d0f7535663a2873f0e9a1cec60e8d4e9aaf1eec3d989a70f5935563d288fb0f6523be1b288ee9aa722dc6a8c6a313d5353e3a2873f0e8e22dc39d437f86fe14f26a6c08d011e02f40224d4b888e11ba6a4c77d088e1dea6a3c4f5088e21ea68cc3ff1a31351642f858285bf0b9c16f83a69a8711442b68d4187fe1de269fc7a10f0e1e7c3b482af122134f62ad85610f6520263dc87bb0a7a20245434d3b8f42141c3cf4d399546151a69bc7b90f76348c3c14d358a7a1eaa695cd2b0ee134ce69486e91a4e089c5ae86ff0d3a24bc698c4510f421e1c3cf88b70ed1089e3b987b50f5e2a1c11389ea9a5f0abc3c54d2d8f5e1d6439787a90e2e243c562cac516ad34ae3dd878f0f661eb460e88b69a5327743d084470f3d349669287909a4f156c2ae87b49a4b2f843c14d138f62344c3bf4d2387fe265a690c8cf0b1522ae45584509a3f160c2be82350b6134763dd87b316b61e9268dc7790f062d6c3be4d19932e22943d84d178f0e23ec3c54d158eea1e2c689c3ff114934463a587490e8e1cf4687c3ff130534363a487470e861ef45c44d0b81ba0192684c0911482004a2a2c545188d0e5e33a8627072d341e13f83e88173102c583857d06be02e406083e904fe0e4a682c91b06f60dc43c24cb186ca32c20fec50f113106860fe81cb0341340e28c8d01890211e4243813499ff0e9c1d482cb00ba00b267ec0f501ee176a67dcaa10a8d33e605380f8834306844854cf7890e11ea67ac1b7026933ce13f82f099e32a7c4e14cef90ae0dea676c485193d33ae540871c9087210c2c0823d06bd33a61c886db0081336e01682c519b5339e60c847e99cb0b24240481981ce0d5c40c4ce38a2614440164ce18b66167a443c88716ad337e0b28163031a076266ec5190a3600b266dca9f075d221e443854692570dbc4954cd9866616ac66c827704e602fc1028021031628241104cd98666063c0108bf90352075a524c20304e609d40ea8a4896ff278c60880c116fd335e1f383e301360c140104cd58ab61bfc2c54cd383f207cc3854ad187de0a2456848ed91da2a624d3c507134e241a668c5ab156d2d5e0e58b56999f146c2ce4ccd846608c40104ccb890a235a664c239198f08dc0104cc58b0215f411c835e97a306045e8412383de048c4424cc3830608a23edc1290fb533062068409004132fe1b988e4997b27b42774cbb87fe274265cc0ef162932de24482f105da0f0c0074cb58fa612ea659c3a7075e0ee402f4cb1898e25dc657c4eb0a5932b623f8479195706e409a4ca988120fa2653c5370c59329665287bb0abe1e72652c55b0ac61e6a3ccc7990ac61ee2651c53512252d560e48b54994307cc4c24c9f85462c4422e84630db60ccc0c980209927080c5e3874513921d342aa8a410b56324a60ec6a90e021aac30084fd183a23924d6c2af116e26b41cf4c9d891611ea64dc51b0b4532662638746992b039c64a4c97890a11ea64ac0df07cd324e3a189450e9532461ae852c86c30dc42e1428786c20a1c16a4c8f801a0f2252bc44114ad254e2ad89529183156c4e688c1117d3236214802c97d705a425348b9851222e24fdc5c30dfa16420cdc55d12a22742085c3ff13a21bcc35a89fb13421bc434e84cd0886114c296852f02160d740cd8bea82d7185c0b54c8b8a0e310a52bc36f040a080c3848721025224844d6846e8caf295c32b4c898512321e15788b8990b0dbc641cb8f0ad9320600d841e933b0a244ce4c7f888211425fecbfd0e890c861a2832106d131f613f83eb07c602ec197841e98f703ac5174c798aca25944a64c778206041405e800d011931d6490871c98e710ac28a859a98e3145c2ce4b5186de0abc144836516a22392637c1bb0a4131b60068166983306e40164b79949e15b2542c4c516f11ffe0f887fe8a3f1284542451d816e008220dc51d0056147a20bc417003a106a452c55d114907ae0f781ea9583158456042ff85fe306235dc4430d75244622389109827110c6094c6b8a0e2702634c2f3068e0bda46bc8d7005919c608d84648bf301b42fc86708fef0dbc3fb4c6782720592533ca670da93196151839295a32b4421c48f781de23da631c895087131861f9843898bf0d9427a8959116d31762a7808896331bc458c86f498b7) (ReplayFast.packedGroup 6 0x34a46b18d271ada1bfc5ae874c9bc309fc5ef841b07d2026c302825f050a0a5c14e829b093a3784010802d039e085c0a44e07848e1d72702c8bf0ead380e3be87a90f1638061b788e49bff0ffc4a9414982da05240cb4dfd835612026c2c1351b0934fe45f875a97bf18145ef8d7d005930763c387690f4e307469f4d6f8f521ed43b6878b1b9630742f648f99a4e34a46fe8dcb0b0e1bfc37e869d0dda35bc47c4d579a4e355a6fec7a70f6a147c3dd47c388421f0a6f0cd270842378469b4dfb848e1d6a6fcc4f50ac226aa6cec21f097d28c648784f7146136161a9835709012cae59587ae9a5b372c4a84b2b9a4634b24cfc7af0e6e1dcc3c8876103d61c7a42ccb2b10b2377a45ac99f116a36aa0a4c14903791f0e3e18d9c9a47091c3ac45f980a217e268acd850a7a1b5c36e88570cb6377c4cf8d151a461dec42687629ac31d5c1238d60920b34a46b1890908a2200444586f30d7e241439a87ad0f661d7c27a891e920b24142b98db587fe1df2484cd291ac61e7c3d2872d0eae1e846a0855d09ea072c6ca8db48f87349c68989090a7a110c36b88571bbd147e28f87c3120936763d287871a823672645c7890e521d4c645878a9bef1dec3d48de7114937d625c8d7d0a4910ce01584329a6734cc6954df38f5a1e9439a875f1a5f13f46214907938a24bc6978911120e24bc6f58129055e1ca26c3cd870f0518a631489769be324dc39049579afa2f7c4ab4def86de36ba6f6c7c308a137ae3b68d750e4937a66f3877a9b7736ec3c74de787fe1eb24cfc7ad0f1e267c3b84de5976e199a6f1c781186e1e3a6f0cde11a6a14f43d8876f0efe1e3428384471361378636b86d510ae213c2c38ddf0a0e1eb43c48be10ef5377e3d9878b17c21df26eec4c70a5d351e3dc87b50f5e351c39b4ddb9b9626aa69bcd3715ff2bfc3c14dd9807e0e3a5efc30b17bd375e0e8819697bb0c2c5ee4d2f8f521db456a8d2f05a937563c489210e2d2a5e54b878a82ff14c40bf852c829b05341384dd38b2609da6e8c20b010d373e3bd877511ca1d8a6e6c77b12ce1c9a6ddc3ff0ee90dfe139827704022822057c37f015e265a6cbc0570f9135f625c81b5097d355601385249a8728945378b9b0852164c5f484bb036200b2484cd631211346628d813309012a1e6b182851a26366c29e86d7111635546a08451150614e468c877c9213344c484853d0dae222c47c898388a23502455c7a70f6a1eec54387c313a1097e6be832f130609fc6a18da51156116c14b829d090612446e48d97003636ec12f8825083d372e27e84f70f5137166a786291b5936ee0d68db89b2f0fb412087eb1a4e36342c586ff0dfa24bc3768dad15ad359648c874e9157350c6d2827d04fe260c6be83ed04820a146b2840b052a358c6e48d27115600b468d8dbb1b2e34aa6ddcbbf06ae2762455c1bb036e120412088aa9acb350c6d2827f130635f41978285054e12542448dc91aca0fb41208dbb1aba349c6b18d291b2e36543528ad69b77209411b825f023a372a6b2c2410fd6359268dcdc516e5260e6be832f04fe09f46d28d1b08b60a5c4c187eb046e2c1c6e5802d06da36ec3f8859506b1260e68d829d052e350c6d2827f1afa0cbc4c14dcb836606b40cb4dc98fe227624c1c3ed0482107c04d83eb0fe2260a6d4c3eb1b4f02ec20f4d1b9a86369413e827f1afa0cbc1f68241050a346c205829506da125c6e48da69a8709fc25f8d5b0f7e08741f580e71b51346e6be832f054e0b9c172827d04fe0fb41428da51a861fac11b8d1b1b96106c6cd8dcd04a200b421083589b9b1fac11b85b10afd372e12d802d084e0d642ca857e9b37366c6e6877911f61df268dcdc91b96346c6e6cd9b1a2e367461b88fb0f61372e6d883a69b93096c01684270a320d626a1cda504fe0a146a189d89b8f11444458db58d7e14ba6a1cd430fe3096c3f84d438482349c6a149839a4e260c6da87b10ede1edc27b84c712b9260e3da87b913061eea6e2c421005936960738da49b4f349c6d34dc388463704410859a83b7095412d81db1b71370621183a69b7f356c0b884bb097e0c2c2924dbd843a0faa6ddc5b104da36e26afc7b90f621ccc6af87aa9b73086410881969b6f0f6c25c83570a491f6e0fb87da91b716ac46d4db58a7a1b54427858b1b6725043b94db181ce1084449802d037612026d7c7650f16308c3c44c6b8efa31ac3c14dad92ee1d1a635cc6b0ef536ae3d987710f1e22dc3d648878b4e236a0ffc1ff110d36a61ab802c95472a8c377875c9b4f358c68e856d0de21bac34e884f0b162a1a6d0c4811a5124266d089091b2b358c6ca4da581be368e13f83ea9b431e8c47087b69b3f16ac5234d9d8ef230dc3d14d9b8d42200433786dd1b3314f43bf891b0f192a163978a850f3d365e694856d0de21bac34e884f150e114469d85889b2b222c376856d11f1364e3d187b90f6e25143d54d91926231aa691c36f1a452cae3b687310f521e2c595871895af1ecc3d68ad70e69363e2b883ff14a21df26c6c7b50f761e0c3b98c230f5d362e1d783a707762db26c2c77f0f6236143db4d0f8f761ed43c18d0f0f713626584874c9b0f1ed43b987910f5e0abc1b7844709ea26ba6c2c76f18461eaa595c2af1655360e26387b4935b1df43ba87630ef626b43874d818e8a1cec3a38c230e79)) (q (ReplayFast.packedGroup 6 0x1254244802d0d3235f442cc9091ac634a422888010de620be6d6874a8d43055c197825f10ee066c1cb841f0852109c1ed828509061244247802d1afa22d400980bf01860fb45fc81b5144616742a4808910b226b46f788a4872f066c213827d0852097c43b815707ba0fb41428385081a0e2c14e882f0912122c6a18013005a237c28d85a909022e1c09081b1144602246b1822104461a846e983968d431a8440086930de615cc60e43978e5a1e943b487870eae1c540f7857317261bb41cb482f83360a740ab8cc1071610341c288770852109c12f83dd07b60cbc1f686c5052a288c142849b005a05b41108223199a2e1c4178207011520be6b18d291ad235e46f68572833721dc0ab832f03361fac208840b086620bc15382e705d212542448db7186d08ee2d5823a986f08dc412857f008a288c2a5808d120b2cac3a68d611a7a322c1b78ac10e8d20be0ab819b081621dc241848f0fd610cc6db8d870922004c2088285046e20945838045144615242a5808d1656241c37f8b5d121e14d46b7419b90ee055c197825f120a10cc0cd82a7083e122400d8db702ea2fe20cdc43304fa21dc0cd882f05262efa60ec9190ee12f7613b854b04e1066e0ab8cc1052a24141f682850df62f746948d2b044e35bc6e5819b183a1e7a5eec15707b62e260b884bc93072d746ca86fc920b21dc0ab83db09061bec21984b9053a260a47cc1710fbd21de43b825f02ae0f7447c89050fd52a160da81b1090123be4678b5c91bf109c2148ccf005921de0ab887711be0fb41428d9b02ae23e43f5887711be09f41f6825f050a116c14b8a85084e10a401688ef0a36333c240857903622e22477c8ef0efe1e343d58b9d0edd23be4778c3712821d92477c77d0ec61dd4477877a950b0a5c0ab88f911be09f412f87eb07ba20341498d011ab1241628f880d846e203247cc87711be344243bc15708160a7414a88df04fa0fb41428497093e1f14404cd190fe51f166b188091a3a1f1443b48df82ae0f6c14287bf0fbe2f746be84f30a3e00b4417842907da05c43f58d3711be156c2c386ff0cd622246cc48df9bc61eda417c157102b1f7c0b88cc082af09fc3e1815707c51f0e40a85828d3316a413b8bb10b3919be6b18cc68a3f1084212802c86ff109468d429386ae148a0abc27f07d2026c3028bdf0f86097c142837f170e147c2138423005a055c149849509161a62149c82f1ac60a1446f8293091200846948909120a05b422882230d42222c08e866f0d7e065c3a281bf0a5e13d46ef48df8936004c66785490a96275c6bb482f850a0a5c24186999b0222d20abc27d050a0a7414a82991ac6008410b821f1ada073c2458149032e34a42c981570aaa0f046bc84510d3220bc6a7451f86fe09fc1f4809b17be1f0c12f82850a3e23e46878a85092a122c6938d731ac6237c6918cc7128a3572542c2851bae12245424dd79a4e0a146b98d271ae3375c7044d0f9a4e0a5c24184911b1a3824561c6ff125e360456b451f84fe181401683570842147c4c182851be5260e24889828a3f09f4142829d052a37f21bfc27f07d2026c3028bdf0f86097c1428ac3084e108c2d4859d005a333c27981af1a2a34a46878d71092a1cf41bf8223116a36bc1b78df7135e0abc3b4851f0ed935c668a811d09360a4c6894d0f8b5216740da829505322ef424d8ccd1412343a561c27f07d2026c3028bdf0f860a146938e03158634546b18de7092a122c6c68d2916ba331c37f8d711ab9379e68a8d631a4e0a1408e8d13052635cc6f38cc78f661dc43c08cc70f49379e6ae8dd30d32200442786f3121e36d44e64d5d8f42350427b895295870a1401683570842260c24a8491091634ca4c1c27d050a2efc4c18d8d091e35724c1cd27050a2d7437f86fd0e061a7449786ed0d262b5c5618d631a52260c4e64ac3850a0a5c4838ac30ef6379c48c4e0384fe0fa404d860517be1f0c13e825f050a0a7414a88f9005a0d5c2108dfd977e34ca6f9cd271bae3786704874c9baf358c37f869d0e86374e5418746950b35745428d61128a37ca47cc27d050a0a7414a8299004235b424581cf0836052411188f89adb05b424d8217023a065c0d78dfc9a2b116c14d8d13999a375c01047c384fe1f0c1f14d0f9a1e074c6e948f391e61c3a687c1d304e205440de4cc7888613dc61048778f621e8c2628876950f160c14c8cc68f8709fc1f482170f852946701876c8f87160c13f8bdf07d2026c302827d0f86109c211802d14a22a1c14a84971a32127a528c27d050a116c14b829d053600840b68a510a36085c2408b898356065a528cd130a7a1b5c42b8ddf0dda345424e88b50a6e073c5288223032d1f0e13f8bdf07d2026c30282851ada343c3e18d631a4e2e223e1c217050a026c6878e130f8600b412f8e0d00420a4c24f81d31bc13836706811d1bad384e04d8d0f05320a1468e8d631a4e384c1118ccd0ade1d34707ce0f0dd5384e04d82990042343c14a849f050a358c693825f1c1a2e265c48e1110ef1ec43d188771505384629e86d51c1f213c7044e0d83aa37862d6837e9a1f0a1422d829d090e0a6c0108d0f1bc21edc3d8877f098e13dc6ff4de19a4e33ec36b86d510ae213c7048de11c1708c46eb4de1805a10846f04e09921e34fa6f0c90f1bbd375e0b68dd69adb09fc5ef82851bc2) (ReplayFast.packedGroup 6 0x343e3f5857503aa09ca680c19702d2207266bc74714cf299c29e4beb881e15f2516c7d30b05029e053874c8d6f1a045f540a7831a1d0c0c68d93014e14f466b86d5109e1b7435487ad0f1e13f44fc8a2d0ce5029e0c68d93092e14f436b86d51116213c4878cd70f5a1ecc22080a70d6d335e4a28744998f135420189cc991725143c04c87928a1e3a576c0e715d928662b08a18990333242c14c4d88160e3261bc6ed15d13076186868080db00ec03646b7861a1ada5f5ccc119ad2d26054843e863f0c7c2284943860a0cd2053c2851286029a577c5d9045e2bbc3e34981871a0e4c1df8b26920f24dc396445b8d621bb44e8845b103506360c6874c91df2b5429644d9935a14b20c6c4d9031a0d7c11c809b09b6130c48384931b9623bc3d5876f0f62158422383650a5a1afc35e86b1109e129c4c0858891df23bc2b08746920f13640c6835f0136136c6e584e509862d243d885610f561ec422387331abe35d412089070d4a22943588bea96932a846e58cfb0dba1aa46ed85350ac21cc449b87a8930f0abc4c3839c965724146608b52824f049c5a44ae188b2029a26cc18d09b223d459584930e92026c261888107da1d3467d86d70dda2b82595c7490136130c44083ed0a7a1b5c3768db315c327343a54a23909e268c2ad87ad0ebe13f461f49a38b16161c27e8d22933f372c2c444d989b2124c6938d4716ba1bfc497888919f61eac3d88d750e65136626c874d1a4e23ba26cc7b90f62243c38089a109b124264d089ea920f381c3dc490599820f9a461c3070fa10e0e10d830707d506360ab884b0706055c232818d02321fac68f418d8706055c24e84650836046c0c88b070b621f340c688ab84a61f96128802c831b046c0c68637033602743f243838706055c425c30d050612e41aa8df487070e0c3a648159186162235bc2bb05050e0e1c184931a4e2d7437f87011112268429e84d98f561dbc3db89eb0f6112be1f383e301360c04010445b87da0be41f1438388b6055c26c809d0705116e6e58d2708b612ba26cc4d902ae127435b811a8f8b33045f846b78c6e372c693841b031a1f1425786b68fcb04dc0de802c8f8b116c35bc137037a1f3401644d982ae1192257c2411abd116e1208d6b0b110e0e232819b8c6e066c08d42e985020eba173c3070059097e00f8c80833706441104157814e097c0ab832f044e120c244827f03360fac2058cc104fa122c1f682851b3a35b408e8217043e358c5df82e5032e13cc28c81bf1a4e22ac16f856d0f661e942218dc685bf1bc4379869d1342374c570425f84be029c0cd82df0b4609fc28c8c9b05cb00b404e83ea85bf055c16f840b0fd6066c19783ed050a0b9413e827f054e1b1417383a71b350b960ab82df0fd608dc20880a703360cbc22d8485090e2c1c1b6827f0b620fac13e8d15013a00b41ac84f3043e065c0df874919f61b744d0853106ca1cea16fc27f133e055c16f8cc107da0a1436287c485bf0a744cf40a78336097c48482e50fca066c40a8157065e029c15382e505be242411d849504fe0fac20887eb05d20b9c11b86c5013a15fc0818d0b0a96023c48242e5902a029c13f8157065e24243f582a705ce09f41f6828505ca37043628d9a85cb2054053827f02ae066c48483eb0fd60b9413e825f046e1b1404e849908360d6401681cf029109ae0098dd0815b1ca43c4878b0252352a053c8150336055c197825f120e029c2cf827f0b4a36a2053c2971212055c3f5823702ee241c443856908b6113440a819b07da097c14283cf04fe12741f5809d0b46087c2798197037e073c0168337015a029c29b826b0efe1dbc1bd8365134619b2135c53d132e1b744d689a2815b1dac69a83651095029e3a4853d0f7a1b5c36e86e110ae1ac44d086a90b9614bc2988319135a265c1c1853908de12bc05680a704d61ce2257c5df0032186435b8665021a136417d84ae935b0d943b1499f8336055c197827f1b51241e40a819b02ae0cbc14289ad0922123c009827f04fa0fac05d809d00421b146d3823b046e040c58385490a96362c4eb8b2b133e241c29a85611add267e57f899e920f241c37f8e08935b116c0cd8157065e24243f58411046e2c1c2d88d13052e09fc1b686c504fa106c1f583591307027401649098336055c19789090042026c6d14909902a055c1978c8090b304a4393481590b2066c0ab829d04fa2dcc40a825f0b4613cc20583ed052a0a1413f83eb1b3a358c6e2878f0ee21eb464387a4902b21640cd8157053a09f45b9840b050a205414a8d3290ef1b146604859853a0a5424b439784fe1b12113c48309120a9a0c4c189097d066e43b815707ba0f6c197825f050a066c2118421084a089c1cb848f092a12240168df512120fb420f80bf018a2fe442c81a917b90e5e113819b084a1084211887702ae0f741ed832f04be0a9c241802d1bea0e5c484c80d0fd522d648c8762872f1244241837f9a4e36345618b5c844f0a540ab840b070a21dc0cd842508460f741ed832f07da097c142829d04fa0dfc1d58d7d044e2a141cb85af114b333411043979a4e31346b888aa844f089c6948d271305066e43b815703360e5c3f585a518191a863b287290ea61a6648c83650396268c3484397833610a4213825f10ee055c1ed832f07da0a141cb841f003602fc06286a1054e)))) (q (q (q (ReplayFast.packedGroup 6 0x391230ec9af0ec2243c3ad85870a6a18744d8874e8c3b136c134c48f142500ee0858acd135e00ec00586f10d821cf4390874b123e0ffc6d684c31c7629d472242258412154a01dc73d00161bfc347810b00761cec11289af0e960ffc48c42258e7618743a6403b8e7a002c378868f0c72042c56689af1bda1d2c38483ff01ee10fc6f981c30076135c11241c38486070c1344acd80161bfc4bccc3f0e990a861b282a08c3b18744d842a197f614c201bcc3f0f75002e39c873d0216002c3a68933006e1c840f78129110900de1b7867711ca1cec247839905522bc40248e15040e00341e18a2f16d60bd463b82a100520da2005c73d021619ac4d7874b17c20a141ff865f125e19dc4e2844d00161c840e58125006e1c244bc8e010e7525e63908613091e2d140f68129159a04fa01bc0f7006e25e4540c2af150125e62da86410002387c1b189790d8d002e497866b135e1d2c5f0828507fe197c248800b1bda1cec1b285ed0a6a11741cec4c3195d002e09d892f0cee1c2407b803700a20e7449785f51be6287c02885b50015391e49c87089a0310a412e859e97d7242c2008bfa95df04e466f49af8b4a2c1c124cbeb1991042e08587450e7e1cf439c87431ae21d341b78b0b135e2bbc3478bff04912bbe1588677125e2bc440389f881e703cc21d440181de10f20c6c00d040e0f0c6a6410b8e86042c2d2818d1a0234a4261856917fa1d1439f873d0e7210042fccb710e4110063a28bfd19121cec3a384950ab2154c38481ed1c8e18e434786c1189e2b9c29681c903860d7401d840115de091454c403b81ee386c54c803b0bf2197a723c36f0cee248265cc8910a5a13d4398410b8e8a1cf439c87430e9625143a68e4307fe1d1c6d68bfd1972042a722ce410059390e71a8e411c7600b2720c027085238f271fc3c318ab125462a4e3d861a0b9271dc5171c7305cc71bc30d098138d62138bdb061614543e883eb04be36f45aac21d0979092e22085ed15ce0a32124c44106de26bc158868f0d821bfc1fe82490496178c5aa88e69c67097c6de4a8b9a4e1e0c57f87bb15160ffc6414c87990e1e1a6cbc0591b2d322e645878298630ffc42b86ed18622f820b1c16702c606ac09c4e31898a2dc2717c6ff0cee2bc2716cd750e45253e4a789189c571e9c26d87b49c5300b4638c25718e1389e490871e9c4b13d46fe4a07840e281a711c4f50ef90cb6196836898db075408c8c6c9c430a84010495b898a256a559c5631565269e2b089a68af715ec4124dc989c61b126d8c2c91b612dfe6078b7e8367143c5cd889d0b3610b40d94559892a0f0c2ac41b39126120401681b305021302568c36f15a131e62238c7892b715844ad4ceb88ce33aa6b9cd271ae5343e12e8dc88a130ac4284498188162602684cc0f1a1d33665a28d088af715ec66c4bb782522eda095c44902552b4e1f7843895972b4c5654db588ce36d23f8c0e70fe12dfe0ca8b7e997b0ccc65e42fb86220bea607c195181d31b61008c6c9c3f0c741474e1d89b6117a70dc0ef087504ae280812b08dd142e27f87c684930924285858e9c331e7c3bd8e178f5237f43b54be585522f9270ac7091c2701445784e0d864e13b2703cb6106de1d4a701c75b0e9e37f62628c209437117450d82829bef16a42a94559840e15626f9c1f10e113696261852c81bf35b42d180df1b4a0f9c1f5825f064a13bc22e4def817e03a26f6c2071689379e154835b05d92d463d683bb07862d42628cc510a72272a645cc8b0ef1378e51a80869bbf1d0c26287469bb71c8448f87389baf155404383c691b316ac46c4b6196c20dea6a8c77318421e0a675c73b1a9e35443a3463b83961c74675863b0cfd171609485c492cb25942f64dd382ae0e32484c9091b1a19bc4a28d409b530f9c1f182811b1524266b18d8d0cde27346d486f30ed224243d04dd1836e04e26e3c4fd0f75371627e87a69aab00a46aa4dbd866613c26dacdcb09ea1ed26d9c2710b5d354e3be87631aa61dd2131c26308d936a64a28d8c9b4f0a243b94caf995e15b25a8c78f16a21dc2522c7a11a82291229dc6010a75141e3be85070f05366620589f497d713945f545a19ada1682305c60b022d096612c802c990b0ffc6424d9581ee1c626c9c1f30eb5361e27a8788989f1d0c5fe8c4e9af30d7421c4d778b4e236218fc31b063d35c63a184410e8935be1aa8351050535b601480270a4129d628a8a749ad70afc6e04a89888e2a22575c40d198223d4575818709751a061858680811f0364071808e9abf07541384bf58db62fd41c94d5d8aba15b2615cc2b0de11ade18586b69a8f07bc3fc4d359a6a1da26a1c2bf196534de6da87b29a6b1e7c3bc8e010f0d232607b88c897bf0c345ef4d338846166a2d0c2590852168268ec25d005934562cb8dbc988f1aa44d08501188e067429740a7814e1d32688cd01031b34442be40a7814e06343a140a7814e1d22680c7d30822250e3f48580814f1d140538cd686cf2c9c68340a7831a12640538367098604ec3e980a108822c2c29e88d30dae1b7444589a10d5214bc57389f902f6173c3044367814e347c1b3818d014e126420787eb1b9633243a3853d0ac21a6c2bf86d7021e16c435881d51a010d9e0c68497014e055c68a8c81060a250c1b38df49a2b029c47cc8f90fd534462078cc90afd) (ReplayFast.packedGroup 6 0xca41b44957840e23120f8c75103e21c3a484ca190eb508ce67e843c807708cc01d800b12120edc49acd810e95242601d82331212358c64589351af6255c5f04935846600ec48481530b5e1682484c233007616bc2a8848f09223634561826882a7322c6948d73184624246e58e16807708cc005803b02a60edc44a800b076e372c51183bb04d21c0c3498934952f1314712891f0e49288e6948e18926b372c69489a7126a2864511870f135a03dc3154a239c4a1cea50ccd9515aa10f24d3c7570f421c543b480f706ca18aa44ac8950f0524d670187509263365456a843e9223372c3ab824709b11a161f18359081e0db20a9c2330076002c0a986fb084a017c1d582a90e9a09a437f892f0d09228e3bd88a30ef11a166e58d290d0a228c3a2468588da1e7a283cd91122113663cf87a1122224c44e04153807608cc00581530ef61d443bc87830efa141c2628d3d048e081c63588c50e0212544d084d882a708cc01d8d2902a6358434287af0ec21cdc3da8db51c611a164d38d611b9609a43428701134213146ed46858f52310c398441b85760e9a1d4c1ef0e41054e119803b0016081c4628495112a106c0a9415b8b060cd466441599c061d5a0a9cdcb0016081c4628495174634a41d484250a3e09a437e87010d6226840ac84c313ee15d434288ef008a2e2c17c8561094e02441f4816902b6054c10d81bc82b3081c3e184110fd60f740228103101a073c6dc81590121225669487af0f4e1dcc71287b48d0b372c13486fd0e021ac44d088ef0ac212921d4c3a7075226c414082c500ba00b420787eb199215d41f581cf04360522315c43d112a2862134ce151a46385450c8dfa8077002c1198a2300760eec1db804304d21094082851f0c560d7c2088bc28c571f0c1f687eb07ba2034120862a84d336a42078cc9160e152456e827f07d609f46c5403b9446002c1198bed0a3e00ec1f687eb07ba2034134824104121a14315c74d1c2a1bfc381892f0d2624646f5876a84d308cc511803b08220d7c134862a807711343e184c3126a1ebc3b087371c5600ec54b4db78d4635d249acdcb126a269e3ac87230eb604a44d34935987e1c044d0891f0e4118ae511801300162fb428f8233081e10443f58cc907ba01145c3816d04423364044824103da012449a8e150f5e1d8439b87730076079c5ea89a10c551f0e3e18583182f0c046644bed874e0ea437d827d0502017456e83e307d6103c2088cc9146a040c583854b19b1288e005849114460eec0218a751b5210940828b5106be2f0e11c8c1696a311742c1829b199129d620887eb06be295e08c845e944712445208551040e010c37d8425020a017c1d5827d08ba0d7c2bb8575182d1bee1d383a905020e765b683ea846708cc37d839d191526c662d83a68df726c437d49c9835e05924d8c5691b6e130c4ab874c847f065411f49578ad22ba451186ea91f30cc415346fb873a1d2a30ec3b70b4312542a8439d9a220c341ce87d30aea2df21cec8f917bd08ce39e85a1046616bc005861d0df62f0c10483b70aa62b843a683ff0e8a1ce43908df30ab613f409488fd048e1d3c425836507391bee58083bb00261544570830d0506212c13c88f5017e026c06183eb074a022230ec5a1046616bc0058a0717860edc3a683ff0ab61ce4585873b0e12091c1b280f70b12225421f45a184661d2a13cc9571c9e0fa2119c2ff09b6332430e85828217042c362400b80161cfa080c27b04a62fb2005c6fb0016390c53a85a904aa167c2d0859d084e14840d78e570e7a358c69481010f5239643d641018b5209542ce84f30202080c52b8e1e8203358c2d482550b3a13cc69489c904e609e4119810113622d441e1876d1cb315746424e5784aa16a411a88b3081e3956524857a94eb1bec7218d2914ea358c645874b1a4e321253ac73d001616ac459823b0fd6063c721874d06de16ac45983ed1cae080c102857b0482385453a86ff0cee375253ac20504060dbc70a8e550dfe19dc49789d514e9395e2d588b307da08d4139827b048203ac72ac97b1c29390e37d800b11b2390c37d800b11b2394e3a5874d0e8a25143a14e5186160fa237dc73d0e8a002c46d86fb0e961d1c726c55d088e131c6424df587fe36b237dcacd0e7a1d143a68df51c9a394426186fa9ca30ffc6428a4d08d2254a727c09b11e939366fa8e4b8ab61d32724c205168937d600588db0e951bee18689730df612e26bdc7bb1af637d270fc72d0f4a1e846ba83ff0c5127fe3cf87570e5a1e943d081cb0aba13d44ff4c238f3e1e943b48c230f412f865f087ae9ac335843d34e159b96163a01bc5870ab600da6fac7ad0ebe1e943dd8c430e6900de01b875e9917322c3bd4b5196a21e926dbc30d12ae212c6be8db718f936fe00e801b09dd354e3bd8d530f01345662f874e98ef0dbc1ff896a97c31d843dd87b50e6e360c6da8a979aea1a8c48f4a75952e0c166ba870685ff137418282ff1be9002e005873e8c3b1fac0b886c51b7e042e1ef822080171d14005810b09e613d43a38e3b0fe638ec2d1859b04ba00b41858a748217002c27e874c807726bc279844d09ea13f46da8e2b097212ec13f81710fd9002e39e810b00161bc437f803b0c3a1d7c1ff89cf0ec22b344bb875a959b18e440584270a2a0c2c2cd8a759a2a130231cce3b17b6)) (q (ReplayFast.packedGroup 6 0x342c51787cd050a23fc3c187910ec21c7c48d8df300a2379247fc7470ac21d0c22188ff1c0e1d4247fcdf311fd2fb6316800b14760b1c40a8bdb005600a41738c7d05052f6e005802b0052103c1538d6f058e0b9c3424a3b8c5a195e015802905ce0f8a316c657102a002c3168e3317b612245c58a3a97b7205432b862d1c660fb45ed8d271ac635cc3378e0f13992f6e0058b8b81be2eac016462d8016283c316848914770af40dcc47f08f206e4291462d98b6195c40a8a0f0b5e002c25783e700362e2c04e8d0b146a00b44958013195a18b462e8dd69257122c51d46579256002c32b8b518912203e15e8cac8caf203c085800b0fd610442078815125633240228013054e195c505847708ea0a0417283eb004e05b46858103037a063c2bf8549011218b2505c7eb02160a0c1ef880d117b148c5df4657901e042c00587eb102a24ac08e840f19922d4465682e5055205b432b847b09e606bc0cb84c31179195e0b683ed0356065c26188bd0cae1e0c4fac4f70ef9195e505876d0f420a2432b899c917b1ce439e873f06de22f43a187b508863542407c00b101e122445c480f901e24ac40a8013001627d41f388b90a92026c685854b008a02343164a0b89ee1d32316c73d0e721d1c3a685610e7e0dbc45f862d16be1bfa495c92b0016122c505810b057a2d4423f813305c9042e2078cc90fd610443e981710215282e505800a97871e1c45e87a68c5b1e1c3d3862d0e29203e508880f09c6160a495c00b0916205450583ed0822103c153897312562d463f5828107be11e440685229257002c24582e5050604cc154847b09e624ac3a881598eae1d6c22181589257377c3a1892b0f0626b46318c3e92571d1c2218dfd1aa21d942b0892a917b22f461f4b07933a1db250cc779167a1e1a4b9c7d312e5282e24588b987c60f9c140809d107f11fc60c8478902b002c2418815059211fc23c8a19195a04cc1a8830d0a4520560058483117216bc505802b11b62054005883f078e281c09a4a0b8016120c45c85af0aa627fc5808209117216bc00589ff0906282c12f8a2304da284a511c2bd052e1a52505c00b09060f9c04e802d02660f8c140847e93ff002c241883f078e281c46cc8d915b924d61a8834d08f1236e23d835508fd21e643c87eb052e09e245cc00b090622e443c800b09061fac13c88d984fa32b245cc00b0906225653a8879895e139c5a8484b86a22762253c447094d1c2e3a98e130e1508fe6df823e902b0a5c3e647e7848e04a427e88fc8327010c063411f8326047a3f2c0510e151a9e0b888f5097d092612485808a0f09e43f3845c88bf007c19387ec8837156c40a437f990e1e2213cc463032611720a9c78f0f5a1dc438e81eb0e69037e01380291c7900ee1038a408017002c01d80df076e0aec6e041399ac627fa06fc00b0076108c5cc800b007604e40a980df1c6a24d211dc05f19b5054e005803b084604e40b18da901be00b412d8e3b141a358c694815309e606d45118bf9083e0c9450c82a908da1a9449786c111de116c5f6878082c700a44018e411ad9054e61187788273108c2d289d31a22167c6808c6f10420d4450c40df801600ec21189af1b52097c06f813902c6054c7224163801600ec21189af1b52097c13c415397b6086c43c4139935e38ec13c40df801600ec21189af0922255c37d801101be054c015813919be1534699835106aa28620a9c423005a096c506859f183206bc61340df8052390406f4101803a006c278403b801608ec212837f02c6054c080803b0836322c6948d631a4e117c1ff84d90ada1ebc39b86f11b6a1a9a26ccd2d1399117e3d687350252355a20dc3b71c9222b211dc00b04760dfe080815302c60dfa17fc3bb074d09e6136811b08be2b843f6426d866613ba0b1c00b0076054c0b1823b084a0edc456851f061a39240b98d7d0982322c26184f30e9637fc3a6423b876e106a0b1c15302c6002c645823b08421094610423b82c6054c42541638016054c17f8163084a108401d87e50016054c17f8163084a108401d8ccd005a05cc110830d07ba09e20b1c00b160e36a20a9c1010076002c2d5857b148e094c0a983b71159054e005803b0b56291c080857b04a6017c12881530552147c1d74153807604042bd824111b2054c3bd87830a0e1df20a9c03b020215ec120823b0986236c46c88951b96136451188b90a0e1db2080c00b007604041018a0b04da2f0c0a98a4109220eec1d1801102c6046428f82510a3e286c0e9829b02ca333401081b1013608825e1c00b0076109421082031416040439e8bc3184300b40b9830d0fbe130426184f318421ebc3d68de912a530865f683ff12a61e9c2208d5097db1e943b8844118412f0e005803b0406282c520849107760bfc0088ccd02c60464010809b0a3e09440b9822084db002c01d8203141604045e181530016080c5058da9020229a45208491077600445f6825104da319a5f6c00b04be2f8402f82e9075e0fac04d827d083e0ccc22e4be18052009c04e82e502ea0c944524bc3801600ec0808bc31097002c63e8da91c66212a5e1c00b007604046d482ff160f107c04d88608203080c2d5823b046a22cc52387eb1a120754080457b8b5615ec4594ac3852e2b72456c05f115913362b88a3d1a6e13346a04a199b160faa17ac2f505e6) (ReplayFast.packedGroup 6 0x95c2cf842313fe395c50e4a75853a2b7250ecd69143333ac3a249ff977a240e14a83bd19d11ab6157812903ea0144356890291ff16a42148c08917b144c6054801926a287217fc2c905fe26fa385c70b0ea113360058145099a10a412e8d01173228942d2809d04ba10a401383e7117a097c51044cd899a051400585a904aa237c5cc44cd828a23fc211806500161334244848b0026120c213802d04b638ec66785a50a92152c6a6874b0e8e20043a887270ec61de40a1870e90031d0c4c888010de632ea4c8cc130e7519660998adc899b051447f8427001613342d2862d805a096c66744cd828a23fc211899100ca109c005802d0a36096c23c859d050211ec5458133002618b432c84cc8c5b18b41f44659813628d430f8b870cb126460a288ff084e002c4adc02d12ab146c51348ff801605143e1802d028a002c28c881513a631f23e1c25b193518ee3af87350c761dc232cc54d010d187e04d8a3502060222266c3c7138d06de0a58b07193600b20a5c519058e11e20a2c1b70c3e039c266800b021629340a2848309120c3447f860508ea097c6de84b8828b06dc085861f01ce133406d80e5084a002c32c830d0c0a288c0a5827d08c6117456e88f5181e080c5fc8271096605120a5ca4d08fe32b4141820305362904666841f078e09c4061814b010d19660db861f084a042c266800b01ce29343e1895505520a0430283ed04be36f425c84f30cb1255630f87c3099a23fe186828310c2181234ac55b12aa161a32cc73d11fe1a543d287710cb2267234ac55b0b0e1bfc37e86770dda1a5450c48ff8f221eec3b98b950f4d218619782a68f87133418681b70c3e002c08580e7149a181412f8dbd097213cc1f68425057a0a0c142873d0e9a1f0c2c3855b0e951f0e37f86fd0cd61bb448d874b0f0e1a5626789cc899b002c08581b70c3e039c52680db004e1a542418489099a2e9c5ee818502e91a560db861f084a002c073810b149a00a40dc82a9057a0a0430283ed04be09b45f68d6311fd187e00581b70d2a187c43087c300591f361b28cae8f8721842458d848d2b042c0db800b0d2a2934128802d05260d4c5df82de8d2b002c34a848309d2055c08581b7102a00b43e182c9086d1f0e1288a8505061a861f0830111491a5600581b70c3f187c16fc35306ae11e2085c00b05be29ec0db8695004e109404e80e70216148c3e18bbf0906122415482810d421812085c10b11011f0e16f81b714f61a54212800b004e148c0dc847b05520af414081350c0a29d4350c3ed081e33245d381690d421e4457f89910ee51a863e185370ac21e2c3508b4107311f0e70487430dfe1bf44e286b10d4213dc40e46a18f9a1df234ac00b036e187c0168437059236c454286a1101a08843f5869519911a8600583dd07c21f0c1418331044d1a5618083e885bf002c53d82df09061a84430802d061a181471984b902ae11d434a48618a2638e2350c00b05be120c24587430e9a1d1c39c87210cdf091c4ad42df94f606dc00585af05be187c21289ff057a0a5c34a81b885bf29ec0db800b0c3e0b7c0db830d0c0a38cc25c84f3001616bc2a88553061a18141f684250e7a19bc15482bd078e081c350836f0732218433a867710ae1bfc1bd80371b4d19be212830d0d2a181414283ed0e9619bc725856d1787133c3a1466f8de21bac335884f006e349230fc437059220fa16fca7b036e002c0dc82df059210ca16fcd27001629ec0db802d084a0b7c70486fd0dda358c15e82810cde187c3024af7835e06ac23d4a8b836206d423d4a7b801606dc1a9835708f200ac5df48f391e61dd2537c4f70ed925ce57b87a6917b29ec1f3486197861d5a16fc7b50f4e110c545421d840a1ae20dbc2df07060b7c10d800b05be2f6c10e8a6f07d60a040db88bc843b002c241897305be218410e8a0f1c661f7a5edc2df00162c1c06f81b9013a2e2e14083ea960f20fc449882108f525ce16f8973001529be0dd852292e729bc10d83e707d610444b98281117a06ec0dbc1b7090129be45c821b08220fac4b9828103712916030810701d12876140883e8c5b29ec11042df80160b7c3168029059622d61d383af0776017a3e6cb070f4118b6005862d149a0b7c5ed84830f9a0b241f38a6f03710b7e005862d149a22d416f49d1858232da266cd27099a35ca45ac00b18fa205616387ca85bf2e2c005862d149a205412f826d17da358c1f689d1091235cc3378a45139a1bac37a82df109e1a4c5058289116927466b181b905520af447fcd7311fe19bc5228a1d13a12fb6241845d04fa06e25c5c815001618b45268a6f1c662e2a537cb8b11ea026c5fc84b507d529362bd8a3b8b5621ca40ac657102913363378a451ac6088c2668a1d8dd60b7c4278a0b05122872505c90f0ed923fe47f877c902b18b400583e307ce02745078815005923fe3c58a4d0f6520565c684af050206e44958483023a13a4705462d8016205431688ff141638cc63e8bed14de28ea5f6c00b0c5a282c40a8bdb98fa23fc7198b8b1477097c1648283064a107c5fc8a8502e9282e005862d11fe205450582cb074e0edc5ed4a0b82161f341648da3141606e247fc3e70f9b0b246c5462d8c5a2fb447f8c7d0f9923fe51d83ed001618b4015802917da122446b851109e6236c0908935102a104409a810307d6))) (q (q (ReplayFast.packedGroup 6 0x146428d842305920ebc14e82e5060200b402e81db1656121c484840b130523fe08d84230102276c20589088f9b020457b840b0236108c4f28d6308120fb44ed84f30a3223fc0168d0104ba027429e85b307d61b5c36e88a505f21ac44d081690f9a23bc594c53509512bde08d890988462422545c27f08ba36fc2834a459342376a3e6ca450a7a1dbc3e687b6948b1b5c36e86ed1342291253dc45902ad29162b6890d0ee1279628d8c9b0b36095c2d949bb8a36302a4cccd6313321dbc5ac87b6933314f436b86ed0ada25043b84477898a266208dcc210235052640a802c82830a0c1f48477043e06f208dc1410102046c3e18149090e242466084090816276c28c898381020a740168d0104ba02742d9819b114a245e0c5846492131f0c1f388c31305052608d81410292055c13f891709d105260a08081093e046c3e18081102a0b9401683011a02097404e83e7120a102c2d98ccd03aa242208dc7f3029202040a08487151e146c12d8ccf08fa0a741c9838d0796021401f807f135e16cc0e8811b08ca26ec3a441d18462074413849bb898626ec1f08301102e22924ddccfb0dba268414183e908ee087c0de81bf11bd26be1af88098b06305c0ad41498282020424f814904fa20220a4c7f30102096c667847d0282127c099851b151e346414083e9013605240ad821f098606f4431c1bf0e9214f436e89a111bd052627485b3066a33340e98149004111f6660840908160f740b688a50b6505060a0847d0f8609fc431447d88fa05020edc45d04f232f4257414182821f0c0ed840b12b70f9c1f1809d05cd076e0a0808103b6276c28c87c312b6260c1f3495b84aa050404089db0a321f0c6608409046200b404e88a507d606141408cad121324241e58ce8921303f44dd48ff9ac61dbc3d887b70aba1f320edc08113b614643e185b3184d06de0998cf6828305040db8255010210a41c9838d0796021403f87f310022bdc1f4821704e106de12a8cc108120f74452816d0fe5050604081b70816109c214808102822a3c2c9802d100211ec0ad81330986076c39c41a18f461da40d0872c83b71c840e581db0d82237e485873a91731ec44a0876c8ddf250439241db911233ec3a441b7884e10a42d9814183b6146c3f9408182820ef40408489036e1f0c37780290a32235a377c295071a10241b482bd05d906de04081410912109c214895a82830504040842305922dca0a0cc210282020424189af053a09e422e8add1982315c1c98dbf008105060db827f0282020431d86ef0f86218e0a582e48ddf05040db863b010211f6213842908f918ee2a58157170213a223ec27d107d0b4e099847c836f02040a088ff05a61f0c0db8c4d071a358c1f6863b040e310c09a854b0e96218c609463b85a633a40dbc081028215342a78d01036d0b4e040814105a631341c6863b0fe2237a31dc3dd07da358c2148427028202042a58597005a2a2c11082230c5a15cc3a5462d8dea171634985f885a710a421380810a9a18b20edc9e5005905060a0829d02820b4c1c28d7f04fa076a169c5550aae169453d41db81021fcc28d825b11be152423c4141810205042418c5304f2154c1e08add19822cac2c98cf7118610a4099802c828329140ed8ce90102109c21488b90102047421488ff0fe6146c12d8ccf0b4a1524400847908f62a2c57b82a9024205045948392828313a46b183ed1982065c111863b0ae61bc437986f50d3a184c4d086931212308c5418d650dde171444881cb02820b4c39d4c2392321da245cc48b0aa6164c01681331939076e52288b9010223fc59581db1885291604088ff0782308c5e386db0852004c5c389d683b71694274801b023a076c3e185a30a3229140164c4381022d063e18b41184f340401648b9810223fc2458c270296103445c4c27836e0974522c09d1489308e04088ff07822f1c626838d1ac6004c1f68a19011e168c279874b1827376c35f8c098dda36b250ccb9513ad17e648c873a8b8b24643924081810216943a585f908462dcc15d85f90846209c0b18c1316e601241d988ff0df626c414083ed143200ec6878a0d09e617143a78cb10eb517163a287211b5a0ea42e24a198e8a1d0c5fe873b0e8e116c35f89ea8bf317e450c8acd877a28762478c9e94332b3450c4903943a30222fcc8ff0e72308c04085a518420ef46b1890318aa1d14694874709ea17e2611ca1918432874609ce3b181300b421385150d6d2e5608180bd15c302fc1c74a1d805239024e4c02d183227220b7c16f039e06f2351c75b098e1a8a040c0810c7202043f889fd0b35212e13f84c081030204213859f1096166a4ffc3c117451a8e4ff875a8a431a8c5ea408181021484646859a8103279447f84f3037606d42cf8423143a0f04040813997023132040c3c1172a1554040855117462b845808d6309d21d2c0ab838d07da10241ee836905de0aa41108223027215cc378892f11421d12570c2cd09362b841c68bf787b62af25cac551168e0e445ca8a7a943b2f6c50e83bd10761544274815719d128760dd8bdb0b3e108c50e4bed970a08825edc40b0b022e045fb45a1877a16825cac55115c20e424ffc7591a2a1d4a47fc5a911fe27fc602802d1683109c44d483b891e20ea53dc4e902ad27fe4ff8427173127fe47f85a91c5223fc5de85a9005a) (ReplayFast.packedGroup 6 0x20320a1c5b302860fa421183011902130c0e889088287108c21382cd0b6601bc1f0809b042e160c141835f11f105062118429028226ec009825b0b3a16cc03783c5151e11e423d880104fa04841f480650c3e2b740ad8747098606843b7875d0f461ccc0a1871a83432a8c29e86d70daa222c31288bb11e61c2c4c881a08283096c3f88a8f0282055c40442a78eea1d8c45b877a8283096c2ce857700de0e741af8305092e007c406818f054e0f840a0439d8986096c211809b07d2088414081b109022792182c4c304b60d7c01084971c1a0cc4431814085c7009c0158b0714490b8612e85a2841b133c2208c2b0ad901be106890300dd083671d806e83f31ef43a441db83f21c220afca0904e102e608c815e8103121413c407f840229e2037c06f00fe020410682a305c60fb4660840b03b602e43d887b70f5625dc378892f1aea1ccc249827883b701fc151848503b50836037807f059e02041bc83cf01721ec43d18443098a08343db82e10f5613d422d86bf0a5a0d7418283ed07c60f9c17c809b10361acc34e897517e10c162ae844312ee238437986b508fa206a171c3e701362fc2170c0810f6e1f0c4ed84f30a3200b404e83e707d60fb417c89770d5e206a106c07f08160f9c6bf898082db302436b40b981720fb4205853d0dae1bb441740b980de0f9c04d807f1afe2fc2037c6ab00de0f742048cc100fe0e7415180b904aa22940c38916817301bc03f839d054602e467483db198201fc151827905c22af205cc06f073a01fc1df83db0852108c0408c9f157a124c171820b143101be1ce807f05460e4c58883bf164e0fa43f9806f0502020412d80b905461a840d4816d07262c441df8bf1170a02f4138894b143502e604085b300fe0a8c12d86a1036a1672037c7f30e8e0e74211807f16220efc1518393164e0fa417c84290172164c32c85970d4205a40d481b1110e00d40408b850b06130c10687bd0a8e1b5c36e86df0d621aa42fb806f060a1f14255cb2909551f166c384f50fad0c16182871680df1b7c2fb87bd09260594001873f0e1201440374659890a325c32c8cca873b0e74355c0810e910e761ce87f288fb2ddc41182fa873b0e7428d81b500fe164c2cc84f30d560a54694847d1ac60f6c1ee840907da229411087bd044614fc14186d70dba0aa437686a90ae611b43d646ab80fe0a541ce81b500fe1664350c38d07260efc276cb2717d911f6205857d0b021aac0ca84ec873b1fcc1ce808104b611f42ce431b86360c5421c44ad8f66110c3d244a9857a0a0a1cec7f3100a1a843e2807f052a34a41ce8d6304b6108c1c68bf1077e026c29e83e9114a1b5c36a82f902d21ac445d8747095212b46c385370aba31d23e2c01f00fe0a7c00e87c4900b02041ce825b0fe316cc2ce46a1873a096c03f80810b3a16cc14a82bd09020a0c0d886a0873b0e7403f8583199208dc11c829f0f890e7627489f707391f5e4648758873b096c1ce807e8d570a7c193898107d10e7614a87c513022032131cb5307cd01fe610807e8467169c55b411b965e2cfa041c245100901fe041811b010201fc3b787b10f5608cc3db855d06ca13d426389eb0d7e1ac454482f907c60fb4657423380fe020c08d808108160f9c3f883e30eba0a043eb876f0f561ec427a8365088e1e3448482af116e132c26482630d5624bc34986c117aa08ca0b1c1d514d501fe1ce808100fe102c4c18409198210341f6811b04aa08c4506816309e62084279895b053a35bc13c802d093a14f408c86d70dba344c37689a1098623fa410c7710f660d9429e84770dba1b7c3d289a10d262f4c296843f037e130c075829d186a09c21cec07f0816260c041811b010216cc4ed81630b3e31bc4108dc306a20ebc1da839c9307046c4c1495b9ac614f436b86dd0dda268447fc56d0aba23ba0e8c7bd03a11a8e009808683a323fc2a0407f8106256c04186a307c609fc1f3825707260e34593808500fe074425747f18b4e36623ebc9b1075e0ed45b6479f84b6168a351c0810d4616cc04186b784b6167a351c08307c609fc1f3811b1752313405b8041076a260a283c0ef17f50b9652a87d6839f1a8c3af40838236108c21382cd05ca2fdc172829d010505763d887b7098e2422041c2e50f3e1fcc1c9842301020e341e58083007e021408d8427059a10a412d86b705060c0428385b3004212742ce8119039e30640ae479f85ca2a3c2118081053a0e4c1c683cb007e26ba172c0810236108c17283ed08161e7c4cc853d0dba1b7c35486931b5610e42ae8ad48f9b260c3cfc7b10f46131448442e58102046c3f88d2908461f34279859305ca0a1457b8d63121214f436b86dd111626842288d1711de1e7c426876895ef2e0c2c042e58102046c3f8842305ca358c4f2c909130714f447fc6dd0d52353a3e6c081023634a4211859d0f9a0a1447f8d63121214f436b86dd11161aa469848ff8b3a1f34683809b050a020408d8423150e087c3f98299098613b40c781bd024223fc484c76f0f1a1ec462f87aa91ff34a429e86d70dba222c35484510f3e1f843d047cd8fe6020417285b30846046c21382cd0d6f0a0c1f08301114a05b45fa802085cb046c2118427059a02045d48c4d079600fc3f9828307c20c0440680208237046c172850f08461f0c35b880300590b963e6811b11fe)) (q (ReplayFast.packedGroup 6 0x39040348d1d025e05040348d1d00de050c670412f828201a402a8a0d005a02742cf83e70aea0fac13f81b10af208840c3846502d20a04432805d05f213cc4dc8cd30dae1ac43a38ddf0955015609780550282074428a89da83a3074412e80690059074631c805482db14540b6859a825f04bc02a416d86161f445088575171104be0348141025e145471e412f828201a417085a30b3600b418587d107d615d45aa40558e920154037842900de015409783cf0492074429e83ff02d907463d981d10f59056e2218bb4825f0154097806f028201a412a89db0a32050e016809d07ce097c5f0412f8e9201bc02a853d0dae1bb409783050f1504be03780550a7a1b5445d86250dae1bb409785b3079e092425281d10eb6056c0a182411941050e0a0859e825f01542d98141168101560a089b90e92050c03780550efa1e2c6c987a90a821b5445d812f02b70ac459e412f80de1df42a086d50c4a1ea43ad85690b0a0f3c0ad812f048607920adc36f0daa22ec5dc87a90f8e17ac0ad41d18a7a1b741b786d511761aa40e8405580aa1cfa0e4c1c9099614ba02ac14302821ef42a086dd0daa1aa445d805504960dbc15381d10eb10a9e0a187bd0a821b7435486d50c4a22ec3a2894d01061f82125c06f0ef635d415384230e4d01560a1806f00a9050e0a089b9028506be39d8d0d05121d0a0a1c0690282050c12e821b05ce0faa0a4c06f0cae21840a441438282050c0d7848510f106be0a181410b4613cc0378069049602741f5828105da06bc65642ed891a1d2429e86dd1342377c6ed424b8a3200b20a1c1410b461464279859f00d2050c016809d07ce0fac0d8827f0aea15e423281870441050e0a0806900de00b404e83e707da366c0da81430ede0a243d141b58efe1df44d684770ef101a603784cd00d21d220d7c27f0642112464782ec82bb1d3c4ce875682b31cec4ce874280d301a40378e3b0a7a1b5c37681591a6e36b43d9415980de1cf429e86d70dda30943a540698496109c0a087c308fa096c01387bd0a821b744d086a900d2283427981b5035e05640ae81b1003e08dc2738c81032e0fb408c849d15ba0a144cb853905cb24dc377415984b62834279802b028238ec3e180271a5211b41548847074e32cc02f8159092e01ec03e893713921cc454b890680d301a439f424b82821f0c3a241b18fd612ba0aec2bb196501a6037815d073a01a43d58e3b072a0b92034c15d073a38ec125855d03621d6c71d806f033201a22aec15d0282096c1308ce0894b1eb461287a88497057471d839d00de0f3c124c7810efa15743bd853d098e13d436b86dd0dda1ac44d089771b1e2a24297852d080610140be83390bad05760a0839d0496092471d847d0eb21d743ad853d0dba1b5435488bb129a0574578447d84b6169c2cf424b84961d2222dcb2d0541092e71d8747049214f41ce836f0dba1aa436a88bb073205043cf84f30e8a18940418d4a84930e7403781990efe1dec12487511aee221c125877c88930c84679424980de0e743bd877f028238ec6a4824900de38ec3be84f50a7a213436e87630d5211bc42c842389262252124c77f04c20922041c2b1010628da1cec7c302831fcc71d814085a7122c45e425787fe1b5c36a86df1112215c45d869313e2197c59e8af1087210ec19d839c82b70dbc36b86d50b8622ec2248b3d1b2e2bc20a0c06f0282056c00585a91809056e0a0842300de0b4c12b87ab02b60b963d887b70efe39343c6425780de108c12b878b028214f436b86ed02b60c1212bc2d300de05040cc82e504ae01a613081b10f5234dc29e86d70daa1b7c42b88bb0d26197c5788b3d087601a415880cb19f106c629e86d70dba1b5435488bb15e21bb41b78c2503621eb212bc14102b7169c12b823502b61602172c26100de0f3c3be8d490ef613d417282b10496221c3c0853d0aba131c36b86dd11121bb435889a113e225dc52984a51bba100c0be85d6849713d43bc853d098a1a6c36b86dd1116268435488fb0a5e1f84125817b027a191c0e642d380de108c0a08c0705a61e34214c78b10de0c12169c7490a7a109c0378141180e098421489550dae1bb42428d630e960b4c3a34429885234dc45c44298dae1bb461286d511762cf41b78af10dbe1a4c0cc8771165e0d94155843d0196248407c442780de1cf21cec0cb00d203e20a0c06f099a0502182cdbb12ee1e3a169c3ff1ab9020e1ba81f301062612124c53d0dba1aa44d086d711161df43a8877b0ef2131434d88fb09ea1f84125891f0a5e173c32481c90c15074657881b1906a06c20e7c36505562faa0a0c1410e9106c640387e0828301bc21181410a7a1b7436a86a911761cf43a38bfd0e8a1cfc52a8d4b0562201c578415d8eb21f84158880680ab14f436f86930daa22ec36e86a913421b5c4458d290e7a1d1c5fe8ddf0e721d143a1873f189e11bc5738a5517fe0ac457881c917f6173c47380550b6905060a081b102ba1d220d8c48512a9057612d851b0b3a16cc0a0815d0e8d068624682d282bb057429e86d7111623ec3a1415d84b6146c14282bd095212041f0830103623324110414392821cea0a0c42300de096c0a085930a36050c0ad82490f99050e6a9815d039e359c53f8daf0dae1b541b788bb0e8a2f5c528414184b616742d9815b0282050a0adc7eb07ba) (ReplayFast.packedGroup 6 0xcee26682cb0e9a1d042b18739117e1bfc37e87030cee19ec3498b67092e00cc19d83988b8b133409783ed0c3a22743a685c5048e1ce22e2c7410ac617142c5489d913a202c2cf8ccf153922de3b187750596264a44acc731016167c2ce88738a2e2a7a3f9c7130e2e2f1438c458d8e121ce44db873a825f13343a0873d025e13341f684170b5621cc4128333046a292412082550b1a1bfc3a68563161616422c6c3710cee24843a68b0b19261cfc2b1858d076e17162e28702825f1cf41b884cd082e16ac4398825066608d4524824104aa1d14097871f09fa158c2c68ac10dfe1c642f4883d08821c52097c73d099a0fb420b85ab10e6209419982351492090412a87450ab2291c09786ff112a22f433c86a90fe624a446188b71c55230e2b185911b8a20f46e548bd997e1fce3f98772912b1fcc3c8412f899a19dc44a812e91731cec700873e825f0dc441285e90ac615940978e2a912b16ac22084471a6a20f457d8cbf0ed9221e66685ab1ca921e611a8b8d104a16ac2bd84e1149121c66938b5c90c71ddc4d68c6090c30fcc42ccb6314550e961d583a5074d20fe16f883e90a311ec46d8522909b039c4ef469f999a094c13b412f888211343ce83ef06e20de43b9812f0d3e2d8426188251949211e3908aa1025227a241ac0550f0910ae215842d05860684016436798220d9c4f1483397c620e4552482f853a33a2411c01b008120862c381a70b15206e2488df69027124c453480d86ca0fcc657480986e62592402c2550af50b5e30a865b124620cc16b480189b615f422e832f118d0cc6198838c8fff0a2438647f389fa163a3f8c7190f2e17f61b9896a86772ffc1f78ad31c360f5419d80970bfa193c48c82b48fd71c5c31e876a8faf0e341c783310a39051602a840b02891f461b28ad08f9b0ecc161848913860bd654d82f48f970fbc3bcc9190cd21fea365c4cf145507de51c8778824f1594365412589b62cca004c6d50c4a04a40fb86dd0d5207a40f280d108e6049445d8615130e014402b87c90b6a002409347c5831e07623d8c5650b851e9e57e87a381f210ea3cfc48708fd1e3609488fc8ebb2b1c552473386e6158c4c5471b87de25aa37dc051194e30f457841eb8d5a14e40f546ef878e15421e9c2fd07a51b9600d817119691b1e1c683db05051abe6718e368d570e4419789e28baf175c3c746a180ae201c23984710a022b92342c78307fe1eea1d2c3a501ca20fa32cc2c3127a2ce41a581b88caf2afc655847e8cab13f44d4464790e214fa0c4cc0f018a1194197827f0312008231cc4fd17e5107e20f8a808c3f072c1b2800501ee10fc34786910c2627144d0892305b211ac5e945ed8ab613f42f68539131517b661485ec8c1b0b2455f460b80361072304c96f0e29175e38e85d70ebd17ae3c783f30f09175e3dd8577994e22fc37f89330ffd048e00280f70bea24cc4e2807102462c8c0258aaa8abb03dc4bd88d08a43162c41c8b3c894b2bfc02a82cb894a0b2c3ba44ab8dca1e12252c2cb12d9125e38889390ea511f63a880f70e1d11de2d7886888930b241d544318756300c1d342d185a2255c21842d18892124424a848b08620b444f68c1113c600fc14c802085a316942d583b308ee0eac1d3805d08fa0b446e582690e02268439d8ddf12190b463d3877305a21eba23ec01b0fa611f40ab8c4c88fb10d41a78dc885a311041b287b51b6a131429686c10d8e1a744978693150611b414282d107da304223bc5a50b560ecc154828104fa304462685750d8a34a423b87a70ee61ebc3da83651b6a11b4262895888ef34a46e5891108ee161c2b085630f2d11de37f8701125e2684236876b0f520d94262852c88630ecc218444b87662da2224c3b313fe10c66748b6900be10a6072827d16e5109e2688c44884713343ce441f8caa22ec65f40f387ea03ca0bdc82d0a5e173c0bd813d0c110f36527879b07de1e021cec44b0b850e0e245855286ff31b4710434d857a0c1614b82f085db08040068c6685730aec15c82e78862015421b42e586661062170c0ff14d9029e02a80a685970dc41b78784826704cc0e9816484930fbc12442a78056009c0e98165112609c212fc37f0f21092e242845c84931b5c36a86df10ae22ec349891b14b210e41428be483df07bc0948813126d07461038bc6833b0fcc4b54131821206740bd81310c1a07320dac2470ffe24cc66a416982d21d220d8c6d5109e05220d7c0cd0196079a0c3c4c31a3d05b629e86d5109e05243a6416999ae05020a4c90f0e8d050e4f785371771050602a874c825f1e0c6d387a680f729fc4288c3e80df146c2cd405580de133402a874880d3148449b405580de01a40978055028201ec12a8a0d06a20f8c1f5809b083e0cbc6b7407b828201a40978ce102820e0a034c12f00aa0504014816d196601540a0812f028605b41d38847009201a40b4888700de052403d807d11860c1c3e583ed0f7a1a141428a7b0a8213cc57786d50c4a37344cb85390f7a150436e86a913420b943ac876b17aa1cba0b6c355069a276450641698596340a0a1c12f028205b4097802900aa05040a18d43029301bc1e686fa828704bc02a8143077235aa0a1c1411372050c03781af0efa1dec27a81b4828701540a0812f0596211c014806900be0b2c1d3802907720522097c069005a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bf2342c8f509b601542d6895d0136130c12086850446088425a83e907da1ef42a086d70dda27343a647bd83da292c3de468589b601544ae895b098621bc51e86850ae5256e47a809b09be256a4aec4db0e95256e6608880922b192c15a42578daa095c4278820815302a4058843a920313cc47940c5818a22ca460c03f081a0e3a42dc3f312a51ebe3d782370fd22b623d7c581082a29823d1c48314e91b1e33388570cd6213c43f868d13e227bc41087a28d5f2efc23c4433940e120c46043a589120e9217fc3bb040a155c629885b08660b2417f8d1b0d8e2a140ab86af09d1185e0738b0682f3190430b817889b3002c2ab806500aa22cc3448a7b071a0fb426c87b50f761ebc3b984c706ca36d465744d98aae29040058a7b071a1d1c1f688b309b21aa43808b5c89b301944598ad7098e136244cccc1071a0e3c683829f0a391e9607a843c8273358c09c8dcb12ba1462256c065036a0154729413982721ed20dac48b099a22641de81d1002206d4101805512b6059c087874d00aa01946b183bd1202358c3d987a5095a24524adc4cd113201540328d63037e1d344ad8a310f65256e02a80651ac61d341de89019b12257439d41b5913213340e883b300ca01542eb8739036a1d3245ec739048e1d320dac709036a1cfa44cc48b0aa22f1c10180650cdf01542d7452187d609fc67444379a0e0e320e8c3c103a110ce1dd805d17cd0e961d2889880cb019426642939202148209cc77318be1eba032c40b171a1ce43a3840b00aa01941d983c102722ea41318b270866198c21b8c9500822e1400d8a20827304e403283bd0a920f041d9814108162e3402a88b3050a341c04d809d12b609fc1f1843305ce0a4c1a9847916ba1c0c34987eb16b6269a032c0550282102c1c68d07013a2d1c5938b8d0136040c4ad88bd0e8619bc39082d100ca356245ec40b071a341c04d895b013a05046bf827d107e122c45e8720916722cc02a895880cb0194517495b854a0d7c64049598e8e15843a64139899a04e41e08bda8707081c1c1406f8b3e226c0378d1c924310f44b4892091671d1c2b28740910f1694459882504aa0ccc4434955998a27b42738c0c84cf01b41338cc4929b1d543b0875907de158c44b494b87de1d024a3c72317661d6a3c6c4670e721c843a68b0b048e1e3249ec50502fd1ffe3ff871492571d1c39c88bd8cde1d0a456c7090e7207ec390482f923e2d0c65c480d8ebe1c744db87708e1f157c40641f18ea21c9c387876303e2187a19ac3b3105d01b6168849112ae064403684db1c3a117414d827f117906461db82bb074e0eac07288ac80db0b4419a81910922255c3a2892b1c4601b43be492b85a20cd400589030922255c1688191066a002c4958bfd0e821cec1f783650b1a0dec34882851342290a495c8570d1a12444ab82d103220cd4005892b0eaa1c4c31e876692570644248895710ae1a341f7858c8cd319a44db47f59be61ce2291c61d0b4a1d3219ac45f05a212440978957059211e449583350a45117e2d2889c866b1fd426d829b11ba117c19a4523927a148c01489be927b2a7c149492985121cea48bc72b06e21c9a488cc0307551ab629c83730ece1cac38986ad0f2924263c883730f39241e392872911ca1cba481c74106e21cf247fcbe30e8123f658687428d471674073859a878f1a8c1e343a5876e122416187cf06ae0e9246fc1cb11bd23ce2d48946919709642cf47ff8ffe1c3a2e4c5c9136d0b962c082e50afd0cbe717890e818b0cbc06248c98b4a2c0217ac2f5074d231e07382e6918715f4564857e88ff04d423f48c195ba09f432b483d876e2bd2315c5a50b3e14b62ce8d6d035b0d5c17341918b5629a2036c7510ef61c3c4d680f70c561e0c2d2870f0ea203dc21e8691134214b4261806d0af9062613a827b035a075a062c4db107a15f406280210322062245ec4bf0c6e33240978b1e8feb120c70e84db199211742c1827f025e2cc2197c4e10afa204419781248fe70d4c50047cb877a327a37dc30d16f911fe23f827d15b91a2e3a087390e9a1cf41fc88c086a312ec1a884be8c4f14444f3461197de18445d045ff878208142ab45c5840a216a0bdc4d302f515663a0874b0b1a0dc42af868f0d1a19ac376837b11962de228cc7710ed225143b5412f899a0fb420b812f00da16943a087390e9a158c19c868b109e22fa19cc9190e7638fc7234267899a105c03685a5025e099c3a6873d0e121ce437d873e84cf1334165841700da169409783ed0e821ce439f874d11a21bfc38186770d260e6c48c843b009231ec39d414f8ea61d3c5ce875882972d9c1e883fd012f386c21c8097067217fa036c73d07da052c0368559174a1d1439d8b9d0e7d01b60a5873d025e133420b83ed029e187428c87450e821ce439d858d1be603dc1b287cb0d1e1a4434b87430bea24bc4d085cb092220045fe87470a5a352c4a684c3055a15fc1118267048a078c036845a8a331c4c386837112321a3c349866b0fe61fec38a84911595053e09784cd07da0b2c0a787088677189c4c242d38fea2e9a0a7c8bd0e7d052e39e812f099a0fb4233848b0706154410385c5078e0cec169814b0b3a146420b82bd08fe2ac40a7841919920da41a689f70afd052e12e825b029600b2169c48b0a1e26f41698b9b01ce235a45ec96b0e71) (ReplayFast.packedGroup 6 0x2c3a0873d0e421d14384873901e21cec0a2c3ef052d03c63a282090e121ce41d48721028a1cfc1db80f0828b045400589030e821cf40a2870883d7158c28541458e361ce208ac7210e8a08243848739075205140f583bd01e31d0c0948555039634bc3a680550b4a1d043a586cb0c22133c37986f7022a311c07841eb8e421ce41d48209028a1d14384873b03d61cfc1d9849b0aad05163a281290e121a2439d800503d61cfc1d98ce9089601244918bb70c1d042e3848585117a1ce4390810b158a1622085c55b0ac61d2c3a0810b028a0d9a0b0c11902c117b62f68d23048e37ec3148e2c8bdb372c4cf841b0dfe131c499875b0f52351c398418b83160882285c7390e8a1c841d487e689471404285447187e60dcc43084a3190511b60248840809f0dcc02741a588e2069423645c587560e9c02e883e81bb037404f4573890e029a2acc34f118d14761db82c305ea003c1018bc685af0b5c3484517877a2aea0fdc1fb039603dc2e5867f189615ac11742d783f6001430a82d7159e220a26fc3ef1739116619688a6883f0fe458c86ca882f0f0c2e241439176213c0a140f19342172c44880f111d90fde5ec843a875b0394671417b898e13dc387405980b21a8200bc01702f50ce602a8740806f161401b43158b0a21c2174c44116e1042e02a810a857f143c25c429783f6187a11dc2bf07720eb20ebc3ef1c3506a61b883f7062a265a0a9c2a30db504de26184db0d0a02d409b8153035206f63a0855f0e9506a61e681a90ada1d2a0d4c1a90dea1a4c3788677079a246439d8ded06721c2a0d4c203103632941e681bd03521e044c38b450e3906a60d4856d168a1bac38b87130e3e213c31c41bd994a0f343a5856d0dd6213c0de878312c61dea0dec6f1162a275439f415389b61d2c05a849112ae130c26d8685026e054c12c81910e7a0f342ac4153879a12444ab8ca50ada1bcc4d081bd040623c43a681531616216a0dec3cd194a15b437a86930b5e1874431873b129a26dc3f54137816a124409b8957066904de05a8c57026d06a60eb83f314561bac37a884f0d2610e41b2876b12c61dca09bc0b5026e1a1426d81a90e7e1d041b989750cee1a3c0de896d0ee106f61b28919087a0fcc3de41a989b61a1405a81370406206c0d48ca50986075c51586f10cee06f43c889091c4d06f605a81370d0a130c0de41d78f3a1e543b385ed0f0906760ce870883531eec3d6879b0ee21ccc3c7413789221f2a05ac98309b61d2c09b84db016a1a1465284c30e9a162c37e87010dda268451581538f2a2cec3b340b582a604dc26d868509be23d426e84c3048208ec4c18297016a105c1e68ccd05d22b7413f827d00861d340eb81a904e2031c2a68b6d0756107c10f84c109e6254a0ebc3cd194a130c0758b15139a1eb444b87708353137c26e8ccd04ee2b740eb8bb10352212a05ac297130608ec1208153026e1a1426f88f509ba136c22c8ccd09860f341748bdd016a03ec4528173096a00b414182c50e9a107c585895285d30f3465281d7176206a40158027098210d402f82f905d20b2c3a68517083f107c3c7451790b2254c27e8794852f09040a984df11ea137407f8297040a3334138818903ae06a42a482210a3a336214bc153040a23d407f8983002608ec12084db0d0a137c26e88c5082e33344b28271146a075c0d488a484772b3409b868509b6130c65282970f761eb46e3823b0ee10a5e65281bd0e9908ee37c890c837b08ec3b581bd0ecd08ee5ac83ed07e61e542f68785076621520a9c4db0d0a04dc0a941bd89fa216a0a9cca50e720ea43c68744826f136c3428153098606f409b41f18eaa0dc43a841bd879a1d2c247862d037907765ce873a837b28ac3a04137826e136c342815315ba09f41428297037a053c3a283cd116e341433388bb1171053e54f83a6826f136c3428153079a260c0a783bb04b21d140f881370a9206f411d84db0d0a0f3447a84c31006097404c8add09e612cc142874b0442088c2b986f10cd624bc1bd87210a7224da0dec51715ba09fc5e74137829e096426f81dd18e604dc4f0825b0a2e05cc0de42598b5231c412c8c731539053e4c181530d0a137c26e84db09862614483814f0f01241e1e68987029f0f34483814e930f1eb43c78b9d0ee126162d48c7103ae261212cc5a918e2166c2cf851504b126162d48b9911e6333457681ac9307123c56149078e8216142528a2b0de21bcc33b89a111be241a4c0c1cb12b713ac485414f829e1d423f5c9190e191ef63af80f70e391ab6486891f0e9d107e3d6879b0e6a1dc420f871c82a72b3447a815307660a7436d415389b623d434287bd0b52054c1e0803f00261ab4048854b14e91ab626d88f50d0a1ef42d48153078200fc570415389861cfc35687eb02a61d7a3f5c6ad12da25d433c867713421a3c39c87eb055e256c5c9496d8ece1c340ce874e8f7b23d441d87bd12da167428a84b1059a2af24bacdd507362394028870c92db202c28a859b069e0d4c55e4965818e342c04341f183e21dea4adc3f306ca224439547bd876621a422c86da8f730484240477f95e608742d746858d0a256c266468580aa130c4ae895b0d0a1ee43bf8ae907fe156c37586f5109e1a4c48c876f00aa1ee42c384fd14461eaa342c95b12ba1cf4342805509861d342ad858b186e)) (q (ReplayFast.packedGroup 6 0x9e42774381856a2b6c14642fd928615f2149c40b0b0506e606080208313133c4e686eb109e1bc433585870b16208428180cf0f8e19840c4831105f90626470838100622c0a062c0c500f2123c10484cd0312284c09b85af1865062603c80c5001e1d3458488b3091e16bc1e6883d0596062470440c5818a123c15e8656818b01e40dc80b5891e02d45094079891e1d34062847d11660a4c1e1850b11e2123c03c43c3841223c2149c74d091e133423e8b09116603141e182930e7a0fbc3c2879709560cba1e1c4cd0786139e4a5873c8787123c1e1847d9c3a136c31b845d04fe12fa1e1c3c3018a123c3a688b31c121bfc381866b0cee1a4c39e873f12360a1421c8de716790a4e165800f0b0e06263f785870dfe1c0c33b8693092e10ec21c839906b60aa4178828506f611f2062c4cd091e1d342d588250af608d45c68801018a20f4273835f0482094412983ed017e2c242c8802d03121bfc38182050cd624bc349843906b61cf40078d05050a0bdc4e882930159126614e845c88e30e3c1c6803f0fa62a1a236c87717bd108e1d9891116e50d9e13e8ce885bb082461941f18eb207c44a3423b899a32920dcc23b06f206e416e8e4904760de43a384cd098e1a2a16ec4cd0f35092e1e18a1c84771d3408e8245099a1e043bb877d098e216a0dcc74d06e20fbc3bf81b90f662b043d641b9878622cc62a8e490bd901e61618659037201e416f823a848b20ec1228e490b5d091641d86890b5e080c0078244823b11b439f8b090e9a13cc5fe85430b92047416e820710ea015458488b3049601544598367093219c21b3c6290e310b765fe8543023a01542e4846d161222cc36684a5149e0b7471f863885bb2ff42a1811d09e621d402a85c9161222cc125c24b0d3611c43ad411d8b92150c211811d049715a45fe8b0906ce13cc2618d83098e358c3ad8abf049616a416e8550823b172421185690a862ff4584836709e61a5c02a8761099a1844274811c8d371e7447987548847172464c842300aa1a5e2e488b30e8211c43a3469186e60fcc641467180aa03dc2fe8797162a25da31cc7f112d618a626384710e25187e015802705ce1f0a211c5c904c215a42a18bfd161222cc3da8d830b5e145c23884228b9313cc1b38bfd08da1d2c2e48d888c3b274c30b87d88c230ef4676460f8eca1e3c3ba89cb0f0d150e236873f09e60d9c5fe846d1b1217242a1874a8beb19e433b89a10d1e224448c873503a20f322a1cd8900aa22cc2a1876d0ece131c238454389e62ff46c4805506ce150c3a083f312321a3c33b8a328a87150c279836717fa11b46c485c900aa2c2425285f50c030dcc3a045f58f161d943c785eb0ea60d9426389770de61bd44d08693112226dc39481d10e2117264e987d901ce0b7c1734557898e28a21a9c35313a5150e58489010e991396498875a893b215c335868d0de215b4406446d86ce13cc51f8bfc88b316ac104411d877a047444c8e0b1781071e0e384d7121510c61d98d9f00e10b964fb82e486cf2ff41b384f31b12169412183671b1213cc2d286a313a60b9c0158353177d0d9e1b384f3086223cc6c4443197fa120c6b1848b086211643d987a10eda1cc43cb875b13021b2a22ccbfd0906358c245843108da1cd439584590e4911b6236874b09330fcc3a0446d8e72072c3a5873b12b625da22cca2b07e6253a218c48917f90d9e02a8d88868f0d3c26042f38906117214bc56109ee1aea122c2a3091e0ef417b82f3068e11620fdc5630a0626aa091c2af1529042e161810a822b007c27286708217121465640f191520ee41618b21090a01741d3835719cd002608a874101e21d2c39080050e92002c3a2800f0e121ce41d4800909e607ec39e85430dba1b5436f86e1134222ec349896f0e7e2ff4085812307621d0c24c82f50552211a121c59b0b3a096c54f41fb8e9207ec39c40098e121ce400481ff8e7a07ee1f78926801304a466986dd0daa1b7c370800913421aa431286930e7e042c239846d03d1048e4ae84bb0c6e2c7470e82a3093904560058745000a1d243908055117a1f6a078c00500161c24078874100aa1d342ad850a81e31ce408a874880171c24002800b01e21ce43a4874b022b0fcc49340f1801600143a4870901e21cfc0288aa50c021b7c69c40f18ad2002c00287490e121ce41d48721039603c407b81ff1a72091412186dd0dbe1b844d086150d26172c33f810b022a03cc1178a991892224208ac2c31776060c0c08121123e2fa4279874716421a6c3a1410b8e121ce407b88df0b1a31241fa81fa81e300143a4800b0e9a1ce446886ff111234e2005c0050e921c8439c874100aa22f40ff8708800b082400581150e7e00143a084cd076601c61648430800b1ce4104800b0e420ea408a873f000a1d34085870901e21cec233850311a20d9409186fe800b1c2439c80f10e76001402a874101ee072c14b83b30e7a0fbc2c6868f0d2e17d430985cb00e2248c0f18b56852f01543a08c530aaa1d0c2d2874b099e0fcc2e441158e721c24078873b022a01543a08373028b03dc1b28920822b1c2439c85770e9903c624486cd0aae154c39e83b70e7e15dc3a68c770b4a1d2a005c2090e121ce408a873d00161d0448180f1028a1cec478871b0e7d051638487390e421d1408a873d001605143a040f1822a) (ReplayFast.packedGroup 6 0x1d02299c06101d1125624a85330ad2260c72945338912203c24ac379099a38fc29984950e82171c101893b0e121cfc20fc41f0e85171e3a08e3f0e9a0ffc2aec7090aba1ce2299cded0ad21d3429985af107a05d2299cded092a15a41bc823b0a660edc2bbc7090e7e30c433a8e128ae70afc37443fb8e121cec39e874307de19a43fd4107817a041a10ec21d0b5e2be2051c6fd0cf61bfc33583fb06fa028c1ea45338bda260a220c4410b86178436486a50d7e1ad40bcca1f02f114be2878a2683430b0c5b98cf10f9a164c0d0800e889721ac434820309350e2e22586d307161f8a225c0550896304400f83251b7a12e46be8515153e00b402e882685c710342d142938906143c171843684671ab44868724830f08cc668852f046a14cc14987990ede1eac27e8587112e1c041f689a1030d0a4e29782350a7a1b744d082928a67102c37d8a2c85272c2c4d987410526130c299455986ca1daa299c73b16162432297c2330e99061e0c3890c8a432adc11983b5041614844f6840b0af205c43628281061209ac1d34521956e082c1198cd11a3d0b161628a0285c300fc10082e089eb133c64144a78f1e1e1c12f86cb1069016e02d85f30bcd05e62b284f51512129c297817916ed147e33182e685cb0b942bf44618a061f1a22dc3250971112e1d98c110db6107221bc135134910a62ce855909711036015802705cd102610a8c0119910f6e101881a875f193c2f3438b8852112a1c3c7450e8e2ff46db8ddc86030474034429f8d86243213cc17113d909ae5d3843482d318ac2d2816918de1a8a129c0f501de116a0a9c493169e054c1af861c8463007c305420b8aea37643e941b986ca171c486419b805604d446d418b8e221d4c31e8764830b18243c941758e721c2c39f416985ce1adc01641618eae15dc2fe874d00aa1e4a0aac29d072104e61518333065605542304125831e0582071c2a315b9037e15188130249035e360868f115e141c4854085807e031a040c29f169901f606f807d00ca05a203ec0df00fa020404e805501ae021437e86ed086e349c1f680a70e95021602a808481af037c04e80270272015406b80e30e9a349c03e80810782175c0ba860507da383c053417581be0f6c13f8393104605d209cc09d01be01f404083e707da1d2c02a8d27014e1bac42780551bc1038e28f8b8b16e5035e06b80df81be0c343028cc102e21b140ca8ba681af015403e874903f22174042c74d1a4e34fc45e8bc880fb020404e805504a6038c04283e7120a2e2c1f6840b081208c4452818500fa03f406b8521075e04e413985ad00aa0ef42a484ad031504e607581ed0272080c1de854f031732b435d825e8273349c09c8b15014d04e649287b680fb094c04e808507ce10244528905030a015420583eb04fe08c4074869f04e201f40c5852080fb01f403b8390810b038c129809d01b604e43028d0706020e4c1c68175199a229400d818500820214138413980aa038c06d8253013a009c040840b198210342048231114a061434f8271031604e409a82030b59062e2a685ac8273036c1388055084a009c09c85ad17ba214209cc055031608142a1825f027235a20c5c0550b59038e129809d061a18146548cc102e22292053c6e90ad90206040868508d9020614e80a70102027407181751209038e13c857301c505d60138cc102ea18141c98ba7060206e2053c09d004e029c66089050c0a0a741c98301061a00840ba80c1174d029e14e809d014e09e424880e3833611940ca818a814f015404e80e713e60f9c13c8483091e35545758d58810302740738905053a09e405380e7013a2414105829d04f215cc1c8825307ce038c06c8533010209ac1c280810795082e04e825301ce0f9c4828387071609e405384850e3a15cc009820b011d1c7604e83e7081a010238dcaa10e9115de2bb87568b8b1a3c2e2418d8e9a268c37f867705961cfc1cd80490e061a4c0c68dcf0e360fbc2fc471b8f2a23943b3418d8e9a063438b46f98df21d92300c6010e7d185e30b87888e2f07ac3a047138f121e5438b80510eb91c2e2bb87088247048c37f46f98e9e15dc3864123925e19dc091898d0e291aee09c8d2a8d73154c2aa83b70935037606e83aa8b8b20844f887a687f30dc41f788e284af156c12b418987f20dc42ad84cf10b215b4375884f0c7e243c0c483d48a3b123416183b90b890876244821d0a391a86263870e8b3716742cd8d5b153d1876230811913d917d61f78774894b2f0c4e64353942a047c25d42078c3a122c287820710ea1a5c2c281d1094a0d4c02a847905521ae414082bf098617d435087408beb1e3c3af877106ca17d41cc46a18916015428786970c3a07441a983cd08f20a0415f84c30e7e161425282a90abe15b4378867707311a6e1cc86750cee1bb434789190ece1b2c3b4461d8916143c1a9874b00aa1d0443a87390e12122c34b83f30bfa1cfa1a9c47906a6187234bc50f147d1a2e54f8cfe82a70ec40a946718b4a1eba32cc2950719195e3768a2a875b0b2424083a7075a0eaa0cfc19f039911b6186846c8c73330425546298882133c642461788821e1a308c2df0c2d17b61018a408b930f4459e8311155a0cfc1478adb0569150e14a8041072114ce164886489df0de426644ab8c0a0b9c1f1447d8a7a212429943c388ba))) (q (q (ReplayFast.packedGroup 6 0x1d341e0817488b309543a68cd10e9622ac20f87410612086426084bf09e6130c42d443787661aaa215c7e31799107e20f88ab1ca20c2c66083eb10321a0220fc07d00aa2f344408c1d19810fee1ac802c87ef1d342b183f30bad08fe52f823f04410f6e3c387750bea1de43b24097812e2f8a1e9ccc90fd2204425c43a3871a31641c940e781ce1c021cfc9ed0cb10dd621c87a5063e239a1a2c4ff1921096e12d87c886830ec458b433f86360a320a8c7af0aea054213cc58302a309e425d414d8592120451f815102990c666038a9e862b2a64557843c8627169c603889b11950c4612088ab14e2189a17ac2550a5a25fa169c2350b4e09544bf859d05a606b2171c2b308e50b5e0bf81cc855f169c4214293877e1962147c3571aaa10d202cc8bb055e29541cf84ff00b1096e1ba85c284b300741528c2c8477173c0f2414787a6159a071c4850546038c23182bd0476051c3cf423b85461214453834d09520d1419640e3890a038a0fac889019e17120eec4fb0f8d070e2d3895483231b3422c8516830b0a7440a413f8ab61a3c37889f1087215b42b883191985043e39580550e6d04061008a72819f1b7c34986d5109e0fda04bc83914b1022e1a984b90f8a059a007c0eb0115001600787450202025c06780550e820dc41ff8379000a0eec5b7803b0e721c841d481850252072c39d8d81026e0644232810f0c6e04fc25d861309e61b045e94191850a09fc1bd84b90cda13cc4d08bd2800b025c0c88101012e003c06780550e820dc41ff83791b0204dc12c858d000a1a3c248866b051d040600780cf00aa1d046b887430abe0dc41ff84f4812f003c06780550e82157c1b88569012e04043a286290e8504062538617171d025e39f8097001e033c02a87410e8a040439c84df0e7638fc0c2c721016a072c1c3410187fe39240ee4097801e033c38487450e7e31dc70980510e7219f4317809707b61c840fa8966812f033c02a87410abe0dc4384873f1c2619d40078d710b8500f60c28786801f00f404b8005019e16a411d81010386033c29786e9012e0de400780550e82157c1b883ff16f21bc437a866b0cee1a4c1bd8439050a0d6c65b82a907321cfa11dc1c3001e00f41bc86ee8387040401e800f019e01543a0855f09121cfc20f83ff0e1a314438a4101801e033c241803d00aa1d042af8576812f00f400780cf00aa1d042af848b0aee033c103803d00aa1d042af83ff012e1ce405386f50d26391a04bc875019d003e01e80cf00aa1d042af8371001e081c04b86e9020221d41ff8569093a0dec494874282032be41db82c3074e164c2154097801e033c103848b00aa1d041b883ff0ad22a2c1648283050a0dec33586f11be9003e067800f011f16a444e400f819e00f4007808f00aa1d040e1811d0202120c04b41c3819e00f4007808f08ce01543a0858504b6120c25088ad06f2157c1b883ff047617b437886f30dea1bdc33589a10d26172c1bd83111af2075c28681c301ee1ffa12dc697019d025e04b80cf04b6143c14983a308f1096e067803d001e023c08e80550e82096c39d83ff0d42139438c82d70e61096e3a786a10eb504062af83ff0dd2029c37980e7934208ca04bc03d138d023e24483b705860bd201ec03d1c7e2d4401ec0cf00aa1d041ff803d090618b42f6403d819e023c01e82070a1e11ec51f82e3026900f606780e70b5201543a0855f07fe025c4ab803d0e7e30c434685f8807b119c2af837100aa0ffc37480a7062a08ec43086f5007a0cfc34985ef1232245204bc11d019e039c2d4808f00aa1d0408080970c1a096a04bc0cf05c610dc04b4101819e039c2d4851b08fe025e06780550e82157c37480970475039e04780cf07fe2e6c4a484330dd206e439d408f819e039c2ca808f091238fc080408f819e039c2ca80550e82157c1b883ff011e0c4c4ab847905520c5439f8c310cea0e6218ac3790ad21a6c3074313811e033c07385950201096e37481038e1e1cea080ccf508f5023e06780e70b2e16a402a87410abe0ffc2b484830916152c2a48013011e096c3e1802d06260404081868b13ad0c4e18482be862308cc267876917aa1cb212dc48b0906047405384eb04b5039e06780e700dd096e241831281cf033c2cc88f301ce0e0c57980cf00aa1d042af825b005a10cc1a7823b012e130c2b94097819e01543a0855f06e20ffc1bc8b7910c21bc437986eb0dea19ac4d0863f0d260df41bd823307aa2ffc0188311023a128404b43138dd208ca147cc1b06f508ee1ff875718a21d3a0c4c3fb0e7100f61b886f10dd61bd4335863f0d260df41ea893917fe00c401e40cf86f2171c1ff874d019e1bf437689cd0ad20de411d83710cf60f44189857103060f5405287030d26062422683150032192448c828e862b033c37f866b06e22472067c371031215a41bc823b07fe1254067837b050a1d342c384f3062a04dc22e84650976124431b40cf831212541b883ff019e130c4c782f2819f1d342b48379047620842c3858b06e20ffc51588610dd60d0431f83d5019e1f1c2fd837d09df00c44be44958e9a0dc42b4837904760ffc333866b0c7e1bc44e6857103060f5405283d10626162c2c38821019e0d042f2418989de1d0424a81890bdb1b2c3a141898e9a0ffc37a8693123206243b445d7823a254405345c7899a) (ReplayFast.packedGroup 6 0x2fe43e983330986022c279874b07da10744a98140806f00fc01b8393071a02dc62c4037898600fc10b80750116084414c8295053a047c03b87d30042063c052838f008200dc06185ff17ba035405f809e818700fc04980750e9616bc02a87410abe28ac375863f07e618041ea40378082022c27982110aa22ae45d1849b0a22144c016807d006d029601f821700ea022c2798211078228240528277006e01f405fc1ad141d00de3a58741013e0384515859f0dd61d344278036814b00442a6854904e2041a03bc08b0962130c01f821f00ea13cc108801b16fa059c04c874107821f8c3a684f10ac633442c387011342243437c403f8116084401f84b30442065460787e900ee0a6414e84f080ef0e4c1c680c118b100fe108803f014a030c1c8839300ee0f0405f407780ee1eba061c299072e008205fc3bd08da1d043a5855f00ea018404584f304220fb41c2841d04621fb41818d7d05060d54166850f0e9a036c075897b0b0d0296108808b08da1d0401f84f300820f0405f874b0186157c06e817102e612dc010830f05320a0c1c687ed05520fb4052850f0e8608343a240a586aa0aa427980a50bfe11d429240a58e9a0dcc3a5855f006e1bfc37e89530d2a19dc2f4867b03061d0c1d083d5088a015c05287dc81bb088425f882b04fe0e32061c0750e7d02fe3d7847100ef15e450b89ec807f0844045807500ee0304061803f017a08845ef858300c205cc25b80bf050a0a5414e80dc81f722140f487e50ea503763a5874101b60fcc06e40db8e961d042af84f30e9a10bc074802d0a22161c389825f0246146205fc211011601d414186db06aa0ef4166802d0a1e118a03bc211011601dc13f84b717f20e4a03bc01b0422022c03a84bf1afa085403b83bd0782004405f82bf0fc614541668abd050628541c280c701b603ec09b859e817f01d4108808b00ee0f0403084bf08561d0410a8d7d09e61d3421780bf0b06031c1c9874b01d60a740a780fb006e0d64381414f8e9a158c1e084f3005a144412f805180a21d7205fc385017e0a0c074881e80ef084404584bf08561d046be801b00ea13cc36d838f02aa0a1414a83ed13da02fc3a5855f00ee03743a6842f01d200b42888587172e146206ec74b0e8213cc06e40778e961d0403a808b09e6012403b80dd857e17b4378869d0bda1bcc37a89a10d26308c5b284cf18fe156203bc4f30e9a1d2c2af875d0e7d01d6045807500ee0ecc36d827f04fa108c6be83ab074e23040a7805d06ae10d203bc07500ee008421b80dd01160a641818283058a35f46548041059200b402e882710e60a3a06ec3031b3901de03a83b300ee0e5c1c6407784220ecc03a8077046e05c400f87df083901de0b882210d8a1f7c14080dc80eb0ecc045821103b212cc2588b7f0442059c01087d311ea063c03a807705060e441648b270716394a03bc3b304fa0e9c1ee823080eb0ecc1c689e304fa2c9c1d583a700ee01d44398db30aa9059e00d8bf90fad022e20f817101160ecc0b381d900421b6c13e8423007e2d2c4f686d283b30ccc198416789721efc18186db0041022e20f821f042210ac0b981710712022c25c87bf0fda0c0c1848353004200b436d83bd078201840b3842f01d202fc05e839282cf00442ce81378a9a15240ec810782ce0022045c41f043e08442158173026e00b4045827d020e1f640a887d3085e0e4c16380bd0a65041e045827d083e05cc09b802d0712087c108842b02e2116c1c9838d077a0f0416680610082041c074801d085e1674103846509e1116e045827d083e05cc09b802d043e084421581710666116c01083bd078202fc166806101d210bc2ce82071b7a11962a488d88117107c25a828301161b4a231c42f01d10d66349888e8117107c25a8abd02e20a0c14c8021052a0a140b98137005a130c1c4821f042210ac3a087d90f5e05443a6842f0ac60b1c030801101d202f41c7854d0a92022c656874313461bfc34e867708a231fc29c8dd4858f0f042384137883e12d41c4821108561d0409b87d909c210bc3a682c705060d6414a836c858f158c15482c713461bfc33b8a590e7d04de20f84b504221b4c54882830b460b1c09b8e528713107c10f8211085605cc66888f3085e118c1e0806108ca0e24020801d017a03a4016830909720a0c16381370d9d1196108841f02e210ac23183c100c223cc217821f02e611941c9847b09720c0c18480211bde00b223dc21108ca0e4c20f81710856118c1e0806111e610bc668821f02e612d41998283004202fc074802d058e04dc6de446599a21b4a231ccd10da6116e1c686e30666116a028c0510e1111661b9853b073510ae0b9817100fa3304016821f0cc5107e71b842b083e0844260827f071a0f04276442b84222fe419284bb0fa6107220fc42b083e0c9619983250979107e108842b17f2107a215c84b0725107e65a86d3083a0e4a108c21b0421097639c873b17aa1c82108c41f08b2086410889f308561304140830916e6202c21a42118432084422c841f0e82090412e87af0ce21d342b1858b0dfa19ec232846307da15d425f82f90c020f42231c6710e9a118c516446581b22e541e0810488c702140ba425d8432116420f87410e96157c23184c1097e13cc21584c304ba1d342c386570df9118e22c841f060609fc184880b0dc6)) (q (ReplayFast.packedGroup 6 0xfdc3a0403d8022004c03e803d00a20e4c1318b270a3d014613f8157033612aa01ec3c11ba617fa01bc0370e8200f4009807d07660bfc02f8448807b00dc3a080550016019410e874b0e9a047400880130b5e08cc43588690d7e18ec3768c1107da129201bc00b023a004401b845f011e1d2c51586f313420e941194037801600dc1fb874a806f0e943a6800b023a0044459803701ce161a01bc43100250046245801303a2002c01b8a3b040621d443686cd0e9a004401e8a8b02c601440c2863880a3002c459874b023a161c37e86ed0e8201443c585eb12ed014600588b300a100f600980370916080c43688750e9a002c4598a3b0e9604742c386fd0dda07440da80a70e8201442f54037806e00f40378013091611da037c013091600f443480370e96074400580550e82068403a86e914561bd434983f30b1900f6005806f036a00f2037c0370026122c044851703a2002c4598a8b00de1d34045873e80df004c005861f00de0a7430882df05ce0bcc070823e811700443fa85851c121bfc499867701f6048467b879f10a225c4154840d024a296413684af0e81022601b866f00ea00f203bc73f12de1c2201ec01303a200dc00588b30e961d043748a2b0dea1a4c01e86f0808f1d0439c8601033a1cfa01ec6770e820fcc01e84970cee011a03ac0370916004c0e8800b053a0bcc1e1833304b100de00981d105a200dc031c5a502ea1d32023c37312de17a42218718806f002c0328741023a004c16881d112aa145c01b83730e721cec0a28708806f1e2c3c387650316131414f40138e7a00143a58075110e117c2d280130706133439c873f0e820fbc1b8896b0e11004e03a873d000a1d2c2d2806f08be187c443800b099a1d044598135006e0b9411c8b87008e2bcc009873b00c600d403b8089010e153c39f808b055232b2045c3ef0fee2cf414486770d1e308a03bc0490fe6039466e8da108b21cfa031c37107de22c41be4047970e082403180470aa6155424483c680eb1cf4002874b099a002c03a8077149a16ac11a88ab05ca120c0cd40778e7201d43a6800b023a22cc12385890e022684390825d018a24aa03ac74d0e7a00143a58a3b0e721cf4002874b1476133400588b3023a091c2c4874107de01d201bc43305b9009e3b189ad001604743be84cd0e8222cc0bd85870e961c0441289a11b49002e005874b000a00dc39e400b806e002c0458027104a024c04b8583025e02645d58076813313343a081eb0e99025e0138408812700dc26687410016022c3a68563004e209417e857f025e088c049858709e60f4a049c7050b961ce412383a904ca072c390408b8b4a225203bc13505920eb42a48cac801700dc26684e7006e133401388250e82002c097858305fa33242d2874d0ac601d42c384f3060612e203ac4cd0e821c0c349855d123238fc39d400b80ea00dc26682cb004e20943a084a10e7a1ce439f874500161c8403b85a50e9a22f42b188ff10661bf438180a300ae19ec349814a80ef209439c857f15e60f4c39d84f30d3101d601b84cd0596009c412874108ce1cf439c873f0e2e137c3a6873b0b4a02d417e857f11861d0c6b8802b09e62524109832480571c840e58df105d207bc352844f19dd009e3e9802705fa02ec26d87e9005612cc11081bb13fa01d403b802906ae0d5445a4077896612c401b84cd0a4a09ac04c4075806e13343a0802b0fa6009c17e80bb0fd212cc11089fd0e9a158c12084f3025e136c26180750b22144438088ab148901d626682cb0e821d342b184f31ae227ea015c02705fa00dc09784cd005601d403b803f0b3a274c10c8347101501de2bd821911560c24260407580561fa401b802705fa04bc3e980bb0086136c2668481050213040b98219149a1f6403a402b8fd200dc01382fd025e1f4c05d8043048633940154043973e33d4110402b806e009c17e812f09b61ae401582bb0502126c260855104320eec43c82088057136c01b84cd008601dc426802a80ef10d445a4043806e136c266830909820864015c8790115009e26d80370086009c0158092808700dc26687410b4a1d342b185ab09b61fa427984b10966025c13580430132355445a82a90b0e1bfc49780771145026616487cf11f20a0a021c037099a16942d58097096612c427987410e9a158c2ba87e90fa6138426d803f0b0e144c37f802d0cee026411080d9018e010c04f82a9057a29641ed409f850623e41138e3f1959025e014835706aa144445a803e804f136c01b802702e6024e2d585a5099a01d404582c90d5d022e3a687410ac6268c37f873d00ef1d042b183711ae217a203ac74d0e8200fc35782a9057a0f6c04b8a59048e19e43a8865b02b900fe16587410e9a158c0c689a30fea1bfc49986770e8a1cfc07d839b0a12201a013c037099a1d042d2874d0ac615d42d584db0fa61fa413584c105f20a040138221012602646c5802d059606641ec86830cf619dc2f486fd0b0e162c70288bf0a06093c3a887530f8e2bc402b8b02804f13343a0874d0ac6086c01f802701b2213406380430d5e063201fc7410e9a158c4498481116a06340828192806f00fc108821f006e12fc13f807517f22c9203ac03f043e00dc25f827f06060be4236809307461d0404584f307da1074338874d0ac60f5c3018586806f084401f821f006e) (ReplayFast.packedGroup 6 0x141074057800a16b202ac0050b65014600283ca808f00143a4403f800a127a01ec3f30e9500ee2e187f906ee16d432e40378b3610a2015c80302e60c240164027837a0154725874a803b0efc64f4013827a04c2008c3190625002e07a8506800b007439c800b023a004c00880270e9a001403287410e7e35645f984170dfe1c2433b896e800b009c3a58005002600440058e530e7a09146ac40278026004400585a905e9007613080110026002c4598037099a00ac01e80050e9604bc01d801d098615f42d2818d00c5007600e800b007a04740158037099a1d0401380130f1632241f7876d1c7e1fc200ec00b007a00143a5811d006e13343a080130596004401389dd089a22cc00e862b02d21694120833705ca3324187882918f217a42e185e10d661b043528c47103a07243f08a1f021a186432885bd004a177c1598057012a03bc069403d806e13343a080130596009c2268011001622cc3be877b0eea04740fb803d088100ae01b873d006e13343a080130596002c008802713ba04741f7802b0e8900f601b84cd0e82009c3e8873c806f004c39f8027089a002c01b84ad007a1d0400889dd116600fc348874a807f009c226800b006e12b43a08373007a047401d83790022277413088b30faa00fc0238e3f08821db2023c01300c61684386403f801600444ee811d0faa1134256874106f2004c033896f00c619d433c85a111161ac44d086a90eda05e463f403d804e11340058d63006e12b43a0811d007600444ee8013116613143c58809007a1db43a685a50b4100de005811d0076004401389dd089a004c459803f1ac601943a0873f06e6219c01b403f8016047401d83790016004401389dd002622cc17487290e621f54023874b128a00fc08740478016004401389dd0076004c17487290faa1cc41bc88b300ca1d0401fc373088100ee0088744804f00443a2803b004e1d3402a874104c2004c008800b023a00fc3a58051008e1e2c26386570d4a1afc05689eb00d21d92023c261004e1d3402a8741007600fc3a580510026017c62b8261008d01a624883bd166a1a2415181390dc5017e013874d00aa1d04130803b007e1d2c02883f30bfa265402f81cb004e1d3401d803f0e960044005838680bf1c94125870680a3004c005811d002234a43d087870dd21b9c32b87d502c21a943b487151aea0ef462a872c807f16944aa87428077009c3a680110e8a1cf43a180050e96004c02a800b002218ac1208169066e169408e82cb0e8209844598267075200ec034848f1192089201dc013001622cc3948731088e170c19d402784c20044009800b0b0a009c3a58065007600fa01ec00b00ca161413080130022130c6ef8d590e2e2cd4247861c804f091c00280110026002c013803b8e86098401d86ff1266091c130801300221d146a3817518ae1c8201dc011001609a2013c4cd0eee1dd46a48ab2802700ec39c803d0026002c08e802700221d143908ddf05d100f600987428077002c08e8013116600ec1d983b7099a00f43a58d63079a00144d68cae807b133400582350b560b9201dc0270026002c01d80651b3e08d42d5857b05ca27cc01e403b8e96001439e8011002600ec729403d80be0d9c1d5403b802600442d48b99177a112c216805f05720eaa013c02705a21d2c009800b095a1d0408e86e906f2004451586f10de61a7449789a10d6a1d1c3a1874518fe27ac0bc40278e7a002c3a380110e8a00143a5812f171a13343a08013003a16142d28523174a062200ec4cd0e820dc4560874c8027004c01d801d002613343a08011001622cc08e802706e200143a588050af61d3412085910dfa1d140938746804f007400984cd0e82004400588b30efa1dec3938d750d4a1bb42ab874b0b56201441e8026803b00f400e8008807b004c01dc06d00a1007601d801d00de1d2c14d80748077004c1dd803b00f2014200ec013007a00740288075877600ec00984cd0022002c4598d9f00ea01e40f88011001604742668741116601a43a24079919201e2034c07d06e201a203ec07d17aa2ecc3b6407d8d8224bc6ba874680eb002c08e803b099a1d0400888b30e461cc43978917088e17342e186bd0dfa23443a685a51192230c261882e807b00f403a40698ef63524393875100d21d8a03ac01300a301443a5406f877600ec00280130e4e1d8c0378b6f004f009c3a6406f802200143bd800b1a920c043a84051800a1cf201ec3bb0076004c1af84cd0fda045411b84190b05004e1d9829d10aa1b6c19a8c5700a200f44aa835f104a1694009874c80a3007c0ec87ec807b315c008800b083a01543a684d9040a004e008800b1166142a008c011098600f4009829d05e500f6008800b1bbd00de26287308023004400987a30026002c08e8037007a01943a0806f0b4a145c39f873b00a20dcc36081b90cee0fb41cc85810afa2bdc15482371c1a0a0a037c00b007a0474008801311661d342c38701134201440c884890bfe376a028c90d0e7500f6009803d077a014402a88990efe006c2a14051802600f428b80370e96002c08e88b30e8201442d4874d0bae161c2f58a8d0dce1bfc1b98b5e80a31d043a5800b023a004432b86bf1bb500f63a5800b023a00f402a81030e8100f600880370e96002c274811d11661d342eb858707da1c044d08233007a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7432d89a10e8a0ce400b803d06ca13fc01c80490346002c3d280728073000c3a1804700221ce4015853f0daa22ec19c8745002e32fc39f86d710ae022c39e86dd0cb6268436f8693007a140427f804f05520a1c1b288af00161e94077890b09a6179200bc03b00c600e427980168073000c3a1804700221ce4015853f0daa22ec31286dd0d521d142a288a1010600e200bc73b0672000c3a1804700221ce4015853f0dc2172c36f86930dae222c6b88745002e013402d80cb01a214aa02dc50109fe128c2f18643067e31fc269852706e9013629f86d51176140436f869307f22b4c0eb8bff1626149c54c84a30b72044c6514017802e1d1428084ff008e004439c802b0a7e1b7c349804d06721cfc06f873d07f20fbc0eb893900b5018e39d8339007614dc00b80030e86011c0088739005614fc36f86930daa22ec36e86a90dae19ec026856909421d146b88585154a1cfc01c88a1034a13cc27f80df0e7a0fe41f789970516075c25185dd0bf61984277814680730ce439d8081055200ac026801700061d0c3a280110e72011c39f80390e7a0ec41cf84e300c500e629f86df0d261b7435483f903ae0acc07986530c9600e42e08427188d02061548017008e00ac29f86df0d261b744d0804d0e8a0ce41a282b109861cfc031873d07de35e2031c081076233241d3887304f100ee00b80030e86011c0088739005614fc36f86930daa189436e86a90cb6268436b804d0e8a35c419c85c306e20dcc1bb873d0e7e018c06d82a901ce03ec39d83b1074e2a7c43980f309fe0d742a28b7b02421c841cf816f048200ea079c0f3056503ee01e846b03d103ce32686530b7204ac2e040e786720dcc39f804d06e21cf400b804700221ce4015853f0dbe1a4c06480ef0fc622bc07340db86720dcc39f804d06e21cf400b80030e86011c0088739005614fc36f86930dba1aa432d89a10e8a35c445081a509e613fc06d80e78e76037e04083b119920e7c271827881b722bc14380ef01ea2fec2f18073884e242a031c339000635c4023874300221ce4015853f0dae170c1b9873f06e21cf43a286df0d261b743548049009e0aa444f81e30075013e41888d50e7618f4384403b8a7e1b5c2e1837706e21b842e586df0d261b54312888b03ca04b42da8641007620b422a84d1084e0a3407a83f5175900ee0f2812d17a200ea026c011000a000c02387430e960ce41f98096802f0ce40088739000600ac3a38565008e1d143a18d7117fa377c29f854512261b5c36e810911161ac44d08c47002e207448f811702d6181a015c0110009000e02380110e721d1419c800500061cec2a386d70dba1b5436f86ed1342196c45d8693197e1cfc01e84f317fa03ec25d802b097100f61b28531007a0ab4005403d86ca05fc5bd82d905aa0c7467e88ae80170d9421e83f10015000e01e804700221ce4026804f0e42000c002874502522114491404f80060ce40738011008e001439c800d09261c2407b85470daa1b7c45d85f70d2601cc01a804f068207fa027c73f14b2379c21e404d807a000c02380110e7200140268547001a1b7c38485f70d2603dc0398035009e018c21d83ed18c9013e0088739008e0ce41d881fe807b0ce402380110e72039c002803d0a8e1b7c349804d0926013c1dc83b10e121cf407b83ef087e0d6c15d82f0809f1b7c34986d511761cfc52c824905521cf417883bf06b623ac384404d808e004439c80050a8e1b842e586df0d261b5445d86dd0c2a0b3c226874506721c840e580db0e7e2a9441b80df077e1c2407b867f009e249c079804d062e2b7c1f98bbb045d037e39f8373008e151c36f86930daa22ec39e806307de0fe4569899717fe06a40338b130be1036e00883b9001100f619c80470022039c00280db007a14fc36e89a101be0d6c15d82ee81f7130c515895c81bf1c84008873911222dec26184f317fa12ec2cd8637163a015201ec339008e004439c80e701b61c8439f8d390dba1b5436f89a111761a4c52c82a905de0d6c190889116f610e456984c317fa00f406f873c81b7004402380050e720ce42498b3705ee0d6c1958b110e7a14fc1f782490dbe1cfc349843f01b62c12073c047050a0a8c39e837107de265a06dc2bb16d5004602380110a7900c646e8368800300c400040118672004401e874b0dae1bb451584d5004e15c4444826113e2330a008c0db04aa169c2cf859d067200442b2874710e60b4a06ec12108dd00463a186dd0d52268436b86b111160ce412a80dd0e8e377c47e8a830b860dc41b9873f00221d145fe890d02f103762d38339156e2e6c39e8d7106c1036e2d380db125a1d1a06dc3390aca070c39e8371008e0abc1f686d710ae0df41bd86d5117619ec2e681270e8a004439f89411626172206cc541008d005e00a801681ab006c35340d3879e10ba063c3e90e8103161f1874081870f9c3a040bf860e1d0205dc4110e8102de1ef8740816b0f843a0409b81361d0204ec09d0e8102b62058740814f103c3a040a5884a1d02051c30b0e81027e210874081330c343a040978ad2009c4b0409589260dfa049c3bf05c1023e242834c81170fbc3fd408188260202044c3e50e8101f61f58740800b00140fc4079800a1c6a03ac0051a3d01be0028c2e80db00143684069800a0f12032c0050b61018e00283c880bf) (ReplayFast.packedGroup 6 0xcc033813b090e12343a1873b05122aa42db836505b602bc26985da80bb01e4000874d0066019c00281ed03be11bc3a28487091a1d0c02d873a80ab1b5445d884f00021d3439e80298e7e2bc401481e10b1d0116000874d0ab61cf41ff886f0ae1005e019800f808e019c007874309860014130807900021d340228017004e1d2c729851d0e7e14f44af8d210dae1b5436f840508060784126824f11161bb445d8693062a0e6c2b781810a72114a00bc0170e8e0004533874c802f011403c80050fa6024c39e853d002e013605d8048802f00043a689b50e8a123400b404981360264063404580f200043a6800f00ce1d0c261800503da1cec0228365133614f423e8d890dae1b540df87d3156a222c42780ff00b604045f18575009214d42db80550e7901260f68005001e019c000874d0e861cec02284c31336362455a805b1a41011639d807900021d340078743098604ec0028261004e1d2c01dc365133614f423e850512be1b5c20284030dda16ec0be856e801f01e402380010e9a00ec0228b0b09b600140ed88f501fe003c26181ed00920034196808e809300e439d4045807600046c4403b80f200ec39e80450092007439d404580761cf402381db098601e400288f50126266c39d403b808e00040ed84c3000a07b401d84dd11ea136c07f874b008a0904666805704e90116000805d0e9900ee022807900921cec249803a8093011c261899a8077011c03c837903b6003c00281ed00921cfc01d851d01fa03fc0268744809300043a681e1065e1d1a022c04700021d1c024874c80770ee4006803b012200b402280c1054d01761ff841a807701741dc807e801f000402384c3000a07b40ed808101fe003c39d803909b636244cd403986ca009c3a580570a7a11f436b81bf0dda281413d400f8102076c3a684c3000a01e4049873d001e136c3a5886f15d1003e0ed8005010201e40498493001a03fc3a684c31b7e08f401c81bf00761d14160851d0e7e003c18240818e9a23d466b407381460312034c24110a5018e1f6807480b7090429e86df0d261b744d0836504c2250445780eb0156033413881bf08fa14c426984d10a0a0c5202ac09b0109013e36a884f07e607d2026c1db077201e4006800503da124c04a8b6b18d20aa401681d302ca2c6c29e4049919a29da01ec0a3097100ee27e8c150a7900e60f68079000a076c0068493054e024c176851d0e7e003c047402983b6001413080670e7a14f436f8693003e1b5445d836f09fa2c3c2828bb9005100d604d80c680532cf42f3864f0569007e1fe853d06ca2cbc36c86dd0daa268445d8bcb15e2032c557893d01f1003e39e807903b600141ad8321001e00a407e836906d60cac006801f01c200d43478ad3018d00d60ed8005001e03f403c802906d600340f6835b06420da4195801f01ca021c01a80e10e7a19ac32f83ef018d007e39e81db072a007c0248d0b01122b4c4b48aa4803f1cf40f68087007600d451a868f011219ac553400f86420d6c39e81db03da0e5401c801f069200f4034873b06da14f419586df0d262b4c0448a35001e1b6201ec01f06921cf41ad8321007201e40ed800d127e00ee39e81ed15a610e421e83ed01d6378c044401f8e7a0d6c190803900f2076c00281ed072a0da41b5802d05ce007c195800d03a600ec62082eb0a7a023436f8a350d262b4c044403b86d60da4194832d00f2124c22e4039872a342c0248af10cee1a3c569843907da031a018c00d02660a1459e82a905e200c4014834b11ad00de1b9856317e6208461d8343161e0eba017cbf301590076023801d01c60004017401d803a00ce0ed8046805f1d143a38df90e990076249801c805733142bf80a7199100661648cac8017121c52b40098176029c0104003814a027c01640018006119c0088739008e0ce4002800b0e7600043a18019091a14fc39086d70dba1b5436f89a10c2a22ec34980090e7e0dcc52c82a900561d1c5f48121038a2e840888a5906e600bc3d2889116f6109c5878914805f2964552835d06c60ad432685b90bb200bc01980f507ea02a4059402b8aca056a004c00300161cec00c8011008e001429f86d50c4a123416180091152012402e81e919ba1ee200cc0010022011c002833900561cfc1b985410dae00643a388fd0f6100ae000800300161cec0088005067207f4161874711fa159406c86d70b860dc439e8cf10a3611e200cc003001614bc39d40018672000c023801100161cec24280e30e7a00142a083ef0dbe1a4c1b886d710ae0dec18d867b07f2113429787470aca0e7400083d4802f147400682490e7d002e0058747008e0044002873906720d942a386dd0dbe22244d0865b0d260fc43e088af0f4a0fbc07780f70056131426580170bb2006427c85d10c922f5400382908057035c27c890c802f132c26480f504a617640ee400b8022002c02a80470e7200142a386df0d26000c28784a108ce0ce43e088af07da0fbc07b873d0e12005c39f83b504161efc1c640178a8e1b7c34988af01de1f041f683650f4a0ce41f886e10b961b5445d86dd1342161452c82ab039e0a8428681a70a51002e02380110e7200142a386df0d261b5445d86dd1342000c2878339036626f439f8037165e29641f884c3039d000e0018743008e004439c802b0a7e1b7c34986d50c4a)) (q (ReplayFast.packedGroup 6 0x1ce446789790a7a00143a186df0d261d34282850300a6134c26885270802005447b8ae3087d014e3a686d711161b842e586df0d261b5431285050a06091c0f9823b117e2ffc29a8ca308a2079c5e88b9100b2014c2f14005800a1cf202ccbff07fa239a02bc16d008d01562b18b5c809f1ac444588fb05f60a5a015ccc5005602ec1af404992b236244d5404585861202020c02d013a030a002c001000900f620a8542800b00143a640398b0e13cc13c4005800a011a01ac1a71176213c2b1837314b230e443f85e70c9e0d0c23384691a762dd412d4005806a00142a086d5109e38442b08dfb001d00d603287ae806312cc0b983fa8037006c11b839e803728b400d839e805f27dc02040298ac626aa005c98900160a944f68d44801f2f8c017823517c600bc056858506f2160c261858b0b1e2f2401485350a6e003c16780131c2a119c0718baf13ee25cc01a88ab013e00c201ac0ad0b0600d405a8295095100d606388170441004e0568032801f00a45f180ad0b0600bc1bc800f002600ce0248a2c8027162c29a8bc90b1e130c1308e1514de2b542338baf0a7a1b644a0847d0dae1b7436a86df01d602ac0df888b0cb61894349827103da14140d781e703ca005407c806b0026190c16d845306360a42014cbe3015a03142c183270986030c2c2856906f2162c2c78bc90a6a14dc04d835f145a00844b98dcb02ee119c5d78029059e270c018c78b0a7a1b5c36a86df111622ec349845107320c6c1c0402994de14f436c89410dae02ac445831f080e16fc343400f84822f8c017802904c202b42c2858b0b1e2f2429a8075046a22ac261800f013e0d3c01a854106be28b436e86d512e629bc56a878b0d52189402c88d308fa004c0f2402f815a1614032858b05fa2562014c0ad115609440148051071e2c9c061834f018d00a60568003017e0312011c351003f05c436288ab016e2292003c007008d005e04c84b8802b141423040078046001400f88ab002a1cec000874d000e1d2c013802f002e00cc033826103da14f401c804f19320096288803c8047005452e873a803f00040038025044600140f6801f00ae09ca00fc0150e760004003874b004a088c00281ed037e015c29e836504ea1b7c23e80eb0d2615ac21f4015800a01e40198017005e147439f848d001a00043a68007004e005439e8093077e01fc29e8d2103c219ca00ac03300f200bc28e873f000a1234000874d000e1d2c013806704c207b41b783ff12be1b1c09f8743123619dc0184007804a000400b800504c214f436a884f000e1d342b4801500ea18cc0568563104227bc43e85dc800f01e4000874d006614f436a88bb109e00bc39e80070a3a00a2003c73b00f200043a6800504c204ec0198067004a00bc2338569002e14f436e89a10cb61cf41b286df0d26007c00385030a0a36245d580230bba18cc00ac22b002a08b2011c07900020014130813b0066019c3a68025005e119c2b480170a7a1b744d0865b0daa213c39e83650dbe1a4c00f80071b1213cc25c80c913de00b402e8934800f05fc298822b0c6218d4319864b0baa188400381cd05b2008c15b402f80021d343a28b0b005e1d0c29e86dd0daa1aa442789f903be163a017c045000a00cc02a802f004203fc000874d1616009411181ed004e1d3402b853d00d209d2022c0450e8e0154017802100021d34585802504462c7c4d980ba805f00043a68b0b0e8a018c017874680c700043a68b0b004a088c0318b1f1366029a031c0010e9a2c2c3a280270a7a1b7436a86a9109e16240ef847305520a6c181828280ab01e40128223002e00140ea8119032e01140b88746808b00043a68b0b0e8a00be29e86dd0daa1aa44278d4b03be2702012c063008a1d0c017802500f200043a68017006604ec00280810e763624282850300a90206000800d01260efc03fc4f31b1212ec25c81710642008419182f680c701143a1802f004a01e4000874d006604ec0028d8916161414281848d0e76015603382610a7a0d9436a86df0d260154290873f0286046a02ac0270e96133c01d4045805e01e4000874d008a121c5854045804a005c24c402f8a7a1b54427802500021d3400b8005008a1d2c11a802f0b05011629e86d5109e00044e7874c804b14f439e807900021d3400b80330dba196c012804509e6362458584b900aa147423c827f055211740ac404580c601143a586d5109e00043a6873d004a1b7435486d710ae005c02a89b3010201fc05d8049029101fe0028079046a005c0f6808300fe0082040c001010101fe3a1800500f200043a68235002e00cc0f681d51abe01fc120873b0b12160c1f687fc8107160c053802103aa357c0058dd10171018e000874d136600140198017008a1d2c00080ff004a1b7c34986dd0d52015403180210103029c03a4063802e01e452b800503da01e40198017046a15fc13780eb000201fc39d836500c610fa03fc00d0a3a05943a28d7101b90096022874b0e7a01541ca805d00f200043a686d5109e208436e86a90cb62684019806702760014130887d13de179c01285d30c9e188c003807f0e8a2c2c2c4808103be0b8a03fc079090e12343a1888d0e750176000874d000a14d429b823500fe2c2c36a884f0dba1aa4000874d00ba163a040c36505ae2f4a03fc6dd0cb61b5c42b888b00f2) (ReplayFast.packedGroup 5 0x204c00581868027335c0078013008200140a981868027136c002800b0081003e3a1800f002606c467d4013801e004c0038005046a00644ac853f0dae1b54427887d104227bc2e08665009e1d1a00cc53f0dae1b54427820100ce01540148be3121e016c3b6851d006a1e2a007c00f0026001c011801900621cf200cc563000a14843c389ab0a82195427985050a061b5436f884f1176050c3498018801f001c009800f00360134010805d0a6a00fa010c7d3000a01d401280a7003e008200dc53f0dbe1a4c36a88bb109e158c0fd8029005620844f784f309fa1cf400cc563000a08d403382610a4200e40a887d301420a4c07c88af0031003e003853f0daa008c009802b001e1cf2001c0030079003e45d884f000a080411a806700ca003c290856300b600e432a87d30126006601b87648027004c67d81b1003214f436a88bb0e7a006c3848e130e7d006e009853d00be006c36f8693000a08d401980430a6a00b401fc721161621ec3a2402d800a08d4549831100e200fc016806c8087017c549853d0daa213c4d5858b09e6090401f804500b900fe09a81ab02be010a019c02f07da17e200dc01900661cf200cc065002633ec36a88bb00ee0014009801b007e00640c3401399ae004c020c73d0066008a01ec073008100ce00380318a8200ae36a884f0dae158c1f780cf0056161c2fd8014804700bc00280bb014e1f4c0108171004500be00282350065004e00980070091004e00282350026001c2a086d51176213c01785630036161c279803109fa1e241b98dd480630af4474401b876200f400d402f800a00bc00385410daa213c55b8235006202b42ba8563007100c60178005030e00c411a80070a821b7c34986d50c4a213c36b888b00ea28b4261806503f6158c1648821062227bc3e38d21135613cc672814d00de048407580bd03d20e4c142806100a2012c02d870c80c322bc3b4405196061142018c0070a821b544278051000a08d403285630b0e2f8c06984f304821b940a882790fae0e341c78a2d03b2088413f80bd06da09f403080e9006101960028235002500be03280070a821b5442786df0d26282c52d805100ea00bc1c74065800e150436f86930daa213c36e89a100ca0fb4056806912321db2034c4f700510196002823500ea130c4878ad511de003c21e84f31b960904075814c80c727d44d9405d8caa1d1202cc37114c50016000800480570dc442b802a80af22fc39c402b8cf60df42778b66800b011c39c874d00f61d34585805700ca1d340028801090e014c27989b30055014e26d84bb097218dc13f8b1c805b144c288802d0006027404c807c800b))) (q (q (ReplayFast.packedGroup 4 0x2684445803b080627bc114800d0302190c22b400f80121d343a1800b06f214fc36a884f117e0024002874b012e1c8429f86d70dda133c2b780b10e9a1b544278a7d0dba2684445840310fa27bc2f382290c8a06040e384568017002c023400d80121f1c00a833d16c9002e39e8743000a00243a583ff12bd00260138005808e00043a680070a821b5442781490016003c26d80090009002e006800b000e150436a884f121e00ac3be400d801a003c02984f31365003600d800b0026003c0028007003209840338563003e0034249851d0a82018c36a8249109e243c3c5401b800e003c26d85630a821b54427858709e612e413f89891615002e003800b0026019c007800504c2006c07180188037158c00d80288017002c2b1800f000a136c67d86d5109e161c27984bb0c6e2c74152885f04f1002e003800f001600742b1801300ce0014130801f9356006e282850314de1b643e08d21019a02ac07c401380262a4c2a086d5109e0524007800509b6006c004c02f0012029c00f80a301a9006e00780131526150436a884f0ac6161c27980528033217402a401399ae004c003800f0016150436b86d50cf6213c45d80190046158c02c86551ba9006600584870046136c00285630b0e016427984b914ca0be442f83d107da2c7a005c4db000a) (ReplayFast.packedGroup 3 0x1cec53e801506ca071c01184051692007a009c1c101d9000e003813b001a1d34130800b0a821b5c36e86d50dbe1bb44d0884f0d26005400e8a7d0bc6186c009873b06ca318401084f31b1206dc00b84c30005008e00e87c7198e1762009cb2109e6004a010c17f004214c2006c0010e9a001c585800c8007273451583ed000500260048056804300240cf401f8012191a00ec00910f9006e0048bd8803300244f84015801227ba009c0090b0d0016002874a801f00242b7400d801226aa005c001000a002400583790e961d0c3a6800f027614fc36a884f117e002404b84cf0a7e1b5c376856f01621b544278a7d0dba)) (q (ReplayFast.packedGroup 2 0x34130800b0a821b5c36e86d50dbe222437689a1109e1a4c39f8019183e095c39e80e30e7622bc00d802309ae003c0be890a8007001c001874d001a1c8429f86dd0daa1b7c4d0884f0d26007400a8709002e1cec1b281c70025005e085800a802b14fc36f86930daa213c36e89a10dae1bb4006800b01e2) (ReplayFast.packedGroup 0 0x11c00380010e9a000c29f86d5109e0022001c047000a004400380030e9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312686 : (runProg 6 (evenMask 217) (s2312686,get4 s2312686 0) p2312686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h26 h44 h47 h48 h52 h56 h58 h59 h64 h89 h93
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u27 := (R (R (R Z4048 u26 26) u90 90) u91 91)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2312686 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z1418,(R u48 Z2342 48),Z3452⟩,⟨Z567,(R u97 (R u65 Z1679 65) 97),(R (R Z2646 u113 113) u123 123),Z3735⟩,⟨(R (R Z787 u72 72) u112 112),(R u97 Z1883 97),(R u56 Z2813 56),Z3884⟩,⟨(R u6 Z1074 6),(R Z2142 u58 58),(R (R Z3207 u122 122) u125 125),Z4121⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u93 Z1478 93) u125 125),Z2419,Z3548⟩,⟨Z633,Z1731,Z2700,Z3782⟩,⟨Z898,(R u70 Z1935 70),(R Z2855 u120 120),(R (R Z4032 u26 26) u90 90)⟩,⟨(R u7 Z1122 7),(R (R Z2196 u47 47) u59 59),(R Z3261 u125 125),Z4148⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z1534,(R u57 Z2490 57),Z3632⟩,⟨(R u70 Z676 70),Z1778,(R (R Z2752 u113 113) u125 125),Z3828⟩,⟨(R Z976 u52 52),(R u7 Z1974 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R Z4054 u26 26) u90 90)⟩,⟨(R u56 Z1170 56),Z2265,Z3328,(R u56 Z1170 56)⟩⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z1587,(R Z2590 u113 113),Z3663⟩,⟨(R u71 Z727 71),Z1833,Z2787,Z3864⟩,⟨Z1000,(R u56 Z2023 56),(R u57 Z3116 57),Z4101⟩,⟨(R u27 Z1328 27),Z2317,Z3380,(R u27 Z1328 27)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z1422 u90 90) u91 91),Z2360,Z3495⟩,⟨Z575,Z1707,Z2681,Z3756⟩,⟨(R u1 Z795 1),(R u97 Z1890 97),Z2823,(R (R Z4016 u26 26) u90 90)⟩,⟨(R u70 Z1091 70),Z2158,(R (R Z3233 u59 59) u64 64),Z4126⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1502 u26 26) u29 29),Z2424,Z3575⟩,⟨(R u6 Z647 6),Z1746,Z2723,Z3789⟩,⟨(R u27 Z907 27),(R u70 Z1944 70),(R u56 Z2863 56),Z4038⟩,⟨(R u71 Z1139 71),(R (R Z2219 u105 105) u123 123),Z3297,Z4153⟩⟩,⟨⟨Z474,Z1543,(R u57 Z2503 57),Z3641⟩,⟨Z686,(R u97 Z1786 97),(R u56 Z2756 56),Z3833⟩,⟨Z981,(R u71 Z1993 71),Z3095,(R (R Z4060 u26 26) u90 90)⟩,⟨(R u56 Z1178 56),(R Z2272 u112 112),Z3337,(R u56 Z1178 56)⟩⟩,⟨⟨Z528,(R Z1612 u64 64),Z2606,Z3708⟩,⟨Z735,Z1841,(R Z2800 u120 120),Z3870⟩,⟨Z1004,(R (R (R Z2061 u72 72) u112 112) u120 120),Z3158,Z4106⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R Z2327 u105 105) u125 125),Z3386,(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u93 (R u89 Z1455 89) 93),Z2365,Z3509⟩,⟨Z579,(R (R Z1718 u2 2) u33 33),Z2688,Z3761⟩,⟨Z849,(R u6 Z1912 6),Z2844,Z4022⟩,⟨(R u70 Z1100 70),(R (R Z2167 u105 105) u122 122),(R (R Z3237 u47 47) u59 59),Z4131⟩⟩,⟨⟨(R u1 Z373 1),(R u93 Z1509 93),(R Z2430 u112 112),Z3598⟩,⟨(R u6 Z653 6),Z1763,Z2729,Z3803⟩,⟨(R Z921 u3 3),(R u70 Z1950 70),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4043⟩,⟨(R u71 Z1148 71),Z2251,(R (R Z3315 u112 112) u120 120),Z4159⟩⟩,⟨⟨(R u27 Z484 27),(R u93 Z1562 93),(R (R Z2562 u52 52) u58 58),Z3649⟩,⟨(R u7 Z703 7),Z1800,(R u56 Z2765 56),Z3840⟩,⟨Z986,(R u71 Z2000 71),(R (R Z3099 u122 122) u123 123),Z4091⟩,⟨Z1191,(R Z2297 u47 47),Z3352,Z1191⟩⟩,⟨⟨(R Z552 u44 44),Z1634,(R (R Z2618 u52 52) u59 59),Z3715⟩,⟨Z751,Z1848,(R Z2805 u120 120),Z3876⟩,⟨(R u93 Z1039 93),(R u57 Z2070 57),(R (R Z3181 u58 58) u64 64),Z4111⟩,⟨(R u27 Z1381 27),(R u48 Z2331 48),Z3420,(R u27 Z1381 27)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u93 (R u89 Z1465 89) 93),(R Z2377 u112 112),Z3524⟩,⟨(R u93 Z609 93),(R u97 Z1724 97),(R Z2695 u120 120),Z3775⟩,⟨Z884,(R u6 Z1921 6),Z2849,Z4027⟩,⟨Z1110,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3257,Z4137⟩⟩,⟨⟨Z428,(R u93 Z1517 93),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3616⟩,⟨(R u70 Z667 70),(R u97 Z1773 97),(R (R Z2747 u113 113) u125 125),Z3823⟩,⟨(R (R (R Z950 u67 67) u81 81) u91 91),(R u7 Z1962 7),(R u57 Z2926 57),(R (R Z4050 u26 26) u90 90)⟩,⟨(R u71 Z1155 71),Z2258,Z3319,Z4166⟩⟩,⟨⟨(R u27 Z493 27),Z1570,Z2579,Z3654⟩,⟨(R u71 Z720 71),(R (R Z1824 u44 44) u52 52),Z2778,Z3860⟩,⟨Z993,Z2005,(R Z3103 u123 123),Z4096⟩,⟨(R (R Z1213 u72 72) u120 120),(R Z2302 u47 47),Z3373,(R (R Z1213 u72 72) u120 120)⟩⟩,⟨⟨Z561,Z1638,(R (R Z2641 u113 113) u123 123),Z3721⟩,⟨(R Z760 u8 8),Z1852,(R u56 Z2809 56),Z3880⟩,⟨(R u6 Z1060 6),Z2117,Z3200,Z4116⟩,⟨(R u27 Z1385 27),Z2335,Z3439,(R u27 Z1385 27)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z1419,(R u48 Z2343 48),Z3463⟩,⟨Z568,(R (R (R u97 Z1687 97) u105 105) u113 113),Z2675,Z3737⟩,⟨(R (R Z789 u72 72) u112 112),(R u97 Z1884 97),(R u56 Z2814 56),Z3885⟩,⟨(R u6 Z1077 6),(R (R Z2143 u44 44) u58 58),(R (R Z3209 u122 122) u125 125),Z4122⟩⟩,⟨⟨(R u7 Z297 7),Z1481,Z2420,Z3550⟩,⟨(R u6 Z638 6),Z1733,Z2712,Z3784⟩,⟨(R u27 Z900 27),(R u70 Z1938 70),(R Z2856 u120 120),Z4035⟩,⟨(R u7 Z1127 7),Z2201,(R (R Z3263 u123 123) u125 125),Z4150⟩⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),(R u27 Z1539 27),(R u57 Z2493 57),Z3633⟩,⟨(R u70 Z677 70),Z1780,Z2753,Z3829⟩,⟨(R Z977 u52 52),(R u7 Z1977 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R Z4056 u26 26) u90 90)⟩,⟨(R u56 Z1172 56),Z2269,Z3331,(R u56 Z1172 56)⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z1595,(R (R Z2591 u113 113) u122 122),Z3666⟩,⟨(R u71 Z729 71),Z1835,Z2788,Z3866⟩,⟨Z1001,(R u56 (R u48 Z2025 48) 56),(R u57 Z3117 57),Z4102⟩,⟨(R u27 Z1339 27),(R (R Z2323 u105 105) u125 125),Z3382,(R u27 Z1339 27)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z1423 u90 90) u91 91),Z2361,Z3496⟩,⟨Z576,Z1710,Z2682,Z3758⟩,⟨(R u1 Z798 1),Z1892,Z2824,Z4019⟩,⟨(R u70 Z1093 70),Z2161,(R (R (R Z3234 u47 47) u59 59) u64 64),Z4127⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1503 u26 26) u29 29),Z2425,Z3577⟩,⟨(R u6 Z648 6),Z1751,Z2724,Z3791⟩,⟨Z911,(R u70 Z1946 70),(R u56 Z2869 56),Z4039⟩,⟨(R u71 Z1142 71),(R (R Z2220 u105 105) u123 123),Z3303,Z4155⟩⟩,⟨⟨(R u27 Z477 27),Z1544,(R u57 Z2506 57),Z3642⟩,⟨(R u7 Z691 7),Z1789,(R u56 Z2757 56),Z3835⟩,⟨Z983,(R u71 Z1994 71),Z3096,(R (R Z4061 u26 26) u90 90)⟩,⟨(R u56 Z1181 56),(R Z2274 u112 112),Z3339,(R u56 Z1181 56)⟩⟩,⟨⟨Z532,(R Z1613 u64 64),Z2613,Z3710⟩,⟨Z739,Z1842,(R Z2801 u120 120),Z3873⟩,⟨(R (R Z1025 u5 5) u29 29),(R (R (R Z2062 u72 72) u112 112) u120 120),Z3178,Z4107⟩,⟨(R (R u27 Z1347 27) u59 59),(R (R Z2328 u105 105) u125 125),Z3388,(R (R u27 Z1347 27) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u93 Z1456 93),Z2372,Z3510⟩,⟨Z580,(R u97 Z1720 97),Z2689,Z3762⟩,⟨Z852,(R u6 Z1915 6),Z2845,Z4023⟩,⟨(R u70 Z1102 70),(R (R Z2168 u105 105) u122 122),Z3245,Z4133⟩⟩,⟨⟨(R u1 Z379 1),(R u93 Z1510 93),(R Z2431 u112 112),Z3602⟩,⟨Z656,(R (R Z1768 u3 3) u33 33),Z2730,Z3805⟩,⟨Z931,(R u70 Z1951 70),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4045⟩,⟨(R u71 Z1150 71),Z2252,(R (R Z3316 u112 112) u120 120),Z4160⟩⟩,⟨⟨(R u27 Z486 27),(R u93 Z1563 93),(R (R Z2563 u52 52) u58 58),Z3651⟩,⟨(R Z709 u47 47),Z1812,(R u56 Z2766 56),Z3854⟩,⟨Z987,(R u71 Z2002 71),(R (R Z3100 u122 122) u123 123),Z4092⟩,⟨Z1194,(R Z2298 u47 47),Z3353,Z1194⟩⟩,⟨⟨(R Z553 u44 44),Z1635,(R (R Z2619 u52 52) u59 59),Z3716⟩,⟨(R u48 Z752 48),Z1849,Z2806,Z3877⟩,⟨(R u93 Z1045 93),(R u57 Z2076 57),(R (R Z3184 u58 58) u64 64),Z4112⟩,⟨(R u27 Z1382 27),(R u48 Z2332 48),Z3425,(R u27 Z1382 27)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u93 (R u89 Z1466 89) 93),(R Z2378 u112 112),Z3545⟩,⟨(R u93 Z616 93),(R u97 Z1725 97),(R Z2696 u120 120),Z3776⟩,⟨(R (R (R Z892 u66 66) u81 81) u90 90),(R u6 Z1923 6),Z2850,Z4029⟩,⟨(R u7 Z1113 7),(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R Z3258 u123 123) u125 125),Z4138⟩⟩,⟨⟨Z434,Z1522,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3618⟩,⟨(R u70 Z668 70),(R u97 Z1774 97),(R (R Z2748 u113 113) u125 125),Z3825⟩,⟨Z951,(R u7 Z1965 7),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),(R (R Z4051 u26 26) u90 90)⟩,⟨(R u71 Z1156 71),Z2259,Z3320,Z4167⟩⟩,⟨⟨(R Z496 u3 3),(R u93 Z1575 93),Z2583,Z3656⟩,⟨(R u71 Z721 71),(R (R Z1825 u44 44) u52 52),Z2784,Z3861⟩,⟨Z996,Z2011,(R u57 Z3106 57),Z4097⟩,⟨(R (R Z1214 u72 72) u120 120),Z2304,Z3375,(R (R Z1214 u72 72) u120 120)⟩⟩,⟨⟨Z562,Z1639,(R (R Z2642 u113 113) u123 123),Z3722⟩,⟨Z768,(R (R Z1874 u5 5) u33 33),(R u56 Z2810 56),Z3881⟩,⟨(R u6 Z1069 6),(R (R Z2138 u44 44) u58 58),Z3204,Z4117⟩,⟨Z1392,Z2336,Z3443,Z1392⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z1420,(R u48 Z2345 48),Z3472⟩,⟨Z569,Z1693,Z2676,Z3739⟩,⟨(R (R Z790 u72 72) u112 112),Z1886,(R u56 Z2815 56),Z3886⟩,⟨(R u70 Z1086 70),Z2154,Z3211,Z4123⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1496,Z2421,Z3572⟩,⟨(R u6 Z641 6),Z1736,Z2721,Z3786⟩,⟨Z902,(R u70 Z1940 70),(R Z2857 u120 120),Z4036⟩,⟨(R u7 Z1129 7),Z2214,Z3291,Z4151⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),(R u27 Z1540 27),(R u57 Z2497 57),Z3635⟩,⟨(R u70 Z679 70),(R u97 Z1783 97),(R u56 Z2754 56),Z3830⟩,⟨Z978,(R u71 Z1988 71),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R (R Z4057 u26 26) u90 90)⟩,⟨Z1174,(R Z2270 u112 112),Z3333,Z1174⟩⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),(R Z1609 u64 64),(R (R Z2592 u113 113) u122 122),Z3670⟩,⟨(R u71 Z730 71),Z1837,Z2796,Z3867⟩,⟨Z1002,(R u56 (R u48 Z2028 48) 56),(R u57 Z3122 57),Z4103⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),(R Z2324 u105 105),Z3384,(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1424 u90 90) u91 91),Z2362,Z3501⟩,⟨Z577,(R (R Z1715 u2 2) u33 33),Z2683,Z3759⟩,⟨(R u1 Z804 1),(R u97 Z1895 97),Z2832,Z4020⟩,⟨(R u70 Z1095 70),(R (R Z2164 u105 105) u122 122),(R (R Z3235 u47 47) u64 64),Z4129⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1504 u26 26) u29 29),Z2427,Z3578⟩,⟨(R u6 Z650 6),Z1752,Z2725,Z3792⟩,⟨(R u27 Z913 27),(R u70 Z1947 70),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4041⟩,⟨(R u71 Z1144 71),(R Z2221 u123 123),(R (R Z3311 u112 112) u120 120),Z4156⟩⟩,⟨⟨Z478,(R u27 Z1552 27),Z2541,Z3644⟩,⟨(R u7 Z694 7),(R Z1797 u67 67),Z2758,Z3837⟩,⟨Z984,(R u71 Z1997 71),Z3097,(R (R Z4062 u26 26) u90 90)⟩,⟨(R Z1184 u8 8),(R Z2275 u112 112),Z3341,(R Z1184 u8 8)⟩⟩,⟨⟨(R Z550 u44 44),Z1622,(R (R Z2615 u52 52) u59 59),Z3712⟩,⟨(R u48 Z746 48),Z1846,(R Z2802 u120 120),Z3874⟩,⟨(R u93 Z1032 93),(R (R (R Z2063 u72 72) u112 112) u120 120),(R (R Z3179 u58 58) u64 64),Z4108⟩,⟨Z1375,Z2329,Z3390,Z1375⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u93 (R u89 Z1459 89) 93),Z2374,Z3512⟩,⟨Z587,(R u97 Z1721 97),Z2693,Z3763⟩,⟨Z858,(R u6 Z1918 6),Z2846,Z4025⟩,⟨(R u70 Z1103 70),Z2170,Z3246,Z4134⟩⟩,⟨⟨Z421,(R u93 Z1511 93),(R Z2432 u112 112),Z3603⟩,⟨(R u70 Z661 70),(R (R Z1769 u3 3) u33 33),Z2736,Z3806⟩,⟨(R (R (R Z945 u67 67) u81 81) u91 91),Z1952,(R u57 Z2923 57),Z4046⟩,⟨(R u71 Z1152 71),Z2253,Z3317,Z4161⟩⟩,⟨⟨Z487,(R u93 Z1564 93),(R (R Z2565 u52 52) u58 58),Z3652⟩,⟨(R u71 Z714 71),(R (R Z1820 u44 44) u52 52),(R u56 Z2767 56),Z3858⟩,⟨Z991,(R u71 Z2003 71),(R (R Z3101 u122 122) u123 123),Z4093⟩,⟨Z1200,(R Z2299 u47 47),Z3357,Z1200⟩⟩,⟨⟨Z554,Z1636,Z2626,Z3718⟩,⟨(R u48 Z755 48),Z1850,(R u56 Z2807 56),Z3878⟩,⟨(R (R Z1053 u69 69) u81 81),(R u57 Z2080 57),Z3198,Z4113⟩,⟨(R u27 Z1383 27),(R u48 Z2333 48),Z3434,(R u27 Z1383 27)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u93 Z1468 93),(R Z2379 u112 112),Z3546⟩,⟨(R u93 Z622 93),(R u97 Z1727 97),(R Z2698 u120 120),Z3778⟩,⟨(R (R (R Z895 u66 66) u81 81) u90 90),(R u6 Z1924 6),(R Z2853 u120 120),Z4030⟩,⟨(R u7 Z1116 7),(R (R Z2194 u44 44) u59 59),(R (R Z3259 u123 123) u125 125),Z4139⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),Z1523,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3619⟩,⟨(R u70 Z670 70),(R u97 Z1775 97),(R Z2750 u125 125),Z3826⟩,⟨Z952,(R u7 Z1968 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z4052 u26 26) u90 90)⟩,⟨Z1158,Z2263,Z3325,Z1158⟩⟩,⟨⟨Z507,(R u93 Z1576 93),(R (R Z2588 u113 113) u122 122),Z3658⟩,⟨(R u71 Z723 71),Z1827,Z2785,Z3862⟩,⟨Z998,(R u56 (R u48 Z2019 48) 56),(R u57 Z3110 57),Z4099⟩,⟨(R (R Z1215 u72 72) u120 120),Z2306,Z3376,(R (R Z1215 u72 72) u120 120)⟩⟩,⟨⟨Z563,(R u97 (R u65 Z1670 65) 97),(R Z2643 u113 113),Z3724⟩,⟨Z771,(R (R Z1875 u5 5) u33 33),(R u56 Z2811 56),Z3882⟩,⟨(R u6 Z1071 6),(R (R Z2140 u44 44) u58 58),(R (R Z3205 u122 122) u125 125),Z4118⟩,⟨Z1393,(R u48 Z2340 48),Z3445,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1421,Z2354,Z3488⟩,⟨Z574,Z1705,Z2677,Z3746⟩,⟨(R (R Z791 u72 72) u112 112),(R u97 Z1889 97),Z2817,Z4015⟩,⟨(R u70 Z1089 70),Z2156,(R (R (R Z3232 u47 47) u59 59) u64 64),Z4125⟩⟩,⟨⟨(R u71 Z311 71),Z1497,Z2422,Z3574⟩,⟨(R u6 Z644 6),(R Z1745 u66 66),Z2722,Z3787⟩,⟨Z905,(R u70 Z1941 70),(R u56 Z2862 56),Z4037⟩,⟨(R u7 Z1130 7),(R (R Z2217 u105 105) u123 123),Z3294,Z4152⟩⟩,⟨⟨(R (R Z473 u66 66) u90 90),(R u27 Z1541 27),(R u57 Z2499 57),Z3639⟩,⟨Z682,(R u97 Z1784 97),(R u56 Z2755 56),Z3831⟩,⟨Z980,(R u71 Z1991 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R Z4058 u26 26) u90 90)⟩,⟨(R u56 Z1176 56),(R Z2271 u112 112),Z3335,(R u56 Z1176 56)⟩⟩,⟨⟨Z527,(R Z1610 u64 64),Z2594,Z3707⟩,⟨(R u71 Z732 71),Z1839,Z2797,Z3868⟩,⟨Z1003,Z2038,(R Z3129 u29 29),Z4104⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R Z2325 u105 105) u125 125),Z3385,(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1425 u90 90) u91 91),Z2363,Z3508⟩,⟨Z578,(R (R Z1716 u2 2) u33 33),Z2687,Z3760⟩,⟨Z845,Z1905,Z2843,Z4021⟩,⟨(R u70 Z1099 70),(R (R Z2166 u105 105) u122 122),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4130⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1506 u26 26) u29 29),(R Z2429 u112 112),Z3579⟩,⟨(R u6 Z651 6),Z1754,Z2726,Z3801⟩,⟨(R u27 Z916 27),(R u70 Z1949 70),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4042⟩,⟨(R u71 Z1146 71),(R (R Z2222 u105 105) u123 123),(R (R Z3314 u112 112) u120 120),Z4157⟩⟩,⟨⟨Z481,(R u27 Z1553 27),Z2560,Z3645⟩,⟨(R u7 Z700 7),Z1799,(R u56 Z2764 56),Z3839⟩,⟨Z985,(R u71 Z1999 71),Z3098,Z4090⟩,⟨Z1190,Z2276,Z3351,Z1190⟩⟩,⟨⟨(R Z551 u44 44),Z1633,(R (R Z2616 u52 52) u59 59),Z3713⟩,⟨(R u48 Z749 48),Z1847,(R Z2803 u120 120),Z3875⟩,⟨Z1034,(R u57 Z2067 57),(R (R Z3180 u58 58) u64 64),Z4110⟩,⟨(R u27 Z1380 27),(R u48 Z2330 48),Z3412,(R u27 Z1380 27)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u93 (R u89 Z1460 89) 93),(R Z2376 u112 112),Z3517⟩,⟨(R (R Z601 u5 5) u29 29),(R u97 Z1722 97),(R Z2694 u120 120),Z3764⟩,⟨(R (R Z866 u2 2) u26 26),(R u6 Z1920 6),Z2847,Z4026⟩,⟨Z1105,Z2185,Z3247,Z4135⟩⟩,⟨⟨Z425,(R u93 Z1516 93),(R Z2433 u112 112),Z3613⟩,⟨(R u70 Z664 70),(R (R Z1772 u3 3) u33 33),Z2742,Z3816⟩,⟨(R (R (R Z948 u67 67) u81 81) u91 91),Z1958,(R u57 Z2924 57),Z4047⟩,⟨(R u71 Z1153 71),Z2257,Z3318,Z4165⟩⟩,⟨⟨(R u27 Z490 27),Z1569,(R (R Z2567 u52 52) u58 58),Z3653⟩,⟨(R u71 Z717 71),(R (R Z1823 u44 44) u52 52),(R u56 Z2768 56),Z3859⟩,⟨Z992,(R u71 Z2004 71),(R (R Z3102 u122 122) u123 123),Z4095⟩,⟨(R (R Z1212 u72 72) u120 120),(R Z2300 u47 47),Z3372,(R (R Z1212 u72 72) u120 120)⟩⟩,⟨⟨Z556,Z1637,Z2630,Z3719⟩,⟨(R u48 Z758 48),Z1851,(R u56 Z2808 56),Z3879⟩,⟨Z1057,(R u57 Z2083 57),Z3199,Z4114⟩,⟨(R u27 Z1384 27),Z2334,Z3437,(R u27 Z1384 27)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u93 (R u89 Z1471 89) 93),(R Z2381 u112 112),Z3547⟩,⟨(R (R Z628 u69 69) u73 73),Z1730,(R Z2699 u120 120),Z3780⟩,⟨(R (R (R Z896 u66 66) u81 81) u90 90),(R u6 Z1925 6),(R Z2854 u120 120),Z4031⟩,⟨(R u7 Z1118 7),(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R Z3260 u123 123) u125 125),Z4147⟩⟩,⟨⟨Z460,(R Z1533 u90 90),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3620⟩,⟨(R u70 Z674 70),Z1777,(R (R Z2751 u113 113) u125 125),Z3827⟩,⟨(R Z973 u52 52),(R u7 Z1971 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R Z4053 u26 26) u90 90)⟩,⟨Z1163,Z2264,Z3327,Z1163⟩⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),(R Z1585 u91 91),(R (R Z2589 u113 113) u122 122),Z3661⟩,⟨(R u71 Z726 71),Z1828,Z2786,Z3863⟩,⟨Z999,(R u48 Z2022 48),(R u57 Z3111 57),Z4100⟩,⟨(R u27 Z1327 27),Z2311,Z3378,(R u27 Z1327 27)⟩⟩,⟨⟨Z566,(R u97 (R u65 Z1673 65) 97),(R (R Z2644 u113 113) u123 123),Z3733⟩,⟨Z777,(R u97 Z1879 97),(R u56 Z2812 56),Z3883⟩,⟨(R u6 Z1073 6),(R (R Z2141 u44 44) u58 58),(R (R Z3206 u122 122) u125 125),Z4120⟩,⟨Z1394,(R u48 Z2341 48),Z3446,Z1394⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312686 ok2312686)
